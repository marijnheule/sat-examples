#include <ctype.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/*------------------------------------------------------------------------*/
/* Decodes the output of a SAT solver run on the CNF produced by           */
/* 'color-encode'.  That encoding maps vertex 'a' (counted from one) and   */
/* colour 'j' in '1..nColor' to the variable '(a-1) * nColor + j', which   */
/* we simply invert here.                                                  */
/*                                                                        */
/*   color-encode graph.edge 3 > graph.cnf                                */
/*   cadical graph.cnf | color-decode graph.edge 3                        */
/*                                                                        */
/* The graph is read again so that the colouring can be checked against    */
/* the original edges instead of trusting the solver.                      */
/*------------------------------------------------------------------------*/

static int nVertex, nEdge, nColor;
static int * color;                    /* colour picked per vertex        */
static int * edges;                    /* 2 * nEdge endpoints             */

static void die (const char * fmt, ...) {
  va_list ap;
  fputs ("color-decode: error: ", stderr);
  va_start (ap, fmt);
  vfprintf (stderr, fmt, ap);
  va_end (ap);
  fputc ('\n', stderr);
  exit (1);
}

/*------------------------------------------------------------------------*/

static void read_graph (const char * path) {
  FILE * graph = fopen (path, "r");
  int i = 0, a, b;
  if (!graph) die ("can not read '%s'", path);
  if (fscanf (graph, " p edge %i %i ", &nVertex, &nEdge) != 2)
    die ("invalid header in '%s'", path);
  if (nVertex <= 0) die ("invalid number of vertices");
  edges = malloc (2 * (size_t) nEdge * sizeof *edges);
  color = calloc ((size_t) nVertex + 1, sizeof *color);
  if (!edges || !color) die ("out of memory");
  while (i < nEdge) {
    int tmp = fscanf (graph, " e %i %i ", &a, &b);
    if (tmp == 0 || tmp == EOF) break;
    if (tmp != 2) die ("invalid edge in '%s'", path);
    if (a < 1 || a > nVertex || b < 1 || b > nVertex)
      die ("edge endpoint out of range in '%s'", path);
    edges[2*i] = a, edges[2*i + 1] = b, i++;
  }
  nEdge = i;
  fclose (graph);
}

/*------------------------------------------------------------------------*/
/* Accepts both the competition format ('s SATISFIABLE' followed by 'v'    */
/* lines) and the bare 'SAT' followed by literals which for instance       */
/* MiniSAT writes to its result file.  A vertex may legally get more than  */
/* one colour, since the encoding has no at-most-one constraints, so we    */
/* keep the smallest and count how often this happens.                     */

static int multiple;

static void assign (int lit) {
  int var, a, j;
  if (lit <= 0) return;
  var = lit;
  if (var > nVertex * nColor)
    die ("variable %i exceeds %i vertices times %i colours",
         var, nVertex, nColor);
  a = (var - 1) / nColor + 1;
  j = (var - 1) % nColor + 1;
  if (color[a]) multiple++;
  else color[a] = j;
}

static void parse_solution (void) {
  char line[1 << 16];
  int status = 0;                       /* 1 = sat, -1 = unsat            */
  while (fgets (line, sizeof line, stdin)) {
    char * p = line;
    while (*p && isspace ((unsigned char) *p)) p++;
    if (*p == 'c') continue;
    if (*p == 's' && isspace ((unsigned char) p[1])) p++;
    if (*p == 'v' && isspace ((unsigned char) p[1])) p++;
    while (*p) {
      while (*p && isspace ((unsigned char) *p)) p++;
      if (!*p) break;
      if (!strncmp (p, "UNSATISFIABLE", 13) || !strncmp (p, "UNSAT", 5)) {
        status = -1;
        break;
      }
      if (!strncmp (p, "SATISFIABLE", 11) || !strncmp (p, "SAT", 3)) {
        status = 1;
        p += (p[3] == 'I') ? 11 : 3;
        continue;
      }
      if (*p == '-' || isdigit ((unsigned char) *p)) {
        char * end;
        long lit = strtol (p, &end, 10);
        if (end == p) break;
        assign ((int) lit);
        p = end;
        continue;
      }
      break;                            /* 'UNKNOWN', 'INDETERMINATE' ... */
    }
    if (status < 0) break;
  }
  if (status < 0) die ("solver answered unsatisfiable, no colouring exists");
}

/*------------------------------------------------------------------------*/

int main (int argc, char ** argv) {
  int a, i, used = 0, ok = 1, * seen;

  if (argc < 3)
    printf ("Usage: %s graph.edge colors\n", argv[0]), exit (1);

  nColor = atoi (argv[2]);
  if (nColor < 1) die ("invalid number of colours '%s'", argv[2]);

  read_graph (argv[1]);
  parse_solution ();

  for (a = 1; a <= nVertex; a++) {
    if (!color[a]) die ("vertex %i did not get a colour", a);
    printf ("vertex %i has color %i\n", a, color[a]);
  }

  seen = calloc ((size_t) nColor + 1, sizeof *seen);
  if (!seen) die ("out of memory");
  for (a = 1; a <= nVertex; a++)
    if (!seen[color[a]]) seen[color[a]] = 1, used++;

  for (i = 0; i < nEdge; i++) {
    int u = edges[2*i], v = edges[2*i + 1];
    if (color[u] != color[v]) continue;
    printf ("c edge %i %i is monochromatic with colour %i\n",
            u, v, color[u]);
    ok = 0;
  }

  if (multiple)
    printf ("c %i vertices got more than one colour (kept the smallest)\n",
            multiple);

  printf ("c %i vertices, %i edges, %i of %i colours used, %s\n",
          nVertex, nEdge, used, nColor, ok ? "proper" : "INVALID");

  free (seen), free (color), free (edges);

  return ok ? 0 : 1;
}
