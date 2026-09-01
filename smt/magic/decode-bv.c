#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXSIZE 64

static int m[MAXSIZE][MAXSIZE];
static int seen[MAXSIZE][MAXSIZE];
static int size;

static char token[1024];

static void die (const char * msg) {
  fprintf (stderr, "decode-bv: error: %s\n", msg);
  exit (1);
}

/*------------------------------------------------------------------------*/
/* Read one SMT-LIB token from 'stdin'.  Parentheses are tokens of their   */
/* own, ';' starts a comment, '|...|' is a quoted symbol.  Returns 0 at    */
/* end of file.                                                           */

static int next_token (void) {
  int ch, n;
RESTART:
  do { ch = getchar (); } while (ch != EOF && isspace (ch));
  if (ch == EOF) return 0;
  if (ch == ';') {
    while ((ch = getchar ()) != EOF && ch != '\n')
      ;
    goto RESTART;
  }
  if (ch == '(' || ch == ')') {
    token[0] = ch;
    token[1] = 0;
    return 1;
  }
  n = 0;
  if (ch == '|' || ch == '"') {
    int quote = ch;
    while ((ch = getchar ()) != EOF && ch != quote)
      if (n + 1 < (int) sizeof token) token[n++] = ch;
    token[n] = 0;
    return 1;
  }
  while (ch != EOF && !isspace (ch) && ch != '(' && ch != ')') {
    if (n + 1 < (int) sizeof token) token[n++] = ch;
    ch = getchar ();
  }
  token[n] = 0;
  if (ch != EOF) ungetc (ch, stdin);
  return 1;
}

/*------------------------------------------------------------------------*/
/* After a cell name we skip the sort '(_ BitVec 16)' and pick up the      */
/* first bit-vector literal, which solvers print either as '#x000f', as    */
/* '#b0000000000001111' or as '(_ bv15 16)'.                               */

static int parse_value (int * res) {
  while (next_token ()) {
    if (token[0] == '#' && (token[1] == 'x' || token[1] == 'b')) {
      *res = (int) strtol (token + 2, 0, token[1] == 'x' ? 16 : 2);
      return 1;
    }
    if (!strncmp (token, "bv", 2) && isdigit ((unsigned char) token[2])) {
      *res = atoi (token + 2);
      return 1;
    }
    if (!strncmp (token, "m_", 2)) return 0;   /* value was missing */
  }
  return 0;
}

/*------------------------------------------------------------------------*/

int main (int argc, char ** argv) {
  int i, j, n, val, width, magic, ok = 1;

  if (argc > 1 && (!strcmp (argv[1], "-h") || !strcmp (argv[1], "--help"))) {
    printf ("usage: magic-bv <size> | z3 -in | decode-bv\n");
    return 0;
  }

  while (next_token ()) {
    if (!strcmp (token, "unsat")) die ("solver answered 'unsat'");
    if (!strcmp (token, "unknown")) die ("solver answered 'unknown'");
    if (sscanf (token, "m_%d_%d%n", &i, &j, &n) != 2) continue;
    if (n != (int) strlen (token)) continue;
    if (i < 0 || i >= MAXSIZE || j < 0 || j >= MAXSIZE)
      die ("cell index out of range");
    if (!parse_value (&val)) die ("could not parse cell value");
    m[i][j] = val;
    seen[i][j] = 1;
    if (i >= size) size = i + 1;
    if (j >= size) size = j + 1;
  }

  if (!size) die ("no model found on input");

  for (i = 0; i < size; i++)
    for (j = 0; j < size; j++)
      if (!seen[i][j]) die ("model does not assign all cells");

  for (width = 1, n = size * size; n >= 10; n /= 10)
    width++;

  for (i = 0; i < size; i++) {
    for (j = 0; j < size; j++)
      printf ("%s%*d", j ? " " : "", width, m[i][j]);
    fputc ('\n', stdout);
  }

  /* Independent check of the model against the specification.            */

  magic = size * (size * size + 1) / 2;

  for (i = 0; i < size; i++) {
    int row = 0, col = 0;
    for (j = 0; j < size; j++) row += m[i][j], col += m[j][i];
    if (row != magic) printf ("; row %d sums to %d\n", i, row), ok = 0;
    if (col != magic) printf ("; column %d sums to %d\n", i, col), ok = 0;
  }

  {
    int down = 0, up = 0;
    for (j = 0; j < size; j++) down += m[j][j], up += m[j][size - j - 1];
    if (down != magic) printf ("; diagonal sums to %d\n", down), ok = 0;
    if (up != magic) printf ("; anti-diagonal sums to %d\n", up), ok = 0;
  }

  {
    static int count[MAXSIZE * MAXSIZE + 1];
    for (i = 0; i < size; i++)
      for (j = 0; j < size; j++) {
        val = m[i][j];
        if (val < 1 || val > size * size)
          printf ("; m_%d_%d = %d out of range\n", i, j, val), ok = 0;
        else if (count[val]++)
          printf ("; value %d used more than once\n", val), ok = 0;
      }
  }

  printf ("; %d x %d magic square, constant %d, %s\n",
          size, size, magic, ok ? "verified" : "INVALID");

  return ok ? 0 : 1;
}
