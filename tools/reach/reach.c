/*
 * reach.c — exhaustive reach statistics for the control-box puzzle (track B1).
 *
 * For every seed in the k×k box (all 2^(k²) of them), run Conway's Life for T
 * generations on the infinite plane and record, per generation t:
 *   dist[t][d]  number of seeds with some live cell at Chebyshev distance d from the box
 *               (d = 0 means inside the box)
 *   wit[t][d]   the smallest seed index achieving that (a witness)
 *   cell[t][y][x] number of seeds for which cell (x, y) is alive at generation t
 *
 * Seed encoding: bit i*k + j of the seed is the cell (x = j, y = i), y grows downward.
 *
 * Exactness. The simulation uses a 64×64 window with dead cells outside. This is exact
 * because the Lean theorem `Life.reach_bound` says no cell farther than
 * R = floor((k-1)/2) + ceil(T/2) from the box is ever alive, and the window keeps one dead
 * margin beyond R. The program also checks at run time that the margin stays dead.
 *
 * Usage: reach k T [--check] [--json out.json]
 *   --check  also runs a naive byte-grid simulator and compares every cell count.
 */
#include <dispatch/dispatch.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TMAX 48
#define DMAX 64
#define W 64
typedef uint64_t row;

static int K, T, O, R;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;

typedef struct {
  long dist[TMAX + 1][DMAX];
  long wit[TMAX + 1][DMAX];
  long cell[TMAX + 1][W][W];
  long margin_violations;
} Stats;

static inline int dist_of(int x, int y) {
  int dx = x < O ? O - x : (x > O + K - 1 ? x - (O + K - 1) : 0);
  int dy = y < O ? O - y : (y > O + K - 1 ? y - (O + K - 1) : 0);
  return dx > dy ? dx : dy;
}

static void record(Stats *st, int t, const row *g, int lo, int hi, long seed) {
  uint64_t seen = 0;
  for (int y = lo; y <= hi; y++) {
    row r = g[y];
    while (r) {
      int x = __builtin_ctzll(r);
      r &= r - 1;
      st->cell[t][y][x]++;
      int d = dist_of(x, y);
      if (d > R) st->margin_violations++;
      seen |= 1ull << d;
    }
  }
  while (seen) {
    int d = __builtin_ctzll(seen);
    seen &= seen - 1;
    st->dist[t][d]++;
    if (seed < st->wit[t][d]) st->wit[t][d] = seed;
  }
}

/* One Life generation on rows lo..hi, reading g, writing h. */
static inline void step(const row *g, row *h, int lo, int hi) {
  for (int y = lo; y <= hi; y++) {
    row U = y > 0 ? g[y - 1] : 0, M = g[y], D = y < W - 1 ? g[y + 1] : 0;
    row s0 = 0, s1 = 0, s2 = 0, x, c0, c1;
#define ADD(v) x = (v); c0 = s0 & x; s0 ^= x; c1 = s1 & c0; s1 ^= c0; s2 |= c1;
    ADD(U << 1) ADD(U) ADD(U >> 1) ADD(M << 1) ADD(M >> 1) ADD(D << 1) ADD(D) ADD(D >> 1)
#undef ADD
    /* s2 = "at least 4". Alive next iff count == 3, or count == 2 and alive now. */
    h[y] = s1 & ~s2 & (s0 | M);
  }
}

static void run_seed(Stats *st, long seed) {
  row a[W] = {0}, b[W] = {0};
  for (int i = 0; i < K; i++)
    a[O + i] = (row)(((seed >> (i * K)) & ((1L << K) - 1)) << O);
  row *g = a, *h = b;
  int lo = O, hi = O + K - 1;
  record(st, 0, g, lo, hi, seed);
  for (int t = 1; t <= T; t++) {
    int nlo = lo - 1, nhi = hi + 1;
    if (nlo < O - R - 1) nlo = O - R - 1;
    if (nhi > O + K + R) nhi = O + K + R;
    step(g, h, nlo, nhi);
    row *tmp = g; g = h; h = tmp;
    lo = nlo; hi = nhi;
    record(st, t, g, lo, hi, seed);
  }
}

/* Naive reference: byte grid, direct neighbour count. */
static void naive_seed(long *cell, long seed) {
  static __thread unsigned char g[W][W], h[W][W];
  memset(g, 0, sizeof g);
  for (int i = 0; i < K * K; i++) g[O + i / K][O + i % K] = (seed >> i) & 1;
  for (int t = 0; t <= T; t++) {
    for (int y = 0; y < W; y++)
      for (int x = 0; x < W; x++)
        if (g[y][x]) cell[(t * W + y) * W + x]++;
    if (t == T) break;
    memset(h, 0, sizeof h);
    for (int y = 1; y < W - 1; y++)
      for (int x = 1; x < W - 1; x++) {
        int n = g[y-1][x-1] + g[y-1][x] + g[y-1][x+1] + g[y][x-1] + g[y][x+1] +
                g[y+1][x-1] + g[y+1][x] + g[y+1][x+1];
        h[y][x] = (n == 3) || (g[y][x] && n == 2);
      }
    memcpy(g, h, sizeof g);
  }
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: reach k T [--check] [--json out]\n"); return 2; }
  K = atoi(argv[1]); T = atoi(argv[2]);
  int check = 0; const char *json = NULL;
  for (int i = 3; i < argc; i++) {
    if (!strcmp(argv[i], "--check")) check = 1;
    else if (!strcmp(argv[i], "--json") && i + 1 < argc) json = argv[++i];
  }
  if (K < 1 || K > 5 || T < 0 || T > TMAX) { fprintf(stderr, "need 1<=k<=5, 0<=T<=%d\n", TMAX); return 2; }
  R = (K - 1) / 2 + (T + 1) / 2;
  O = R + 1;
  if (O + K + R >= W) { fprintf(stderr, "window too small for k=%d T=%d\n", K, T); return 2; }

  long N = 1L << (K * K);
  long nchunks = N < 4096 ? 1 : 4096, per = N / nchunks;
  Stats *total = calloc(1, sizeof(Stats));
  for (int t = 0; t <= TMAX; t++) for (int d = 0; d < DMAX; d++) total->wit[t][d] = N;


  dispatch_apply(nchunks, dispatch_get_global_queue(QOS_CLASS_USER_INITIATED, 0), ^(size_t c) {
    Stats *st = calloc(1, sizeof(Stats));
    for (int t = 0; t <= TMAX; t++) for (int d = 0; d < DMAX; d++) st->wit[t][d] = N;
    for (long s = c * per; s < (long)(c + 1) * per; s++) run_seed(st, s);
    pthread_mutex_lock(&mu);
    for (int t = 0; t <= T; t++) {
      for (int d = 0; d < DMAX; d++) {
        total->dist[t][d] += st->dist[t][d];
        if (st->wit[t][d] < total->wit[t][d]) total->wit[t][d] = st->wit[t][d];
      }
      for (int y = 0; y < W; y++) for (int x = 0; x < W; x++) total->cell[t][y][x] += st->cell[t][y][x];
    }
    total->margin_violations += st->margin_violations;
    pthread_mutex_unlock(&mu);
    free(st);
  });

  printf("k=%d T=%d seeds=%ld window offset=%d bound R=%d margin violations=%ld\n",
         K, T, N, O, R, total->margin_violations);
  printf(" t  maxd  bound  #seeds@maxd  witness\n");
  for (int t = 0; t <= T; t++) {
    int md = -1;
    for (int d = 0; d < DMAX; d++) if (total->dist[t][d]) md = d;
    int bound = (K - 1) / 2 + (t + 1) / 2;
    printf("%2d  %4d  %5d  %11ld  %ld\n", t, md, bound, md >= 0 ? total->dist[t][md] : 0,
           md >= 0 ? total->wit[t][md] : -1);
  }

  int bad = 0;
  if (check) {
    long *ref = calloc((size_t)(T + 1) * W * W, sizeof(long));
    for (long s = 0; s < N; s++) naive_seed(ref, s);
    for (int t = 0; t <= T; t++)
      for (int y = 0; y < W; y++)
        for (int x = 0; x < W; x++)
          if (ref[(t * W + y) * W + x] != total->cell[t][y][x]) bad++;
    printf("check against naive simulator: %s (%d mismatching cell counts)\n", bad ? "FAIL" : "ok", bad);
    free(ref);
  }

  if (json) {
    FILE *f = fopen(json, "w");
    fprintf(f, "{\"k\":%d,\"T\":%d,\"seeds\":%ld,\"origin_offset\":%d,\"R\":%d,\n", K, T, N, O, R);
    fprintf(f, "\"note\":\"cells are [y][x] with the box at [%d..%d]; dist[t][d] counts seeds with a live cell at Chebyshev distance d from the box\",\n", O, O + K - 1);
    fprintf(f, "\"gens\":[\n");
    for (int t = 0; t <= T; t++) {
      fprintf(f, " {\"t\":%d,\"dist\":[", t);
      int md = -1;
      for (int d = 0; d < DMAX; d++) if (total->dist[t][d]) md = d;
      for (int d = 0; d <= md; d++) fprintf(f, "%s%ld", d ? "," : "", total->dist[t][d]);
      fprintf(f, "],\"maxd\":%d,\"witness\":%ld,\"cell\":[", md, md >= 0 ? total->wit[t][md] : -1);
      for (int y = 0; y < W; y++) {
        fprintf(f, "%s[", y ? "," : "");
        for (int x = 0; x < W; x++) fprintf(f, "%s%ld", x ? "," : "", total->cell[t][y][x]);
        fprintf(f, "]");
      }
      fprintf(f, "]}%s\n", t < T ? "," : "");
    }
    fprintf(f, "]}\n");
    fclose(f);
  }
  return bad || total->margin_violations ? 1 : 0;
}
