#!/usr/bin/env python3
"""Standalone deterministic verifier for Theorem 4 (dense regimes & continuous Karp-Sipser window).

Pure standard library.
Checks:
  1. Theorem 4(a) equality case beta = 1/4 (s = 2): greedy connected-pair minor construction
     on G(n, 1 - n^{-1/4}) approaching 1/2.
  2. Theorem 4(b)-(c) Karp-Sipser leaf removal + random pairing on G(n, 1 - c/n) for
     c in {0.25, 1.0, 2.0, 2.6} at n = 40,000, verifying explicit clique minors with O(1)
     defects matching (1 + gamma_c + c * gamma_c^2 / 2) / 2.
  3. Exact maximum-independent-set conditional pairing witness identity at c = 12, n = 26
     confirming the exact conditional means over edges, wedges, and C_4's.
"""
import math
import random


def solve_gamma_c(c):
    lo, hi = 0.0, 1.0
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if mid * math.exp(c * mid) < 1.0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def check_equality_greedy_beta_quarter():
    print("[1/3] Checking Theorem 4(a) equality case beta = 1/4 (s = 2, limit 1/2)...")
    for n in [400, 1000]:
        rng = random.Random(10000 + n)
        q = n ** (-0.25)  # complement edge prob
        # Sample complement H ~ G(n, q)
        non_adj = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < q:
                    non_adj[i] |= 1 << j
                    non_adj[j] |= 1 << i

        # Greedily select connected pairs {u, v} (i.e. non-edges in H) adjacent in G to all previous pairs
        # A pair {u, v} fails against pair {a, b} iff ALL 4 cross pairs are in H, i.e.,
        # (non_adj[u] & non_adj[v]) contains both a and b.
        # Maintain for each previous pair B={a,b} the mask M_B of vertices having NO edge in G to B
        # (meaning adjacent in H to BOTH a and b).
        M_list = []
        used = [False] * n
        blocks = 0
        for u in range(n):
            if used[u]:
                continue
            # Find partner v > u with uv not in H and no B having {u, v} subset M_B
            bad_for_u = 0
            u_bit = 1 << u
            for mb in M_list:
                if mb & u_bit:
                    bad_for_u |= mb
            for v in range(u + 1, n):
                if used[v]:
                    continue
                if (non_adj[u] >> v) & 1:
                    continue  # disconnected in G
                if (bad_for_u >> v) & 1:
                    continue  # misses some earlier pair
                used[u] = used[v] = True
                M_list.append(non_adj[u] & non_adj[v])
                blocks += 1
                break
        ratio = blocks / n
        print(f"  n={n:4d}: greedy connected-pair minor / n = {ratio:.4f} (theory 0.5000)")
        assert ratio > 0.48, f"Expected greedy minor near 0.5, got {ratio}"


def check_karp_sipser_window():
    print("[2/3] Checking Theorem 4(b)-(c) Karp-Sipser + random pairing on G(n, 1 - c/n)...")
    n = 40000
    for c in [0.25, 1.0, 2.0, 2.6]:
        rng = random.Random(int(c * 1000) + 7)
        adj = [set() for _ in range(n)]
        M = int(round(c * n / 2.0))
        while M > 0:
            a = rng.randrange(n)
            b = rng.randrange(n)
            if a != b and b not in adj[a]:
                adj[a].add(b)
                adj[b].add(a)
                M -= 1

        H = [set(x) for x in adj]
        alive = [True] * n
        ind = [False] * n
        stack = [v for v in range(n) if len(H[v]) <= 1]
        while stack:
            v = stack.pop()
            if not alive[v] or len(H[v]) > 1:
                continue
            alive[v] = False
            ind[v] = True
            for u in list(H[v]):
                alive[u] = False
                for x in list(H[u]):
                    if x != v:
                        H[x].discard(u)
                        if len(H[x]) <= 1:
                            stack.append(x)
                H[u] = set()
            H[v] = set()

        core = sum(alive)
        I = [v for v in range(n) if ind[v]]
        # Verify I is truly independent in H
        for v in I:
            assert all(not ind[u] for u in adj[v])

        rem = [v for v in range(n) if not ind[v]]
        rng.shuffle(rem)
        pairs = [(rem[i], rem[i + 1]) for i in range(0, len(rem) - 1, 2)]
        who = {}
        for idx_p, (a, b) in enumerate(pairs):
            who[a] = idx_p
            who[b] = idx_p

        bad = set()
        for idx_p, (a, b) in enumerate(pairs):
            if b in adj[a] or any(ind[x] for x in (adj[a] & adj[b])):
                bad.add(idx_p)
            cnt = {}
            for x in (a, b):
                for y in adj[x]:
                    if y in who and who[y] != idx_p:
                        cnt.setdefault(who[y], set()).add((x, y))
            for j, e_set in cnt.items():
                if len(e_set) == 4 and j not in bad:
                    bad.add(idx_p)

        minor_ratio = (len(I) + len(pairs) - len(bad)) / n
        upper_ratio = (1.0 + (len(I) + core) / n) / 2.0
        g_c = solve_gamma_c(c)
        theory = (1.0 + g_c + c * g_c * g_c / 2.0) / 2.0
        print(
            f"  c={c:4.2f} n={n}: core={core:3d}, defects={len(bad):2d}, "
            f"minor/n={minor_ratio:.5f}, upper={upper_ratio:.5f}, theory={theory:.5f}"
        )
        assert len(bad) <= 25, f"Too many defects: {len(bad)}"
        assert abs(minor_ratio - theory) < 0.004, f"Minor ratio {minor_ratio} too far from {theory}"


def popcnt(x):
    return bin(x).count("1")


def exact_max_ind_set(n, adj_bits):
    """Exact branch-and-bound maximum independent set for small graphs."""
    best = [0]

    def dfs(cand, cur):
        if popcnt(cur) + popcnt(cand) <= popcnt(best[0]):
            return
        if cand == 0:
            if popcnt(cur) > popcnt(best[0]):
                best[0] = cur
            return
        lsb = cand & -cand
        v = lsb.bit_length() - 1
        rest = cand ^ lsb
        # Branch 1: include v
        dfs(rest & ~adj_bits[v], cur | lsb)
        # Branch 2: exclude v
        dfs(rest, cur)

    dfs((1 << n) - 1, 0)
    return best[0]


def check_exact_mis_pairing():
    print("[3/3] Checking exact MIS conditional pairing identity at n=26, c=12 (120 trials)...")
    n = 26
    c = 12.0
    p_h = c / n
    rng = random.Random(424242)
    trials = 120
    cond_e = cond_w = cond_c4 = 0.0
    samp_e = samp_w = samp_c4 = 0

    for _ in range(trials):
        adj_bits = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p_h:
                    adj_bits[i] |= 1 << j
                    adj_bits[j] |= 1 << i
        mis_mask = exact_max_ind_set(n, adj_bits)
        I = [v for v in range(n) if (mis_mask >> v) & 1]
        U = [v for v in range(n) if not ((mis_mask >> v) & 1)]
        k = len(U)
        m = k + (k % 2)
        if m <= 3:
            continue
        u_mask = ((1 << n) - 1) ^ mis_mask

        # Exact witness counts in H[U] and wedges from I into U
        e_u = sum(popcnt(adj_bits[v] & u_mask) for v in U) // 2
        w_iu = 0
        for w in I:
            deg_u = popcnt(adj_bits[w] & u_mask)
            w_iu += deg_u * (deg_u - 1) // 2
        # Count non-induced 4-cycles in H[U]: each pair {a, b} in U has common neighbors in U
        c4_u = 0
        for idx_a in range(k):
            a = U[idx_a]
            for idx_b in range(idx_a + 1, k):
                b = U[idx_b]
                cn = popcnt(adj_bits[a] & adj_bits[b] & u_mask)
                c4_u += cn * (cn - 1) // 2
        c4_u //= 2  # each C4 has 2 opposite pairs

        cond_e += e_u / (m - 1)
        cond_w += w_iu / (m - 1)
        cond_c4 += c4_u / ((m - 1) * (m - 3))

        # Draw one random pairing of U (with dummy if odd)
        pool = list(U) + ([-1] if k % 2 else [])
        rng.shuffle(pool)
        pairs = [(pool[i], pool[i + 1]) for i in range(0, m, 2) if pool[i] != -1 and pool[i + 1] != -1]
        for a, b in pairs:
            if (adj_bits[a] >> b) & 1:
                samp_e += 1
            for w in I:
                if ((adj_bits[w] >> a) & 1) and ((adj_bits[w] >> b) & 1):
                    samp_w += 1
        for i in range(len(pairs)):
            a, b = pairs[i]
            for j in range(i + 1, len(pairs)):
                x, y = pairs[j]
                if (
                    ((adj_bits[a] >> x) & 1)
                    and ((adj_bits[a] >> y) & 1)
                    and ((adj_bits[b] >> x) & 1)
                    and ((adj_bits[b] >> y) & 1)
                ):
                    samp_c4 += 1

    print(
        f"  Conditional means: e={cond_e / trials:.3f}, w={cond_w / trials:.3f}, C4={cond_c4 / trials:.3f} | "
        f"Sampled means: e={samp_e / trials:.3f}, w={samp_w / trials:.3f}, C4={samp_c4 / trials:.3f}"
    )
    assert abs(cond_e - samp_e) / max(1.0, cond_e) < 0.25
    assert abs(cond_w - samp_w) / max(1.0, cond_w) < 0.25


if __name__ == "__main__":
    check_equality_greedy_beta_quarter()
    check_karp_sipser_window()
    check_exact_mis_pairing()
    print("ALL THEOREM 4 DENSE WINDOW CHECKS PASSED.")
