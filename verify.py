#!/usr/bin/env python3
"""Exact checks for the counterexample, plus random numerical tests of the theorem.
Run: python3 verify.py   (needs numpy; about 30 s; seed fixed)"""
from fractions import Fraction as Q
import numpy as np
F2 = lambda M, x: [sum(m*y for m, y in zip(r, x)) for r in M]
A, B = [[1, 1], [12, 1]], [[2, 4], [1, 3]]
half = Q(1, 2)

# 1. symmetric kernels and extinction rates give exactly A and B
c, tau = [[24, 24], [24, 2]], [12, 1]
g, sig = [[4, 8], [8, 24]], [1, 4]
assert all(c[i][j]*half/tau[i] == A[i][j] and g[i][j]*half/sig[i] == B[i][j] for i in (0, 1) for j in (0, 1))
assert c[0][1] == c[1][0] and g[0][1] == g[1][0]

# 2. the two coexistence equilibria
E1 = ([Q(58, 147), Q(116, 147)], [Q(40, 147), Q(10, 147)])
E2 = ([Q(17, 100), Q(51, 100)], [Q(58, 100), Q(29, 100)])
for u, v in (E1, E2):
    s = [1-a-b for a, b in zip(u, v)]
    assert min(u+v+s) > 0
    assert [a*b for a, b in zip(s, F2(A, u))] == u and [a*b for a, b in zip(s, F2(B, v))] == v
print("equilibria E1, E2: exact")

# 3. one-sided invasibility, by rational test vectors
def sub(M, w):  return all(0 < x < (1-x)*y for x, y in zip(w, F2(M, w)))   # w < single-species equilibrium
def sup(M, w):  return all(x > (1-x)*y > 0 for x, y in zip(w, F2(M, w)))   # w > single-species equilibrium
def feq(M):
    w = np.full(2, .5)
    for _ in range(20000):
        k = np.array(M, float)@w; w = k/(1+k)
    return w
def pf(M):
    l, V = np.linalg.eig(M); i = np.argmax(l.real); return l[i].real, np.abs(V[:, i].real)
rat = lambda x: [Q(round(float(y)*1000), 1000) for y in x]
ubar, vbar = feq(A), feq(B)
up, low = rat(ubar+.002), rat(vbar-.002)
assert sup(A, up) and sub(B, low)
r1, ph = pf(np.diag(1-ubar)@np.array(B, float)); r2, ps = pf(np.diag(1-vbar)@np.array(A, float))
ph, ps = rat(ph), rat(ps)
assert all((1-w)*y > x > 0 for w, x, y in zip(up, ph, F2(B, ph)))    # r(T_v S_ubar) > 1
assert all(0 < (1-w)*y < x for w, x, y in zip(low, ps, F2(A, ps)))   # r(T_u S_vbar) < 1
print("ubar <", up, " test vector", ph, " r(T_v S_ubar) ~ %.5f > 1" % r1)
print("vbar >", low, " test vector", ps, " r(T_u S_vbar) ~ %.5f < 1" % r2)

# 3b. stability of E1 and instability of E2, rates of the table (exact characteristic polynomials)
def charpoly(M):   # Faddeev-LeVerrier
    n = len(M); C = [1]; N = [[Q(i == j) for j in range(n)] for i in range(n)]
    for k in range(1, n+1):
        P = [[sum(M[i][l]*N[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        ck = -sum(P[i][i] for i in range(n))/k; C.append(ck)
        N = [[P[i][j]+ck*(i == j) for j in range(n)] for i in range(n)]
    return C
def jac(u, v):
    s = [1-a-b for a, b in zip(u, v)]; Au, Bv = F2(A, u), F2(B, v); J = [[Q(0)]*4 for _ in range(4)]
    for i in (0, 1):
        for j in (0, 1):
            J[i][j] = tau[i]*(s[i]*A[i][j]-(i == j)*(1+Au[i])); J[i][2+j] = -tau[i]*(i == j)*Au[i]
            J[2+i][2+j] = sig[i]*(s[i]*B[i][j]-(i == j)*(1+Bv[i])); J[2+i][j] = -sig[i]*(i == j)*Bv[i]
    return J
_, a3, a2, a1, a0 = charpoly(jac(*E1))
assert [a3, a2, a1, a0] == [Q(4987, 147), Q(277226, 1029), Q(3368320, 7203), Q(18560, 1029)]
assert min(a3, a2, a1, a0) > 0 and a3*a2 > a1 and a1*(a3*a2-a1) > a3*a3*a0
assert charpoly(jac(*E2))[4] == Q(-2958, 125)
print("E1 stable (Routh-Hurwitz), E2 unstable: exact")

# 4. strict trap  u >= um, v <= vM
um, vM = [Q(310, 1000), Q(714, 1000)], [Q(386, 1000), Q(124, 1000)]
s = [1-a-b for a, b in zip(um, vM)]
assert min(s) > 0
assert all(a < x*y for a, x, y in zip(um, s, F2(A, um))) and all(b > x*y for b, x, y in zip(vM, s, F2(B, vM)))
print("strict trap u >=", um, " v <=", vM)

# 5. trajectories, both choices of rates
def run(u, v, t, s, T=4000., h=.01):
    A_, B_ = np.array(A, float), np.array(B, float); f = lambda u, v: (t*(-u+(1-u-v)*(A_@u)), s*(-v+(1-u-v)*(B_@v)))
    for _ in range(int(T/h)):
        a, b = f(u, v); c_, d = f(u+h/2*a, v+h/2*b); u, v = u+h*c_, v+h*d
    return u, v
for t, s_ in (([12, 1], [1, 4]), ([1, 1], [1, 1])):
    t, s_ = np.array(t, float), np.array(s_, float)
    for ic in ((.6, .6, .1, .1), (.01, .01, .6, .6)):
        u, v = run(np.array(ic[:2]), np.array(ic[2:]), t, s_, 500.)
        print("rates", t, s_, "start", ic, "->", u.round(4), v.round(4))

# 6. random tests of the theorem (reversible case)
rng = np.random.default_rng(2026)
def itr(a, b, u, v, m=6000):
    for _ in range(m):
        K, L = a@u, b@v; q = 1+K+L; U, V = K/q, L/q
        if abs(U-u).max()+abs(V-v).max() < 1e-14: break
        u, v = (u+U)/2, (v+V)/2
    return u, v
cnt = {"mutual": 0, "one-sided": 0, "none": 0}; bad = 0; worst = -1; slow = 0
for k in range(1500):
    n = int(rng.integers(2, 7)); sc = rng.choice([.7, 1.5, 2.5]); z = np.zeros(n); o = np.full(n, .45)
    S = lambda: (lambda M: np.triu(M)+np.triu(M, 1).T)(np.exp(rng.normal(0, sc, (n, n))))
    d = np.exp(rng.normal(0, sc, n))[:, None]; a, b = d*S(), d*S()
    a *= (1.1+rng.exponential(2))/pf(a)[0]; ub = itr(a, b, 2*o, z)[0]
    b *= np.exp(rng.normal(0, .1))/pf((1-ub)[:, None]*b)[0]
    if pf(b)[0] < 1.05: continue
    vb = itr(a, b, z, 2*o)[1]
    iv, iu = pf((1-ub)[:, None]*b)[0]-1, pf((1-vb)[:, None]*a)[0]-1
    if min(abs(iv), abs(iu)) < 5e-3: continue
    lo, hi = itr(a, b, 1e-3*ub, vb*.999), itr(a, b, ub*.999, 1e-3*vb)
    gap = (lambda: max(abs(lo[0]-hi[0]).max(), abs(lo[1]-hi[1]).max()))
    if gap() > 1e-6:   # slow convergence near a threshold: iterate much longer, same tolerance
        slow += 1; lo, hi = itr(a, b, *lo, 300000), itr(a, b, *hi, 300000)
    cnt["mutual" if iv > 0 and iu > 0 else "one-sided" if iv > 0 or iu > 0 else "none"] += 1
    if iv > 0 and iu > 0:
        e = max(abs(lo[0]-hi[0]).max(), abs(lo[1]-hi[1]).max()); bad += e > 1e-6 or min(lo[0].min(), lo[1].min()) <= 0
    else:
        w = lo[1] if iu > 0 else hi[0]; e = w.max(); bad += e > 1e-6
    worst = max(worst, e)
print("reversible random systems:", cnt, "violations:", bad, "slow cases iterated longer:", slow, "largest gap %.1e" % worst)
assert bad == 0 and cnt["none"] == 0
print("ALL CHECKS PASSED")
