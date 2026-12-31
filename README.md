# Two species competing for space: is mutual invasibility necessary for coexistence?

Cyrus White (whiteshade15), 31 December 2026.

**In short.** Two species (or two viruses) compete for free space in a heterogeneous landscape. Suppose that *u* can invade
the resident *v*, but *v* cannot invade the resident *u*. Must *v* go extinct? The preprint
*Metacommunity persistence on spatially heterogeneous landscapes* ([arXiv:2607.11291](https://arxiv.org/abs/2607.11291), v2)
conjectures that it must (label `conj:nmi`). The same statement appears as a theorem for competing epidemics on graphs
(Doshi, Mallick and Eun, INFOCOM 2021, [arXiv:2104.10872](https://arxiv.org/abs/2104.10872)).

- **In general the answer is no, and this was already visible in the literature.** Anderson and Ye
  ([arXiv:2210.11044](https://arxiv.org/abs/2210.11044), Example 2) published a four-node numerical example with a stable coexistence
  equilibrium and one-sided invasibility. We do not claim the first counterexample. We add one with only two habitats, *symmetric* kernels and
  integer rates, checkable by hand, and we carry it over to a connected landscape (Theorem 1).
- **The answer is yes when the two species share a reversibility weight**, for instance symmetric kernels and proportional
  extinction rates (Theorem 2). This covers undirected graphs with homogeneous rates, where we believe the published proof has a gap (Section 4).
  In that case there is also at most one coexistence equilibrium and no priority effect, except in the degenerate case where the two single-species
  equilibria coincide. Neither the symmetry nor the proportionality can be dropped.
- For the continuous model with arbitrary kernels, mutual invasibility implies that a coexistence equilibrium **exists**
  (Proposition 3); the preprint leaves this open. For graphs with homogeneous rates it was known (Doshi, Mallick and Eun).

Status tags: [P] proved here; [C] cited, source read; [S] only the title, the abstract or part of the text was read; [G] conjectured.

## 1. Model

Ω is a compact set with a finite measure (finite sets with counting measure are included). As in the preprint, the
rates τ, σ and the kernels c, γ are continuous and positive. The measure is assumed to charge every non-empty open set. For finite Ω, Theorem 2 only needs a and b to be
non-negative and irreducible, with the same proof.
(For irreducible matrices the single-species result below is that of Lajmanovich and Yorke, 1976, as quoted in the preprint.)

    ∂t u = −τ u + (1−u−v) ∫ c(x,y) u(y) dy
    ∂t v = −σ v + (1−u−v) ∫ γ(x,y) v(y) dy ,     u, v ≥ 0,  u+v ≤ 1.

Write a(x,y) = c(x,y)/τ(x), b(x,y) = γ(x,y)/σ(x), and (af)(x) = ∫ a(x,y) f(y) dy. Then

    ∂t u = τ [ −u + (1−u−v) au ],     ∂t v = σ [ −v + (1−u−v) bv ].

T_u is the operator with kernel c(x,y)/τ(y), and S_w is multiplication by 1−w. Conjugating by τ, which
commutes with S_w, gives r(T_u S_w) = r(a S_w), and likewise for v. If r(a) > 1, ū is the
single-species equilibrium, ū = (1−ū) aū; it attracts all non-zero solutions with v = 0 [C, Theorem 1.5 of
Delmas, Dronnier and Zitt, as quoted in the preprint]. Define v̄ in the same way. "v invades ū" means r(T_v S_ū) > 1.

**Two elementary facts used throughout.**
(F1) If 0 ≤ w ≤ (1−w) aw with w ≠ 0 and w ≤ 1, then w ≤ ū. If w ≥ (1−w) aw with 0 < inf w and w ≤ 1, then w ≥ ū.
(If w is not continuous, put w₁ = aw/(1+aw). It is continuous, satisfies the same inequality, and w ≤ w₁ in the first case, w ≥ w₁ in the second; so it is
enough to treat w₁, for which the single-species solution is monotone in time and converges to ū.)
(F2) The two-species semiflow preserves the order (u,v) ≤ (u',v') ⇔ u ≤ u' and v ≥ v', because
(1−u−v)au increases with au and decreases with v. So if ∂t u ≥ 0 and ∂t v ≤ 0 hold at (u₀,v₀), the solution from
(u₀,v₀) increases for this order, and every solution that starts above (u₀,v₀) stays above it. Also 1−u−v > 0 for t > 0, because ∂t(1−u−v) = τu+σv ≥ 0 where u+v = 1, with strict inequality once u or v is positive.

## 2. A two-habitat counterexample

The conjecture reads: assume r(T_u S_v̄) > 1, r(T_v) > 1 and r(T_v S_ū) < 1; then, for any initial conditions u₀, v₀ with u₀+v₀ ≤ 1,
‖v(t,·)‖∞ → 0 and u(t,x) → ū(x) for all x. We read it with u₀ ≠ 0, since it fails for the obvious reason if u₀ = 0.

**Theorem 1 [P].** Take two habitats A and N of measure 1/2 each (two disjoint squares), and

| | habitat A | habitat N | kernel (A→A, A↔N, N→N) |
|---|---|---|---|
| species u | τ = 12 | τ = 1 | c = 24, 24, 2 |
| species v | σ = 1 | σ = 4 | γ = 4, 8, 24 |

Both species persist alone, v invades ū (r ≈ 1.0504) and u does not invade v̄ (r ≈ 0.9306). Nevertheless both
species persist, uniformly, for an open set of initial conditions. So the conjecture (with the names u and v exchanged) is false.

*Proof.* The kernels are constant on each pair of habitats, hence continuous on the disjoint union. On functions constant on habitats, a and b are the matrices

    a = [ 1  1 ]      b = [ 2  4 ]
        [12  1 ]          [ 1  3 ].

*Two coexistence equilibria.* With s = 1−u−v:

- E1: u = (58, 116)/147, v = (40, 10)/147, s = (1/3, 1/7).
  au = (174, 812)/147 = u/s and bv = (120, 70)/147 = v/s.
- E2: u = (0.17, 0.51), v = (0.58, 0.29), s = (1/4, 1/5).
  au = (0.68, 2.55) = u/s and bv = (2.32, 1.45) = v/s.

The conjecture concerns *every* initial condition, so the existence of one such equilibrium already contradicts it, once the invasion signs are known.

*Invasion signs.* (F1) gives ū < (0.600, 0.892), and φ = (0.988, 0.152) satisfies (1−ū) bφ > φ, so
r(T_v S_ū) > 1. It also gives v̄ > (0.822, 0.754), and ψ = (0.228, 0.974) satisfies (1−v̄) aψ < ψ, so
r(T_u S_v̄) < 1. Moreover r(a) = 1+√12 > 1 and r(b) = (5+√17)/2 > 1. `verify.py` checks these inequalities in exact fractions.

*An open set.* Let u₋ = (0.310, 0.714) and v₊ = (0.386, 0.124). Exact fractions give u₋ < (1−u₋−v₊) au₋ and
v₊ > (1−u₋−v₊) bv₊. By (F2) the set {u ≥ u₋, v ≤ v₊} is invariant, so u never falls below u₋ there. Finally v persists
uniformly whenever v₀ ≠ 0, because v invades ū (proof of the persistence theorem in the preprint; that half uses only this condition). ∎

**Remarks.**
1. *Both assumptions of Theorem 2 are needed [P].* Here the kernels are symmetric but τ and σ are not
   proportional. With τ = σ = 1 and kernels 2a, 2b (non-symmetric) the matrices a, b are the same, so the counterexample also
   works with equal, constant extinction rates and non-symmetric kernels.
2. *Harlequin model [P].* In the variables p_X u_X of the preprint, with p_A = p_N = 1/2, this is an instance of its
   four-dimensional system, so the two-habitat version fails too.
3. *Connected landscapes [P].* Let Ω = [0,1]², and let h be continuous, 0 for x₁ ≤ 1/2−ε and 1 for x₁ ≥ 1/2+ε. Interpolate
   the rates and the (symmetric) kernels linearly with h, in x and in y. All bounds are uniform in ε, and off the strip
   integrals change by O(ε). The strict inequalities above survive with the following values on the strip: u₋ = 0 and
   v₊ = 1 for the trap; upper bound 1 for ū with φ = 0; lower bound 0 for v̄ with ψ = M, where M is a large constant chosen
   first and ε is then chosen small. So the conjecture fails on a square with continuous positive symmetric kernels.
4. *Stability [P].* With the rates of the table, the characteristic polynomial at E1 is
   λ⁴ + (4987/147)λ³ + (277226/1029)λ² + (3368320/7203)λ + 18560/1029, which satisfies the Routh-Hurwitz conditions, so E1 is stable. At E2 the constant term is
   −2958/125 < 0, so E2 is unstable. In simulations (floating point), solutions reach E1 or (0, v̄) depending on the
   initial condition: the resident v resists a rare u, but an abundant u stays.

## 3. When the conjecture is true

**Assumption (R).** There is a continuous π > 0 with π(x)a(x,y) = π(y)a(y,x) and π(x)b(x,y) = π(y)b(y,x).
It holds when c and γ are symmetric and σ = kτ for a constant k (take π = τ).

**Theorem 2 [P].** Assume (R), r(T_u) > 1, r(T_v) > 1 and ū ≠ v̄. Then at least one species invades the other, and:

- (i) if both invade, there is exactly one coexistence equilibrium, and it attracts uniformly every solution with u₀ ≠ 0 and v₀ ≠ 0;
- (ii) if only u invades (r(T_v S_ū) ≤ 1), every solution with u₀ ≠ 0 converges uniformly to (ū, 0).

In particular the conjecture (with u₀ ≠ 0) holds under (R), also in the limit case r(T_v S_ū) = 1. (If ū = v̄, every
(θū, (1−θ)ū) is an equilibrium and neither species strictly invades.)

**Key inequality.** Let u, u' > 0 be continuous with au = tu and au' = t'u', and let F be non-decreasing. Then

    ∫ π (t'−t) u u' F(u'/u) dx ≤ 0.                                             (1)

*Proof.* Put P = u'/u. The left side is ∫ π F(P) [u au' − u' au] = ∬ π(x)a(x,y) u(x)u(y) F(P(x)) (P(y)−P(x)) dy dx.
By symmetry of π(x)a(x,y) this equals −½ ∬ π a u(x)u(y) (F(P(x))−F(P(y))) (P(x)−P(y)) ≤ 0. ∎

Take F(P) = (P−1)|P−1|/P. It is non-decreasing on (0,∞): its derivative is |1−1/P²|. As u u' F(u'/u) = (u'−u)|u'−u|, (1) gives

    ∫ π (t'−t) (u'−u)|u'−u| dx ≤ 0.                                             (2)

At an equilibrium with u, v > 0 we have au = tu and bv = tv with the same t = 1/(1−u−v); for (ū,0), aū = g(ū)ū with
g(z) = 1/(1−z). Equilibria are continuous, and a non-zero component is positive everywhere.

**Step 1: at most one coexistence equilibrium.** Let (u,v) and (u',v') be two of them. Add (2) for u and for v:

    ∫ π (t'−t) [ (u'−u)|u'−u| + (v'−v)|v'−v| ] dx ≤ 0.

The sign of t'−t is that of (u'−u)+(v'−v), and p|p|+q|q| has the sign of p+q. So the integrand is ≥ 0, hence zero, and u'+v' = u+v,
t' = t. Then u and u' are positive eigenfunctions of the same irreducible operator, so u' = λu, and likewise v' = μv, with (λ−1)u = (1−μ)v.
Either λ = μ = 1, or v = ku. In the latter case w = u+v satisfies aw = tw and bw = tw with t = 1/(1−w), so w = ū = v̄, which is excluded.

**Step 2: a coexistence equilibrium (u,v) forces mutual invasibility.** Suppose r(T_v S_ū) ≤ 1. With t' = g(ū), the operator
t'^{-1/2} b t'^{-1/2} is compact and self-adjoint in L²(π); its eigenfunctions are continuous, so its spectral radius is r(T_v S_ū) ≤ 1, so ∫ π v (bv − t'v) ≤ 0, that is

    ∫ π (t−t') v² ≤ 0.                                                           (3)

Add (2) for the pair (u, ū) to (3): ∫ π (t'−t) [ (ū−u)|ū−u| − v² ] ≤ 0. Now t'−t has the sign of ū−u−v, and so does the bracket.
So ū = u+v and t = t'. As au = tu and aū = tū, u = λū and v = (1−λ)ū, whence bū = tū and v̄ = ū: excluded. Exchanging the species gives the other half.
(ū exists since r(a) > 1.)

**Step 3: at least one species invades.** If neither does, the argument of (3) with v̄ and with ū gives
∫ π v̄² (g(v̄)−g(ū)) ≤ 0 and ∫ π ū² (g(ū)−g(v̄)) ≤ 0. The sum is ∫ π (v̄²−ū²)(g(v̄)−g(ū)) ≤ 0 with a non-negative integrand, so ū = v̄: excluded.

**Step 4: convergence.** For small α > 0 put m = (1+α)ū and n = (1+α)v̄, both < 1. Every solution with u₀, v₀ ≠ 0
satisfies u ≤ m and v ≤ n after some time (comparison with the single-species equations) and is then bounded below by positive constants.

*(i)* For α small, r(b S_m) > 1. Let ψ > 0 be an eigenfunction, (1−m) bψ = ρψ, ρ > 1. For small ε, at the point (m, εψ),
∂t u < 0, and ∂t v = σεψ(ρ−1−ε bψ) > 0. By (F2) the solution from (m, εψ) decreases in the order, so it converges pointwise. By dominated
convergence the limit is an equilibrium, continuous, and by Dini the convergence is uniform. Its v component is ≥ εψ.
Symmetrically, the solution from (δφ, n) increases to an equilibrium with u ≥ δφ. For small δ and ε, (δφ, n) ≤ (m, εψ),
so both limits are coexistence equilibria. By Step 1 they coincide, and a given solution lies between the two after some time, once ε and δ are small enough.

*(ii)* By Step 3, u invades v̄. The solution from (δφ, n) increases to an equilibrium with u > 0. By Step 2 this is not a coexistence
equilibrium, so it is (ū, 0). A given solution with v₀ ≠ 0 is eventually above (δφ, n), for small δ, so liminf u ≥ ū and v → 0 uniformly, while limsup u ≤ ū. If v₀ = 0 this is the single-species result. ∎

**Proposition 3 [P].** Without (R): if r(T_u S_v̄) > 1 and r(T_v S_ū) > 1, a coexistence equilibrium exists. There are a smallest and a
largest one for the order of (F2), and every solution with u₀, v₀ ≠ 0 is asymptotically between them.
*Proof.* Step 4 (i) up to the use of Step 1 does not use (R). Let (u,v) be any coexistence
equilibrium. Then u ≤ ū and v ≤ v̄, hence v ≥ (1−ū−v) bv and v ≥ ṽ, where ṽ > 0 is the unique positive solution of ṽ = (1−ū−ṽ) bṽ; it exists because
r(T_v S_ū) > 1. In the same way u ≥ ũ > 0 with ũ independent of (u,v). So one choice of small ε and δ puts every coexistence equilibrium between (δφ, n) and
(m, εψ), hence between the two limits, which are therefore the smallest and the largest and do not depend on α, ε, δ. ∎

## 4. Prior work, and what is not claimed

With finitely many habitats the model is the networked bivirus SIS model.

- **A counterexample was known.** Anderson and Ye, [arXiv:2210.11044](https://arxiv.org/abs/2210.11044), Example 2, give two 4×4 matrices with one stable and one
  unstable single-virus equilibrium and two coexistence equilibria, one of them stable [C]. Read in the present model, it already contradicts
  the finite version of the conjecture. The matrices are not symmetric and one entry is 0. The same point is made in words in [arXiv:2111.06538](https://arxiv.org/abs/2111.06538) [C].
- **Doshi, Mallick and Eun**, [arXiv:2104.10872](https://arxiv.org/abs/2104.10872) v1 [C; the INFOCOM version was not compared], state for graphs with homogeneous
  rates that one-sided invasibility implies global convergence to (x*, 0). In the appendix, the increasing solution started near (0, y*) is taken to converge to
  (x*, 0) as soon as (x*, 0) is stable; we did not find there an argument excluding that it stops at a coexistence equilibrium. This is what happens in
  Theorem 1, where the invader is v and their (0, y*) corresponds to (ū, 0): the solution started at ((1+α)ū, εψ), with v rare, is monotone (v increases, u decreases)
  and, for ε small, stays above E1 for the order of (F2), that is u ≥ u(E1) and v ≤ v(E1). Its limit is therefore a coexistence equilibrium, not (0, v̄). A footnote extends the results to weighted symmetric matrices with
  node-dependent recovery rates; Theorem 1 is in that setting and contradicts this extension. Step 2 of Theorem 2 supplies the missing
  argument for symmetric matrices and homogeneous rates, so their statement is correct in that case (their strict hypothesis on the invader already excludes the degenerate case; if one virus cannot survive alone, the result is standard). They also write that the coexistence equilibrium
  "may or may not be unique"; Step 1 shows that it is unique in that case, except when x* = y*. The same statement is repeated for nonlinear rates in
  [arXiv:2210.05083](https://arxiv.org/abs/2210.05083), which we do not treat. Their coexistence theorem contains Proposition 3 for graphs with homogeneous rates.
- Ye, Anderson and Liu, [arXiv:2111.07507](https://arxiv.org/abs/2111.07507) [C]: for two nodes, at most two isolated coexistence equilibria; their examples have none, one, or a line of them. Their
  case 2 shows bistability for non-symmetric networks, which Theorem 2 excludes under (R).
- Sahneh and Scoglio, [arXiv:1308.4880](https://arxiv.org/abs/1308.4880) [S, skimmed]: survival and winning thresholds for undirected layers and homogeneous rates.
- Bai and Li, [arXiv:1704.02728](https://arxiv.org/abs/1704.02728) [S, partly read]: Lotka-Volterra competition with symmetric nonlocal dispersal. For ordered equilibria they use the same weight
  (u−u*)²/(uu*) and the same symmetrization as in (1)-(2). The technique is therefore not new; here it is used without assuming an order.
- S. Kang, [zenodo 25595395](https://doi.org/10.5281/zenodo.25595395), 24 December 2026 [S, abstract]: another model of competition for patches.
- Searched on 31 December 2026: arXiv, OpenAlex (with Zenodo records), GitHub code search, the Left to Solve repository, web search. We found no proof of
  uniqueness for symmetric matrices and no text answering the preprint's conjecture by name. This is not a proof of priority.

**Weakest point.** Priority on Theorem 2 in the large bivirus literature, of which only part was read, and our reading of the appendix of arXiv:2104.10872. For the mathematics, Step 2 carries the result: if it failed, (ii) would fail.
**What would change our mind.** A reversible system with one-sided invasibility and a coexistence equilibrium. In 1,358 random reversible systems (2 to 6 habitats) none was found.
**Open question.** Whether the conjecture holds when both species have the same kernel and differ only in their extinction rates.

## 5. Reproduce

    python3 verify.py

Needs numpy, takes about 30 seconds, and ends with `ALL CHECKS PASSED`. The equilibria, their stability, the invasion signs and the trap are checked in exact fractions; trajectories and random tests are in floating point (seed fixed). None of the authors cited has been contacted.

    lean Coexistence.lean

Lean 4.33.0, core library only, a few seconds, no `sorry`. It checks, for finitely many habitats and over any ordered field, inequalities (1) to (3) and the main
conclusions of Steps 1 to 3 (Step 1: equal total occupancy; Step 2: ū = u+v; Step 3: ū = v̄; what follows from these is in the text), and the numbers of Theorem 1 over the rationals. It does not cover the differential equations, convergence, Proposition 3, or
the continuous model; the header of the file lists exactly what is left to the text.
