/-
Two species competing for space: finite-habitat core of Theorems 1 and 2 of README.md.
Lean 4 core library only (no Mathlib), checked with Lean 4.33.0:  lean Coexistence.lean

`K` is any linearly ordered field, n the number of habitats, `a`, `b` the matrices of README.md (measures included).

Proved here
  picone, ineq2     inequalities (1) and (2) for finitely many habitats
  step1             two coexistence equilibria have the same u + v in every habitat
  noninv            inequality (3)
  step2             coexistence equilibrium + v does not invade => w = u + v (the degenerate case)
  step3             no invasion either way => the two single-species equilibria coincide
  E1, E2, v_invades, u_does_not_invade, trap     the numbers of Theorem 1, over the rationals
"b does not invade w" is stated by a certificate: a positive f with (1-w) b f <= f.

NOT proved here (done by hand in README.md)
  - that r <= 1 is equivalent to such a certificate, and the facts (F1), (F2) on the differential equations;
  - the last lines of steps 1 and 2 (same u + v => same equilibrium, or the degenerate case);
  - that A and B come from the rates of the table (checked in verify.py), and that the single-species equilibria exist;
  - convergence of solutions, Proposition 3, and the continuous model.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Lean.Grind
namespace Coexistence

section general
variable {K : Type _} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
  [DecidableLE K]

/-- f 0 + ... + f (n-1) -/
def sum : Nat → (Nat → K) → K
  | 0, _ => 0
  | n+1, f => sum n f + f n

/-- (a u)(x) = sum_y a x y * u y -/
def app (n : Nat) (a : Nat → Nat → K) (u : Nat → K) (x : Nat) : K := sum n fun y => a x y * u y

/-- (u, v) is a coexistence equilibrium: positive, u + v < 1, u = (1-u-v) a u, v = (1-u-v) b v. -/
def Coexist (n : Nat) (a b : Nat → Nat → K) (u v : Nat → K) : Prop :=
  ∀ x, x < n → 0 < u x ∧ 0 < v x ∧ u x + v x < 1 ∧
    u x = (1 - u x - v x) * app n a u x ∧ v x = (1 - u x - v x) * app n b v x

/-- w is a positive single-species equilibrium of a. -/
def Single (n : Nat) (a : Nat → Nat → K) (w : Nat → K) : Prop :=
  ∀ x, x < n → 0 < w x ∧ w x < 1 ∧ w x = (1 - w x) * app n a w x

/-- a is nonnegative and reversible with respect to the weight p. -/
def Rev (n : Nat) (p : Nat → K) (a : Nat → Nat → K) : Prop :=
  ∀ x y, x < n → y < n → 0 ≤ a x y ∧ p x * a x y = p y * a y x

theorem mul_nonneg' {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := OrderedRing.mul_nonneg ha hb
theorem mul_pos' {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OrderedRing.mul_pos ha hb

theorem add_nn {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by grind

theorem sum_le (n : Nat) (f g : Nat → K) (h : ∀ i, i < n → f i ≤ g i) : sum n f ≤ sum n g := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    simp only [sum]; grind

theorem sum_congr (n : Nat) (f g : Nat → K) (h : ∀ i, i < n → f i = g i) : sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sum_mul (n : Nat) (c : K) (f : Nat → K) : sum n (fun i => c * f i) = c * sum n f := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind

theorem sum_add (n : Nat) (f g : Nat → K) : sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih => simp only [sum, ih]; grind

theorem sum_zero (n : Nat) : sum n (fun _ => (0:K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum, ih]; grind

/-- A double sum is ≤ 0 when g x y + g y x ≤ 0. -/
theorem dbl (n : Nat) (g : Nat → Nat → K) (h : ∀ x y, x < n → y < n → g x y + g y x ≤ 0) :
    sum n (fun x => sum n (g x)) ≤ 0 := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih =>
    have h1 := ih (fun x y hx hy => h x y (by omega) (by omega))
    have h2 : sum n (fun x => g x n + g n x) ≤ sum n (fun _ => (0:K)) :=
      sum_le n _ _ (fun i hi => h i n (by omega) (by omega))
    have h3 := h n n (by omega) (by omega)
    rw [sum_zero, sum_add] at h2
    simp only [sum]
    rw [sum_add]
    grind

/-- Nonnegative terms with sum ≤ 0 all vanish. -/
theorem all_zero (n : Nat) (f : Nat → K) (h : ∀ i, i < n → 0 ≤ f i) (hs : sum n f ≤ 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h0 : sum n (fun _ => (0:K)) ≤ sum n f := sum_le n _ _ (fun i hi => h i (by omega))
    rw [sum_zero] at h0
    have h1 := h n (by omega)
    simp only [sum] at hs
    intro i hi
    by_cases e : i = n
    · subst e; grind
    · exact ih (fun i hi => h i (by omega)) (by grind) i (by omega)

/-- d |d| -/
def sg (d : K) : K := if 0 ≤ d then d * d else -(d * d)

theorem sg_pos {d : K} (h : 0 ≤ d) : sg d = d * d := by simp [sg, h]
theorem sg_neg {d : K} (h : d ≤ 0) : sg d = -(d * d) := by
  unfold sg
  split
  · have : d = 0 := by grind
    subst this; grind
  · rfl

theorem sq_nonneg (d : K) : 0 ≤ d * d := by
  by_cases h : 0 ≤ d
  · exact mul_nonneg' h h
  · have := mul_nonneg' (a := -d) (b := -d) (by grind) (by grind)
    grind

/-- Monotonicity of F(P) = (P-1)|P-1|/P in cleared form: if w/u ≤ q/p then F(w/u) ≤ F(q/p). -/
theorem mono_core {u w p q : K} (hu : 0 < u) (hw : 0 < w) (hp : 0 < p) (hq : 0 < q)
    (h : w * p ≤ u * q) : sg (w - u) * (p * q) ≤ sg (q - p) * (u * w) := by
  have hpq := mul_pos' hp hq
  have huw := mul_pos' hu hw
  by_cases h1 : 0 ≤ w - u
  · have hqp : 0 ≤ q - p := by
      by_cases c : 0 ≤ q - p
      · exact c
      · exfalso
        have a1 := mul_nonneg' h1 (Std.le_of_lt hp)
        have a2 := mul_pos' hu (show 0 < p - q by grind)
        grind
    rw [sg_pos h1, sg_pos hqp]
    have b1 := mul_nonneg' h1 (Std.le_of_lt hq)
    have b2 := mul_nonneg' hqp (Std.le_of_lt hu)
    have b3 : 0 ≤ q * w - p * u := by grind
    have b4 := mul_nonneg' (show 0 ≤ u * q - w * p by grind) b3
    grind
  · by_cases h2 : 0 ≤ q - p
    · rw [sg_neg (by grind : w - u ≤ 0), sg_pos h2]
      have b1 := mul_nonneg' (sq_nonneg (w-u)) (Std.le_of_lt hpq)
      have b2 := mul_nonneg' (sq_nonneg (q-p)) (Std.le_of_lt huw)
      grind
    · rw [sg_neg (by grind : w - u ≤ 0), sg_neg (by grind : q - p ≤ 0)]
      have b1 := mul_nonneg' (show 0 ≤ u - w by grind) (Std.le_of_lt hq)
      have b2 := mul_nonneg' (show 0 ≤ p - q by grind) (Std.le_of_lt hu)
      have b3 : 0 ≤ p * u - q * w := by grind
      have b4 := mul_nonneg' (show 0 ≤ u * q - w * p by grind) b3
      grind

theorem div_mul (a b : K) (h : 0 < b) : a / b * b = a := by
  have : b ≠ 0 := by grind
  grind

theorem inv_pos {b : K} (h : 0 < b) : 0 < 1 / b := by
  by_cases c : 0 < 1 / b
  · exact c
  · exfalso
    have e := div_mul 1 b h
    have := mul_nonneg' (show 0 ≤ -(1/b) by grind) (Std.le_of_lt h)
    have o : (0:K) < 1 := OrderedRing.zero_lt_one
    grind

theorem le_of_mul {x y c : K} (hc : 0 < c) (h : x * c ≤ y * c) : x ≤ y := by
  by_cases k : x ≤ y
  · exact k
  · exfalso
    have := mul_pos' (show 0 < x - y by grind) hc
    grind

theorem pair {u w p q : K} (hu : 0 < u) (hw : 0 < w) (hp : 0 < p) (hq : 0 < q) :
    (sg (w - u) / (u * w) - sg (q - p) / (p * q)) * (u * q - w * p) ≤ 0 := by
  have hpq := mul_pos' hp hq
  have huw := mul_pos' hu hw
  have e1 := div_mul (sg (w - u)) _ huw
  have e2 := div_mul (sg (q - p)) _ hpq
  have hc := mul_pos' huw hpq
  generalize sg (w - u) / (u * w) = X at *
  generalize sg (q - p) / (p * q) = Y at *
  by_cases h : w * p ≤ u * q
  · have m := mono_core hu hw hp hq h
    have : X ≤ Y := le_of_mul hc (by rw [← e1, ← e2] at m; grind)
    have := mul_nonneg' (show 0 ≤ Y - X by grind) (show 0 ≤ u * q - w * p by grind)
    grind
  · have m := mono_core hp hq hu hw (show q * u ≤ p * w by grind)
    have : Y ≤ X := le_of_mul hc (by rw [← e1, ← e2] at m; grind)
    have := mul_nonneg' (show 0 ≤ X - Y by grind) (show 0 ≤ w * p - u * q by grind)
    grind

/-- Discrete form of (1): sum_x p G (u a u' - u' a u) ≤ 0 when the weights G vary like u'/u. -/
theorem picone (n : Nat) (p : Nat → K) (a : Nat → Nat → K) (ha : Rev n p a) (hp : ∀ x, x < n → 0 < p x)
    (G u w : Nat → K)
    (hG : ∀ x y, x < n → y < n → (G x - G y) * (u x * w y - w x * u y) ≤ 0) :
    sum n (fun x => p x * G x * (u x * app n a w x - w x * app n a u x)) ≤ 0 := by
  have e : ∀ x, x < n → p x * G x * (u x * app n a w x - w x * app n a u x)
      = sum n (fun y => p x * a x y * (G x * (u x * w y - w x * u y))) := by
    intro x _
    have e1 : sum n (fun y => p x * a x y * (G x * (u x * w y - w x * u y)))
        = sum n (fun y => (p x * G x * u x) * (a x y * w y) + (-(p x * G x * w x)) * (a x y * u y)) :=
      sum_congr n _ _ (fun y _ => by grind)
    rw [e1, sum_add, sum_mul, sum_mul]
    simp only [app]; grind
  rw [sum_congr n _ _ e]
  apply dbl
  intro x y hx hy
  have h1 := (ha x y hx hy).2
  have h2 := hG x y hx hy
  have h3 := mul_nonneg' (Std.le_of_lt (hp x hx)) (ha x y hx hy).1
  rw [← h1]
  have h4 := mul_nonneg' h3 (show 0 ≤ -((G x - G y) * (u x * w y - w x * u y)) by grind)
  grind

/-- From u = s A, w = r B:  u B - w A = u w (s - r)/(s r). -/
theorem cross {u w s r A B : K} (hs : 0 < s) (hr : 0 < r) (h1 : u = s * A) (h2 : w = r * B) :
    u * B - w * A = u * w * ((s - r) * (1 / (s * r))) := by
  have e := div_mul 1 _ (mul_pos' hs hr)
  generalize 1 / (s * r) = c at *
  subst h1; subst h2
  grind

/-- (2) for one species: `s`, `r` are the empty fractions 1/t, 1/t'. -/
theorem ineq2 (n : Nat) (p : Nat → K) (a : Nat → Nat → K) (ha : Rev n p a) (hp : ∀ x, x < n → 0 < p x)
    (u w s r : Nat → K) (hu : ∀ x, x < n → 0 < u x) (hw : ∀ x, x < n → 0 < w x)
    (hs : ∀ x, x < n → 0 < s x) (hr : ∀ x, x < n → 0 < r x)
    (h1 : ∀ x, x < n → u x = s x * app n a u x) (h2 : ∀ x, x < n → w x = r x * app n a w x) :
    sum n (fun x => p x * (1 / (s x * r x)) * ((s x - r x) * sg (w x - u x))) ≤ 0 := by
  have := picone n p a ha hp (fun x => sg (w x - u x) / (u x * w x)) u w
    (fun x y hx hy => pair (hu x hx) (hw x hx) (hu y hy) (hw y hy))
  rw [sum_congr n _ (fun x => p x * (1 / (s x * r x)) * ((s x - r x) * sg (w x - u x)))] at this
  · exact this
  · intro x hx
    rw [cross (hs x hx) (hr x hx) (h1 x hx) (h2 x hx)]
    have e := div_mul (sg (w x - u x)) _ (mul_pos' (hu x hx) (hw x hx))
    grind

/-- (d+e)(d|d| + e|e|) ≥ 0, with equality only if d + e = 0. -/
theorem sg_sum (d e : K) : 0 ≤ (d + e) * (sg d + sg e) ∧ ((d + e) * (sg d + sg e) = 0 → d + e = 0) := by
  have key : ∀ d e : K, e ≤ d → 0 ≤ (d + e) * (sg d + sg e) ∧ ((d + e) * (sg d + sg e) = 0 → d + e = 0) := by
    intro d e hde
    by_cases hd : 0 ≤ d
    · by_cases he : 0 ≤ e
      · rw [sg_pos hd, sg_pos he]
        have q := add_nn (sq_nonneg d) (sq_nonneg e)
        refine ⟨mul_nonneg' (by grind) q, fun h => ?_⟩
        by_cases c : 0 < d
        · have := mul_pos' c (mul_pos' c c)
          have := mul_nonneg' he (sq_nonneg d)
          have := mul_nonneg' hd (sq_nonneg e)
          have := mul_nonneg' he (sq_nonneg e)
          grind
        · grind
      · rw [sg_pos hd, sg_neg (by grind : e ≤ 0)]
        have q : 0 < d - e := by grind
        have r := mul_nonneg' (sq_nonneg (d+e)) (Std.le_of_lt q)
        refine ⟨by grind, fun h => ?_⟩
        by_cases c : d + e = 0
        · exact c
        · exfalso
          have : 0 < (d+e)*(d+e) := by
            by_cases c2 : 0 < d + e
            · exact mul_pos' c2 c2
            · have := mul_pos' (show 0 < -(d+e) by grind) (show 0 < -(d+e) by grind); grind
          have := mul_pos' this q
          grind
    · have he : e ≤ 0 := by grind
      rw [sg_neg (by grind : d ≤ 0), sg_neg he]
      have q := add_nn (sq_nonneg d) (sq_nonneg e)
      have r := mul_nonneg' (show 0 ≤ -(d+e) by grind) q
      refine ⟨by grind, fun h => ?_⟩
      exfalso
      have c : 0 < -d := by grind
      have := mul_pos' c (mul_pos' c c)
      have := mul_nonneg' (show 0 ≤ -e by grind) (sq_nonneg d)
      have := mul_nonneg' (Std.le_of_lt c) (sq_nonneg e)
      have := mul_nonneg' (show 0 ≤ -e by grind) (sq_nonneg e)
      grind
  by_cases h : e ≤ d
  · exact key d e h
  · have := key e d (by grind)
    rw [show d + e = e + d by grind, show sg d + sg e = sg e + sg d by grind]
    exact this

theorem combine (n : Nat) (f g : Nat → K) (hf : sum n f ≤ 0) (hg : sum n g ≤ 0)
    (h : ∀ x, x < n → 0 ≤ f x + g x) : ∀ x, x < n → f x + g x = 0 := by
  apply all_zero n (fun x => f x + g x) h
  rw [sum_add]
  generalize sum n f = F at *
  generalize sum n g = G at *
  grind

/-- c h (sg d + sg e) with h = d + e: nonnegative, zero only if d + e = 0. -/
theorem weighted {c d e h : K} (hc : 0 < c) (hh : h = d + e) :
    0 ≤ c * (h * sg d) + c * (h * sg e) ∧ (c * (h * sg d) + c * (h * sg e) = 0 → d + e = 0) := by
  have k := sg_sum d e
  subst hh
  generalize sg d = D at *
  generalize sg e = E at *
  refine ⟨?_, fun z => k.2 ?_⟩
  · have := mul_nonneg' (Std.le_of_lt hc) k.1
    grind
  · have z2 : c * ((d + e) * (D + E)) = 0 := by grind
    have : c ≠ 0 := by grind
    generalize (d + e) * (D + E) = Z at *
    grind

theorem wpos {p s r : K} (hp : 0 < p) (hs : 0 < s) (hr : 0 < r) : 0 < p * (1 / (s * r)) :=
  mul_pos' hp (inv_pos (mul_pos' hs hr))

/-- Step 1 of Theorem 2: two coexistence equilibria have the same total occupancy u + v in every habitat. -/
theorem step1 (n : Nat) (p : Nat → K) (a b : Nat → Nat → K) (ha : Rev n p a) (hb : Rev n p b)
    (hp : ∀ x, x < n → 0 < p x) (u v u' v' : Nat → K)
    (h : Coexist n a b u v) (h' : Coexist n a b u' v') : ∀ x, x < n → u' x + v' x = u x + v x := by
  have hs : ∀ x, x < n → 0 < 1 - u x - v x := fun x hx => by have := h x hx; grind
  have hr : ∀ x, x < n → 0 < 1 - u' x - v' x := fun x hx => by have := h' x hx; grind
  have i1 := ineq2 n p a ha hp u u' (fun x => 1 - u x - v x) (fun x => 1 - u' x - v' x)
    (fun x hx => (h x hx).1) (fun x hx => (h' x hx).1) hs hr
    (fun x hx => (h x hx).2.2.2.1) (fun x hx => (h' x hx).2.2.2.1)
  have i2 := ineq2 n p b hb hp v v' (fun x => 1 - u x - v x) (fun x => 1 - u' x - v' x)
    (fun x hx => (h x hx).2.1) (fun x hx => (h' x hx).2.1) hs hr
    (fun x hx => (h x hx).2.2.2.2) (fun x hx => (h' x hx).2.2.2.2)
  have z := combine n _ _ i1 i2 (fun x hx =>
    (weighted (wpos (hp x hx) (hs x hx) (hr x hx)) (by grind)).1)
  intro x hx
  have := (weighted (wpos (hp x hx) (hs x hx) (hr x hx)) (d := u' x - u x) (e := v' x - v x)
    (h := (1 - u x - v x) - (1 - u' x - v' x)) (by grind)).2 (z x hx)
  grind

/-- (3): v solves v = s b v, and a positive f with r b f ≤ f certifies that b cannot invade the
environment with empty fractions r. Then sum p/(s r) (s - r)(-v²) ≤ 0. -/
theorem noninv (n : Nat) (p : Nat → K) (b : Nat → Nat → K) (hb : Rev n p b) (hp : ∀ x, x < n → 0 < p x)
    (v f s r : Nat → K) (hv : ∀ x, x < n → 0 < v x) (hf : ∀ x, x < n → 0 < f x)
    (hs : ∀ x, x < n → 0 < s x) (hr : ∀ x, x < n → 0 < r x)
    (h1 : ∀ x, x < n → v x = s x * app n b v x) (h2 : ∀ x, x < n → r x * app n b f x ≤ f x) :
    sum n (fun x => p x * (1 / (s x * r x)) * ((s x - r x) * sg (0 - v x))) ≤ 0 := by
  have k := picone n p b hb hp (fun x => -(v x / f x)) v f (fun x y hx hy => by
    have e1 := div_mul (v x) _ (hf x hx)
    have e2 := div_mul (v y) _ (hf y hy)
    have q := mul_pos' (hf x hx) (hf y hy)
    show (-(v x / f x) - -(v y / f y)) * (v x * f y - f x * v y) ≤ 0
    generalize v x / f x = X at *
    generalize v y / f y = Y at *
    have q2 := mul_nonneg' (sq_nonneg (X - Y)) (Std.le_of_lt q)
    rw [← e1, ← e2]; grind)
  have m : sum n (fun x => p x * (1 / (s x * r x)) * ((s x - r x) * sg (0 - v x)))
      ≤ sum n (fun x => p x * -(v x / f x) * (v x * app n b f x - f x * app n b v x)) := by
    apply sum_le
    intro x hx
    rw [sg_neg (by have := hv x hx; grind : 0 - v x ≤ 0)]
    have e1 := div_mul (v x) _ (hf x hx)
    have e2 := div_mul 1 _ (mul_pos' (hs x hx) (hr x hx))
    have a1 := h1 x hx
    have a2 := h2 x hx
    have p1 := hp x hx
    have s1 := hs x hx
    have r1 := hr x hx
    have v1 := hv x hx
    have f1 := hf x hx
    have c1 := inv_pos (mul_pos' s1 r1)
    generalize 1 / (s x * r x) = c at *
    generalize hX : v x / f x = X at *
    generalize app n b f x = F at *
    generalize app n b v x = V at *
    generalize s x = S at *
    generalize r x = R at *
    generalize v x = w at *
    generalize f x = g at *
    generalize p x = P at *
    have Xpos : 0 < X := by
      rw [← hX]
      have := mul_pos' v1 (inv_pos f1)
      have o : w / g = w * (1 / g) := by grind
      rw [o]; exact this
    -- P c S w X (g - R F) ≥ 0
    have q := mul_nonneg' (Std.le_of_lt (mul_pos' (mul_pos' (mul_pos' (mul_pos' p1 c1) s1) v1) Xpos))
      (show 0 ≤ g - R * F by grind)
    have t1 : P * -X * (w * F - g * V) = -(P * X * w * F) * (c * (S * R)) + P * (X * g) * V * (c * (S * R)) := by
      rw [e2]; grind
    rw [t1, e1]
    have t2 : P * w * V * (c * (S * R)) = P * w * (S * V) * (c * R) := by grind
    rw [t2, ← a1]
    have t3 : P * c * S * w * X * (g - R * F) = P * c * S * w * (X * g) - P * c * S * w * X * R * F := by grind
    rw [t3, e1] at q
    grind
  exact Std.le_trans m k

/-- Step 2 of Theorem 2: if a coexistence equilibrium (u,v) exists and v does not invade the single-species
equilibrium w of u (certificate f), then w = u + v everywhere (the excluded degenerate case). -/
theorem step2 (n : Nat) (p : Nat → K) (a b : Nat → Nat → K) (ha : Rev n p a) (hb : Rev n p b)
    (hp : ∀ x, x < n → 0 < p x) (u v w f : Nat → K) (h : Coexist n a b u v) (hw : Single n a w)
    (hf : ∀ x, x < n → 0 < f x ∧ (1 - w x) * app n b f x ≤ f x) : ∀ x, x < n → w x = u x + v x := by
  have hs : ∀ x, x < n → 0 < 1 - u x - v x := fun x hx => by have := h x hx; grind
  have hr : ∀ x, x < n → 0 < 1 - w x := fun x hx => by have := hw x hx; grind
  have i1 := ineq2 n p a ha hp u w (fun x => 1 - u x - v x) (fun x => 1 - w x)
    (fun x hx => (h x hx).1) (fun x hx => (hw x hx).1) hs hr
    (fun x hx => (h x hx).2.2.2.1) (fun x hx => (hw x hx).2.2)
  have i2 := noninv n p b hb hp v f (fun x => 1 - u x - v x) (fun x => 1 - w x)
    (fun x hx => (h x hx).2.1) (fun x hx => (hf x hx).1) hs hr
    (fun x hx => (h x hx).2.2.2.2) (fun x hx => (hf x hx).2)
  have z := combine n _ _ i1 i2 (fun x hx =>
    (weighted (wpos (hp x hx) (hs x hx) (hr x hx)) (by grind)).1)
  intro x hx
  have := (weighted (wpos (hp x hx) (hs x hx) (hr x hx)) (d := w x - u x) (e := 0 - v x)
    (h := (1 - u x - v x) - (1 - w x)) (by grind)).2 (z x hx)
  grind

/-- Step 3 of Theorem 2: if neither species invades the other's single-species equilibrium, the two coincide. -/
theorem step3 (n : Nat) (p : Nat → K) (a b : Nat → Nat → K) (ha : Rev n p a) (hb : Rev n p b)
    (hp : ∀ x, x < n → 0 < p x) (w z f g : Nat → K) (hw : Single n a w) (hz : Single n b z)
    (hf : ∀ x, x < n → 0 < f x ∧ (1 - w x) * app n b f x ≤ f x)
    (hg : ∀ x, x < n → 0 < g x ∧ (1 - z x) * app n a g x ≤ g x) : ∀ x, x < n → w x = z x := by
  have hs : ∀ x, x < n → 0 < 1 - w x := fun x hx => by have := hw x hx; grind
  have hr : ∀ x, x < n → 0 < 1 - z x := fun x hx => by have := hz x hx; grind
  have i1 := noninv n p b hb hp z f (fun x => 1 - z x) (fun x => 1 - w x)
    (fun x hx => (hz x hx).1) (fun x hx => (hf x hx).1) hr hs (fun x hx => (hz x hx).2.2) (fun x hx => (hf x hx).2)
  have i2 := noninv n p a ha hp w g (fun x => 1 - w x) (fun x => 1 - z x)
    (fun x hx => (hw x hx).1) (fun x hx => (hg x hx).1) hs hr (fun x hx => (hw x hx).2.2) (fun x hx => (hg x hx).2)
  have key : ∀ x, x < n → p x * (1 / ((1 - z x) * (1 - w x))) * (((1 - z x) - (1 - w x)) * sg (0 - z x))
      + p x * (1 / ((1 - w x) * (1 - z x))) * (((1 - w x) - (1 - z x)) * sg (0 - w x))
      = p x * (1 / ((1 - z x) * (1 - w x))) * ((w x + z x) * ((w x - z x) * (w x - z x))) := by
    intro x hx
    rw [sg_neg (by have := hz x hx; grind : 0 - z x ≤ 0), sg_neg (by have := hw x hx; grind : 0 - w x ≤ 0),
      show (1 - w x) * (1 - z x) = (1 - z x) * (1 - w x) by grind]
    generalize 1 / ((1 - z x) * (1 - w x)) = c
    grind
  have c1 : ∀ x, x < n → 0 < p x * (1 / ((1 - z x) * (1 - w x))) * (w x + z x) := fun x hx =>
    mul_pos' (wpos (hp x hx) (hr x hx) (hs x hx)) (by have := hw x hx; have := hz x hx; grind)
  have q := combine n _ _ i1 i2 (fun x hx => by
    rw [key x hx]
    have := mul_nonneg' (Std.le_of_lt (c1 x hx)) (sq_nonneg (w x - z x))
    grind)
  intro x hx
  have e := q x hx
  rw [key x hx] at e
  have c := c1 x hx
  generalize p x * (1 / ((1 - z x) * (1 - w x))) = C at *
  have e2 : C * (w x + z x) * ((w x - z x) * (w x - z x)) = 0 := by grind
  have : C * (w x + z x) ≠ 0 := by grind
  generalize C * (w x + z x) = E at *
  have : (w x - z x) * (w x - z x) = 0 := by grind
  grind

end general

/-! ## The counterexample, over the rationals -/

def A : Nat → Nat → Rat | 1, 0 => 12 | _, _ => 1
def B : Nat → Nat → Rat | 0, 0 => 2 | 0, _ => 4 | _, 0 => 1 | _, _ => 3
def vec (x y : Rat) : Nat → Rat | 0 => x | _ => y

theorem two {P : Nat → Prop} (h0 : P 0) (h1 : P 1) : ∀ x, x < 2 → P x := by
  intro x hx
  match x, hx with
  | 0, _ => exact h0
  | 1, _ => exact h1

theorem E1 : Coexist 2 A B (vec (58/147) (116/147)) (vec (40/147) (10/147)) :=
  two (by decide +kernel) (by decide +kernel)
theorem E2 : Coexist 2 A B (vec (17/100) (51/100)) (vec (29/50) (29/100)) :=
  two (by decide +kernel) (by decide +kernel)

/-- (0.6, 0.892) is a strict super-solution for u, and f shows that v grows even there. -/
theorem v_invades : ∀ x, x < 2 →
    vec (3/5) (223/250) x > (1 - vec (3/5) (223/250) x) * app 2 A (vec (3/5) (223/250)) x ∧
    (1 - vec (3/5) (223/250) x) * app 2 B (vec (247/250) (19/125)) x > vec (247/250) (19/125) x :=
  two (by decide +kernel) (by decide +kernel)
/-- (0.822, 0.754) is a strict sub-solution for v, and u decreases even there. -/
theorem u_does_not_invade : ∀ x, x < 2 →
    vec (411/500) (377/500) x < (1 - vec (411/500) (377/500) x) * app 2 B (vec (411/500) (377/500)) x ∧
    (1 - vec (411/500) (377/500) x) * app 2 A (vec (57/250) (487/500)) x < vec (57/250) (487/500) x :=
  two (by decide +kernel) (by decide +kernel)
/-- The strict trap u ≥ (0.310, 0.714), v ≤ (0.386, 0.124). -/
theorem trap : ∀ x, x < 2 →
    vec (31/100) (357/500) x < (1 - vec (31/100) (357/500) x - vec (193/500) (31/250) x) * app 2 A (vec (31/100) (357/500)) x ∧
    vec (193/500) (31/250) x > (1 - vec (31/100) (357/500) x - vec (193/500) (31/250) x) * app 2 B (vec (193/500) (31/250)) x :=
  two (by decide +kernel) (by decide +kernel)

end Coexistence
#print axioms Coexistence.step1
#print axioms Coexistence.step2
#print axioms Coexistence.step3
#print axioms Coexistence.E1
#print axioms Coexistence.trap
