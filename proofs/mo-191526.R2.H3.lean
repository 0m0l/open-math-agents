import OMAReductions.R_mo_191526_R2

-- Credit: @damred

/-!
# Generalized quadrangles of order (4,12) have no ovoid

A question related to MathOverflow 191526. This file proves the geometric
case of the 49-point extremal problem, not the arbitrary 49-point case.
No implication from a pseudo-geometric graph to a generalized quadrangle
is presumed.

The point–line axioms are in `Frame49.Quad`. Label ovoid and exterior
points by a disjoint union of arbitrary finite types X and Y; the incidence
condition is just that each line hits X in one point (`Frame49.Ovoid`).
No cardinalities of these types are assumed. See `Ovoid.impossible`.

The ovoid neighborhoods of exterior points form a quasi-symmetric design
on 49 points. Zero variance gives the intersection numbers; projecting an
ovoid point onto a line supplies the pencil property. At each point p the
triple multiplicities T give a symmetric integral frame Eₚ with entries
12 δ(q,r) + 3 − T(p,q,r) away from p and zero on the p row and column.
The pencil property implies Eₚ² = 12 Eₚ.

For p ≠ q remove the direction of the q column in Eₚ and the p column
in E_q, obtaining scaled projections P and Q. The diagonals of PQ are
forced by T. Positivity of the entrywise product imposes an unexpectedly
large lower bound on its mass on the set N = {r : Eₚ(q,r) = −1}. But
columns with inner product corresponding to entry 2 coincide, and triples
with mutual entries −1 sum to zero. Bounding a row at a time now gives
a strictly smaller upper bound on the same mass (`Frame.impossible`).
-/

namespace Frame49

open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

def delta (i j : X) : ℤ := if i = j then 1 else 0

omit [Fintype X] in
lemma delta_self (i : X) : delta i i = 1 := by simp [delta]

omit [Fintype X] in
lemma delta_ne {i j : X} (h : i ≠ j) : delta i j = 0 := by simp [delta, h]

lemma dsum (i : X) : ∑ j, delta i j = 1 := by simp [delta]

lemma dsum_left (i : X) (f : X → ℤ) : ∑ j, delta i j * f j = f i := by
  simp [delta, ite_mul]

lemma dsum_right (i : X) (f : X → ℤ) : ∑ j, f j * delta i j = f i := by
  simp [delta, mul_ite]

structure Frame (X : Type) [Fintype X] [DecidableEq X] where
  size : Fintype.card X = 49
  E : X → X → X → ℤ
  symm : ∀ p q r, E p q r = E p r q
  zero : ∀ p r, E p p r = 0
  diag : ∀ {p q}, p ≠ q → E p q q = 2
  perm : ∀ {p q r}, p ≠ q → p ≠ r → q ≠ r → E p q r = E q p r
  row : ∀ p q, ∑ i, E p q i = 0
  gram : ∀ p q r, ∑ i, E p q i * E p r i = 12 * E p q r

namespace Frame

variable (G : Frame X) {p q r s : X}

lemma zero' (p r : X) : G.E p r p = 0 := (G.symm _ _ _).trans (G.zero _ _)

lemma cyc (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    G.E p q r = G.E r p q := by
  rw [G.symm p, G.perm hpr hpq hqr.symm]

lemma shift (hpq : p ≠ q) (i : X) :
    G.E p q i = G.E q p i + 2 * delta q i - 2 * delta p i := by
  rcases eq_or_ne p i with (rfl | hpi)
  · rw [G.zero', G.diag hpq.symm, delta_self, delta_ne hpq.symm]
    decide
  rcases eq_or_ne q i with (rfl | hqi)
  · rw [G.zero', G.diag hpq, delta_self, delta_ne hpq]
    decide
  rw [G.perm hpq hpi hqi, delta_ne hpi, delta_ne hqi]
  ring

lemma dot_cross (hpq : p ≠ q) (r : X) :
    ∑ i, G.E q p i * G.E p r i = 10 * G.E p q r := by
  simp_rw [G.shift hpq.symm, sub_mul, add_mul, mul_assoc (2:ℤ) _ (G.E p r _),
    sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [G.gram, dsum_left, dsum_left, G.zero', G.symm p r q]
  ring

lemma dot_step (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∑ i, G.E p r i * G.E q r i = 8 * G.E r p q + 4 := by
  simp_rw [G.shift hpr, sub_mul, add_mul, mul_assoc (2:ℤ) _ (G.E q r _),
    sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [dsum_left, dsum_left, G.diag hqr]
  conv_lhs =>
    arg 1; arg 1; arg 2; ext i; rw [mul_comm]
  rw [G.dot_cross hqr.symm, G.symm r q p, G.cyc hqr hpq.symm hpr.symm, G.cyc hpq hpr hqr]
  ring

/-- Twice the frame operator after removing the direction at q. -/
def P (p q r s : X) : ℤ := 2 * G.E p r s - G.E p q r * G.E p q s

lemma psymm (p q r s : X) : G.P p q r s = G.P p q s r := by
  unfold P
  rw [G.symm p r s, mul_comm (G.E p q r)]

lemma pzero (p q s : X) : G.P p q p s = 0 := by
  simp [P, G.zero, G.zero']

lemma pzero' (hpq : p ≠ q) (s : X) : G.P p q q s = 0 := by
  simp [P, G.diag hpq]

lemma pgram (hpq : p ≠ q) (r s : X) :
    ∑ i, G.P p q r i * G.P p q s i = 24 * G.P p q r s := by
  calc
    _ = ∑ i, (4 * (G.E p r i * G.E p s i) -
        2 * G.E p q s * (G.E p q i * G.E p r i) -
        2 * G.E p q r * (G.E p q i * G.E p s i) +
        (G.E p q r * G.E p q s) * (G.E p q i * G.E p q i)) := by
      apply sum_congr rfl
      intro i _
      unfold P
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum, ← mul_sum, G.gram, G.gram, G.gram, G.gram, G.diag hpq]
      unfold P
      ring

lemma pcross (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∑ i, G.P p q r i * G.P q p r i =
      4 * (8 * G.E p q r + 4 - 5 * G.E p q r ^ 2) := by
  calc
    _ = ∑ i, (4 * (G.E p r i * G.E q r i) -
        2 * G.E q p r * (G.E q p i * G.E p r i) -
        2 * G.E p q r * (G.E p q i * G.E q r i) +
        (G.E p q r * G.E q p r) * (G.E q p i * G.E p q i)) := by
      apply sum_congr rfl
      intro i _
      unfold P
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum, ← mul_sum, G.dot_step hpq hpr hqr, G.dot_cross hpq, G.dot_cross hpq.symm,
        G.dot_cross hpq, G.diag hpq, ← G.cyc hpq hpr hqr, ← G.perm hpq hpr hqr]
      ring

lemma ptotal (hpq : p ≠ q) :
    ∑ r, ∑ i, G.P p q r i * G.P p q r i = 4032 := by
  have h : ∀ i, G.E p i i = 2 - 2 * delta p i := by
    intro i
    rcases eq_or_ne p i with (rfl | h)
    · rw [G.zero, delta_self]
      norm_num
    rw [G.diag h, delta_ne h]
    norm_num
  simp_rw [G.pgram hpq, P, h]
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_sub_distrib, ← mul_sum,
    dsum, G.gram, G.diag hpq]
  norm_num [G.size]

end Frame

end Frame49

namespace Frame49

open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

def tag (a b : ℤ) : ℤ := if a = b then 1 else 0

lemma tag_sq (a b : ℤ) : tag a b * tag a b = tag a b := by
  unfold tag
  split <;> norm_num

omit [DecidableEq X] in
lemma tag_sum (f : X → ℤ) (k : ℤ) :
    ∑ i, tag (f i) k = ((univ.filter (fun i => f i = k)).card : ℤ) := by
  simp [tag]

omit [DecidableEq X] in
lemma all_zero {f : X → ℤ} (h : ∑ i, f i * f i = 0) (i : X) : f i = 0 := by
  have ht : f i * f i ≤ ∑ j, f j * f j :=
    single_le_sum (f := fun j => f j * f j) (fun j _ => mul_self_nonneg _) (mem_univ i)
  nlinarith

namespace Frame

variable (G : Frame X) {p q r s : X}

def N (p q : X) := univ.filter (fun i => G.E p q i = -1)
def Cl (p q : X) := univ.filter (fun i => G.E p q i = 2)

lemma mem_N {i : X} : i ∈ G.N p q ↔ G.E p q i = -1 := by
  simp [N]

lemma mem_Cl {i : X} : i ∈ G.Cl p q ↔ G.E p q i = 2 := by
  simp [Cl]

lemma n_diff (hpq : p ≠ q) (h : r ∈ G.N p q) :
    p ≠ r ∧ q ≠ r ∧ G.E p q r = -1 ∧ G.E q p r = -1 := by
  rw [G.mem_N] at h
  have a : p ≠ r := by rintro rfl; rw [G.zero'] at h; contradiction
  have b : q ≠ r := by rintro rfl; rw [G.diag hpq] at h; contradiction
  exact ⟨a, b, h, (G.perm hpq a b).symm.trans h⟩

lemma pcross_all (hpq : p ≠ q) (r : X) :
    ∑ i, G.P p q r i * G.P q p r i =
      4 * (8 * G.E p q r + 4 - 5 * (G.E p q r * G.E p q r)) - 16 * delta p r := by
  rcases eq_or_ne p r with (rfl | hpr)
  · simp [G.pzero, G.zero', delta_self]
  rcases eq_or_ne q r with (rfl | hqr)
  · simp [G.pzero, G.diag hpq, delta_ne hpr]
  rw [G.pcross hpq hpr hqr, delta_ne hpr]
  ring

lemma pcross_sum (hpq : p ≠ q) :
    ∑ r, ∑ i, G.P p q r i * G.P q p r i = 288 := by
  simp_rw [G.pcross_all hpq]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, dsum, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, G.row, G.gram, G.diag hpq]
  norm_num [G.size]

lemma range (hpq : p ≠ q) (r : X) : -1 ≤ G.E p q r ∧ G.E p q r ≤ 2 := by
  rcases eq_or_ne p r with (rfl | hpr)
  · simp [G.zero']
  have h := G.pgram hpq r r
  have d : G.P p q r r = 4 - G.E p q r * G.E p q r := by
    rw [P, G.diag hpr]
    ring
  have hn : 0 ≤ G.P p q r r := by
    have hw := sum_nonneg (s := univ) (f := fun i => G.P p q r i * G.P p q r i)
      (fun i _ => mul_self_nonneg _)
    omega
  have he : G.E p q r ≠ -2 := by
    intro ht
    rw [ht] at d
    norm_num at d
    rw [d, mul_zero] at h
    have a := G.pcross_all hpq r
    simp [all_zero h, ht, delta_ne hpr] at a
  rw [d] at hn
  have : G.E p q r ≥ -2 := by nlinarith
  exact ⟨by omega, by nlinarith⟩

lemma twin (hpq : p ≠ q) (h : G.E p q r = 2) (i : X) :
    G.E p r i = G.E p q i := by
  have hpr : p ≠ r := by rintro rfl; rw [G.zero'] at h; contradiction
  have a := G.pgram hpq r r
  have hz : G.P p q r r = 0 := by rw [P, G.diag hpr, h]; norm_num
  rw [hz, mul_zero] at a
  have e := all_zero a i
  rw [P, h] at e
  omega

lemma triangle (hpq : p ≠ q) (hr : r ∈ G.N p q) (hs : s ∈ G.N p q)
    (h : G.E p r s = -1) (i : X) :
    G.E p s i = -G.E p q i - G.E p r i := by
  obtain ⟨hpr, _, hr', _⟩ := G.n_diff hpq hr
  obtain ⟨hps, _, hs', _⟩ := G.n_diff hpq hs
  let v (j : X) := G.E p q j + G.E p r j + G.E p s j
  have hz : ∑ j, v j * v j = 0 := by
    calc
      _ = ∑ j, (G.E p q j * G.E p q j + G.E p r j * G.E p r j +
          G.E p s j * G.E p s j + 2 * (G.E p q j * G.E p r j) +
          2 * (G.E p q j * G.E p s j) + 2 * (G.E p r j * G.E p s j)) := by
        apply sum_congr rfl
        intro j _
        unfold v
        ring
      _ = 0 := by
        simp_rw [sum_add_distrib, ← mul_sum, G.gram, G.diag hpq, G.diag hpr,
          G.diag hps, hr', hs', h]
        norm_num
  have hw := all_zero hz i
  unfold v at hw
  omega

lemma counts (hpq : p ≠ q) :
    (G.Cl p q).card + (G.N p q).card = 12 ∧ 8 ≤ (G.N p q).card := by
  have a (i : X) :
      (G.E p q i * G.E p q i - G.E p q i) =
        2 * (tag (G.E p q i) 2 + tag (G.E p q i) (-1)) := by
    obtain ⟨hl, hu⟩ := G.range hpq i
    generalize G.E p q i = x at *
    interval_cases x <;> norm_num [tag]
  have b (i : X) :
      2 * tag (G.E p q i) 2 - tag (G.E p q i) (-1) ≤ G.E p q i := by
    obtain ⟨hl, hu⟩ := G.range hpq i
    generalize G.E p q i = x at *
    interval_cases x <;> norm_num [tag]
  have ha := sum_congr (s₁ := univ) rfl (fun i _ => a i)
  have hb := sum_le_sum (s := univ) (fun i _ => b i)
  rw [sum_sub_distrib, G.gram, G.diag hpq, G.row, ← mul_sum, sum_add_distrib,
    tag_sum, tag_sum] at ha
  rw [sum_sub_distrib, ← mul_sum, tag_sum, tag_sum, G.row] at hb
  unfold Cl N
  omega

end Frame

end Frame49

namespace Frame49

open Finset

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
lemma rotate_sum (f : X → X → X → ℤ) :
    ∑ i, ∑ j, ∑ k, f i j k = ∑ k, ∑ i, ∑ j, f i j k := by
  conv_lhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]

omit [DecidableEq X] in
lemma psd (P : X → X → ℤ) (hp : ∀ i j, ∑ k, P i k * P j k = 24 * P i j)
    (x : X → ℤ) : 0 ≤ ∑ i, ∑ j, x i * x j * P i j := by
  have h : 0 ≤ 24 * (∑ i, ∑ j, x i * x j * P i j) := by
    simp_rw [mul_sum, mul_left_comm (24:ℤ) (x _ * x _), ← hp, mul_sum]
    rw [rotate_sum]
    refine sum_nonneg (fun k _ => ?_)
    have hv := mul_self_nonneg (∑ i, x i * P i k)
    rw [sum_mul_sum] at hv
    apply hv.trans
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  omega

omit [DecidableEq X] in
lemma schur (P Q : X → X → ℤ) (hp : ∀ i j, ∑ k, P i k * P j k = 24 * P i j)
    (hq : ∀ i j, ∑ k, Q i k * Q j k = 24 * Q i j) (x : X → ℤ) :
    0 ≤ ∑ i, ∑ j, x i * x j * (P i j * Q i j) := by
  have h : 0 ≤ 24 * (∑ i, ∑ j, x i * x j * (P i j * Q i j)) := by
    simp_rw [mul_sum, mul_left_comm (24:ℤ) (x _ * x _),
      mul_left_comm (24:ℤ) (P _ _), ← hq, mul_sum]
    rw [rotate_sum]
    refine sum_nonneg (fun k _ => ?_)
    apply (psd P hp (fun i => x i * Q i k)).trans
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  omega

namespace Frame

variable (G : Frame X) {p q : X}

def pairForm (p q i j : X) := G.P p q i j * G.P q p i j

def M (p q : X) : ℤ := ∑ i ∈ G.N p q, ∑ j ∈ G.N p q, G.pairForm p q i j

lemma trace_N (hpq : p ≠ q) :
    ∑ i, ∑ j, tag (G.E p q i) (-1) * G.pairForm p q i j =
      -36 * ((G.N p q).card : ℤ) := by
  simp_rw [← mul_sum]
  calc
    _ = ∑ i, -36 * tag (G.E p q i) (-1) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : G.E p q i = -1
      · obtain ⟨a, b, -, -⟩ := G.n_diff hpq (G.mem_N.mpr hi)
        unfold pairForm
        rw [G.pcross hpq a b, hi]
        norm_num [tag]
      simp [tag, hi]
    _ = _ := by rw [← mul_sum, tag_sum]; rfl

lemma eval_form (hpq : p ≠ q) (a b : ℤ) :
    ∑ i, ∑ j, (a + b * tag (G.E p q i) (-1)) * (a + b * tag (G.E p q j) (-1)) *
      G.pairForm p q i j = 288 * a ^ 2 - 72 * a * b * (G.N p q).card + b ^ 2 * G.M p q := by
  let t i := tag (G.E p q i) (-1)
  let K := G.pairForm p q
  have h1 : ∑ i, ∑ j, K i j = 288 := G.pcross_sum hpq
  have h2 : ∑ i, ∑ j, t i * K i j = -36 * ((G.N p q).card : ℤ) := G.trace_N hpq
  have h3 : ∑ i, ∑ j, t j * K i j = -36 * ((G.N p q).card : ℤ) := by
    rw [sum_comm, ← h2]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold K pairForm
    rw [G.psymm p q j i, G.psymm q p j i]
  have h4 : ∑ i, ∑ j, t i * (t j * K i j) = G.M p q := by
    simp_rw [← mul_sum]
    simp [M, N, t, tag, K, ite_mul, sum_filter]
  calc
    _ = ∑ i, ∑ j, (a ^ 2 * K i j + a * b * (t i * K i j) +
          a * b * (t j * K i j) + b ^ 2 * (t i * (t j * K i j))) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      unfold t K
      ring
    _ = _ := by
      simp_rw [sum_add_distrib, ← mul_sum _ _ (a ^ 2), ← mul_sum _ _ (a * b), ← mul_sum _ _ (b ^ 2)]
      rw [h1, h2, h3, h4]
      ring

lemma M_lower (hpq : p ≠ q) : 9 * ((G.N p q).card : ℤ) ^ 2 ≤ 2 * G.M p q := by
  have a := schur _ _ (G.pgram hpq) (G.pgram hpq.symm)
    (fun i => (G.N p q).card + 8 * tag (G.E p q i) (-1))
  change 0 ≤ ∑ i, ∑ j, ((G.N p q).card + 8 * tag (G.E p q i) (-1)) *
    ((G.N p q).card + 8 * tag (G.E p q j) (-1)) * G.pairForm p q i j at a
  rw [G.eval_form hpq] at a
  linarith

lemma M_upper (hpq : p ≠ q) : 36 * (G.N p q).card + G.M p q ≤ 936 := by
  let t (i : X) := 1 + (-2) * tag (G.E p q i) (-1)
  have hs (i : X) : t i * t i = 1 := by
    unfold t tag
    split <;> norm_num
  have h (i j : X) : 2 * (t i * t j * G.pairForm p q i j) ≤
      G.P p q i j * G.P p q i j + G.P q p i j * G.P q p i j := by
    have hh : t i * t j * (t i * t j) = 1 := by
      rw [mul_mul_mul_comm, hs i, hs j, one_mul]
    have hu : (t i * t j * G.P p q i j) ^ 2 = G.P p q i j * G.P p q i j := by
      rw [sq, mul_mul_mul_comm, hh, one_mul]
    unfold pairForm
    nlinarith [sq_nonneg (t i * t j * G.P p q i j - G.P q p i j)]
  have h0 := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => h i j
  unfold t at h0
  simp_rw [sum_add_distrib, ← mul_sum _ _ (2:ℤ)] at h0
  rw [G.eval_form hpq, G.ptotal hpq, G.ptotal hpq.symm] at h0
  linarith

lemma card_bounds (hpq : p ≠ q) :
    8 ≤ (G.N p q).card ∧ (G.N p q).card ≤ 10 ∧
    2 ≤ (G.Cl p q).card ∧ (G.Cl p q).card ≤ 4 := by
  have hl := G.M_lower hpq
  have hu := G.M_upper hpq
  have a := G.counts hpq
  have b : (G.N p q).card ≤ 10 := by
    by_contra! h
    have hw : (11 : ℤ) ≤ (G.N p q).card := by omega
    nlinarith
  omega

end Frame

end Frame49

namespace Frame49

open Finset
variable {X : Type} [Fintype X] [DecidableEq X]

lemma row_bound_int {a b : ℤ} (ha : -1 ≤ a ∧ a ≤ 2) (hb : -1 ≤ b ∧ b ≤ 2)
    (ha' : a = 2 → b = -1) (hb' : b = 2 → a = -1) :
    (2 * a - 1) * (2 * b - 1) ≤ 3 + 6 * tag a (-1) - 12 * tag a 2 - 12 * tag b 2 := by
  rcases ha with ⟨ha, ha'₁⟩
  rcases hb with ⟨hb, hb'₁⟩
  interval_cases a <;> interval_cases b <;> norm_num [tag] at *

namespace Frame

variable (G : Frame X) {p q r s : X}

lemma one_class (hpr : p ≠ r) (hr : G.E p q r = -1) :
    G.Cl p r ⊆ G.N p q := by
  intro s hs
  rw [G.mem_N, G.symm p q s, G.twin hpr (G.mem_Cl.mp hs), G.symm p r q, hr]

lemma partner (hpq : p ≠ q) (hr : r ∈ G.N p q) :
    ((G.N p q).filter (fun s => G.E p r s = -1)).card ≤ 4 := by
  let S := (G.N p q).filter (fun s => G.E p r s = -1)
  change S.card ≤ 4
  obtain hs | ⟨s, hs⟩ := S.eq_empty_or_nonempty
  · simp [hs]
  obtain ⟨hsn, hs'⟩ := mem_filter.mp hs
  have hps := (G.n_diff hpq hsn).1
  refine (card_le_card (show S ⊆ G.Cl p s from ?_)).trans (G.card_bounds hps).2.2.2
  intro t ht
  obtain ⟨htn, ht'⟩ := mem_filter.mp ht
  rw [G.mem_Cl, G.triangle hpq hr hsn hs', G.mem_N.mp htn, ht']
  norm_num

lemma cross_class (hpq : p ≠ q) (hr : r ∈ G.N p q) (hs : s ∈ G.N p q)
    (hrs : r ≠ s) (h : G.E p r s = 2) : G.E q r s = -1 := by
  obtain ⟨hpr, hqr, hf, -⟩ := G.n_diff hpq hr
  obtain ⟨hps, hqs, -, -⟩ := G.n_diff hpq hs
  rw [G.perm hpr hps hrs] at h
  rw [G.perm hqr hqs hrs, G.symm r q s, G.twin hpr.symm h, ← G.cyc hpq hpr hqr, hf]

lemma pentry (hpq : p ≠ q) (hr : r ∈ G.N p q) (hs : s ∈ G.N p q) :
    G.pairForm p q r s ≤
      3 + 6 * tag (G.E p r s) (-1) - 12 * tag (G.E p r s) 2 -
        12 * tag (G.E q r s) 2 + 30 * delta r s := by
  obtain ⟨hpr, hqr, hr1, hr2⟩ := G.n_diff hpq hr
  obtain ⟨-, -, hs1, hs2⟩ := G.n_diff hpq hs
  unfold pairForm P
  rw [hr1, hr2, hs1, hs2]
  rcases eq_or_ne r s with (rfl | hrs)
  · rw [G.diag hpr, G.diag hqr, delta_self]
    norm_num [tag]
  rw [delta_ne hrs]
  norm_num
  exact row_bound_int (G.range hpr s) (G.range hqr s) (G.cross_class hpq hr hs hrs)
    (G.cross_class hpq.symm (G.mem_N.mpr hr2) (G.mem_N.mpr hs2) hrs)

lemma row_bound (hpq : p ≠ q) (hr : r ∈ G.N p q) :
    ∑ s ∈ G.N p q, G.pairForm p q r s ≤ 3 * ((G.N p q).card : ℤ) + 6 := by
  obtain ⟨hpr, hqr, hr1, hr2⟩ := G.n_diff hpq hr
  have h1 := (G.card_bounds hpr).2.2.1
  have h2 := (G.card_bounds hqr).2.2.1
  have hp := G.one_class hpr hr1
  have hq : G.Cl q r ⊆ G.N p q := by
    intro s h
    have hn := G.one_class hqr hr2 h
    exact G.mem_N.mpr (G.n_diff hpq.symm hn).2.2.2
  have h3 := G.partner hpq hr
  have h4 : (G.N p q).filter (fun s => G.E p r s = 2) = G.Cl p r :=
    Finset.ext (fun s => by rw [mem_filter, ← G.mem_Cl]; exact and_iff_right_of_imp (@hp s))
  have h5 : (G.N p q).filter (fun s => G.E q r s = 2) = G.Cl q r :=
    Finset.ext (fun s => by rw [mem_filter, ← G.mem_Cl]; exact and_iff_right_of_imp (@hq s))
  have ht (f : X → ℤ) (k : ℤ) :
      ∑ i ∈ G.N p q, tag (f i) k = (((G.N p q).filter (fun i => f i = k)).card : ℤ) := by
    simp [tag]
  have hd : ∑ s ∈ G.N p q, delta r s = 1 := by simp [delta, hr]
  refine (sum_le_sum (fun s hs => G.pentry hpq hr hs)).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hd, ht, ht, ht, h4, h5, sum_const,
    nsmul_eq_mul]
  omega

theorem impossible (G : Frame X) : False := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by rw [G.size]; decide)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne X
  have h := G.M_lower hpq
  have h' := (G.card_bounds hpq).1
  have h'' : (8 : ℤ) ≤ (G.N p q).card := by exact_mod_cast h'
  have hm := sum_le_sum (s := G.N p q) (fun _ hr => G.row_bound hpq hr)
  rw [sum_const, nsmul_eq_mul] at hm
  unfold M at h
  nlinarith

end Frame

end Frame49

namespace Frame49

open Finset

/-- A geometric quasi-symmetric design. The blocks are indexed by Y, and
L b c records that b = c or that b and c have intersection size one.
The pencil condition only asks for a resolution of the derived blocks at
each point, with these intersections as parallel classes. -/
structure Design (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq Y] where
  size : Fintype.card X = 49
  B : X → Y → ℤ
  L : Y → Y → ℤ
  bin : ∀ p b, B p b = 0 ∨ B p b = 1
  col : ∀ b, ∑ p, B p b = 13
  pair : ∀ {p q}, p ≠ q → ∑ b, B p b * B q b = 13
  cross : ∀ b c, ∑ i, B i b * B i c = 4 + 12 * delta b c - 3 * L b c
  pencil : ∀ {p r b}, p ≠ r → B p b = 1 → ∑ c, B p c * B r c * L b c = 1

namespace Design

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
variable (D : Design X Y) {p q r : X}

def T (p q r : X) : ℤ := ∑ b, D.B p b * D.B q b * D.B r b

lemma T_symm (p q r : X) : D.T p q r = D.T p r q := by
  unfold T
  exact sum_congr rfl (fun _ _ => by ring)

lemma T_perm (p q r : X) : D.T p q r = D.T q p r := by
  unfold T
  exact sum_congr rfl (fun _ _ => by ring)

lemma T_diag (hpq : p ≠ q) : D.T p q q = 13 := by
  rw [← D.pair hpq]
  apply sum_congr rfl
  intro i _
  rcases D.bin q i with h | h <;> simp [h]

lemma T_end (hpq : p ≠ q) : D.T p q p = 13 := by
  rw [D.T_perm, D.T_diag hpq.symm]

lemma T_row (hpq : p ≠ q) : ∑ i, D.T p q i = 169 := by
  unfold T
  rw [sum_comm]
  simp_rw [← mul_sum, D.col]
  rw [← sum_mul, D.pair hpq]
  norm_num

lemma T_comp (hpr : p ≠ r) (b : Y) : D.B p b * (∑ i, D.B i b * D.T p r i) =
    D.B p b * (49 + 12 * D.B r b) := by
  rcases D.bin p b with hb | hb
  · simp [hb]
  rw [hb, one_mul, one_mul]
  calc
    _ = ∑ c, (D.B p c * D.B r c) * ∑ i, D.B i b * D.B i c := by
      unfold T
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun c _ => sum_congr rfl (fun i _ => by ring))
    _ = ∑ c, (4 * (D.B p c * D.B r c) + 12 * (D.B p c * D.B r c * delta b c) -
          3 * (D.B p c * D.B r c * D.L b c)) := by
      apply sum_congr rfl
      intro c _
      rw [D.cross]
      ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
        D.pair hpr, D.pencil hpr hb, dsum_right b (fun c => D.B p c * D.B r c), hb]
      ring

lemma T_gram (hpq : p ≠ q) (hpr : p ≠ r) :
    ∑ i, D.T p q i * D.T p r i = 637 + 12 * D.T p q r := by
  calc
    _ = ∑ b, D.B q b * (D.B p b * (∑ i, D.B i b * D.T p r i)) := by
      change (∑ i, (∑ b, D.B p b * D.B q b * D.B i b) * D.T p r i) = _
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
    _ = ∑ b, (49 * (D.B p b * D.B q b) + 12 * (D.B p b * D.B q b * D.B r b)) := by
      apply sum_congr rfl
      intro b _
      rw [D.T_comp hpr]
      ring
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, D.pair hpq]
      unfold T
      norm_num

variable [DecidableEq X]

def E (p q r : X) : ℤ := if p = q then 0 else
  12 * delta q r + 3 - D.T p q r + 10 * delta p r

lemma E_zero (p r : X) : D.E p p r = 0 := by simp [E]

lemma E_zero' (p q : X) : D.E p q p = 0 := by
  rcases eq_or_ne p q with (rfl | h)
  · rw [D.E_zero]
  simp [E, h, delta_ne h.symm, delta_self, D.T_end h]

lemma E_symm (p q r : X) : D.E p q r = D.E p r q := by
  rcases eq_or_ne p q with (rfl | h)
  · rw [D.E_zero, D.E_zero']
  rcases eq_or_ne p r with (rfl | h')
  · rw [D.E_zero, D.E_zero']
  rcases eq_or_ne q r with (rfl | h'')
  · rfl
  rw [E, E, if_neg h, if_neg h', delta_ne h, delta_ne h', delta_ne h'',
    delta_ne h''.symm, D.T_symm]

lemma E_diag (hpq : p ≠ q) : D.E p q q = 2 := by
  simp [E, hpq, delta_self, delta_ne hpq, D.T_diag hpq]

lemma E_perm (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    D.E p q r = D.E q p r := by
  simp [E, hpq, hpq.symm, delta_ne hpr, delta_ne hqr, D.T_perm p q r]

lemma E_row (p q : X) : ∑ i, D.E p q i = 0 := by
  rcases eq_or_ne p q with (rfl | h)
  · simp [D.E_zero]
  simp_rw [E, if_neg h, sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, dsum,
    D.T_row h]
  norm_num [D.size]

lemma E_gram (p q r : X) : ∑ i, D.E p q i * D.E p r i = 12 * D.E p q r := by
  rcases eq_or_ne p q with (rfl | hpq)
  · simp [D.E_zero]
  rcases eq_or_ne p r with (rfl | hpr)
  · simp [D.E_zero, D.E_zero']
  have h : ∑ i, D.T p q i * D.E p r i = 0 := by
    change (∑ i, D.T p q i * (if p = r then 0 else
      12 * delta r i + 3 - D.T p r i + 10 * delta p i)) = 0
    simp_rw [if_neg hpr, mul_add, mul_sub, mul_add, mul_left_comm (D.T p q _) (12:ℤ),
      mul_left_comm (D.T p q _) (10:ℤ)]
    rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
      ← sum_mul, dsum_right, dsum_right, D.T_gram hpq hpr, D.T_row hpq, D.T_end hpq]
    ring
  calc
    _ = ∑ i, (12 * (delta q i * D.E p r i) + 3 * D.E p r i -
        D.T p q i * D.E p r i + 10 * (delta p i * D.E p r i)) := by
      apply sum_congr rfl
      intro i _
      rw [E, if_neg hpq]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum, h, dsum_left, dsum_left, D.E_row, D.E_zero', D.E_symm p r q]
      ring

theorem impossible (D : Design X Y) : False :=
  Frame.impossible (X := X) ⟨D.size, D.E, D.E_symm, D.E_zero, fun h => D.E_diag h,
    fun h h' h'' => D.E_perm h h' h'', D.E_row, D.E_gram⟩

end Design
end Frame49

namespace Frame49

open Finset

/-- 0/1 point–line incidence description of a generalized quadrangle of
order (4, 12). C is closed collinearity (including equality). The pair
count says distinct points lie on at most one line; projection says a
point outside a line is collinear with exactly one point on that line. -/
structure Quad (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] where
  I : V → W → ℤ
  C : V → V → ℤ
  inc : ∀ x l, I x l = 0 ∨ I x l = 1
  binary : ∀ x y, C x y = 0 ∨ C x y = 1
  valence : ∀ x, ∑ l, I x l = 13
  length : ∀ l, ∑ x, I x l = 5
  pair : ∀ x y, ∑ l, I x l * I y l = C x y + 12 * delta x y
  project : ∀ x l, ∑ y, I y l * C x y = 1 + 4 * I x l

namespace Quad

variable {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
variable (G : Quad V W) {x y z : V} {l : W}

lemma refl (x : V) : G.C x x = 1 := by
  have h := G.pair x x
  have hh : ∀ l, G.I x l * G.I x l = G.I x l := by
    intro l
    rcases G.inc x l with e | e <;> rw [e] <;> norm_num
  simp_rw [hh, G.valence, delta_self] at h
  omega

lemma symm (x y : V) : G.C x y = G.C y x := by
  have h := G.pair x y
  have d : delta x y = delta y x := by simp [delta, eq_comm]
  simp_rw [mul_comm (G.I x _) (G.I y _), G.pair, d] at h
  omega

lemma row (x : V) : ∑ y, G.C x y = 53 := by
  have h := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun y _ => G.pair x y)
  rw [sum_comm, sum_add_distrib, ← mul_sum, dsum] at h
  simp_rw [← mul_sum, G.length, ← sum_mul, G.valence] at h
  omega

lemma common (x y : V) :
    ∑ z, G.C x z * G.C y z = 13 - 8 * G.C x y + 48 * delta x y := by
  have h : (∑ z, (G.C x z + 12 * delta x z) * G.C y z) =
      ∑ l, G.I x l * (1 + 4 * G.I y l) := by
    simp_rw [← G.pair, ← G.project, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  simp_rw [add_mul, mul_assoc (12:ℤ), mul_add, mul_one,
    mul_left_comm (G.I x _) (4:ℤ)] at h
  rw [sum_add_distrib, ← mul_sum, dsum_left, G.symm y x, sum_add_distrib,
    ← mul_sum, G.pair, G.valence] at h
  omega

lemma card (G : Quad V W) (x : V) : (Fintype.card V : ℤ) = 245 := by
  have h := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun y _ => G.common x y)
  rw [sum_comm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, dsum, G.row,
    sum_const, card_univ, nsmul_eq_mul] at h
  have hh (z : V) : ∑ y, G.C y z = 53 := by simp_rw [G.symm _ z, G.row]
  simp_rw [← mul_sum, hh, ← sum_mul, G.row] at h
  omega

lemma on_line (hx : G.I x l = 1) (hy : G.I y l = 1) : G.C x y = 1 := by
  rcases eq_or_ne x y with (rfl | hxy)
  · exact G.refl _
  have h : G.I x l * G.I y l ≤ ∑ m, G.I x m * G.I y m := by
    apply single_le_sum _ (mem_univ l)
    intro m _
    rcases G.inc x m with h | h <;> rcases G.inc y m with k | k <;> norm_num [h, k]
  rw [G.pair, delta_ne hxy, hx, hy] at h
  rcases G.binary x y with e | e <;> omega

lemma line_of (hxy : x ≠ y) (hc : G.C x y = 1) :
    ∃ l, G.I x l = 1 ∧ G.I y l = 1 := by
  by_contra! hn
  have h : ∀ l, G.I x l * G.I y l = 0 := by
    intro l
    rcases G.inc x l with hx | hx
    · rw [hx, zero_mul]
    rw [hx, (G.inc y l).resolve_right (hn l hx), mul_zero]
  have h' := G.pair x y
  simp_rw [h, sum_const_zero, hc, delta_ne hxy] at h'
  omega

lemma line_eq (hxy : x ≠ y) (hx : G.I x l = 1) (hy : G.I y l = 1) (z : V) :
    G.C x z * G.C y z = G.I z l := by
  have h : ∀ w, G.I w l ≤ G.C x w * G.C y w := by
    intro w
    rcases G.inc w l with hw | hw
    · rcases G.binary x w with e | e <;> rcases G.binary y w with f | f <;>
        norm_num [hw, e, f]
    rw [G.on_line hx hw, G.on_line hy hw, hw, one_mul]
  have eq : ∑ w, G.I w l = ∑ w, G.C x w * G.C y w := by
    rw [G.length, G.common, G.on_line hx hy, delta_ne hxy]
    norm_num
  exact ((sum_eq_sum_iff_of_le (fun w _ => h w)).mp eq z (mem_univ _)).symm

end Quad
end Frame49

namespace Frame49

open Finset Sum

/-- We label the points by the disjoint union of the ovoid X and
its complement Y. Every line contains exactly one point of X. -/
structure Ovoid (X Y W : Type) [Fintype X] [Fintype Y] [Fintype W]
    [DecidableEq X] [DecidableEq Y] extends Quad (X ⊕ Y) W where
  one : ∀ l, ∑ x : X, I (inl x) l = 1

namespace Ovoid

variable {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W] [DecidableEq X] [DecidableEq Y]
variable (G : Ovoid X Y W) {p q : X} {b : Y}

def B (p : X) (b : Y) := G.C (inl p) (inr b)
def L (b c : Y) := G.C (inr b) (inr c)

lemma sum_to_ovoid (v : X ⊕ Y) :
    ∑ p : X, (G.C (inl p) v + 12 * delta (inl p) v) = 13 := by
  simp_rw [← G.pair]
  rw [sum_comm]
  simp_rw [← sum_mul, G.one, one_mul, G.valence]

lemma col (b : Y) : ∑ p, G.B p b = 13 := by
  simpa [delta, B] using G.sum_to_ovoid (inr b)

lemma oval (p q : X) : G.C (inl p) (inl q) = delta p q := by
  have h := G.sum_to_ovoid (inl q)
  have hd (x : X) : delta (inl x : X ⊕ Y) (inl q) = delta x q := by simp [delta]
  simp_rw [hd, sum_add_distrib, ← mul_sum, show ∑ x, delta x q = 1 by simp [delta]] at h
  have hle (x : X) : delta x q ≤ G.C (inl x) (inl q) := by
    rcases eq_or_ne x q with (rfl | h)
    · rw [delta_self, G.toQuad.refl]
    rw [delta_ne h]
    rcases G.binary (inl x) (inl q) with e | e <;> omega
  have heq : ∑ x, delta x q = ∑ x, G.C (inl x) (inl q) := by
    rw [show ∑ x, delta x q = 1 by simp [delta]]
    omega
  exact ((sum_eq_sum_iff_of_le (fun x _ => hle x)).mp heq p (mem_univ _)).symm

lemma row (p : X) : ∑ b, G.B p b = 52 := by
  have h := G.toQuad.row (inl p)
  rw [Fintype.sum_sum_type] at h
  simp_rw [G.oval, dsum] at h
  unfold B
  omega

lemma o_pair (hpq : p ≠ q) : ∑ b, G.B p b * G.B q b = 13 := by
  have h := G.toQuad.common (inl p) (inl q)
  rw [Fintype.sum_sum_type] at h
  simp_rw [G.oval, dsum_left, delta_ne hpq, delta_ne hpq.symm,
    show delta (inl p : X ⊕ Y) (inl q) = 0 by simp [delta, hpq]] at h
  unfold B
  omega

lemma degree (b : Y) : ∑ c, G.L b c = 40 := by
  have h := G.toQuad.row (inr b)
  rw [Fintype.sum_sum_type] at h
  have hh (p : X) : G.C (inr b) (inl p) = G.B p b := G.toQuad.symm _ _
  simp_rw [hh, G.col] at h
  unfold L
  omega

lemma neigh (p : X) (b : Y) : ∑ c, G.B p c * G.L b c = 13 - 9 * G.B p b := by
  have h := G.toQuad.common (inl p) (inr b)
  rw [Fintype.sum_sum_type] at h
  simp_rw [G.oval, dsum_left, G.toQuad.symm (inr b) (inl p),
    show delta (inl p : X ⊕ Y) (inr b) = 0 by simp [delta]] at h
  unfold B L
  omega

lemma pencil (hpq : p ≠ q) (hb : G.B p b = 1) :
    ∑ c, G.B p c * G.B q c * G.L b c = 1 := by
  have hne : (inl p : X ⊕ Y) ≠ inr b := by simp
  obtain ⟨l, hpl, hbl⟩ := G.toQuad.line_of hne hb
  have hql : G.I (inl q) l = 0 := by
    rcases G.inc (inl q) l with h | h
    · exact h
    have h' := G.toQuad.on_line hpl h
    rw [G.oval, delta_ne hpq] at h'
    contradiction
  have h := G.project (inl q) l
  rw [Fintype.sum_sum_type] at h
  simp_rw [G.oval, dsum_right q (fun i => G.I (inl i) l), hql] at h
  calc
    _ = ∑ c : Y, G.I (inr c) l * G.C (inl q) (inr c) := by
      apply sum_congr rfl
      intro c _
      rw [← G.toQuad.line_eq hne hpl hbl]
      unfold B L
      ring
    _ = 1 := by omega

lemma BB (p q : X) : ∑ b, G.B p b * G.B q b = 13 + 39 * delta p q := by
  rcases eq_or_ne p q with (rfl | hpq)
  · have e (c : Y) : G.B p c * G.B p c = G.B p c := by
      unfold B
      rcases G.binary (inl p) (inr c) with h | h <;> rw [h] <;> norm_num
    simp_rw [e, G.row, delta_self]
    norm_num
  rw [G.o_pair hpq, delta_ne hpq]
  norm_num

lemma cardX (G : Ovoid X Y W) (p : X) : Fintype.card X = 49 := by
  have h := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun q _ => G.BB p q)
  rw [sum_comm, sum_add_distrib, ← mul_sum, dsum, sum_const, nsmul_eq_mul, card_univ] at h
  simp_rw [← mul_sum, G.col, ← sum_mul, G.row] at h
  omega

lemma cardY (G : Ovoid X Y W) (p : X) : Fintype.card Y = 196 := by
  have h := G.toQuad.card (inl p)
  rw [Fintype.card_sum, G.cardX p] at h
  omega

end Ovoid
end Frame49

namespace Frame49

open Finset Sum

namespace Ovoid

variable {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W] [DecidableEq X] [DecidableEq Y]
variable (G : Ovoid X Y W) {p q : X} {b : Y}

/-- Number of ovoid points collinear with both exterior points. -/
def R (b c : Y) : ℤ := ∑ p, G.B p b * G.B p c
def S (b c : Y) : ℤ := 4 + 12 * delta b c - 3 * G.L b c

lemma R_diag (b : Y) : G.R b b = 13 := by
  rw [← G.col b]
  apply sum_congr rfl
  intro i _
  unfold B
  rcases G.binary (inl i) (inr b) with h | h <;> norm_num [h]

lemma S_diag (b : Y) : G.S b b = 13 := by
  unfold S L
  rw [G.toQuad.refl, delta_self]
  norm_num

lemma R_row (b : Y) : ∑ c, G.R b c = 676 := by
  unfold R
  rw [sum_comm]
  simp_rw [← mul_sum, G.row, ← sum_mul, G.col]
  norm_num

lemma S_row (b : Y) (p : X) : ∑ c, G.S b c = 676 := by
  unfold S
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, dsum, G.degree,
    sum_const, card_univ, G.cardY p]
  norm_num

lemma R_dot (b : Y) (f : Y → ℤ) :
    ∑ c, G.R b c * f c = ∑ p, G.B p b * ∑ c, G.B p c * f c := by
  simp_rw [R, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))

lemma RB (p : X) (b : Y) : ∑ c, G.B p c * G.R b c = 169 + 39 * G.B p b := by
  simp_rw [mul_comm (G.B p _) (G.R b _), G.R_dot b (G.B p), G.BB,
    mul_add, mul_left_comm (G.B _ b) (39:ℤ)]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, G.col]
  simp [delta]

lemma R_sq (b : Y) : ∑ c, G.R b c * G.R b c = 2704 := by
  rw [G.R_dot b (G.R b)]
  simp_rw [G.RB, mul_add, mul_left_comm (G.B _ b) (39:ℤ)]
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, G.col]
  change 13 * 169 + 39 * G.R b b = 2704
  rw [G.R_diag]
  norm_num

lemma RL (b : Y) : ∑ c, G.R b c * G.L b c = 52 := by
  rw [G.R_dot b (G.L b)]
  simp_rw [G.neigh, mul_sub, mul_left_comm (G.B _ b) (9:ℤ)]
  rw [sum_sub_distrib, ← sum_mul, ← mul_sum, G.col]
  change 13 * 13 - 9 * G.R b b = 52
  rw [G.R_diag]
  norm_num

lemma S_dot (b : Y) (f : Y → ℤ) :
    ∑ c, G.S b c * f c = 4 * ∑ c, f c + 12 * f b - 3 * ∑ c, f c * G.L b c := by
  simp_rw [S, sub_mul, add_mul, mul_assoc (12:ℤ), mul_assoc (3:ℤ), mul_comm (G.L b _) (f _)]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, dsum_left]

lemma SL (b : Y) : ∑ c, G.S b c * G.L b c = 52 := by
  rw [G.S_dot b (G.L b)]
  have hl (c : Y) : G.L b c * G.L b c = G.L b c := by
    unfold L
    rcases G.binary (inr b) (inr c) with h | h <;> norm_num [h]
  simp_rw [hl, G.degree, show G.L b b = 1 from G.toQuad.refl _]
  norm_num

/-- The second moment of R − S is zero. This derives the intersection
numbers of the proposed design, without assuming any regularity of
triads in the quadrangle. -/
lemma cross (p : X) (b c : Y) : G.R b c = G.S b c := by
  have h : ∑ i, (G.R b i - G.S b i) * (G.R b i - G.S b i) = 0 := by
    simp_rw [sub_mul, mul_sub, mul_comm (G.R b _) (G.S b _)]
    rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, G.R_sq, G.S_dot b (G.R b),
      G.S_dot b (G.S b), G.R_row, G.R_diag, G.RL, G.S_row b p, G.S_diag, G.SL]
    norm_num
  exact sub_eq_zero.mp (all_zero (f := fun i => G.R b i - G.S b i) h c)

def design (p : X) : Design X Y where
  size := G.cardX p
  B := G.B
  L := G.L
  bin := fun x b => G.binary (inl x) (inr b)
  col := G.col
  pair := fun hpq => G.o_pair hpq
  cross := G.cross p
  pencil := fun hpq hb => G.pencil hpq hb

/-- A generalized quadrangle of order (4,12) cannot contain an ovoid. -/
theorem impossible [Nonempty X] (G : Ovoid X Y W) : False := by
  obtain ⟨p⟩ := (inferInstance : Nonempty X)
  exact (G.design p).impossible

end Ovoid
end Frame49

namespace Frame49

open Finset

lemma subtype_sum {α : Type} (s : Finset α) (f : α → ℤ) :
    ∑ x : s, f x = ∑ x ∈ s, f x := s.sum_attach f

/-- Translate the graph and lines of the specified leaf into incidence
matrices, labeling ovoid points separately from the remaining points. -/
theorem graph_result : OMA.R_mo_191526_R2.H3 := by
  intro V _ _ G _ L _ nL hlines hval hjoin hproj
  rintro ⟨O, hO⟩
  let e := Equiv.sumCompl (fun v : V => v ∈ O)
  let I (v : V) (l : Finset V) : ℤ := if v ∈ l then 1 else 0
  let C (v w : V) : ℤ := if v = w ∨ G.Adj v w then 1 else 0
  have valence (v : V) : ∑ l : L, I v l = 13 := by
    rw [subtype_sum L (I v)]
    unfold I
    rw [sum_boole, hval]
    norm_num
  have pair (v w : V) :
      ∑ l : L, I v l * I w l = C v w + 12 * delta v w := by
    rcases eq_or_ne v w with (rfl | hvw)
    · have hi (l : L) : I v l * I v l = I v l := by unfold I; split <;> norm_num
      simp_rw [hi, valence, delta_self]
      simp [C]
    rw [subtype_sum L (fun l => I v l * I w l), delta_ne hvw]
    by_cases ha : G.Adj v w
    · have hj : (L.filter (fun l => v ∈ l ∧ w ∈ l)).card = 1 := by
        rw [card_eq_one_iff_existsUnique]
        simpa only [mem_filter] using hjoin v w ha
      rw [show C v w + 12 * 0 = 1 by simp [C, ha]]
      calc
        _ = ∑ l ∈ L, if v ∈ l ∧ w ∈ l then (1:ℤ) else 0 := by
          apply sum_congr rfl
          intro l _
          by_cases h : v ∈ l <;> simp [I, h]
        _ = 1 := by rw [sum_boole, hj]; norm_num
    rw [show C v w + 12 * 0 = 0 by simp [C, ha, hvw]]
    apply sum_eq_zero
    intro l hl
    by_cases hv : v ∈ l
    · have hw : w ∉ l := fun hw => ha ((hlines l hl).2 hv hw hvw)
      simp [I, hw]
    simp [I, hv]
  have pr (v : V) (l : L) : ∑ w : V, I w l * C v w = 1 + 4 * I v l := by
    have hs : ∑ w : V, I w l * C v w = ∑ w ∈ l.val, C v w := by
      simp [I, ite_mul]
    rw [hs]
    by_cases hv : v ∈ l.val
    · have h (w : V) (hw : w ∈ l.val) : C v w = 1 := by
        apply if_pos
        exact or_iff_not_imp_left.mpr ((hlines l l.property).2 hv hw)
      rw [sum_congr rfl h, sum_const, (hlines l l.property).1]
      norm_num [I, hv]
    calc
      _ = ∑ w ∈ l.val, if G.Adj v w then (1:ℤ) else 0 := by
        apply sum_congr rfl
        intro w hw
        have hne : v ≠ w := fun h => hv (h.symm ▸ hw)
        simp [C, hne]
      _ = _ := by rw [sum_boole, hproj l l.property v hv]; norm_num [I, hv]
  obtain ⟨l, hl⟩ := card_pos.mp (show 0 < L.card by omega)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (O ∩ l).card by rw [hO l hl]; decide)
  have : Nonempty ↥O := ⟨⟨x, (mem_inter.mp hx).1⟩⟩
  apply Ovoid.impossible (X := ↥O) (Y := {v : V // v ∉ O}) (W := ↥L)
  refine {
    I := fun x l => I (e x) l, C := fun x y => C (e x) (e y),
    inc := ?_, binary := ?_, valence := fun x => valence (e x), length := ?_,
    pair := ?_, project := ?_, one := ?_ }
  · intro x l
    unfold I
    split <;> simp
  · intro x y
    unfold C
    split <;> simp
  · intro l
    rw [e.sum_comp (fun v => I v l)]
    simp [I, (hlines l l.property).1]
  · intro x y
    rw [pair]
    simp [delta, e.injective.eq_iff]
  · intro x l
    rw [e.sum_comp (fun w => I w l * C (e x) w), pr]
  · intro l
    change ∑ x : O, I x l = 1
    rw [subtype_sum O (fun x => I x l)]
    have hh : O.filter (fun v => v ∈ l.val) = O ∩ l.val := by ext; simp
    unfold I
    rw [sum_boole, hh, hO l l.property]
    norm_num

end Frame49

theorem OMA.solution : OMA.R_mo_191526_R2.H3 := Frame49.graph_result
