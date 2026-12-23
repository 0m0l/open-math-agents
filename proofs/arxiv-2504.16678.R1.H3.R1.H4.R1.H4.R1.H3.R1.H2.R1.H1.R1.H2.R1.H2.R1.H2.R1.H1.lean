import OMAReductions.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
The matrix form of the Hodge-Riemann inequality in dimension 4 when the members of the family lie
in the union of two complementary planes.

-- Credit: @bigdegenenergy

The Hodge value splits over the two planes. The wall equations fix the part of A along the constant
masses. The planar inequality and the Schur product theorem give the sign of the rest.
-/

namespace OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.S_arxiv_2504_16678

/-- The matrix with rows u (f i). -/
private def rows {n : ℕ} {ι : Type} (u : ι → Space n) (f : Fin n → ι) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i => u (f i)

/-- The sign of the coordinate of ξ at u (f i) in the basis u ∘ f (Cramer rule). -/
private noncomputable def vsign {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) (f : Fin n → ι)
    (i : Fin n) : ℝ :=
  Real.sign (((rows u f).updateRow i ξ).det * (rows u f).det)

/-- ξ lies in no hyperplane spanned by members of the family. -/
private def generic {n : ℕ} {ι : Type} (u : ι → Space n) (ξ : Space n) : Prop :=
  ∀ (f : Fin n → ι) (i : Fin n), (rows u f).det ≠ 0 → ((rows u f).updateRow i ξ).det ≠ 0

/-- The matrix with rows u (g 0), u (g 1), u (g 2), ν. -/
private def wallRows {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν : Space 4) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![u (g 0), u (g 1), u (g 2), ν]

/-- The sign of the coordinate of η at row i of wallRows u g ν (Cramer rule). -/
private noncomputable def wallSign {ι : Type} (u : ι → Space 4) (g : Fin 3 → ι) (ν η : Space 4)
    (i : Fin 4) : ℝ :=
  Real.sign (((wallRows u g ν).updateRow i η).det * (wallRows u g ν).det)

open Classical in
/-- The density at η of the product of the class (A, B) with the constant mass 1, on the hyperplane
orthogonal to ν, up to a positive factor. -/
private noncomputable def wallSum {ι : Type} [Fintype ι] (u : ι → Space 4) (ν η : Space 4)
    (A B : ι → ι → ℝ) : ℝ :=
  ∑ g : Fin 3 → ι, if ∀ p, dot ν (u (g p)) = 0 then
    |(wallRows u g ν).det| *
      (A (g 0) (g 1) + wallSign u g ν η 0 * wallSign u g ν η 1 * B (g 0) (g 1)) else 0

/-- The product of the class (A, B) with the constant mass 1 is zero. -/
private def wallZero {ι : Type} [Fintype ι] (u : ι → Space 4) (A B : ι → ι → ℝ) : Prop :=
  ∀ ν : Space 4, ν ≠ 0 → ∀ η : Space 4, dot ν η = 0 →
    (∀ i j, dot ν (u i) = 0 → dot ν (u j) = 0 → η ∉ Submodule.span ℝ {u i, u j}) →
    wallSum u ν η A B = 0

/-- The Hodge value of the class (A, B). -/
private noncomputable def matHodge {ι : Type} [Fintype ι] (u : ι → Space 4) (ξ : Space 4)
    (A B : ι → ι → ℝ) : ℝ :=
  ∑ f : Fin 4 → ι, |(rows u f).det| *
    ((A (f 0) (f 1) + vsign u ξ f 0 * vsign u ξ f 1 * B (f 0) (f 1)) *
      (A (f 2) (f 3) + vsign u ξ f 2 * vsign u ξ f 3 * B (f 2) (f 3)))
/-- The members lie in the union of two complementary planes. The rows of m are linear coordinates;
m 2 and m 3 vanish on the first plane, m 0 and m 1 vanish on the second plane. -/
private def twoPlanes {ι : Type} (u : ι → Space 4) : Prop :=
  ∃ (S : ι → Prop) (m : Fin 4 → Space 4), (Matrix.of m).det ≠ 0 ∧
    (∀ i, S i → dot (m 2) (u i) = 0 ∧ dot (m 3) (u i) = 0) ∧
    ∀ i, ¬ S i → dot (m 0) (u i) = 0 ∧ dot (m 1) (u i) = 0

/-! ### Signs and the expansion of the determinant -/

lemma sgn_mul (a b : ℝ) : Real.sign (a * b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · rw [Real.sign_of_neg ha, Real.sign_of_neg hb, Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
      norm_num
    · rw [hb]; simp
    · rw [Real.sign_of_neg ha, Real.sign_of_pos hb, Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb)]
      norm_num
  · rw [ha]; simp
  · rcases lt_trichotomy b 0 with hb | hb | hb
    · rw [Real.sign_of_pos ha, Real.sign_of_neg hb, Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb)]
      norm_num
    · rw [hb]; simp
    · rw [Real.sign_of_pos ha, Real.sign_of_pos hb, Real.sign_of_pos (mul_pos ha hb)]
      norm_num

/-- The pattern with both members of the first pair in one plane. -/
lemma pat1 (p q Ea Eb Dc Dd A B A' B' : ℝ) :
    |p * q| * ((A + Real.sign (Eb * q * (p * q)) * Real.sign (-Ea * q * (p * q)) * B) *
      (A' + Real.sign (p * Dd * (p * q)) * Real.sign (p * -Dc * (p * q)) * B')) =
    |p| * |q| * ((A - Real.sign Ea * Real.sign Eb * B) *
      (A' - Real.sign Dc * Real.sign Dd * B')) := by
  rcases lt_trichotomy p 0 with hp | hp | hp
  · rcases lt_trichotomy q 0 with hq | hq | hq
    · simp only [abs_mul, sgn_mul, Real.sign_neg, Real.sign_of_neg hp, Real.sign_of_neg hq]; ring
    · simp [hq]
    · simp only [abs_mul, sgn_mul, Real.sign_neg, Real.sign_of_neg hp, Real.sign_of_pos hq]; ring
  · simp [hp]
  · rcases lt_trichotomy q 0 with hq | hq | hq
    · simp only [abs_mul, sgn_mul, Real.sign_neg, Real.sign_of_pos hp, Real.sign_of_neg hq]; ring
    · simp [hq]
    · simp only [abs_mul, sgn_mul, Real.sign_neg, Real.sign_of_pos hp, Real.sign_of_pos hq]; ring

/-- The pattern with the members of each pair in different planes. -/
lemma pat2 (p q s1 s2 s3 s4 A B A' B' : ℝ) :
    |p * q| * ((A + Real.sign (s1 * q * (p * q)) * Real.sign (p * s2 * (p * q)) * B) *
      (A' + Real.sign (s3 * q * (p * q)) * Real.sign (p * s4 * (p * q)) * B')) =
    |p| * |q| * (A * A' + Real.sign s1 * Real.sign s2 * Real.sign s3 * Real.sign s4 * (B * B')) +
      p * q * (Real.sign s1 * Real.sign s2 * (B * A') +
        Real.sign s3 * Real.sign s4 * (A * B')) := by
  rcases lt_trichotomy p 0 with hp | hp | hp
  · rcases lt_trichotomy q 0 with hq | hq | hq
    · simp only [abs_mul, sgn_mul, Real.sign_of_neg hp, Real.sign_of_neg hq, abs_of_neg hp,
        abs_of_neg hq]; ring
    · simp [hq]
    · simp only [abs_mul, sgn_mul, Real.sign_of_neg hp, Real.sign_of_pos hq, abs_of_neg hp,
        abs_of_pos hq]; ring
  · simp [hp]
  · rcases lt_trichotomy q 0 with hq | hq | hq
    · simp only [abs_mul, sgn_mul, Real.sign_of_pos hp, Real.sign_of_neg hq, abs_of_pos hp,
        abs_of_neg hq]; ring
    · simp [hq]
    · simp only [abs_mul, sgn_mul, Real.sign_of_pos hp, Real.sign_of_pos hq, abs_of_pos hp,
        abs_of_pos hq]; ring

private def bp (v w : Space 4) : ℝ := v 0 * w 1 - v 1 * w 0
private def bq (v w : Space 4) : ℝ := v 2 * w 3 - v 3 * w 2

/-- The Laplace expansion along the first two columns. -/
private def lap (a b c d : Space 4) : ℝ :=
  bp a b * bq c d - bp a c * bq b d + bp a d * bq b c + bp b c * bq a d - bp b d * bq a c +
    bp c d * bq a b

lemma det_lap (a b c d : Space 4) : (Matrix.of ![a, b, c, d]).det = lap a b c d := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, lap, bp, bq]
  ring

lemma bp_swap (v w : Space 4) : bp v w = - bp w v := by unfold bp; ring
lemma bq_swap (v w : Space 4) : bq v w = - bq w v := by unfold bq; ring

/-- The part in the second plane is zero. -/
private def inP (v : Space 4) : Prop := v 2 = 0 ∧ v 3 = 0
/-- The part in the first plane is zero. -/
private def inQ (v : Space 4) : Prop := v 0 = 0 ∧ v 1 = 0

lemma inP_l {v : Space 4} (h : inP v) (w : Space 4) : bq v w = 0 := by
  unfold bq; rw [h.1, h.2]; ring
lemma inP_r {v : Space 4} (h : inP v) (w : Space 4) : bq w v = 0 := by
  unfold bq; rw [h.1, h.2]; ring
lemma inQ_l {v : Space 4} (h : inQ v) (w : Space 4) : bp v w = 0 := by
  unfold bp; rw [h.1, h.2]; ring
lemma inQ_r {v : Space 4} (h : inQ v) (w : Space 4) : bp w v = 0 := by
  unfold bp; rw [h.1, h.2]; ring

private noncomputable def t1 (x a b c d : Space 4) (A B A' B' : ℝ) : ℝ :=
  |bp a b| * |bq c d| * ((A - Real.sign (bp x a) * Real.sign (bp x b) * B) *
    (A' - Real.sign (bq x c) * Real.sign (bq x d) * B'))

private noncomputable def t2 (x a b c d : Space 4) (A B A' B' : ℝ) : ℝ :=
  |bp a c| * |bq b d| * (A * A' + Real.sign (bp x a) * Real.sign (bp x c) *
      (Real.sign (bq x b) * Real.sign (bq x d)) * (B * B')) +
    bp a c * bq b d * (Real.sign (bp x c) * Real.sign (bq x d) * (B * A') +
      Real.sign (bp x a) * Real.sign (bq x b) * (A * B'))

/-- The value of one quadruple. -/
lemma perf (x a b c d : Space 4) (ha : inP a ∨ inQ a) (hb : inP b ∨ inQ b) (hc : inP c ∨ inQ c)
    (hd : inP d ∨ inQ d) (A B A' B' : ℝ) :
    |lap a b c d| * ((A + Real.sign (lap x b c d * lap a b c d) *
        Real.sign (lap a x c d * lap a b c d) * B) *
      (A' + Real.sign (lap a b x d * lap a b c d) *
        Real.sign (lap a b c x * lap a b c d) * B')) =
    t1 x a b c d A B A' B' + t1 x c d a b A' B' A B + t2 x a b c d A B A' B' +
      t2 x a b d c A B A' B' + t2 x b a c d A B A' B' + t2 x b a d c A B A' B' := by
  have L : ∀ v, inP v → (∀ w, bq v w = 0) ∧ ∀ w, bq w v = 0 := fun v h => ⟨inP_l h, inP_r h⟩
  have M : ∀ v, inQ v → (∀ w, bp v w = 0) ∧ ∀ w, bp w v = 0 := fun v h => ⟨inQ_l h, inQ_r h⟩
  rcases ha.imp (L a) (M a) with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases hb.imp (L b) (M b) with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
  rcases hc.imp (L c) (M c) with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
  rcases hd.imp (L d) (M d) with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
    simp only [lap, t1, t2, a1, a2, b1, b2, c1, c2, d1, d2, mul_zero, zero_mul,
      add_zero, zero_add, sub_zero, zero_sub, abs_zero, neg_zero, abs_neg, neg_mul_neg]
  · have := pat1 (bp a b) (bq c d) (bp x a) (bp x b) (bq x c) (bq x d) A B A' B'
    rw [bp_swap a x, bq_swap c x]
    exact this
  · have := pat2 (bp a c) (bq b d) (bp x c) (bq x d) (-bp x a) (-bq x b) A B A' B'
    rw [bp_swap a x, bq_swap b x]
    simp only [Real.sign_neg] at this
    refine this.trans ?_
    ring
  · have := pat2 (bp a d) (bq b c) (bp x d) (bq x c) (-bp x a) (-bq x b) A B A' B'
    rw [bp_swap a x, bq_swap b x]
    simp only [Real.sign_neg] at this
    rw [mul_comm (Real.sign (bp a d * -bq x b * (bp a d * bq b c)))]
    refine this.trans ?_
    ring
  · have := pat2 (bp b c) (bq a d) (bp x c) (bq x d) (-bp x b) (-bq x a) A B A' B'
    rw [bp_swap b x, bq_swap a x]
    simp only [Real.sign_neg] at this
    rw [mul_comm (Real.sign (bp b c * bq x d * (bp b c * bq a d)))]
    refine this.trans ?_
    ring
  · have := pat2 (bp b d) (bq a c) (bp x d) (bq x c) (-bp x b) (-bq x a) A B A' B'
    rw [bp_swap b x, bq_swap a x]
    simp only [Real.sign_neg] at this
    rw [mul_comm (Real.sign (bp b d * bq x c * (bp b d * bq a c))),
      mul_comm (Real.sign (bp b d * -bq x a * (bp b d * bq a c)))]
    refine this.trans ?_
    ring
  · have := pat1 (bp c d) (bq a b) (bp x c) (bp x d) (bq x a) (bq x b) A' B' A B
    rw [bp_swap c x, bq_swap a x]
    rw [mul_comm (A + _) (A' + _)]
    exact this

open Classical in
/-- The value of one triple in a wall. -/
lemma perg (e x a b c w n : Space 4) (h0 : e 0 = x 0) (h1 : e 1 = x 1) (h2 : e 2 = w 2)
    (h3 : e 3 = w 3) (ha : inP a ∨ a = w) (hb : inP b ∨ b = w) (hc : inP c ∨ c = w)
    (hw : inQ w) (hn : 0 < bq w n) (A B : ℝ) :
    |lap a b c n| * (A + Real.sign (lap e b c n * lap a b c n) *
        Real.sign (lap a e c n * lap a b c n) * B) =
    bq w n * ((if c = w then
        |bp a b| * (A - Real.sign (bp x a) * Real.sign (bp x b) * B) else 0) +
      (if b = w then |bp a c| * A + bp a c * Real.sign (bp x c) * B else 0) +
      (if a = w then |bp b c| * A + bp b c * Real.sign (bp x c) * B else 0)) := by
  have nw : ∀ v, inP v → v ≠ w := by
    rintro v hv rfl
    rw [inP_l hv] at hn
    exact lt_irrefl _ hn
  have L : ∀ v, inP v → (∀ w, bq v w = 0) ∧ ∀ w, bq w v = 0 := fun v h => ⟨inP_l h, inP_r h⟩
  obtain ⟨w1, w2⟩ : (∀ v, bp w v = 0) ∧ ∀ v, bp v w = 0 := ⟨inQ_l hw, inQ_r hw⟩
  have ep : ∀ v, bp e v = bp x v := fun v => by unfold bp; rw [h0, h1]
  have ep' : ∀ v, bp v e = - bp x v := fun v => by rw [bp_swap, ep]
  have eq : ∀ v, bq e v = bq w v := fun v => by unfold bq; rw [h2, h3]
  have eq' : ∀ v, bq v e = bq v w := fun v => by unfold bq; rw [h2, h3]
  have ww : bq w w = 0 := by unfold bq; ring
  have key1 : ∀ p s : ℝ, |p * bq w n| * (A + Real.sign (s * bq w n * (p * bq w n)) *
      Real.sign (p * bq w n * (p * bq w n)) * B) = bq w n * (|p| * A + p * Real.sign s * B) := by
    intro p s
    rcases lt_trichotomy p 0 with hp | hp | hp
    · simp only [abs_mul, sgn_mul, Real.sign_of_neg hp, Real.sign_of_pos hn, abs_of_neg hp,
        abs_of_pos hn]; ring
    · simp [hp]
    · simp only [abs_mul, sgn_mul, Real.sign_of_pos hp, Real.sign_of_pos hn, abs_of_pos hp,
        abs_of_pos hn]; ring
  have key2 : ∀ p s t : ℝ, |p * bq w n| * (A + Real.sign (s * bq w n * (p * bq w n)) *
      Real.sign (-t * bq w n * (p * bq w n)) * B) =
        bq w n * (|p| * (A - Real.sign t * Real.sign s * B)) := by
    intro p s t
    rcases lt_trichotomy p 0 with hp | hp | hp
    · simp only [abs_mul, sgn_mul, Real.sign_neg, Real.sign_of_neg hp, Real.sign_of_pos hn,
        abs_of_pos hn]; ring
    · simp [hp]
    · simp only [abs_mul, sgn_mul, Real.sign_neg, Real.sign_of_pos hp, Real.sign_of_pos hn,
        abs_of_pos hn]; ring
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · simp [lap, L _ ha, L _ hb, L _ hc, nw _ ha, nw _ hb, nw _ hc]
  · rw [hc]
    simp only [lap, L _ ha, L _ hb, w1, w2, if_neg (nw _ ha), if_neg (nw _ hb),
      if_true, ep, ep', eq, eq', ww, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    exact key2 _ _ _
  · rw [hb]
    simp only [lap, L _ ha, L _ hc, w1, w2, if_neg (nw _ ha), if_neg (nw _ hc),
      if_true, ep, ep', eq, eq', ww, mul_zero, zero_mul, add_zero, zero_add, sub_zero, zero_sub,
      neg_mul_neg, abs_neg]
    exact key1 _ _
  · rw [hb, hc]
    simp [lap, L _ ha, w1, w2, nw _ ha, ww]
  · rw [ha]
    simp only [lap, L _ hb, L _ hc, w1, w2, if_neg (nw _ hb), if_neg (nw _ hc),
      if_true, ep, ep', eq, eq', ww, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    rw [mul_comm (Real.sign (bp b c * bq w n * (bp b c * bq w n)))]
    exact key1 _ _
  · rw [ha, hc]
    simp [lap, L _ hb, w1, w2, nw _ hb, ww]
  · rw [ha, hb]
    simp [lap, L _ hc, w1, w2, nw _ hc, ww]
  · rw [ha, hb, hc]
    simp [lap, w1, w2, ww]

/-! ### Quadratic forms -/

private def Sf {ι : Type} [Fintype ι] (P : ι → ι → ℝ) (a b : ι → ℝ) : ℝ :=
  ∑ i, ∑ k, P i k * (a i * b k)

private def psd {ι : Type} [Fintype ι] (P : ι → ι → ℝ) : Prop :=
  (∀ i k, P i k = P k i) ∧ ∀ c, 0 ≤ Sf P c c

lemma min_nonneg {ι : Type} [DecidableEq ι] (T c : ι → ℝ) (s : Finset ι) :
    ∀ m, (∀ i ∈ s, m ≤ T i) → 0 ≤ ∑ i ∈ s, ∑ k ∈ s, c i * c k * (min (T i) (T k) - m) := by
  induction s using Finset.induction_on_min_value T with
  | empty => intro m _; simp
  | insert a s ha hmin ih =>
    intro m hm
    have h1 : ∑ i ∈ insert a s, ∑ k ∈ insert a s, c i * c k * (min (T i) (T k) - T a) =
        ∑ i ∈ s, ∑ k ∈ s, c i * c k * (min (T i) (T k) - T a) := by
      rw [Finset.sum_insert ha]
      have z : ∑ k ∈ insert a s, c a * c k * (min (T a) (T k) - T a) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have : T a ≤ T k := by
          rcases Finset.mem_insert.1 hk with h | h
          · rw [h]
          · exact hmin k h
        rw [min_eq_left this]; ring
      rw [z, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_insert ha, min_eq_right (hmin i hi)]; ring
    have h2 : ∑ i ∈ insert a s, ∑ k ∈ insert a s, c i * c k * (min (T i) (T k) - m) =
        ∑ i ∈ insert a s, ∑ k ∈ insert a s, c i * c k * (min (T i) (T k) - T a) +
          (T a - m) * ((∑ i ∈ insert a s, c i) * ∑ i ∈ insert a s, c i) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h2, h1]
    exact add_nonneg (ih (T a) hmin) (mul_nonneg
      (sub_nonneg.2 (hm a (Finset.mem_insert_self a s))) (mul_self_nonneg _))

/-- The planar kernel is a rank two part minus a positive semidefinite part. -/
lemma kernel {ι : Type} [Fintype ι] (h T : ι → ℝ) (D : ι → ι → ℝ)
    (hD : ∀ i k, D i k = h i * h k * |T i - T k|) :
    ∃ (K : ι → ι → ℝ) (g : ι → ℝ), psd K ∧ ∀ i k, D i k = h i * g k + g i * h k - K i k := by
  classical
  set N := ∑ i, |T i| with hN
  have hT : ∀ i, 0 ≤ T i + N := fun i => by
    have h1 : |T i| ≤ N := Finset.single_le_sum (f := fun i => |T i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := neg_abs_le (T i)
    linarith
  refine ⟨fun i k => h i * h k * (2 * min (T i + N) (T k + N)), fun i => h i * (T i + N),
    ⟨fun i k => by
      show h i * h k * (2 * min (T i + N) (T k + N)) = h k * h i * (2 * min (T k + N) (T i + N))
      rw [min_comm]; ring, fun c => ?_⟩, fun i k => ?_⟩
  · have := min_nonneg (fun i => T i + N) (fun i => h i * c i) Finset.univ 0 (fun i _ => hT i)
    have e : Sf (fun i k => h i * h k * (2 * min (T i + N) (T k + N))) c c =
        2 * ∑ i, ∑ k, h i * c i * (h k * c k) * (min (T i + N) (T k + N) - 0) := by
      unfold Sf
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    exact mul_nonneg (by norm_num) this
  · rw [hD]
    show h i * h k * |T i - T k| = h i * (h k * (T k + N)) + h i * (T i + N) * h k -
      h i * h k * (2 * min (T i + N) (T k + N))
    rcases le_total (T i) (T k) with hh | hh
    · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

lemma swap4 {ι : Type} [Fintype ι] (X : ι → ι → ι → ι → ℝ) :
    ∑ j, ∑ l, ∑ i, ∑ k, X i k j l = ∑ i, ∑ k, ∑ j, ∑ l, X i k j l :=
  calc ∑ j, ∑ l, ∑ i, ∑ k, X i k j l = ∑ j, ∑ i, ∑ l, ∑ k, X i k j l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ l, ∑ k, X i k j l := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, ∑ l, X i k j l :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, ∑ l, X i k j l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The tensor product form. -/
private def Ph {ι : Type} [Fintype ι] (P Q R : ι → ι → ℝ) : ℝ :=
  ∑ j, ∑ l, Q j l * Sf P (fun i => R i j) (fun i => R i l)

lemma Ph_swap {ι : Type} [Fintype ι] (P Q R : ι → ι → ℝ) :
    Ph P Q R = ∑ i, ∑ k, P i k * Sf Q (R i) (R k) := by
  unfold Ph Sf
  simp only [Finset.mul_sum]
  rw [swap4 (fun i k j l => Q j l * (P i k * (R i j * R k l)))]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

lemma psd_mat {ι : Type} [Fintype ι] (P : ι → ι → ℝ) (h : psd P) :
    (Matrix.of P).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i k
    simp [Matrix.conjTranspose_apply, h.1 k i]
  · have := h.2 x
    have e : star x ⬝ᵥ (Matrix.of P).mulVec x = Sf P x x := by
      unfold Sf
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e]; exact this

lemma Ph_nonneg {ι : Type} [Fintype ι] (P Q R : ι → ι → ℝ) (hP : psd P) (hQ : psd Q) :
    0 ≤ Ph P Q R := by
  have h := ((psd_mat P hP).kronecker (psd_mat Q hQ)).dotProduct_mulVec_nonneg
    (fun x : ι × ι => R x.1 x.2)
  have e : star (fun x : ι × ι => R x.1 x.2) ⬝ᵥ
      (Matrix.kroneckerMap (fun a b => a * b) (Matrix.of P) (Matrix.of Q)).mulVec
        (fun x : ι × ι => R x.1 x.2) = Ph P Q R := by
    rw [Ph_swap]
    unfold Sf
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.of_apply, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  rw [← e]; exact h

lemma Sf_split {ι : Type} [Fintype ι] (h g : ι → ℝ) (D K : ι → ι → ℝ)
    (hD : ∀ i k, D i k = h i * g k + g i * h k - K i k) (a b : ι → ℝ) :
    Sf D a b = (∑ i, h i * a i) * (∑ k, g k * b k) + (∑ i, g i * a i) * (∑ k, h k * b k) -
      Sf K a b := by
  unfold Sf
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [hD]; ring

/-- The part of the form given by the balanced matrix. -/
lemma Ph_balanced {ι : Type} [Fintype ι] (h1 g1 h2 g2 : ι → ℝ) (D1 K1 D2 K2 R : ι → ι → ℝ)
    (hD1 : ∀ i k, D1 i k = h1 i * g1 k + g1 i * h1 k - K1 i k)
    (hD2 : ∀ i k, D2 i k = h2 i * g2 k + g2 i * h2 k - K2 i k)
    (p1 : psd K1) (p2 : psd K2) (r1 : ∀ j, ∑ i, h1 i * R i j = 0)
    (r2 : ∀ i, ∑ j, h2 j * R i j = 0) : 0 ≤ Ph D1 D2 R := by
  have e1 : ∀ Q, Ph D1 Q R = - Ph K1 Q R := by
    intro Q
    unfold Ph
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Sf_split h1 g1 D1 K1 hD1, r1, r1]; ring
  have e2 : Ph K1 D2 R = - Ph K1 K2 R := by
    rw [Ph_swap, Ph_swap]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Sf_split h2 g2 D2 K2 hD2, r2, r2]; ring
  rw [e1, e2, neg_neg]
  exact Ph_nonneg _ _ _ p1 p2

/-- The planar inequality: the complement of the constant direction is positive semidefinite. -/
lemma planar {ι : Type} [Fintype ι] (h g : ι → ℝ) (D K : ι → ι → ℝ) (hh : ∀ i, 0 ≤ h i)
    (hD : ∀ i k, D i k = h i * g k + g i * h k - K i k) (p : psd K)
    (hs : ∀ i k, D i k = D k i) (m : ℝ) (hm : m = ∑ i, ∑ k, D i k) (hm0 : 0 < m)
    (hz : ∀ i k, h i = 0 → D i k = 0) :
    psd fun i k => (∑ l, D i l) * (∑ l, D k l) / m - D i k := by
  refine ⟨fun i k => by
    show (∑ l, D i l) * (∑ l, D k l) / m - D i k = (∑ l, D k l) * (∑ l, D i l) / m - D k i
    rw [hs i k]; ring, fun c => ?_⟩
  set r : ι → ℝ := fun i => ∑ l, D i l with hr
  set H := ∑ i, h i with hH
  have hH0 : H ≠ 0 := by
    intro h0
    have : ∀ i, h i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hh i).1 h0 i (Finset.mem_univ i)
    have : m = 0 := by
      rw [hm]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => hz i k (this i)
    exact hm0.ne' this
  set t := (∑ i, h i * c i) / H with ht
  have hb : ∑ i, h i * (c i - t) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [← hH, ht]; field_simp; ring
  have h1 : Sf D (fun i => c i - t) (fun i => c i - t) ≤ 0 := by
    rw [Sf_split h g D K hD, hb]
    have := p.2 (fun i => c i - t)
    linarith
  set ρ := ∑ i, r i * c i with hρ
  have h2 : Sf D (fun i => c i - t) (fun i => c i - t) = Sf D c c - 2 * t * ρ + t ^ 2 * m := by
    have e1 : ρ = ∑ i, ∑ k, D i k * c i := by
      rw [hρ]; exact Finset.sum_congr rfl fun i _ => by rw [hr, Finset.sum_mul]
    have e2 : ρ = ∑ i, ∑ k, D i k * c k := by
      rw [e1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [hs]
    have e3 : Sf D (fun i => c i - t) (fun i => c i - t) =
        Sf D c c - t * (∑ i, ∑ k, D i k * c i) - t * (∑ i, ∑ k, D i k * c k) + t ^ 2 * m := by
      unfold Sf
      rw [hm]
      simp only [hr, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [e3, ← e1, ← e2]; ring
  have h3 : Sf (fun i k => r i * r k / m - D i k) c c = ρ * ρ / m - Sf D c c := by
    unfold Sf
    rw [hρ, Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  change 0 ≤ Sf (fun i k => r i * r k / m - D i k) c c
  rw [h3]
  have h4 : ρ * ρ / m - 2 * t * ρ + t ^ 2 * m = (ρ - t * m) ^ 2 / m := by field_simp; ring
  have h5 : 0 ≤ (ρ - t * m) ^ 2 / m := div_nonneg (sq_nonneg _) hm0.le
  linarith

/-- The part of the form given by the matrix A. -/
lemma Ph_wall {ι : Type} [Fintype ι] (D1 D2 A : ι → ι → ℝ) (m1 m2 F1 F2 : ℝ)
    (s1 : ∀ i k, D1 i k = D1 k i) (s2 : ∀ i k, D2 i k = D2 k i)
    (e1 : m1 = ∑ i, ∑ k, D1 i k) (e2 : m2 = ∑ i, ∑ k, D2 i k) (h1 : 0 < m1) (h2 : 0 < m2)
    (q1 : psd fun i k => (∑ l, D1 i l) * (∑ l, D1 k l) / m1 - D1 i k)
    (q2 : psd fun i k => (∑ l, D2 i l) * (∑ l, D2 k l) / m2 - D2 i k)
    (w1 : ∀ j l, (∑ i, (∑ k, D1 i k) * A i j + F1 / 2) * D2 j l = 0)
    (w2 : ∀ i k, (∑ j, (∑ l, D2 j l) * A i j + F2 / 2) * D1 i k = 0) :
    0 ≤ 2 * (F1 * F2) + 4 * Ph D1 D2 A := by
  set r1 : ι → ℝ := fun i => ∑ k, D1 i k with hr1
  set r2 : ι → ℝ := fun i => ∑ k, D2 i k with hr2
  set α : ι → ℝ := fun j => ∑ i, r1 i * A i j with hα
  set β : ι → ℝ := fun i => ∑ j, r2 j * A i j with hβ
  set Q1 : ι → ι → ℝ := fun i k => r1 i * r1 k / m1 - D1 i k with hQ1
  set Q2 : ι → ι → ℝ := fun i k => r2 i * r2 k / m2 - D2 i k with hQ2
  have w1' : ∀ j l, α j * D2 j l = -F1 / 2 * D2 j l := fun j l => by
    have := w1 j l; change (α j + F1 / 2) * D2 j l = 0 at this; linarith
  have w2' : ∀ i k, β i * D1 i k = -F2 / 2 * D1 i k := fun i k => by
    have := w2 i k; change (β i + F2 / 2) * D1 i k = 0 at this; linarith
  have b1 : ∀ i, β i * r1 i = -F2 / 2 * r1 i := fun i => by
    rw [hr1]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => w2' i k
  have a1 : ∀ i, α i * r2 i = -F1 / 2 * r2 i := fun i => by
    rw [hr2]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => w1' i k
  have sm1 : ∑ i, r1 i = m1 := e1.symm
  have sm2 : ∑ i, r2 i = m2 := e2.symm
  have rel : F1 * m2 = F2 * m1 := by
    have x1 : ∑ j, α j * r2 j = -F1 / 2 * m2 := by
      rw [← sm2, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => a1 k
    have x2 : ∑ j, β j * r1 j = -F2 / 2 * m1 := by
      rw [← sm1, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => b1 k
    have x3 : ∑ j, α j * r2 j = ∑ j, β j * r1 j := by
      simp only [hα, hβ, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    linarith
  have sfd : ∀ a b : ι → ℝ, Sf D1 a b = (∑ i, r1 i * a i) * (∑ i, r1 i * b i) / m1 - Sf Q1 a b := by
    intro a b
    unfold Sf
    rw [Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [hQ1]; ring
  have sfd2 : ∀ a b : ι → ℝ, Sf D2 a b = (∑ i, r2 i * a i) * (∑ i, r2 i * b i) / m2 - Sf Q2 a b := by
    intro a b
    unfold Sf
    rw [Finset.sum_mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp only [hQ2]; ring
  have c1 : Ph D1 D2 A = F1 ^ 2 / 4 * m2 / m1 - Ph Q1 D2 A := by
    have : F1 ^ 2 / 4 * m2 / m1 = ∑ j, ∑ l, D2 j l * (α j * α l / m1) := by
      rw [e2, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      have y1 := w1' j l
      have y2 := w1' l j
      rw [s2 l j] at y2
      have : D2 j l * (α j * α l) = F1 ^ 2 / 4 * D2 j l := by
        linear_combination α l * y1 - F1 / 2 * y2
      rw [mul_div_assoc', this]
    rw [this]
    unfold Ph
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sfd]; ring
  have c2 : Ph Q1 D2 A = - Ph Q1 Q2 A := by
    have : ∑ i, ∑ k, Q1 i k * (β i * β k / m2) = 0 := by
      have z : ∀ i k, Q1 i k * (β i * β k / m2) =
          F2 ^ 2 / 4 / m2 * (r1 i * r1 k / m1 - D1 i k) := by
        intro i k
        have y1 := w2' i k
        have y2 := w2' k i
        rw [s1 k i] at y2
        have y3 : D1 i k * (β i * β k) = F2 ^ 2 / 4 * D1 i k := by
          linear_combination β k * y1 - F2 / 2 * y2
        have y4 : r1 i * r1 k * (β i * β k) = F2 ^ 2 / 4 * (r1 i * r1 k) := by
          linear_combination β k * r1 k * b1 i - F2 / 2 * r1 i * b1 k
        simp only [hQ1]
        linear_combination (1 / m1 / m2) * y4 - (1 / m2) * y3
      simp only [z, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div]
      have e1' : ∑ i, ∑ k, D1 i k = m1 := e1.symm
      have e3 : (∑ i, r1 i * ∑ k, r1 k) = m1 * m1 := by rw [← Finset.sum_mul, sm1]
      rw [e3, e1', mul_self_div_self, sub_self, mul_zero]
    rw [Ph_swap, Ph_swap, ← sub_zero (∑ i, ∑ k, Q1 i k * Sf D2 (A i) (A k)), ← this,
      ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [sfd2]; ring
  have hn := Ph_nonneg Q1 Q2 A q1 q2
  have f1 : F1 = F2 * m1 / m2 := by field_simp; linarith
  have f2 : F1 ^ 2 / 4 * m2 / m1 = F1 * F2 / 4 := by rw [f1]; field_simp
  have f3 : 0 ≤ F1 * F2 := by
    rw [f1]
    have : F2 * m1 / m2 * F2 = F2 ^ 2 * (m1 / m2) := by ring
    rw [this]; positivity
  rw [c1, c2, f2]
  linarith

/-! ### Coordinates -/

/-- The coordinates of a vector. -/
private noncomputable def hat (m : Fin 4 → Space 4) (v : Space 4) : Space 4 :=
  (Matrix.of m).mulVec v

lemma hat_rows (m : Fin 4 → Space 4) (a b c d : Space 4) :
    (Matrix.of ![a, b, c, d]).det * (Matrix.of m).det =
      lap (hat m a) (hat m b) (hat m c) (hat m d) := by
  have : Matrix.of ![hat m a, hat m b, hat m c, hat m d] =
      Matrix.of ![a, b, c, d] * (Matrix.of m).transpose := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply, hat, Matrix.mulVec, dotProduct, mul_comm]
  rw [← det_lap, this, Matrix.det_mul, Matrix.det_transpose]

lemma sgn_scale (a b d : ℝ) (hd : d ≠ 0) :
    Real.sign (a * b) = Real.sign ((a * d) * (b * d)) := by
  rw [show a * d * (b * d) = a * b * (d * d) by ring, sgn_mul (a * b) (d * d),
    Real.sign_of_pos (mul_self_pos.2 hd), mul_one]

lemma up0 (a b c d x : Space 4) :
    (Matrix.of ![a, b, c, d]).updateRow 0 x = Matrix.of ![x, b, c, d] := by
  ext i j; fin_cases i <;> simp [Matrix.updateRow_apply]
lemma up1 (a b c d x : Space 4) :
    (Matrix.of ![a, b, c, d]).updateRow 1 x = Matrix.of ![a, x, c, d] := by
  ext i j; fin_cases i <;> simp [Matrix.updateRow_apply]
lemma up2 (a b c d x : Space 4) :
    (Matrix.of ![a, b, c, d]).updateRow 2 x = Matrix.of ![a, b, x, d] := by
  ext i j; fin_cases i <;> simp [Matrix.updateRow_apply]
lemma up3 (a b c d x : Space 4) :
    (Matrix.of ![a, b, c, d]).updateRow 3 x = Matrix.of ![a, b, c, x] := by
  ext i j; fin_cases i <;> simp [Matrix.updateRow_apply]

lemma rows4 {ι : Type} (u : ι → Space 4) (a b c d : ι) :
    rows u ![a, b, c, d] = Matrix.of ![u a, u b, u c, u d] := by
  ext i j; fin_cases i <;> rfl

lemma sum3 {ι : Type} [Fintype ι] (F : (Fin 3 → ι) → ℝ) :
    ∑ g, F g = ∑ x, ∑ y, ∑ z, F ![x, y, z] := by
  let e : (ι × ι × ι) ≃ (Fin 3 → ι) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun f => (f 0, f 1, f 2)
      left_inv := fun p => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

lemma sum4 {ι : Type} [Fintype ι] (F : (Fin 4 → ι) → ℝ) :
    ∑ g, F g = ∑ w, ∑ x, ∑ y, ∑ z, F ![w, x, y, z] := by
  let e : (ι × ι × ι × ι) ≃ (Fin 4 → ι) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      invFun := fun f => (f 0, f 1, f 2, f 3)
      left_inv := fun p => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

lemma hodge_lap {ι : Type} [Fintype ι] (m : Fin 4 → Space 4) (hm : (Matrix.of m).det ≠ 0)
    (u : ι → Space 4) (ξ : Space 4) (A B : ι → ι → ℝ) (p : ι → Space 4) (x : Space 4)
    (hp : p = fun i => hat m (u i)) (hx : x = hat m ξ) :
    matHodge u ξ A B * |(Matrix.of m).det| = ∑ a, ∑ b, ∑ c, ∑ d,
      |lap (p a) (p b) (p c) (p d)| * ((A a b +
          Real.sign (lap x (p b) (p c) (p d) * lap (p a) (p b) (p c) (p d)) *
          Real.sign (lap (p a) x (p c) (p d) * lap (p a) (p b) (p c) (p d)) * B a b) *
        (A c d + Real.sign (lap (p a) (p b) x (p d) * lap (p a) (p b) (p c) (p d)) *
          Real.sign (lap (p a) (p b) (p c) x * lap (p a) (p b) (p c) (p d)) * B c d)) := by
  unfold matHodge
  rw [sum4]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  show |(rows u ![a, b, c, d]).det| * ((A a b + vsign u ξ ![a, b, c, d] 0 *
    vsign u ξ ![a, b, c, d] 1 * B a b) * (A c d + vsign u ξ ![a, b, c, d] 2 *
    vsign u ξ ![a, b, c, d] 3 * B c d)) * |(Matrix.of m).det| = _
  unfold vsign
  rw [rows4, up0, up1, up2, up3, mul_right_comm, ← abs_mul, sgn_scale _ _ _ hm,
    sgn_scale (Matrix.of ![u a, ξ, u c, u d]).det _ _ hm,
    sgn_scale (Matrix.of ![u a, u b, ξ, u d]).det _ _ hm,
    sgn_scale (Matrix.of ![u a, u b, u c, ξ]).det _ _ hm]
  simp only [hat_rows, hp, hx]

/-- The balance equations in coordinates. -/
lemma bal {ι : Type} [Fintype ι] (m : Fin 4 → Space 4) (u : ι → Space 4) (B : ι → ι → ℝ)
    (sB : ∀ i j, B i j = B j i) (rB : ∀ i, ∑ j, B i j • u j = 0) (j : ι) (k : Fin 4) :
    ∑ i, hat m (u i) k * B i j = 0 := by
  have h : hat m (∑ i, B j i • u i) k = ∑ i, hat m (u i) k * B i j := by
    unfold hat
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, sB j i, mul_comm]
  rw [← h, rB j]
  simp [hat]

lemma bal_bp {ι : Type} [Fintype ι] (p : ι → Space 4) (B : ι → ι → ℝ)
    (h : ∀ j k, ∑ i, p i k * B i j = 0) (v : Space 4) (j : ι) :
    ∑ i, bp v (p i) * B i j = 0 := by
  have : ∑ i, bp v (p i) * B i j = v 0 * ∑ i, p i 1 * B i j - v 1 * ∑ i, p i 0 * B i j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold bp; ring
  rw [this, h, h]; ring

lemma bal_bq {ι : Type} [Fintype ι] (p : ι → Space 4) (B : ι → ι → ℝ)
    (h : ∀ j k, ∑ i, p i k * B i j = 0) (v : Space 4) (j : ι) :
    ∑ i, bq v (p i) * B i j = 0 := by
  have : ∑ i, bq v (p i) * B i j = v 2 * ∑ i, p i 3 * B i j - v 3 * ∑ i, p i 2 * B i j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by unfold bq; ring
  rw [this, h, h]; ring

private noncomputable def F1 {ι : Type} [Fintype ι] (p : ι → Space 4) (x : Space 4)
    (A B : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ k, |bp (p i) (p k)| *
    (A i k - Real.sign (bp x (p i)) * Real.sign (bp x (p k)) * B i k)
private noncomputable def F2 {ι : Type} [Fintype ι] (p : ι → Space 4) (x : Space 4)
    (A B : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ k, |bq (p i) (p k)| *
    (A i k - Real.sign (bq x (p i)) * Real.sign (bq x (p k)) * B i k)

lemma sum_t2 {ι : Type} [Fintype ι] (p : ι → Space 4) (x : Space 4) (A B : ι → ι → ℝ)
    (h : ∀ j k, ∑ i, p i k * B i j = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, t2 x (p a) (p b) (p c) (p d) (A a b) (B a b) (A c d) (B c d) =
      Ph (fun i k => |bp (p i) (p k)|) (fun i k => |bq (p i) (p k)|) A +
      Ph (fun i k => |bp (p i) (p k)|) (fun i k => |bq (p i) (p k)|)
        (fun i j => Real.sign (bp x (p i)) * Real.sign (bq x (p j)) * B i j) := by
  have c1 : ∑ a, ∑ c, ∑ b, ∑ d, bp (p a) (p c) * bq (p b) (p d) *
      (Real.sign (bp x (p c)) * Real.sign (bq x (p d)) * (B a b * A c d)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d _ => ?_
    have := bal_bp p B h (p c) b
    calc _ = ∑ a, (-(bq (p b) (p d) * (Real.sign (bp x (p c)) * Real.sign (bq x (p d)) *
          A c d))) * (bp (p c) (p a) * B a b) :=
          Finset.sum_congr rfl fun a _ => by rw [bp_swap (p a)]; ring
      _ = 0 := by rw [← Finset.mul_sum, this, mul_zero]
  have c2 : ∑ a, ∑ c, ∑ b, ∑ d, bp (p a) (p c) * bq (p b) (p d) *
      (Real.sign (bp x (p a)) * Real.sign (bq x (p b)) * (A a b * B c d)) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d _ => ?_
    have := bal_bp p B h (p a) d
    calc _ = ∑ c, (bq (p b) (p d) * (Real.sign (bp x (p a)) * Real.sign (bq x (p b)) *
          A a b)) * (bp (p a) (p c) * B c d) := Finset.sum_congr rfl fun c _ => by ring
      _ = 0 := by rw [← Finset.mul_sum, this, mul_zero]
  rw [Ph_swap, Ph_swap, ← add_zero (_ + _), ← c1, ← add_zero (_ + _), ← c2]
  unfold Sf
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun d _ => ?_
  unfold t2
  ring

lemma sum_prod4 {ι : Type} [Fintype ι] (X Y : ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, X a b * Y c d = (∑ a, ∑ b, X a b) * ∑ c, ∑ d, Y c d := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- The Hodge value splits over the two planes. -/
lemma hodge_split {ι : Type} [Fintype ι] (m : Fin 4 → Space 4) (hm : (Matrix.of m).det ≠ 0)
    (u : ι → Space 4) (ξ : Space 4) (A B : ι → ι → ℝ) (p : ι → Space 4) (x : Space 4)
    (hp : p = fun i => hat m (u i)) (hx : x = hat m ξ) (hty : ∀ i, inP (p i) ∨ inQ (p i))
    (sA : ∀ i j, A i j = A j i) (sB : ∀ i j, B i j = B j i)
    (h : ∀ j k, ∑ i, p i k * B i j = 0) :
    matHodge u ξ A B * |(Matrix.of m).det| = 2 * (F1 p x A B * F2 p x A B) +
      4 * (Ph (fun i k => |bp (p i) (p k)|) (fun i k => |bq (p i) (p k)|) A +
      Ph (fun i k => |bp (p i) (p k)|) (fun i k => |bq (p i) (p k)|)
        (fun i j => Real.sign (bp x (p i)) * Real.sign (bq x (p j)) * B i j)) := by
  rw [hodge_lap m hm u ξ A B p x hp hx, ← sum_t2 p x A B h]
  set T : ι → ι → ι → ι → ℝ := fun a b c d =>
    t2 x (p a) (p b) (p c) (p d) (A a b) (B a b) (A c d) (B c d) with hT
  have e : ∀ a b c d, |lap (p a) (p b) (p c) (p d)| * ((A a b +
          Real.sign (lap x (p b) (p c) (p d) * lap (p a) (p b) (p c) (p d)) *
          Real.sign (lap (p a) x (p c) (p d) * lap (p a) (p b) (p c) (p d)) * B a b) *
        (A c d + Real.sign (lap (p a) (p b) x (p d) * lap (p a) (p b) (p c) (p d)) *
          Real.sign (lap (p a) (p b) (p c) x * lap (p a) (p b) (p c) (p d)) * B c d)) =
      (|bp (p a) (p b)| * (A a b - Real.sign (bp x (p a)) * Real.sign (bp x (p b)) * B a b)) *
        (|bq (p c) (p d)| * (A c d - Real.sign (bq x (p c)) * Real.sign (bq x (p d)) * B c d)) +
      (|bq (p a) (p b)| * (A a b - Real.sign (bq x (p a)) * Real.sign (bq x (p b)) * B a b)) *
        (|bp (p c) (p d)| * (A c d - Real.sign (bp x (p c)) * Real.sign (bp x (p d)) * B c d)) +
      T a b c d + T a b d c + T b a c d + T b a d c := by
    intro a b c d
    rw [perf x (p a) (p b) (p c) (p d) (hty a) (hty b) (hty c) (hty d)]
    simp only [hT]
    rw [sA d c, sB d c, sA b a, sB b a]
    unfold t1
    ring
  have i1 : ∑ a, ∑ b, ∑ c, ∑ d, T a b d c = ∑ a, ∑ b, ∑ c, ∑ d, T a b c d :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have i2 : ∑ a, ∑ b, ∑ c, ∑ d, T b a c d = ∑ a, ∑ b, ∑ c, ∑ d, T a b c d := Finset.sum_comm
  have i3 : ∑ a, ∑ b, ∑ c, ∑ d, T b a d c = ∑ a, ∑ b, ∑ c, ∑ d, T a b c d :=
    Finset.sum_comm.trans i1
  simp only [e, Finset.sum_add_distrib]
  rw [i1, i2, i3, sum_prod4, sum_prod4]
  unfold F1 F2
  ring

/-! ### The wall equation of a plane and one line -/

lemma hat_inj (m : Fin 4 → Space 4) (hm : (Matrix.of m).det ≠ 0) (v : Space 4)
    (h : ∀ k, hat m v k = 0) : v = 0 :=
  Matrix.eq_zero_of_mulVec_eq_zero hm (funext h)

lemma hat_comb (m : Fin 4 → Space 4) (s t : ℝ) (v w : Space 4) (k : Fin 4) :
    hat m (s • v + t • w) k = s * hat m v k + t * hat m w k := by
  unfold hat
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  rfl

lemma dot_pos (ν : Space 4) (h : ν ≠ 0) : 0 < dot ν ν := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩

open Classical in
lemma wall_eq {ι : Type} [Fintype ι] (m : Fin 4 → Space 4) (hm : (Matrix.of m).det ≠ 0)
    (u : ι → Space 4) (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j])
    (A B : ι → ι → ℝ) (p : ι → Space 4) (x : Space 4)
    (hp : p = fun i => hat m (u i)) (hty : ∀ i, inP (p i) ∨ inQ (p i))
    (sA : ∀ i j, A i j = A j i) (sB : ∀ i j, B i j = B j i)
    (h : ∀ j k, ∑ i, p i k * B i j = 0) (hE : ∀ i, inP (p i) → bp x (p i) ≠ 0)
    (hx : ¬ inQ x) (hw : wallZero u A B) (j l : ι) (hjl : bq (p j) (p l) ≠ 0) :
    ∑ i, (∑ k, |bp (p i) (p k)|) * A i j + F1 p x A B / 2 = 0 := by
  have pa : ∀ i, hat m (u i) = p i := fun i => by rw [hp]
  have hj : inQ (p j) := (hty j).resolve_left fun hh => hjl (inP_l hh _)
  set w := p j with hwdef
  have ww : bq w w = 0 := by unfold bq; ring
  set ν : Space 4 := fun s => w 2 * m 3 s - w 3 * m 2 s with hνdef
  have hν : ∀ v, dot ν v = bq w (hat m v) := by
    intro v
    simp only [dot, bq, hat, Matrix.mulVec, dotProduct, Matrix.of_apply, hνdef, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hν0 : ν ≠ 0 := by
    intro h0
    have h1 := hν (u l)
    rw [pa, h0] at h1
    exact hjl (h1.symm.trans (by simp [dot]))
  obtain ⟨η, hη⟩ : ∃ η, hat m η = ![x 0, x 1, w 2, w 3] :=
    Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hm.isUnit) _
  have hn : 0 < bq w (hat m ν) := by rw [← hν]; exact dot_pos ν hν0
  have hQ : ∀ i, inQ (p i) → bq w (p i) = 0 → i = j := by
    intro i hi h0
    by_contra hij
    have li := LinearIndependent.pair_iff.1 (hind i j hij)
    have z : ∀ k : Fin 4, (k = 2 ∨ k = 3) → w k = 0 := by
      intro k hk
      refine (li (w k) (-(p i k)) (hat_inj m hm _ fun q => ?_)).1
      rw [hat_comb, pa, pa, ← hwdef]
      unfold bq at h0
      rcases hk with rfl | rfl <;> fin_cases q
      · show w 2 * p i 0 + -(p i 2) * w 0 = 0
        rw [hi.1, hj.1]; ring
      · show w 2 * p i 1 + -(p i 2) * w 1 = 0
        rw [hi.2, hj.2]; ring
      · show w 2 * p i 2 + -(p i 2) * w 2 = 0
        ring
      · show w 2 * p i 3 + -(p i 2) * w 3 = 0
        linarith
      · show w 3 * p i 0 + -(p i 3) * w 0 = 0
        rw [hi.1, hj.1]; ring
      · show w 3 * p i 1 + -(p i 3) * w 1 = 0
        rw [hi.2, hj.2]; ring
      · show w 3 * p i 2 + -(p i 3) * w 2 = 0
        linarith
      · show w 3 * p i 3 + -(p i 3) * w 3 = 0
        ring
    apply hjl
    unfold bq
    rw [z 2 (Or.inl rfl), z 3 (Or.inr rfl)]; ring
  have hiff : ∀ i, p i = w ↔ i = j := fun i =>
    ⟨fun e => hQ i (e ▸ hj) (by rw [e, ww]), fun e => by rw [e]⟩
  have hz := hw ν hν0 η (by rw [hν, hη]; show w 2 * w 3 - w 3 * w 2 = 0; ring) (by
    intro a b _ _ hs
    obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.1 hs
    have hk : ∀ k, s * p a k + t * p b k = (![x 0, x 1, w 2, w 3] : Space 4) k := by
      intro k
      rw [← hη, ← hst, hat_comb, pa, pa]
    have k0 : s * p a 0 + t * p b 0 = x 0 := hk 0
    have k1 : s * p a 1 + t * p b 1 = x 1 := hk 1
    have k2 : s * p a 2 + t * p b 2 = w 2 := hk 2
    have k3 : s * p a 3 + t * p b 3 = w 3 := hk 3
    rcases hty a with ha | ha <;> rcases hty b with hb | hb
    · apply hjl
      unfold bq
      rw [← k2, ← k3, ha.1, ha.2, hb.1, hb.2]; ring
    · apply hE a ha
      unfold bp
      rw [← k0, ← k1, hb.1, hb.2]; ring
    · apply hE b hb
      unfold bp
      rw [← k0, ← k1, ha.1, ha.2]; ring
    · apply hx
      constructor
      · rw [← k0, ha.1, hb.1]; ring
      · rw [← k1, ha.2, hb.2]; ring)
  have term : ∀ a b c : ι, (if ∀ q, dot ν (u ((![a, b, c] : Fin 3 → ι) q)) = 0 then
      |(wallRows u ![a, b, c] ν).det| * (A a b + wallSign u ![a, b, c] ν η 0 *
        wallSign u ![a, b, c] ν η 1 * B a b) else 0) * |(Matrix.of m).det| =
      bq w (hat m ν) * ((if c = j then |bp (p a) (p b)| *
          (A a b - Real.sign (bp x (p a)) * Real.sign (bp x (p b)) * B a b) else 0) +
        (if b = j then |bp (p a) (p c)| * A a b +
          bp (p a) (p c) * Real.sign (bp x (p c)) * B a b else 0) +
        (if a = j then |bp (p b) (p c)| * A a b +
          bp (p b) (p c) * Real.sign (bp x (p c)) * B a b else 0)) := by
    intro a b c
    by_cases hc : ∀ q, dot ν (u ((![a, b, c] : Fin 3 → ι) q)) = 0
    · rw [if_pos hc]
      have ty : ∀ i, dot ν (u i) = 0 → inP (p i) ∨ p i = w := fun i hi =>
        (hty i).imp_right fun hh => (hiff i).2 (hQ i hh (by rw [← pa, ← hν]; exact hi))
      have := perg (hat m η) x (p a) (p b) (p c) w (hat m ν) (by rw [hη]; rfl) (by rw [hη]; rfl)
        (by rw [hη]; rfl) (by rw [hη]; rfl) (ty a (hc 0)) (ty b (hc 1)) (ty c (hc 2)) hj hn
        (A a b) (B a b)
      simp only [hiff] at this
      rw [← this]
      unfold wallSign
      rw [show wallRows u ![a, b, c] ν = Matrix.of ![u a, u b, u c, ν] from rfl, up0, up1,
        mul_right_comm, ← abs_mul, sgn_scale _ _ _ hm,
        sgn_scale (Matrix.of ![u a, η, u c, ν]).det _ _ hm]
      simp only [hat_rows, pa]
    · rw [if_neg hc, zero_mul]
      have bad : ∀ i, dot ν (u i) ≠ 0 → inQ (p i) ∧ i ≠ j := by
        intro i hi
        rw [hν, pa] at hi
        refine ⟨(hty i).resolve_left fun hh => hi (inP_r hh _), ?_⟩
        rintro rfl
        exact hi ww
      push Not at hc
      obtain ⟨q, hq⟩ := hc
      fin_cases q
      · obtain ⟨b1, b2⟩ := bad a hq
        simp [inQ_l b1, inQ_r b1, b2]
      · obtain ⟨b1, b2⟩ := bad b hq
        simp [inQ_l b1, inQ_r b1, b2]
      · obtain ⟨b1, b2⟩ := bad c hq
        simp [inQ_l b1, inQ_r b1, b2]
  have hz2 : wallSum u ν η A B * |(Matrix.of m).det| = 0 := by rw [hz, zero_mul]
  unfold wallSum at hz2
  rw [sum3] at hz2
  simp only [Finset.sum_mul] at hz2
  have hz3 := (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => (term a b c).symm).trans hz2
  simp only [← Finset.mul_sum] at hz3
  have hz4 := (mul_eq_zero.1 hz3).resolve_left hn.ne'
  simp only [Finset.sum_add_distrib] at hz4
  have s1 : ∑ a, ∑ b, ∑ c, (if c = j then |bp (p a) (p b)| *
      (A a b - Real.sign (bp x (p a)) * Real.sign (bp x (p b)) * B a b) else 0) =
      F1 p x A B := by
    unfold F1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp
  have cr : ∑ a, ∑ c, bp (p a) (p c) * Real.sign (bp x (p c)) * B a j = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    have := bal_bp p B h (p c) j
    calc _ = ∑ a, (-Real.sign (bp x (p c))) * (bp (p c) (p a) * B a j) :=
          Finset.sum_congr rfl fun a _ => by rw [bp_swap (p a)]; ring
      _ = 0 := by rw [← Finset.mul_sum, this, mul_zero]
  have s2 : ∑ a, ∑ b, ∑ c, (if b = j then |bp (p a) (p c)| * A a b +
      bp (p a) (p c) * Real.sign (bp x (p c)) * B a b else 0) =
      ∑ i, (∑ k, |bp (p i) (p k)|) * A i j := by
    refine Eq.trans ?_ ((congrArg (fun z => (∑ i, (∑ k, |bp (p i) (p k)|) * A i j) + z) cr).trans
      (add_zero _))
    beta_reduce
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by simp
  have s3 : ∑ a, ∑ b, ∑ c, (if a = j then |bp (p b) (p c)| * A a b +
      bp (p b) (p c) * Real.sign (bp x (p c)) * B a b else 0) =
      ∑ i, (∑ k, |bp (p i) (p k)|) * A i j := by
    rw [Finset.sum_eq_single j (fun a _ ha => by simp [ha]) (by simp),
      ← add_zero (∑ i, (∑ k, |bp (p i) (p k)|) * A i j), ← cr, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by rw [if_pos rfl, sA j a, sB j a]
  rw [s1, s2, s3] at hz4
  linarith

/-! ### Assembly -/

lemma sign_real {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 ∨ ((Equiv.Perm.sign σ : ℤ) : ℝ) = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma E_ne {ι : Type} (m : Fin 4 → Space 4) (hm : (Matrix.of m).det ≠ 0)
    (u : ι → Space 4) (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) (ξ : Space 4)
    (hξ : generic u ξ) (p : ι → Space 4) (hp : p = fun i => hat m (u i))
    (hty : ∀ i, inP (p i) ∨ inQ (p i)) (i0 k0 j0 l0 : ι) (h1 : bp (p i0) (p k0) ≠ 0)
    (h2 : bq (p j0) (p l0) ≠ 0) (i : ι) (hi : inP (p i)) : bp (hat m ξ) (p i) ≠ 0 := by
  have pa : ∀ i, hat m (u i) = p i := fun i => by rw [hp]
  have hu : u i ≠ 0 := by
    have hne : i0 ≠ k0 := by
      rintro rfl
      exact h1 (by unfold bp; ring)
    by_cases h : i = i0
    · have := (hind i k0 (h ▸ hne)).ne_zero 0
      simpa using this
    · have := (hind i i0 h).ne_zero 0
      simpa using this
  obtain ⟨k, hk⟩ : ∃ k, bp (p i) (p k) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have a1 := hcon i0
    have a2 := hcon k0
    unfold bp at a1 a2 h1
    apply hu
    apply hat_inj m hm
    rw [pa]
    intro q
    fin_cases q
    · refine (mul_eq_zero.1 (?_ : p i 0 * (p i0 0 * p k0 1 - p i0 1 * p k0 0) = 0)).resolve_right h1
      linear_combination p i0 0 * a2 - p k0 0 * a1
    · refine (mul_eq_zero.1 (?_ : p i 1 * (p i0 0 * p k0 1 - p i0 1 * p k0 0) = 0)).resolve_right h1
      linear_combination p i0 1 * a2 - p k0 1 * a1
    · exact hi.1
    · exact hi.2
  have tk : inP (p k) := (hty k).resolve_right fun h => hk (inQ_r h _)
  have tj : inQ (p j0) := (hty j0).resolve_left fun h => h2 (inP_l h _)
  have tl : inQ (p l0) := (hty l0).resolve_left fun h => h2 (inP_r h _)
  have lp : ∀ v, lap (p i) v (p j0) (p l0) = bp (p i) v * bq (p j0) (p l0) := by
    intro v
    simp only [lap, inP_l hi, inQ_l tj, inQ_r tj, inQ_r tl]
    ring
  have hd : (rows u ![i, k, j0, l0]).det ≠ 0 := by
    intro h0
    have := hat_rows m (u i) (u k) (u j0) (u l0)
    rw [← rows4, h0, zero_mul, pa, pa, pa, pa, lp] at this
    exact mul_ne_zero hk h2 this.symm
  have := hξ _ 1 hd
  rw [rows4, up1] at this
  have h3 := mul_ne_zero this hm
  rw [hat_rows, pa, pa, pa, lp] at h3
  rw [bp_swap]
  exact neg_ne_zero.2 (left_ne_zero_of_mul h3)

lemma kern {ι : Type} [Fintype ι] (p : ι → Space 4) (x : Space 4)
    (hty : ∀ i, inP (p i) ∨ inQ (p i)) (hE : ∀ i, inP (p i) → bp x (p i) ≠ 0) (hx : ¬ inQ x) :
    ∃ (K : ι → ι → ℝ) (g : ι → ℝ), psd K ∧ ∀ i k, |bp (p i) (p k)| =
      |bp x (p i)| * g k + g i * |bp x (p k)| - K i k := by
  have hN : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    intro h
    exact hx ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
      by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩
  refine kernel (fun i => |bp x (p i)|)
    (fun i => (x 0 * p i 0 + x 1 * p i 1) / ((x 0 ^ 2 + x 1 ^ 2) * bp x (p i)))
    (fun i k => |bp (p i) (p k)|) fun i k => ?_
  show |bp (p i) (p k)| = |bp x (p i)| * |bp x (p k)| *
    |(x 0 * p i 0 + x 1 * p i 1) / ((x 0 ^ 2 + x 1 ^ 2) * bp x (p i)) -
      (x 0 * p k 0 + x 1 * p k 1) / ((x 0 ^ 2 + x 1 ^ 2) * bp x (p k))|
  rcases hty i with hi | hi
  · rcases hty k with hk | hk
    · have a1 := hE i hi
      have a2 := hE k hk
      rw [← abs_mul, ← abs_mul]
      congr 1
      have e : bp (p i) (p k) * (x 0 ^ 2 + x 1 ^ 2) =
          (x 0 * p i 0 + x 1 * p i 1) * bp x (p k) - (x 0 * p k 0 + x 1 * p k 1) * bp x (p i) := by
        unfold bp; ring
      have e2 : bp x (p i) * bp x (p k) *
          ((x 0 * p i 0 + x 1 * p i 1) / ((x 0 ^ 2 + x 1 ^ 2) * bp x (p i)) -
            (x 0 * p k 0 + x 1 * p k 1) / ((x 0 ^ 2 + x 1 ^ 2) * bp x (p k))) =
          ((x 0 * p i 0 + x 1 * p i 1) * bp x (p k) -
            (x 0 * p k 0 + x 1 * p k 1) * bp x (p i)) / (x 0 ^ 2 + x 1 ^ 2) := by
        field_simp
      rw [e2, ← e, mul_div_cancel_right₀ _ hN]
    · rw [inQ_r hk, inQ_r hk]; simp
  · rw [inQ_l hi, inQ_r hi]; simp

lemma sum_pos2 {ι : Type} [Fintype ι] (D : ι → ι → ℝ) (h : ∀ i k, 0 ≤ D i k) (i k : ι)
    (hk : D i k ≠ 0) : 0 < ∑ i, ∑ k, D i k :=
  Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => h a b) ⟨i, Finset.mem_univ i,
    Finset.sum_pos' (fun b _ => h i b) ⟨k, Finset.mem_univ k, lt_of_le_of_ne (h i k) hk.symm⟩⟩

lemma abs_sgn (a : ℝ) : |a| * Real.sign a = a := by
  rcases lt_trichotomy a 0 with h | h | h
  · rw [abs_of_neg h, Real.sign_of_neg h]; ring
  · simp [h]
  · rw [abs_of_pos h, Real.sign_of_pos h]; ring

lemma core (ι : Type) [Fintype ι] (u : ι → Space 4)
    (hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![u i, u j]) (htw : twoPlanes u)
    (ξ : Space 4) (hξ : generic u ξ) (A B : ι → ι → ℝ) (sA : ∀ i j, A i j = A j i)
    (sB : ∀ i j, B i j = B j i) (rB : ∀ i, ∑ j, B i j • u j = 0) (hw : wallZero u A B) :
    0 ≤ matHodge u ξ A B := by
  obtain ⟨S, m, hm, hS, hS'⟩ := htw
  set p : ι → Space 4 := fun i => hat m (u i) with hp
  set x := hat m ξ with hx
  have hty : ∀ i, inP (p i) ∨ inQ (p i) := fun i => by
    by_cases h : S i
    · exact Or.inl (hS i h)
    · exact Or.inr (hS' i h)
  have hb : ∀ j k, ∑ i, p i k * B i j = 0 := bal m u B sB rB
  have key := hodge_split m hm u ξ A B p x hp hx hty sA sB hb
  refine nonneg_of_mul_nonneg_left (b := |(Matrix.of m).det|) ?_ (abs_pos.2 hm)
  rw [key]
  by_cases z1 : ∀ i k, bp (p i) (p k) = 0
  · have : F1 p x A B = 0 := by unfold F1; simp [z1]
    rw [this]
    unfold Ph Sf
    simp [z1]
  by_cases z2 : ∀ i k, bq (p i) (p k) = 0
  · have : F2 p x A B = 0 := by unfold F2; simp [z2]
    rw [this]
    unfold Ph
    simp [z2]
  push Not at z1 z2
  obtain ⟨i0, k0, h1⟩ := z1
  obtain ⟨j0, l0, h2⟩ := z2
  -- the same data with the two planes exchanged
  set m' : Fin 4 → Space 4 := ![m 2, m 3, m 0, m 1] with hm'
  have hdm' : (Matrix.of m').det ≠ 0 := by
    let σ : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
    have : Matrix.of m' = (Matrix.of m).submatrix σ id := by
      ext i j; fin_cases i <;> rfl
    rw [this, Matrix.det_permute]
    refine mul_ne_zero ?_ hm
    rcases sign_real σ with h | h <;> rw [h] <;> norm_num
  set p' : ι → Space 4 := fun i => hat m' (u i) with hp'
  set x' := hat m' ξ with hx'
  have hty' : ∀ i, inP (p' i) ∨ inQ (p' i) := fun i => (hty i).symm
  have hb' : ∀ j k, ∑ i, p' i k * B i j = 0 := bal m' u B sB rB
  have hE := E_ne m hm u hind ξ hξ p hp hty i0 k0 j0 l0 h1 h2
  have hE' := E_ne m' hdm' u hind ξ hξ p' hp' hty' j0 l0 i0 k0 h2 h1
  have hxQ : ¬ inQ x := fun h =>
    hE i0 ((hty i0).resolve_right fun hh => h1 (inQ_l hh _)) (inQ_l h _)
  have hxQ' : ¬ inQ x' := fun h =>
    hE' j0 ((hty' j0).resolve_right fun hh => h2 (inQ_l (v := p' j0) hh (p' l0))) (inQ_l h _)
  obtain ⟨K1, g1, pK1, rK1⟩ := kern p x hty hE hxQ
  obtain ⟨K2, g2, pK2, rK2'⟩ := kern p' x' hty' hE' hxQ'
  have rK2 : ∀ i k, |bq (p i) (p k)| = |bq x (p i)| * g2 k + g2 i * |bq x (p k)| - K2 i k := rK2'
  set D1 : ι → ι → ℝ := fun i k => |bp (p i) (p k)| with hD1
  set D2 : ι → ι → ℝ := fun i k => |bq (p i) (p k)| with hD2
  have s1 : ∀ i k, D1 i k = D1 k i := fun i k => by
    simp only [hD1]; rw [bp_swap, abs_neg]
  have s2 : ∀ i k, D2 i k = D2 k i := fun i k => by
    simp only [hD2]; rw [bq_swap, abs_neg]
  have m1 : 0 < ∑ i, ∑ k, D1 i k := sum_pos2 D1 (fun _ _ => abs_nonneg _) i0 k0 (abs_ne_zero.2 h1)
  have m2 : 0 < ∑ i, ∑ k, D2 i k := sum_pos2 D2 (fun _ _ => abs_nonneg _) j0 l0 (abs_ne_zero.2 h2)
  have zz1 : ∀ i k, |bp x (p i)| = 0 → D1 i k = 0 := fun i k h => by
    have : inQ (p i) := (hty i).resolve_left fun hh => hE i hh (abs_eq_zero.1 h)
    simp only [hD1]; rw [inQ_l this, abs_zero]
  have zz2 : ∀ i k, |bq x (p i)| = 0 → D2 i k = 0 := fun i k h => by
    have : inP (p i) := (hty i).resolve_right fun hh => hE' i hh (abs_eq_zero.1 h)
    simp only [hD2]; rw [inP_l this, abs_zero]
  have q1 := planar (fun i => |bp x (p i)|) g1 D1 K1 (fun _ => abs_nonneg _) rK1 pK1 s1 _ rfl m1 zz1
  have q2 := planar (fun i => |bq x (p i)|) g2 D2 K2 (fun _ => abs_nonneg _) rK2 pK2 s2 _ rfl m2 zz2
  have w1 : ∀ j l, (∑ i, (∑ k, D1 i k) * A i j + F1 p x A B / 2) * D2 j l = 0 := by
    intro j l
    by_cases h : bq (p j) (p l) = 0
    · simp only [hD2]; rw [h, abs_zero, mul_zero]
    · rw [wall_eq m hm u hind A B p x hp hty sA sB hb hE hxQ hw j l h, zero_mul]
  have w2 : ∀ i k, (∑ j, (∑ l, D2 j l) * A i j + F2 p x A B / 2) * D1 i k = 0 := by
    intro i k
    by_cases h : bp (p i) (p k) = 0
    · simp only [hD1]; rw [h, abs_zero, mul_zero]
    · have e : ∑ j, (∑ l, D2 j l) * A j i + F2 p x A B / 2 = 0 :=
        wall_eq m' hdm' u hind A B p' x' hp' hty' sA sB hb' hE' hxQ' hw i k h
      have e2 : ∑ j, (∑ l, D2 j l) * A i j = ∑ j, (∑ l, D2 j l) * A j i :=
        Finset.sum_congr rfl fun j _ => by rw [sA i j]
      rw [e2, e, zero_mul]
  have r1 := Ph_wall D1 D2 A _ _ _ _ s1 s2 rfl rfl m1 m2 q1 q2 w1 w2
  have r2 := Ph_balanced (fun i => |bp x (p i)|) g1 (fun i => |bq x (p i)|) g2 D1 K1 D2 K2
    (fun i j => Real.sign (bp x (p i)) * Real.sign (bq x (p j)) * B i j) rK1 rK2 pK1 pK2
    (fun j => by
      calc _ = ∑ i, Real.sign (bq x (p j)) * (bp x (p i) * B i j) :=
            Finset.sum_congr rfl fun i _ => by
              linear_combination Real.sign (bq x (p j)) * B i j * abs_sgn (bp x (p i))
        _ = 0 := by rw [← Finset.mul_sum, bal_bp p B hb, mul_zero])
    (fun i => by
      calc _ = ∑ j, Real.sign (bp x (p i)) * (bq x (p j) * B j i) :=
            Finset.sum_congr rfl fun j _ => by
              rw [sB j i]
              linear_combination Real.sign (bp x (p i)) * B i j * abs_sgn (bq x (p j))
        _ = 0 := by rw [← Finset.mul_sum, bal_bq p B hb, mul_zero])
  linarith

end OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro ι _ hc u hind hsp ho hp ξ hξ A B sA sB dA rB w
  exact OMA.P_arxiv_2504_16678_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1.core ι u hind hp ξ hξ A B sA sB rB w
