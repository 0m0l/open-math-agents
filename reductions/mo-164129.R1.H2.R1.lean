import OMAReductions.R_mo_164129_R1

-- Reduction mo-164129.R1.H2.R1 of step mo-164129.R1.H2
-- Credit: @MatthewTomas
-- Grand Unified Arbitrary-Order Hankel-Stieltjes + Constant-Jump Exponential Collapse Reduction:
--   1. Top Archimedean & Arbitrary-(K, W) Window Tiny-Drop Collapse: unconditionally eliminates
--      all steps with x * (K * L^2) >= a (card <= K * L^2) and all steps where any of the next W
--      drops is >= x / (K * L) (card <= 2 * W * K * L^2), for arbitrary K, W >= 1.
--   2. Grand Unified Arbitrary-Order-r Stieltjes-Hankel Theorem (ALL r >= 2, pure Q/Z proof):
--      Every finite Pierce orbit x_0 > ... > x_L > x_(L+1) = 0 with shifted quotients Q_k = q_k - q_0
--      carries an exact positive Stieltjes measure w_k > 0 with integer moments m_n = sum w_k Q_k^n
--      (proved via polynomial divided differences, which also yield exact (2*r - 1)-point truncation
--      invariance) and integer shifted Stieltjes integrals M_n = a * sum w_k Q_k^n / (q_0 + Q_k).
--      Via orthogonal polynomials P_(r-1), Loewner monotonicity (Schur-complement induction), and
--      Hadamard inequality in the Newton polynomial basis, ANY 2*r - 2 positive Pierce steps with
--      jumps d_k <= D (k < 2*r - 3) satisfy:
--          q_0^r < a * det(H_r(m)) <= (2*r)^(r*(r+1)/2) * D^(r*(r-1)/2) * a.
--      This single theorem eliminates ALL bounded jumps d_k <= D below a^(1 - 1/m) for every D, m
--      AND enforces super-polynomial jump lower bounds across ALL bands (a^(1 - 2/r), a^(1 - 2/(r+1))]
--      for every 4 <= r < R, for arbitrarily large R.
--   3. Exact Constant-Jump Exponential Collapse Theorem (ALL S >= 1, ANY jump d >= 1):
--      Whenever 2*S + 1 consecutive Pierce jumps equal d >= 1, alternating forward differences yield
--          q_0^(S + 2) < (S + 1)! * d^(S + 1) * a   AND   2^S <= x_0 - a % x_0,
--      forcing surviving constant-jump plateaus all the way into the near-ceiling strip
--      d > c_S * q * (q / a)^(1 / (S + 1)).
-- Remaining hypotheses (reduced from 4 to 3, strictly weaker in every regime):
--   H1: arbitrarily thin top-sliver bounded-jump steps (for every D >= 1, some m >= 2, K, W >= 1)
--   H2: changing large-jump steps (d_next != d) satisfying ALL arbitrary-order Hankel-Stieltjes
--       super-polynomial lower bounds across every band 4 <= r < R (for some R >= 4, D, K, W >= 1)
--   H3: near-ceiling constant-jump plateaus (d_next = d, q^(S+2) < (S+1)! * d^(S+1) * a, for some S >= 1)

namespace OMA.R_mo_164129_R1_H2_R1

/-- Arbitrarily thin top-sliver persistent bounded-jump steps: for every fixed quotient-jump bound
    D >= 1, there exist m >= 2, K >= 1, W >= 1 such that steps with x > a^(1 - 1/m),
    x * (K * L^2) < a, W consecutive tiny drops < x / (K * L), and d_k <= D occur O((log a)^2) times. -/
def H1 : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ m : ℕ, 2 ≤ m ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        a ^ (m - 1) < x ^ m ∧ x * (K * L ^ 2) < a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          a / (a % x) - a / x ≤ D)).card ≤ C * (Nat.log 2 a) ^ 2

/-- Changing large-jump steps satisfying ALL arbitrary-order Hankel-Stieltjes bounds: there exist
    R >= 4, D >= 1, K >= 1, W >= 1 such that steps with sqrt(a) < x < a / (K * L^2), W consecutive
    tiny drops, D < d_k, d_(k+1) != d_k, and (a / x)^r < 4^r * (2*r)^(r*(r+1)/2) * d_k^(r*(r-1)/2) * a
    on every band 4 <= r < R occur O((log a)^2) times. -/
def H2 : Prop :=
  ∃ R : ℕ, 4 ≤ R ∧ ∃ D : ℕ, 1 ≤ D ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let d := a / (a % x) - a / x
        let d_next := a / (a % (a % x)) - a / (a % x)
        a < x ^ 2 ∧ x * (K * L ^ 2) < a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          D < d ∧ d_next ≠ d ∧
          (∀ r < R, 4 ≤ r →
            a ^ (r - 2) < x ^ r → x ^ (r + 1) ≤ a ^ (r - 1) →
            (a / x) ^ r <
              4 ^ r * (2 * r) ^ (r * (r + 1) / 2) * d ^ (r * (r - 1) / 2) * a))).card ≤
      C * (Nat.log 2 a) ^ 2

/-- Near-ceiling constant-jump plateaus: there exist S >= 1, D >= 1, K >= 1, W >= 1 such that
    constant-jump steps (d_(k+1) = d_k > D) with sqrt(a) < x < a / (K * L^2), W consecutive
    tiny drops, and (a / x)^(S + 2) < (S + 1)! * d_k^(S + 1) * a occur O((log a)^2) times. -/
def H3 : Prop :=
  ∃ S : ℕ, 1 ≤ S ∧ ∃ D : ℕ, 1 ≤ D ∧ ∃ K : ℕ, 1 ≤ K ∧ ∃ W : ℕ, 1 ≤ W ∧ ∃ C : ℕ,
    ∀ a b : ℕ, 4 ≤ a → 1 ≤ b → b < a →
      ((Finset.range b).filter (fun k =>
        let iter := fun n => (fun y => if y = 0 then 0 else a % y)^[n] b
        let x := iter k
        let L := Nat.log 2 a
        let d := a / (a % x) - a / x
        let d_next := a / (a % (a % x)) - a / (a % x)
        a < x ^ 2 ∧ x * (K * L ^ 2) < a ∧
          (∀ j < W, (iter (k + j) - a % iter (k + j)) * (K * L) < iter (k + j)) ∧
          D < d ∧ d_next = d ∧
          (a / x) ^ (S + 2) < Nat.factorial (S + 1) * d ^ (S + 1) * a)).card ≤
      C * (Nat.log 2 a) ^ 2




open Matrix Finset

lemma dotProduct_mulVec_comm_of_isSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ}
    (hA : A.IsSymm) (u v : Fin n → ℚ) :
    dotProduct u (A.mulVec v) = dotProduct v (A.mulVec u) := by
  calc dotProduct u (A.mulVec v)
      = dotProduct (A.vecMul u) v := dotProduct_mulVec u A v
    _ = dotProduct (Aᵀ.mulVec u) v := by rw [mulVec_transpose]
    _ = dotProduct (A.mulVec u) v := by rw [hA.eq]
    _ = dotProduct v (A.mulVec u) := dotProduct_comm _ _

lemma posDef_submatrix_castSucc {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ}
    (hA : ((A).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v ((A).mulVec v))) :
    (((A.submatrix Fin.castSucc Fin.castSucc)).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v (((A.submatrix Fin.castSucc Fin.castSucc)).mulVec v)) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [transpose_apply, submatrix_apply]
    exact hA.1.apply (Fin.castSucc i) (Fin.castSucc j)
  · intro v hv
    let w : Fin (n + 1) → ℚ := Fin.snoc (α := fun _ => ℚ) v 0
    have hw : w ≠ 0 := by
      intro h
      apply hv
      ext i
      have := congrFun h (Fin.castSucc i)
      simpa [w] using this
    have hpos := hA.2 w hw
    have heq : dotProduct w (A.mulVec w) =
        dotProduct v ((A.submatrix Fin.castSucc Fin.castSucc).mulVec v) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, w, Fin.snoc_castSucc, Fin.snoc_last,
        zero_mul, mul_zero, add_zero, submatrix_apply]
    linarith only [hpos, heq]

lemma posSemidef_submatrix_castSucc {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ}
    (hB : ((B).IsSymm ∧ ∀ v, 0 ≤ dotProduct v ((B).mulVec v))) :
    (((B.submatrix Fin.castSucc Fin.castSucc)).IsSymm ∧ ∀ v, 0 ≤ dotProduct v (((B.submatrix Fin.castSucc Fin.castSucc)).mulVec v)) := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [transpose_apply, submatrix_apply]
    exact hB.1.apply (Fin.castSucc i) (Fin.castSucc j)
  · intro v
    let w : Fin (n + 1) → ℚ := Fin.snoc (α := fun _ => ℚ) v 0
    have hnn := hB.2 w
    have heq : dotProduct w (B.mulVec w) =
        dotProduct v ((B.submatrix Fin.castSucc Fin.castSucc).mulVec v) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, w, Fin.snoc_castSucc, Fin.snoc_last,
        zero_mul, mul_zero, add_zero, submatrix_apply]
    linarith only [hnn, heq]

lemma posDef_add_posSemidef {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℚ}
    (hA : ((A).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v ((A).mulVec v))) (hB : ((B).IsSymm ∧ ∀ v, 0 ≤ dotProduct v ((B).mulVec v))) :
    (((A + B)).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v (((A + B)).mulVec v)) := by
  refine ⟨?_, ?_⟩
  · exact Matrix.IsSymm.add hA.1 hB.1
  · intro v hv
    have h1 := hA.2 v hv
    have h2 := hB.2 v
    have heq : dotProduct v ((A + B).mulVec v) =
        dotProduct v (A.mulVec v) + dotProduct v (B.mulVec v) := by
      rw [add_mulVec, dotProduct_add]
    linarith only [h1, h2, heq]

lemma snoc_quad_form {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (hSymm : A.IsSymm) (y : Fin n → ℚ) :
    let A0 : Matrix (Fin n) (Fin n) ℚ := A.submatrix Fin.castSucc Fin.castSucc
    let u : Fin n → ℚ := fun i => A (Fin.castSucc i) (Fin.last n)
    let c : ℚ := A (Fin.last n) (Fin.last n)
    dotProduct (Fin.snoc (α := fun _ => ℚ) y 1) (A.mulVec (Fin.snoc (α := fun _ => ℚ) y 1)) =
      dotProduct y (A0.mulVec y) + 2 * dotProduct y u + c := by
  intro A0 u c
  have hrow : ∀ i : Fin n, A (Fin.last n) (Fin.castSucc i) = u i := by
    intro i
    exact hSymm.apply (Fin.castSucc i) (Fin.last n)
  simp only [dotProduct, mulVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    one_mul, mul_one, A0, submatrix_apply]
  have h1 : ∑ i : Fin n, y i * (∑ j : Fin n, A (Fin.castSucc i) (Fin.castSucc j) * y j + u i) =
      ∑ i : Fin n, y i * ∑ j : Fin n, A (Fin.castSucc i) (Fin.castSucc j) * y j +
        ∑ i : Fin n, y i * u i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have h2 : ∑ j : Fin n, A (Fin.last n) (Fin.castSucc j) * y j = ∑ i : Fin n, y i * u i := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [hrow i]; ring
  rw [h1, h2]
  ring

lemma det_snoc_schur {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (hSymm : A.IsSymm)
    (hdet0 : (A.submatrix Fin.castSucc Fin.castSucc).det ≠ 0) :
    let A0 : Matrix (Fin n) (Fin n) ℚ := A.submatrix Fin.castSucc Fin.castSucc
    let u : Fin n → ℚ := fun i => A (Fin.castSucc i) (Fin.last n)
    let c : ℚ := A (Fin.last n) (Fin.last n)
    A.det = A0.det * (c - dotProduct u (A0⁻¹.mulVec u)) := by
  intro A0 u c
  have hunit : IsUnit A0.det := isUnit_iff_ne_zero.mpr hdet0
  let _ : Invertible A0 := A0.invertibleOfIsUnitDet hunit
  have hinv : ⅟A0 = A0⁻¹ := Matrix.invOf_eq_nonsing_inv A0
  let e : Fin n ⊕ Unit ≃ Fin (n + 1) :=
    { toFun := Sum.elim Fin.castSucc (fun _ => Fin.last n)
      invFun := Fin.lastCases (Sum.inr ()) Sum.inl
      left_inv := fun x => by cases x <;> simp
      right_inv := fun x => by refine Fin.lastCases ?_ ?_ x <;> simp }
  let B : Matrix (Fin n) Unit ℚ := fun i _ => u i
  let C : Matrix Unit (Fin n) ℚ := fun _ j => A (Fin.last n) (Fin.castSucc j)
  let D : Matrix Unit Unit ℚ := fun _ _ => c
  have hsub : A.submatrix e e = Matrix.fromBlocks A0 B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  have hdet_eq : A.det = (Matrix.fromBlocks A0 B C D).det := by
    rw [← hsub, Matrix.det_submatrix_equiv_self]
  rw [hdet_eq, Matrix.det_fromBlocks₁₁]
  congr 1
  rw [Matrix.det_unique, Matrix.sub_apply, Matrix.mul_apply]
  have hmul : ∑ i : Fin n, (C * ⅟A0) () i * B i () =
      dotProduct u (A0⁻¹.mulVec u) := by
    have hrow : ∀ i : Fin n, A (Fin.last n) (Fin.castSucc i) = u i := by
      intro i; exact hSymm.apply (Fin.castSucc i) (Fin.last n)
    simp_rw [Matrix.mul_apply, hinv]
    dsimp only [C, B, dotProduct, mulVec]
    simp_rw [hrow, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring
  rw [show default = () from rfl, hmul]

lemma quad_form_complete_square {n : ℕ} {A0 : Matrix (Fin n) (Fin n) ℚ}
    (hA0 : ((A0).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v ((A0).mulVec v))) (hdet0 : A0.det ≠ 0) (u y : Fin n → ℚ) (c : ℚ) :
    let y0 : Fin n → ℚ := -(A0⁻¹.mulVec u)
    dotProduct y (A0.mulVec y) + 2 * dotProduct y u + c =
      dotProduct (y - y0) (A0.mulVec (y - y0)) + (c - dotProduct u (A0⁻¹.mulVec u)) := by
  intro y0
  have hmul : A0 * A0⁻¹ = 1 := Matrix.mul_nonsing_inv A0 (isUnit_iff_ne_zero.mpr hdet0)
  have hA0y0 : A0.mulVec y0 = -u := by
    dsimp only [y0]
    rw [mulVec_neg, mulVec_mulVec, hmul, one_mulVec]
  have hy0_dot : dotProduct y (A0.mulVec y0) = -dotProduct y u := by
    rw [hA0y0, dotProduct_neg]
  have hy0_self : dotProduct y0 (A0.mulVec y0) = dotProduct u (A0⁻¹.mulVec u) := by
    rw [hA0y0]
    dsimp only [y0]
    rw [neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_comm]
  have hsym := dotProduct_mulVec_comm_of_isSymm hA0.1 y0 y
  have hexp : dotProduct (y - y0) (A0.mulVec (y - y0)) =
      dotProduct y (A0.mulVec y) - dotProduct y (A0.mulVec y0) -
        dotProduct y0 (A0.mulVec y) + dotProduct y0 (A0.mulVec y0) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    ring
  linarith only [hexp, hsym, hy0_dot, hy0_self]

lemma posDef_det_pos_and_hadamard :
    ∀ n : ℕ, ∀ A : Matrix (Fin n) (Fin n) ℚ, ((A).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v ((A).mulVec v)) →
      0 < A.det ∧ A.det ≤ ∏ i : Fin n, A i i := by
  intro n
  induction n with
  | zero =>
    intro A _
    simp
  | succ n ih =>
    intro A hA
    set A0 : Matrix (Fin n) (Fin n) ℚ := A.submatrix Fin.castSucc Fin.castSucc
    set u : Fin n → ℚ := fun i => A (Fin.castSucc i) (Fin.last n)
    set c : ℚ := A (Fin.last n) (Fin.last n)
    have hA0 : ((A0).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v ((A0).mulVec v)) := posDef_submatrix_castSucc hA
    obtain ⟨hdet0_pos, hhad0⟩ := ih A0 hA0
    have hdet0_ne : A0.det ≠ 0 := ne_of_gt hdet0_pos
    have hschur_eq := det_snoc_schur A hA.1 hdet0_ne
    dsimp only at hschur_eq
    set y0 : Fin n → ℚ := -(A0⁻¹.mulVec u)
    let v0 : Fin (n + 1) → ℚ := Fin.snoc (α := fun _ => ℚ) y0 1
    have hsnoc_ne : v0 ≠ 0 := by
      intro h
      have := congrFun h (Fin.last n)
      simp [v0] at this
    have hquad_pos : 0 < dotProduct v0 (A.mulVec v0) := hA.2 v0 hsnoc_ne
    have hsq := quad_form_complete_square hA0 hdet0_ne u y0 c
    dsimp only at hsq
    have hquad_eq := snoc_quad_form A hA.1 y0
    dsimp only at hquad_eq
    have hschur_pos : 0 < c - dotProduct u (A0⁻¹.mulVec u) := by
      have hzero : y0 - y0 = 0 := sub_self y0
      rw [hzero, mulVec_zero, dotProduct_zero, zero_add] at hsq
      linarith only [hquad_pos, hquad_eq, hsq]
    have hdet_pos : 0 < A.det := by
      rw [hschur_eq]
      exact mul_pos hdet0_pos hschur_pos
    have hquad_nn : 0 ≤ dotProduct u (A0⁻¹.mulVec u) := by
      have hmul : A0 * A0⁻¹ = 1 := Matrix.mul_nonsing_inv A0 (isUnit_iff_ne_zero.mpr hdet0_ne)
      have heq : dotProduct (A0⁻¹.mulVec u) (A0.mulVec (A0⁻¹.mulVec u)) =
          dotProduct u (A0⁻¹.mulVec u) := by
        rw [mulVec_mulVec, hmul, one_mulVec, dotProduct_comm]
      by_cases h0 : A0⁻¹.mulVec u = 0
      · rw [h0, dotProduct_zero]
      · exact le_of_lt (by rw [← heq]; exact hA0.2 _ h0)
    have hschur_le_c : c - dotProduct u (A0⁻¹.mulVec u) ≤ c := by linarith only [hquad_nn]
    have hhad : A.det ≤ ∏ i : Fin (n + 1), A i i := by
      rw [Fin.prod_univ_castSucc, hschur_eq]
      have hprod_eq : (∏ i : Fin n, A (Fin.castSucc i) (Fin.castSucc i)) = ∏ i : Fin n, A0 i i := rfl
      rw [hprod_eq]
      exact mul_le_mul hhad0 hschur_le_c (le_of_lt hschur_pos) (le_trans (le_of_lt hdet0_pos) hhad0)
    exact ⟨hdet_pos, hhad⟩

lemma posDef_det_add_posSemidef_ge :
    ∀ n : ℕ, ∀ A B : Matrix (Fin n) (Fin n) ℚ, ((A).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v ((A).mulVec v)) → ((B).IsSymm ∧ ∀ v, 0 ≤ dotProduct v ((B).mulVec v)) →
      A.det ≤ (A + B).det := by
  intro n
  induction n with
  | zero =>
    intro A B _ _
    simp
  | succ n ih =>
    intro A B hA hB
    have hAB : (((A + B)).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v (((A + B)).mulVec v)) := posDef_add_posSemidef hA hB
    set A0 := A.submatrix Fin.castSucc Fin.castSucc
    set B0 := B.submatrix Fin.castSucc Fin.castSucc
    set AB0 := (A + B).submatrix Fin.castSucc Fin.castSucc
    have hAB0_eq : AB0 = A0 + B0 := rfl
    have hA0 : ((A0).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v ((A0).mulVec v)) := posDef_submatrix_castSucc hA
    have hB0 : ((B0).IsSymm ∧ ∀ v, 0 ≤ dotProduct v ((B0).mulVec v)) := posSemidef_submatrix_castSucc hB
    have hAB0 : ((AB0).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v ((AB0).mulVec v)) := posDef_submatrix_castSucc hAB
    have hdetA0_pos : 0 < A0.det := (posDef_det_pos_and_hadamard n A0 hA0).1
    have hdetAB0_pos : 0 < AB0.det := (posDef_det_pos_and_hadamard n AB0 hAB0).1
    have hdet0_le : A0.det ≤ AB0.det := by
      rw [hAB0_eq]
      exact ih A0 B0 hA0 hB0
    have hschurA := det_snoc_schur A hA.1 (ne_of_gt hdetA0_pos)
    have hschurAB := det_snoc_schur (A + B) hAB.1 (ne_of_gt hdetAB0_pos)
    dsimp only at hschurA hschurAB
    set uA : Fin n → ℚ := fun i => A (Fin.castSucc i) (Fin.last n)
    set cA : ℚ := A (Fin.last n) (Fin.last n)
    set uAB : Fin n → ℚ := fun i => (A + B) (Fin.castSucc i) (Fin.last n)
    set cAB : ℚ := (A + B) (Fin.last n) (Fin.last n)
    set yAB : Fin n → ℚ := -(AB0⁻¹.mulVec uAB)
    let vAB : Fin (n + 1) → ℚ := Fin.snoc (α := fun _ => ℚ) yAB 1
    have hAB_val : dotProduct vAB ((A + B).mulVec vAB) =
        cAB - dotProduct uAB (AB0⁻¹.mulVec uAB) := by
      have hq := snoc_quad_form (A + B) hAB.1 yAB
      have hsq := quad_form_complete_square hAB0 (ne_of_gt hdetAB0_pos) uAB yAB cAB
      dsimp only at hq hsq
      have hzero : yAB - yAB = 0 := sub_self yAB
      rw [hzero, mulVec_zero, dotProduct_zero, zero_add] at hsq
      linarith only [hq, hsq]
    have hA_val_ge : cA - dotProduct uA (A0⁻¹.mulVec uA) ≤
        dotProduct vAB (A.mulVec vAB) := by
      have hq := snoc_quad_form A hA.1 yAB
      have hsq := quad_form_complete_square hA0 (ne_of_gt hdetA0_pos) uA yAB cA
      dsimp only at hq hsq
      have hnn : 0 ≤ dotProduct (yAB - -(A0⁻¹.mulVec uA)) (A0.mulVec (yAB - -(A0⁻¹.mulVec uA))) := by
        by_cases h0 : yAB - -(A0⁻¹.mulVec uA) = 0
        · rw [h0, mulVec_zero, dotProduct_zero]
        · exact le_of_lt (hA0.2 _ h0)
      linarith only [hq, hsq, hnn]
    have hB_nn : 0 ≤ dotProduct vAB (B.mulVec vAB) := hB.2 vAB
    have hsum_eq : dotProduct vAB ((A + B).mulVec vAB) =
        dotProduct vAB (A.mulVec vAB) + dotProduct vAB (B.mulVec vAB) := by
      rw [add_mulVec, dotProduct_add]
    have hschur_le : cA - dotProduct uA (A0⁻¹.mulVec uA) ≤
        cAB - dotProduct uAB (AB0⁻¹.mulVec uAB) := by
      linarith only [hAB_val, hA_val_ge, hB_nn, hsum_eq]
    have hschurA_pos : 0 < cA - dotProduct uA (A0⁻¹.mulVec uA) := by
      have hdetA_pos : 0 < A.det := (posDef_det_pos_and_hadamard (n + 1) A hA).1
      rw [hschurA] at hdetA_pos
      exact pos_of_mul_pos_right hdetA_pos (le_of_lt hdetA0_pos)
    rw [hschurA, hschurAB]
    exact mul_le_mul hdet0_le hschur_le (le_of_lt hschurA_pos) (le_of_lt hdetAB0_pos)




-- Exact Constant-Jump Exponential Collapse Theorem (Module 2)
-- For ANY Pierce orbit where 2*r + 1 consecutive jumps equal d >= 1 (with positive remainders):
--   1. 2^r <= h_0
--   2. q_0^(r + 2) < (r + 1)! * d^(r + 1) * a

lemma pierce_two_step_eq (a x0 : ℕ) (_hx0 : 0 < x0) (_hx1 : 0 < a % x0) :
    let x1 := a % x0
    let x2 := a % x1
    let q0 := a / x0
    let q1 := a / x1
    ((q0 : ℕ) : ℤ) * ((x0 : ℤ) - (x1 : ℤ)) =
      (((q1 : ℕ) : ℤ) - ((q0 : ℕ) : ℤ)) * (x1 : ℤ) - ((x1 : ℤ) - (x2 : ℤ)) := by
  dsimp only
  have h0 : a = (a / x0) * x0 + a % x0 := by
    have := Nat.div_add_mod a x0; rw [Nat.mul_comm] at this; omega
  have h1 : a = (a / (a % x0)) * (a % x0) + a % (a % x0) := by
    have := Nat.div_add_mod a (a % x0); rw [Nat.mul_comm] at this; omega
  have h0Z : (a : ℤ) = ((a / x0 : ℕ) : ℤ) * (x0 : ℤ) + ((a % x0 : ℕ) : ℤ) := by exact_mod_cast h0
  have h1Z : (a : ℤ) = ((a / (a % x0) : ℕ) : ℤ) * ((a % x0 : ℕ) : ℤ) + ((a % (a % x0) : ℕ) : ℤ) := by
    exact_mod_cast h1
  linarith only [h0Z, h1Z]

lemma pierce_q_strict_inc (a x0 : ℕ) (hx0 : 0 < x0) (hx1 : 0 < a % x0) :
    a / x0 < a / (a % x0) := by
  have hlt : a % x0 < x0 := Nat.mod_lt a hx0
  have h0 : a = (a / x0) * x0 + a % x0 := by
    have := Nat.div_add_mod a x0; rw [Nat.mul_comm] at this; omega
  have h1 : a = (a / (a % x0)) * (a % x0) + a % (a % x0) := by
    have := Nat.div_add_mod a (a % x0); rw [Nat.mul_comm] at this; omega
  have h2 : a % (a % x0) < a % x0 := Nat.mod_lt a hx1
  by_contra hle
  push Not at hle
  have hmul : (a / (a % x0)) * (a % x0) ≤ (a / x0) * (a % x0) := Nat.mul_le_mul_right _ hle
  have hmul3 : (a / x0) * (a % x0) ≤ (a / x0) * x0 := Nat.mul_le_mul_left _ (le_of_lt hlt)
  omega

lemma pierce_h0_bound (a x0 : ℕ) (hx0 : 0 < x0) (hx1 : 0 < a % x0) :
    (a / x0) ^ 2 * (x0 - a % x0) < (a / (a % x0) - a / x0) * a := by
  set x1 := a % x0
  set x2 := a % x1
  set q0 := a / x0
  set q1 := a / x1
  have heq := pierce_two_step_eq a x0 hx0 hx1
  dsimp only at heq
  have hq01 : q0 < q1 := pierce_q_strict_inc a x0 hx0 hx1
  have hlt0 : x1 < x0 := Nat.mod_lt a hx0
  have hlt1 : x2 < x1 := Nat.mod_lt a hx1
  have hqx1 : q0 * x1 < a := by
    have h0 : a = q0 * x0 + x1 := by
      have := Nat.div_add_mod a x0; rw [Nat.mul_comm] at this; exact this.symm
    have hmul : q0 * x1 ≤ q0 * x0 := Nat.mul_le_mul_left _ (le_of_lt hlt0)
    omega
  have hstep1 : q0 * (x0 - x1) < (q1 - q0) * x1 := by
    have hdiff_pos : (0 : ℤ) < (x1 : ℤ) - (x2 : ℤ) := by omega
    have hZ : (q0 : ℤ) * ((x0 : ℤ) - (x1 : ℤ)) < ((q1 : ℤ) - (q0 : ℤ)) * (x1 : ℤ) := by
      linarith only [heq, hdiff_pos]
    have h1 : ((x0 - x1 : ℕ) : ℤ) = (x0 : ℤ) - (x1 : ℤ) := by omega
    have h2 : ((q1 - q0 : ℕ) : ℤ) = (q1 : ℤ) - (q0 : ℤ) := by omega
    have hZ' : ((q0 * (x0 - x1) : ℕ) : ℤ) < (((q1 - q0) * x1 : ℕ) : ℤ) := by
      push_cast; rw [h1, h2]; exact hZ
    exact_mod_cast hZ'
  have hd_pos : 0 < q1 - q0 := by omega
  calc q0 ^ 2 * (x0 - x1)
      = q0 * (q0 * (x0 - x1)) := by ring
    _ ≤ q0 * ((q1 - q0) * x1) := Nat.mul_le_mul_left _ (le_of_lt hstep1)
    _ = (q1 - q0) * (q0 * x1) := by ring
    _ < (q1 - q0) * a := Nat.mul_lt_mul_of_pos_left hqx1 hd_pos

lemma pierce_const_jump_base_eq (a x0 d : ℕ) (hx0 : 0 < x0) (hx1 : 0 < a % x0)
    (hx2 : 0 < a % (a % x0))
    (hd0 : a / (a % x0) - a / x0 = d)
    (hd1 : a / (a % (a % x0)) - a / (a % x0) = d) :
    let x1 := a % x0
    let x2 := a % x1
    let x3 := a % x2
    let h0 : ℤ := (x0 : ℤ) - (x1 : ℤ)
    let h1 : ℤ := (x1 : ℤ) - (x2 : ℤ)
    let h2 : ℤ := (x2 : ℤ) - (x3 : ℤ)
    ((a / x0 : ℕ) : ℤ) * (h0 - h1) = (2 * (d : ℤ) - 1) * h1 + h2 := by
  dsimp only
  set x1 := a % x0
  set x2 := a % x1
  set x3 := a % x2
  set q0 := a / x0
  set q1 := a / x1
  set q2 := a / x2
  have e0 := pierce_two_step_eq a x0 hx0 hx1
  have e1 := pierce_two_step_eq a x1 hx1 hx2
  dsimp only at e0 e1
  have hq01 : q0 < q1 := pierce_q_strict_inc a x0 hx0 hx1
  have hq12 : q1 < q2 := pierce_q_strict_inc a x1 hx1 hx2
  have hd0Z : (q1 : ℤ) - (q0 : ℤ) = (d : ℤ) := by omega
  have hd1Z : (q2 : ℤ) - (q1 : ℤ) = (d : ℤ) := by omega
  have hq1Z : (q1 : ℤ) = (q0 : ℤ) + (d : ℤ) := by linarith only [hd0Z]
  rw [hd0Z] at e0
  rw [hd1Z, hq1Z] at e1
  linarith only [e0, e1]

lemma pierce_const_jump_q_pow_lt (a x0 d r : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ d)
    (hq0 : 0 < a / x0)
    (hx_pos : ∀ k, k ≤ 2 * r + 1 → 0 < (fun y => if y = 0 then 0 else a % y)^[k] x0)
    (hd_eq : ∀ k, k < 2 * r + 1 → a / (fun y => if y = 0 then 0 else a % y)^[k + 1] x0 - a / (fun y => if y = 0 then 0 else a % y)^[k] x0 = d) :
    (a / x0) ^ (r + 2) < Nat.factorial (r + 1) * d ^ (r + 1) * a ∧
      2 ^ r ≤ x0 - a % x0 := by
  set x : ℕ → ℕ := fun k => (fun y => if y = 0 then 0 else a % y)^[k] x0
  have hx_step : ∀ k, k ≤ 2 * r + 1 → x (k + 1) = a % x k := by
    intro k hk
    have hne : x k ≠ 0 := Nat.ne_of_gt (hx_pos k hk)
    dsimp only [x]
    rw [Function.iterate_succ_apply']
    exact if_neg hne
  have hq_eq : ∀ k, k ≤ 2 * r + 1 → a / x k = a / x0 + k * d := by
    intro k
    induction k with
    | zero => intro _; simp [x]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hdk : a / x (k + 1) - a / x k = d := hd_eq k (by omega)
      have hxk_pos : 0 < x k := hx_pos k (by omega)
      have hxk1_pos : 0 < x (k + 1) := hx_pos (k + 1) hk
      have hq_inc : a / x k < a / x (k + 1) := by
        rw [hx_step k (by omega)] at hxk1_pos ⊢
        exact pierce_q_strict_inc a (x k) hxk_pos hxk1_pos
      have : a / x (k + 1) = a / x k + d := by omega
      rw [this, hprev]; ring
  set h : ℕ → ℤ := fun k => (x k : ℤ) - (x (k + 1) : ℤ)
  have hh_pos : ∀ k, k ≤ 2 * r + 1 → 0 < h k := by
    intro k hk
    have hxk : 0 < x k := hx_pos k hk
    have hlt : x (k + 1) < x k := by rw [hx_step k hk]; exact Nat.mod_lt a hxk
    dsimp only [h]; omega
  have hbase : ∀ k, k < 2 * r →
      (((a / x0 : ℕ) : ℤ) + (k : ℤ) * (d : ℤ)) * (h k - h (k + 1)) =
        (2 * (d : ℤ) - 1) * h (k + 1) + h (k + 2) := by
    intro k hk
    have hxk : 0 < x k := hx_pos k (by omega)
    have hxk1 : 0 < x (k + 1) := hx_pos (k + 1) (by omega)
    have hxk2 : 0 < x (k + 2) := hx_pos (k + 2) (by omega)
    have hs0 : x (k + 1) = a % x k := hx_step k (by omega)
    have hs1 : x (k + 2) = a % x (k + 1) := hx_step (k + 1) (by omega)
    have hs2 : x (k + 3) = a % x (k + 2) := hx_step (k + 2) (by omega)
    have hd0' : a / (a % x k) - a / x k = d := by rw [← hs0]; exact hd_eq k (by omega)
    have hd1' : a / (a % (a % x k)) - a / (a % x k) = d := by
      rw [← hs0, ← hs1]; exact hd_eq (k + 1) (by omega)
    have hbe := pierce_const_jump_base_eq a (x k) d hxk (by rw [← hs0]; exact hxk1)
      (by rw [← hs0, ← hs1]; exact hxk2) hd0' hd1'
    dsimp only at hbe
    rw [← hs0, ← hs1, ← hs2] at hbe
    have hqk := hq_eq k (by omega)
    have hqkZ : ((a / x k : ℕ) : ℤ) = ((a / x0 : ℕ) : ℤ) + (k : ℤ) * (d : ℤ) := by exact_mod_cast hqk
    rw [hqkZ] at hbe
    exact hbe
  have hq0Z : (0 : ℤ) < ((a / x0 : ℕ) : ℤ) := by exact_mod_cast hq0
  have hdZ : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
  let altDiff : (ℕ → ℤ) → ℕ → ℕ → ℤ := fun h r => (fun g k => g k - g (k + 1))^[r] h
  have halt0 : ∀ h k, altDiff h 0 k = h k := fun _ _ => rfl
  have halts : ∀ h r k, altDiff h (r + 1) k = altDiff h r k - altDiff h r (k + 1) := by
    intro h r k; dsimp only [altDiff]; rw [Function.iterate_succ_apply']
  have altDiff_rec_const : ∀ (q0 d : ℤ) (h : ℕ → ℤ) (M : ℕ)
    (hbase : ∀ k, k < M → (q0 + (k : ℤ) * d) * (h k - h (k + 1)) = (2 * d - 1) * h (k + 1) + h (k + 2)),     ∀ r k, r + k < M →
      (q0 + (k : ℤ) * d) * (altDiff h r k - altDiff h r (k + 1)) =
        (((r : ℤ) + 2) * d - 1) * altDiff h r (k + 1) + altDiff h r (k + 2) := by
    intro q0 d h M hbase r
    induction r with
    | zero =>
      intro k hk
      simpa [halt0] using hbase k (by omega)
    | succ r ih =>
      intro k hk
      have h1 := ih k (by omega)
      have h2 := ih (k + 1) (by omega)
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      have hrcast : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; ring
      rw [hcast] at h2
      simp only [halts, hrcast]
      linarith only [h1, h2]
  have altDiff_pos_const : ∀ (q0 d : ℤ) (h : ℕ → ℤ) (M : ℕ)
    (hq0 : 0 < q0) (hd : 1 ≤ d)
    (hh_pos : ∀ k, k ≤ M + 1 → 0 < h k)
    (hbase : ∀ k, k < M → (q0 + (k : ℤ) * d) * (h k - h (k + 1)) = (2 * d - 1) * h (k + 1) + h (k + 2)),     ∀ r k, 2 * r + k ≤ M + 1 → 0 < altDiff h r k := by
    intro q0 d h M hq0 hd hh_pos hbase r
    induction r with
    | zero =>
      intro k hk
      simpa [halt0] using hh_pos k (by omega)
    | succ r ih =>
      intro k hk
      have hrec := altDiff_rec_const q0 d h M hbase r k (by omega)
      have h1 : 0 < altDiff h r (k + 1) := ih (k + 1) (by omega)
      have h2 : 0 < altDiff h r (k + 2) := ih (k + 2) (by omega)
      have hq_pos : 0 < q0 + (k : ℤ) * d := by nlinarith
      have hcoef_pos : 0 < ((r : ℤ) + 2) * d - 1 := by nlinarith
      have hrhs : 0 < (((r : ℤ) + 2) * d - 1) * altDiff h r (k + 1) + altDiff h r (k + 2) :=
        add_pos (mul_pos hcoef_pos h1) h2
      have hdiff_pos : 0 < altDiff h r k - altDiff h r (k + 1) :=
        pos_of_mul_pos_right (by linarith only [hrec, hrhs]) (le_of_lt hq_pos)
      rw [halts]; exact hdiff_pos
  have altDiff_mono_const : ∀ (q0 d : ℤ) (h : ℕ → ℤ) (M : ℕ)
    (hq0 : 0 < q0) (hd : 1 ≤ d)
    (hh_pos : ∀ k, k ≤ M + 1 → 0 < h k)
    (hbase : ∀ k, k < M → (q0 + (k : ℤ) * d) * (h k - h (k + 1)) = (2 * d - 1) * h (k + 1) + h (k + 2)),     ∀ r k, 2 * r + k + 2 ≤ M + 1 → altDiff h r (k + 1) < altDiff h r k := by
    intro q0 d h M hq0 hd hh_pos hbase r k hk
    have hpos := altDiff_pos_const q0 d h M hq0 hd hh_pos hbase (r + 1) k (by omega)
    simp only [halts] at hpos
    linarith only [hpos]
  have altDiff_upper_const : ∀ (q0 d : ℤ) (h : ℕ → ℤ) (M : ℕ)
    (hq0 : 0 < q0) (hd : 1 ≤ d)
    (hh_pos : ∀ k, k ≤ M + 1 → 0 < h k)
    (hbase : ∀ k, k < M → (q0 + (k : ℤ) * d) * (h k - h (k + 1)) = (2 * d - 1) * h (k + 1) + h (k + 2)),     ∀ r k, 2 * r + k ≤ M →
      q0 ^ r * altDiff h r k ≤ ((Nat.factorial (r + 1) : ℕ) : ℤ) * d ^ r * h 0 := by
    intro q0 d h M hq0 hd hh_pos hbase r
    induction r with
    | zero =>
      intro k hk
      simp only [zero_add, pow_zero, one_mul, Nat.factorial_one, Nat.cast_one, halt0]
      induction k with
      | zero => exact le_refl (h 0)
      | succ k ihk =>
        have hlt := altDiff_mono_const q0 d h M hq0 hd hh_pos hbase 0 k (by omega)
        simp only [halt0] at hlt
        have hle := ihk (by omega)
        linarith only [hlt, hle]
    | succ r ih =>
      intro k hk
      have hrec := altDiff_rec_const q0 d h M hbase r k (by omega)
      have hpos_next := altDiff_pos_const q0 d h M hq0 hd hh_pos hbase (r + 1) k (by omega)
      have hq_ge : q0 ≤ q0 + (k : ℤ) * d := by nlinarith
      have h1 : q0 * altDiff h (r + 1) k ≤ (q0 + (k : ℤ) * d) * altDiff h (r + 1) k :=
        mul_le_mul_of_nonneg_right hq_ge (le_of_lt hpos_next)
      have hmono1 : altDiff h r (k + 2) < altDiff h r (k + 1) :=
        altDiff_mono_const q0 d h M hq0 hd hh_pos hbase r (k + 1) (by omega)
      have hstep : q0 * altDiff h (r + 1) k ≤ ((r : ℤ) + 2) * d * altDiff h r (k + 1) := by
        simp only [halts] at h1 hrec ⊢
        linarith only [h1, hrec, hmono1]
      have hih := ih (k + 1) (by omega)
      have hqr_nn : 0 ≤ q0 ^ r := pow_nonneg (le_of_lt hq0) r
      have hmul1 : q0 ^ r * (q0 * altDiff h (r + 1) k) ≤ q0 ^ r * (((r : ℤ) + 2) * d * altDiff h r (k + 1)) :=
        mul_le_mul_of_nonneg_left hstep hqr_nn
      have hcoef_nn : 0 ≤ ((r : ℤ) + 2) * d := by nlinarith
      have hmul2 : ((r : ℤ) + 2) * d * (q0 ^ r * altDiff h r (k + 1)) ≤
          ((r : ℤ) + 2) * d * (((Nat.factorial (r + 1) : ℕ) : ℤ) * d ^ r * h 0) :=
        mul_le_mul_of_nonneg_left hih hcoef_nn
      have hfac : ((Nat.factorial (r + 2) : ℕ) : ℤ) = ((r : ℤ) + 2) * ((Nat.factorial (r + 1) : ℕ) : ℤ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hlhs : q0 ^ (r + 1) * altDiff h (r + 1) k = q0 ^ r * (q0 * altDiff h (r + 1) k) := by ring
      have hmid : q0 ^ r * (((r : ℤ) + 2) * d * altDiff h r (k + 1)) =
          ((r : ℤ) + 2) * d * (q0 ^ r * altDiff h r (k + 1)) := by ring
      have hrhs : ((r : ℤ) + 2) * d * (((Nat.factorial (r + 1) : ℕ) : ℤ) * d ^ r * h 0) =
          ((Nat.factorial (r + 2) : ℕ) : ℤ) * d ^ (r + 1) * h 0 := by
        rw [hfac]; ring
      linarith only [hlhs, hmul1, hmid, hmul2, hrhs]
  have altDiff_exp_lb_const : ∀ (q0 d : ℤ) (h : ℕ → ℤ) (M : ℕ)
    (hq0 : 0 < q0) (hd : 1 ≤ d)
    (hh_pos : ∀ k, k ≤ M + 1 → 0 < h k)
    (hbase : ∀ k, k < M → (q0 + (k : ℤ) * d) * (h k - h (k + 1)) = (2 * d - 1) * h (k + 1) + h (k + 2)),     ∀ t r k, 2 * (r + t) + k ≤ M + 1 → (2 : ℤ) ^ t ≤ altDiff h r k := by
    intro q0 d h M hq0 hd hh_pos hbase t
    induction t with
    | zero =>
      intro r k hk
      have hpos := altDiff_pos_const q0 d h M hq0 hd hh_pos hbase r k (by omega)
      omega
    | succ t iht =>
      intro r k hk
      have h1 := iht (r + 1) k (by omega)
      have h2 := iht r (k + 1) (by omega)
      have heq : altDiff h r k = altDiff h (r + 1) k + altDiff h r (k + 1) := by
        simp only [halts]; ring
      have hpow : (2 : ℤ) ^ (t + 1) = (2 : ℤ) ^ t + (2 : ℤ) ^ t := by ring
      linarith only [h1, h2, heq, hpow]
  have hpos_r := altDiff_pos_const ((a / x0 : ℕ) : ℤ) (d : ℤ) h (2 * r) hq0Z hdZ hh_pos hbase r 0 (by omega)
  have hup_r := altDiff_upper_const ((a / x0 : ℕ) : ℤ) (d : ℤ) h (2 * r) hq0Z hdZ hh_pos hbase r 0 (by omega)
  have hexp_r := altDiff_exp_lb_const ((a / x0 : ℕ) : ℤ) (d : ℤ) h (2 * r) hq0Z hdZ hh_pos hbase r 0 0 (by omega)
  have hx0_eq : x 0 = x0 := rfl
  have hx1_eq : x 1 = a % x0 := hx_step 0 (by omega)
  have hh0_eq : h 0 = ((x0 - a % x0 : ℕ) : ℤ) := by
    have hlt : a % x0 < x0 := Nat.mod_lt a (hx_pos 0 (by omega))
    dsimp only [h]; rw [hx0_eq, hx1_eq]; omega
  have hpow_le : (a / x0) ^ r ≤ Nat.factorial (r + 1) * d ^ r * (x0 - a % x0) := by
    have h1 : (1 : ℤ) ≤ altDiff h r 0 := by omega
    have h2 : ((a / x0 : ℕ) : ℤ) ^ r ≤ ((a / x0 : ℕ) : ℤ) ^ r * altDiff h r 0 := by
      have hnn : (0 : ℤ) ≤ ((a / x0 : ℕ) : ℤ) ^ r := by positivity
      nlinarith
    have h3 : ((a / x0 : ℕ) : ℤ) ^ r ≤
        ((Nat.factorial (r + 1) : ℕ) : ℤ) * (d : ℤ) ^ r * ((x0 - a % x0 : ℕ) : ℤ) := by
      rw [← hh0_eq]; linarith only [h2, hup_r]
    exact_mod_cast h3
  have hh0_lt := pierce_h0_bound a x0 (hx_pos 0 (by omega)) (by rw [← hx1_eq]; exact hx_pos 1 (by omega))
  have hd0_val : a / (a % x0) - a / x0 = d := by rw [← hx1_eq]; exact hd_eq 0 (by omega)
  rw [hd0_val] at hh0_lt
  have hfinal_lt : (a / x0) ^ (r + 2) < Nat.factorial (r + 1) * d ^ (r + 1) * a := by
    have hfac_pos : 0 < Nat.factorial (r + 1) * d ^ r := by positivity
    calc (a / x0) ^ (r + 2)
        = (a / x0) ^ r * (a / x0) ^ 2 := by ring
      _ ≤ (Nat.factorial (r + 1) * d ^ r * (x0 - a % x0)) * (a / x0) ^ 2 :=
          Nat.mul_le_mul_right _ hpow_le
      _ = (Nat.factorial (r + 1) * d ^ r) * ((a / x0) ^ 2 * (x0 - a % x0)) := by ring
      _ < (Nat.factorial (r + 1) * d ^ r) * (d * a) := Nat.mul_lt_mul_of_pos_left hh0_lt hfac_pos
      _ = Nat.factorial (r + 1) * d ^ (r + 1) * a := by ring
  have hexp_nat : 2 ^ r ≤ x0 - a % x0 := by
    simp only [halt0] at hexp_r
    rw [hh0_eq] at hexp_r
    exact_mod_cast hexp_r
  exact ⟨hfinal_lt, hexp_nat⟩




open Finset Polynomial


lemma strict_Q_ne {Q : ℕ → ℕ} {L : ℕ}
    (hQ : ∀ i j, i < j → j ≤ L → Q i < Q j) {i k : ℕ}
    (hi : i ≤ L) (hk : k ≤ L) (hik : i ≠ k) :
    ((Q i : ℚ) - (Q k : ℚ)) ≠ 0 := by
  rcases lt_or_gt_of_ne hik with hlt | hgt
  · have : Q i < Q k := hQ i k hlt hk
    have : (Q i : ℚ) < (Q k : ℚ) := by exact_mod_cast this
    linarith only [this]
  · have : Q k < Q i := hQ k i hgt hi
    have : (Q k : ℚ) < (Q i : ℚ) := by exact_mod_cast this
    linarith only [this]


lemma poly_sub_eval_factor (P : Polynomial ℤ) (c : ℤ) :
    ∃ R : Polynomial ℤ,
      P - Polynomial.C (P.eval c) = (Polynomial.X - Polynomial.C c) * R ∧
      (P.natDegree = 0 → R = 0) ∧
      (0 < P.natDegree → R.natDegree < P.natDegree) := by
  have hdvd : (Polynomial.X - Polynomial.C c) ∣ (P - Polynomial.C (P.eval c)) := by
    rw [Polynomial.dvd_iff_isRoot]
    simp [Polynomial.IsRoot]
  obtain ⟨R, hR⟩ := hdvd
  refine ⟨R, hR, ?_, ?_⟩
  · intro hdeg0
    have hP : P = Polynomial.C (P.eval c) := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
      simp
    have h0 : P - Polynomial.C (P.eval c) = 0 := by rw [← hP, sub_self]
    rw [h0] at hR
    have hXne : (Polynomial.X - Polynomial.C c : Polynomial ℤ) ≠ 0 := Polynomial.X_sub_C_ne_zero c
    rcases mul_eq_zero.mp hR.symm with h1 | h2
    · exact absurd h1 hXne
    · exact h2
  · intro hpos
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.natDegree_zero]; exact hpos
    · have hmon : (Polynomial.X - Polynomial.C c : Polynomial ℤ).Monic := Polynomial.monic_X_sub_C c
      have hdeg_mul : ((Polynomial.X - Polynomial.C c) * R).natDegree =
          (Polynomial.X - Polynomial.C c).natDegree + R.natDegree :=
        Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hR0
      have hdeg_X : (Polynomial.X - Polynomial.C c : Polynomial ℤ).natDegree = 1 :=
        Polynomial.natDegree_X_sub_C c
      have hdeg_sub : (P - Polynomial.C (P.eval c)).natDegree ≤ P.natDegree := by
        have h1 := Polynomial.natDegree_sub_le P (Polynomial.C (P.eval c))
        simp only [Polynomial.natDegree_C] at h1
        omega
      rw [← hR] at hdeg_mul
      omega


lemma alt_sum_nonneg_and_le_head :
    ∀ m : ℕ, ∀ t : ℕ → ℚ,
      (∀ r, r < m → t (r + 1) ≤ t r) → (∀ r, r ≤ m → 0 < t r) →
      0 ≤ ∑ r ∈ Finset.range (m + 1), (-1 : ℚ) ^ r * t r ∧
        ∑ r ∈ Finset.range (m + 1), (-1 : ℚ) ^ r * t r ≤ t 0 := by
  intro m
  induction m with
  | zero =>
    intro t _ hpos
    have h0 := hpos 0 (le_refl _)
    rw [show (0 : ℕ) + 1 = 1 from rfl, Finset.sum_range_one]
    simp only [pow_zero, one_mul]
    exact ⟨le_of_lt h0, le_refl _⟩
  | succ m ih =>
    intro t hdec hpos
    have hshift := ih (fun r => t (r + 1)) (fun r hr => hdec (r + 1) (by omega))
      (fun r hr => hpos (r + 1) (by omega))
    have hsplit : ∑ r ∈ Finset.range (m + 2), (-1 : ℚ) ^ r * t r =
        t 0 - ∑ r ∈ Finset.range (m + 1), (-1 : ℚ) ^ r * t (r + 1) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul]
      have hneg : ∑ r ∈ Finset.range (m + 1), (-1 : ℚ) ^ (r + 1) * t (r + 1) =
          -(∑ r ∈ Finset.range (m + 1), (-1 : ℚ) ^ r * t (r + 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro r _; rw [pow_succ]; ring
      rw [hneg]; ring
    have h01 := hdec 0 (by omega)
    rw [hsplit]
    exact ⟨by linarith only [hshift.2, h01], by linarith only [hshift.1]⟩


lemma alt_sum_pos_of_head_gt (m : ℕ) (t : ℕ → ℚ)
    (hdec : ∀ r, r < m → t (r + 1) ≤ t r) (hpos : ∀ r, r ≤ m → 0 < t r)
    (hgt : m = 0 ∨ (1 ≤ m ∧ t 1 < t 0)) :
    0 < ∑ r ∈ Finset.range (m + 1), (-1 : ℚ) ^ r * t r := by
  rcases hgt with rfl | ⟨hm1, hlt⟩
  · simpa using hpos 0 (le_refl _)
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hshift := alt_sum_nonneg_and_le_head m' (fun r => t (r + 1))
      (fun r hr => hdec (r + 1) (by omega)) (fun r hr => hpos (r + 1) (by omega))
    have hsplit : ∑ r ∈ Finset.range (m' + 2), (-1 : ℚ) ^ r * t r =
        t 0 - ∑ r ∈ Finset.range (m' + 1), (-1 : ℚ) ^ r * t (r + 1) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul]
      have hneg : ∑ r ∈ Finset.range (m' + 1), (-1 : ℚ) ^ (r + 1) * t (r + 1) =
          -(∑ r ∈ Finset.range (m' + 1), (-1 : ℚ) ^ r * t (r + 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl ?_
        intro r _; rw [pow_succ]; ring
      rw [hneg]; ring
    linarith only [hsplit, hshift.2, hlt]


lemma alt_sum_pos_of_two_step (m : ℕ) (t : ℕ → ℚ)
    (hdec : ∀ r, r < m → t (r + 1) ≤ t r) (hpos : ∀ r, r ≤ m → 0 < t r)
    (hm2 : 2 ≤ m) (hgt : m = 2 ∨ (3 ≤ m ∧ t 3 < t 2)) :
    0 < ∑ r ∈ Finset.range (m + 1), (-1 : ℚ) ^ r * t r := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hsplit : ∑ r ∈ Finset.range (m' + 3), (-1 : ℚ) ^ r * t r =
      (t 0 - t 1) + ∑ r ∈ Finset.range (m' + 1), (-1 : ℚ) ^ r * t (r + 2) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [pow_zero, one_mul]
    have h2 : ∑ r ∈ Finset.range (m' + 1), (-1 : ℚ) ^ (r + 1 + 1) * t (r + 1 + 1) =
        ∑ r ∈ Finset.range (m' + 1), (-1 : ℚ) ^ r * t (r + 2) := by
      refine Finset.sum_congr rfl ?_
      intro r _
      have : (-1 : ℚ) ^ (r + 1 + 1) = (-1 : ℚ) ^ r := by rw [pow_succ, pow_succ]; ring
      rw [this]
    rw [h2]; ring
  have h01 := hdec 0 (by omega)
  have htail := alt_sum_pos_of_head_gt m' (fun r => t (r + 2))
    (fun r hr => hdec (r + 2) (by omega)) (fun r hr => hpos (r + 2) (by omega))
    (by
      rcases hgt with h | ⟨h3, hlt⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, hlt⟩)
  linarith only [hsplit, h01, htail]


lemma stieltjes_weights_pack :
    let lagrangeDen : (ℕ → ℕ) → ℕ → ℕ → ℚ := fun Q j k =>
      ∏ i ∈ (Finset.range (j + 1)).erase k, ((Q i : ℚ) - (Q k : ℚ))
    let stieltjesWeight : (ℕ → ℕ) → ℕ → ℕ → ℚ := fun Q L k =>
      ∑ j ∈ Finset.Icc k L, ((-1 : ℚ) ^ j) / lagrangeDen Q j k
    (∀ (Q : ℕ → ℕ) (L n : ℕ), (∀ i j, i < j → j ≤ L → Q i < Q j) →
      ∃ z : ℤ, ∑ k ∈ Finset.range (L + 1), stieltjesWeight Q L k * (Q k : ℚ) ^ n = (z : ℚ)) ∧
    (∀ (Q1 Q2 : ℕ → ℕ) (L1 L2 n : ℕ),
      (∀ i j, i < j → j ≤ L1 → Q1 i < Q1 j) →
      (∀ i j, i < j → j ≤ L2 → Q2 i < Q2 j) →
      n ≤ L1 → n ≤ L2 → (∀ i, i < n → Q1 i = Q2 i) →
      ∑ k ∈ Finset.range (L1 + 1), stieltjesWeight Q1 L1 k * (Q1 k : ℚ) ^ n =
        ∑ k ∈ Finset.range (L2 + 1), stieltjesWeight Q2 L2 k * (Q2 k : ℚ) ^ n) ∧
    (∀ (Q : ℕ → ℕ) (L : ℕ), 1 ≤ L →
      (∀ i j, i < j → j ≤ L → Q i < Q j) → Q (L - 1) + 2 ≤ Q L →
      ∀ k, k ≤ L →
        0 < stieltjesWeight Q L k ∧
          stieltjesWeight Q L k ≤ 1 / (∏ i ∈ Finset.range k, ((Q k : ℚ) - (Q i : ℚ)))) ∧
    (∀ (Q : ℕ → ℕ) (L : ℕ), (∀ i j, i < j → j ≤ L → Q i < Q j) →
      ∀ q0 : ℚ, (∀ i, i ≤ L → q0 + (Q i : ℚ) ≠ 0) →
      ∑ k ∈ Finset.range (L + 1), stieltjesWeight Q L k / (q0 + (Q k : ℚ)) =
        ∑ j ∈ Finset.range (L + 1), ((-1 : ℚ) ^ j) / (∏ i ∈ Finset.range (j + 1), (q0 + (Q i : ℚ)))) := by
  intro lagrangeDen stieltjesWeight
  let divDiffPoly : (ℕ → ℕ) → ℕ → Polynomial ℤ → ℚ := fun Q j P =>
    ∑ k ∈ Finset.range (j + 1), ((-1 : ℚ) ^ j * ((Polynomial.eval (Q k : ℤ) P : ℤ) : ℚ)) / lagrangeDen Q j k
  have lagrangeDen_ne_zero {Q : ℕ → ℕ} {L : ℕ}
    (hQ : ∀ i j, i < j → j ≤ L → Q i < Q j) {j k : ℕ} (hj : j ≤ L) (hk : k ≤ j) :
      lagrangeDen Q j k ≠ 0 := by
    dsimp only [lagrangeDen]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    rw [Finset.mem_erase, Finset.mem_range] at hi
    exact strict_Q_ne hQ (by omega) (by omega) hi.1
  have lagrangeDen_succ_of_le {Q : ℕ → ℕ} {j k : ℕ} (hk : k ≤ j) :
      lagrangeDen Q (j + 1) k = lagrangeDen Q j k * ((Q (j + 1) : ℚ) - (Q k : ℚ)) := by
    dsimp only [lagrangeDen]
    have hmem : j + 1 ∈ (Finset.range (j + 2)).erase k := by
      rw [Finset.mem_erase, Finset.mem_range]; omega
    have herase : ((Finset.range (j + 2)).erase k).erase (j + 1) = (Finset.range (j + 1)).erase k := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    rw [← Finset.mul_prod_erase _ _ hmem, herase, mul_comm]
  have lagrangeDen_succ_last (Q : ℕ → ℕ) (j : ℕ) :
      lagrangeDen Q (j + 1) (j + 1) = ∏ i ∈ Finset.range (j + 1), ((Q i : ℚ) - (Q (j + 1) : ℚ)) := by
    dsimp only [lagrangeDen]
    have heq : (Finset.range (j + 2)).erase (j + 1) = Finset.range (j + 1) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_range]; omega
    rw [heq]
  have lagrange_partial_fraction (Q : ℕ → ℕ) (L : ℕ)
    (hQ : ∀ i j, i < j → j ≤ L → Q i < Q j) :
      ∀ j, j ≤ L → ∀ z : ℚ, (∀ i, i ≤ j → z + (Q i : ℚ) ≠ 0) →
      1 / (∏ i ∈ Finset.range (j + 1), (z + (Q i : ℚ))) =
        ∑ k ∈ Finset.range (j + 1), 1 / ((z + (Q k : ℚ)) * lagrangeDen Q j k) := by
    intro j
    induction j with
    | zero =>
      intro _ z _
      simp [lagrangeDen]
    | succ j ih =>
      intro hjL z hz
      have hprod_succ : (∏ i ∈ Finset.range (j + 2), (z + (Q i : ℚ))) =
          (∏ i ∈ Finset.range (j + 1), (z + (Q i : ℚ))) * (z + (Q (j + 1) : ℚ)) :=
        Finset.prod_range_succ _ (j + 1)
      rw [hprod_succ, ← div_div, ih (by omega) z (fun i hi => hz i (by omega))]
      rw [Finset.sum_div]
      -- Split each term k <= j into 1/(z+Q_k) and -1/(z+Q_{j+1})
      have hsplit : ∀ k ∈ Finset.range (j + 1),
          1 / ((z + (Q k : ℚ)) * lagrangeDen Q j k) / (z + (Q (j + 1) : ℚ)) =
            1 / ((z + (Q k : ℚ)) * lagrangeDen Q (j + 1) k) -
              1 / ((z + (Q (j + 1) : ℚ)) * (((Q (j + 1) : ℚ) - (Q k : ℚ)) * lagrangeDen Q j k)) := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [lagrangeDen_succ_of_le (by omega)]
        have hzk : z + (Q k : ℚ) ≠ 0 := hz k (by omega)
        have hz1 : z + (Q (j + 1) : ℚ) ≠ 0 := hz (j + 1) (le_refl _)
        have hdk : lagrangeDen Q j k ≠ 0 := lagrangeDen_ne_zero hQ (by omega) (by omega)
        have hdiff : (Q (j + 1) : ℚ) - (Q k : ℚ) ≠ 0 := strict_Q_ne hQ hjL (by omega) (by omega)
        field_simp
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
      -- Evaluate IH at z = -(Q (j+1)) to identify the subtracted sum!
      have hih_neg := ih (by omega) (-(Q (j + 1) : ℚ)) (by
        intro i hi
        have hne := strict_Q_ne hQ (by omega) hjL (by omega : i ≠ j + 1)
        intro h0
        apply hne; linarith only [h0])
      have hneg_prod : (∏ i ∈ Finset.range (j + 1), (-(Q (j + 1) : ℚ) + (Q i : ℚ))) =
          lagrangeDen Q (j + 1) (j + 1) := by
        rw [lagrangeDen_succ_last]
        refine Finset.prod_congr rfl ?_
        intro i _; ring
      have hneg_sum : ∑ k ∈ Finset.range (j + 1),
            1 / ((z + (Q (j + 1) : ℚ)) * (((Q (j + 1) : ℚ) - (Q k : ℚ)) * lagrangeDen Q j k)) =
          -(1 / ((z + (Q (j + 1) : ℚ)) * lagrangeDen Q (j + 1) (j + 1))) := by
        have h1 : ∀ k ∈ Finset.range (j + 1),
            1 / ((z + (Q (j + 1) : ℚ)) * (((Q (j + 1) : ℚ) - (Q k : ℚ)) * lagrangeDen Q j k)) =
              -(1 / (z + (Q (j + 1) : ℚ))) *
                (1 / ((-(Q (j + 1) : ℚ) + (Q k : ℚ)) * lagrangeDen Q j k)) := by
          intro k hk
          rw [Finset.mem_range] at hk
          have hz1 : z + (Q (j + 1) : ℚ) ≠ 0 := hz (j + 1) (le_refl _)
          have hdk : lagrangeDen Q j k ≠ 0 := lagrangeDen_ne_zero hQ (by omega) (by omega)
          have hdiff : (Q (j + 1) : ℚ) - (Q k : ℚ) ≠ 0 := strict_Q_ne hQ hjL (by omega) (by omega)
          have hdiff2 : -(Q (j + 1) : ℚ) + (Q k : ℚ) ≠ 0 := by intro h; apply hdiff; linarith only [h]
          field_simp
          ring
        rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← hih_neg, hneg_prod]
        have hz1 : z + (Q (j + 1) : ℚ) ≠ 0 := hz (j + 1) (le_refl _)
        have hdn : lagrangeDen Q (j + 1) (j + 1) ≠ 0 := lagrangeDen_ne_zero hQ hjL (le_refl _)
        field_simp
      rw [hneg_sum, show j + 1 + 1 = j + 2 from rfl, Finset.sum_range_succ (n := j + 1)]
      ring
  have sum_inv_lagrangeDen_zero (Q : ℕ → ℕ) (L : ℕ)
    (hQ : ∀ i j, i < j → j ≤ L → Q i < Q j) (j : ℕ) (hj1 : 1 ≤ j) (hjL : j ≤ L) :
      ∑ k ∈ Finset.range (j + 1), (1 : ℚ) / lagrangeDen Q j k = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have hih := lagrange_partial_fraction Q L hQ m (by omega) (-(Q (m + 1) : ℚ)) (by
      intro i hi
      have hne := strict_Q_ne hQ (by omega) hjL (by omega : i ≠ m + 1)
      intro h0; apply hne; linarith only [h0])
    rw [Finset.sum_range_succ]
    have hneg_prod : (∏ i ∈ Finset.range (m + 1), (-(Q (m + 1) : ℚ) + (Q i : ℚ))) =
        lagrangeDen Q (m + 1) (m + 1) := by
      rw [lagrangeDen_succ_last]
      refine Finset.prod_congr rfl ?_
      intro i _; ring
    rw [hneg_prod] at hih
    have hsum : ∑ k ∈ Finset.range (m + 1), (1 : ℚ) / lagrangeDen Q (m + 1) k =
        -(∑ k ∈ Finset.range (m + 1), (1 : ℚ) / ((-(Q (m + 1) : ℚ) + (Q k : ℚ)) * lagrangeDen Q m k)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [Finset.mem_range] at hk
      rw [lagrangeDen_succ_of_le (by omega)]
      have hdk : lagrangeDen Q m k ≠ 0 := lagrangeDen_ne_zero hQ (by omega) (by omega)
      have hdiff : (Q (m + 1) : ℚ) - (Q k : ℚ) ≠ 0 := strict_Q_ne hQ hjL (by omega) (by omega)
      have hdiff2 : -(Q (m + 1) : ℚ) + (Q k : ℚ) ≠ 0 := by intro h; apply hdiff; linarith only [h]
      field_simp; ring
    rw [hsum, ← hih]
    ring
  have lagrangeDen_shift (Q : ℕ → ℕ) (m k : ℕ) (hk : k ≤ m) :
      lagrangeDen Q (m + 1) (k + 1) =
      ((Q 0 : ℚ) - (Q (k + 1) : ℚ)) * lagrangeDen (fun i => Q (i + 1)) m k := by
    dsimp only [lagrangeDen]
    have h0mem : 0 ∈ (Finset.range (m + 2)).erase (k + 1) := by
      rw [Finset.mem_erase, Finset.mem_range]; omega
    rw [← Finset.mul_prod_erase _ _ h0mem]
    congr 1
    refine Finset.prod_bij (fun x _ => x - 1) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hx
      rw [Finset.mem_erase, Finset.mem_range]; omega
    · intro x1 hx1 x2 hx2 h
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hx1 hx2
      omega
    · intro y hy
      rw [Finset.mem_erase, Finset.mem_range] at hy
      refine ⟨y + 1, ?_, by omega⟩
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range]; omega
    · intro x hx
      rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_range] at hx
      have hsucc : x - 1 + 1 = x := by omega
      rw [hsucc]
  have divDiffPoly_succ_eq (Q : ℕ → ℕ) (L : ℕ)
    (hQ : ∀ i j, i < j → j ≤ L → Q i < Q j) (m : ℕ) (hm : m + 1 ≤ L)
    (P R : Polynomial ℤ)
    (hPR : P - Polynomial.C (P.eval (Q 0 : ℤ)) = (Polynomial.X - Polynomial.C (Q 0 : ℤ)) * R) :
      divDiffPoly Q (m + 1) P = divDiffPoly (fun i => Q (i + 1)) m R := by
    dsimp only [divDiffPoly]
    have hconst_zero :
        ∑ k ∈ Finset.range (m + 2),
          ((-1 : ℚ) ^ (m + 1) * ((P.eval (Q 0 : ℤ) : ℤ) : ℚ)) / lagrangeDen Q (m + 1) k = 0 := by
      have hfactor : ∀ k ∈ Finset.range (m + 2),
          ((-1 : ℚ) ^ (m + 1) * ((P.eval (Q 0 : ℤ) : ℤ) : ℚ)) / lagrangeDen Q (m + 1) k =
            ((-1 : ℚ) ^ (m + 1) * ((P.eval (Q 0 : ℤ) : ℤ) : ℚ)) * (1 / lagrangeDen Q (m + 1) k) := by
        intro k _; ring
      rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum,
        sum_inv_lagrangeDen_zero Q L hQ (m + 1) (by omega) hm, mul_zero]
    have hsub :
        ∑ k ∈ Finset.range (m + 2),
          ((-1 : ℚ) ^ (m + 1) * ((P.eval (Q k : ℤ) : ℤ) : ℚ)) / lagrangeDen Q (m + 1) k =
        ∑ k ∈ Finset.range (m + 2),
          ((-1 : ℚ) ^ (m + 1) * (((P.eval (Q k : ℤ) - P.eval (Q 0 : ℤ)) : ℤ) : ℚ)) / lagrangeDen Q (m + 1) k := by
      have : ∑ k ∈ Finset.range (m + 2),
          ((-1 : ℚ) ^ (m + 1) * (((P.eval (Q k : ℤ) - P.eval (Q 0 : ℤ)) : ℤ) : ℚ)) / lagrangeDen Q (m + 1) k =
        (∑ k ∈ Finset.range (m + 2),
          ((-1 : ℚ) ^ (m + 1) * ((P.eval (Q k : ℤ) : ℤ) : ℚ)) / lagrangeDen Q (m + 1) k) -
        (∑ k ∈ Finset.range (m + 2),
          ((-1 : ℚ) ^ (m + 1) * ((P.eval (Q 0 : ℤ) : ℤ) : ℚ)) / lagrangeDen Q (m + 1) k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro k _; push_cast; ring
      linarith only [this, hconst_zero]
    rw [hsub, Finset.sum_range_succ']
    simp only [sub_self, Int.cast_zero, mul_zero, zero_div, add_zero]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_range] at hk
    have heval : P.eval (Q (k + 1) : ℤ) - P.eval (Q 0 : ℤ) =
        ((Q (k + 1) : ℤ) - (Q 0 : ℤ)) * R.eval (Q (k + 1) : ℤ) := by
      have h := congrArg (Polynomial.eval (Q (k + 1) : ℤ)) hPR
      simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] using h
    rw [heval, lagrangeDen_shift Q m k (by omega)]
    have hne : (Q 0 : ℚ) - (Q (k + 1) : ℚ) ≠ 0 := strict_Q_ne hQ (by omega) (by omega) (by omega)
    have hQ' : ∀ i j, i < j → j ≤ L - 1 → Q (i + 1) < Q (j + 1) := by
      intro i j hij hj; exact hQ (i + 1) (j + 1) (by omega) (by omega)
    have hden_ne : lagrangeDen (fun i => Q (i + 1)) m k ≠ 0 :=
      lagrangeDen_ne_zero hQ' (by omega) (by omega)
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have divDiffPoly_int_and_vanish :
      ∀ j : ℕ, ∀ Q : ℕ → ℕ, (∀ a b, a < b → b ≤ j → Q a < Q b) →
      ∀ P : Polynomial ℤ,
        (∃ z : ℤ, divDiffPoly Q j P = (z : ℚ)) ∧
        (P.natDegree < j → divDiffPoly Q j P = 0) ∧
        (P = Polynomial.X ^ j → divDiffPoly Q j P = 1) := by
    intro j
    induction j with
    | zero =>
      intro Q _ P
      refine ⟨⟨P.eval (Q 0 : ℤ), ?_⟩, ?_, ?_⟩
      · simp [divDiffPoly, lagrangeDen]
      · intro hlt; omega
      · intro hP; rw [hP]; simp [divDiffPoly, lagrangeDen]
    | succ m ih =>
      intro Q hQ P
      obtain ⟨R, hPR, hR0, hRlt⟩ := poly_sub_eval_factor P (Q 0 : ℤ)
      have hstep := divDiffPoly_succ_eq Q (m + 1) hQ m (le_refl _) P R hPR
      have hQ' : ∀ a b, a < b → b ≤ m → Q (a + 1) < Q (b + 1) := by
        intro a b hab hb; exact hQ (a + 1) (b + 1) (by omega) (by omega)
      obtain ⟨hint, hvan, hmon⟩ := ih (fun i => Q (i + 1)) hQ' R
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep]; exact hint
      · intro hdeg
        rw [hstep]
        by_cases h0 : P.natDegree = 0
        · rw [hR0 h0]; simp [divDiffPoly]
        · exact hvan (by have := hRlt (by omega); omega)
      · intro hP
        rw [hstep]
        -- For P = X^(m+1), R = X^m + (lower degree), so R - X^m has natDegree < m!
        have hdeg_diff : (R - Polynomial.X ^ m).natDegree < m ∨ R = Polynomial.X ^ m := by
          by_cases hRm : R = Polynomial.X ^ m
          · exact Or.inr hRm
          · left
            have hP' : Polynomial.X ^ (m + 1) - Polynomial.C ((Q 0 : ℤ) ^ (m + 1)) =
                (Polynomial.X - Polynomial.C (Q 0 : ℤ)) * R := by
              simpa [hP, Polynomial.eval_pow, Polynomial.eval_X] using hPR
            -- Compare degree of (X - C c) * (R - X^m) = C c * X^m - C (c^(m+1))!
            have hrem : (Polynomial.X - Polynomial.C (Q 0 : ℤ)) * (R - Polynomial.X ^ m) =
                Polynomial.C (Q 0 : ℤ) * Polynomial.X ^ m - Polynomial.C ((Q 0 : ℤ) ^ (m + 1)) := by
              have h1 : (Polynomial.X - Polynomial.C (Q 0 : ℤ)) * Polynomial.X ^ m =
                  Polynomial.X ^ (m + 1) - Polynomial.C (Q 0 : ℤ) * Polynomial.X ^ m := by ring
              linear_combination hP'.symm - h1
            have hne_sub : R - Polynomial.X ^ m ≠ 0 := sub_ne_zero.mpr hRm
            have hdeg_lhs : ((Polynomial.X - Polynomial.C (Q 0 : ℤ)) * (R - Polynomial.X ^ m)).natDegree =
                1 + (R - Polynomial.X ^ m).natDegree := by
              rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hne_sub,
                Polynomial.natDegree_X_sub_C]
            have hdeg_rhs : (Polynomial.C (Q 0 : ℤ) * Polynomial.X ^ m - Polynomial.C ((Q 0 : ℤ) ^ (m + 1))).natDegree ≤ m := by
              have h1 := Polynomial.natDegree_sub_le (Polynomial.C (Q 0 : ℤ) * Polynomial.X ^ m)
                (Polynomial.C ((Q 0 : ℤ) ^ (m + 1)))
              have h2 : (Polynomial.C (Q 0 : ℤ) * Polynomial.X ^ m).natDegree ≤ m := by
                calc (Polynomial.C (Q 0 : ℤ) * Polynomial.X ^ m).natDegree
                    ≤ (Polynomial.C (Q 0 : ℤ)).natDegree + (Polynomial.X ^ m).natDegree :=
                      Polynomial.natDegree_mul_le
                  _ = 0 + m := by simp
                  _ = m := by omega
              simp only [Polynomial.natDegree_C] at h1
              omega
            rw [hrem] at hdeg_lhs
            omega
        rcases hdeg_diff with hlt | hEq
        · have hlin : divDiffPoly (fun i => Q (i + 1)) m R =
              divDiffPoly (fun i => Q (i + 1)) m (R - Polynomial.X ^ m) +
                divDiffPoly (fun i => Q (i + 1)) m (Polynomial.X ^ m) := by
            dsimp only [divDiffPoly]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl ?_
            intro k _
            simp only [Polynomial.eval_sub]
            push_cast; ring
          have hvan' := (ih (fun i => Q (i + 1)) hQ' (R - Polynomial.X ^ m)).2.1 hlt
          have hmon' := (ih (fun i => Q (i + 1)) hQ' (Polynomial.X ^ m)).2.2 rfl
          linarith only [hlin, hvan', hmon']
        · rw [hEq]
          exact (ih (fun i => Q (i + 1)) hQ' (Polynomial.X ^ m)).2.2 rfl
  
  -- Swap sum to express moment m_n = sum_{k=0}^L w_k Q_k^n as sum_{j=0}^L divDiffPoly Q j (X^n)
  have stieltjes_moment_eq_sum_divDiff (Q : ℕ → ℕ) (L n : ℕ) :
      ∑ k ∈ Finset.range (L + 1), stieltjesWeight Q L k * (Q k : ℚ) ^ n =
      ∑ j ∈ Finset.range (L + 1), divDiffPoly Q j (Polynomial.X ^ n) := by
    dsimp only [stieltjesWeight, divDiffPoly]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
      omega
    · intro p1 _ p2 _ h
      cases p1; cases p2
      simp only [Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, h2⟩
      have := eq_of_heq h2
      subst this; rfl
    · intro q hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      omega
    · intro p _
      simp only [Polynomial.eval_pow, Polynomial.eval_X, Int.cast_pow, Int.cast_natCast]
      ring
  have stieltjes_moment_int (Q : ℕ → ℕ) (L n : ℕ)
    (hQ : ∀ i j, i < j → j ≤ L → Q i < Q j) :
      ∃ z : ℤ, ∑ k ∈ Finset.range (L + 1), stieltjesWeight Q L k * (Q k : ℚ) ^ n = (z : ℚ) := by
    rw [stieltjes_moment_eq_sum_divDiff]
    have hall : ∀ j ∈ Finset.range (L + 1), ∃ z : ℤ, divDiffPoly Q j (Polynomial.X ^ n) = (z : ℚ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      exact (divDiffPoly_int_and_vanish j Q (fun a b hab hb => hQ a b hab (by omega)) (Polynomial.X ^ n)).1
    choose f hf using hall
    refine ⟨∑ j ∈ (Finset.range (L + 1)).attach, f j.1 j.2, ?_⟩
    rw [Int.cast_sum, ← Finset.sum_attach (Finset.range (L + 1))]
    refine Finset.sum_congr rfl ?_
    intro j _
    exact hf j.1 j.2
  have stieltjes_moment_truncation_eq (Q1 Q2 : ℕ → ℕ) (L1 L2 n : ℕ)
    (hQ1 : ∀ i j, i < j → j ≤ L1 → Q1 i < Q1 j)
    (hQ2 : ∀ i j, i < j → j ≤ L2 → Q2 i < Q2 j)
    (hn1 : n ≤ L1) (hn2 : n ≤ L2)
    (hagree : ∀ i, i < n → Q1 i = Q2 i) :
      ∑ k ∈ Finset.range (L1 + 1), stieltjesWeight Q1 L1 k * (Q1 k : ℚ) ^ n =
      ∑ k ∈ Finset.range (L2 + 1), stieltjesWeight Q2 L2 k * (Q2 k : ℚ) ^ n := by
    rw [stieltjes_moment_eq_sum_divDiff, stieltjes_moment_eq_sum_divDiff]
    have htrunc1 : ∑ j ∈ Finset.range (L1 + 1), divDiffPoly Q1 j (Polynomial.X ^ n) =
        ∑ j ∈ Finset.range (n + 1), divDiffPoly Q1 j (Polynomial.X ^ n) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hjnot
      rw [Finset.mem_range] at hj hjnot
      have hlt : (Polynomial.X ^ n : Polynomial ℤ).natDegree < j := by
        simp only [Polynomial.natDegree_X_pow]; omega
      exact (divDiffPoly_int_and_vanish j Q1 (fun a b hab hb => hQ1 a b hab (by omega)) (Polynomial.X ^ n)).2.1 hlt
    have htrunc2 : ∑ j ∈ Finset.range (L2 + 1), divDiffPoly Q2 j (Polynomial.X ^ n) =
        ∑ j ∈ Finset.range (n + 1), divDiffPoly Q2 j (Polynomial.X ^ n) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j hj hjnot
      rw [Finset.mem_range] at hj hjnot
      have hlt : (Polynomial.X ^ n : Polynomial ℤ).natDegree < j := by
        simp only [Polynomial.natDegree_X_pow]; omega
      exact (divDiffPoly_int_and_vanish j Q2 (fun a b hab hb => hQ2 a b hab (by omega)) (Polynomial.X ^ n)).2.1 hlt
    rw [htrunc1, htrunc2, Finset.sum_range_succ, Finset.sum_range_succ]
    have htop1 := (divDiffPoly_int_and_vanish n Q1 (fun a b hab hb => hQ1 a b hab (by omega)) (Polynomial.X ^ n)).2.2 rfl
    have htop2 := (divDiffPoly_int_and_vanish n Q2 (fun a b hab hb => hQ2 a b hab (by omega)) (Polynomial.X ^ n)).2.2 rfl
    rw [htop1, htop2]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp only [divDiffPoly, lagrangeDen]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Finset.mem_range] at hk
    rw [hagree k (by omega)]
    have hprod : (∏ i ∈ (Finset.range (j + 1)).erase k, ((Q1 i : ℚ) - (Q2 k : ℚ))) =
        ∏ i ∈ (Finset.range (j + 1)).erase k, ((Q2 i : ℚ) - (Q2 k : ℚ)) := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      rw [Finset.mem_erase, Finset.mem_range] at hi
      rw [hagree i (by omega)]
    rw [hprod]
  have lagrangeDen_split (Q : ℕ → ℕ) (j k : ℕ) (hkj : k ≤ j) :
      lagrangeDen Q j k =
      (-1 : ℚ) ^ k * (∏ i ∈ Finset.range k, ((Q k : ℚ) - (Q i : ℚ))) *
        (∏ i ∈ Finset.Icc (k + 1) j, ((Q i : ℚ) - (Q k : ℚ))) := by
    dsimp only [lagrangeDen]
    have hunion : (Finset.range (j + 1)).erase k = Finset.range k ∪ Finset.Icc (k + 1) j := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
      omega
    have hdisj : Disjoint (Finset.range k) (Finset.Icc (k + 1) j) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_Icc] at hx2
      omega
    rw [hunion, Finset.prod_union hdisj]
    have hflip : ∏ i ∈ Finset.range k, ((Q i : ℚ) - (Q k : ℚ)) =
        (-1 : ℚ) ^ k * ∏ i ∈ Finset.range k, ((Q k : ℚ) - (Q i : ℚ)) := by
      have h1 : ∀ i ∈ Finset.range k, ((Q i : ℚ) - (Q k : ℚ)) = (-1 : ℚ) * ((Q k : ℚ) - (Q i : ℚ)) := by
        intro i _; ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hflip]
  have stieltjesWeight_pos_and_le (Q : ℕ → ℕ) (L : ℕ) (hL : 1 ≤ L)
    (hQ : ∀ i j, i < j → j ≤ L → Q i < Q j)
    (hlast : Q (L - 1) + 2 ≤ Q L) (k : ℕ) (hk : k ≤ L) :
      0 < stieltjesWeight Q L k ∧
      stieltjesWeight Q L k ≤ 1 / (∏ i ∈ Finset.range k, ((Q k : ℚ) - (Q i : ℚ))) := by
    set P : ℚ := ∏ i ∈ Finset.range k, ((Q k : ℚ) - (Q i : ℚ))
    have hP_pos : 0 < P := by
      apply Finset.prod_pos
      intro i hi
      rw [Finset.mem_range] at hi
      have : Q i < Q k := hQ i k hi hk
      have : (Q i : ℚ) < (Q k : ℚ) := by exact_mod_cast this
      linarith only [this]
    set t : ℕ → ℚ := fun r => 1 / (∏ i ∈ Finset.Icc (k + 1) (k + r), ((Q i : ℚ) - (Q k : ℚ)))
    have ht_pos : ∀ r, r ≤ L - k → 0 < t r := by
      intro r hr
      apply div_pos one_pos
      apply Finset.prod_pos
      intro i hi
      rw [Finset.mem_Icc] at hi
      have : Q k < Q i := hQ k i (by omega) (by omega)
      have : (Q k : ℚ) < (Q i : ℚ) := by exact_mod_cast this
      linarith only [this]
    have ht_step : ∀ r, r < L - k → t (r + 1) = t r / ((Q (k + r + 1) : ℚ) - (Q k : ℚ)) := by
      intro r hr
      dsimp only [t]
      have hIcc : Finset.Icc (k + 1) (k + (r + 1)) = insert (k + r + 1) (Finset.Icc (k + 1) (k + r)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : k + r + 1 ∉ Finset.Icc (k + 1) (k + r) := by
        simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.prod_insert hnotmem, div_div, mul_comm]
    have hQ_gap : ∀ r, 1 ≤ r → k + r ≤ L → r ≤ Q (k + r) - Q k := by
      intro r
      induction r with
      | zero => intro h0; omega
      | succ r ih =>
        intro _ hkr
        rw [show k + (r + 1) = k + r + 1 by omega]
        by_cases hr0 : r = 0
        · subst hr0
          simp only [add_zero]
          have := hQ k (k + 1) (by omega) (by omega)
          omega
        · have hprev := ih (by omega) (by omega)
          have hinc := hQ (k + r) (k + r + 1) (by omega) (by omega)
          omega
    have ht_dec : ∀ r, r < L - k → t (r + 1) ≤ t r := by
      intro r hr
      rw [ht_step r hr]
      have hgap : (1 : ℚ) ≤ (Q (k + r + 1) : ℚ) - (Q k : ℚ) := by
        have : Q k < Q (k + r + 1) := hQ k (k + r + 1) (by omega) (by omega)
        have : Q k + 1 ≤ Q (k + r + 1) := by omega
        have : (Q k : ℚ) + 1 ≤ (Q (k + r + 1) : ℚ) := by exact_mod_cast this
        linarith only [this]
      exact div_le_self (le_of_lt (ht_pos r (by omega))) hgap
    have hw_eq : stieltjesWeight Q L k =
        (1 / P) * ∑ r ∈ Finset.range (L - k + 1), (-1 : ℚ) ^ r * t r := by
      dsimp only [stieltjesWeight]
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - k) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j1 hj1 j2 hj2 h; rw [Finset.mem_Icc] at hj1 hj2; omega
      · intro r hr; rw [Finset.mem_range] at hr
        refine ⟨k + r, ?_, by omega⟩
        rw [Finset.mem_Icc]; omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        have hkj : k + (j - k) = j := by omega
        rw [lagrangeDen_split Q j k hj.1]
        dsimp only [t, P]
        rw [hkj]
        have hP_ne : P ≠ 0 := ne_of_gt hP_pos
        have hden_ne : (∏ i ∈ Finset.Icc (k + 1) j, ((Q i : ℚ) - (Q k : ℚ))) ≠ 0 := by
          apply Finset.prod_ne_zero_iff.mpr
          intro i hi; rw [Finset.mem_Icc] at hi
          exact strict_Q_ne hQ (by omega) hk (by omega)
        have hpow' : (-1 : ℚ) ^ j = (-1 : ℚ) ^ k * (-1 : ℚ) ^ (j - k) := by
          rw [← pow_add, hkj]
        rw [hpow']
        have hneg_ne : (-1 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        field_simp
    have hle_sum := (alt_sum_nonneg_and_le_head (L - k) t ht_dec ht_pos).2
    have ht0 : t 0 = 1 := by
      dsimp only [t]
      have : Finset.Icc (k + 1) (k + 0) = ∅ := by
        ext x; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [this, Finset.prod_empty, div_one]
    have hle : stieltjesWeight Q L k ≤ 1 / P := by
      rw [hw_eq]
      calc (1 / P) * ∑ r ∈ Finset.range (L - k + 1), (-1 : ℚ) ^ r * t r
          ≤ (1 / P) * t 0 := mul_le_mul_of_nonneg_left hle_sum (le_of_lt (div_pos one_pos hP_pos))
        _ = 1 / P := by rw [ht0, mul_one]
    have hsum_pos : 0 < ∑ r ∈ Finset.range (L - k + 1), (-1 : ℚ) ^ r * t r := by
      by_cases h0 : L - k = 0
      · exact alt_sum_pos_of_head_gt (L - k) t ht_dec ht_pos (Or.inl h0)
      · by_cases h1 : L - k = 1
        · apply alt_sum_pos_of_head_gt (L - k) t ht_dec ht_pos (Or.inr ⟨by omega, ?_⟩)
          rw [ht_step 0 (by omega), ht0]
          have hkL : k = L - 1 := by omega
          have hgap2 : (2 : ℚ) ≤ (Q (k + 0 + 1) : ℚ) - (Q k : ℚ) := by
            have : k + 0 + 1 = L := by omega
            rw [this, hkL]
            have : (Q (L - 1) : ℚ) + 2 ≤ (Q L : ℚ) := by exact_mod_cast hlast
            linarith only [this]
          rw [div_lt_iff₀ (by linarith only [hgap2])]
          linarith only [hgap2]
        · apply alt_sum_pos_of_two_step (L - k) t ht_dec ht_pos (by omega)
          by_cases h2 : L - k = 2
          · exact Or.inl h2
          · right
            refine ⟨by omega, ?_⟩
            rw [ht_step 2 (by omega)]
            have hgap3 : (3 : ℚ) ≤ (Q (k + 2 + 1) : ℚ) - (Q k : ℚ) := by
              have hg := hQ_gap 3 (by omega) (by omega)
              have : Q k + 3 ≤ Q (k + 3) := by
                have := hQ k (k + 3) (by omega) (by omega); omega
              have : (Q k : ℚ) + 3 ≤ (Q (k + 3) : ℚ) := by exact_mod_cast this
              linarith only [this]
            have ht2p := ht_pos 2 (by omega)
            rw [div_lt_iff₀ (by linarith only [hgap3])]
            nlinarith
    exact ⟨by rw [hw_eq]; exact mul_pos (div_pos one_pos hP_pos) hsum_pos, hle⟩
  have stieltjes_sum_div_eq (Q : ℕ → ℕ) (L : ℕ)
    (hQ : ∀ i j, i < j → j ≤ L → Q i < Q j) (z : ℚ) (hz : ∀ i, i ≤ L → z + (Q i : ℚ) ≠ 0) :
      ∑ k ∈ Finset.range (L + 1), stieltjesWeight Q L k / (z + (Q k : ℚ)) =
      ∑ j ∈ Finset.range (L + 1), ((-1 : ℚ) ^ j) / (∏ i ∈ Finset.range (j + 1), (z + (Q i : ℚ))) := by
    have h1 : ∀ j ∈ Finset.range (L + 1),
        ((-1 : ℚ) ^ j) / (∏ i ∈ Finset.range (j + 1), (z + (Q i : ℚ))) =
          ∑ k ∈ Finset.range (j + 1), ((-1 : ℚ) ^ j) / ((z + (Q k : ℚ)) * lagrangeDen Q j k) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hpf := lagrange_partial_fraction Q L hQ j (by omega) z (fun i hi => hz i (by omega))
      calc ((-1 : ℚ) ^ j) / (∏ i ∈ Finset.range (j + 1), (z + (Q i : ℚ)))
          = (-1 : ℚ) ^ j * (1 / (∏ i ∈ Finset.range (j + 1), (z + (Q i : ℚ)))) := by ring
        _ = (-1 : ℚ) ^ j * ∑ k ∈ Finset.range (j + 1), 1 / ((z + (Q k : ℚ)) * lagrangeDen Q j k) := by rw [hpf]
        _ = ∑ k ∈ Finset.range (j + 1), ((-1 : ℚ) ^ j) / ((z + (Q k : ℚ)) * lagrangeDen Q j k) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl ?_; intro k _; ring
    rw [Finset.sum_congr rfl h1]
    dsimp only [stieltjesWeight]
    simp_rw [Finset.sum_div]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega
    · intro p1 _ p2 _ h
      cases p1; cases p2; simp only [Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, h2⟩; have := eq_of_heq h2; subst this; rfl
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]; omega
    · intro p _
      rw [div_div, mul_comm (lagrangeDen Q p.2 p.1)]
  
  exact ⟨stieltjes_moment_int, stieltjes_moment_truncation_eq, stieltjesWeight_pos_and_le, stieltjes_sum_div_eq⟩


lemma hankel_posDef_pack :
    let stieltjesMoment : (ℕ → ℕ) → (ℕ → ℚ) → ℕ → ℕ → ℚ := fun Q w L n =>
      ∑ k ∈ Finset.range (L + 1), w k * (Q k : ℚ) ^ n
    let hankelMat : (ℕ → ℚ) → (r : ℕ) → Matrix (Fin r) (Fin r) ℚ := fun m r i j =>
      m (i.1 + j.1)
    let hankelMatShift : (ℕ → ℚ) → (r : ℕ) → Matrix (Fin r) (Fin r) ℚ := fun m r i j =>
      m (i.1 + j.1 + 1)
    (∀ (Q : ℕ → ℕ) (w : ℕ → ℚ) (L r : ℕ) (v : Fin r → ℚ),
      dotProduct v ((hankelMat (stieltjesMoment Q w L) r).mulVec v) =
        ∑ k ∈ Finset.range (L + 1), w k * (∑ i : Fin r, v i * (Q k : ℚ) ^ i.1) ^ 2) ∧
    (∀ (Q : ℕ → ℕ) (w : ℕ → ℚ) (L r : ℕ), r ≤ L + 1 →
      (∀ i j, i < j → j ≤ L → Q i < Q j) → (∀ k, k ≤ L → 0 < w k) →
      ((hankelMat (stieltjesMoment Q w L) r).IsSymm ∧
        ∀ v, v ≠ 0 → 0 < dotProduct v ((hankelMat (stieltjesMoment Q w L) r).mulVec v))) ∧
    (∀ (Q : ℕ → ℕ) (w : ℕ → ℚ) (L r : ℕ), (∀ k, k ≤ L → 0 < w k) →
      ((hankelMatShift (stieltjesMoment Q w L) r).IsSymm ∧
        ∀ v, 0 ≤ dotProduct v ((hankelMatShift (stieltjesMoment Q w L) r).mulVec v))) := by
  intro stieltjesMoment hankelMat hankelMatShift
  have hankelMat_quad_form (Q : ℕ → ℕ) (w : ℕ → ℚ) (L r : ℕ) (v : Fin r → ℚ) :
      dotProduct v ((hankelMat (stieltjesMoment Q w L) r).mulVec v) =
      ∑ k ∈ Finset.range (L + 1), w k * (∑ i : Fin r, v i * (Q k : ℚ) ^ i.1) ^ 2 := by
    simp only [dotProduct, mulVec, hankelMat, stieltjesMoment]
    have h1 : ∀ i : Fin r,
        v i * ∑ j : Fin r, (∑ k ∈ Finset.range (L + 1), w k * (Q k : ℚ) ^ (i.1 + j.1)) * v j =
        ∑ k ∈ Finset.range (L + 1), w k * (v i * (Q k : ℚ) ^ i.1) *
          (∑ j : Fin r, v j * (Q k : ℚ) ^ j.1) := by
      intro i
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro k _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [pow_add]; ring
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _; ring
  have hankelMatShift_quad_form (Q : ℕ → ℕ) (w : ℕ → ℚ) (L r : ℕ) (v : Fin r → ℚ) :
      dotProduct v ((hankelMatShift (stieltjesMoment Q w L) r).mulVec v) =
      ∑ k ∈ Finset.range (L + 1), w k * (Q k : ℚ) * (∑ i : Fin r, v i * (Q k : ℚ) ^ i.1) ^ 2 := by
    simp only [dotProduct, mulVec, hankelMatShift, stieltjesMoment]
    have h1 : ∀ i : Fin r,
        v i * ∑ j : Fin r, (∑ k ∈ Finset.range (L + 1), w k * (Q k : ℚ) ^ (i.1 + j.1 + 1)) * v j =
        ∑ k ∈ Finset.range (L + 1), w k * (Q k : ℚ) * (v i * (Q k : ℚ) ^ i.1) *
          (∑ j : Fin r, v j * (Q k : ℚ) ^ j.1) := by
      intro i
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro k _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [pow_succ, pow_add]; ring
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _; ring
  have hankelMat_posDef (Q : ℕ → ℕ) (w : ℕ → ℚ) (L r : ℕ)
    (hrL : r ≤ L + 1)
    (hQ : ∀ i j, i < j → j ≤ L → Q i < Q j)
    (hw : ∀ k, k ≤ L → 0 < w k) :
      ((hankelMat (stieltjesMoment Q w L) r).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v ((hankelMat (stieltjesMoment Q w L) r).mulVec v)) := by
    refine ⟨?_, ?_⟩
    · ext i j
      rw [transpose_apply]
      dsimp only [hankelMat]
      rw [add_comm]
    · intro v hv
      rw [hankelMat_quad_form]
      have hnn : ∀ k ∈ Finset.range (L + 1), 0 ≤ w k * (∑ i : Fin r, v i * (Q k : ℚ) ^ i.1) ^ 2 := by
        intro k hk
        rw [Finset.mem_range] at hk
        exact mul_nonneg (le_of_lt (hw k (by omega))) (sq_nonneg _)
      set P : Polynomial ℚ := ∑ i : Fin r, Polynomial.C (v i) * Polynomial.X ^ i.1
      have hcoeff : ∀ i : Fin r, P.coeff i.1 = v i := by
        intro i
        dsimp only [P]
        rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          have hne : i.1 ≠ j.1 := fun h => hji (Fin.ext h.symm)
          simp [hne]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hPne : P ≠ 0 := by
        intro h0
        apply hv
        ext i
        have := hcoeff i
        rw [h0, Polynomial.coeff_zero] at this
        exact this.symm
      have hPdeg : P.natDegree < r := by
        by_cases hr0 : r = 0
        · subst hr0; exact absurd (Subsingleton.elim v 0) hv
        · have hle : P.natDegree ≤ r - 1 := by
            dsimp only [P]
            apply Polynomial.natDegree_sum_le_of_forall_le
            intro i _
            calc (Polynomial.C (v i) * Polynomial.X ^ i.1).natDegree
                ≤ (Polynomial.C (v i)).natDegree + (Polynomial.X ^ i.1).natDegree :=
                  Polynomial.natDegree_mul_le
              _ = 0 + i.1 := by simp
              _ ≤ r - 1 := by omega
          omega
      have heval : ∀ t : ℚ, P.eval t = ∑ i : Fin r, v i * t ^ i.1 := by
        intro t
        dsimp only [P]
        rw [Polynomial.eval_finsetSum]
        refine Finset.sum_congr rfl ?_
        intro i _
        simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      have hex_ne : ∃ k ∈ Finset.range (L + 1), P.eval (Q k : ℚ) ≠ 0 := by
        by_contra hall
        push Not at hall
        let S := (Finset.range (L + 1)).image (fun k => (Q k : ℚ))
        have hcardS : S.card = L + 1 := by
          rw [Finset.card_image_of_injOn]
          · exact Finset.card_range (L + 1)
          · intro a ha b hb hab
            rw [Finset.mem_coe, Finset.mem_range] at ha hb
            have hab' : (Q a : ℚ) = (Q b : ℚ) := hab
            have habN : Q a = Q b := by exact_mod_cast hab'
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := hQ a b hlt (by omega); omega
            · have := hQ b a hgt (by omega); omega
        have hsub : S ⊆ P.roots.toFinset := by
          intro x hx
          rw [Finset.mem_image] at hx
          rcases hx with ⟨k, hk, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot]
          exact hall k hk
        have hcard1 : S.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        have hcard2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le P.roots
        have hcard3 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
        omega
      rcases hex_ne with ⟨k0, hk0, hne0⟩
      have hpos0 : 0 < w k0 * (∑ i : Fin r, v i * (Q k0 : ℚ) ^ i.1) ^ 2 := by
        rw [← heval]
        rw [Finset.mem_range] at hk0
        exact mul_pos (hw k0 (by omega)) (sq_pos_of_ne_zero hne0)
      have hle_sum : w k0 * (∑ i : Fin r, v i * (Q k0 : ℚ) ^ i.1) ^ 2 ≤
          ∑ k ∈ Finset.range (L + 1), w k * (∑ i : Fin r, v i * (Q k : ℚ) ^ i.1) ^ 2 :=
        Finset.single_le_sum hnn hk0
      linarith only [hpos0, hle_sum]
  have hankelMatShift_posSemidef (Q : ℕ → ℕ) (w : ℕ → ℚ) (L r : ℕ)
    (hw : ∀ k, k ≤ L → 0 < w k) :
      ((hankelMatShift (stieltjesMoment Q w L) r).IsSymm ∧ ∀ v, 0 ≤ dotProduct v ((hankelMatShift (stieltjesMoment Q w L) r).mulVec v)) := by
    refine ⟨?_, ?_⟩
    · ext i j
      rw [transpose_apply]
      dsimp only [hankelMatShift]
      congr 1; omega
    · intro v
      rw [hankelMatShift_quad_form]
      apply Finset.sum_nonneg
      intro k hk
      rw [Finset.mem_range] at hk
      have hwk : 0 ≤ w k := le_of_lt (hw k (by omega))
      have hQk : (0 : ℚ) ≤ (Q k : ℚ) := Nat.cast_nonneg _
      exact mul_nonneg (mul_nonneg hwk hQk) (sq_nonneg _)
  exact ⟨hankelMat_quad_form, hankelMat_posDef, hankelMatShift_posSemidef⟩


lemma stieltjes_hankel_q_pow_lt (Q : ℕ → ℕ) (w : ℕ → ℚ) (L r a q0 : ℕ)
    (hr2 : 2 ≤ r) (hrL : r ≤ L + 1) (ha : 0 < a) (hq0 : 0 < q0) (hQ0 : Q 0 = 0)
    (hQ : ∀ i j, i < j → j ≤ L → Q i < Q j)
    (hw : ∀ k, k ≤ L → 0 < w k)
    (hM_int : ∀ n, n < r → ∃ z : ℤ,
      (a : ℚ) * ∑ l ∈ Finset.range (L + 1), w l * (Q l : ℚ) ^ n / ((q0 : ℚ) + (Q l : ℚ)) = (z : ℚ))
    (hm_int : ∀ n, n < 2 * r - 1 → ∃ z : ℤ,
      ∑ k ∈ Finset.range (L + 1), w k * (Q k : ℚ) ^ n = (z : ℚ)) :
    let stieltjesMoment : (ℕ → ℕ) → (ℕ → ℚ) → ℕ → ℕ → ℚ := fun Q w L n =>
      ∑ k ∈ Finset.range (L + 1), w k * (Q k : ℚ) ^ n
    let hankelMat : (ℕ → ℚ) → (r : ℕ) → Matrix (Fin r) (Fin r) ℚ := fun m _r i j =>
      m (i.1 + j.1)
    ((q0 : ℚ) ^ r) < (a : ℚ) * (hankelMat (stieltjesMoment Q w L) r).det := by
  intro stieltjesMoment hankelMat
  let hankelMatShift : (ℕ → ℚ) → (r : ℕ) → Matrix (Fin r) (Fin r) ℚ := fun m r i j =>
    m (i.1 + j.1 + 1)
  let borderedMat : (ℕ → ℚ) → (ℕ → ℚ) → (k : ℕ) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
    fun m ν k i j => Fin.lastCases (ν j.1) (fun i' => m (i'.1 + j.1)) i
  let orthCof : (ℕ → ℚ) → (k : ℕ) → Fin (k + 1) → ℚ := fun m k j =>
    (-1 : ℚ) ^ (k + j.1) *
      (Matrix.of fun (i' : Fin k) (j' : Fin k) => m (i'.1 + (j.succAbove j').1)).det
  let orthPoly : (ℕ → ℚ) → (k : ℕ) → Polynomial ℚ := fun m k =>
    ∑ j : Fin (k + 1), Polynomial.C (orthCof m k j) * Polynomial.X ^ j.1
  have hankelMat_posDef := hankel_posDef_pack.2.1
  have hankelMatShift_posSemidef := hankel_posDef_pack.2.2
  have borderedMat_det_eq_sum_cof (m ν : ℕ → ℚ) (k : ℕ) :
      (borderedMat m ν k).det = ∑ j : Fin (k + 1), orthCof m k j * ν j.1 := by
    rw [Matrix.det_succ_row (borderedMat m ν k) (Fin.last k)]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hentry : borderedMat m ν k (Fin.last k) j = ν j.1 := by
      simp [borderedMat]
    have hsub : (borderedMat m ν k).submatrix (Fin.last k).succAbove j.succAbove =
        Matrix.of fun (i' : Fin k) (j' : Fin k) => m (i'.1 + (j.succAbove j').1) := by
      ext i' j'
      rw [Matrix.submatrix_apply, Fin.succAbove_last]
      simp [borderedMat]
    rw [hentry, hsub]
    simp only [orthCof, Fin.val_last]
    ring
  have orthCof_last (m : ℕ → ℚ) (k : ℕ) :
      orthCof m k (Fin.last k) = (hankelMat m k).det := by
    dsimp only [orthCof, hankelMat]
    have hsign : (-1 : ℚ) ^ (k + (Fin.last k).1) = 1 := by
      rw [Fin.val_last, show k + k = 2 * k by omega, pow_mul]; norm_num
    rw [hsign, one_mul]
    congr 1
    ext i' j'
    simp [Fin.succAbove_last]
  have orthPoly_eval (m : ℕ → ℚ) (k : ℕ) (t : ℚ) :
      (orthPoly m k).eval t = (borderedMat m (fun n => t ^ n) k).det := by
    rw [borderedMat_det_eq_sum_cof]
    dsimp only [orthPoly]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl ?_
    intro j _
    simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have orthPoly_ortho_pow (Q : ℕ → ℕ) (w : ℕ → ℚ) (L k i : ℕ) (hi : i < k) :
      ∑ l ∈ Finset.range (L + 1),
      w l * (Q l : ℚ) ^ i * (orthPoly (stieltjesMoment Q w L) k).eval (Q l : ℚ) = 0 := by
    set m := stieltjesMoment Q w L
    have hev : ∀ l, (orthPoly m k).eval (Q l : ℚ) =
        ∑ j : Fin (k + 1), orthCof m k j * (Q l : ℚ) ^ j.1 := by
      intro l
      rw [orthPoly_eval, borderedMat_det_eq_sum_cof]
    simp_rw [hev, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∑ j : Fin (k + 1), ∑ l ∈ Finset.range (L + 1),
          w l * (Q l : ℚ) ^ i * (orthCof m k j * (Q l : ℚ) ^ j.1) =
        ∑ j : Fin (k + 1), orthCof m k j * m (i + j.1) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      dsimp only [m, stieltjesMoment]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro l _
      rw [pow_add]; ring
    rw [hsum, ← borderedMat_det_eq_sum_cof m (fun n => m (i + n)) k]
    apply Matrix.det_zero_of_row_eq (i := Fin.castSucc ⟨i, hi⟩) (j := Fin.last k)
    · exact Fin.castSucc_ne_last ⟨i, hi⟩
    · ext j
      simp only [borderedMat, Fin.lastCases_castSucc, Fin.lastCases_last]
  have orthPoly_ortho_poly (Q : ℕ → ℕ) (w : ℕ → ℚ) (L k : ℕ) (S : Polynomial ℚ)
    (hS : S = 0 ∨ S.natDegree < k) :
      ∑ l ∈ Finset.range (L + 1),
      w l * S.eval (Q l : ℚ) * (orthPoly (stieltjesMoment Q w L) k).eval (Q l : ℚ) = 0 := by
    rcases hS with rfl | hdeg
    · simp
    · have hexp : ∀ t : ℚ, S.eval t = ∑ i ∈ Finset.range k, S.coeff i * t ^ i := by
        intro t
        rw [Polynomial.eval_eq_sum_range' (n := k) hdeg]
      simp_rw [hexp, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 : ∀ l ∈ Finset.range (L + 1),
          w l * (S.coeff i * (Q l : ℚ) ^ i) * (orthPoly (stieltjesMoment Q w L) k).eval (Q l : ℚ) =
            S.coeff i * (w l * (Q l : ℚ) ^ i * (orthPoly (stieltjesMoment Q w L) k).eval (Q l : ℚ)) := by
        intro l _; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, orthPoly_ortho_pow Q w L k i hi, mul_zero]
  have orthPoly_norm_sq (Q : ℕ → ℕ) (w : ℕ → ℚ) (L k : ℕ) :
      ∑ l ∈ Finset.range (L + 1),
      w l * ((orthPoly (stieltjesMoment Q w L) k).eval (Q l : ℚ)) ^ 2 =
      (hankelMat (stieltjesMoment Q w L) k).det *
        (hankelMat (stieltjesMoment Q w L) (k + 1)).det := by
    set m := stieltjesMoment Q w L
    have hev : ∀ l, w l * ((orthPoly m k).eval (Q l : ℚ)) ^ 2 =
        ∑ i : Fin (k + 1),
          w l * (orthCof m k i * (Q l : ℚ) ^ i.1) * (orthPoly m k).eval (Q l : ℚ) := by
      intro l
      rw [sq, orthPoly_eval, borderedMat_det_eq_sum_cof, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _; ring
    simp_rw [hev]
    rw [Finset.sum_comm, Fin.sum_univ_castSucc]
    have hlow : ∑ i : Fin k, ∑ l ∈ Finset.range (L + 1),
        w l * (orthCof m k (Fin.castSucc i) * (Q l : ℚ) ^ (Fin.castSucc i).1) *
          (orthPoly m k).eval (Q l : ℚ) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have h1 : ∀ l ∈ Finset.range (L + 1),
          w l * (orthCof m k (Fin.castSucc i) * (Q l : ℚ) ^ (Fin.castSucc i).1) *
            (orthPoly m k).eval (Q l : ℚ) =
          orthCof m k (Fin.castSucc i) *
            (w l * (Q l : ℚ) ^ i.1 * (orthPoly m k).eval (Q l : ℚ)) := by
        intro l _; simp only [Fin.val_castSucc]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, orthPoly_ortho_pow Q w L k i.1 i.2, mul_zero]
    rw [hlow, zero_add]
    have htop : ∑ l ∈ Finset.range (L + 1),
          w l * (orthCof m k (Fin.last k) * (Q l : ℚ) ^ (Fin.last k).1) *
            (orthPoly m k).eval (Q l : ℚ) =
        orthCof m k (Fin.last k) * (borderedMat m (fun j => m (k + j)) k).det := by
      rw [borderedMat_det_eq_sum_cof m (fun j => m (k + j)) k]
      have h1 : ∀ l ∈ Finset.range (L + 1),
          w l * (orthCof m k (Fin.last k) * (Q l : ℚ) ^ (Fin.last k).1) *
            (orthPoly m k).eval (Q l : ℚ) =
          orthCof m k (Fin.last k) *
            ∑ j : Fin (k + 1), orthCof m k j * (w l * (Q l : ℚ) ^ (k + j.1)) := by
        intro l _
        rw [orthPoly_eval, borderedMat_det_eq_sum_cof, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [Fin.val_last, pow_add]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← Finset.mul_sum]
    rw [htop, orthCof_last]
    congr 1
    apply congrArg Matrix.det
    ext i j
    refine Fin.lastCases ?_ ?_ i
    · simp [borderedMat, hankelMat]
    · intro i'; simp [borderedMat, hankelMat]
  have orthPoly_eval_neg_eq_det (m : ℕ → ℚ) (k : ℕ) (q0 : ℚ) :
      (-1 : ℚ) ^ k * (orthPoly m k).eval (-q0) =
        (q0 • hankelMat m k + hankelMatShift m k).det := by
    rw [orthPoly_eval]
    set A : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := borderedMat m (fun n => (-q0) ^ n) k
    set U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
      fun i j => if i = j then 1 else if i.1 + 1 = j.1 then q0 else 0
    have hU_tri : U.BlockTriangular id := by
      intro i j hij
      dsimp only [U, id]
      have h1 : i ≠ j := ne_of_gt hij
      have h2 : i.1 + 1 ≠ j.1 := by
        have : j.1 < i.1 := hij
        omega
      simp [h1, h2]
    have hU_det : U.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hU_tri]
      apply Finset.prod_eq_one
      intro i _
      simp [U]
    have hmul_det : A.det = (A * U).det := by
      rw [Matrix.det_mul, hU_det, mul_one]
    rw [hmul_det, Matrix.det_succ_row (A * U) (Fin.last k)]
    have hrow_zero : ∀ j : Fin (k + 1), j ≠ 0 → (A * U) (Fin.last k) j = 0 := by
      intro j hj0
      rw [Matrix.mul_apply]
      obtain ⟨j', hj'⟩ : ∃ j' : Fin k, j = j'.succ :=
        Fin.cases (fun h => absurd rfl h) (fun j' _ => ⟨j', rfl⟩) j hj0
      subst hj'
      rw [Finset.sum_eq_add (Fin.castSucc j') j'.succ]
      · have h1 : U (Fin.castSucc j') j'.succ = q0 := by
          dsimp only [U]
          have hne : Fin.castSucc j' ≠ j'.succ := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [hne]
        have h2 : U j'.succ j'.succ = 1 := by simp [U]
        have hA1 : A (Fin.last k) (Fin.castSucc j') = (-q0) ^ j'.1 := by simp [A, borderedMat]
        have hA2 : A (Fin.last k) j'.succ = (-q0) ^ (j'.1 + 1) := by simp [A, borderedMat]
        rw [h1, h2, hA1, hA2, pow_succ]; ring
      · intro h; have := congrArg Fin.val h; simp at this
      · intro x _ hne
        have hUx : U x j'.succ = 0 := by
          dsimp only [U]
          have h2 : ¬ (x.1 + 1 = j'.succ.1) := by
            intro h; apply hne.1; apply Fin.ext; simp only [Fin.val_castSucc]; simp only [Fin.val_succ] at h; omega
          rw [if_neg hne.2, if_neg h2]
        rw [hUx, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · have hAU0 : (A * U) (Fin.last k) 0 = 1 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (k + 1))]
        · simp [A, U, borderedMat]
        · intro x _ hx0
          have hUx : U x 0 = 0 := by
            dsimp only [U]
            simp [hx0]
          rw [hUx, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hsub : (A * U).submatrix (Fin.last k).succAbove (0 : Fin (k + 1)).succAbove =
          q0 • hankelMat m k + hankelMatShift m k := by
        ext i' j'
        rw [Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_zero, Matrix.mul_apply,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        dsimp only [hankelMat, hankelMatShift]
        rw [Finset.sum_eq_add (Fin.castSucc j') j'.succ]
        · have h1 : U (Fin.castSucc j') j'.succ = q0 := by
            dsimp only [U]
            have hne : Fin.castSucc j' ≠ j'.succ := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [hne]
          have h2 : U j'.succ j'.succ = 1 := by simp [U]
          have hA1 : A (Fin.castSucc i') (Fin.castSucc j') = m (i'.1 + j'.1) := by simp [A, borderedMat]
          have hA2 : A (Fin.castSucc i') j'.succ = m (i'.1 + j'.1 + 1) := by
            simp [A, borderedMat, add_assoc]
          rw [h1, h2, hA1, hA2]; ring
        · intro h; have := congrArg Fin.val h; simp at this
        · intro x _ hne
          have hUx : U x j'.succ = 0 := by
            dsimp only [U]
            have h2 : ¬ (x.1 + 1 = j'.succ.1) := by
              intro h; apply hne.1; apply Fin.ext; simp only [Fin.val_castSucc]; simp only [Fin.val_succ] at h; omega
            rw [if_neg hne.2, if_neg h2]
          rw [hUx, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hAU0, hsub]
      simp only [Fin.val_last, Fin.val_zero, add_zero, mul_one]
      have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by rw [← pow_add, show k + k = 2 * k by omega, pow_mul]; norm_num
      linear_combination (q0 • hankelMat m k + hankelMatShift m k).det * hsq
    · intro j _ hj0
      rw [hrow_zero j hj0, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  set k := r - 1
  have hk1 : 1 ≤ k := by omega
  have hr_eq : k + 1 = r := by omega
  set m := stieltjesMoment Q w L
  set M : ℕ → ℚ := fun n => (a : ℚ) * ∑ l ∈ Finset.range (L + 1), w l * (Q l : ℚ) ^ n / ((q0 : ℚ) + (Q l : ℚ))
  set P : Polynomial ℚ := orthPoly m k
  set B : ℚ := (borderedMat m M k).det
  have hB_int : ∃ z : ℤ, B = (z : ℚ) := by
    have hentry_int : ∀ i j : Fin (k + 1), ∃ z : ℤ, borderedMat m M k i j = (z : ℚ) := by
      intro i j
      refine Fin.lastCases ?_ ?_ i
      · simp only [borderedMat, Fin.lastCases_last]
        exact hM_int j.1 (by omega)
      · intro i'
        simp only [borderedMat, Fin.lastCases_castSucc]
        exact hm_int (i'.1 + j.1) (by omega)
    choose f hf using hentry_int
    refine ⟨(Matrix.of f).det, ?_⟩
    have hmap : ((Int.castRingHom ℚ).mapMatrix (Matrix.of f)) = borderedMat m M k := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, eq_intCast, Matrix.of_apply]
      exact (hf i j).symm
    dsimp only [B]
    rw [← hmap, ← RingHom.map_det]
    rfl
  have hfac : ∃ S : Polynomial ℚ,
      P - Polynomial.C (P.eval (-(q0 : ℚ))) = (Polynomial.X + Polynomial.C (q0 : ℚ)) * S ∧
      (S = 0 ∨ S.natDegree < k) := by
    have hdvd : (Polynomial.X - Polynomial.C (-(q0 : ℚ))) ∣ (P - Polynomial.C (P.eval (-(q0 : ℚ)))) := by
      rw [Polynomial.dvd_iff_isRoot]; simp [Polynomial.IsRoot]
    obtain ⟨S, hS⟩ := hdvd
    have hX : Polynomial.X - Polynomial.C (-(q0 : ℚ)) = Polynomial.X + Polynomial.C (q0 : ℚ) := by
      rw [map_neg, sub_neg_eq_add]
    rw [hX] at hS
    refine ⟨S, hS, ?_⟩
    by_cases hS0 : S = 0
    · exact Or.inl hS0
    · right
      have hPdeg : P.natDegree ≤ k := by
        dsimp only [P, orthPoly]
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro j _
        calc (Polynomial.C (orthCof m k j) * Polynomial.X ^ j.1).natDegree
            ≤ (Polynomial.C (orthCof m k j)).natDegree + (Polynomial.X ^ j.1).natDegree :=
              Polynomial.natDegree_mul_le
          _ = 0 + j.1 := by simp
          _ ≤ k := by omega
      have hsub_deg : (P - Polynomial.C (P.eval (-(q0 : ℚ)))).natDegree ≤ k := by
        have h1 := Polynomial.natDegree_sub_le P (Polynomial.C (P.eval (-(q0 : ℚ))))
        simp only [Polynomial.natDegree_C] at h1
        omega
      have hXne : (Polynomial.X + Polynomial.C (q0 : ℚ) : Polynomial ℚ) ≠ 0 := by
        rw [← hX]; exact Polynomial.X_sub_C_ne_zero _
      have hXdeg : (Polynomial.X + Polynomial.C (q0 : ℚ) : Polynomial ℚ).natDegree = 1 := by
        rw [← hX]; exact Polynomial.natDegree_X_sub_C _
      have hmul_deg : ((Polynomial.X + Polynomial.C (q0 : ℚ)) * S).natDegree = 1 + S.natDegree := by
        rw [Polynomial.natDegree_mul hXne hS0, hXdeg]
      rw [← hS] at hmul_deg
      omega
  obtain ⟨S, hPS, hSdeg⟩ := hfac
  have hB_eq : B = (a : ℚ) * ∑ l ∈ Finset.range (L + 1), w l * P.eval (Q l : ℚ) / ((q0 : ℚ) + (Q l : ℚ)) := by
    dsimp only [B]
    rw [borderedMat_det_eq_sum_cof]
    dsimp only [M]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [orthPoly_eval, borderedMat_det_eq_sum_cof, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hq0_posQ : (0 : ℚ) < (q0 : ℚ) := by exact_mod_cast hq0
  have ha_posQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
  have hq_add_pos : ∀ l : ℕ, (0 : ℚ) < (q0 : ℚ) + (Q l : ℚ) := by
    intro l
    have hnn : (0 : ℚ) ≤ (Q l : ℚ) := Nat.cast_nonneg _
    linarith only [hq0_posQ, hnn]
  have hstieltjes_id :
      (a : ℚ) * ∑ l ∈ Finset.range (L + 1), w l * (P.eval (Q l : ℚ)) ^ 2 / ((q0 : ℚ) + (Q l : ℚ)) =
        P.eval (-(q0 : ℚ)) * B := by
    rw [hB_eq]
    have hsplit : ∀ l ∈ Finset.range (L + 1),
        w l * (P.eval (Q l : ℚ)) ^ 2 / ((q0 : ℚ) + (Q l : ℚ)) =
          w l * S.eval (Q l : ℚ) * P.eval (Q l : ℚ) +
            P.eval (-(q0 : ℚ)) * (w l * P.eval (Q l : ℚ) / ((q0 : ℚ) + (Q l : ℚ))) := by
      intro l _
      have hqne : (q0 : ℚ) + (Q l : ℚ) ≠ 0 := ne_of_gt (hq_add_pos l)
      have hev := congrArg (Polynomial.eval (Q l : ℚ)) hPS
      simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_X] at hev
      have hPval : P.eval (Q l : ℚ) = ((Q l : ℚ) + (q0 : ℚ)) * S.eval (Q l : ℚ) + P.eval (-(q0 : ℚ)) := by
        linarith only [hev]
      rw [sq]
      calc w l * (P.eval (Q l : ℚ) * P.eval (Q l : ℚ)) / ((q0 : ℚ) + (Q l : ℚ))
          = w l * ((((Q l : ℚ) + (q0 : ℚ)) * S.eval (Q l : ℚ) + P.eval (-(q0 : ℚ))) * P.eval (Q l : ℚ)) /
              ((q0 : ℚ) + (Q l : ℚ)) := by rw [← hPval]
        _ = w l * S.eval (Q l : ℚ) * P.eval (Q l : ℚ) +
              P.eval (-(q0 : ℚ)) * (w l * P.eval (Q l : ℚ) / ((q0 : ℚ) + (Q l : ℚ))) := by
            field_simp; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum,
      orthPoly_ortho_poly Q w L k S hSdeg, zero_add]
    ring
  have hposDef_k : (((hankelMat m k)).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v (((hankelMat m k)).mulVec v)) := hankelMat_posDef Q w L k (by omega) hQ hw
  have hposDef_r : (((hankelMat m r)).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v (((hankelMat m r)).mulVec v)) := hankelMat_posDef Q w L r hrL hQ hw
  have hdet_k_pos : 0 < (hankelMat m k).det := (posDef_det_pos_and_hadamard k _ hposDef_k).1
  have hdet_r_pos : 0 < (hankelMat m r).det := (posDef_det_pos_and_hadamard r _ hposDef_r).1
  have hnorm_sq : ∑ l ∈ Finset.range (L + 1), w l * (P.eval (Q l : ℚ)) ^ 2 =
      (hankelMat m k).det * (hankelMat m r).det := by
    have h := orthPoly_norm_sq Q w L k
    dsimp only [P, m]
    rw [← hr_eq]
    exact h
  have hex_pos_ge1 : ∃ l ∈ Finset.range (L + 1), 1 ≤ l ∧ P.eval (Q l : ℚ) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hortho0 := orthPoly_ortho_pow Q w L k 0 hk1
    simp only [pow_zero, mul_one] at hortho0
    have hsum_single : ∑ l ∈ Finset.range (L + 1), w l * P.eval (Q l : ℚ) = w 0 * P.eval (Q 0 : ℚ) := by
      rw [Finset.sum_eq_single 0]
      · intro l hl hl0
        rw [hall l hl (by omega), mul_zero]
      · intro h0; rw [Finset.mem_range] at h0; omega
    have hP0_zero : P.eval (Q 0 : ℚ) = 0 := by
      rw [hsum_single] at hortho0
      rcases mul_eq_zero.mp hortho0 with hw0 | hP0
      · exact absurd hw0 (ne_of_gt (hw 0 (by omega)))
      · exact hP0
    have hnorm0 : ∑ l ∈ Finset.range (L + 1), w l * (P.eval (Q l : ℚ)) ^ 2 = 0 := by
      apply Finset.sum_eq_zero
      intro l hl
      by_cases hl0 : l = 0
      · subst hl0; rw [hP0_zero]; ring
      · rw [hall l hl (by omega)]; ring
    have hprod_pos : 0 < (hankelMat m k).det * (hankelMat m r).det := mul_pos hdet_k_pos hdet_r_pos
    linarith only [hnorm_sq, hnorm0, hprod_pos]
  have hint_pos : 0 < ∑ l ∈ Finset.range (L + 1), w l * (P.eval (Q l : ℚ)) ^ 2 / ((q0 : ℚ) + (Q l : ℚ)) := by
    rcases hex_pos_ge1 with ⟨l0, hl0, _, hne0⟩
    have hnn : ∀ l ∈ Finset.range (L + 1),
        0 ≤ w l * (P.eval (Q l : ℚ)) ^ 2 / ((q0 : ℚ) + (Q l : ℚ)) := by
      intro l hl
      rw [Finset.mem_range] at hl
      exact div_nonneg (mul_nonneg (le_of_lt (hw l (by omega))) (sq_nonneg _)) (le_of_lt (hq_add_pos l))
    have hpos0 : 0 < w l0 * (P.eval (Q l0 : ℚ)) ^ 2 / ((q0 : ℚ) + (Q l0 : ℚ)) := by
      rw [Finset.mem_range] at hl0
      exact div_pos (mul_pos (hw l0 (by omega)) (sq_pos_of_ne_zero hne0)) (hq_add_pos l0)
    exact lt_of_lt_of_le hpos0 (Finset.single_le_sum hnn hl0)
  have hint_lt : ∑ l ∈ Finset.range (L + 1), w l * (P.eval (Q l : ℚ)) ^ 2 / ((q0 : ℚ) + (Q l : ℚ)) <
      (1 / (q0 : ℚ)) * ∑ l ∈ Finset.range (L + 1), w l * (P.eval (Q l : ℚ)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro l hl
      rw [Finset.mem_range] at hl
      have hnum_nn : 0 ≤ w l * (P.eval (Q l : ℚ)) ^ 2 :=
        mul_nonneg (le_of_lt (hw l (by omega))) (sq_nonneg _)
      have hden_le : (q0 : ℚ) ≤ (q0 : ℚ) + (Q l : ℚ) := by
        have : (0 : ℚ) ≤ (Q l : ℚ) := Nat.cast_nonneg _
        linarith only [this]
      have hdiv : w l * (P.eval (Q l : ℚ)) ^ 2 / ((q0 : ℚ) + (Q l : ℚ)) ≤
          w l * (P.eval (Q l : ℚ)) ^ 2 / (q0 : ℚ) :=
        div_le_div_of_nonneg_left hnum_nn hq0_posQ hden_le
      linarith only [hdiv, show (1 / (q0 : ℚ)) * (w l * (P.eval (Q l : ℚ)) ^ 2) =
        w l * (P.eval (Q l : ℚ)) ^ 2 / (q0 : ℚ) by ring]
    · rcases hex_pos_ge1 with ⟨l0, hl0, hl0_ge1, hne0⟩
      refine ⟨l0, hl0, ?_⟩
      rw [Finset.mem_range] at hl0
      have hnum_pos : 0 < w l0 * (P.eval (Q l0 : ℚ)) ^ 2 :=
        mul_pos (hw l0 (by omega)) (sq_pos_of_ne_zero hne0)
      have hQl0_pos : (0 : ℚ) < (Q l0 : ℚ) := by
        have : Q 0 < Q l0 := hQ 0 l0 (by omega) (by omega)
        rw [hQ0] at this
        exact_mod_cast this
      have hden_lt : (q0 : ℚ) < (q0 : ℚ) + (Q l0 : ℚ) := by linarith only [hQl0_pos]
      have hdiv : w l0 * (P.eval (Q l0 : ℚ)) ^ 2 / ((q0 : ℚ) + (Q l0 : ℚ)) <
          w l0 * (P.eval (Q l0 : ℚ)) ^ 2 / (q0 : ℚ) :=
        div_lt_div_of_pos_left hnum_pos hq0_posQ hden_lt
      linarith only [hdiv, show (1 / (q0 : ℚ)) * (w l0 * (P.eval (Q l0 : ℚ)) ^ 2) =
        w l0 * (P.eval (Q l0 : ℚ)) ^ 2 / (q0 : ℚ) by ring]
  have hPneg_ge : (q0 : ℚ) ^ k * (hankelMat m k).det ≤ (-1 : ℚ) ^ k * P.eval (-(q0 : ℚ)) := by
    rw [orthPoly_eval_neg_eq_det]
    have hsmul_posDef : (((q0 : ℚ) • hankelMat m k).IsSymm ∧
        ∀ v, v ≠ 0 → 0 < dotProduct v (((q0 : ℚ) • hankelMat m k).mulVec v)) := by
      refine ⟨?_, ?_⟩
      · exact Matrix.IsSymm.smul hposDef_k.1 (q0 : ℚ)
      · intro v hv
        have heq : dotProduct v (((q0 : ℚ) • hankelMat m k).mulVec v) =
            (q0 : ℚ) * dotProduct v ((hankelMat m k).mulVec v) := by
          rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        rw [heq]
        exact mul_pos hq0_posQ (hposDef_k.2 v hv)
    have hshift_psd : (((hankelMatShift m k)).IsSymm ∧ ∀ v, 0 ≤ dotProduct v (((hankelMatShift m k)).mulVec v)) := hankelMatShift_posSemidef Q w L k hw
    have hdet_ge := posDef_det_add_posSemidef_ge k _ _ hsmul_posDef hshift_psd
    rw [Matrix.det_smul, Fintype.card_fin] at hdet_ge
    exact hdet_ge
  have hPneg_pos : 0 < (-1 : ℚ) ^ k * P.eval (-(q0 : ℚ)) :=
    lt_of_lt_of_le (mul_pos (pow_pos hq0_posQ k) hdet_k_pos) hPneg_ge
  have hsignB_eq : ((-1 : ℚ) ^ k * P.eval (-(q0 : ℚ))) * ((-1 : ℚ) ^ k * B) =
      (a : ℚ) * ∑ l ∈ Finset.range (L + 1), w l * (P.eval (Q l : ℚ)) ^ 2 / ((q0 : ℚ) + (Q l : ℚ)) := by
    have hsq : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
      rw [← pow_add, show k + k = 2 * k by omega, pow_mul]; norm_num
    rw [hstieltjes_id]
    linear_combination P.eval (-(q0 : ℚ)) * B * hsq
  have hsignB_pos : 0 < (-1 : ℚ) ^ k * B :=
    pos_of_mul_pos_right (by rw [hsignB_eq]; exact mul_pos ha_posQ hint_pos) (le_of_lt hPneg_pos)
  have hsignB_ge1 : (1 : ℚ) ≤ (-1 : ℚ) ^ k * B := by
    rcases hB_int with ⟨zB, hzB⟩
    have hz_eq : (-1 : ℚ) ^ k * B = (((-1 : ℤ) ^ k * zB : ℤ) : ℚ) := by
      rw [hzB]; push_cast; ring
    have hz_pos : (0 : ℤ) < (-1 : ℤ) ^ k * zB := by
      have : (0 : ℚ) < (((-1 : ℤ) ^ k * zB : ℤ) : ℚ) := by linarith only [hsignB_pos, hz_eq]
      exact_mod_cast this
    have hz_ge1 : (1 : ℤ) ≤ (-1 : ℤ) ^ k * zB := by omega
    rw [hz_eq]
    exact_mod_cast hz_ge1
  have h1 : (q0 : ℚ) ^ k * (hankelMat m k).det ≤
      (a : ℚ) * ∑ l ∈ Finset.range (L + 1), w l * (P.eval (Q l : ℚ)) ^ 2 / ((q0 : ℚ) + (Q l : ℚ)) := by
    rw [← hsignB_eq]
    calc (q0 : ℚ) ^ k * (hankelMat m k).det
        ≤ (-1 : ℚ) ^ k * P.eval (-(q0 : ℚ)) := hPneg_ge
      _ = ((-1 : ℚ) ^ k * P.eval (-(q0 : ℚ))) * 1 := by ring
      _ ≤ ((-1 : ℚ) ^ k * P.eval (-(q0 : ℚ))) * ((-1 : ℚ) ^ k * B) :=
          mul_le_mul_of_nonneg_left hsignB_ge1 (le_of_lt hPneg_pos)
  have h2 : (a : ℚ) * ∑ l ∈ Finset.range (L + 1), w l * (P.eval (Q l : ℚ)) ^ 2 / ((q0 : ℚ) + (Q l : ℚ)) <
      (a : ℚ) * ((1 / (q0 : ℚ)) * ((hankelMat m k).det * (hankelMat m r).det)) := by
    rw [← hnorm_sq]
    exact mul_lt_mul_of_pos_left hint_lt ha_posQ
  have h3 : (q0 : ℚ) ^ k * (hankelMat m k).det <
      (a : ℚ) * ((1 / (q0 : ℚ)) * ((hankelMat m k).det * (hankelMat m r).det)) :=
    lt_of_le_of_lt h1 h2
  have h4 := mul_lt_mul_of_pos_left h3 hq0_posQ
  have hlhs : (q0 : ℚ) * ((q0 : ℚ) ^ k * (hankelMat m k).det) =
      (hankelMat m k).det * (q0 : ℚ) ^ r := by
    rw [← hr_eq, pow_succ]; ring
  have hrhs : (q0 : ℚ) * ((a : ℚ) * ((1 / (q0 : ℚ)) * ((hankelMat m k).det * (hankelMat m r).det))) =
      (hankelMat m k).det * ((a : ℚ) * (hankelMat m r).det) := by
    have hq0ne : (q0 : ℚ) ≠ 0 := ne_of_gt hq0_posQ
    field_simp
  rw [hlhs, hrhs] at h4
  exact lt_of_mul_lt_mul_left h4 (le_of_lt hdet_k_pos)



lemma hankelDet_le_pow_D (Q : ℕ → ℕ) (L r D : ℕ)
    (hr2 : 2 ≤ r) (hD : 1 ≤ D) (hL : 2 * r - 2 ≤ L) (hQ0 : Q 0 = 0)
    (hQ : ∀ i j, i < j → j ≤ L → Q i < Q j)
    (hQ_jump : ∀ i, i < 2 * r - 3 → Q (i + 1) - Q i ≤ D) :
    let lagrangeDen : (ℕ → ℕ) → ℕ → ℕ → ℚ := fun Q j k =>
      ∏ i ∈ (Finset.range (j + 1)).erase k, ((Q i : ℚ) - (Q k : ℚ))
    let stieltjesWeight : (ℕ → ℕ) → ℕ → ℕ → ℚ := fun Q L k =>
      ∑ j ∈ Finset.Icc k L, ((-1 : ℚ) ^ j) / lagrangeDen Q j k
    let stieltjesMoment : (ℕ → ℕ) → (ℕ → ℚ) → ℕ → ℕ → ℚ := fun Q w L n =>
      ∑ k ∈ Finset.range (L + 1), w k * (Q k : ℚ) ^ n
    let hankelMat : (ℕ → ℚ) → (r : ℕ) → Matrix (Fin r) (Fin r) ℚ := fun m _r i j =>
      m (i.1 + j.1)
    (hankelMat (stieltjesMoment Q (stieltjesWeight Q L) L) r).det ≤
      ((2 * r : ℚ) ^ (r * (r + 1) / 2)) * (D : ℚ) ^ (r * (r - 1) / 2) := by
  intro lagrangeDen stieltjesWeight stieltjesMoment hankelMat
  have stieltjes_moment_truncation_eq := stieltjes_weights_pack.2.1
  have stieltjesWeight_pos_and_le := stieltjes_weights_pack.2.2.1
  have hankelMat_quad_form := hankel_posDef_pack.1
  have hankelMat_posDef := hankel_posDef_pack.2.1
  set L' := 2 * r - 2
  set Q' : ℕ → ℕ := fun i => if i ≤ 2 * r - 3 then Q i else Q (2 * r - 3) + 2
  have hQ'_strict : ∀ i j, i < j → j ≤ L' → Q' i < Q' j := by
    intro i j hij hj
    dsimp only [Q']
    by_cases hj' : j ≤ 2 * r - 3
    · have hi' : i ≤ 2 * r - 3 := by omega
      simp only [hi', hj', ↓reduceIte]
      exact hQ i j hij (by omega)
    · have hi' : i ≤ 2 * r - 3 := by omega
      simp only [hi', hj', ↓reduceIte]
      by_cases hi_eq : i = 2 * r - 3
      · subst hi_eq; omega
      · have := hQ i (2 * r - 3) (by omega) (by omega); omega
  have hQ'_last : Q' (L' - 1) + 2 ≤ Q' L' := by
    dsimp only [Q', L']
    have h2 : ¬ (2 * r - 2 ≤ 2 * r - 3) := by omega
    have h3 : 2 * r - 2 - 1 = 2 * r - 3 := by omega
    simp only [h2, h3, ↓reduceIte, le_refl]
  have hH_eq : hankelMat (stieltjesMoment Q (stieltjesWeight Q L) L) r =
      hankelMat (stieltjesMoment Q' (stieltjesWeight Q' L') L') r := by
    ext i j
    simp only [hankelMat, stieltjesMoment]
    apply stieltjes_moment_truncation_eq Q Q' L L' (i.1 + j.1) hQ hQ'_strict (by omega) (by omega)
    intro t ht
    dsimp only [Q']
    have ht' : t ≤ 2 * r - 3 := by omega
    simp [ht']
  rw [hH_eq]
  set w' := stieltjesWeight Q' L'
  set H' := hankelMat (stieltjesMoment Q' w' L') r
  have hw'_props : ∀ k, k ≤ L' →
      0 < w' k ∧ w' k ≤ 1 / (∏ i ∈ Finset.range k, ((Q' k : ℚ) - (Q' i : ℚ))) :=
    fun k hk => stieltjesWeight_pos_and_le Q' L' (by omega) hQ'_strict hQ'_last k hk
  have hH'_posDef : ((H').IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v ((H').mulVec v)) :=
    hankelMat_posDef Q' w' L' r (by omega) hQ'_strict (fun k hk => (hw'_props k hk).1)
  let P : ℕ → Polynomial ℚ := fun k => ∏ i ∈ Finset.range k, (Polynomial.X - Polynomial.C (Q' i : ℚ))
  have hP_monic : ∀ k, (P k).Monic := by
    intro k
    dsimp only [P]
    exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hP_deg : ∀ k, (P k).natDegree = k := by
    intro k
    dsimp only [P]
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hP_coeff_self : ∀ k, (P k).coeff k = 1 := by
    intro k
    have h := (hP_monic k).leadingCoeff
    rw [Polynomial.leadingCoeff, hP_deg k] at h
    exact h
  have hP_coeff_gt : ∀ k j, k < j → (P k).coeff j = 0 := by
    intro k j hkj
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hP_deg k]; exact hkj)
  let Lmat : Matrix (Fin r) (Fin r) ℚ := fun k j => (P k.1).coeff j.1
  have hLmat_tri : Lmatᵀ.BlockTriangular id := by
    intro i j hij
    simp only [Lmat]
    exact hP_coeff_gt j.1 i.1 hij
  have hLmat_det : Lmat.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hLmat_tri]
    apply Finset.prod_eq_one
    intro i _
    simp only [Lmat]
    exact hP_coeff_self i.1
  set M : Matrix (Fin r) (Fin r) ℚ := Lmat * H' * Lmatᵀ
  have hM_det : M.det = H'.det := by
    dsimp only [M]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hLmat_det, one_mul, mul_one]
  have hM_posDef : ((M).IsSymm ∧ ∀ v, v ≠ 0 → 0 < dotProduct v ((M).mulVec v)) := by
    refine ⟨?_, ?_⟩
    · dsimp only [M]
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hH'_posDef.1.eq, Matrix.mul_assoc]
    · intro v hv
      have heq : dotProduct v (M.mulVec v) =
          dotProduct (Lmatᵀ.mulVec v) (H'.mulVec (Lmatᵀ.mulVec v)) := by
        dsimp only [M]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, dotProduct_mulVec,
          ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
      rw [heq]
      apply hH'_posDef.2
      intro h0
      apply hv
      have hunit : IsUnit Lmatᵀ.det := by rw [Matrix.det_transpose, hLmat_det]; exact isUnit_one
      have hinv := Matrix.nonsing_inv_mul Lmatᵀ hunit
      calc v = (1 : Matrix (Fin r) (Fin r) ℚ).mulVec v := (one_mulVec v).symm
        _ = (Lmatᵀ⁻¹ * Lmatᵀ).mulVec v := by rw [hinv]
        _ = Lmatᵀ⁻¹.mulVec (Lmatᵀ.mulVec v) := (mulVec_mulVec v Lmatᵀ⁻¹ Lmatᵀ).symm
        _ = 0 := by rw [h0, mulVec_zero]
  have hhad := (posDef_det_pos_and_hadamard r M hM_posDef).2
  have hQ_bound : Q (2 * r - 3) ≤ (2 * r - 3) * D := by
    have haux : ∀ n, n ≤ 2 * r - 3 → Q n ≤ n * D := by
      intro n
      induction n with
      | zero => intro _; rw [hQ0]; omega
      | succ n ihn =>
        intro hn
        have hprev := ihn (by omega)
        have hstep := hQ_jump n (by omega)
        have hinc : Q n < Q (n + 1) := hQ n (n + 1) (by omega) (by omega)
        have : Q (n + 1) ≤ Q n + D := by omega
        calc Q (n + 1) ≤ Q n + D := this
          _ ≤ n * D + D := Nat.add_le_add_right hprev D
          _ = (n + 1) * D := by ring
    exact haux (2 * r - 3) (le_refl _)
  have hQ'_max : ∀ j, j ≤ L' → Q' j ≤ 2 * r * D := by
    intro j hj
    have hle : Q' j ≤ Q' L' := by
      by_cases hjeq : j = L'
      · rw [hjeq]
      · exact le_of_lt (hQ'_strict j L' (by omega) (le_refl _))
    have hQL' : Q' L' = Q (2 * r - 3) + 2 := by
      dsimp only [Q', L']
      have : ¬ (2 * r - 2 ≤ 2 * r - 3) := by omega
      simp [this]
    have h2D : 2 ≤ 2 * D := by omega
    have hcoef : (2 * r - 3) + 2 ≤ 2 * r := by omega
    have h3 : (2 * r - 3) * D + 2 ≤ 2 * r * D := by
      calc (2 * r - 3) * D + 2
          ≤ (2 * r - 3) * D + 2 * D := by omega
        _ = ((2 * r - 3) + 2) * D := by ring
        _ ≤ (2 * r) * D := Nat.mul_le_mul_right D hcoef
    omega
  have hM_diag_eq : ∀ k : Fin r, M k k =
      ∑ j ∈ Finset.range (L' + 1), w' j * ((P k.1).eval (Q' j : ℚ)) ^ 2 := by
    intro k
    have he1 : M k k = dotProduct (Lmat k) (H'.mulVec (Lmat k)) := by
      dsimp only [M]
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j _
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    rw [he1, hankelMat_quad_form]
    refine Finset.sum_congr rfl ?_
    intro j _
    congr 2
    have hdeg_lt : (P k.1).natDegree < r := by rw [hP_deg k.1]; exact k.2
    rw [Polynomial.eval_eq_sum_range' (n := r) hdeg_lt,
      ← Fin.sum_univ_eq_sum_range (fun i => (P k.1).coeff i * (Q' j : ℚ) ^ i) r]
  have hM_diag_le : ∀ k : Fin r, M k k ≤ (2 * r : ℚ) ^ (k.1 + 1) * (D : ℚ) ^ k.1 := by
    intro k
    rw [hM_diag_eq k]
    have hterm : ∀ j ∈ Finset.range (L' + 1),
        w' j * ((P k.1).eval (Q' j : ℚ)) ^ 2 ≤ ((2 * r : ℚ) * (D : ℚ)) ^ k.1 := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hPev : (P k.1).eval (Q' j : ℚ) = ∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ)) := by
        dsimp only [P]
        rw [Polynomial.eval_prod]
        refine Finset.prod_congr rfl ?_
        intro i _; simp [Polynomial.eval_sub, Polynomial.eval_X]
      rw [hPev]
      by_cases hjk : j < k.1
      · have hzero : ∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_range.mpr hjk) (sub_self _)
        rw [hzero, sq, mul_zero, mul_zero]
        positivity
      · have hkj : k.1 ≤ j := by omega
        have hw_le := (hw'_props j (by omega)).2
        have hprod_k_pos : 0 < ∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ)) := by
          apply Finset.prod_pos
          intro i hi; rw [Finset.mem_range] at hi
          have : Q' i < Q' j := hQ'_strict i j (by omega) (by omega)
          have : (Q' i : ℚ) < (Q' j : ℚ) := by exact_mod_cast this
          linarith only [this]
        have hsplit : ∏ i ∈ Finset.range j, ((Q' j : ℚ) - (Q' i : ℚ)) =
            (∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ))) *
              (∏ i ∈ Finset.Ico k.1 j, ((Q' j : ℚ) - (Q' i : ℚ))) := by
          have hu : Finset.range j = Finset.range k.1 ∪ Finset.Ico k.1 j := by
            ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hd : Disjoint (Finset.range k.1) (Finset.Ico k.1 j) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2; rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
          rw [hu, Finset.prod_union hd]
        have hIco_ge1 : (1 : ℚ) ≤ ∏ i ∈ Finset.Ico k.1 j, ((Q' j : ℚ) - (Q' i : ℚ)) := by
          have hge1 : ∀ i ∈ Finset.Ico k.1 j, (1 : ℚ) ≤ (Q' j : ℚ) - (Q' i : ℚ) := by
            intro i hi; rw [Finset.mem_Ico] at hi
            have : Q' i + 1 ≤ Q' j := by have := hQ'_strict i j hi.2 (by omega); omega
            have : (Q' i : ℚ) + 1 ≤ (Q' j : ℚ) := by exact_mod_cast this
            linarith only [this]
          refine Finset.induction_on (Finset.Ico k.1 j) (by simp) ?_ hge1
          intro a s ha ih hmem
          rw [Finset.prod_insert ha]
          have ha1 : (1 : ℚ) ≤ (Q' j : ℚ) - (Q' a : ℚ) := hmem a (Finset.mem_insert_self a s)
          have hs1 : (1 : ℚ) ≤ ∏ i ∈ s, ((Q' j : ℚ) - (Q' i : ℚ)) :=
            ih (fun i hi => hmem i (Finset.mem_insert_of_mem hi))
          nlinarith only [ha1, hs1]
        have hden_ge : ∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ)) ≤
            ∏ i ∈ Finset.range j, ((Q' j : ℚ) - (Q' i : ℚ)) := by
          rw [hsplit]
          calc ∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ))
              = (∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ))) * 1 := by ring
            _ ≤ (∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ))) *
                (∏ i ∈ Finset.Ico k.1 j, ((Q' j : ℚ) - (Q' i : ℚ))) :=
                mul_le_mul_of_nonneg_left hIco_ge1 (le_of_lt hprod_k_pos)
        have hstep1 : w' j * (∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ))) ^ 2 ≤
            ∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ)) := by
          have h1 := mul_le_mul_of_nonneg_right hw_le (sq_nonneg (∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ))))
          have hinv_le : (1 : ℚ) / (∏ i ∈ Finset.range j, ((Q' j : ℚ) - (Q' i : ℚ))) ≤
              (1 : ℚ) / (∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ))) :=
            div_le_div_of_nonneg_left zero_le_one hprod_k_pos hden_ge
          have h2 : (1 / (∏ i ∈ Finset.range j, ((Q' j : ℚ) - (Q' i : ℚ)))) *
              (∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ))) ^ 2 ≤
              (1 / (∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ)))) *
              (∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ))) ^ 2 :=
            mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
          have h3 : (1 / (∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ)))) *
              (∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ))) ^ 2 =
              ∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ)) := by
            have hne := ne_of_gt hprod_k_pos
            field_simp
          linarith only [h1, h2, h3]
        have hstep2 : ∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ)) ≤
            ((2 * r : ℚ) * (D : ℚ)) ^ k.1 := by
          calc ∏ i ∈ Finset.range k.1, ((Q' j : ℚ) - (Q' i : ℚ))
              ≤ ∏ _i ∈ Finset.range k.1, ((2 * r : ℚ) * (D : ℚ)) := by
                apply Finset.prod_le_prod
                · intro i hi; rw [Finset.mem_range] at hi
                  have : Q' i < Q' j := hQ'_strict i j (by omega) (by omega)
                  have : (Q' i : ℚ) < (Q' j : ℚ) := by exact_mod_cast this
                  linarith only [this]
                · intro i _
                  have hQj_le : (Q' j : ℚ) ≤ (2 * r : ℚ) * (D : ℚ) := by
                    have := hQ'_max j (by omega)
                    exact_mod_cast this
                  have hQi_nn : (0 : ℚ) ≤ (Q' i : ℚ) := Nat.cast_nonneg _
                  linarith only [hQj_le, hQi_nn]
            _ = ((2 * r : ℚ) * (D : ℚ)) ^ k.1 := by rw [Finset.prod_const, Finset.card_range]
        exact le_trans hstep1 hstep2
    calc ∑ j ∈ Finset.range (L' + 1), w' j * ((P k.1).eval (Q' j : ℚ)) ^ 2
        ≤ ∑ _j ∈ Finset.range (L' + 1), ((2 * r : ℚ) * (D : ℚ)) ^ k.1 := Finset.sum_le_sum hterm
      _ = ((L' + 1 : ℕ) : ℚ) * ((2 * r : ℚ) * (D : ℚ)) ^ k.1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * r : ℚ) * ((2 * r : ℚ) * (D : ℚ)) ^ k.1 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : L' + 1 ≤ 2 * r := by omega
          exact_mod_cast this
      _ = (2 * r : ℚ) ^ (k.1 + 1) * (D : ℚ) ^ k.1 := by rw [mul_pow, pow_succ]; ring
  have hM_diag_nn : ∀ k : Fin r, 0 ≤ M k k := by
    intro k
    rw [hM_diag_eq k]
    apply Finset.sum_nonneg
    intro j hj; rw [Finset.mem_range] at hj
    exact mul_nonneg (le_of_lt (hw'_props j (by omega)).1) (sq_nonneg _)
  have hprod_le : ∏ k : Fin r, M k k ≤
      ∏ k : Fin r, ((2 * r : ℚ) ^ (k.1 + 1) * (D : ℚ) ^ k.1) :=
    Finset.prod_le_prod (fun k _ => hM_diag_nn k) (fun k _ => hM_diag_le k)
  have hsum1 : ∑ k : Fin r, (k.1 + 1) = r * (r + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k + 1)]
    have h : 2 * ∑ k ∈ Finset.range r, (k + 1) = r * (r + 1) := by
      clear * -
      induction r with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ]; linarith
    omega
  have hsum2 : ∑ k : Fin r, k.1 = r * (r - 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k)]
    have h : 2 * ∑ k ∈ Finset.range r, k = r * (r - 1) := by
      clear * -
      induction r with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ]
        cases n with
        | zero => simp
        | succ m =>
          have : (m + 1) * (m + 1 - 1) = (m + 1) * m := rfl
          have : (m + 2) * (m + 2 - 1) = (m + 2) * (m + 1) := rfl
          linarith
    omega
  have hprod_eq : ∏ k : Fin r, ((2 * r : ℚ) ^ (k.1 + 1) * (D : ℚ) ^ k.1) =
      ((2 * r : ℚ) ^ (r * (r + 1) / 2)) * (D : ℚ) ^ (r * (r - 1) / 2) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum1, hsum2]
  rw [← hM_det]
  exact le_trans hhad (by rw [← hprod_eq]; exact hprod_le)


-- Module 3c: Bridge from Pierce orbit to Grand Unified Arbitrary-Order-r Stieltjes-Hankel Theorem

open Matrix Finset

lemma pierceIterH_succ_of_pos (a x0 k : ℕ) (hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] x0)) :
    ((fun y => if y = 0 then 0 else a % y)^[k + 1] x0) = a % ((fun y => if y = 0 then 0 else a % y)^[k] x0) := by
  have hne : (fun y => if y = 0 then 0 else a % y)^[k] x0 ≠ 0 := Nat.ne_of_gt hpos
  rw [Function.iterate_succ_apply']
  exact if_neg hne

lemma pierceIterH_lt_of_pos (a x0 k : ℕ) (hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] x0)) :
    ((fun y => if y = 0 then 0 else a % y)^[k + 1] x0) < ((fun y => if y = 0 then 0 else a % y)^[k] x0) := by
  rw [pierceIterH_succ_of_pos a x0 k hpos]
  exact Nat.mod_lt a hpos

lemma pierceIterH_exists_last_pos (a x0 : ℕ) (hx0 : 0 < x0) :
    ∃ L : ℕ, (∀ k, k ≤ L → 0 < ((fun y => if y = 0 then 0 else a % y)^[k] x0)) ∧ ((fun y => if y = 0 then 0 else a % y)^[L + 1] x0) = 0 := by
  -- Strong induction on x0!
  induction x0 using Nat.strong_induction_on with
  | h x ih =>
    by_cases h1 : a % x = 0
    · refine ⟨0, ?_, ?_⟩
      · intro k hk; have : k = 0 := by omega
        subst this; exact hx0
      · rw [pierceIterH_succ_of_pos a x 0 hx0]; exact h1
    · have h1_pos : 0 < a % x := Nat.pos_of_ne_zero h1
      have h1_lt : a % x < x := Nat.mod_lt a hx0
      obtain ⟨L', hpos', hzero'⟩ := ih (a % x) h1_lt h1_pos
      refine ⟨L' + 1, ?_, ?_⟩
      · intro k hk
        cases k with
        | zero => exact hx0
        | succ k' =>
          have hshift : ((fun y => if y = 0 then 0 else a % y)^[k' + 1] x) = ((fun y => if y = 0 then 0 else a % y)^[k'] (a % x)) := by
            rw [Function.iterate_succ_apply]
            simp [Nat.ne_of_gt hx0]
          rw [hshift]
          exact hpos' k' (by omega)
      · have hshift : ((fun y => if y = 0 then 0 else a % y)^[L' + 2] x) = ((fun y => if y = 0 then 0 else a % y)^[L' + 1] (a % x)) := by
          rw [Function.iterate_succ_apply]
          simp [Nat.ne_of_gt hx0]
        rw [hshift]
        exact hzero'

lemma pierce_q_strict_incH (a x0 : ℕ) (hx0 : 0 < x0) (hx1 : 0 < a % x0) :
    a / x0 < a / (a % x0) := by
  have hlt : a % x0 < x0 := Nat.mod_lt a hx0
  have h0 : a = (a / x0) * x0 + a % x0 := by
    have := Nat.div_add_mod a x0; rw [Nat.mul_comm] at this; omega
  have h1 : a = (a / (a % x0)) * (a % x0) + a % (a % x0) := by
    have := Nat.div_add_mod a (a % x0); rw [Nat.mul_comm] at this; omega
  have h2 : a % (a % x0) < a % x0 := Nat.mod_lt a hx1
  by_contra hle
  push Not at hle
  have hmul : (a / (a % x0)) * (a % x0) ≤ (a / x0) * (a % x0) := Nat.mul_le_mul_right _ hle
  have hmul3 : (a / x0) * (a % x0) ≤ (a / x0) * x0 := Nat.mul_le_mul_left _ (le_of_lt hlt)
  omega

lemma pierce_last_jump_ge_two (a x0 : ℕ) (hx0 : 0 < x0) (hq0 : 0 < a / x0)
    (hx2 : a % (a % x0) = 0) :
    a / x0 + 2 ≤ a / (a % x0) := by
  have hlt : a % x0 < x0 := Nat.mod_lt a hx0
  have h0 : a = (a / x0) * x0 + a % x0 := by
    have := Nat.div_add_mod a x0; rw [Nat.mul_comm] at this; omega
  have h1 : a = (a / (a % x0)) * (a % x0) := by
    have := Nat.div_add_mod a (a % x0); rw [Nat.mul_comm] at this; omega
  have hstep : (a / x0) * (a % x0 + 1) ≤ (a / x0) * x0 := Nat.mul_le_mul_left _ (by omega)
  have hgt : (a / x0 + 1) * (a % x0) < (a / (a % x0)) * (a % x0) := by
    have hmul : (a / x0) * (a % x0 + 1) = (a / x0) * (a % x0) + a / x0 := by ring
    have hmul2 : (a / x0 + 1) * (a % x0) = (a / x0) * (a % x0) + a % x0 := by ring
    omega
  by_contra hle
  push Not at hle
  have : (a / (a % x0)) * (a % x0) ≤ (a / x0 + 1) * (a % x0) := Nat.mul_le_mul_right _ (by omega)
  omega

lemma pierce_alternating_series_eval (a x0 L : ℕ)
    (hq0 : 0 < a / x0)
    (hpos : ∀ k, k ≤ L → 0 < ((fun y => if y = 0 then 0 else a % y)^[k] x0))
    (hzero : ((fun y => if y = 0 then 0 else a % y)^[L + 1] x0) = 0) :
    (((fun y => if y = 0 then 0 else a % y)^[0] x0) : ℚ) =
      (a : ℚ) * ∑ j ∈ Finset.range (L + 1),
        ((-1 : ℚ) ^ j) / (∏ i ∈ Finset.range (j + 1), ((a / ((fun y => if y = 0 then 0 else a % y)^[i] x0) : ℕ) : ℚ)) := by
  induction L generalizing x0 with
  | zero =>
    have hx0 : 0 < x0 := hpos 0 (le_refl _)
    have hs0 : ((fun y => if y = 0 then 0 else a % y)^[1] x0) = a % x0 := pierceIterH_succ_of_pos a x0 0 hx0
    have h1 : a % x0 = 0 := by rw [← hs0]; exact hzero
    have ha_eq : a = (a / x0) * x0 := by
      have := Nat.div_add_mod a x0; rw [Nat.mul_comm] at this; omega
    have hq0_ne : ((a / x0 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq0)
    have haQ : (a : ℚ) = ((a / x0 : ℕ) : ℚ) * (x0 : ℚ) := by exact_mod_cast ha_eq
    simp only [Function.iterate_zero, id_eq, show (0 : ℕ) + 1 = 1 from rfl,
      Finset.sum_range_one, pow_zero, Finset.prod_range_one]
    rw [haQ]
    field_simp
  | succ L ih =>
    have hx0 : 0 < x0 := hpos 0 (by omega)
    have hs0 : ((fun y => if y = 0 then 0 else a % y)^[1] x0) = a % x0 := pierceIterH_succ_of_pos a x0 0 hx0
    have hx1_pos : 0 < a % x0 := by rw [← hs0]; exact hpos 1 (by omega)
    have hshift : ∀ k, ((fun y => if y = 0 then 0 else a % y)^[k + 1] x0) = ((fun y => if y = 0 then 0 else a % y)^[k] (a % x0)) := by
      intro k
      rw [Function.iterate_succ_apply]
      simp [Nat.ne_of_gt hx0]
    have hq1_pos : 0 < a / (a % x0) := lt_trans hq0 (pierce_q_strict_incH a x0 hx0 hx1_pos)
    have hih := ih (a % x0) hq1_pos
      (fun k hk => by rw [← hshift k]; exact hpos (k + 1) (by omega))
      (by rw [← hshift (L + 1)]; exact hzero)
    have hdiv : (a : ℚ) = ((a / x0 : ℕ) : ℚ) * (x0 : ℚ) + ((a % x0 : ℕ) : ℚ) := by
      have := Nat.div_add_mod a x0; rw [Nat.mul_comm] at this
      exact_mod_cast this.symm
    have hq0_ne : ((a / x0 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq0)
    have hsum_split :
        ∑ j ∈ Finset.range (L + 2),
          ((-1 : ℚ) ^ j) / (∏ i ∈ Finset.range (j + 1), ((a / ((fun y => if y = 0 then 0 else a % y)^[i] x0) : ℕ) : ℚ)) =
        (1 / ((a / x0 : ℕ) : ℚ)) *
          (1 - ∑ j ∈ Finset.range (L + 1),
            ((-1 : ℚ) ^ j) / (∏ i ∈ Finset.range (j + 1), ((a / ((fun y => if y = 0 then 0 else a % y)^[i] (a % x0)) : ℕ) : ℚ))) := by
      rw [Finset.sum_range_succ']
      have hhead : ((-1 : ℚ) ^ 0) / (∏ i ∈ Finset.range 1, ((a / ((fun y => if y = 0 then 0 else a % y)^[i] x0) : ℕ) : ℚ)) =
          1 / ((a / x0 : ℕ) : ℚ) := by
        simp
      have htail :
          ∑ j ∈ Finset.range (L + 1),
            ((-1 : ℚ) ^ (j + 1)) / (∏ i ∈ Finset.range (j + 1 + 1), ((a / ((fun y => if y = 0 then 0 else a % y)^[i] x0) : ℕ) : ℚ)) =
          -(1 / ((a / x0 : ℕ) : ℚ)) *
            ∑ j ∈ Finset.range (L + 1),
              ((-1 : ℚ) ^ j) / (∏ i ∈ Finset.range (j + 1), ((a / ((fun y => if y = 0 then 0 else a % y)^[i] (a % x0)) : ℕ) : ℚ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [Finset.prod_range_succ']
        have h0_eq : ((fun y => if y = 0 then 0 else a % y)^[0] x0) = x0 := rfl
        have hprod_eq : ∏ i ∈ Finset.range (j + 1), ((a / ((fun y => if y = 0 then 0 else a % y)^[i + 1] x0) : ℕ) : ℚ) =
            ∏ i ∈ Finset.range (j + 1), ((a / ((fun y => if y = 0 then 0 else a % y)^[i] (a % x0)) : ℕ) : ℚ) := by
          refine Finset.prod_congr rfl ?_
          intro i _; exact congrArg (fun t => ((a / t : ℕ) : ℚ)) (hshift i)
        rw [h0_eq, hprod_eq, pow_succ]
        ring
      rw [hhead, htail]; ring
    have hx0_eq : (((fun y => if y = 0 then 0 else a % y)^[0] x0) : ℚ) = (x0 : ℚ) := rfl
    have hih' : ((a % x0 : ℕ) : ℚ) =
        (a : ℚ) * ∑ j ∈ Finset.range (L + 1),
          ((-1 : ℚ) ^ j) / (∏ i ∈ Finset.range (j + 1), ((a / ((fun y => if y = 0 then 0 else a % y)^[i] (a % x0)) : ℕ) : ℚ)) := hih
    rw [hx0_eq, hsum_split]
    have hmul : (a : ℚ) * ((1 / ((a / x0 : ℕ) : ℚ)) *
        (1 - ∑ j ∈ Finset.range (L + 1),
          ((-1 : ℚ) ^ j) / (∏ i ∈ Finset.range (j + 1), ((a / ((fun y => if y = 0 then 0 else a % y)^[i] (a % x0)) : ℕ) : ℚ)))) =
        ((a : ℚ) - ((a % x0 : ℕ) : ℚ)) / ((a / x0 : ℕ) : ℚ) := by
      rw [hih']; field_simp
    rw [hmul, hdiv]
    field_simp
    ring

lemma pierce_orbit_hankel_q_pow_lt (a x0 r D : ℕ)
    (hr2 : 2 ≤ r) (hD : 1 ≤ D) (hq0 : 0 < a / x0)
    (hx_pos : ∀ k, k ≤ 2 * r - 2 → 0 < ((fun y => if y = 0 then 0 else a % y)^[k] x0))
    (hd_le : ∀ k, k < 2 * r - 3 → a / ((fun y => if y = 0 then 0 else a % y)^[k + 1] x0) - a / ((fun y => if y = 0 then 0 else a % y)^[k] x0) ≤ D) :
    (a / x0) ^ r < (2 * r) ^ (r * (r + 1) / 2) * D ^ (r * (r - 1) / 2) * a := by
  have hx0 : 0 < x0 := hx_pos 0 (by omega)
  have ha : 0 < a := by
    have := Nat.div_add_mod a x0; rw [Nat.mul_comm] at this
    have : 0 < (a / x0) * x0 := Nat.mul_pos hq0 hx0
    omega
  obtain ⟨L, hL_pos, hL_zero⟩ := pierceIterH_exists_last_pos a x0 hx0
  have hL_ge : 2 * r - 2 ≤ L := by
    by_contra hlt
    push Not at hlt
    have h1 : 0 < ((fun y => if y = 0 then 0 else a % y)^[L + 1] x0) := hx_pos (L + 1) (by omega)
    omega
  have hL1 : 1 ≤ L := by omega
  set q : ℕ → ℕ := fun k => a / ((fun y => if y = 0 then 0 else a % y)^[k] x0)
  set Q : ℕ → ℕ := fun k => q k - q 0
  have hq_strict : ∀ i j, i < j → j ≤ L → q i < q j := by
    intro i j hij hj
    have hstep : ∀ k, k < L → q k < q (k + 1) := by
      intro k hk
      dsimp only [q]
      have hxk : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] x0) := hL_pos k (by omega)
      have hxk1 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + 1] x0) := hL_pos (k + 1) (by omega)
      rw [pierceIterH_succ_of_pos a x0 k hxk] at hxk1 ⊢
      exact pierce_q_strict_incH a (((fun y => if y = 0 then 0 else a % y)^[k] x0)) hxk hxk1
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases heq : i = j
      · subst heq; exact hstep i (by omega)
      · exact lt_trans (ih (by omega) (by omega)) (hstep j (by omega))
  have hQ0 : Q 0 = 0 := Nat.sub_self _
  have hQ_strict : ∀ i j, i < j → j ≤ L → Q i < Q j := by
    intro i j hij hj
    have h0i : q 0 ≤ q i := by
      by_cases hi0 : i = 0
      · subst hi0; exact le_refl _
      · exact le_of_lt (hq_strict 0 i (by omega) (by omega))
    have hij' : q i < q j := hq_strict i j hij hj
    dsimp only [Q]; omega
  have hQ_last : Q (L - 1) + 2 ≤ Q L := by
    have hxLm1 : 0 < ((fun y => if y = 0 then 0 else a % y)^[L - 1] x0) := hL_pos (L - 1) (by omega)
    have hxL : 0 < ((fun y => if y = 0 then 0 else a % y)^[L] x0) := hL_pos L (le_refl _)
    have hs1 : ((fun y => if y = 0 then 0 else a % y)^[L] x0) = a % ((fun y => if y = 0 then 0 else a % y)^[L - 1] x0) := by
      have := pierceIterH_succ_of_pos a x0 (L - 1) hxLm1
      rw [show L - 1 + 1 = L by omega] at this
      exact this
    have hs2 : a % (a % ((fun y => if y = 0 then 0 else a % y)^[L - 1] x0)) = 0 := by
      rw [← hs1, ← pierceIterH_succ_of_pos a x0 L hxL]; exact hL_zero
    have hqLm1_pos : 0 < q (L - 1) := by
      by_cases h0 : L - 1 = 0
      · dsimp only [q]; rw [h0]; exact hq0
      · exact lt_trans hq0 (hq_strict 0 (L - 1) (by omega) (by omega))
    have hlast2 : q (L - 1) + 2 ≤ q L := by
      dsimp only [q]; rw [hs1]
      exact pierce_last_jump_ge_two a (((fun y => if y = 0 then 0 else a % y)^[L - 1] x0)) hxLm1 hqLm1_pos hs2
    have h0Lm1 : q 0 ≤ q (L - 1) := by
      by_cases h0 : L - 1 = 0
      · rw [h0]
      · exact le_of_lt (hq_strict 0 (L - 1) (by omega) (by omega))
    dsimp only [Q]; omega
  have hQ_jump : ∀ i, i < 2 * r - 3 → Q (i + 1) - Q i ≤ D := by
    intro i hi
    have h0i : q 0 ≤ q i := by
      by_cases hi0 : i = 0
      · rw [hi0]
      · exact le_of_lt (hq_strict 0 i (by omega) (by omega))
    have hle := hd_le i hi
    dsimp only [Q, q] at h0i ⊢
    omega
  let lagrangeDen : (ℕ → ℕ) → ℕ → ℕ → ℚ := fun Q j k =>
    ∏ i ∈ (Finset.range (j + 1)).erase k, ((Q i : ℚ) - (Q k : ℚ))
  let stieltjesWeight : (ℕ → ℕ) → ℕ → ℕ → ℚ := fun Q L k =>
    ∑ j ∈ Finset.Icc k L, ((-1 : ℚ) ^ j) / lagrangeDen Q j k
  let stieltjesMoment : (ℕ → ℕ) → (ℕ → ℚ) → ℕ → ℕ → ℚ := fun Q w L n =>
    ∑ k ∈ Finset.range (L + 1), w k * (Q k : ℚ) ^ n
  have stieltjes_moment_int := stieltjes_weights_pack.1
  have stieltjesWeight_pos_and_le := stieltjes_weights_pack.2.2.1
  have stieltjes_sum_div_eq := stieltjes_weights_pack.2.2.2
  set w := stieltjesWeight Q L
  have hw_pos : ∀ k, k ≤ L → 0 < w k :=
    fun k hk => (stieltjesWeight_pos_and_le Q L hL1 hQ_strict hQ_last k hk).1
  have hm_int : ∀ n, ∃ z : ℤ, stieltjesMoment Q w L n = (z : ℚ) :=
    fun n => stieltjes_moment_int Q L n hQ_strict
  have hM0_eq : (a : ℚ) * ∑ l ∈ Finset.range (L + 1), w l / ((q 0 : ℚ) + (Q l : ℚ)) = (x0 : ℚ) := by
    have hsum := stieltjes_sum_div_eq Q L hQ_strict (q 0 : ℚ) (by intro i _; positivity)
    rw [hsum]
    have hq_add : ∀ i, i ≤ L → ((q 0 : ℚ) + (Q i : ℚ)) = ((q i : ℕ) : ℚ) := by
      intro i hi
      have h0i : q 0 ≤ q i := by
        by_cases hi0 : i = 0
        · rw [hi0]
        · exact le_of_lt (hq_strict 0 i (by omega) hi)
      have : q 0 + Q i = q i := by dsimp only [Q]; omega
      exact_mod_cast this
    have hprod_eq : ∀ j ∈ Finset.range (L + 1),
        ((-1 : ℚ) ^ j) / (∏ i ∈ Finset.range (j + 1), ((q 0 : ℚ) + (Q i : ℚ))) =
        ((-1 : ℚ) ^ j) / (∏ i ∈ Finset.range (j + 1), ((a / ((fun y => if y = 0 then 0 else a % y)^[i] x0) : ℕ) : ℚ)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      congr 1
      refine Finset.prod_congr rfl ?_
      intro i hi; rw [Finset.mem_range] at hi
      exact hq_add i (by omega)
    rw [Finset.sum_congr rfl hprod_eq]
    exact (pierce_alternating_series_eval a x0 L hq0 hL_pos hL_zero).symm
  have hM_int : ∀ n, ∃ z : ℤ,
      (a : ℚ) * ∑ l ∈ Finset.range (L + 1), w l * (Q l : ℚ) ^ n / ((q 0 : ℚ) + (Q l : ℚ)) = (z : ℚ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨(x0 : ℤ), ?_⟩
      simpa using hM0_eq
    | succ n ih =>
      obtain ⟨zM, hzM⟩ := ih
      obtain ⟨zm, hzm⟩ := hm_int n
      refine ⟨(a : ℤ) * zm - (q 0 : ℤ) * zM, ?_⟩
      have hrec :
          (a : ℚ) * ∑ l ∈ Finset.range (L + 1), w l * (Q l : ℚ) ^ (n + 1) / ((q 0 : ℚ) + (Q l : ℚ)) =
          (a : ℚ) * stieltjesMoment Q w L n -
            (q 0 : ℚ) * ((a : ℚ) * ∑ l ∈ Finset.range (L + 1), w l * (Q l : ℚ) ^ n / ((q 0 : ℚ) + (Q l : ℚ))) := by
        dsimp only [stieltjesMoment]
        have hstep : ∀ l ∈ Finset.range (L + 1),
            w l * (Q l : ℚ) ^ (n + 1) / ((q 0 : ℚ) + (Q l : ℚ)) =
              w l * (Q l : ℚ) ^ n - (q 0 : ℚ) * (w l * (Q l : ℚ) ^ n / ((q 0 : ℚ) + (Q l : ℚ))) := by
          intro l _
          have hpos : (0 : ℚ) < (q 0 : ℚ) + (Q l : ℚ) := by positivity
          have hne : (q 0 : ℚ) + (Q l : ℚ) ≠ 0 := ne_of_gt hpos
          rw [pow_succ]; field_simp; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      rw [hrec, hzm, hzM]
      push_cast; ring
  have hlt := stieltjes_hankel_q_pow_lt Q w L r a (q 0) hr2 (by omega) ha hq0 hQ0 hQ_strict hw_pos
    (fun n _ => hM_int n) (fun n _ => hm_int n)
  have hdet_le := hankelDet_le_pow_D Q L r D hr2 hD hL_ge hQ0 hQ_strict hQ_jump
  have hfinalQ : ((q 0 : ℚ) ^ r) <
      (a : ℚ) * (((2 * r : ℚ) ^ (r * (r + 1) / 2)) * (D : ℚ) ^ (r * (r - 1) / 2)) :=
    lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hdet_le (by positivity))
  have hcast : (((a / x0) ^ r : ℕ) : ℚ) <
      (((2 * r) ^ (r * (r + 1) / 2) * D ^ (r * (r - 1) / 2) * a : ℕ) : ℚ) := by
    have hq0_eq : q 0 = a / x0 := rfl
    rw [hq0_eq] at hfinalQ
    push_cast
    linarith only [hfinalQ]
  exact_mod_cast hcast




lemma pierceIter4_antitone (a b : ℕ) :
    ∀ i j : ℕ, i ≤ j → ((fun y => if y = 0 then 0 else a % y)^[j] b) ≤ ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
  intro i j hij
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact le_rfl
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; exact le_rfl
    · have hstep : ((fun y => if y = 0 then 0 else a % y)^[j + 1] b) ≤ ((fun y => if y = 0 then 0 else a % y)^[j] b) := by
        rw [Function.iterate_succ_apply']
        set x := (fun y => if y = 0 then 0 else a % y)^[j] b
        by_cases hx : x = 0
        · simp [hx]
        · simp only [hx, ↓reduceIte]
          exact le_of_lt (Nat.mod_lt a (Nat.pos_of_ne_zero hx))
      exact le_trans hstep (ih (by omega))

lemma pierceIter4_succ_of_pos (a b k : ℕ) (hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) = a % ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
  rw [Function.iterate_succ_apply']
  have hne : (fun y => if y = 0 then 0 else a % y)^[k] b ≠ 0 := by omega
  exact if_neg hne

lemma pierceIter4_add (a b k j : ℕ) :
    ((fun y => if y = 0 then 0 else a % y)^[k + j] b) = ((fun y => if y = 0 then 0 else a % y)^[j] (((fun y => if y = 0 then 0 else a % y)^[k] b))) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

lemma pierceIter4_strict_dec_of_pos (a b i j : ℕ) (hij : i < j) (hj : 0 < ((fun y => if y = 0 then 0 else a % y)^[j] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[j] b) < ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
  have hi1 : ((fun y => if y = 0 then 0 else a % y)^[j] b) ≤ ((fun y => if y = 0 then 0 else a % y)^[i + 1] b) :=
    pierceIter4_antitone a b (i + 1) j (by omega)
  have hi_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[i] b) := lt_of_lt_of_le hj (pierceIter4_antitone a b i j (by omega))
  have hstep : ((fun y => if y = 0 then 0 else a % y)^[i + 1] b) < ((fun y => if y = 0 then 0 else a % y)^[i] b) := by
    rw [pierceIter4_succ_of_pos a b i hi_pos]
    exact Nat.mod_lt a hi_pos
  exact lt_of_le_of_lt hi1 hstep

lemma pierce4_q_strict_inc_step (a x : ℕ) (hx : 0 < x) (hr : 0 < a % x) :
    a / x < a / (a % x) := by
  have hlt : a % x < x := Nat.mod_lt a hx
  have h0 : x * (a / x) + a % x = a := Nat.div_add_mod a x
  have h1 : (a % x) * (a / (a % x)) + a % (a % x) = a := Nat.div_add_mod a (a % x)
  have h2 : a % (a % x) < a % x := Nat.mod_lt a hr
  by_cases hq0 : a / x = 0
  · have ha_eq : a % x = a := by rw [hq0, mul_zero, zero_add] at h0; exact h0
    rw [hq0, ha_eq, Nat.div_self (by rw [← ha_eq]; exact hr)]
    omega
  · by_contra hle
    have hq : a / (a % x) ≤ a / x := by omega
    have hq_pos : 1 ≤ a / x := Nat.pos_of_ne_zero hq0
    have hm1 : (a % x) * (a / (a % x)) ≤ (a % x) * (a / x) := Nat.mul_le_mul_left _ hq
    have hm2 : (a % x) * (a / x) + (a / x) ≤ x * (a / x) := by
      have := Nat.mul_le_mul_right (a / x) (show a % x + 1 ≤ x by omega)
      linarith only [this]
    linarith only [h0, h1, h2, hm1, hm2, hq_pos]

lemma pierceIter4_q_strict_inc (a b i j : ℕ) (hij : i < j) (hj : 0 < ((fun y => if y = 0 then 0 else a % y)^[j] b)) :
    a / ((fun y => if y = 0 then 0 else a % y)^[i] b) < a / ((fun y => if y = 0 then 0 else a % y)^[j] b) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[j] b) :=
      lt_of_lt_of_le hj (pierceIter4_antitone a b j (j + 1) (by omega))
    have hstep : a / ((fun y => if y = 0 then 0 else a % y)^[j] b) < a / ((fun y => if y = 0 then 0 else a % y)^[j + 1] b) := by
      have hsucc := pierceIter4_succ_of_pos a b j hj_pos
      rw [hsucc] at hj ⊢
      exact pierce4_q_strict_inc_step a (((fun y => if y = 0 then 0 else a % y)^[j] b)) hj_pos hj
    by_cases heq : i = j
    · subst heq; exact hstep
    · exact lt_trans (ih (by omega) hj_pos) hstep

-- 1. Top Archimedean elimination: #{k < b | 0 < x_k ∧ a ≤ x_k * (K * L^2)} ≤ K * L^2
lemma card_top_archimedean_le (a b K : ℕ) (hba : b < a) :
    let L := Nat.log 2 a
    ((Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧ a ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2))).card ≤ K * L ^ 2 := by
  dsimp only
  set L := Nat.log 2 a
  let S := (Finset.range b).filter (fun k =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧ a ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2))
  change S.card ≤ K * L ^ 2
  have hinj : Set.InjOn (fun k => a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) (S : Set ℕ) := by
    intro i hi j hj heq
    dsimp only at heq
    simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pierceIter4_q_strict_inc a b i j hlt hj.2.1; omega
    · have := pierceIter4_q_strict_inc a b j i hgt hi.2.1; omega
  have hmaps : Set.MapsTo (fun k => a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) (S : Set ℕ) (Finset.Icc 1 (K * L ^ 2) : Set ℕ) := by
    intro k hk
    simp only [S, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk
    simp only [Finset.coe_Icc, Set.mem_Icc]
    have hxk_le : ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ b := pierceIter4_antitone a b 0 k (Nat.zero_le k)
    have hxk_lt : ((fun y => if y = 0 then 0 else a % y)^[k] b) < a := lt_of_le_of_lt hxk_le hba
    have h1 : 1 ≤ a / ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
      (Nat.le_div_iff_mul_le hk.2.1).mpr (by omega)
    have h2 : a / ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ K * L ^ 2 := by
      have hdm : ((fun y => if y = 0 then 0 else a % y)^[k] b) * (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ≤ a := Nat.mul_div_le a (((fun y => if y = 0 then 0 else a % y)^[k] b))
      have hle : ((fun y => if y = 0 then 0 else a % y)^[k] b) * (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) :=
        le_trans hdm hk.2.2
      exact Nat.le_of_mul_le_mul_left hle hk.2.1
    exact ⟨h1, h2⟩
  calc S.card
      ≤ (Finset.Icc 1 (K * L ^ 2)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = K * L ^ 2 := by rw [Nat.card_Icc]; omega

-- 2. Large-drop bound for arbitrary K >= 1:
-- #{k < b | 0 < x_k ∧ x_k ≤ (x_k - a % x_k) * (K * L)} ≤ 2 * K * L^2
lemma card_large_drop_K_le (a b K : ℕ) (ha : 4 ≤ a) (hb1 : 1 ≤ b) (hba : b < a) (hK : 1 ≤ K) :
    let L := Nat.log 2 a
    ((Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ (((fun y => if y = 0 then 0 else a % y)^[k] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) * (K * L))).card ≤
      2 * K * L ^ 2 := by
  dsimp only
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this
    exact this
  have hKL_ge2 : 2 ≤ K * L := by
    have : 1 * 2 ≤ K * L := Nat.mul_le_mul hK hL2
    omega
  let S := (Finset.range b).filter (fun k =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ (((fun y => if y = 0 then 0 else a % y)^[k] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) * (K * L))
  change S.card ≤ 2 * K * L ^ 2
  by_cases hS0 : S.card = 0
  · omega
  · -- Track the product ratio along all positive steps up to max S
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    set m := S.max' hS_ne
    have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
    have hxm_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[m] b) := (Finset.mem_filter.mp hm_mem).2.1
    -- For every k < m, x_{k+1} ≤ x_k; and if k ∈ S and k < m, x_{k+1} * (K * L) ≤ x_k * (K * L - 1)
    set S' := S.erase m
    have hS'_card : S'.card + 1 = S.card := by
      have := Finset.card_erase_add_one hm_mem; exact this
    have hS'_sub : S' ⊆ Finset.range m := by
      intro k hk
      rw [Finset.mem_erase] at hk
      have hle : k ≤ m := Finset.le_max' S k hk.2
      rw [Finset.mem_range]; omega
    -- Product over range m: (x_m : ℝ) ≤ (b : ℝ) * (1 - 1 / (K * L)) ^ S'.card
    have hprod_le : ∀ n, n ≤ m →
        (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) ≤
          (b : ℝ) * (1 - 1 / ((K * L : ℕ) : ℝ)) ^ ((S' ∩ Finset.range n).card) := by
      intro n
      induction n with
      | zero =>
        intro _
        simp
      | succ n ih =>
        intro hn
        have hprev := ih (by omega)
        have hxn_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
          lt_of_lt_of_le hxm_pos (pierceIter4_antitone a b n m (by omega))
        have hsucc_eq : ((fun y => if y = 0 then 0 else a % y)^[n + 1] b) = a % ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
          pierceIter4_succ_of_pos a b n hxn_pos
        have hKL_pos : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K * L)
        have hfac_nn : (0 : ℝ) ≤ 1 - 1 / ((K * L : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((K * L : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K * L)
          rw [sub_nonneg, div_le_one hKL_pos]; exact this
        by_cases hnS : n ∈ S'
        · have hinter : S' ∩ Finset.range (n + 1) = insert n (S' ∩ Finset.range n) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_insert]
            constructor
            · rintro ⟨hxS, hxn⟩
              by_cases hxe : x = n
              · exact Or.inl hxe
              · exact Or.inr ⟨hxS, by omega⟩
            · rintro (rfl | ⟨hxS, hxn⟩)
              · exact ⟨hnS, by omega⟩
              · exact ⟨hxS, by omega⟩
          have hnotmem : n ∉ S' ∩ Finset.range n := by simp
          rw [hinter, Finset.card_insert_of_notMem hnotmem, pow_succ]
          have hdrop := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hnS)).2.2
          have hmod_le : a % ((fun y => if y = 0 then 0 else a % y)^[n] b) ≤ ((fun y => if y = 0 then 0 else a % y)^[n] b) := le_of_lt (Nat.mod_lt a hxn_pos)
          have hdropR : (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) ≤
              ((((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) - ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ)) * ((K * L : ℕ) : ℝ) := by
            have hsub : ((((fun y => if y = 0 then 0 else a % y)^[n] b) - a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ) =
                (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) - ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ) :=
              Nat.cast_sub hmod_le
            rw [← hsub]
            exact_mod_cast hdrop
          have hstepR : (((fun y => if y = 0 then 0 else a % y)^[n + 1] b) : ℝ) ≤
              (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) * (1 - 1 / ((K * L : ℕ) : ℝ)) := by
            rw [hsucc_eq]
            have h1 : ((a % ((fun y => if y = 0 then 0 else a % y)^[n] b) : ℕ) : ℝ) * ((K * L : ℕ) : ℝ) ≤
                (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) * (((K * L : ℕ) : ℝ) - 1) := by linarith only [hdropR]
            have hKL_ne : ((K * L : ℕ) : ℝ) ≠ 0 := ne_of_gt hKL_pos
            have h2 : (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) * (1 - 1 / ((K * L : ℕ) : ℝ)) =
                (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) * (((K * L : ℕ) : ℝ) - 1) / ((K * L : ℕ) : ℝ) := by
              field_simp
            rw [h2, le_div_iff₀ hKL_pos]
            exact h1
          calc (((fun y => if y = 0 then 0 else a % y)^[n + 1] b) : ℝ)
              ≤ (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) * (1 - 1 / ((K * L : ℕ) : ℝ)) := hstepR
            _ ≤ ((b : ℝ) * (1 - 1 / ((K * L : ℕ) : ℝ)) ^ (S' ∩ Finset.range n).card) *
                  (1 - 1 / ((K * L : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right hprev hfac_nn
            _ = (b : ℝ) * ((1 - 1 / ((K * L : ℕ) : ℝ)) ^ (S' ∩ Finset.range n).card *
                  (1 - 1 / ((K * L : ℕ) : ℝ))) := by ring
        · have hinter : S' ∩ Finset.range (n + 1) = S' ∩ Finset.range n := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_range]
            constructor
            · rintro ⟨hxS, hxn⟩
              have : x ≠ n := fun h => hnS (h ▸ hxS)
              exact ⟨hxS, by omega⟩
            · rintro ⟨hxS, hxn⟩
              exact ⟨hxS, by omega⟩
          rw [hinter]
          have hstepN : ((fun y => if y = 0 then 0 else a % y)^[n + 1] b) ≤ ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
            pierceIter4_antitone a b n (n + 1) (by omega)
          have hstepR : (((fun y => if y = 0 then 0 else a % y)^[n + 1] b) : ℝ) ≤ (((fun y => if y = 0 then 0 else a % y)^[n] b) : ℝ) := by exact_mod_cast hstepN
          exact le_trans hstepR hprev
    have hm_bound := hprod_le m (le_refl m)
    have hinter_m : S' ∩ Finset.range m = S' := Finset.inter_eq_left.mpr hS'_sub
    rw [hinter_m] at hm_bound
    have hxm_ge1 : (1 : ℝ) ≤ (((fun y => if y = 0 then 0 else a % y)^[m] b) : ℝ) := by exact_mod_cast hxm_pos
    have hKL_pos : (0 : ℝ) < ((K * L : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < K * L)
    have h1_le_exp : 1 - 1 / ((K * L : ℕ) : ℝ) ≤ Real.exp (-(1 / ((K * L : ℕ) : ℝ))) := by
      have h := Real.add_one_le_exp (-(1 / ((K * L : ℕ) : ℝ)))
      linarith only [h]
    have hfac_nn : (0 : ℝ) ≤ 1 - 1 / ((K * L : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((K * L : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K * L)
      rw [sub_nonneg, div_le_one hKL_pos]; exact this
    have hpow_exp : (1 - 1 / ((K * L : ℕ) : ℝ)) ^ S'.card ≤
        Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) := by
      calc (1 - 1 / ((K * L : ℕ) : ℝ)) ^ S'.card
          ≤ (Real.exp (-(1 / ((K * L : ℕ) : ℝ)))) ^ S'.card :=
            pow_le_pow_left₀ hfac_nn h1_le_exp S'.card
        _ = Real.exp ((S'.card : ℝ) * (-(1 / ((K * L : ℕ) : ℝ)))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) := by congr 1; ring
    have hb_lt_a : (b : ℝ) < (a : ℝ) := by exact_mod_cast hba
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have h1_lt : (1 : ℝ) < (a : ℝ) * Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (b : ℝ) * Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) :=
        le_trans hxm_ge1 (le_trans hm_bound (mul_le_mul_of_nonneg_left hpow_exp (le_of_lt hb_pos)))
      have h2 : (b : ℝ) * Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) <
          (a : ℝ) * Real.exp (-(S'.card : ℝ) / ((K * L : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_right hb_lt_a (Real.exp_pos _)
      linarith only [h1, h2]
    have hlog_lt : (S'.card : ℝ) / ((K * L : ℕ) : ℝ) < Real.log (a : ℝ) := by
      have h3 : Real.exp ((S'.card : ℝ) / ((K * L : ℕ) : ℝ)) < (a : ℝ) := by
        have hmul := mul_lt_mul_of_pos_right h1_lt (Real.exp_pos ((S'.card : ℝ) / ((K * L : ℕ) : ℝ)))
        rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
        have hzero : -(S'.card : ℝ) / ((K * L : ℕ) : ℝ) + (S'.card : ℝ) / ((K * L : ℕ) : ℝ) = 0 := by ring
        rw [hzero, Real.exp_zero, mul_one] at hmul
        exact hmul
      have h4 := Real.log_lt_log (Real.exp_pos _) h3
      rw [Real.log_exp] at h4
      exact h4
    have ha_lt_pow : (a : ℝ) < (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    have hloga_lt : Real.log (a : ℝ) < ((L + 1 : ℕ) : ℝ) * Real.log (2 : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) ha_lt_pow
    have hlog2_lt : Real.log (2 : ℝ) < (7 : ℝ) / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hloga_lt2 : Real.log (a : ℝ) < ((L : ℝ) + 1) * ((7 : ℝ) / 10) := by
      have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
      have hmul := mul_lt_mul_of_pos_left hlog2_lt hL1_pos
      have hcast : ((L + 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hmul hloga_lt
      linarith only [hloga_lt, hmul]
    have hS'_lt : (S'.card : ℝ) < ((K * L : ℕ) : ℝ) * (((L : ℝ) + 1) * ((7 : ℝ) / 10)) := by
      have h1 : (S'.card : ℝ) / ((K * L : ℕ) : ℝ) < ((L : ℝ) + 1) * ((7 : ℝ) / 10) :=
        lt_trans hlog_lt hloga_lt2
      have h2 := (div_lt_iff₀ hKL_pos).mp h1
      linarith only [h2]
    have hfinalR : (S.card : ℝ) ≤ (2 * K * L ^ 2 : ℕ) := by
      have hS_eq : (S.card : ℝ) = (S'.card : ℝ) + 1 := by exact_mod_cast hS'_card.symm
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hL_ge2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
      push_cast at hS'_lt ⊢
      nlinarith
    exact_mod_cast hfinalR

-- 3. Arbitrary W-window tiny-drop failure bound:
-- #{k < b | 0 < x_k ∧ ¬ (∀ j < W, (x_{k+j} - a % x_{k+j}) * (K * L) < x_{k+j})} ≤ 2 * W * K * L^2
lemma card_bad_drop_W_le (a b K W : ℕ) (ha : 4 ≤ a) (hb1 : 1 ≤ b) (hba : b < a) (hK : 1 ≤ K) :
    let L := Nat.log 2 a
    ((Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ¬ (∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) <
          ((fun y => if y = 0 then 0 else a % y)^[k + j] b)))).card ≤ 2 * W * K * L ^ 2 := by
  dsimp only
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this
    exact this
  have hKL1 : 1 ≤ K * L := by
    have : 1 * 2 ≤ K * L := Nat.mul_le_mul hK hL2
    omega
  let Sbad := (Finset.range b).filter (fun k =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ¬ (∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) <
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)))
  let Slarge := (Finset.range b).filter (fun e =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[e] b) ∧
      ((fun y => if y = 0 then 0 else a % y)^[e] b) ≤ (((fun y => if y = 0 then 0 else a % y)^[e] b) - a % ((fun y => if y = 0 then 0 else a % y)^[e] b)) * (K * L))
  change Sbad.card ≤ 2 * W * K * L ^ 2
  have hsub : Sbad ⊆ (Finset.range W).biUnion (fun j => Slarge.image (fun e => e - j)) := by
    intro k hk
    simp only [Sbad, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk with ⟨hkb, hxk_pos, hnot⟩
    push Not at hnot
    obtain ⟨j0, hj0W, hj0_fail⟩ := hnot
    -- Find some j < W with 0 < x_{k+j} and x_{k+j} ≤ (x_{k+j} - a % x_{k+j}) * (K * L)
    have hex_good : ∃ j < W, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ≤ (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) := by
      by_cases hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j0] b)
      · exact ⟨j0, hj0W, hpos, hj0_fail⟩
      · -- Find the last positive index before k + j0
        have hex_last : ∀ n, ((fun y => if y = 0 then 0 else a % y)^[k + n] b) = 0 →
            ∃ j < n, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧ ((fun y => if y = 0 then 0 else a % y)^[k + j + 1] b) = 0 := by
          intro n
          induction n with
          | zero => intro h0; simp at h0; omega
          | succ n ihn =>
            intro h0
            by_cases hprev : ((fun y => if y = 0 then 0 else a % y)^[k + n] b) = 0
            · obtain ⟨j, hjn, hp, hz⟩ := ihn hprev
              exact ⟨j, by omega, hp, hz⟩
            · exact ⟨n, by omega, by omega, h0⟩
        obtain ⟨j, hjj0, hjp, hjz⟩ := hex_last j0 (by omega)
        have hmod0 : a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) = 0 := by
          rw [← pierceIter4_succ_of_pos a b (k + j) hjp]
          exact hjz
        refine ⟨j, by omega, hjp, ?_⟩
        rw [hmod0, Nat.sub_zero]
        exact Nat.le_mul_of_pos_right _ (by omega)
    obtain ⟨j, hjW, hjp, hjfail⟩ := hex_good
    -- Need k + j < b (since x_{k+j} > 0 and x is strictly decreasing on positive values, x_0 = b)
    have hkj_lt_b : k + j < b := by
      have hdec : ∀ n, 0 < ((fun y => if y = 0 then 0 else a % y)^[n] b) → ((fun y => if y = 0 then 0 else a % y)^[n] b) + n ≤ b := by
        intro n
        induction n with
        | zero => intro _; simp
        | succ n ihn =>
          intro hnp
          have hp : 0 < ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
            lt_of_lt_of_le hnp (pierceIter4_antitone a b n (n + 1) (by omega))
          have hlt : ((fun y => if y = 0 then 0 else a % y)^[n + 1] b) < ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
            pierceIter4_strict_dec_of_pos a b n (n + 1) (by omega) hnp
          have := ihn hp
          omega
      have := hdec (k + j) hjp
      omega
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr hjW, Finset.mem_image.mpr ⟨k + j, ?_, by omega⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkj_lt_b, hjp, hjfail⟩
  calc Sbad.card
      ≤ ((Finset.range W).biUnion (fun j => Slarge.image (fun e => e - j))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range W, (Slarge.image (fun e => e - j)).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range W, Slarge.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = W * Slarge.card := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ W * (2 * K * L ^ 2) := Nat.mul_le_mul_left W (card_large_drop_K_le a b K ha hb1 hba hK)
    _ = 2 * W * K * L ^ 2 := by ring

-- 4. Quotient doubling control across any tiny-drop window of length N when L ≥ 4 * N and q0 ≥ 4:
-- If for all j < N, 0 < x_{k+j} and (x_{k+j} - x_{k+j+1}) * L < x_{k+j}, and 4 * N ≤ L and 4 ≤ a / x_k,
-- then for all j ≤ N, 0 < x_{k+j} and a / x_{k+j} < 2 * (a / x_k).
lemma pierce_window_q_lt_two_q0 (a b k N L : ℕ)
    (hLN : 4 * N ≤ L) (hL2 : 2 ≤ L)
    (hxk_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b))
    (hq0_ge4 : 4 ≤ a / ((fun y => if y = 0 then 0 else a % y)^[k] b))
    (htiny : ∀ j < N, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧
      (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * L < ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) :
    ∀ j ≤ N, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧ a / ((fun y => if y = 0 then 0 else a % y)^[k + j] b) < 2 * (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) := by
  have hbernoulli : ∀ j ≤ N,
      (L - j) * ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ L * ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have ⟨hjp, hjt⟩ := htiny j (by omega)
      have hsucc : ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b) = a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
        rw [show k + (j + 1) = (k + j) + 1 by omega]
        exact pierceIter4_succ_of_pos a b (k + j) hjp
      rw [hsucc]
      have hmod_le : a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ≤ ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := le_of_lt (Nat.mod_lt a hjp)
      have hstep : (L - 1) * ((fun y => if y = 0 then 0 else a % y)^[k + j] b) <
          L * (a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) := by
        set xj := (fun y => if y = 0 then 0 else a % y)^[k + j] b
        set rj := a % xj
        have h1 : (xj - rj) * L < xj := hjt
        have h2 : rj ≤ xj := hmod_le
        zify [h2, (by omega : 1 ≤ L)] at h1 ⊢
        nlinarith
      -- Multiply hprev by (L - 1) and use (L - j - 1) * L ≤ (L - 1) * (L - j)
      have hquad : (L - (j + 1)) * L ≤ (L - 1) * (L - j) := by
        zify [(by omega : 1 ≤ L), (by omega : j ≤ L), (by omega : j + 1 ≤ L)]
        nlinarith
      have h1 : (L - (j + 1)) * L * ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ (L - 1) * ((L - j) * ((fun y => if y = 0 then 0 else a % y)^[k] b)) := by
        calc (L - (j + 1)) * L * ((fun y => if y = 0 then 0 else a % y)^[k] b)
            ≤ (L - 1) * (L - j) * ((fun y => if y = 0 then 0 else a % y)^[k] b) := Nat.mul_le_mul_right _ hquad
          _ = (L - 1) * ((L - j) * ((fun y => if y = 0 then 0 else a % y)^[k] b)) := by ring
      have h2 : (L - 1) * ((L - j) * ((fun y => if y = 0 then 0 else a % y)^[k] b)) ≤ (L - 1) * (L * ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) :=
        Nat.mul_le_mul_left _ hprev
      have h3 : (L - 1) * (L * ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) ≤ L * (L * (a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b))) := by
        have := Nat.mul_le_mul_left L (le_of_lt hstep)
        linarith only [this]
      have h4 : L * ((L - (j + 1)) * ((fun y => if y = 0 then 0 else a % y)^[k] b)) ≤ L * (L * (a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b))) := by
        linarith only [h1, h2, h3]
      exact Nat.le_of_mul_le_mul_left h4 (by omega)
  intro j hj
  have hbj := hbernoulli j hj
  have h34 : 3 * ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ 4 * ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
    have hLj : 3 * L ≤ 4 * (L - j) := by omega
    have h1 : 3 * L * ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ 4 * ((L - j) * ((fun y => if y = 0 then 0 else a % y)^[k] b)) := by
      calc 3 * L * ((fun y => if y = 0 then 0 else a % y)^[k] b)
          ≤ 4 * (L - j) * ((fun y => if y = 0 then 0 else a % y)^[k] b) := Nat.mul_le_mul_right _ hLj
        _ = 4 * ((L - j) * ((fun y => if y = 0 then 0 else a % y)^[k] b)) := by ring
    have h2 : 4 * ((L - j) * ((fun y => if y = 0 then 0 else a % y)^[k] b)) ≤ 4 * (L * ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) :=
      Nat.mul_le_mul_left 4 hbj
    have h3 : L * (3 * ((fun y => if y = 0 then 0 else a % y)^[k] b)) ≤ L * (4 * ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) := by
      linarith only [h1, h2]
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have hxj_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by omega
  refine ⟨hxj_pos, ?_⟩
  set x0 := ((fun y => if y = 0 then 0 else a % y)^[k] b)
  set xj := ((fun y => if y = 0 then 0 else a % y)^[k + j] b)
  set q0 := a / x0
  set qj := a / xj
  have hdm0 : x0 * q0 + a % x0 = a := Nat.div_add_mod a x0
  have hdmj : xj * qj ≤ a := Nat.mul_div_le a xj
  have hmod0 : a % x0 < x0 := Nat.mod_lt a hxk_pos
  have ha_lt : a < (q0 + 1) * x0 := by nlinarith only [hdm0, hmod0]
  have h5q : 4 * (q0 + 1) ≤ 5 * q0 := by omega
  -- 12 * (xj * qj) < 12 * (q0 + 1) * x0 ≤ 15 * q0 * x0 ≤ 20 * q0 * xj < 24 * q0 * xj = 12 * (xj * (2 * q0))
  have h12 : 12 * (xj * qj) < 12 * (xj * (2 * q0)) := by
    have h1 : 12 * (xj * qj) < 12 * ((q0 + 1) * x0) := by omega
    have h2 : 12 * ((q0 + 1) * x0) ≤ 15 * q0 * x0 := by
      calc 12 * ((q0 + 1) * x0) = 3 * (4 * (q0 + 1)) * x0 := by ring
        _ ≤ 3 * (5 * q0) * x0 := Nat.mul_le_mul_right x0 (Nat.mul_le_mul_left 3 h5q)
        _ = 15 * q0 * x0 := by ring
    have h3 : 15 * q0 * x0 ≤ 20 * q0 * xj := by
      calc 15 * q0 * x0 = 5 * q0 * (3 * x0) := by ring
        _ ≤ 5 * q0 * (4 * xj) := Nat.mul_le_mul_left _ h34
        _ = 20 * q0 * xj := by ring
    have h4 : 20 * q0 * xj ≤ 24 * q0 * xj := Nat.mul_le_mul_right xj (Nat.mul_le_mul_right q0 (by decide))
    have h5 : 24 * q0 * xj = 12 * (xj * (2 * q0)) := by ring
    omega
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left h12)

-- 5. Band partition exhaustiveness and pairwise disjointness
lemma band_partition_exhaustive (a x M : ℕ) (hM : 4 ≤ M) (hsq : a < x ^ 2) :
    (∃ r ∈ Finset.Ico 4 M, a ^ (r - 2) < x ^ r ∧ x ^ (r + 1) ≤ a ^ (r - 1)) ∨
      a ^ (M - 2) < x ^ M := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases hM3 : M = 3
    · subst hM3
      right
      have h1 : a ^ 2 < (x ^ 2) ^ 2 := Nat.pow_lt_pow_left hsq (by decide)
      have h2 : (x ^ 2) ^ 2 = x ^ 4 := by ring
      simpa [h2] using h1
    · rcases ih (by omega) with ⟨r, hr, hlo, hhi⟩ | htop
      · left
        have hr' := Finset.mem_Ico.mp hr
        refine ⟨r, Finset.mem_Ico.mpr ⟨hr'.1, by omega⟩, hlo, hhi⟩
      · by_cases hle : x ^ (M + 1) ≤ a ^ (M - 1)
        · left
          exact ⟨M, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, htop, hle⟩
        · right
          have : M + 1 - 2 = M - 1 := by omega
          rw [this]; omega

lemma pow_band_mono_lt (a x r1 r2 : ℕ) (ha : 1 ≤ a) (hr1 : 4 ≤ r1) (h12 : r1 < r2)
    (hhi : x ^ (r1 + 1) ≤ a ^ (r1 - 1)) :
    x ^ r2 ≤ a ^ (r2 - 2) := by
  by_contra hgt
  push Not at hgt
  have h1 : (x ^ (r1 + 1)) ^ r2 ≤ (a ^ (r1 - 1)) ^ r2 := Nat.pow_le_pow_left hhi r2
  have h2 : (a ^ (r2 - 2)) ^ (r1 + 1) < (x ^ r2) ^ (r1 + 1) := Nat.pow_lt_pow_left hgt (by omega)
  have hx_eq : (x ^ (r1 + 1)) ^ r2 = (x ^ r2) ^ (r1 + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
  have ha_exp : (r1 - 1) * r2 ≤ (r2 - 2) * (r1 + 1) := by
    zify [(by omega : 1 ≤ r1), (by omega : 2 ≤ r2)]
    nlinarith
  have ha_le : a ^ ((r1 - 1) * r2) ≤ a ^ ((r2 - 2) * (r1 + 1)) := Nat.pow_le_pow_right ha ha_exp
  rw [← pow_mul, ← pow_mul] at h1 h2
  rw [← pow_mul, ← pow_mul] at hx_eq
  omega

lemma top_sliver_imp_m (a x M m : ℕ) (ha : 1 ≤ a) (hm : 2 ≤ m) (hMm : 2 * m ≤ M)
    (htop : a ^ (M - 2) < x ^ M) :
    a ^ (m - 1) < x ^ m := by
  by_contra hle
  push Not at hle
  have h1 : (x ^ m) ^ M ≤ (a ^ (m - 1)) ^ M := Nat.pow_le_pow_left hle M
  have h2 : (a ^ (M - 2)) ^ m < (x ^ M) ^ m := Nat.pow_lt_pow_left htop (by omega)
  have hx_eq : (x ^ m) ^ M = (x ^ M) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
  have ha_exp : (m - 1) * M ≤ (M - 2) * m := by
    zify [(by omega : 1 ≤ m), (by omega : 2 ≤ M)]
    nlinarith
  have ha_le : a ^ ((m - 1) * M) ≤ a ^ ((M - 2) * m) := Nat.pow_le_pow_right ha ha_exp
  rw [← pow_mul, ← pow_mul] at h1 h2
  rw [← pow_mul, ← pow_mul] at hx_eq
  omega

-- 6. On Band r (x^(r+1) ≤ a^(r-1)), for a ≥ (2^r * K_r)^(r+1) and 1 ≤ q, we have K_r * a < q^r!
lemma band_q_pow_gt_threshold (a x r K_r : ℕ) (hr : 4 ≤ r) (hx : 0 < x)
    (hq : 1 ≤ a / x) (hhi : x ^ (r + 1) ≤ a ^ (r - 1))
    (ha_ge : (2 ^ r * K_r) ^ (r + 1) ≤ a) :
    K_r * a < (a / x) ^ r := by
  set q := a / x
  have hdm : x * q + a % x = a := Nat.div_add_mod a x
  have hmod : a % x < x := Nat.mod_lt a hx
  have ha_lt_mul : a < x * (2 * q) := by
    have : x * 1 ≤ x * q := Nat.mul_le_mul_left x hq
    linarith only [hdm, hmod, this]
  have hpow : a ^ (r + 1) < (x * (2 * q)) ^ (r + 1) := Nat.pow_lt_pow_left ha_lt_mul (by omega)
  rw [mul_pow] at hpow
  have hmul : x ^ (r + 1) * (2 * q) ^ (r + 1) ≤ a ^ (r - 1) * (2 * q) ^ (r + 1) :=
    Nat.mul_le_mul_right _ hhi
  have ha_split : a ^ (r + 1) = a ^ (r - 1) * a ^ 2 := by
    rw [← pow_add]; congr 1; omega
  rw [ha_split] at hpow
  have ha2_lt : a ^ 2 < (2 * q) ^ (r + 1) := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le hpow hmul)
  have ha2r_lt : (a ^ 2) ^ r < ((2 * q) ^ (r + 1)) ^ r := Nat.pow_lt_pow_left ha2_lt (by omega)
  have hrew_l : (a ^ 2) ^ r = a ^ (r - 1) * a ^ (r + 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hrew_r : ((2 * q) ^ (r + 1)) ^ r = (2 ^ r) ^ (r + 1) * (q ^ r) ^ (r + 1) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_pow]
    ring
  rw [hrew_l, hrew_r] at ha2r_lt
  have hKr_le : (2 ^ r * K_r) ^ (r + 1) ≤ a ^ (r - 1) := by
    have h1 : a ≤ a ^ (r - 1) := by
      by_cases ha0 : a = 0
      · subst ha0; omega
      · simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ a) (by omega : 1 ≤ r - 1)
    exact le_trans ha_ge h1
  have hKr_a : (2 ^ r) ^ (r + 1) * (K_r * a) ^ (r + 1) ≤ a ^ (r - 1) * a ^ (r + 1) := by
    calc (2 ^ r) ^ (r + 1) * (K_r * a) ^ (r + 1)
        = (2 ^ r * K_r) ^ (r + 1) * a ^ (r + 1) := by rw [mul_pow, mul_pow]; ring
      _ ≤ a ^ (r - 1) * a ^ (r + 1) := Nat.mul_le_mul_right _ hKr_le
  have hlt_pow : (2 ^ r) ^ (r + 1) * (K_r * a) ^ (r + 1) < (2 ^ r) ^ (r + 1) * (q ^ r) ^ (r + 1) :=
    lt_of_le_of_lt hKr_a ha2r_lt
  have hlt_pow2 : (K_r * a) ^ (r + 1) < (q ^ r) ^ (r + 1) := Nat.lt_of_mul_lt_mul_left hlt_pow
  by_contra hge
  push Not at hge
  have := Nat.pow_le_pow_left hge (r + 1)
  omega


-- Module 4 Main: Band-by-band Arbitrary-Order Hankel-Stieltjes + Constant-Jump Plateau Elimination
-- Assembled inside namespace OMA.R_mo_164129_R1_H2_R1

lemma pierceIter4_add_le_b (a b n : ℕ) (hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[n] b)) :
    ((fun y => if y = 0 then 0 else a % y)^[n] b) + n ≤ b := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
      lt_of_lt_of_le hpos (pierceIter4_antitone a b n (n + 1) (by omega))
    have hlt : ((fun y => if y = 0 then 0 else a % y)^[n + 1] b) < ((fun y => if y = 0 then 0 else a % y)^[n] b) :=
      pierceIter4_strict_dec_of_pos a b n (n + 1) (by omega) hpos
    have := ih hp
    omega

lemma card_cross_pow_le_one (a b p T : ℕ) :
    ((Finset.range b).filter (fun e =>
      0 < e ∧ (((fun y => if y = 0 then 0 else a % y)^[e] b)) ^ p ≤ T ∧ T < (((fun y => if y = 0 then 0 else a % y)^[e - 1] b)) ^ p)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e1 he1 e2 he2
  simp only [Finset.mem_filter] at he1 he2
  rcases he1 with ⟨_, _, hle1, hgt1⟩
  rcases he2 with ⟨_, _, hle2, hgt2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti : ((fun y => if y = 0 then 0 else a % y)^[e2 - 1] b) ≤ ((fun y => if y = 0 then 0 else a % y)^[e1] b) :=
      pierceIter4_antitone a b e1 (e2 - 1) (by omega)
    have hpow := Nat.pow_le_pow_left hanti p
    omega
  · have hanti : ((fun y => if y = 0 then 0 else a % y)^[e1 - 1] b) ≤ ((fun y => if y = 0 then 0 else a % y)^[e2] b) :=
      pierceIter4_antitone a b e2 (e1 - 1) (by omega)
    have hpow := Nat.pow_le_pow_left hanti p
    omega

lemma exists_first_not_mem (S : Finset ℕ) (k N : ℕ) (hk : k ∈ S)
    (hnot : ¬ ∀ j ≤ N, k + j ∈ S) :
    ∃ t, 1 ≤ t ∧ t ≤ N ∧ k + t ∉ S ∧ ∀ j < t, k + j ∈ S := by
  have hex : ∃ j, j ≤ N ∧ k + j ∉ S := by
    by_contra hall
    apply hnot
    intro j hj
    by_contra hjn
    exact hall ⟨j, hj, hjn⟩
  classical
  set t := Nat.find hex
  have ht_spec : t ≤ N ∧ k + t ∉ S := Nat.find_spec hex
  have ht_min : ∀ j < t, ¬ (j ≤ N ∧ k + j ∉ S) := fun j hj => Nat.find_min hex hj
  have ht1 : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    have := ht_spec.2
    rw [ht0, Nat.add_zero] at this
    exact this hk
  refine ⟨t, ht1, ht_spec.1, ht_spec.2, ?_⟩
  intro j hj
  have h1 := ht_min j hj
  by_contra hjn
  exact h1 ⟨by omega, hjn⟩

lemma exists_cross_pow_in_window (a b k t p T : ℕ) (_ht1 : 1 ≤ t) (hT1 : 1 ≤ T) (_hp1 : 1 ≤ p)
    (hstart : T < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ p) (hend : (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) ^ p ≤ T) :
    ∃ t', 1 ≤ t' ∧ t' ≤ t ∧ k + t' ∈ (Finset.range b).filter (fun e =>
      0 < e ∧ (((fun y => if y = 0 then 0 else a % y)^[e] b)) ^ p ≤ T ∧ T < (((fun y => if y = 0 then 0 else a % y)^[e - 1] b)) ^ p) := by
  have hex : ∃ j, j ≤ t ∧ (((fun y => if y = 0 then 0 else a % y)^[k + j] b)) ^ p ≤ T := ⟨t, le_rfl, hend⟩
  classical
  set t' := Nat.find hex
  have ht'_spec : t' ≤ t ∧ (((fun y => if y = 0 then 0 else a % y)^[k + t'] b)) ^ p ≤ T := Nat.find_spec hex
  have ht'1 : 1 ≤ t' := by
    by_contra h0
    have h0' : t' = 0 := by omega
    have := ht'_spec.2
    rw [h0', Nat.add_zero] at this
    omega
  have hprev : T < (((fun y => if y = 0 then 0 else a % y)^[k + t' - 1] b)) ^ p := by
    have hm := Nat.find_min hex (show t' - 1 < t' by omega)
    have hrew : k + (t' - 1) = k + t' - 1 := by omega
    rw [← hrew]
    by_contra hle
    exact hm ⟨by omega, by omega⟩
  have hxprev_ge2 : 2 ≤ ((fun y => if y = 0 then 0 else a % y)^[k + t' - 1] b) := by
    by_contra hlt2
    have hle1 : ((fun y => if y = 0 then 0 else a % y)^[k + t' - 1] b) ≤ 1 := by omega
    have hpow1 : (((fun y => if y = 0 then 0 else a % y)^[k + t' - 1] b)) ^ p ≤ 1 := by
      calc (((fun y => if y = 0 then 0 else a % y)^[k + t' - 1] b)) ^ p ≤ 1 ^ p := Nat.pow_le_pow_left hle1 p
        _ = 1 := one_pow p
    omega
  have hle_b : ((fun y => if y = 0 then 0 else a % y)^[k + t' - 1] b) + (k + t' - 1) ≤ b :=
    pierceIter4_add_le_b a b (k + t' - 1) (by omega)
  refine ⟨t', ht'1, ht'_spec.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ht'_spec.2, hprev⟩⟩

lemma band_lower_implies_sqrt (a x r : ℕ) (ha : 1 ≤ a) (hr : 4 ≤ r) (hlo : a ^ (r - 2) < x ^ r) :
    a < x ^ 2 := by
  by_contra hle
  push Not at hle
  have h1 : (x ^ 2) ^ r ≤ a ^ r := Nat.pow_le_pow_left hle r
  have h2 : (a ^ (r - 2)) ^ 2 < (x ^ r) ^ 2 := Nat.pow_lt_pow_left hlo (by decide)
  have hx_eq : (x ^ 2) ^ r = (x ^ r) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
  have ha_exp : r ≤ (r - 2) * 2 := by omega
  have ha_le : a ^ r ≤ a ^ ((r - 2) * 2) := Nat.pow_le_pow_right ha ha_exp
  rw [← pow_mul] at h2
  omega

-- Layer 2: Band r Arbitrary-Order Hankel-Stieltjes Elimination
-- Eliminates all steps on Band r with 2^r * (2*r)^(r*(r+1)/2) * d^(r*(r-1)/2) * a ≤ q^r
lemma elim_band_hankel (a b r K W : ℕ) (ha : 4 ≤ a) (hr : 4 ≤ r) (hK : 1 ≤ K) (hW : 2 ≤ W)
    (hL_ge : 8 * r ≤ Nat.log 2 a) :
    let L := Nat.log 2 a
    let C_r := (2 * r) ^ (r * (r + 1) / 2)
    let Good := fun k =>
      a < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ 2 ∧ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) < a ∧
        ∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) < ((fun y => if y = 0 then 0 else a % y)^[k + j] b)
    let Sh := (Finset.range b).filter (fun k =>
      Good k ∧ a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r ∧ (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r + 1) ≤ a ^ (r - 1) ∧
        2 ^ r * C_r * (a / (a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) - a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r * (r - 1) / 2) * a ≤
          (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r)
    let Spass := (Finset.range b).filter (fun k =>
      Good k ∧ a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r ∧ (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r + 1) ≤ a ^ (r - 1) ∧
        (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r <
          2 ^ r * C_r * (a / (a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) - a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r * (r - 1) / 2) * a)
    let Sbad := (Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ¬ (∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) <
          ((fun y => if y = 0 then 0 else a % y)^[k + j] b)))
    let Scross := (Finset.range b).filter (fun e =>
      0 < e ∧ (((fun y => if y = 0 then 0 else a % y)^[e] b)) ^ r ≤ a ^ (r - 2) ∧ a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[e - 1] b)) ^ r)
    Sh.card ≤ (2 * r - 3) * (Scross ∪ (Sbad ∪ Spass)).card := by
  dsimp only
  set L := Nat.log 2 a
  set C_r := (2 * r) ^ (r * (r + 1) / 2)
  let Good : ℕ → Prop := fun k =>
    a < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ 2 ∧ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) < a ∧
      ∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) < ((fun y => if y = 0 then 0 else a % y)^[k + j] b)
  let Sh := (Finset.range b).filter (fun k =>
    Good k ∧ a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r ∧ (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r + 1) ≤ a ^ (r - 1) ∧
      2 ^ r * C_r * (a / (a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) - a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r * (r - 1) / 2) * a ≤
        (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r)
  let Spass := (Finset.range b).filter (fun k =>
    Good k ∧ a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r ∧ (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r + 1) ≤ a ^ (r - 1) ∧
      (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r <
        2 ^ r * C_r * (a / (a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) - a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r * (r - 1) / 2) * a)
  let Sbad := (Finset.range b).filter (fun k =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ¬ (∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) <
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)))
  let Scross := (Finset.range b).filter (fun e =>
    0 < e ∧ (((fun y => if y = 0 then 0 else a % y)^[e] b)) ^ r ≤ a ^ (r - 2) ∧ a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[e - 1] b)) ^ r)
  let E := Scross ∪ (Sbad ∪ Spass)
  change Sh.card ≤ (2 * r - 3) * E.card
  have hL2 : 2 ≤ L := by omega
  have hKL_ge_L : L ≤ K * L := Nat.le_mul_of_pos_left L hK
  have h4KL2 : 4 ≤ K * L ^ 2 := by
    have hL2_ge4 : 4 ≤ L ^ 2 := by nlinarith only [hL2]
    exact le_trans hL2_ge4 (Nat.le_mul_of_pos_left (L ^ 2) hK)
  have hsub : Sh ⊆ (Finset.Icc 1 (2 * r - 3)).biUnion (fun t => E.image (fun e => e - t)) := by
    intro k hk
    -- No run of 2*r - 3 consecutive elements (j = 0, ..., 2*r - 4) can all lie in Sh!
    have hnot_run : ¬ ∀ j ≤ 2 * r - 4, k + j ∈ Sh := by
      intro hall
      have hgood_j : ∀ j ≤ 2 * r - 4, Good (k + j) := fun j hj => (Finset.mem_filter.mp (hall j hj)).2.1
      have hxk_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
        have hsq := (hgood_j 0 (by omega)).1
        by_contra h0; have : ((fun y => if y = 0 then 0 else a % y)^[k] b) = 0 := by omega
        simp [this] at hsq
      have hq0_ge4 : 4 ≤ a / ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
        have htop := (hgood_j 0 (by omega)).2.1
        simp only [Nat.add_zero] at htop
        have h1 : ((fun y => if y = 0 then 0 else a % y)^[k] b) * 4 ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) := Nat.mul_le_mul_left _ h4KL2
        exact (Nat.le_div_iff_mul_le hxk_pos).mpr (by linarith only [h1, htop])
      have htiny_j : ∀ j < 2 * r - 4, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧
          (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * L < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
        intro j hj
        have hg := hgood_j j (by omega)
        have hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
          by_contra h0; have : ((fun y => if y = 0 then 0 else a % y)^[k + j] b) = 0 := by omega
          have hsq := hg.1; simp [this] at hsq
        have ht0 := hg.2.2 0 (by omega)
        simp only [Nat.add_zero] at ht0
        have hmul : (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * L ≤
            (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) :=
          Nat.mul_le_mul_left _ hKL_ge_L
        exact ⟨hpos, lt_of_le_of_lt hmul ht0⟩
      have hq_dbl := pierce_window_q_lt_two_q0 a b k (2 * r - 4) L (by omega) hL2 hxk_pos hq0_ge4 htiny_j
      -- Also need 0 < ((fun y => if y = 0 then 0 else a % y)^[j] (((fun y => if y = 0 then 0 else a % y)^[k] b))) for ALL j ≤ 2 * r - 2!
      have hx_pos_all : ∀ j ≤ 2 * r - 2, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] (((fun y => if y = 0 then 0 else a % y)^[k] b))) := by
        intro j hj
        have hrew : ((fun y => if y = 0 then 0 else a % y)^[j] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = ((fun y => if y = 0 then 0 else a % y)^[k + j] b) :=
          (pierceIter4_add a b k j).symm
        rw [hrew]
        by_cases hj1 : j ≤ 2 * r - 4
        · exact (hq_dbl j hj1).1
        · -- j = 2*r - 3 or j = 2*r - 2; both are positive from Good (k + (2*r - 4)) with W ≥ 2!
          have hg_last := hgood_j (2 * r - 4) (le_refl _)
          have hp0 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + (2 * r - 4)] b) := (hq_dbl (2 * r - 4) (le_refl _)).1
          have ht0 := hg_last.2.2 0 (by omega)
          simp only [Nat.add_zero] at ht0
          have hp1 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + (2 * r - 3)] b) := by
            rw [show k + (2 * r - 3) = (k + (2 * r - 4)) + 1 by omega,
              pierceIter4_succ_of_pos a b _ hp0]
            by_contra h0
            have hz : a % ((fun y => if y = 0 then 0 else a % y)^[k + (2 * r - 4)] b) = 0 := by omega
            rw [hz, Nat.sub_zero] at ht0
            have : ((fun y => if y = 0 then 0 else a % y)^[k + (2 * r - 4)] b) * 1 ≤ ((fun y => if y = 0 then 0 else a % y)^[k + (2 * r - 4)] b) * (K * L) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          by_cases hj2 : j = 2 * r - 3
          · subst hj2; exact hp1
          · have hj3 : j = 2 * r - 2 := by omega
            subst hj3
            have ht1 := hg_last.2.2 1 (by omega)
            rw [show k + (2 * r - 4) + 1 = k + (2 * r - 3) by omega] at ht1
            rw [show k + (2 * r - 2) = (k + (2 * r - 3)) + 1 by omega,
              pierceIter4_succ_of_pos a b _ hp1]
            by_contra h0
            have hz : a % ((fun y => if y = 0 then 0 else a % y)^[k + (2 * r - 3)] b) = 0 := by omega
            rw [hz, Nat.sub_zero] at ht1
            have : ((fun y => if y = 0 then 0 else a % y)^[k + (2 * r - 3)] b) * 1 ≤ ((fun y => if y = 0 then 0 else a % y)^[k + (2 * r - 3)] b) * (K * L) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
      -- Let dseq j = a / x_{k+j+1} - a / x_{k+j} for j < 2 * r - 3, and pick maximum D_max at j_star
      let dseq : ℕ → ℕ := fun j =>
        a / ((fun y => if y = 0 then 0 else a % y)^[j + 1] (((fun y => if y = 0 then 0 else a % y)^[k] b))) - a / ((fun y => if y = 0 then 0 else a % y)^[j] (((fun y => if y = 0 then 0 else a % y)^[k] b)))
      have hne : (Finset.range (2 * r - 3)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
      obtain ⟨jstar, hjstar_mem, hjstar_max⟩ := Finset.exists_max_image (Finset.range (2 * r - 3)) dseq hne
      rw [Finset.mem_range] at hjstar_mem
      set Dmax := dseq jstar
      have hDmax1 : 1 ≤ Dmax := by
        have hp0 : 0 < ((fun y => if y = 0 then 0 else a % y)^[jstar] (((fun y => if y = 0 then 0 else a % y)^[k] b))) := hx_pos_all jstar (by omega)
        have hp1 : 0 < ((fun y => if y = 0 then 0 else a % y)^[jstar + 1] (((fun y => if y = 0 then 0 else a % y)^[k] b))) := hx_pos_all (jstar + 1) (by omega)
        have hstep : ((fun y => if y = 0 then 0 else a % y)^[jstar + 1] (((fun y => if y = 0 then 0 else a % y)^[k] b))) =
            a % ((fun y => if y = 0 then 0 else a % y)^[jstar] (((fun y => if y = 0 then 0 else a % y)^[k] b))) :=
          pierceIterH_succ_of_pos a (((fun y => if y = 0 then 0 else a % y)^[k] b)) jstar hp0
        have hinc : a / ((fun y => if y = 0 then 0 else a % y)^[jstar] (((fun y => if y = 0 then 0 else a % y)^[k] b))) <
            a / ((fun y => if y = 0 then 0 else a % y)^[jstar + 1] (((fun y => if y = 0 then 0 else a % y)^[k] b))) := by
          rw [hstep] at hp1 ⊢
          exact pierce4_q_strict_inc_step a _ hp0 hp1
        dsimp only [Dmax, dseq]; omega
      have h_hankel := pierce_orbit_hankel_q_pow_lt a (((fun y => if y = 0 then 0 else a % y)^[k] b)) r Dmax (by omega) hDmax1
        (by omega) hx_pos_all (fun j hj => hjstar_max j (Finset.mem_range.mpr hj))
      -- Compare q_{k+jstar}^r < 2^r * q_k^r < 2^r * C_r * Dmax^(r*(r-1)/2) * a
      have hq_lt : a / ((fun y => if y = 0 then 0 else a % y)^[k + jstar] b) < 2 * (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) :=
        (hq_dbl jstar (by omega)).2
      have hq_pow_lt : (a / ((fun y => if y = 0 then 0 else a % y)^[k + jstar] b)) ^ r <
          2 ^ r * C_r * Dmax ^ (r * (r - 1) / 2) * a := by
        have h1 : (a / ((fun y => if y = 0 then 0 else a % y)^[k + jstar] b)) ^ r < (2 * (a / ((fun y => if y = 0 then 0 else a % y)^[k] b))) ^ r :=
          Nat.pow_lt_pow_left hq_lt (by omega)
        rw [mul_pow] at h1
        have h2 : 2 ^ r * (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r <
            2 ^ r * (C_r * Dmax ^ (r * (r - 1) / 2) * a) :=
          Nat.mul_lt_mul_of_pos_left h_hankel (by positivity)
        have h3 : 2 ^ r * (C_r * Dmax ^ (r * (r - 1) / 2) * a) =
            2 ^ r * C_r * Dmax ^ (r * (r - 1) / 2) * a := by ring
        omega
      have hDmax_eq : Dmax = a / (a % ((fun y => if y = 0 then 0 else a % y)^[k + jstar] b)) - a / ((fun y => if y = 0 then 0 else a % y)^[k + jstar] b) := by
        dsimp only [Dmax, dseq]
        have heq0 : ((fun y => if y = 0 then 0 else a % y)^[jstar] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = ((fun y => if y = 0 then 0 else a % y)^[k + jstar] b) :=
          (pierceIter4_add a b k jstar).symm
        have heq1 : ((fun y => if y = 0 then 0 else a % y)^[jstar + 1] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = a % ((fun y => if y = 0 then 0 else a % y)^[k + jstar] b) := by
          rw [pierceIterH_succ_of_pos a (((fun y => if y = 0 then 0 else a % y)^[k] b)) jstar (hx_pos_all jstar (by omega)), heq0]
        rw [heq0, heq1]
      have hmem_star := (Finset.mem_filter.mp (hall jstar (by omega))).2.2.2.2
      rw [hDmax_eq] at hq_pow_lt
      omega
    obtain ⟨t, ht1, ht_le, ht_not, ht_all⟩ := exists_first_not_mem Sh k (2 * r - 4) hk hnot_run
    rw [Finset.mem_biUnion]
    refine ⟨t, Finset.mem_Icc.mpr ⟨ht1, by omega⟩, Finset.mem_image.mpr ⟨k + t, ?_, by omega⟩⟩
    have hprev := Finset.mem_filter.mp (ht_all (t - 1) (by omega))
    rcases hprev with ⟨_, hgood_p, hlo_p, hhi_p, _⟩
    have hxp_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + (t - 1)] b) := by
      by_contra h0; have : ((fun y => if y = 0 then 0 else a % y)^[k + (t - 1)] b) = 0 := by omega
      have hsq := hgood_p.1; simp [this] at hsq
    have hkt_eq : ((fun y => if y = 0 then 0 else a % y)^[k + t] b) = a % ((fun y => if y = 0 then 0 else a % y)^[k + (t - 1)] b) := by
      rw [show k + t = (k + (t - 1)) + 1 by omega]
      exact pierceIter4_succ_of_pos a b _ hxp_pos
    have hxt_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + t] b) := by
      rw [hkt_eq]
      have ht0 := hgood_p.2.2 0 (by omega)
      simp only [Nat.add_zero] at ht0
      by_contra h0
      have hz : a % ((fun y => if y = 0 then 0 else a % y)^[k + (t - 1)] b) = 0 := by omega
      rw [hz, Nat.sub_zero] at ht0
      have : ((fun y => if y = 0 then 0 else a % y)^[k + (t - 1)] b) * 1 ≤ ((fun y => if y = 0 then 0 else a % y)^[k + (t - 1)] b) * (K * L) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hkt_mem : k + t ∈ Finset.range b := by
      have := pierceIter4_add_le_b a b (k + t) hxt_pos
      exact Finset.mem_range.mpr (by omega)
    have hxt_lt_xp : ((fun y => if y = 0 then 0 else a % y)^[k + t] b) < ((fun y => if y = 0 then 0 else a % y)^[k + (t - 1)] b) := by
      rw [hkt_eq]; exact Nat.mod_lt a hxp_pos
    have htop_t : ((fun y => if y = 0 then 0 else a % y)^[k + t] b) * (K * L ^ 2) < a :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_of_lt hxt_lt_xp)) hgood_p.2.1
    have hhi_t : (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) ^ (r + 1) ≤ a ^ (r - 1) :=
      le_trans (Nat.pow_le_pow_left (le_of_lt hxt_lt_xp) (r + 1)) hhi_p
    by_cases hlo_t : a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) ^ r
    · apply Finset.mem_union_right
      have hsq_t : a < (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) ^ 2 :=
        band_lower_implies_sqrt a (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) r (by omega) hr hlo_t
      by_cases hdrop_t : ∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + t + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + t + j] b)) * (K * L) <
          ((fun y => if y = 0 then 0 else a % y)^[k + t + j] b)
      · apply Finset.mem_union_right
        have hpass_t : (a / ((fun y => if y = 0 then 0 else a % y)^[k + t] b)) ^ r <
            2 ^ r * C_r * (a / (a % ((fun y => if y = 0 then 0 else a % y)^[k + t] b)) - a / ((fun y => if y = 0 then 0 else a % y)^[k + t] b)) ^ (r * (r - 1) / 2) * a := by
          by_contra hge
          exact ht_not (Finset.mem_filter.mpr ⟨hkt_mem, ⟨hsq_t, htop_t, hdrop_t⟩, hlo_t, hhi_t, by omega⟩)
        exact Finset.mem_filter.mpr ⟨hkt_mem, ⟨hsq_t, htop_t, hdrop_t⟩, hlo_t, hhi_t, hpass_t⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkt_mem, hxt_pos, hdrop_t⟩)
    · apply Finset.mem_union_left
      have hpred : k + t - 1 = k + (t - 1) := by omega
      exact Finset.mem_filter.mpr ⟨hkt_mem, by omega, by omega, by rw [hpred]; exact hlo_p⟩
  calc Sh.card
      ≤ ((Finset.Icc 1 (2 * r - 3)).biUnion (fun t => E.image (fun e => e - t))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ t ∈ Finset.Icc 1 (2 * r - 3), (E.image (fun e => e - t)).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Finset.Icc 1 (2 * r - 3), E.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = (Finset.Icc 1 (2 * r - 3)).card * E.card := by rw [Finset.sum_const, smul_eq_mul]
    _ = (2 * r - 3) * E.card := by rw [Nat.card_Icc, Nat.add_sub_cancel]

-- Layer 3A: Band r Constant-Jump Plateau Collapse (via exact pierce_const_jump_q_pow_lt)
lemma elim_plat_band (a b r R S_ord D K W : ℕ) (ha : 4 ≤ a) (hr : 4 ≤ r) (hS : 1 ≤ S_ord)
    (hD : 1 ≤ D) (hK : 1 ≤ K) (hW : 2 ≤ W) (hL_ge : 8 * S_ord ≤ Nat.log 2 a) :
    let L := Nat.log 2 a
    let C_r := (2 * r) ^ (r * (r + 1) / 2)
    let Good := fun k =>
      a < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ 2 ∧ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) < a ∧
        ∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) < ((fun y => if y = 0 then 0 else a % y)^[k + j] b)
    let dj := fun k => a / (a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) - a / ((fun y => if y = 0 then 0 else a % y)^[k] b)
    let dnext := fun k => a / (a % (a % ((fun y => if y = 0 then 0 else a % y)^[k] b))) - a / (a % ((fun y => if y = 0 then 0 else a % y)^[k] b))
    let SplatBand := (Finset.range b).filter (fun k =>
      Good k ∧ a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r ∧ (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r + 1) ≤ a ^ (r - 1) ∧
        (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r < 2 ^ r * C_r * (dj k) ^ (r * (r - 1) / 2) * a ∧
        D < dj k ∧ dnext k = dj k ∧
        Nat.factorial (S_ord + 1) * (dj k) ^ (S_ord + 1) * a ≤ (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (S_ord + 2))
    let Sbad := (Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ¬ (∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) <
          ((fun y => if y = 0 then 0 else a % y)^[k + j] b)))
    let Scross := (Finset.range b).filter (fun e =>
      0 < e ∧ (((fun y => if y = 0 then 0 else a % y)^[e] b)) ^ r ≤ a ^ (r - 2) ∧ a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[e - 1] b)) ^ r)
    let SH2 := (Finset.range b).filter (fun k =>
      Good k ∧ D < dj k ∧ dnext k ≠ dj k ∧
        (∀ r' < R, 4 ≤ r' → a ^ (r' - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r' →
          (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r' + 1) ≤ a ^ (r' - 1) →
          (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r' <
            4 ^ r' * (2 * r') ^ (r' * (r' + 1) / 2) * (dj k) ^ (r' * (r' - 1) / 2) * a))
    SplatBand.card ≤ (2 * S_ord) * (Scross ∪ (Sbad ∪ SH2)).card := by
  dsimp only
  set L := Nat.log 2 a
  set C_r := (2 * r) ^ (r * (r + 1) / 2)
  let Good : ℕ → Prop := fun k =>
    a < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ 2 ∧ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) < a ∧
      ∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) < ((fun y => if y = 0 then 0 else a % y)^[k + j] b)
  let dj : ℕ → ℕ := fun k => a / (a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) - a / ((fun y => if y = 0 then 0 else a % y)^[k] b)
  let dnext : ℕ → ℕ := fun k => a / (a % (a % ((fun y => if y = 0 then 0 else a % y)^[k] b))) - a / (a % ((fun y => if y = 0 then 0 else a % y)^[k] b))
  let SplatGlobal := (Finset.range b).filter (fun k =>
    Good k ∧ D < dj k ∧ dnext k = dj k ∧
      Nat.factorial (S_ord + 1) * (dj k) ^ (S_ord + 1) * a ≤ (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (S_ord + 2))
  let SplatBand := (Finset.range b).filter (fun k =>
    Good k ∧ a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r ∧ (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r + 1) ≤ a ^ (r - 1) ∧
      (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r < 2 ^ r * C_r * (dj k) ^ (r * (r - 1) / 2) * a ∧
      D < dj k ∧ dnext k = dj k ∧
      Nat.factorial (S_ord + 1) * (dj k) ^ (S_ord + 1) * a ≤ (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (S_ord + 2))
  let Sbad := (Finset.range b).filter (fun k =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ¬ (∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) <
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)))
  let Scross := (Finset.range b).filter (fun e =>
    0 < e ∧ (((fun y => if y = 0 then 0 else a % y)^[e] b)) ^ r ≤ a ^ (r - 2) ∧ a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[e - 1] b)) ^ r)
  let SH2 := (Finset.range b).filter (fun k =>
    Good k ∧ D < dj k ∧ dnext k ≠ dj k ∧
      (∀ r' < R, 4 ≤ r' → a ^ (r' - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r' →
        (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r' + 1) ≤ a ^ (r' - 1) →
        (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r' <
          4 ^ r' * (2 * r') ^ (r' * (r' + 1) / 2) * (dj k) ^ (r' * (r' - 1) / 2) * a))
  let E := Scross ∪ (Sbad ∪ SH2)
  change SplatBand.card ≤ (2 * S_ord) * E.card
  have hL2 : 2 ≤ L := by omega
  have hKL_ge_L : L ≤ K * L := Nat.le_mul_of_pos_left L hK
  have h4KL2 : 4 ≤ K * L ^ 2 := by
    have hL2_ge4 : 4 ≤ L ^ 2 := by nlinarith only [hL2]
    exact le_trans hL2_ge4 (Nat.le_mul_of_pos_left (L ^ 2) hK)
  have hsub : SplatBand ⊆ (Finset.Icc 1 (2 * S_ord)).biUnion (fun t => E.image (fun e => e - t)) := by
    intro k hk
    have hk_f := Finset.mem_filter.mp hk
    rcases hk_f with ⟨hkb, hgood_k, hlo_k, hhi_k, hpass_k, hbig_k, heq_k, hplat_k⟩
    have hk_glob : k ∈ SplatGlobal :=
      Finset.mem_filter.mpr ⟨hkb, hgood_k, hbig_k, heq_k, hplat_k⟩
    have hnot_run : ¬ ∀ j ≤ 2 * S_ord, k + j ∈ SplatGlobal := by
      intro hall
      have hxk_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
        by_contra h0; have hx0 : ((fun y => if y = 0 then 0 else a % y)^[k] b) = 0 := by omega
        have hsq := hgood_k.1; simp [hx0] at hsq
      have hq0_ge4 : 4 ≤ a / ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
        have h1 : ((fun y => if y = 0 then 0 else a % y)^[k] b) * 4 ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) := Nat.mul_le_mul_left _ h4KL2
        exact (Nat.le_div_iff_mul_le hxk_pos).mpr (by linarith only [h1, hgood_k.2.1])
      have hx_pos_all : ∀ j ≤ 2 * S_ord + 1, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] (((fun y => if y = 0 then 0 else a % y)^[k] b))) := by
        intro j hj
        have hrew : ((fun y => if y = 0 then 0 else a % y)^[j] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = ((fun y => if y = 0 then 0 else a % y)^[k + j] b) :=
          (pierceIter4_add a b k j).symm
        rw [hrew]
        by_cases hj1 : j ≤ 2 * S_ord
        · have hg := (Finset.mem_filter.mp (hall j hj1)).2.1
          by_contra h0; have : ((fun y => if y = 0 then 0 else a % y)^[k + j] b) = 0 := by omega
          have hsq := hg.1; simp [this] at hsq
        · have hj2 : j = 2 * S_ord + 1 := by omega
          subst hj2
          have hg := (Finset.mem_filter.mp (hall (2 * S_ord) (le_refl _))).2.1
          have hp0 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + 2 * S_ord] b) := by
            by_contra h0; have : ((fun y => if y = 0 then 0 else a % y)^[k + 2 * S_ord] b) = 0 := by omega
            have hsq := hg.1; simp [this] at hsq
          have ht0 := hg.2.2 0 (by omega)
          simp only [Nat.add_zero] at ht0
          rw [show k + (2 * S_ord + 1) = (k + 2 * S_ord) + 1 by omega,
            pierceIter4_succ_of_pos a b _ hp0]
          by_contra h0
          have hz : a % ((fun y => if y = 0 then 0 else a % y)^[k + 2 * S_ord] b) = 0 := by omega
          rw [hz, Nat.sub_zero] at ht0
          have : ((fun y => if y = 0 then 0 else a % y)^[k + 2 * S_ord] b) * 1 ≤ ((fun y => if y = 0 then 0 else a % y)^[k + 2 * S_ord] b) * (K * L) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
      have hd_const : ∀ j < 2 * S_ord + 1,
          a / ((fun y => if y = 0 then 0 else a % y)^[j + 1] (((fun y => if y = 0 then 0 else a % y)^[k] b))) - a / ((fun y => if y = 0 then 0 else a % y)^[j] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = dj k := by
        intro j
        induction j with
        | zero =>
          intro _
          have h0 : ((fun y => if y = 0 then 0 else a % y)^[0] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = ((fun y => if y = 0 then 0 else a % y)^[k] b) := rfl
          have h1 : ((fun y => if y = 0 then 0 else a % y)^[1] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = a % ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
            have := pierceIter4_add a b k 1
            change ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) = ((fun y => if y = 0 then 0 else a % y)^[1] (((fun y => if y = 0 then 0 else a % y)^[k] b))) at this
            rw [← this, pierceIter4_succ_of_pos a b k hxk_pos]
          rw [h0, h1]
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hmem_j := Finset.mem_filter.mp (hall j (by omega))
          have heqj : dnext (k + j) = dj (k + j) := hmem_j.2.2.2.1
          have hpos_j : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
            have := hx_pos_all j (by omega)
            rwa [← pierceIter4_add a b k j] at this
          have hpos_j1 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b) := by
            have := hx_pos_all (j + 1) (by omega)
            rwa [← pierceIter4_add a b k (j + 1)] at this
          have hs0 : ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b) = a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
            rw [show k + (j + 1) = (k + j) + 1 by omega]
            exact pierceIter4_succ_of_pos a b _ hpos_j
          have hs1 : ((fun y => if y = 0 then 0 else a % y)^[k + (j + 2)] b) = a % (a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) := by
            rw [show k + (j + 2) = (k + (j + 1)) + 1 by omega,
              pierceIter4_succ_of_pos a b _ hpos_j1, hs0]
          have hrew1 : ((fun y => if y = 0 then 0 else a % y)^[j] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = ((fun y => if y = 0 then 0 else a % y)^[k + j] b) :=
            (pierceIter4_add a b k j).symm
          have hrew2 : ((fun y => if y = 0 then 0 else a % y)^[j + 1] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
            rw [← pierceIter4_add a b k (j + 1), hs0]
          have hrew3 : ((fun y => if y = 0 then 0 else a % y)^[j + 2] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = a % (a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) := by
            rw [← pierceIter4_add a b k (j + 2), hs1]
          rw [hrew2, hrew3]
          rw [hrew1, hrew2] at hprev
          dsimp only [dnext, dj] at heqj
          rw [heqj, hprev]
      have hres := (pierce_const_jump_q_pow_lt a (((fun y => if y = 0 then 0 else a % y)^[k] b)) (dj k) S_ord
        hS (by omega) (by omega) hx_pos_all hd_const).1
      omega
    obtain ⟨t, ht1, ht_le, ht_not, ht_all⟩ := exists_first_not_mem SplatGlobal k (2 * S_ord) hk_glob hnot_run
    have hxk_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
      by_contra h0; have hx0 : ((fun y => if y = 0 then 0 else a % y)^[k] b) = 0 := by omega
      have hsq := hgood_k.1; simp [hx0] at hsq
    have hq0_ge4 : 4 ≤ a / ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
      have h1 : ((fun y => if y = 0 then 0 else a % y)^[k] b) * 4 ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) := Nat.mul_le_mul_left _ h4KL2
      exact (Nat.le_div_iff_mul_le hxk_pos).mpr (by linarith only [h1, hgood_k.2.1])
    have htiny_t : ∀ j < t, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧
        (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * L < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
      intro j hj
      have hg := (Finset.mem_filter.mp (ht_all j hj)).2.1
      have hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
        by_contra h0; have : ((fun y => if y = 0 then 0 else a % y)^[k + j] b) = 0 := by omega
        have hsq := hg.1; simp [this] at hsq
      have ht0 := hg.2.2 0 (by omega)
      simp only [Nat.add_zero] at ht0
      have hmul : (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * L ≤
          (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) :=
        Nat.mul_le_mul_left _ hKL_ge_L
      exact ⟨hpos, lt_of_le_of_lt hmul ht0⟩
    have hq_dbl := pierce_window_q_lt_two_q0 a b k t L (by omega) hL2 hxk_pos hq0_ge4 htiny_t
    have hxt_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + t] b) := (hq_dbl t (le_refl t)).1
    have hqt_lt : a / ((fun y => if y = 0 then 0 else a % y)^[k + t] b) < 2 * (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) := (hq_dbl t (le_refl t)).2
    -- Prove dj (k + t) = dj k by induction along j ≤ t
    have hdt_eq : dj (k + t) = dj k := by
      have haux : ∀ j ≤ t, dj (k + j) = dj k := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hmem_j := Finset.mem_filter.mp (ht_all j (by omega))
          have heqj : dnext (k + j) = dj (k + j) := hmem_j.2.2.2.1
          have hpj : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := (hq_dbl j (by omega)).1
          have hs0 : ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b) = a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
            rw [show k + (j + 1) = (k + j) + 1 by omega]
            exact pierceIter4_succ_of_pos a b _ hpj
          dsimp only [dj, dnext] at heqj hprev ⊢
          rw [hs0, heqj, hprev]
      exact haux t (le_refl t)
    by_cases hlo_t : a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) ^ r
    · rw [Finset.mem_biUnion]
      refine ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, Finset.mem_image.mpr ⟨k + t, ?_, by omega⟩⟩
      apply Finset.mem_union_right
      have hkt_mem : k + t ∈ Finset.range b :=
        Finset.mem_range.mpr (by have := pierceIter4_add_le_b a b (k + t) hxt_pos; omega)
      have hsq_t : a < (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) ^ 2 :=
        band_lower_implies_sqrt a (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) r (by omega) hr hlo_t
      have hxt_le_xk : ((fun y => if y = 0 then 0 else a % y)^[k + t] b) ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
        pierceIter4_antitone a b k (k + t) (by omega)
      have htop_t : ((fun y => if y = 0 then 0 else a % y)^[k + t] b) * (K * L ^ 2) < a :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hxt_le_xk) hgood_k.2.1
      have hhi_t : (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) ^ (r + 1) ≤ a ^ (r - 1) :=
        le_trans (Nat.pow_le_pow_left hxt_le_xk (r + 1)) hhi_k
      by_cases hdrop_t : ∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + t + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + t + j] b)) * (K * L) <
          ((fun y => if y = 0 then 0 else a % y)^[k + t + j] b)
      · apply Finset.mem_union_right
        have hbig_t : D < dj (k + t) := by rw [hdt_eq]; exact hbig_k
        have hq_ge : a / ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ a / ((fun y => if y = 0 then 0 else a % y)^[k + t] b) :=
          Nat.div_le_div_left hxt_le_xk hxt_pos
        have hplat_t : Nat.factorial (S_ord + 1) * (dj (k + t)) ^ (S_ord + 1) * a ≤
            (a / ((fun y => if y = 0 then 0 else a % y)^[k + t] b)) ^ (S_ord + 2) := by
          rw [hdt_eq]
          exact le_trans hplat_k (Nat.pow_le_pow_left hq_ge (S_ord + 2))
        have hne_t : dnext (k + t) ≠ dj (k + t) := by
          intro heq
          exact ht_not (Finset.mem_filter.mpr ⟨hkt_mem, ⟨hsq_t, htop_t, hdrop_t⟩, hbig_t, heq, hplat_t⟩)
        refine Finset.mem_filter.mpr ⟨hkt_mem, ⟨hsq_t, htop_t, hdrop_t⟩, hbig_t, hne_t, ?_⟩
        intro r' hr'R hr'4 hlo' hhi'
        have hr'_eq : r' = r := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := pow_band_mono_lt a (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) r' r (by omega) hr'4 hlt hhi'
            omega
          · have := pow_band_mono_lt a (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) r r' (by omega) hr hgt hhi_t
            omega
        rw [hr'_eq]
        rw [hdt_eq]
        have h1 : (a / ((fun y => if y = 0 then 0 else a % y)^[k + t] b)) ^ r < (2 * (a / ((fun y => if y = 0 then 0 else a % y)^[k] b))) ^ r :=
          Nat.pow_lt_pow_left hqt_lt (by omega)
        rw [mul_pow] at h1
        have h2 : 2 ^ r * (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r <
            2 ^ r * (2 ^ r * C_r * (dj k) ^ (r * (r - 1) / 2) * a) :=
          Nat.mul_lt_mul_of_pos_left hpass_k (by positivity)
        have h3 : 2 ^ r * (2 ^ r * C_r * (dj k) ^ (r * (r - 1) / 2) * a) =
            4 ^ r * C_r * (dj k) ^ (r * (r - 1) / 2) * a := by
          have h4r : 2 ^ r * 2 ^ r = 4 ^ r := by rw [← mul_pow]; rfl
          calc 2 ^ r * (2 ^ r * C_r * (dj k) ^ (r * (r - 1) / 2) * a)
              = (2 ^ r * 2 ^ r) * C_r * (dj k) ^ (r * (r - 1) / 2) * a := by ring
            _ = 4 ^ r * C_r * (dj k) ^ (r * (r - 1) / 2) * a := by rw [h4r]
        dsimp only [C_r] at h2 h3
        omega
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkt_mem, hxt_pos, hdrop_t⟩)
    · -- Crossed below Band r during [k+1, k+t]!
      have hT1 : 1 ≤ a ^ (r - 2) := Nat.one_le_pow (r - 2) a (by omega)
      obtain ⟨t', ht'1, ht't, ht'mem⟩ :=
        exists_cross_pow_in_window a b k t r (a ^ (r - 2)) ht1 hT1 (by omega) hlo_k (by omega)
      rw [Finset.mem_biUnion]
      refine ⟨t', Finset.mem_Icc.mpr ⟨ht'1, by omega⟩, Finset.mem_image.mpr ⟨k + t', ?_, by omega⟩⟩
      exact Finset.mem_union_left _ ht'mem
  calc SplatBand.card
      ≤ ((Finset.Icc 1 (2 * S_ord)).biUnion (fun t => E.image (fun e => e - t))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ t ∈ Finset.Icc 1 (2 * S_ord), (E.image (fun e => e - t)).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Finset.Icc 1 (2 * S_ord), E.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = (Finset.Icc 1 (2 * S_ord)).card * E.card := by rw [Finset.sum_const, smul_eq_mul]
    _ = (2 * S_ord) * E.card := by rw [Nat.card_Icc, Nat.add_sub_cancel]

-- Layer 3B: Top Sliver Constant-Jump Plateau Collapse (a^(M-2) < x^M, where R ≤ M)
lemma elim_plat_top (a b M R S_ord D K W : ℕ) (ha : 4 ≤ a) (hM : 4 ≤ M) (hRM : R ≤ M)
    (hS : 1 ≤ S_ord) (hD : 1 ≤ D) (hK : 1 ≤ K) (hW : 2 ≤ W) (hL_ge : 8 * S_ord ≤ Nat.log 2 a) :
    let L := Nat.log 2 a
    let Good := fun k =>
      a < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ 2 ∧ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) < a ∧
        ∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) < ((fun y => if y = 0 then 0 else a % y)^[k + j] b)
    let dj := fun k => a / (a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) - a / ((fun y => if y = 0 then 0 else a % y)^[k] b)
    let dnext := fun k => a / (a % (a % ((fun y => if y = 0 then 0 else a % y)^[k] b))) - a / (a % ((fun y => if y = 0 then 0 else a % y)^[k] b))
    let SplatTop := (Finset.range b).filter (fun k =>
      Good k ∧ a ^ (M - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ M ∧
        D < dj k ∧ dnext k = dj k ∧
        Nat.factorial (S_ord + 1) * (dj k) ^ (S_ord + 1) * a ≤ (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (S_ord + 2))
    let Sbad := (Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ¬ (∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) <
          ((fun y => if y = 0 then 0 else a % y)^[k + j] b)))
    let ScrossTop := (Finset.range b).filter (fun e =>
      0 < e ∧ (((fun y => if y = 0 then 0 else a % y)^[e] b)) ^ M ≤ a ^ (M - 2) ∧ a ^ (M - 2) < (((fun y => if y = 0 then 0 else a % y)^[e - 1] b)) ^ M)
    let SH2 := (Finset.range b).filter (fun k =>
      Good k ∧ D < dj k ∧ dnext k ≠ dj k ∧
        (∀ r' < R, 4 ≤ r' → a ^ (r' - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r' →
          (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r' + 1) ≤ a ^ (r' - 1) →
          (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r' <
            4 ^ r' * (2 * r') ^ (r' * (r' + 1) / 2) * (dj k) ^ (r' * (r' - 1) / 2) * a))
    SplatTop.card ≤ (2 * S_ord) * (ScrossTop ∪ (Sbad ∪ SH2)).card := by
  dsimp only
  set L := Nat.log 2 a
  let Good : ℕ → Prop := fun k =>
    a < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ 2 ∧ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) < a ∧
      ∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) < ((fun y => if y = 0 then 0 else a % y)^[k + j] b)
  let dj : ℕ → ℕ := fun k => a / (a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) - a / ((fun y => if y = 0 then 0 else a % y)^[k] b)
  let dnext : ℕ → ℕ := fun k => a / (a % (a % ((fun y => if y = 0 then 0 else a % y)^[k] b))) - a / (a % ((fun y => if y = 0 then 0 else a % y)^[k] b))
  let SplatGlobal := (Finset.range b).filter (fun k =>
    Good k ∧ D < dj k ∧ dnext k = dj k ∧
      Nat.factorial (S_ord + 1) * (dj k) ^ (S_ord + 1) * a ≤ (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (S_ord + 2))
  let SplatTop := (Finset.range b).filter (fun k =>
    Good k ∧ a ^ (M - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ M ∧
      D < dj k ∧ dnext k = dj k ∧
      Nat.factorial (S_ord + 1) * (dj k) ^ (S_ord + 1) * a ≤ (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (S_ord + 2))
  let Sbad := (Finset.range b).filter (fun k =>
    0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
      ¬ (∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) <
        ((fun y => if y = 0 then 0 else a % y)^[k + j] b)))
  let ScrossTop := (Finset.range b).filter (fun e =>
    0 < e ∧ (((fun y => if y = 0 then 0 else a % y)^[e] b)) ^ M ≤ a ^ (M - 2) ∧ a ^ (M - 2) < (((fun y => if y = 0 then 0 else a % y)^[e - 1] b)) ^ M)
  let SH2 := (Finset.range b).filter (fun k =>
    Good k ∧ D < dj k ∧ dnext k ≠ dj k ∧
      (∀ r' < R, 4 ≤ r' → a ^ (r' - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r' →
        (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r' + 1) ≤ a ^ (r' - 1) →
        (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r' <
          4 ^ r' * (2 * r') ^ (r' * (r' + 1) / 2) * (dj k) ^ (r' * (r' - 1) / 2) * a))
  let E := ScrossTop ∪ (Sbad ∪ SH2)
  change SplatTop.card ≤ (2 * S_ord) * E.card
  have hL2 : 2 ≤ L := by omega
  have hKL_ge_L : L ≤ K * L := Nat.le_mul_of_pos_left L hK
  have h4KL2 : 4 ≤ K * L ^ 2 := by
    have hL2_ge4 : 4 ≤ L ^ 2 := by nlinarith only [hL2]
    exact le_trans hL2_ge4 (Nat.le_mul_of_pos_left (L ^ 2) hK)
  have hsub : SplatTop ⊆ (Finset.Icc 1 (2 * S_ord)).biUnion (fun t => E.image (fun e => e - t)) := by
    intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkb, hgood_k, htopM_k, hbig_k, heq_k, hplat_k⟩
    have hk_glob : k ∈ SplatGlobal :=
      Finset.mem_filter.mpr ⟨hkb, hgood_k, hbig_k, heq_k, hplat_k⟩
    have hnot_run : ¬ ∀ j ≤ 2 * S_ord, k + j ∈ SplatGlobal := by
      intro hall
      have hxk_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
        by_contra h0; have hx0 : ((fun y => if y = 0 then 0 else a % y)^[k] b) = 0 := by omega
        have hsq := hgood_k.1; simp [hx0] at hsq
      have hq0_ge4 : 4 ≤ a / ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
        have h1 : ((fun y => if y = 0 then 0 else a % y)^[k] b) * 4 ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) := Nat.mul_le_mul_left _ h4KL2
        exact (Nat.le_div_iff_mul_le hxk_pos).mpr (by linarith only [h1, hgood_k.2.1])
      have hx_pos_all : ∀ j ≤ 2 * S_ord + 1, 0 < ((fun y => if y = 0 then 0 else a % y)^[j] (((fun y => if y = 0 then 0 else a % y)^[k] b))) := by
        intro j hj
        have hrew : ((fun y => if y = 0 then 0 else a % y)^[j] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = ((fun y => if y = 0 then 0 else a % y)^[k + j] b) :=
          (pierceIter4_add a b k j).symm
        rw [hrew]
        by_cases hj1 : j ≤ 2 * S_ord
        · have hg := (Finset.mem_filter.mp (hall j hj1)).2.1
          by_contra h0; have : ((fun y => if y = 0 then 0 else a % y)^[k + j] b) = 0 := by omega
          have hsq := hg.1; simp [this] at hsq
        · have hj2 : j = 2 * S_ord + 1 := by omega
          subst hj2
          have hg := (Finset.mem_filter.mp (hall (2 * S_ord) (le_refl _))).2.1
          have hp0 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + 2 * S_ord] b) := by
            by_contra h0; have : ((fun y => if y = 0 then 0 else a % y)^[k + 2 * S_ord] b) = 0 := by omega
            have hsq := hg.1; simp [this] at hsq
          have ht0 := hg.2.2 0 (by omega)
          simp only [Nat.add_zero] at ht0
          rw [show k + (2 * S_ord + 1) = (k + 2 * S_ord) + 1 by omega,
            pierceIter4_succ_of_pos a b _ hp0]
          by_contra h0
          have hz : a % ((fun y => if y = 0 then 0 else a % y)^[k + 2 * S_ord] b) = 0 := by omega
          rw [hz, Nat.sub_zero] at ht0
          have : ((fun y => if y = 0 then 0 else a % y)^[k + 2 * S_ord] b) * 1 ≤ ((fun y => if y = 0 then 0 else a % y)^[k + 2 * S_ord] b) * (K * L) :=
            Nat.mul_le_mul_left _ (by omega)
          omega
      have hd_const : ∀ j < 2 * S_ord + 1,
          a / ((fun y => if y = 0 then 0 else a % y)^[j + 1] (((fun y => if y = 0 then 0 else a % y)^[k] b))) - a / ((fun y => if y = 0 then 0 else a % y)^[j] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = dj k := by
        intro j
        induction j with
        | zero =>
          intro _
          have h0 : ((fun y => if y = 0 then 0 else a % y)^[0] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = ((fun y => if y = 0 then 0 else a % y)^[k] b) := rfl
          have h1 : ((fun y => if y = 0 then 0 else a % y)^[1] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = a % ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
            have := pierceIter4_add a b k 1
            change ((fun y => if y = 0 then 0 else a % y)^[k + 1] b) = ((fun y => if y = 0 then 0 else a % y)^[1] (((fun y => if y = 0 then 0 else a % y)^[k] b))) at this
            rw [← this, pierceIter4_succ_of_pos a b k hxk_pos]
          rw [h0, h1]
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hmem_j := Finset.mem_filter.mp (hall j (by omega))
          have heqj : dnext (k + j) = dj (k + j) := hmem_j.2.2.2.1
          have hpos_j : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
            have := hx_pos_all j (by omega)
            rwa [← pierceIter4_add a b k j] at this
          have hpos_j1 : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b) := by
            have := hx_pos_all (j + 1) (by omega)
            rwa [← pierceIter4_add a b k (j + 1)] at this
          have hs0 : ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b) = a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
            rw [show k + (j + 1) = (k + j) + 1 by omega]
            exact pierceIter4_succ_of_pos a b _ hpos_j
          have hs1 : ((fun y => if y = 0 then 0 else a % y)^[k + (j + 2)] b) = a % (a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) := by
            rw [show k + (j + 2) = (k + (j + 1)) + 1 by omega,
              pierceIter4_succ_of_pos a b _ hpos_j1, hs0]
          have hrew1 : ((fun y => if y = 0 then 0 else a % y)^[j] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = ((fun y => if y = 0 then 0 else a % y)^[k + j] b) :=
            (pierceIter4_add a b k j).symm
          have hrew2 : ((fun y => if y = 0 then 0 else a % y)^[j + 1] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
            rw [← pierceIter4_add a b k (j + 1), hs0]
          have hrew3 : ((fun y => if y = 0 then 0 else a % y)^[j + 2] (((fun y => if y = 0 then 0 else a % y)^[k] b))) = a % (a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) := by
            rw [← pierceIter4_add a b k (j + 2), hs1]
          rw [hrew2, hrew3]
          rw [hrew1, hrew2] at hprev
          dsimp only [dnext, dj] at heqj
          rw [heqj, hprev]
      have hres := (pierce_const_jump_q_pow_lt a (((fun y => if y = 0 then 0 else a % y)^[k] b)) (dj k) S_ord
        hS (by omega) (by omega) hx_pos_all hd_const).1
      omega
    obtain ⟨t, ht1, ht_le, ht_not, ht_all⟩ := exists_first_not_mem SplatGlobal k (2 * S_ord) hk_glob hnot_run
    have hxk_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
      by_contra h0; have hx0 : ((fun y => if y = 0 then 0 else a % y)^[k] b) = 0 := by omega
      have hsq := hgood_k.1; simp [hx0] at hsq
    have hq0_ge4 : 4 ≤ a / ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
      have h1 : ((fun y => if y = 0 then 0 else a % y)^[k] b) * 4 ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) := Nat.mul_le_mul_left _ h4KL2
      exact (Nat.le_div_iff_mul_le hxk_pos).mpr (by linarith only [h1, hgood_k.2.1])
    have htiny_t : ∀ j < t, 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) ∧
        (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * L < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
      intro j hj
      have hg := (Finset.mem_filter.mp (ht_all j hj)).2.1
      have hpos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
        by_contra h0; have : ((fun y => if y = 0 then 0 else a % y)^[k + j] b) = 0 := by omega
        have hsq := hg.1; simp [this] at hsq
      have ht0 := hg.2.2 0 (by omega)
      simp only [Nat.add_zero] at ht0
      have hmul : (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * L ≤
          (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) :=
        Nat.mul_le_mul_left _ hKL_ge_L
      exact ⟨hpos, lt_of_le_of_lt hmul ht0⟩
    have hq_dbl := pierce_window_q_lt_two_q0 a b k t L (by omega) hL2 hxk_pos hq0_ge4 htiny_t
    have hxt_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + t] b) := (hq_dbl t (le_refl t)).1
    have hdt_eq : dj (k + t) = dj k := by
      have haux : ∀ j ≤ t, dj (k + j) = dj k := by
        intro j
        induction j with
        | zero => intro _; simp
        | succ j ih =>
          intro hj
          have hprev := ih (by omega)
          have hmem_j := Finset.mem_filter.mp (ht_all j (by omega))
          have heqj : dnext (k + j) = dj (k + j) := hmem_j.2.2.2.1
          have hpj : 0 < ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := (hq_dbl j (by omega)).1
          have hs0 : ((fun y => if y = 0 then 0 else a % y)^[k + (j + 1)] b) = a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b) := by
            rw [show k + (j + 1) = (k + j) + 1 by omega]
            exact pierceIter4_succ_of_pos a b _ hpj
          dsimp only [dj, dnext] at heqj hprev ⊢
          rw [hs0, heqj, hprev]
      exact haux t (le_refl t)
    by_cases htopM_t : a ^ (M - 2) < (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) ^ M
    · rw [Finset.mem_biUnion]
      refine ⟨t, Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, Finset.mem_image.mpr ⟨k + t, ?_, by omega⟩⟩
      apply Finset.mem_union_right
      have hkt_mem : k + t ∈ Finset.range b :=
        Finset.mem_range.mpr (by have := pierceIter4_add_le_b a b (k + t) hxt_pos; omega)
      have hsq_t : a < (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) ^ 2 :=
        band_lower_implies_sqrt a (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) M (by omega) hM htopM_t
      have hxt_le_xk : ((fun y => if y = 0 then 0 else a % y)^[k + t] b) ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) :=
        pierceIter4_antitone a b k (k + t) (by omega)
      have htop_t : ((fun y => if y = 0 then 0 else a % y)^[k + t] b) * (K * L ^ 2) < a :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hxt_le_xk) hgood_k.2.1
      by_cases hdrop_t : ∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + t + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + t + j] b)) * (K * L) <
          ((fun y => if y = 0 then 0 else a % y)^[k + t + j] b)
      · apply Finset.mem_union_right
        have hbig_t : D < dj (k + t) := by rw [hdt_eq]; exact hbig_k
        have hq_ge : a / ((fun y => if y = 0 then 0 else a % y)^[k] b) ≤ a / ((fun y => if y = 0 then 0 else a % y)^[k + t] b) :=
          Nat.div_le_div_left hxt_le_xk hxt_pos
        have hplat_t : Nat.factorial (S_ord + 1) * (dj (k + t)) ^ (S_ord + 1) * a ≤
            (a / ((fun y => if y = 0 then 0 else a % y)^[k + t] b)) ^ (S_ord + 2) := by
          rw [hdt_eq]
          exact le_trans hplat_k (Nat.pow_le_pow_left hq_ge (S_ord + 2))
        have hne_t : dnext (k + t) ≠ dj (k + t) := by
          intro heq
          exact ht_not (Finset.mem_filter.mpr ⟨hkt_mem, ⟨hsq_t, htop_t, hdrop_t⟩, hbig_t, heq, hplat_t⟩)
        refine Finset.mem_filter.mpr ⟨hkt_mem, ⟨hsq_t, htop_t, hdrop_t⟩, hbig_t, hne_t, ?_⟩
        intro r' hr'R hr'4 _ hhi'
        -- Impossible: r' < R ≤ M and x^(r'+1) ≤ a^(r'-1) implies x^M ≤ a^(M-2)!
        have := pow_band_mono_lt a (((fun y => if y = 0 then 0 else a % y)^[k + t] b)) r' M (by omega) hr'4 (by omega) hhi'
        omega
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkt_mem, hxt_pos, hdrop_t⟩)
    · have hT1 : 1 ≤ a ^ (M - 2) := Nat.one_le_pow (M - 2) a (by omega)
      obtain ⟨t', ht'1, ht't, ht'mem⟩ :=
        exists_cross_pow_in_window a b k t M (a ^ (M - 2)) ht1 hT1 (by omega) htopM_k (by omega)
      rw [Finset.mem_biUnion]
      refine ⟨t', Finset.mem_Icc.mpr ⟨ht'1, by omega⟩, Finset.mem_image.mpr ⟨k + t', ?_, by omega⟩⟩
      exact Finset.mem_union_left _ ht'mem
  calc SplatTop.card
      ≤ ((Finset.Icc 1 (2 * S_ord)).biUnion (fun t => E.image (fun e => e - t))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ t ∈ Finset.Icc 1 (2 * S_ord), (E.image (fun e => e - t)).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ Finset.Icc 1 (2 * S_ord), E.card := Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ = (Finset.Icc 1 (2 * S_ord)).card * E.card := by rw [Finset.sum_const, smul_eq_mul]
    _ = (2 * S_ord) * E.card := by rw [Nat.card_Icc, Nat.add_sub_cancel]


-- Final assembly theorem for OMA.R_mo_164129_R1_H2_R1

theorem main : H1 → H2 → H3 → OMA.R_mo_164129_R1.H2 := by
  intro hH1
  rintro ⟨R, hR4, D2, hD2, K2, hK2, W2, hW2, C2, hC2⟩
  rintro ⟨S_ord, hS1, D3, hD3, K3, hK3, W3, hW3, C3, hC3⟩
  set D := max D2 D3
  have hD1 : 1 ≤ D := le_trans hD2 (le_max_left D2 D3)
  obtain ⟨m, hm2, K1, hK1, W1, hW1, C1, hC1⟩ := hH1 D hD1
  set K := max K1 (max K2 K3)
  have hK1_le : K1 ≤ K := le_max_left _ _
  have hK2_le : K2 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hK3_le : K3 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hK_ge1 : 1 ≤ K := le_trans hK1 hK1_le
  set W := max 2 (max W1 (max W2 W3))
  have hW_ge2 : 2 ≤ W := le_max_left _ _
  have hW1_le : W1 ≤ W := le_trans (le_max_left _ _) (le_max_right _ _)
  have hW2_le : W2 ≤ W := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hW3_le : W3 ≤ W := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  set M := max R (2 * m)
  have hRM : R ≤ M := le_max_left _ _
  have h2mM : 2 * m ≤ M := le_max_right _ _
  have hM4 : 4 ≤ M := le_trans hR4 hRM
  set BM := 4 ^ M * (2 * M) ^ (M * (M + 1) / 2) * D ^ (M * (M - 1) / 2)
  set A0 := max (2 ^ (max (8 * M) (8 * S_ord))) (BM ^ (M + 1))
  set B := 1 + 2 * W * K + C2 + C3 + 2 * S_ord * (1 + 2 * W * K + C2)
  set C_final := A0 + K + 2 * W * K + C1 + C2 + C3 + B + M * (2 * M + 1) * B
  refine ⟨C_final, ?_⟩
  intro a b ha hb1 hba
  set L := Nat.log 2 a
  have hL2 : 2 ≤ L := by
    have : Nat.log 2 (2 ^ 2) ≤ Nat.log 2 a := Nat.log_mono_right (by omega)
    rw [Nat.log_pow (by decide : 1 < 2) 2] at this
    exact this
  have hLsq1 : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L (by omega)
  let S := (Finset.range b).filter (fun k =>
    a < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ 2 ∧ ((fun y => if y = 0 then 0 else a % y)^[k] b) * L ^ 2 < a ∧
      (((fun y => if y = 0 then 0 else a % y)^[k] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) * L < ((fun y => if y = 0 then 0 else a % y)^[k] b))
  change S.card ≤ C_final * L ^ 2
  by_cases ha_small : a < A0
  · have hSb : S.card ≤ b := le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
    have hA0_le : A0 ≤ A0 * L ^ 2 := Nat.le_mul_of_pos_right A0 (by omega)
    have hC_le : A0 * L ^ 2 ≤ C_final * L ^ 2 := Nat.mul_le_mul_right _ (by omega)
    omega
  · have hA0_le : A0 ≤ a := by omega
    have hL_ge_max : max (8 * M) (8 * S_ord) ≤ L := by
      have hpow : 2 ^ (max (8 * M) (8 * S_ord)) ≤ a := le_trans (le_max_left _ _) hA0_le
      have hlog := Nat.log_mono_right (b := 2) hpow
      rw [Nat.log_pow (by decide : 1 < 2)] at hlog
      exact hlog
    have hL_ge_8M : 8 * M ≤ L := le_trans (le_max_left _ _) hL_ge_max
    have hL_ge_8S : 8 * S_ord ≤ L := le_trans (le_max_right _ _) hL_ge_max
    have hBM_le_a : BM ^ (M + 1) ≤ a := le_trans (le_max_right _ _) hA0_le
    let Good : ℕ → Prop := fun k =>
      a < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ 2 ∧ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) < a ∧
        ∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) < ((fun y => if y = 0 then 0 else a % y)^[k + j] b)
    let dj : ℕ → ℕ := fun k => a / (a % ((fun y => if y = 0 then 0 else a % y)^[k] b)) - a / ((fun y => if y = 0 then 0 else a % y)^[k] b)
    let dnext : ℕ → ℕ := fun k => a / (a % (a % ((fun y => if y = 0 then 0 else a % y)^[k] b))) - a / (a % ((fun y => if y = 0 then 0 else a % y)^[k] b))
    let Sarch := (Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧ a ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2))
    let Sbad := (Finset.range b).filter (fun k =>
      0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) ∧
        ¬ (∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) <
          ((fun y => if y = 0 then 0 else a % y)^[k + j] b)))
    let SH1 := (Finset.range b).filter (fun k =>
      Good k ∧ a ^ (m - 1) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ m ∧ dj k ≤ D)
    let SH2 := (Finset.range b).filter (fun k =>
      Good k ∧ D < dj k ∧ dnext k ≠ dj k ∧
        (∀ r' < R, 4 ≤ r' → a ^ (r' - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r' →
          (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r' + 1) ≤ a ^ (r' - 1) →
          (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r' <
            4 ^ r' * (2 * r') ^ (r' * (r' + 1) / 2) * (dj k) ^ (r' * (r' - 1) / 2) * a))
    let SH3 := (Finset.range b).filter (fun k =>
      Good k ∧ D < dj k ∧ dnext k = dj k ∧
        (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (S_ord + 2) < Nat.factorial (S_ord + 1) * (dj k) ^ (S_ord + 1) * a)
    let SplatTop := (Finset.range b).filter (fun k =>
      Good k ∧ a ^ (M - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ M ∧
        D < dj k ∧ dnext k = dj k ∧
        Nat.factorial (S_ord + 1) * (dj k) ^ (S_ord + 1) * a ≤ (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (S_ord + 2))
    let Shankel : ℕ → Finset ℕ := fun r =>
      let C_r := (2 * r) ^ (r * (r + 1) / 2)
      (Finset.range b).filter (fun k =>
        Good k ∧ a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r ∧ (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r + 1) ≤ a ^ (r - 1) ∧
          2 ^ r * C_r * (dj k) ^ (r * (r - 1) / 2) * a ≤ (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r)
    let Spass : ℕ → Finset ℕ := fun r =>
      let C_r := (2 * r) ^ (r * (r + 1) / 2)
      (Finset.range b).filter (fun k =>
        Good k ∧ a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r ∧ (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r + 1) ≤ a ^ (r - 1) ∧
          (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r < 2 ^ r * C_r * (dj k) ^ (r * (r - 1) / 2) * a)
    let Sbands := (Finset.Ico 4 M).biUnion (fun r => Shankel r ∪ Spass r)
    -- Step 1: Cover S by Sarch ∪ Sbad ∪ SH1 ∪ SH2 ∪ SH3 ∪ SplatTop ∪ Sbands
    have hcover : S ⊆ Sarch ∪ (Sbad ∪ (SH1 ∪ (SH2 ∪ (SH3 ∪ (SplatTop ∪ Sbands))))) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkb, hsq, _, _⟩
      have hxk_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
        by_contra h0; have : ((fun y => if y = 0 then 0 else a % y)^[k] b) = 0 := by omega
        simp [this] at hsq
      by_cases harch : a ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkb, hxk_pos, harch⟩)
      · apply Finset.mem_union_right
        have htopK : ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) < a := by omega
        by_cases hdrop : ∀ j < W, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) <
            ((fun y => if y = 0 then 0 else a % y)^[k + j] b)
        · apply Finset.mem_union_right
          have hgood : Good k := ⟨hsq, htopK, hdrop⟩
          rcases band_partition_exhaustive a (((fun y => if y = 0 then 0 else a % y)^[k] b)) M hM4 hsq with ⟨r, hr, hlo, hhi⟩ | htopM
          · apply Finset.mem_union_right
            apply Finset.mem_union_right
            apply Finset.mem_union_right
            apply Finset.mem_union_right
            rw [Finset.mem_biUnion]
            refine ⟨r, hr, ?_⟩
            by_cases hhk : 2 ^ r * (2 * r) ^ (r * (r + 1) / 2) * (dj k) ^ (r * (r - 1) / 2) * a ≤
                (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkb, hgood, hlo, hhi, hhk⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hkb, hgood, hlo, hhi, by omega⟩)
          · by_cases hsm : dj k ≤ D
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨hkb, hgood, top_sliver_imp_m a (((fun y => if y = 0 then 0 else a % y)^[k] b)) M m (by omega) hm2 h2mM htopM, hsm⟩)
            · apply Finset.mem_union_right
              have hbig : D < dj k := by omega
              by_cases heq : dnext k = dj k
              · apply Finset.mem_union_right
                by_cases hpl : (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (S_ord + 2) <
                    Nat.factorial (S_ord + 1) * (dj k) ^ (S_ord + 1) * a
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkb, hgood, hbig, heq, hpl⟩)
                · apply Finset.mem_union_right
                  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkb, hgood, htopM, hbig, heq, by omega⟩)
              · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkb, hgood, hbig, heq, ?_⟩)
                intro r' hr'R hr'4 _ hhi'
                have := pow_band_mono_lt a (((fun y => if y = 0 then 0 else a % y)^[k] b)) r' M (by omega) hr'4 (by omega) hhi'
                omega
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkb, hxk_pos, hdrop⟩)
    -- Step 2: Bound each global component
    have hc_arch : Sarch.card ≤ K * L ^ 2 := card_top_archimedean_le a b K hba
    have hc_bad : Sbad.card ≤ 2 * W * K * L ^ 2 := card_bad_drop_W_le a b K W ha hb1 hba hK_ge1
    have hc_H1 : SH1.card ≤ C1 * L ^ 2 := by
      have hsub : SH1 ⊆ (Finset.range b).filter (fun k =>
          a ^ (m - 1) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ m ∧ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K1 * L ^ 2) < a ∧
            (∀ j < W1, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K1 * L) <
              ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) ∧
            dj k ≤ D) := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkb, ⟨_, htopK, hdrop⟩, hm_k, hsm⟩
        refine Finset.mem_filter.mpr ⟨hkb, hm_k, ?_, ?_, hsm⟩
        · have : ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K1 * L ^ 2) ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK1_le)
          omega
        · intro j hj
          have ht := hdrop j (lt_of_lt_of_le hj hW1_le)
          have hmul : (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K1 * L) ≤
              (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK1_le)
          omega
      exact le_trans (Finset.card_le_card hsub) (hC1 a b ha hb1 hba)
    have hc_H2 : SH2.card ≤ C2 * L ^ 2 := by
      have hsub : SH2 ⊆ (Finset.range b).filter (fun k =>
          a < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ 2 ∧ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K2 * L ^ 2) < a ∧
            (∀ j < W2, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K2 * L) <
              ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) ∧
            D2 < dj k ∧ dnext k ≠ dj k ∧
            (∀ r' < R, 4 ≤ r' → a ^ (r' - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r' →
              (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r' + 1) ≤ a ^ (r' - 1) →
              (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r' <
                4 ^ r' * (2 * r') ^ (r' * (r' + 1) / 2) * (dj k) ^ (r' * (r' - 1) / 2) * a)) := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkb, ⟨hsq, htopK, hdrop⟩, hbig, hne, hband⟩
        have hD2_le : D2 ≤ D := le_max_left D2 D3
        refine Finset.mem_filter.mpr ⟨hkb, hsq, ?_, ?_, by omega, hne, hband⟩
        · have : ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K2 * L ^ 2) ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK2_le)
          omega
        · intro j hj
          have ht := hdrop j (lt_of_lt_of_le hj hW2_le)
          have hmul : (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K2 * L) ≤
              (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK2_le)
          omega
      exact le_trans (Finset.card_le_card hsub) (hC2 a b ha hb1 hba)
    have hc_H3 : SH3.card ≤ C3 * L ^ 2 := by
      have hsub : SH3 ⊆ (Finset.range b).filter (fun k =>
          a < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ 2 ∧ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K3 * L ^ 2) < a ∧
            (∀ j < W3, (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K3 * L) <
              ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) ∧
            D3 < dj k ∧ dnext k = dj k ∧
            (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (S_ord + 2) < Nat.factorial (S_ord + 1) * (dj k) ^ (S_ord + 1) * a) := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkb, ⟨hsq, htopK, hdrop⟩, hbig, heq, hpl⟩
        have hD3_le : D3 ≤ D := le_max_right D2 D3
        refine Finset.mem_filter.mpr ⟨hkb, hsq, ?_, ?_, by omega, heq, hpl⟩
        · have : ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K3 * L ^ 2) ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK3_le)
          omega
        · intro j hj
          have ht := hdrop j (lt_of_lt_of_le hj hW3_le)
          have hmul : (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K3 * L) ≤
              (((fun y => if y = 0 then 0 else a % y)^[k + j] b) - a % ((fun y => if y = 0 then 0 else a % y)^[k + j] b)) * (K * L) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK3_le)
          omega
      exact le_trans (Finset.card_le_card hsub) (hC3 a b ha hb1 hba)
    -- Step 3: Bound SplatTop
    have hc_platTop : SplatTop.card ≤ B * L ^ 2 := by
      have hpt := elim_plat_top a b M R S_ord D K W ha hM4 hRM hS1 hD1 hK_ge1 hW_ge2 hL_ge_8S
      let ScrossTop := (Finset.range b).filter (fun e =>
        0 < e ∧ (((fun y => if y = 0 then 0 else a % y)^[e] b)) ^ M ≤ a ^ (M - 2) ∧ a ^ (M - 2) < (((fun y => if y = 0 then 0 else a % y)^[e - 1] b)) ^ M)
      have hc_ct : ScrossTop.card ≤ 1 := card_cross_pow_le_one a b M (a ^ (M - 2))
      have hc_E : (ScrossTop ∪ (Sbad ∪ SH2)).card ≤ (1 + 2 * W * K + C2) * L ^ 2 := by
        have u1 := Finset.card_union_le ScrossTop (Sbad ∪ SH2)
        have u2 := Finset.card_union_le Sbad SH2
        have hsum : L ^ 2 + 2 * W * K * L ^ 2 + C2 * L ^ 2 = (1 + 2 * W * K + C2) * L ^ 2 := by ring
        omega
      have h1 : SplatTop.card ≤ (2 * S_ord) * ((1 + 2 * W * K + C2) * L ^ 2) :=
        le_trans hpt (Nat.mul_le_mul_left (2 * S_ord) hc_E)
      have h2 : (2 * S_ord) * ((1 + 2 * W * K + C2) * L ^ 2) =
          (2 * S_ord * (1 + 2 * W * K + C2)) * L ^ 2 := by ring
      have h3 : (2 * S_ord * (1 + 2 * W * K + C2)) * L ^ 2 ≤ B * L ^ 2 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    -- Step 4: Bound each band r ∈ Ico 4 M
    have hc_band_each : ∀ r ∈ Finset.Ico 4 M, (Shankel r ∪ Spass r).card ≤ (2 * M + 1) * B * L ^ 2 := by
      intro r hr
      rcases Finset.mem_Ico.mp hr with ⟨hr4, hrM⟩
      set C_r := (2 * r) ^ (r * (r + 1) / 2)
      let Scross := (Finset.range b).filter (fun e =>
        0 < e ∧ (((fun y => if y = 0 then 0 else a % y)^[e] b)) ^ r ≤ a ^ (r - 2) ∧ a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[e - 1] b)) ^ r)
      have hc_cr : Scross.card ≤ 1 := card_cross_pow_le_one a b r (a ^ (r - 2))
      let SplatBand := (Finset.range b).filter (fun k =>
        Good k ∧ a ^ (r - 2) < (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r ∧ (((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (r + 1) ≤ a ^ (r - 1) ∧
          (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ r < 2 ^ r * C_r * (dj k) ^ (r * (r - 1) / 2) * a ∧
          D < dj k ∧ dnext k = dj k ∧
          Nat.factorial (S_ord + 1) * (dj k) ^ (S_ord + 1) * a ≤ (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (S_ord + 2))
      -- Bound SplatBand
      have hc_pb : SplatBand.card ≤ 2 * S_ord * (1 + 2 * W * K + C2) * L ^ 2 := by
        have hpb := elim_plat_band a b r R S_ord D K W ha hr4 hS1 hD1 hK_ge1 hW_ge2 hL_ge_8S
        have hc_E : (Scross ∪ (Sbad ∪ SH2)).card ≤ (1 + 2 * W * K + C2) * L ^ 2 := by
          have u1 := Finset.card_union_le Scross (Sbad ∪ SH2)
          have u2 := Finset.card_union_le Sbad SH2
          have hsum : L ^ 2 + 2 * W * K * L ^ 2 + C2 * L ^ 2 = (1 + 2 * W * K + C2) * L ^ 2 := by ring
          omega
        have h1 : SplatBand.card ≤ (2 * S_ord) * ((1 + 2 * W * K + C2) * L ^ 2) :=
          le_trans hpb (Nat.mul_le_mul_left (2 * S_ord) hc_E)
        have h2 : 2 * S_ord * ((1 + 2 * W * K + C2) * L ^ 2) =
            2 * S_ord * (1 + 2 * W * K + C2) * L ^ 2 := by ring
        omega
      -- Every k ∈ Spass r has D < dj k (via band_q_pow_gt_threshold!)
      have hpass_sub : Spass r ⊆ SH2 ∪ (SH3 ∪ SplatBand) := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkb, hgood, hlo, hhi, hpass⟩
        have hxk_pos : 0 < ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
          by_contra h0; have : ((fun y => if y = 0 then 0 else a % y)^[k] b) = 0 := by omega
          have hsq := hgood.1; simp [this] at hsq
        have hq1 : 1 ≤ a / ((fun y => if y = 0 then 0 else a % y)^[k] b) := by
          have htop := hgood.2.1
          have h1 : ((fun y => if y = 0 then 0 else a % y)^[k] b) * 1 ≤ ((fun y => if y = 0 then 0 else a % y)^[k] b) * (K * L ^ 2) :=
            Nat.mul_le_mul_left _ (by nlinarith only [hK_ge1, hLsq1])
          exact (Nat.le_div_iff_mul_le hxk_pos).mpr (by omega)
        -- Show (2^r * K_r)^(r+1) ≤ BM^(M+1) ≤ a
        set K_r := 2 ^ r * C_r * D ^ (r * (r - 1) / 2)
        have hKr_le_BM : 2 ^ r * K_r ≤ BM := by
          have h4r : 2 ^ r * 2 ^ r = 4 ^ r := by rw [← mul_pow]; rfl
          have h4le : 4 ^ r ≤ 4 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
          have hCr_le : C_r ≤ (2 * M) ^ (M * (M + 1) / 2) := by
            have h1 : (2 * r) ^ (r * (r + 1) / 2) ≤ (2 * M) ^ (r * (r + 1) / 2) :=
              Nat.pow_le_pow_left (by omega) _
            have hexp : r * (r + 1) / 2 ≤ M * (M + 1) / 2 :=
              Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
            have h2 : (2 * M) ^ (r * (r + 1) / 2) ≤ (2 * M) ^ (M * (M + 1) / 2) :=
              Nat.pow_le_pow_right (by omega) hexp
            exact le_trans h1 h2
          have hDr_le : D ^ (r * (r - 1) / 2) ≤ D ^ (M * (M - 1) / 2) := by
            have hexp : r * (r - 1) / 2 ≤ M * (M - 1) / 2 :=
              Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
            exact Nat.pow_le_pow_right hD1 hexp
          calc 2 ^ r * K_r
              = (2 ^ r * 2 ^ r) * C_r * D ^ (r * (r - 1) / 2) := by dsimp only [K_r]; ring
            _ = 4 ^ r * C_r * D ^ (r * (r - 1) / 2) := by rw [h4r]
            _ ≤ 4 ^ M * (2 * M) ^ (M * (M + 1) / 2) * D ^ (M * (M - 1) / 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul h4le hCr_le) hDr_le
        have ha_ge_r : (2 ^ r * K_r) ^ (r + 1) ≤ a := by
          have h1 : (2 ^ r * K_r) ^ (r + 1) ≤ BM ^ (r + 1) := Nat.pow_le_pow_left hKr_le_BM _
          have hBM0 : 0 < BM := by dsimp only [BM]; positivity
          have hBM1 : 1 ≤ BM := by omega
          have h2 : BM ^ (r + 1) ≤ BM ^ (M + 1) := Nat.pow_le_pow_right hBM1 (by omega)
          exact le_trans (le_trans h1 h2) hBM_le_a
        have hq_gt_Kr := band_q_pow_gt_threshold a (((fun y => if y = 0 then 0 else a % y)^[k] b)) r K_r hr4 hxk_pos hq1 hhi ha_ge_r
        have hbig : D < dj k := by
          by_contra hle
          have hpow : (dj k) ^ (r * (r - 1) / 2) ≤ D ^ (r * (r - 1) / 2) :=
            Nat.pow_le_pow_left (by omega) _
          have hmul : 2 ^ r * C_r * (dj k) ^ (r * (r - 1) / 2) * a ≤ K_r * a :=
            Nat.mul_le_mul_right a (Nat.mul_le_mul_left (2 ^ r * C_r) hpow)
          dsimp only [C_r] at hmul
          omega
        by_cases heq : dnext k = dj k
        · apply Finset.mem_union_right
          by_cases hpl : (a / ((fun y => if y = 0 then 0 else a % y)^[k] b)) ^ (S_ord + 2) <
              Nat.factorial (S_ord + 1) * (dj k) ^ (S_ord + 1) * a
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkb, hgood, hbig, heq, hpl⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hkb, hgood, hlo, hhi, hpass, hbig, heq, by omega⟩)
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hkb, hgood, hbig, heq, ?_⟩)
          intro r' hr'R hr'4 hlo' hhi'
          have hr'_eq : r' = r := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have := pow_band_mono_lt a (((fun y => if y = 0 then 0 else a % y)^[k] b)) r' r (by omega) hr'4 hlt hhi'
              omega
            · have := pow_band_mono_lt a (((fun y => if y = 0 then 0 else a % y)^[k] b)) r r' (by omega) hr4 hgt hhi
              omega
          rw [hr'_eq]
          have h2le4 : 2 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by decide) r
          have hmul : 2 ^ r * C_r * (dj k) ^ (r * (r - 1) / 2) * a ≤
              4 ^ r * C_r * (dj k) ^ (r * (r - 1) / 2) * a :=
            Nat.mul_le_mul_right a (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right C_r h2le4))
          dsimp only [C_r] at hpass hmul
          omega
      have hc_pass : (Spass r).card ≤ (C2 + C3 + 2 * S_ord * (1 + 2 * W * K + C2)) * L ^ 2 := by
        have h0 := Finset.card_le_card hpass_sub
        have u1 := Finset.card_union_le SH2 (SH3 ∪ SplatBand)
        have u2 := Finset.card_union_le SH3 SplatBand
        have hsum : C2 * L ^ 2 + C3 * L ^ 2 + 2 * S_ord * (1 + 2 * W * K + C2) * L ^ 2 =
            (C2 + C3 + 2 * S_ord * (1 + 2 * W * K + C2)) * L ^ 2 := by ring
        omega
      -- Bound Shankel r via elim_band_hankel
      have hc_hank : (Shankel r).card ≤ (2 * M) * B * L ^ 2 := by
        have hh := elim_band_hankel a b r K W ha hr4 hK_ge1 hW_ge2 (by omega)
        have hc_E : (Scross ∪ (Sbad ∪ Spass r)).card ≤ B * L ^ 2 := by
          have u1 := Finset.card_union_le Scross (Sbad ∪ Spass r)
          have u2 := Finset.card_union_le Sbad (Spass r)
          have hsum : L ^ 2 + 2 * W * K * L ^ 2 + (C2 + C3 + 2 * S_ord * (1 + 2 * W * K + C2)) * L ^ 2 =
              B * L ^ 2 := by dsimp only [B]; ring
          omega
        have h1 : (Shankel r).card ≤ (2 * r - 3) * (B * L ^ 2) :=
          le_trans hh (Nat.mul_le_mul_left (2 * r - 3) hc_E)
        have h2 : (2 * r - 3) * (B * L ^ 2) ≤ (2 * M) * (B * L ^ 2) :=
          Nat.mul_le_mul_right _ (by omega)
        have h3 : (2 * M) * (B * L ^ 2) = (2 * M) * B * L ^ 2 := by ring
        omega
      have u := Finset.card_union_le (Shankel r) (Spass r)
      have hc_pass_B : (Spass r).card ≤ B * L ^ 2 :=
        le_trans hc_pass (Nat.mul_le_mul_right _ (by omega))
      have hring : (2 * M) * B * L ^ 2 + B * L ^ 2 = (2 * M + 1) * B * L ^ 2 := by ring
      omega
    have hc_bands : Sbands.card ≤ M * (2 * M + 1) * B * L ^ 2 := by
      calc Sbands.card
          ≤ ∑ r ∈ Finset.Ico 4 M, (Shankel r ∪ Spass r).card := Finset.card_biUnion_le
        _ ≤ ∑ _r ∈ Finset.Ico 4 M, (2 * M + 1) * B * L ^ 2 := Finset.sum_le_sum hc_band_each
        _ = (Finset.Ico 4 M).card * ((2 * M + 1) * B * L ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ M * ((2 * M + 1) * B * L ^ 2) := Nat.mul_le_mul_right _ (by rw [Nat.card_Ico]; omega)
        _ = M * (2 * M + 1) * B * L ^ 2 := by ring
    -- Step 5: Combine all pieces!
    have hcard : S.card ≤ Sarch.card + Sbad.card + SH1.card + SH2.card + SH3.card +
        SplatTop.card + Sbands.card := by
      have h0 := Finset.card_le_card hcover
      have u1 := Finset.card_union_le Sarch (Sbad ∪ (SH1 ∪ (SH2 ∪ (SH3 ∪ (SplatTop ∪ Sbands)))))
      have u2 := Finset.card_union_le Sbad (SH1 ∪ (SH2 ∪ (SH3 ∪ (SplatTop ∪ Sbands))))
      have u3 := Finset.card_union_le SH1 (SH2 ∪ (SH3 ∪ (SplatTop ∪ Sbands)))
      have u4 := Finset.card_union_le SH2 (SH3 ∪ (SplatTop ∪ Sbands))
      have u5 := Finset.card_union_le SH3 (SplatTop ∪ Sbands)
      have u6 := Finset.card_union_le SplatTop Sbands
      omega
    have hring : C_final * L ^ 2 =
        A0 * L ^ 2 + K * L ^ 2 + 2 * W * K * L ^ 2 + C1 * L ^ 2 + C2 * L ^ 2 + C3 * L ^ 2 +
          B * L ^ 2 + M * (2 * M + 1) * B * L ^ 2 := by
      dsimp only [C_final]; ring
    omega



end OMA.R_mo_164129_R1_H2_R1
