import OMAReductions.R_mo_299682_R1
import Mathlib

open OMA.S_mo_299682 Polynomial
open scoped LaurentPolynomial

private lemma toLaurentAlg_coeff_neg (p : P) {k : ℤ} (hk : k < 0) :
    (Polynomial.toLaurentAlg p).coeff k = 0 := by
  change p.toLaurent.coeff k = 0
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by
    rintro ⟨n, hn⟩
    simp only [Nat.castEmbedding_apply] at hn
    omega)

private lemma reverseChart_coeff_pos (p : P) {k : ℤ} (hk : 0 < k) :
    (reverseChart p).coeff k = 0 := by
  change (LaurentPolynomial.invert (Polynomial.toLaurentAlg p)).coeff k = 0
  rw [LaurentPolynomial.invert_apply]
  exact toLaurentAlg_coeff_neg p (by omega)

private lemma T_mul_coeff (n : ℤ) (a : L) (k : ℤ) :
    (LaurentPolynomial.T n * a).coeff k = a.coeff (k - n) := by
  induction a using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hp, hq]
  | C_mul_T m r =>
    have h1 : LaurentPolynomial.T n * (LaurentPolynomial.C r * LaurentPolynomial.T m) =
        LaurentPolynomial.C r * LaurentPolynomial.T (n + m) := by
      rw [← mul_assoc, LaurentPolynomial.T_mul, mul_assoc, ← LaurentPolynomial.T_add, add_comm]
    rw [h1, ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hkm : m = k - n
    · simp [hkm]
    · have hnm : n + m ≠ k := by omega
      simp [hkm, hnm]

private lemma leftLine_im_zero {n : ℤ} {z : Cₒ} (hz : z ∈ leftLine n) {k : ℤ} (hk : k < n) :
    z.im.coeff k = 0 := by
  rcases hz with ⟨⟨p, q⟩, rfl⟩
  change (LaurentPolynomial.T n * Polynomial.toLaurentAlg q).coeff k = 0
  rw [T_mul_coeff]
  exact toLaurentAlg_coeff_neg q (by omega)

private lemma rightLine_re_zero {n : ℤ} {z : Cₒ} (hz : z ∈ rightLine n) {k : ℤ} (hk : 0 < k) :
    z.re.coeff k = 0 := by
  rcases hz with ⟨⟨p, q⟩, rfl⟩
  exact reverseChart_coeff_pos p hk

private lemma rightLine_im_zero {n : ℤ} {z : Cₒ} (hz : z ∈ rightLine n) {k : ℤ} (hk : n < k) :
    z.im.coeff k = 0 := by
  rcases hz with ⟨⟨p, q⟩, rfl⟩
  change (LaurentPolynomial.T n * reverseChart q).coeff k = 0
  rw [T_mul_coeff]
  exact reverseChart_coeff_pos q (by omega)

private lemma one_mem_leftLine (n : ℤ) : (1 : Cₒ) ∈ leftLine n := by
  refine ⟨(1, 0), ?_⟩
  apply QuadraticAlgebra.ext <;> simp [chartLineMap, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private lemma one_mem_rightLine (n : ℤ) : (1 : Cₒ) ∈ rightLine n := by
  refine ⟨(1, 0), ?_⟩
  apply QuadraticAlgebra.ext <;> simp [chartLineMap, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private lemma mul_leftLine_neg_one_zero {q a : Cₒ}
    (hq : q ∈ leftLine (-1)) (ha : a ∈ leftLine 0) :
    q * a ∈ leftLine (-1) := by
  rcases hq with ⟨⟨p₁, q₁⟩, rfl⟩
  rcases ha with ⟨⟨p₂, q₂⟩, rfl⟩
  refine ⟨(p₁ * p₂ + (X ^ 4 - 1) * q₁ * q₂, X * p₁ * q₂ + q₁ * p₂), ?_⟩
  have h1 : h * LaurentPolynomial.T (-1) = Polynomial.toLaurentAlg (X ^ 4 - 1 : P) := by
    rw [h, sub_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    norm_num
  have hX : LaurentPolynomial.T (-1) * Polynomial.toLaurentAlg (X : P) = 1 := by
    change LaurentPolynomial.T (-1) * Polynomial.toLaurent (X : P) = 1
    rw [Polynomial.toLaurent_X, ← LaurentPolynomial.T_add]
    norm_num
  apply QuadraticAlgebra.ext
  · simp only [chartLineMap, LinearMap.coe_mk, AddHom.coe_mk, QuadraticAlgebra.re_mul,
      map_add, map_mul, LaurentPolynomial.T_zero, one_mul, ← h1]
    ring
  · simp only [chartLineMap, LinearMap.coe_mk, AddHom.coe_mk, QuadraticAlgebra.im_mul,
      map_add, map_mul, LaurentPolynomial.T_zero, one_mul, zero_mul, add_zero]
    calc
      LaurentPolynomial.T (-1) *
          (Polynomial.toLaurentAlg X * Polynomial.toLaurentAlg p₁ * Polynomial.toLaurentAlg q₂ +
            Polynomial.toLaurentAlg q₁ * Polynomial.toLaurentAlg p₂)
          = (LaurentPolynomial.T (-1) * Polynomial.toLaurentAlg X) *
              Polynomial.toLaurentAlg p₁ * Polynomial.toLaurentAlg q₂ +
            (LaurentPolynomial.T (-1) * Polynomial.toLaurentAlg q₁) * Polynomial.toLaurentAlg p₂ := by
              ring
      _ = Polynomial.toLaurentAlg p₁ * Polynomial.toLaurentAlg q₂ +
            (LaurentPolynomial.T (-1) * Polynomial.toLaurentAlg q₁) * Polynomial.toLaurentAlg p₂ := by
              rw [hX, one_mul]

private lemma mul_rightLine_neg_three {q a : Cₒ}
    (hq : q ∈ rightLine (-3)) (ha : a ∈ rightLine (-3)) :
    q * a ∈ rightLine (-3) := by
  rcases hq with ⟨⟨p₁, q₁⟩, rfl⟩
  rcases ha with ⟨⟨p₂, q₂⟩, rfl⟩
  let b₁ : B := ⟨p₁, q₁⟩
  let b₂ : B := ⟨p₂, q₂⟩
  refine ⟨((b₁ * b₂).re, (b₁ * b₂).im), ?_⟩
  change rightChart (b₁ * b₂) = rightChart b₁ * rightChart b₂
  exact map_mul rightChart b₁ b₂

theorem OMA.solution : OMA.R_mo_299682_R1.H4 := by
  constructor
  · let M : EndMatrix Cₒ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
    have hM_mem : M ∈ testSections lineF (endUpper (upper lineF)) := by
      refine ⟨?_, ?_⟩
      · intro q hq w hw
        have h0 : matAction (q • M) w 0 = q * w 1 := by
          simp [matAction, M]
        have h1 : matAction (q • M) w 1 = 0 := by
          simp [matAction, M]
        refine ⟨?_, ?_⟩
        · change matAction (q • M) w 0 ∈ leftLine (-1)
          rw [h0]
          exact mul_leftLine_neg_one_zero hq hw.2
        · change matAction (q • M) w 1 ∈ leftLine 0
          rw [h1]
          exact (leftLine 0).zero_mem
      · intro q hq w hw
        have h0 : matAction (q • M) w 0 = q * w 1 := by
          simp [matAction, M]
        have h1 : matAction (q • M) w 1 = 0 := by
          simp [matAction, M]
        refine ⟨?_, ?_⟩
        · change matAction (q • M) w 0 ∈ rightLine (-3)
          rw [h0]
          exact mul_rightLine_neg_three hq hw.2
        · change matAction (q • M) w 1 ∈ rightLine (-3)
          rw [h1]
          exact (rightLine (-3)).zero_mem
    refine ⟨⟨M, hM_mem⟩, ?_⟩
    intro hzero
    have h01 : M 0 1 = 0 := by
      have hM0 : M = 0 := congrArg Subtype.val hzero
      exact congrFun (congrFun hM0 0) 1
    have h10 : (1 : Cₒ) = 0 := by
      simp [M] at h01
    exact one_ne_zero h10
  · rintro ⟨M, hM⟩
    apply Subtype.ext
    funext i j
    change M i j = 0
    let e : Index → Index → Cₒ := fun k m => if m = k then 1 else 0
    have he_left : ∀ k : Index, e k ∈ (upper lineG).left := by
      intro k
      fin_cases k
      · refine ⟨?_, ?_⟩
        · change e 0 0 ∈ leftLine 0
          simpa [e] using one_mem_leftLine 0
        · change e 0 1 ∈ leftLine 0
          simp [e]
      · refine ⟨?_, ?_⟩
        · change e 1 0 ∈ leftLine 0
          simp [e]
        · change e 1 1 ∈ leftLine 0
          simpa [e] using one_mem_leftLine 0
    have he_right : ∀ k : Index, e k ∈ (upper lineG).right := by
      intro k
      fin_cases k
      · refine ⟨?_, ?_⟩
        · change e 0 0 ∈ rightLine (-2)
          simpa [e] using one_mem_rightLine (-2)
        · change e 0 1 ∈ rightLine (-3)
          simp [e]
      · refine ⟨?_, ?_⟩
        · change e 1 0 ∈ rightLine (-2)
          simp [e]
        · change e 1 1 ∈ rightLine (-3)
          simpa [e] using one_mem_rightLine (-3)
    have hact : ∀ (q : Cₒ) (r k : Index),
        matAction (q • M) (e k) r = q * M r k := by
      intro q r k
      fin_cases k <;> simp [matAction, e]
    have hM_left : M i j ∈ leftLine 0 := by
      have h := hM.1 1 (one_mem_leftLine (-1)) (e j) (he_left j)
      have hmem : matAction ((1 : Cₒ) • M) (e j) i ∈ leftLine 0 := by
        fin_cases i
        · exact h.1
        · exact h.2
      rw [hact, one_mul] at hmem
      exact hmem
    let uL : Cₒ := ⟨0, LaurentPolynomial.T (-1)⟩
    have huL_mem : uL ∈ leftLine (-1) := by
      refine ⟨(0, 1), ?_⟩
      apply QuadraticAlgebra.ext <;> simp [chartLineMap, uL]
    have huM_left : uL * M i j ∈ leftLine 0 := by
      have h := hM.1 uL huL_mem (e j) (he_left j)
      have hmem : matAction (uL • M) (e j) i ∈ leftLine 0 := by
        fin_cases i
        · exact h.1
        · exact h.2
      rw [hact] at hmem
      exact hmem
    have hM_right : M i j ∈ rightLine (-2) ∨ M i j ∈ rightLine (-3) := by
      have h := hM.2 1 (one_mem_rightLine (-3)) (e j) (he_right j)
      fin_cases i
      · left
        have hmem : matAction ((1 : Cₒ) • M) (e j) 0 ∈ rightLine (-2) := h.1
        rw [hact, one_mul] at hmem
        exact hmem
      · right
        have hmem : matAction ((1 : Cₒ) • M) (e j) 1 ∈ rightLine (-3) := h.2
        rw [hact, one_mul] at hmem
        exact hmem
    apply QuadraticAlgebra.ext
    · ext k
      simp only [QuadraticAlgebra.re_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hk : 0 < k
      · rcases hM_right with hr | hr
        · exact rightLine_re_zero hr hk
        · exact rightLine_re_zero hr hk
      · have hkm : k - 1 < 0 := by omega
        have him : (uL * M i j).im.coeff (k - 1) = 0 := leftLine_im_zero huM_left hkm
        have hcalc : (uL * M i j).im.coeff (k - 1) = (M i j).re.coeff k := by
          have : (uL * M i j).im = LaurentPolynomial.T (-1) * (M i j).re := by
            simp [uL]
          rw [this, T_mul_coeff]
          congr 1
          omega
        rw [← hcalc, him]
    · ext k
      simp only [QuadraticAlgebra.im_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hk : k < 0
      · exact leftLine_im_zero hM_left hk
      · rcases hM_right with hr | hr
        · exact rightLine_im_zero hr (by omega)
        · exact rightLine_im_zero hr (by omega)
