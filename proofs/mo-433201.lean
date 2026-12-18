import OMAStatements.S_mo_433201

-- Problem: Monge-Ampere equation with polynomials (MathOverflow 433201)
-- Upstream: statements/mo-433201.lean (declaration OMA.S_mo_433201.main)
-- Credit: @h1neolzr7f
-- Disproof: No real polynomial Q(x, y) satisfies det(D^2 Q) = 1 + x^2 + y^2.

namespace OMA.P_mo_433201

open MvPolynomial
open scoped BigOperators

private abbrev Poly2 := MvPolynomial (Fin 2) ℝ
private abbrev Exp2 := Fin 2 →₀ ℕ

private noncomputable def s0 (i : ℕ) : Exp2 := Finsupp.single (0 : Fin 2) i
private noncomputable def s1 (j : ℕ) : Exp2 := Finsupp.single (1 : Fin 2) j

private lemma s0_0 (i : ℕ) : s0 i 0 = i := by simp [s0]
private lemma s0_1 (i : ℕ) : s0 i 1 = 0 := by simp [s0]
private lemma s1_0 (j : ℕ) : s1 j 0 = 0 := by simp [s1]
private lemma s1_1 (j : ℕ) : s1 j 1 = j := by simp [s1]

private lemma exp2_eq_add (s : Exp2) : s = s0 (s 0) + s1 (s 1) := by
  ext a; fin_cases a <;> simp [s0, s1]

-- Univariate polynomial helpers
private lemma deriv_eq_zero_of_natDegree_zero {K : Type*} [Field K] {p : Polynomial K}
    (h : p.natDegree = 0) : Polynomial.derivative p = 0 := by
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp h
  rw [← hc, Polynomial.derivative_C]

private lemma natDegree_deriv_charZero {K : Type*} [Field K] [CharZero K] (p : Polynomial K) :
    (Polynomial.derivative p).natDegree = p.natDegree - 1 := by
  by_cases h0 : p.natDegree = 0
  · rw [deriv_eq_zero_of_natDegree_zero h0, h0]; simp
  · have hpne : p ≠ 0 := fun h => h0 (by simp [h])
    apply le_antisymm
    · exact Polynomial.natDegree_derivative_le p
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Polynomial.coeff_derivative]
      have h1 : p.natDegree - 1 + 1 = p.natDegree := by omega
      rw [h1]
      have hc : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpne
      have hk : ((p.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by
        have : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by norm_cast
        rw [this]; exact Nat.cast_ne_zero.mpr h0
      exact mul_ne_zero hc hk

private lemma leadingCoeff_deriv_charZero {K : Type*} [Field K] [CharZero K] {p : Polynomial K}
    (h : 1 ≤ p.natDegree) :
    (Polynomial.derivative p).leadingCoeff = (p.natDegree : K) * p.leadingCoeff := by
  rw [Polynomial.leadingCoeff, natDegree_deriv_charZero, Polynomial.coeff_derivative]
  have h1 : p.natDegree - 1 + 1 = p.natDegree := by omega
  have h2 : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by norm_cast
  rw [h1, h2, ← Polynomial.leadingCoeff, mul_comm]

private noncomputable def Hdet (Q : Poly2) : Poly2 :=
  pderiv 0 (pderiv 0 Q) * pderiv 1 (pderiv 1 Q) - pderiv 0 (pderiv 1 Q) ^ 2

private lemma pderiv01_comm (Q : Poly2) :
    pderiv 0 (pderiv 1 Q) = pderiv 1 (pderiv 0 Q) := by
  ext s
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
  simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]
  rw [add_right_comm s (Finsupp.single (0 : Fin 2) 1) (Finsupp.single (1 : Fin 2) 1)]
  ring

private lemma hessian_det_eq_Hdet (Q : Poly2) : (OMA.S_mo_433201.hessian Q).det = Hdet Q := by
  simp only [OMA.S_mo_433201.hessian, Hdet, Matrix.det_fin_two, Matrix.of_apply, sq]
  rw [pderiv01_comm]

private noncomputable def targetP : Poly2 :=
  1 + X 0 ^ 2 + X 1 ^ 2

private noncomputable def rot (c s : ℝ) : Poly2 →ₐ[ℝ] Poly2 :=
  aeval ![C c * X 0 - C s * X 1, C s * X 0 + C c * X 1]

private lemma rot_X0 (c s : ℝ) : rot c s (X 0) = C c * X 0 - C s * X 1 := by simp [rot]
private lemma rot_X1 (c s : ℝ) : rot c s (X 1) = C s * X 0 + C c * X 1 := by simp [rot]
private lemma rot_C (c s a : ℝ) : rot c s (C a) = C a := by simp [rot]

private lemma rot_targetP {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    rot c s targetP = targetP := by
  simp only [targetP, map_add, map_one, map_pow, rot_X0, rot_X1]
  have hcs' : C c ^ 2 + C s ^ 2 = (1 : Poly2) := by
    rw [← map_pow, ← map_pow, ← map_add, hcs, map_one]
  linear_combination (X (0 : Fin 2) ^ 2 + X (1 : Fin 2) ^ 2) * hcs'

private lemma pderiv0_rot (c s : ℝ) (Q : Poly2) :
    pderiv 0 (rot c s Q) = C c * rot c s (pderiv 0 Q) + C s * rot c s (pderiv 1 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [rot]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, rot_X0, map_add, map_sub, map_mul, map_zero, map_one,
        Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    · simp only [Fin.mk_one, Fin.isValue, rot_X1, map_add, map_sub, map_mul, map_zero, map_one,
        Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring

private lemma pderiv1_rot (c s : ℝ) (Q : Poly2) :
    pderiv 1 (rot c s Q) = -C s * rot c s (pderiv 0 Q) + C c * rot c s (pderiv 1 Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [rot]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, rot_X0, map_add, map_sub, map_mul, map_zero, map_one,
        Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring
    · simp only [Fin.mk_one, Fin.isValue, rot_X1, map_add, map_sub, map_mul, map_zero, map_one,
        Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
      ring

private lemma Hdet_rot {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (Q : Poly2) :
    Hdet (rot c s Q) = rot c s (Hdet Q) := by
  have h00 : pderiv 0 (pderiv 0 (rot c s Q)) =
      C c * (C c * rot c s (pderiv 0 (pderiv 0 Q)) + C s * rot c s (pderiv 0 (pderiv 1 Q))) +
      C s * (C c * rot c s (pderiv 0 (pderiv 1 Q)) + C s * rot c s (pderiv 1 (pderiv 1 Q))) := by
    rw [pderiv0_rot, map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, pderiv_C, pderiv_C, mul_zero, mul_zero, add_zero, add_zero,
      pderiv0_rot, pderiv0_rot, ← pderiv01_comm]
  have h11 : pderiv 1 (pderiv 1 (rot c s Q)) =
      -C s * (-C s * rot c s (pderiv 0 (pderiv 0 Q)) + C c * rot c s (pderiv 0 (pderiv 1 Q))) +
      C c * (-C s * rot c s (pderiv 0 (pderiv 1 Q)) + C c * rot c s (pderiv 1 (pderiv 1 Q))) := by
    rw [pderiv1_rot, map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_neg, pderiv_C, pderiv_C, neg_zero, mul_zero, mul_zero,
      add_zero, add_zero, pderiv1_rot, pderiv1_rot, ← pderiv01_comm]
  have h01 : pderiv 0 (pderiv 1 (rot c s Q)) =
      -C s * (C c * rot c s (pderiv 0 (pderiv 0 Q)) + C s * rot c s (pderiv 0 (pderiv 1 Q))) +
      C c * (C c * rot c s (pderiv 0 (pderiv 1 Q)) + C s * rot c s (pderiv 1 (pderiv 1 Q))) := by
    rw [pderiv1_rot, map_add, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_neg, pderiv_C, pderiv_C, neg_zero, mul_zero, mul_zero,
      add_zero, add_zero, pderiv0_rot, pderiv0_rot, ← pderiv01_comm]
  rw [Hdet, Hdet, map_sub, map_mul, map_pow, h00, h11, h01]
  set cc : Poly2 := C c
  set ss : Poly2 := C s
  set a : Poly2 := rot c s (pderiv 0 (pderiv 0 Q))
  set b : Poly2 := rot c s (pderiv 0 (pderiv 1 Q))
  set d : Poly2 := rot c s (pderiv 1 (pderiv 1 Q))
  have hcs' : cc ^ 2 + ss ^ 2 = 1 := by
    simp only [cc, ss]; rw [← map_pow, ← map_pow, ← map_add, hcs, map_one]
  linear_combination (a * d - b ^ 2) * (cc ^ 2 + ss ^ 2 + 1) * hcs'

-- Weighted degree utilities
private def wt (w0 w1 : ℕ) (s : Exp2) : ℕ := w0 * s 0 + w1 * s 1

private lemma wt_add (w0 w1 : ℕ) (s t : Exp2) :
    wt w0 w1 (s + t) = wt w0 w1 s + wt w0 w1 t := by
  simp only [wt, Finsupp.add_apply]; ring

private lemma wt_s0 (w0 w1 k : ℕ) : wt w0 w1 (s0 k) = w0 * k := by simp [wt, s0]
private lemma wt_s1 (w0 w1 k : ℕ) : wt w0 w1 (s1 k) = w1 * k := by simp [wt, s1]

private noncomputable def wtPart (w0 w1 W : ℕ) (Q : Poly2) : Poly2 :=
  ∑ s ∈ Q.support.filter (fun s => wt w0 w1 s = W), monomial s (Q.coeff s)

private lemma coeff_wtPart (w0 w1 W : ℕ) (Q : Poly2) (s : Exp2) :
    (wtPart w0 w1 W Q).coeff s = if wt w0 w1 s = W then Q.coeff s else 0 := by
  classical
  simp only [wtPart, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter,
    mem_support_iff]
  by_cases h1 : wt w0 w1 s = W
  · simp only [h1, and_true, ↓reduceIte]
    by_cases h2 : Q.coeff s = 0 <;> simp [h2]
  · simp [h1]

private lemma wtPart_mem_support {w0 w1 W : ℕ} {Q : Poly2} {s : Exp2}
    (hs : s ∈ (wtPart w0 w1 W Q).support) : wt w0 w1 s = W := by
  rw [mem_support_iff, coeff_wtPart] at hs
  by_contra hne; simp [hne] at hs

private lemma coeff_pderiv0 (Q : Poly2) (s : Exp2) :
    (pderiv 0 Q).coeff s = ((s 0 + 1 : ℕ) : ℝ) * Q.coeff (s + s0 1) := by
  rw [MvPolynomial.coeff_pderiv]; simp only [s0]; push_cast; ring

private lemma coeff_pderiv1 (Q : Poly2) (s : Exp2) :
    (pderiv 1 Q).coeff s = ((s 1 + 1 : ℕ) : ℝ) * Q.coeff (s + s1 1) := by
  rw [MvPolynomial.coeff_pderiv]; simp only [s1]; push_cast; ring

private lemma pderiv0_wt_le {w0 w1 W : ℕ} {Q : Poly2}
    (hQ : ∀ s ∈ Q.support, wt w0 w1 s ≤ W) {s : Exp2} (hs : s ∈ (pderiv 0 Q).support) :
    wt w0 w1 s + w0 ≤ W := by
  rw [mem_support_iff, coeff_pderiv0] at hs
  have hne : Q.coeff (s + s0 1) ≠ 0 := fun h => by rw [h, mul_zero] at hs; exact hs rfl
  have hle := hQ _ (mem_support_iff.mpr hne)
  rwa [wt_add, wt_s0, mul_one] at hle

private lemma pderiv1_wt_le {w0 w1 W : ℕ} {Q : Poly2}
    (hQ : ∀ s ∈ Q.support, wt w0 w1 s ≤ W) {s : Exp2} (hs : s ∈ (pderiv 1 Q).support) :
    wt w0 w1 s + w1 ≤ W := by
  rw [mem_support_iff, coeff_pderiv1] at hs
  have hne : Q.coeff (s + s1 1) ≠ 0 := fun h => by rw [h, mul_zero] at hs; exact hs rfl
  have hle := hQ _ (mem_support_iff.mpr hne)
  rwa [wt_add, wt_s1, mul_one] at hle

private lemma coeff_mul_top_wt {w0 w1 A B : ℕ} {P Q : Poly2}
    (hP : ∀ s ∈ P.support, wt w0 w1 s ≤ A) (hQ : ∀ s ∈ Q.support, wt w0 w1 s ≤ B)
    {t : Exp2} (ht : wt w0 w1 t = A + B) :
    (P * Q).coeff t = (wtPart w0 w1 A P * wtPart w0 w1 B Q).coeff t := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun xy hxy => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
  by_cases h1 : xy.1 ∈ P.support
  · by_cases h2 : xy.2 ∈ Q.support
    · have ha := hP xy.1 h1
      have hb := hQ xy.2 h2
      have hsum : wt w0 w1 xy.1 + wt w0 w1 xy.2 = A + B := by rw [← wt_add, hxy, ht]
      have ha' : wt w0 w1 xy.1 = A := by omega
      have hb' : wt w0 w1 xy.2 = B := by omega
      rw [coeff_wtPart, coeff_wtPart, if_pos ha', if_pos hb']
    · have hz : Q.coeff xy.2 = 0 := MvPolynomial.notMem_support_iff.mp h2
      rw [hz, mul_zero, coeff_wtPart, coeff_wtPart, hz, ite_self, mul_zero]
  · have hz : P.coeff xy.1 = 0 := MvPolynomial.notMem_support_iff.mp h1
    rw [hz, zero_mul, coeff_wtPart, hz, ite_self, zero_mul]

private lemma pderiv0_wtPart_eq {w0 w1 W : ℕ} (hW : w0 ≤ W) (Q : Poly2) :
    wtPart w0 w1 (W - w0) (pderiv 0 Q) = pderiv 0 (wtPart w0 w1 W Q) := by
  ext s
  rw [coeff_wtPart, coeff_pderiv0, coeff_pderiv0, coeff_wtPart, wt_add, wt_s0, mul_one]
  by_cases h : wt w0 w1 s = W - w0
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), mul_zero]

private lemma pderiv1_wtPart_eq {w0 w1 W : ℕ} (hW : w1 ≤ W) (Q : Poly2) :
    wtPart w0 w1 (W - w1) (pderiv 1 Q) = pderiv 1 (wtPart w0 w1 W Q) := by
  ext s
  rw [coeff_wtPart, coeff_pderiv1, coeff_pderiv1, coeff_wtPart, wt_add, wt_s1, mul_one]
  by_cases h : wt w0 w1 s = W - w1
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), mul_zero]

private lemma wtPart_Hdet {w0 w1 W : ℕ} {Q : Poly2}
    (hQ : ∀ s ∈ Q.support, wt w0 w1 s ≤ W)
    (hW0 : 2 * w0 ≤ W) (hW1 : 2 * w1 ≤ W) :
    wtPart w0 w1 (2 * W - 2 * w0 - 2 * w1) (Hdet Q) = Hdet (wtPart w0 w1 W Q) := by
  have hQ0 : ∀ s ∈ (pderiv 0 Q).support, wt w0 w1 s ≤ W - w0 := fun s hs => by
    have := pderiv0_wt_le hQ hs; omega
  have hQ1 : ∀ s ∈ (pderiv 1 Q).support, wt w0 w1 s ≤ W - w1 := fun s hs => by
    have := pderiv1_wt_le hQ hs; omega
  have hQ00 : ∀ s ∈ (pderiv 0 (pderiv 0 Q)).support, wt w0 w1 s ≤ W - 2 * w0 := fun s hs => by
    have := pderiv0_wt_le hQ0 hs; omega
  have hQ11 : ∀ s ∈ (pderiv 1 (pderiv 1 Q)).support, wt w0 w1 s ≤ W - 2 * w1 := fun s hs => by
    have := pderiv1_wt_le hQ1 hs; omega
  have hQ01 : ∀ s ∈ (pderiv 0 (pderiv 1 Q)).support, wt w0 w1 s ≤ W - w0 - w1 := fun s hs => by
    have := pderiv0_wt_le hQ1 hs; omega
  have h00_eq : wtPart w0 w1 (W - 2 * w0) (pderiv 0 (pderiv 0 Q)) =
      pderiv 0 (pderiv 0 (wtPart w0 w1 W Q)) := by
    have : W - 2 * w0 = (W - w0) - w0 := by omega
    rw [this, pderiv0_wtPart_eq (by omega), pderiv0_wtPart_eq (by omega)]
  have h11_eq : wtPart w0 w1 (W - 2 * w1) (pderiv 1 (pderiv 1 Q)) =
      pderiv 1 (pderiv 1 (wtPart w0 w1 W Q)) := by
    have : W - 2 * w1 = (W - w1) - w1 := by omega
    rw [this, pderiv1_wtPart_eq (by omega), pderiv1_wtPart_eq (by omega)]
  have h01_eq : wtPart w0 w1 (W - w0 - w1) (pderiv 0 (pderiv 1 Q)) =
      pderiv 0 (pderiv 1 (wtPart w0 w1 W Q)) := by
    have : W - w0 - w1 = (W - w1) - w0 := by omega
    rw [this, pderiv0_wtPart_eq (by omega), pderiv1_wtPart_eq (by omega)]
  have hHdetF_wt : ∀ s ∈ (Hdet (wtPart w0 w1 W Q)).support,
      wt w0 w1 s = 2 * W - 2 * w0 - 2 * w1 := by
    intro s hs
    have hF00 : ∀ t ∈ (pderiv 0 (pderiv 0 (wtPart w0 w1 W Q))).support, wt w0 w1 t = W - 2 * w0 :=
      fun t ht => wtPart_mem_support (h00_eq.symm ▸ ht)
    have hF11 : ∀ t ∈ (pderiv 1 (pderiv 1 (wtPart w0 w1 W Q))).support, wt w0 w1 t = W - 2 * w1 :=
      fun t ht => wtPart_mem_support (h11_eq.symm ▸ ht)
    have hF01 : ∀ t ∈ (pderiv 0 (pderiv 1 (wtPart w0 w1 W Q))).support, wt w0 w1 t = W - w0 - w1 :=
      fun t ht => wtPart_mem_support (h01_eq.symm ▸ ht)
    rw [Hdet, sq, mem_support_iff, coeff_sub] at hs
    by_cases h1 : (pderiv 0 (pderiv 0 (wtPart w0 w1 W Q)) * pderiv 1 (pderiv 1 (wtPart w0 w1 W Q))).coeff s ≠ 0
    · rw [coeff_mul] at h1
      obtain ⟨xy, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      have hx := hF00 xy.1 (mem_support_iff.mpr (left_ne_zero_of_mul hne))
      have hy := hF11 xy.2 (mem_support_iff.mpr (right_ne_zero_of_mul hne))
      have := wt_add w0 w1 xy.1 xy.2
      rw [hxy, hx, hy] at this; omega
    · push_neg at h1
      have h2 : (pderiv 0 (pderiv 1 (wtPart w0 w1 W Q)) * pderiv 0 (pderiv 1 (wtPart w0 w1 W Q))).coeff s ≠ 0 := by
        intro hz; rw [h1, hz, sub_zero] at hs; exact hs rfl
      rw [coeff_mul] at h2
      obtain ⟨xy, hxy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      have hx := hF01 xy.1 (mem_support_iff.mpr (left_ne_zero_of_mul hne))
      have hy := hF01 xy.2 (mem_support_iff.mpr (right_ne_zero_of_mul hne))
      have := wt_add w0 w1 xy.1 xy.2
      rw [hxy, hx, hy] at this; omega
  ext t
  rw [coeff_wtPart]
  by_cases ht : wt w0 w1 t = 2 * W - 2 * w0 - 2 * w1
  · rw [if_pos ht]
    simp only [Hdet, sq, coeff_sub]
    have ht1 : wt w0 w1 t = (W - 2 * w0) + (W - 2 * w1) := by omega
    have ht2 : wt w0 w1 t = (W - w0 - w1) + (W - w0 - w1) := by omega
    rw [coeff_mul_top_wt hQ00 hQ11 ht1, coeff_mul_top_wt hQ01 hQ01 ht2, h00_eq, h11_eq, h01_eq]
  · rw [if_neg ht]
    symm
    by_contra hne
    exact ht (hHdetF_wt t (mem_support_iff.mpr hne))

private lemma coeff_X0_mul_pderiv0 (F : Poly2) (s : Exp2) :
    (X (0 : Fin 2) * pderiv 0 F).coeff s = (s 0 : ℝ) * F.coeff s := by
  rw [coeff_X_mul']
  by_cases h : (0 : Fin 2) ∈ s.support
  · rw [if_pos h]
    have hpos : 1 ≤ s 0 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
    have hs' : s - s0 1 + s0 1 = s := by ext a; fin_cases a <;> simp [s0] <;> omega
    have hval : (s - s0 1) 0 + 1 = s 0 := by simp [s0]; omega
    change (pderiv 0 F).coeff (s - s0 1) = (s 0 : ℝ) * F.coeff s
    rw [coeff_pderiv0, hs', hval]
  · rw [if_neg h]
    have h0 : s 0 = 0 := Finsupp.notMem_support_iff.mp h
    simp [h0]

private lemma coeff_X1_mul_pderiv1 (F : Poly2) (s : Exp2) :
    (X (1 : Fin 2) * pderiv 1 F).coeff s = (s 1 : ℝ) * F.coeff s := by
  rw [coeff_X_mul']
  by_cases h : (1 : Fin 2) ∈ s.support
  · rw [if_pos h]
    have hpos : 1 ≤ s 1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)
    have hs' : s - s1 1 + s1 1 = s := by ext a; fin_cases a <;> simp [s1] <;> omega
    have hval : (s - s1 1) 1 + 1 = s 1 := by simp [s1]; omega
    change (pderiv 1 F).coeff (s - s1 1) = (s 1 : ℝ) * F.coeff s
    rw [coeff_pderiv1, hs', hval]
  · rw [if_neg h]
    have h1 : s 1 = 0 := Finsupp.notMem_support_iff.mp h
    simp [h1]

private lemma weighted_euler {w0 w1 W : ℕ} {F : Poly2}
    (hF : ∀ s ∈ F.support, wt w0 w1 s = W) :
    C (w0 : ℝ) * (X 0 * pderiv 0 F) + C (w1 : ℝ) * (X 1 * pderiv 1 F) = C (W : ℝ) * F := by
  ext s
  rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_X0_mul_pderiv0, coeff_X1_mul_pderiv1]
  by_cases hs : s ∈ F.support
  · have hwt : (w0 : ℝ) * (s 0 : ℝ) + (w1 : ℝ) * (s 1 : ℝ) = (W : ℝ) := by
      exact_mod_cast hF s hs
    linear_combination F.coeff s * hwt
  · rw [MvPolynomial.notMem_support_iff.mp hs]; ring

private noncomputable def evalAt1_right : Poly2 →ₐ[ℝ] Polynomial ℝ :=
  aeval ![Polynomial.X, (1 : Polynomial ℝ)]

private noncomputable def evalAt1_left : Poly2 →ₐ[ℝ] Polynomial ℝ :=
  aeval ![(1 : Polynomial ℝ), Polynomial.X]

private lemma evalAt1_right_C (a : ℝ) : evalAt1_right (C a) = Polynomial.C a := by
  simp [evalAt1_right, Polynomial.C_eq_algebraMap]

private lemma evalAt1_left_C (a : ℝ) : evalAt1_left (C a) = Polynomial.C a := by
  simp [evalAt1_left, Polynomial.C_eq_algebraMap]

private lemma evalAt1_right_X0 : evalAt1_right (X 0) = Polynomial.X := by simp [evalAt1_right]
private lemma evalAt1_right_X1 : evalAt1_right (X 1) = 1 := by simp [evalAt1_right]
private lemma evalAt1_left_X0 : evalAt1_left (X 0) = 1 := by simp [evalAt1_left]
private lemma evalAt1_left_X1 : evalAt1_left (X 1) = Polynomial.X := by simp [evalAt1_left]

private lemma deriv_evalAt1_right (F : Poly2) :
    Polynomial.derivative (evalAt1_right F) = evalAt1_right (pderiv 0 F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [evalAt1_right_C, Polynomial.derivative_C, pderiv_C, map_zero]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.derivative_mul, Derivation.leibniz, smul_eq_mul, map_add, hp]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, evalAt1_right_X0, Polynomial.derivative_X, pderiv_X_self,
        map_one]
      ring
    · simp only [Fin.mk_one, Fin.isValue, evalAt1_right_X1, Polynomial.derivative_one,
        pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_zero]
      ring

private lemma deriv_evalAt1_left (F : Poly2) :
    Polynomial.derivative (evalAt1_left F) = evalAt1_left (pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [evalAt1_left_C, Polynomial.derivative_C, pderiv_C, map_zero]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.derivative_mul, Derivation.leibniz, smul_eq_mul, map_add, hp]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, evalAt1_left_X0, Polynomial.derivative_one,
        pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_zero]
      ring
    · simp only [Fin.mk_one, Fin.isValue, evalAt1_left_X1, Polynomial.derivative_X, pderiv_X_self,
        map_one]
      ring

private lemma weighted_Hdet_eval_left {w0 w1 : ℕ} {F : Poly2}
    (hF : ∀ s ∈ F.support, wt w0 w1 s = w0 * w1) :
    Polynomial.C ((w0 : ℝ) ^ 2) * evalAt1_left (Hdet F) =
      Polynomial.C (w1 : ℝ) *
        (Polynomial.C ((w0 : ℝ) ^ 2 * ((w1 : ℝ) - 1)) * evalAt1_left F -
          Polynomial.C ((w1 : ℝ) - (w0 : ℝ)) * Polynomial.X * Polynomial.derivative (evalAt1_left F)) *
        Polynomial.derivative (Polynomial.derivative (evalAt1_left F)) -
      Polynomial.C ((w1 : ℝ) ^ 2 * ((w0 : ℝ) - 1) ^ 2) *
        Polynomial.derivative (evalAt1_left F) ^ 2 := by
  have heul := weighted_euler hF
  have heul_y : C (w0 : ℝ) * (X 0 * pderiv 0 (pderiv 1 F)) + C (w1 : ℝ) * pderiv 1 F +
      C (w1 : ℝ) * (X 1 * pderiv 1 (pderiv 1 F)) = C ((w0 * w1 : ℕ) : ℝ) * pderiv 1 F := by
    have h := congrArg (pderiv 1) heul
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_mul, zero_add, add_zero,
      mul_one] at h
    rw [← pderiv01_comm] at h
    linear_combination h
  have heul_x : C (w0 : ℝ) * pderiv 0 F + C (w0 : ℝ) * (X 0 * pderiv 0 (pderiv 0 F)) +
      C (w1 : ℝ) * (X 1 * pderiv 0 (pderiv 1 F)) = C ((w0 * w1 : ℕ) : ℝ) * pderiv 0 F := by
    have h := congrArg (pderiv 0) heul
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_mul, zero_add, add_zero,
      mul_one] at h
    linear_combination h
  have h1 := congrArg evalAt1_left heul
  have h2 := congrArg evalAt1_left heul_y
  have h3 := congrArg evalAt1_left heul_x
  simp only [map_add, map_mul, evalAt1_left_C, evalAt1_left_X0, evalAt1_left_X1, one_mul,
    Nat.cast_mul] at h1 h2 h3
  have hd1 : evalAt1_left (pderiv 1 F) = Polynomial.derivative (evalAt1_left F) :=
    (deriv_evalAt1_left F).symm
  have hd2 : evalAt1_left (pderiv 1 (pderiv 1 F)) =
      Polynomial.derivative (Polynomial.derivative (evalAt1_left F)) := by
    rw [← deriv_evalAt1_left, ← deriv_evalAt1_left]
  rw [hd1] at h1 h2
  rw [hd2] at h2
  set h := evalAt1_left F
  set hp := Polynomial.derivative h
  set hpp := Polynomial.derivative hp
  set fx := evalAt1_left (pderiv 0 F)
  set fxx := evalAt1_left (pderiv 0 (pderiv 0 F))
  set fxy := evalAt1_left (pderiv 0 (pderiv 1 F))
  have hH : evalAt1_left (Hdet F) = fxx * hpp - fxy ^ 2 := by
    simp only [Hdet, map_sub, map_mul, map_pow, fxx, fxy, hd2, hpp, hp, h]
  rw [hH]
  simp only [map_pow, map_mul, map_sub, map_one] at h1 h2 h3 ⊢
  linear_combination
    Polynomial.C (w0 : ℝ) * hpp * h3 +
    (Polynomial.C (w0 : ℝ) * Polynomial.C (w1 : ℝ) - Polynomial.C (w0 : ℝ)) * hpp * h1 -
    (Polynomial.C (w0 : ℝ) * fxy + Polynomial.C (w1 : ℝ) * (Polynomial.C (w0 : ℝ) - 1) * hp) * h2

private lemma homog_Hdet_eval_right {d : ℕ} {F : Poly2}
    (hF : ∀ s ∈ F.support, wt 1 1 s = d) :
    evalAt1_right (Hdet F) =
      Polynomial.C ((d : ℝ) - 1) *
        (Polynomial.C (d : ℝ) * evalAt1_right F *
          Polynomial.derivative (Polynomial.derivative (evalAt1_right F)) -
          Polynomial.C ((d : ℝ) - 1) * Polynomial.derivative (evalAt1_right F) ^ 2) := by
  have heul := weighted_euler hF
  simp only [Nat.cast_one, map_one, one_mul] at heul
  have heul_x : X 0 * pderiv 0 (pderiv 0 F) + pderiv 0 F + X 1 * pderiv 0 (pderiv 1 F) =
      C (d : ℝ) * pderiv 0 F := by
    have h := congrArg (pderiv 0) heul
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_mul, zero_add, add_zero,
      mul_one] at h
    linear_combination h
  have heul_y : X 0 * pderiv 0 (pderiv 1 F) + pderiv 1 F + X 1 * pderiv 1 (pderiv 1 F) =
      C (d : ℝ) * pderiv 1 F := by
    have h := congrArg (pderiv 1) heul
    simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, zero_mul, zero_add, add_zero,
      mul_one] at h
    rw [← pderiv01_comm] at h
    linear_combination h
  have h1 := congrArg evalAt1_right heul
  have h2 := congrArg evalAt1_right heul_x
  have h3 := congrArg evalAt1_right heul_y
  simp only [map_add, map_mul, evalAt1_right_C, evalAt1_right_X0, evalAt1_right_X1, one_mul] at h1 h2 h3
  have hd1 : evalAt1_right (pderiv 0 F) = Polynomial.derivative (evalAt1_right F) :=
    (deriv_evalAt1_right F).symm
  have hd2 : evalAt1_right (pderiv 0 (pderiv 0 F)) =
      Polynomial.derivative (Polynomial.derivative (evalAt1_right F)) := by
    rw [← deriv_evalAt1_right, ← deriv_evalAt1_right]
  rw [hd1] at h1 h2
  rw [hd2] at h2
  set f := evalAt1_right F
  set fp := Polynomial.derivative f
  set fpp := Polynomial.derivative fp
  set fy := evalAt1_right (pderiv 1 F)
  set fyy := evalAt1_right (pderiv 1 (pderiv 1 F))
  set fxy := evalAt1_right (pderiv 0 (pderiv 1 F))
  have hH : evalAt1_right (Hdet F) = fpp * fyy - fxy ^ 2 := by
    simp only [Hdet, map_sub, map_mul, map_pow, fyy, fxy, hd2, fpp, fp, f]
  rw [hH]
  simp only [map_sub, map_one]
  linear_combination
    fpp * h3 + (Polynomial.C (d : ℝ) - 1) * fpp * h1 -
    (fxy + (Polynomial.C (d : ℝ) - 1) * fp) * h2

-- Univariate complex ODE lemmas
private lemma complex_homog_ode {d : ℕ} (hd : 2 ≤ d) {g : Polynomial ℂ}
    (hdeg : g.natDegree = d)
    (hode : Polynomial.C (d : ℂ) * g * Polynomial.derivative (Polynomial.derivative g) =
      Polynomial.C ((d : ℂ) - 1) * Polynomial.derivative g ^ 2) :
    ∃ (c r : ℂ), c ≠ 0 ∧ g = Polynomial.C c * (Polynomial.X - Polynomial.C r) ^ d := by
  have hgne : g ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hdeg_pos : 0 < g.degree := by
    rw [Polynomial.degree_eq_natDegree hgne, hdeg]; exact_mod_cast (by omega : 0 < d)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g (ne_of_gt hdeg_pos)
  obtain ⟨q, hgq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hgne r
  set m := g.rootMultiplicity r
  have hm_pos : 1 ≤ m := by
    have : 0 < m := (Polynomial.rootMultiplicity_pos hgne).mpr hr
    omega
  have hqr : q.eval r ≠ 0 := fun h => hndvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hqne : q ≠ 0 := fun h => hqr (by simp [h])
  have hXne : (Polynomial.X - Polynomial.C r : Polynomial ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero r
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    rw [hm1, pow_one] at hgq
    have hgp : Polynomial.derivative g = q + (Polynomial.X - Polynomial.C r) * Polynomial.derivative q := by
      rw [hgq, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
    have hev := congrArg (Polynomial.eval r) hode
    rw [hgp] at hev
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_X, sub_self, zero_mul, add_zero, hr.eq_zero,
      mul_zero] at hev
    have hd1 : ((d : ℂ) - 1) ≠ 0 := by
      intro h; have : d = 1 := by exact_mod_cast sub_eq_zero.mp h
      omega
    have hq2 : q.eval r ^ 2 = 0 := (mul_eq_zero.mp hev.symm).resolve_left hd1
    exact hqr (eq_zero_of_pow_eq_zero hq2)
  have hgp : Polynomial.derivative g =
      (Polynomial.X - Polynomial.C r) ^ (m - 1) *
        (Polynomial.C (m : ℂ) * q + (Polynomial.X - Polynomial.C r) * Polynomial.derivative q) := by
    rw [hgq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C,
      mul_one]
    have hm_eq : (Polynomial.X - Polynomial.C r) ^ m =
        (Polynomial.X - Polynomial.C r) ^ (m - 1) * (Polynomial.X - Polynomial.C r) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    conv_lhs => rw [hm_eq]
    ring
  have hgpp : Polynomial.derivative (Polynomial.derivative g) =
      (Polynomial.X - Polynomial.C r) ^ (m - 2) *
        (Polynomial.C ((m : ℂ) * ((m : ℂ) - 1)) * q +
          (Polynomial.X - Polynomial.C r) *
            (Polynomial.C (2 * (m : ℂ)) * Polynomial.derivative q +
              (Polynomial.X - Polynomial.C r) * Polynomial.derivative (Polynomial.derivative q))) := by
    rw [hgp, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C,
      mul_one, Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
      zero_mul, zero_add, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul]
    have hm1_eq : (Polynomial.X - Polynomial.C r) ^ (m - 1) =
        (Polynomial.X - Polynomial.C r) ^ (m - 2) * (Polynomial.X - Polynomial.C r) := by
      have hsub : m - 2 + 1 = m - 1 := by omega
      rw [← pow_succ, hsub]
    have hsub2 : m - 1 - 1 = m - 2 := by omega
    have hm_sub : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hsub2, hm_sub]
    conv_lhs => rw [hm1_eq]
    simp only [map_mul, map_sub, map_one, map_ofNat]
    ring
  have hpow1 : (Polynomial.X - Polynomial.C r) ^ m * (Polynomial.X - Polynomial.C r) ^ (m - 2) =
      (Polynomial.X - Polynomial.C r) ^ (2 * m - 2) := by
    rw [← pow_add]; congr 1; omega
  have hpow2 : ((Polynomial.X - Polynomial.C r) ^ (m - 1)) ^ 2 =
      (Polynomial.X - Polynomial.C r) ^ (2 * m - 2) := by
    rw [← pow_mul]; congr 1; omega
  have hfac : (Polynomial.X - Polynomial.C r) ^ (2 * m - 2) *
      (Polynomial.C (d : ℂ) * q *
        (Polynomial.C ((m : ℂ) * ((m : ℂ) - 1)) * q +
          (Polynomial.X - Polynomial.C r) *
            (Polynomial.C (2 * (m : ℂ)) * Polynomial.derivative q +
              (Polynomial.X - Polynomial.C r) * Polynomial.derivative (Polynomial.derivative q)))) =
      (Polynomial.X - Polynomial.C r) ^ (2 * m - 2) *
      (Polynomial.C ((d : ℂ) - 1) *
        (Polynomial.C (m : ℂ) * q + (Polynomial.X - Polynomial.C r) * Polynomial.derivative q) ^ 2) := by
    calc
      _ = Polynomial.C (d : ℂ) * ((Polynomial.X - Polynomial.C r) ^ m * q) *
            ((Polynomial.X - Polynomial.C r) ^ (m - 2) *
              (Polynomial.C ((m : ℂ) * ((m : ℂ) - 1)) * q +
                (Polynomial.X - Polynomial.C r) *
                  (Polynomial.C (2 * (m : ℂ)) * Polynomial.derivative q +
                    (Polynomial.X - Polynomial.C r) * Polynomial.derivative (Polynomial.derivative q)))) := by
          rw [← hpow1]; ring
      _ = Polynomial.C (d : ℂ) * g * Polynomial.derivative (Polynomial.derivative g) := by
          rw [← hgq, ← hgpp]
      _ = Polynomial.C ((d : ℂ) - 1) * Polynomial.derivative g ^ 2 := hode
      _ = _ := by rw [hgp, mul_pow, hpow2]; ring
  have hcancel := mul_left_cancel₀ (pow_ne_zero (2 * m - 2) hXne) hfac
  have hev := congrArg (Polynomial.eval r) hcancel
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_pow, sub_self, zero_mul, add_zero] at hev
  have hmd : (m : ℂ) = (d : ℂ) := by
    have h0 : ((m : ℂ) * ((m : ℂ) - (d : ℂ))) * (q.eval r) ^ 2 = 0 := by linear_combination hev
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with hm0 | hmd0
      · have : m = 0 := by exact_mod_cast hm0
        omega
      · exact sub_eq_zero.mp hmd0
    · exact absurd (eq_zero_of_pow_eq_zero h2) hqr
  have hmdN : m = d := by exact_mod_cast hmd
  rw [hmdN] at hgq
  have hqdeg : q.natDegree = 0 := by
    have h1 := Polynomial.natDegree_mul (pow_ne_zero d hXne) hqne
    rw [← hgq, hdeg, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at h1
    omega
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hqdeg
  refine ⟨c, r, ?_, ?_⟩
  · intro hc0; rw [hc0, map_zero] at hc; exact hqne hc.symm
  · rw [hgq, ← hc, mul_comm]

private lemma complex_weighted_ode {m d : ℕ} (hm : 3 ≤ m) (hmd : m < d) {g : Polynomial ℂ}
    (hdeg : g.natDegree = m) (hg0 : g.eval 0 ≠ 0)
    (hode : (Polynomial.C ((m : ℂ) ^ 2 * ((d : ℂ) - 1)) * g -
        Polynomial.C ((d : ℂ) - (m : ℂ)) * Polynomial.X * Polynomial.derivative g) *
        Polynomial.derivative (Polynomial.derivative g) =
      Polynomial.C ((d : ℂ) * ((m : ℂ) - 1) ^ 2) * Polynomial.derivative g ^ 2) : False := by
  have hgne : g ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have hgp_deg : (Polynomial.derivative g).natDegree = m - 1 := by
    rw [natDegree_deriv_charZero, hdeg]
  have hgp_ne : Polynomial.derivative g ≠ 0 := fun h => by
    rw [h, Polynomial.natDegree_zero] at hgp_deg; omega
  have hgp_pos : 0 < (Polynomial.derivative g).degree := by
    rw [Polynomial.degree_eq_natDegree hgp_ne, hgp_deg]; exact_mod_cast (by omega : 0 < m - 1)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.derivative g) (ne_of_gt hgp_pos)
  obtain ⟨q, hgpq, hndvd⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd (Polynomial.derivative g) hgp_ne r
  set k := (Polynomial.derivative g).rootMultiplicity r
  have hk_pos : 1 ≤ k := by
    have : 0 < k := (Polynomial.rootMultiplicity_pos hgp_ne).mpr hr
    omega
  have hqr : q.eval r ≠ 0 := fun h => hndvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hXne : (Polynomial.X - Polynomial.C r : Polynomial ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero r
  set A : ℂ := (m : ℂ) ^ 2 * ((d : ℂ) - 1)
  set B : ℂ := (d : ℂ) - (m : ℂ)
  set D : ℂ := (d : ℂ) * ((m : ℂ) - 1) ^ 2
  have hA : A ≠ 0 := by
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have hd1 : (d : ℂ) - 1 ≠ 0 := by
      intro h; have : d = 1 := by exact_mod_cast sub_eq_zero.mp h
      omega
    exact mul_ne_zero (pow_ne_zero 2 hm0) hd1
  have hB : B ≠ 0 := by
    intro h; have : d = m := by exact_mod_cast sub_eq_zero.mp h
    omega
  set L : Polynomial ℂ := Polynomial.C A * g - Polynomial.C B * Polynomial.X * Polynomial.derivative g
  set U : Polynomial ℂ := Polynomial.C (k : ℂ) * q + (Polynomial.X - Polynomial.C r) * Polynomial.derivative q
  have hgpp : Polynomial.derivative (Polynomial.derivative g) =
      (Polynomial.X - Polynomial.C r) ^ (k - 1) * U := by
    rw [hgpq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C,
      mul_one]
    have hk_eq : (Polynomial.X - Polynomial.C r) ^ k =
        (Polynomial.X - Polynomial.C r) ^ (k - 1) * (Polynomial.X - Polynomial.C r) := by
      rw [← pow_succ, Nat.sub_add_cancel hk_pos]
    conv_lhs => rw [hk_eq]
    simp only [U]
    ring
  have hode2 : L * U = Polynomial.C D * (Polynomial.X - Polynomial.C r) ^ (k + 1) * q ^ 2 := by
    have hpow : (Polynomial.X - Polynomial.C r) ^ (k - 1) * (Polynomial.X - Polynomial.C r) ^ (k + 1) =
        ((Polynomial.X - Polynomial.C r) ^ k) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    apply mul_left_cancel₀ (pow_ne_zero (k - 1) hXne)
    calc
      (Polynomial.X - Polynomial.C r) ^ (k - 1) * (L * U)
          = L * ((Polynomial.X - Polynomial.C r) ^ (k - 1) * U) := by ring
      _ = L * Polynomial.derivative (Polynomial.derivative g) := by rw [← hgpp]
      _ = Polynomial.C D * Polynomial.derivative g ^ 2 := hode
      _ = Polynomial.C D * (((Polynomial.X - Polynomial.C r) ^ k) ^ 2 * q ^ 2) := by
          rw [hgpq, mul_pow]
      _ = _ := by rw [← hpow]; ring
  have hUr : U.eval r ≠ 0 := by
    simp only [U, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, add_zero]
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    exact mul_ne_zero hk0 hqr
  have hcop : IsCoprime (Polynomial.X - Polynomial.C r) U :=
    (Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd.mpr fun h =>
      hUr (Polynomial.dvd_iff_isRoot.mp h)
  have hdvdL : (Polynomial.X - Polynomial.C r) ^ (k + 1) ∣ L := by
    have hdvdLU : (Polynomial.X - Polynomial.C r) ^ (k + 1) ∣ L * U := by
      rw [hode2]
      exact ⟨Polynomial.C D * q ^ 2, by ring⟩
    exact (hcop.pow_left).dvd_of_dvd_mul_right hdvdLU
  have hLr : L.eval r = 0 := by
    have h1 : Polynomial.X - Polynomial.C r ∣ L :=
      dvd_trans (dvd_pow_self _ (by omega : k + 1 ≠ 0)) hdvdL
    exact Polynomial.dvd_iff_isRoot.mp h1
  have hgr : g.eval r = 0 := by
    simp only [L, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      hr.eq_zero, mul_zero, sub_zero] at hLr
    exact (mul_eq_zero.mp hLr).resolve_left hA
  have hr0 : r ≠ 0 := fun h => hg0 (h ▸ hgr)
  obtain ⟨s, hgs, hndvds⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hgne r
  set j := g.rootMultiplicity r
  have hj_pos : 1 ≤ j := by
    have : 0 < j := (Polynomial.rootMultiplicity_pos hgne).mpr hgr
    omega
  have hsr : s.eval r ≠ 0 := fun h => hndvds (Polynomial.dvd_iff_isRoot.mpr h)
  have hgp_s : Polynomial.derivative g =
      (Polynomial.X - Polynomial.C r) ^ (j - 1) *
        (Polynomial.C (j : ℂ) * s + (Polynomial.X - Polynomial.C r) * Polynomial.derivative s) := by
    rw [hgs, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C,
      mul_one]
    have hj_eq : (Polynomial.X - Polynomial.C r) ^ j =
        (Polynomial.X - Polynomial.C r) ^ (j - 1) * (Polynomial.X - Polynomial.C r) := by
      rw [← pow_succ, Nat.sub_add_cancel hj_pos]
    conv_lhs => rw [hj_eq]
    ring
  have hjk : j = k + 1 := by
    have heq : (Polynomial.X - Polynomial.C r) ^ k * q =
        (Polynomial.X - Polynomial.C r) ^ (j - 1) *
          (Polynomial.C (j : ℂ) * s + (Polynomial.X - Polynomial.C r) * Polynomial.derivative s) := by
      rw [← hgpq, hgp_s]
    have hV : (Polynomial.C (j : ℂ) * s + (Polynomial.X - Polynomial.C r) * Polynomial.derivative s).eval r ≠ 0 := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
        Polynomial.eval_X, sub_self, zero_mul, add_zero]
      have hj0 : (j : ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      exact mul_ne_zero hj0 hsr
    by_contra hne
    rcases lt_or_gt_of_ne (show k ≠ j - 1 by omega) with hlt | hgt
    · have hsub : (Polynomial.X - Polynomial.C r) ^ (j - 1) =
          (Polynomial.X - Polynomial.C r) ^ k * (Polynomial.X - Polynomial.C r) ^ (j - 1 - k) := by
        rw [← pow_add]; congr 1; omega
      rw [hsub, mul_assoc] at heq
      have hqeq := mul_left_cancel₀ (pow_ne_zero k hXne) heq
      have := congrArg (Polynomial.eval r) hqeq
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_pow (by omega : j - 1 - k ≠ 0), zero_mul] at this
      exact hqr this
    · have hsub : (Polynomial.X - Polynomial.C r) ^ k =
          (Polynomial.X - Polynomial.C r) ^ (j - 1) * (Polynomial.X - Polynomial.C r) ^ (k - (j - 1)) := by
        rw [← pow_add]; congr 1; omega
      rw [hsub, mul_assoc] at heq
      have hveq := mul_left_cancel₀ (pow_ne_zero (j - 1) hXne) heq.symm
      have := congrArg (Polynomial.eval r) hveq
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_self, zero_pow (by omega : k - (j - 1) ≠ 0), zero_mul] at this
      exact hV this
  have hdvdg : (Polynomial.X - Polynomial.C r) ^ (k + 1) ∣ g := by
    rw [hgs, hjk]; exact dvd_mul_right _ _
  have hdvdBX : (Polynomial.X - Polynomial.C r) ^ (k + 1) ∣
      Polynomial.C B * Polynomial.X * Polynomial.derivative g := by
    have hsub : Polynomial.C B * Polynomial.X * Polynomial.derivative g = Polynomial.C A * g - L := by
      simp only [L]; ring
    rw [hsub]
    exact dvd_sub (dvd_mul_of_dvd_right hdvdg _) hdvdL
  rw [hgpq, pow_succ] at hdvdBX
  obtain ⟨t, ht⟩ := hdvdBX
  have hcancel : Polynomial.C B * Polynomial.X * q = (Polynomial.X - Polynomial.C r) * t := by
    apply mul_left_cancel₀ (pow_ne_zero k hXne)
    linear_combination ht
  have hev := congrArg (Polynomial.eval r) hcancel
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
    sub_self, zero_mul] at hev
  exact mul_ne_zero (mul_ne_zero hB hr0) hqr hev

private lemma ydeg_top_coeff_ne_zero {m : ℕ} (hm : 2 ≤ m) {A : Polynomial ℝ} (hA : 1 ≤ A.natDegree) :
    (Polynomial.C ((m : ℝ) * ((m : ℝ) - 1)) * A * Polynomial.derivative (Polynomial.derivative A) -
      Polynomial.C ((m : ℝ) ^ 2) * Polynomial.derivative A ^ 2).coeff (2 * A.natDegree - 2) =
      -((m : ℝ) * (A.natDegree : ℝ) * ((A.natDegree : ℝ) + (m : ℝ) - 1)) * A.leadingCoeff ^ 2 := by
  have hAne : A ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hA; omega
  set k := A.natDegree
  have hAp_deg : (Polynomial.derivative A).natDegree = k - 1 := natDegree_deriv_charZero A
  have hAp_lc : (Polynomial.derivative A).leadingCoeff = (k : ℝ) * A.leadingCoeff :=
    leadingCoeff_deriv_charZero hA
  have hterm2 : (Polynomial.derivative A ^ 2).coeff (2 * k - 2) =
      ((k : ℝ) * A.leadingCoeff) ^ 2 := by
    have hdeg2 : (Polynomial.derivative A ^ 2).natDegree = 2 * k - 2 := by
      rw [Polynomial.natDegree_pow, hAp_deg]; omega
    rw [← hdeg2, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow, hAp_lc]
  have hterm1 : (A * Polynomial.derivative (Polynomial.derivative A)).coeff (2 * k - 2) =
      (k : ℝ) * ((k : ℝ) - 1) * A.leadingCoeff ^ 2 := by
    by_cases hk1 : k = 1
    · have hApp0 : Polynomial.derivative (Polynomial.derivative A) = 0 :=
        deriv_eq_zero_of_natDegree_zero (by rw [hAp_deg, hk1])
      rw [hApp0, mul_zero, Polynomial.coeff_zero, hk1]; norm_num
    · have hk2 : 2 ≤ k := by omega
      have hAp_pos : 1 ≤ (Polynomial.derivative A).natDegree := by omega
      have hApp_deg : (Polynomial.derivative (Polynomial.derivative A)).natDegree = k - 2 := by
        rw [natDegree_deriv_charZero, hAp_deg]; omega
      have hApp_lc : (Polynomial.derivative (Polynomial.derivative A)).leadingCoeff =
          (k : ℝ) * ((k : ℝ) - 1) * A.leadingCoeff := by
        rw [leadingCoeff_deriv_charZero hAp_pos, hAp_deg, hAp_lc,
          Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        ring
      have hApp_ne : Polynomial.derivative (Polynomial.derivative A) ≠ 0 := by
        intro h
        have hlc0 : (Polynomial.derivative (Polynomial.derivative A)).leadingCoeff = 0 := by
          rw [h, Polynomial.leadingCoeff_zero]
        rw [hApp_lc] at hlc0
        have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        have hk1' : (k : ℝ) - 1 ≠ 0 := by
          intro h1; have : k = 1 := by exact_mod_cast sub_eq_zero.mp h1
          omega
        exact mul_ne_zero (mul_ne_zero hk0 hk1') (Polynomial.leadingCoeff_ne_zero.mpr hAne) hlc0
      have hmul_deg : (A * Polynomial.derivative (Polynomial.derivative A)).natDegree = 2 * k - 2 := by
        rw [Polynomial.natDegree_mul hAne hApp_ne, hApp_deg]; omega
      rw [← hmul_deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, hApp_lc]; ring
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc]
  rw [hterm1, hterm2]
  ring

-- y-coefficient extraction
private noncomputable def yCoeff (j : ℕ) (Q : Poly2) : Polynomial ℝ :=
  ∑ s ∈ Q.support.filter (fun s => s 1 = j), Polynomial.monomial (s 0) (Q.coeff s)

private lemma coeff_yCoeff (j i : ℕ) (Q : Poly2) :
    (yCoeff j Q).coeff i = Q.coeff (s0 i + s1 j) := by
  classical
  simp only [yCoeff, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  have hs0_0 : (s0 i + s1 j) 0 = i := by simp [s0, s1]
  have hs0_1 : (s0 i + s1 j) 1 = j := by simp [s0, s1]
  have huniq : ∀ s : Exp2, s 1 = j → s 0 = i → s = s0 i + s1 j := by
    intro s h1 h0; ext a; fin_cases a <;> simp [s0, s1, h0, h1]
  by_cases hmem : s0 i + s1 j ∈ Q.support
  · rw [Finset.sum_eq_single (s0 i + s1 j)]
    · simp [hs0_0]
    · intro b hb hne
      rw [Finset.mem_filter] at hb
      rw [if_neg]; intro h0; exact hne (huniq b hb.2 h0)
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, hs0_1⟩) hnot
  · rw [Finset.sum_eq_zero]
    · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
    · intro b hb
      rw [Finset.mem_filter] at hb
      rw [if_neg]; intro h0
      have := huniq b hb.2 h0
      rw [this] at hb; exact hmem hb.1

private lemma yCoeff_sub (j : ℕ) (P Q : Poly2) :
    yCoeff j (P - Q) = yCoeff j P - yCoeff j Q := by
  ext i; simp [coeff_yCoeff, coeff_sub]

private lemma yCoeff_pderiv0 (j : ℕ) (Q : Poly2) :
    yCoeff j (pderiv 0 Q) = Polynomial.derivative (yCoeff j Q) := by
  ext i
  rw [coeff_yCoeff, Polynomial.coeff_derivative, coeff_yCoeff, coeff_pderiv0]
  have h1 : (s0 i + s1 j) 0 = i := by simp [s0, s1]
  have h2 : s0 i + s1 j + s0 1 = s0 (i + 1) + s1 j := by
    ext a; fin_cases a <;> simp [s0, s1]
  rw [h1, h2]; push_cast; ring

private lemma yCoeff_pderiv1 (j : ℕ) (Q : Poly2) :
    yCoeff j (pderiv 1 Q) = Polynomial.C ((j + 1 : ℕ) : ℝ) * yCoeff (j + 1) Q := by
  ext i
  rw [coeff_yCoeff, Polynomial.coeff_C_mul, coeff_yCoeff, coeff_pderiv1]
  have h1 : (s0 i + s1 j) 1 = j := by simp [s0, s1]
  have h2 : s0 i + s1 j + s1 1 = s0 i + s1 (j + 1) := by
    ext a; fin_cases a <;> simp [s0, s1]
  rw [h1, h2]

private lemma yCoeff_mul_top {A B : ℕ} {P Q : Poly2}
    (hP : ∀ s ∈ P.support, s 1 ≤ A) (hQ : ∀ s ∈ Q.support, s 1 ≤ B) :
    yCoeff (A + B) (P * Q) = yCoeff A P * yCoeff B Q := by
  classical
  ext i
  rw [coeff_yCoeff, coeff_mul, Polynomial.coeff_mul]
  let f : ℕ × ℕ → Exp2 × Exp2 := fun ab => (s0 ab.1 + s1 A, s0 ab.2 + s1 B)
  have hf_inj : Function.Injective f := by
    intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
    have h1 : (f (a1, b1)).1 0 = (f (a2, b2)).1 0 := congrArg (fun p => p.1 0) h
    have h2 : (f (a1, b1)).2 0 = (f (a2, b2)).2 0 := congrArg (fun p => p.2 0) h
    simp only [f, Finsupp.add_apply, s0_0, s1_0, add_zero] at h1 h2
    exact Prod.ext h1 h2
  have hsub : (Finset.HasAntidiagonal.antidiagonal i).image f ⊆
      Finset.HasAntidiagonal.antidiagonal (s0 i + s1 (A + B)) := by
    intro xy hxy
    rcases Finset.mem_image.mp hxy with ⟨⟨a, b⟩, hab, rfl⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab ⊢
    ext k; fin_cases k <;> simp [f, s0, s1, hab]
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun x _ y _ h => hf_inj h)]
    refine Finset.sum_congr rfl fun ab _ => ?_
    simp only [f, coeff_yCoeff]
  · intro xy hxy hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    by_contra hne
    have h1 := hP xy.1 (mem_support_iff.mpr (left_ne_zero_of_mul hne))
    have h2 := hQ xy.2 (mem_support_iff.mpr (right_ne_zero_of_mul hne))
    have hsum1 : xy.1 1 + xy.2 1 = A + B := by
      have := congrArg (fun s : Exp2 => s 1) hxy; simpa [s0, s1] using this
    have hsum0 : xy.1 0 + xy.2 0 = i := by
      have := congrArg (fun s : Exp2 => s 0) hxy; simpa [s0, s1] using this
    have hA : xy.1 1 = A := by omega
    have hB : xy.2 1 = B := by omega
    apply hnot
    refine Finset.mem_image.mpr ⟨(xy.1 0, xy.2 0),
      Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum0, ?_⟩
    ext k
    · fin_cases k <;> simp [f, s0, s1, hA]
    · fin_cases k <;> simp [f, s0, s1, hB]

private lemma yCoeff_targetP (j : ℕ) :
    yCoeff j targetP = if j = 0 then 1 + Polynomial.X ^ 2 else if j = 2 then 1 else 0 := by
  ext i
  rw [coeff_yCoeff]
  have hP : targetP = monomial (s0 0 + s1 0) 1 + monomial (s0 2 + s1 0) 1 +
      monomial (s0 0 + s1 2) 1 := by
    simp only [targetP, s0, s1, Finsupp.single_zero, add_zero, zero_add, monomial_zero', map_one,
      X_pow_eq_monomial]
  rw [hP, coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial]
  have heq : ∀ a b : ℕ, (s0 a + s1 b = s0 i + s1 j) ↔ (a = i ∧ b = j) := by
    intro a b
    constructor
    · intro h
      have h0 := congrArg (fun s : Exp2 => s 0) h
      have h1 := congrArg (fun s : Exp2 => s 1) h
      simp only [Finsupp.add_apply, s0_0, s0_1, s1_0, s1_1, add_zero, zero_add] at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  simp only [heq]
  by_cases hj0 : j = 0
  · subst hj0
    by_cases hi0 : i = 0
    · subst hi0; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
    · by_cases hi2 : i = 2
      · subst hi2; simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
      · simp [hi0, hi2, Ne.symm hi0, Ne.symm hi2, Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · by_cases hj2 : j = 2
    · subst hj2
      by_cases hi0 : i = 0
      · subst hi0; simp [Polynomial.coeff_one]
      · simp [hi0, Ne.symm hi0, Polynomial.coeff_one]
    · simp [hj0, hj2, Ne.symm hj0, Ne.symm hj2]

private lemma ydeg_ge3_and_const {Q : Poly2} (hQ : Hdet Q = targetP) :
    let m := Q.support.sup (fun s => s 1)
    3 ≤ m ∧ (yCoeff m Q).natDegree = 0 ∧ Q.coeff (s1 m) ≠ 0 := by
  intro m
  have hm_le : ∀ s ∈ Q.support, s 1 ≤ m := fun s hs => Finset.le_sup (f := fun s => s 1) hs
  have hQne : Q ≠ 0 := by
    intro h0; rw [h0] at hQ
    have h0' : Hdet (0 : Poly2) = 0 := by simp [Hdet]
    rw [h0'] at hQ
    have := congrArg (eval ![0, 0]) hQ
    simp [targetP] at this
  have hQsupp : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQne
  have hm_att : ∃ s ∈ Q.support, s 1 = m := by
    obtain ⟨s, hs, hsm⟩ := Finset.exists_mem_eq_sup Q.support hQsupp (fun s => s 1)
    exact ⟨s, hs, hsm.symm⟩
  have hAm_ne : yCoeff m Q ≠ 0 := by
    obtain ⟨s, hs, hsm⟩ := hm_att
    intro h0
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff (s 0)) h0
    rw [coeff_yCoeff, Polynomial.coeff_zero] at hc
    have hseq : s0 (s 0) + s1 m = s := by rw [← hsm]; exact (exp2_eq_add s).symm
    rw [hseq] at hc
    exact (mem_support_iff.mp hs) hc
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have h11 : pderiv 1 (pderiv 1 Q) = 0 := by
      ext s
      rw [coeff_pderiv1, coeff_pderiv1, coeff_zero]
      have hnot : s + s1 1 + s1 1 ∉ Q.support := by
        intro hmem
        have := hm_le _ hmem
        simp only [Finsupp.add_apply, s1_1] at this
        omega
      rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero, mul_zero]
    have hev := congrArg (eval ![0, 0]) hQ
    rw [Hdet, h11, mul_zero, zero_sub] at hev
    simp only [targetP, map_neg, map_pow, map_add, map_one, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at hev
    have hsq : 0 ≤ (eval ![0, 0] (pderiv 0 (pderiv 1 Q))) ^ 2 := sq_nonneg _
    linarith
  have hQ00 : ∀ s ∈ (pderiv 0 (pderiv 0 Q)).support, s 1 ≤ m := by
    intro s hs
    have h0 : ∀ t ∈ (pderiv 0 Q).support, wt 0 1 t ≤ m := fun t ht => by
      simpa using pderiv0_wt_le (w0 := 0) (w1 := 1) (W := m) (fun u hu => by simpa [wt] using hm_le u hu) ht
    have h2 := pderiv0_wt_le (w0 := 0) (w1 := 1) (W := m) h0 hs
    simpa [wt] using h2
  have hQ1 : ∀ s ∈ (pderiv 1 Q).support, s 1 ≤ m - 1 := by
    intro s hs
    have := pderiv1_wt_le (w0 := 0) (w1 := 1) (W := m) (fun t ht => by simpa [wt] using hm_le t ht) hs
    simp only [wt, zero_mul, zero_add, one_mul] at this; omega
  have hQ11 : ∀ s ∈ (pderiv 1 (pderiv 1 Q)).support, s 1 ≤ m - 2 := by
    intro s hs
    have := pderiv1_wt_le (w0 := 0) (w1 := 1) (W := m - 1) (fun t ht => by simpa [wt] using hQ1 t ht) hs
    simp only [wt, zero_mul, zero_add, one_mul] at this; omega
  have hQ01 : ∀ s ∈ (pderiv 0 (pderiv 1 Q)).support, s 1 ≤ m - 1 := by
    intro s hs
    have := pderiv0_wt_le (w0 := 0) (w1 := 1) (W := m - 1) (fun t ht => by simpa [wt] using hQ1 t ht) hs
    simp only [wt, zero_mul, zero_add, one_mul] at this; omega
  have hyH : yCoeff (2 * m - 2) (Hdet Q) =
      Polynomial.C ((m : ℝ) * ((m : ℝ) - 1)) * yCoeff m Q *
        Polynomial.derivative (Polynomial.derivative (yCoeff m Q)) -
      Polynomial.C ((m : ℝ) ^ 2) * Polynomial.derivative (yCoeff m Q) ^ 2 := by
    have h2m1 : 2 * m - 2 = m + (m - 2) := by omega
    have h2m2 : 2 * m - 2 = (m - 1) + (m - 1) := by omega
    rw [Hdet, sq, yCoeff_sub]
    have ht1 : yCoeff (2 * m - 2) (pderiv 0 (pderiv 0 Q) * pderiv 1 (pderiv 1 Q)) =
        yCoeff m (pderiv 0 (pderiv 0 Q)) * yCoeff (m - 2) (pderiv 1 (pderiv 1 Q)) := by
      rw [h2m1]; exact yCoeff_mul_top hQ00 hQ11
    have ht2 : yCoeff (2 * m - 2) (pderiv 0 (pderiv 1 Q) * pderiv 0 (pderiv 1 Q)) =
        yCoeff (m - 1) (pderiv 0 (pderiv 1 Q)) * yCoeff (m - 1) (pderiv 0 (pderiv 1 Q)) := by
      rw [h2m2]; exact yCoeff_mul_top hQ01 hQ01
    rw [ht1, ht2, yCoeff_pderiv0, yCoeff_pderiv0, yCoeff_pderiv1, yCoeff_pderiv1,
      yCoeff_pderiv0, yCoeff_pderiv1]
    have hm1 : m - 2 + 1 = m - 1 := by omega
    have hm2 : m - 1 + 1 = m := by omega
    rw [hm1, hm2, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hderC : Polynomial.derivative (Polynomial.C (m : ℝ) * yCoeff m Q) =
        Polynomial.C (m : ℝ) * Polynomial.derivative (yCoeff m Q) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
    rw [hderC]
    simp only [map_mul, map_sub, map_one, map_pow]
    ring
  rw [hQ, yCoeff_targetP] at hyH
  have hm_ge3 : 3 ≤ m := by
    by_contra hlt
    have hm2 : m = 2 := by omega
    rw [hm2] at hyH
    simp only [show 2 * 2 - 2 = 2 by rfl, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat] at hyH
    by_cases hdeg : (yCoeff 2 Q).natDegree = 0
    · have hd1 : Polynomial.derivative (yCoeff 2 Q) = 0 := deriv_eq_zero_of_natDegree_zero hdeg
      rw [hd1] at hyH
      simp only [Polynomial.derivative_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at hyH
      exact one_ne_zero hyH
    · have hpos : 1 ≤ (yCoeff 2 Q).natDegree := by omega
      have hlc := ydeg_top_coeff_ne_zero (m := 2) (by omega) hpos
      simp only [Nat.cast_ofNat] at hlc
      rw [← hyH] at hlc
      have hneg : -((2 : ℝ) * ((yCoeff 2 Q).natDegree : ℝ) *
          (((yCoeff 2 Q).natDegree : ℝ) + 2 - 1)) * (yCoeff 2 Q).leadingCoeff ^ 2 < 0 := by
        have hk : (0 : ℝ) < ((yCoeff 2 Q).natDegree : ℝ) := by exact_mod_cast hpos
        have ha : 0 < (yCoeff 2 Q).leadingCoeff ^ 2 :=
          sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (hm2 ▸ hAm_ne))
        have hpos' : 0 < (2 : ℝ) * ((yCoeff 2 Q).natDegree : ℝ) *
            (((yCoeff 2 Q).natDegree : ℝ) + 2 - 1) * (yCoeff 2 Q).leadingCoeff ^ 2 := by
          have hk1 : (0 : ℝ) < ((yCoeff 2 Q).natDegree : ℝ) + 2 - 1 := by linarith
          positivity
        linarith
      by_cases hk1 : (yCoeff 2 Q).natDegree = 1
      · rw [hk1] at hlc hneg
        have h10 : (1 : Polynomial ℝ).coeff (2 * 1 - 2) = 1 := by
          change (1 : Polynomial ℝ).coeff 0 = 1
          exact Polynomial.coeff_one_zero
        rw [h10] at hlc
        linarith
      · have h2k : 2 * (yCoeff 2 Q).natDegree - 2 ≠ 0 := by omega
        rw [Polynomial.coeff_one, if_neg h2k] at hlc
        linarith
  have h2m_ne0 : 2 * m - 2 ≠ 0 := by omega
  have h2m_ne2 : 2 * m - 2 ≠ 2 := by omega
  rw [if_neg h2m_ne0, if_neg h2m_ne2] at hyH
  have hdeg0 : (yCoeff m Q).natDegree = 0 := by
    by_contra hne
    have hpos : 1 ≤ (yCoeff m Q).natDegree := by omega
    have hlc := ydeg_top_coeff_ne_zero (m := m) (by omega) hpos
    rw [← hyH, Polynomial.coeff_zero] at hlc
    have hneg : -((m : ℝ) * ((yCoeff m Q).natDegree : ℝ) *
        (((yCoeff m Q).natDegree : ℝ) + (m : ℝ) - 1)) * (yCoeff m Q).leadingCoeff ^ 2 < 0 := by
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hmPos : (0 : ℝ) < (m : ℝ) := by linarith
      have hkR : (0 : ℝ) < ((yCoeff m Q).natDegree : ℝ) := by exact_mod_cast hpos
      have hkm1 : (0 : ℝ) < ((yCoeff m Q).natDegree : ℝ) + (m : ℝ) - 1 := by linarith
      have ha : 0 < (yCoeff m Q).leadingCoeff ^ 2 :=
        sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hAm_ne)
      have hpos' : 0 < (m : ℝ) * ((yCoeff m Q).natDegree : ℝ) *
          (((yCoeff m Q).natDegree : ℝ) + (m : ℝ) - 1) * (yCoeff m Q).leadingCoeff ^ 2 := by positivity
      linarith
    linarith
  refine ⟨hm_ge3, hdeg0, ?_⟩
  intro h0
  apply hAm_ne
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
  rw [← hc]
  have hc0 : c = 0 := by
    have := congrArg (fun p : Polynomial ℝ => p.coeff 0) hc
    rw [Polynomial.coeff_C_zero, coeff_yCoeff] at this
    have hz : s0 0 + s1 m = s1 m := by simp [s0]
    rw [hz] at this
    exact this.trans h0
  rw [hc0, map_zero]

private lemma total_deg_ge4_and_Hdet_top_zero {Q : Poly2} (hQ : Hdet Q = targetP) :
    let d := Q.support.sup (wt 1 1)
    4 ≤ d ∧ Hdet (wtPart 1 1 d Q) = 0 := by
  intro d
  have hd_le : ∀ s ∈ Q.support, wt 1 1 s ≤ d := fun s hs => Finset.le_sup (f := wt 1 1) hs
  have hm := ydeg_ge3_and_const hQ
  set m := Q.support.sup (fun s => s 1)
  have hm3 : 3 ≤ m := hm.1
  have hsingle1 : s1 m ∈ Q.support := mem_support_iff.mpr hm.2.2
  have hd_ge3 : 3 ≤ d := by
    have := hd_le _ hsingle1
    rw [wt_s1, one_mul] at this
    omega
  have hwt := wtPart_Hdet (w0 := 1) (w1 := 1) (W := d) hd_le (by omega) (by omega)
  have h2d4 : 2 * d - 2 * 1 - 2 * 1 = 2 * d - 4 := by omega
  rw [h2d4, hQ] at hwt
  have hd_ge4 : 4 ≤ d := by
    by_contra hlt
    have hd3 : d = 3 := by omega
    rw [hd3] at hwt
    have hP2 : wtPart 1 1 (2 * 3 - 4) targetP = X 0 ^ 2 + X 1 ^ 2 := by
      ext s
      rw [coeff_wtPart]
      have hT : targetP = monomial (0 : Exp2) 1 + monomial (s0 2) 1 + monomial (s1 2) 1 := by
        simp only [targetP, s0, s1, monomial_zero', map_one, X_pow_eq_monomial]
      have hX2 : (X 0 ^ 2 + X 1 ^ 2 : Poly2) = monomial (s0 2) 1 + monomial (s1 2) 1 := by
        simp only [s0, s1, X_pow_eq_monomial]
      rw [hT, hX2, coeff_add, coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial]
      have hne0x : (0 : Exp2) ≠ s0 2 := by intro h; have := congrArg (fun f : Exp2 => f 0) h; simp [s0] at this
      have hne0y : (0 : Exp2) ≠ s1 2 := by intro h; have := congrArg (fun f : Exp2 => f 1) h; simp [s1] at this
      have hnexy : s0 2 ≠ s1 2 := by intro h; have := congrArg (fun f : Exp2 => f 0) h; simp [s0, s1] at this
      by_cases h0 : s = 0
      · subst h0; simp [wt, hne0x.symm, hne0y.symm]
      · by_cases hx : s = s0 2
        · subst hx; simp [wt, s0_0, s0_1, hne0x, hnexy, hnexy.symm]
        · by_cases hy : s = s1 2
          · subst hy; simp [wt, s1_0, s1_1, hne0y, hnexy, hnexy.symm]
          · simp [Ne.symm h0, Ne.symm hx, Ne.symm hy]
    rw [hP2] at hwt
    set F := wtPart 1 1 3 Q
    have hF00_wt : ∀ s ∈ (pderiv 0 (pderiv 0 F)).support, wt 1 1 s = 1 := by
      intro s hs
      have hFwt : wtPart 1 1 3 F = F := by
        ext t; rw [coeff_wtPart, coeff_wtPart]; split_ifs <;> rfl
      have h2' := pderiv0_wtPart_eq (w0 := 1) (w1 := 1) (W := 3) (by omega) F
      rw [hFwt] at h2'
      have h1' := pderiv0_wtPart_eq (w0 := 1) (w1 := 1) (W := 2) (by omega) (pderiv 0 F)
      rw [h2'] at h1'
      exact wtPart_mem_support (h1'.symm ▸ hs)
    set a := (pderiv 0 (pderiv 0 F)).coeff (s0 1)
    set b := (pderiv 0 (pderiv 0 F)).coeff (s1 1)
    have hF00_eq : pderiv 0 (pderiv 0 F) = C a * X 0 + C b * X 1 := by
      ext s
      rw [coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X]
      change (pderiv 0 (pderiv 0 F)).coeff s =
        a * (if s0 1 = s then 1 else 0) + b * (if s1 1 = s then 1 else 0)
      by_cases h0 : s = s0 1
      · subst h0
        have hne : s1 1 ≠ s0 1 := by intro h; have := congrArg (fun f : Exp2 => f 0) h; simp [s0, s1] at this
        simp [a, hne]
      · by_cases h1 : s = s1 1
        · subst h1
          have hne : s0 1 ≠ s1 1 := by intro h; have := congrArg (fun f : Exp2 => f 0) h; simp [s0, s1] at this
          simp [b, hne]
        · rw [if_neg (Ne.symm h0), if_neg (Ne.symm h1), mul_zero, mul_zero, add_zero]
          by_contra hne
          have hwt1 := hF00_wt s (mem_support_iff.mpr hne)
          simp only [wt, one_mul] at hwt1
          have : (s 0 = 1 ∧ s 1 = 0) ∨ (s 0 = 0 ∧ s 1 = 1) := by omega
          rcases this with ⟨hs0, hs1⟩ | ⟨hs0, hs1⟩
          · exact h0 (by ext k; fin_cases k <;> simp [s0, hs0, hs1])
          · exact h1 (by ext k; fin_cases k <;> simp [s1, hs0, hs1])
    have hex : ∃ x0 y0 : ℝ, x0 ^ 2 + y0 ^ 2 > 0 ∧ a * x0 + b * y0 = 0 := by
      by_cases hab : a = 0 ∧ b = 0
      · exact ⟨1, 0, by norm_num, by simp [hab.1, hab.2]⟩
      · refine ⟨-b, a, ?_, by ring⟩
        have hsq : 0 < a ^ 2 + b ^ 2 := by
          by_contra hle; push_neg at hle
          have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
          have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
          exact hab ⟨ha0, hb0⟩
        nlinarith
    obtain ⟨x0, y0, hpos, hlin⟩ := hex
    have hev := congrArg (eval ![x0, y0]) hwt
    rw [Hdet, hF00_eq] at hev
    simp only [map_add, map_pow, map_sub, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, hlin, zero_mul, zero_sub] at hev
    have hsq : 0 ≤ (eval ![x0, y0] (pderiv 0 (pderiv 1 F))) ^ 2 := sq_nonneg _
    linarith
  refine ⟨hd_ge4, ?_⟩
  rw [← hwt]
  ext s
  rw [coeff_wtPart, coeff_zero]
  split_ifs with hs
  · have hT : targetP = monomial (0 : Exp2) 1 + monomial (s0 2) 1 + monomial (s1 2) 1 := by
      simp only [targetP, s0, s1, monomial_zero', map_one, X_pow_eq_monomial]
    rw [hT, coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial]
    have h1 : (0 : Exp2) ≠ s := by intro h; rw [← h] at hs; simp [wt] at hs; omega
    have h2 : s0 2 ≠ s := by intro h; rw [← h] at hs; simp [wt, s0] at hs; omega
    have h3 : s1 2 ≠ s := by intro h; rw [← h] at hs; simp [wt, s1] at hs; omega
    simp [h1, h2, h3]
  · rfl

private lemma homog_Hdet_zero_eq_pow {d : ℕ} (hd : 4 ≤ d) {F : Poly2}
    (hFne : F ≠ 0) (hFwt : ∀ s ∈ F.support, wt 1 1 s = d) (hH : Hdet F = 0) :
    ∃ (c α β : ℝ), c ≠ 0 ∧ α ^ 2 + β ^ 2 = 1 ∧
      F = C c * (C α * X 0 + C β * X 1) ^ d := by
  set f : Polynomial ℝ := evalAt1_right F
  have hf_coeff : ∀ k : ℕ, f.coeff k =
      if k ≤ d then F.coeff (s0 k + s1 (d - k)) else 0 := by
    intro k
    have hFsum : F = ∑ s ∈ F.support, monomial s (F.coeff s) := as_sum F
    have hfev : f = ∑ s ∈ F.support, Polynomial.C (F.coeff s) * Polynomial.X ^ (s 0) := by
      conv_lhs => rw [show f = evalAt1_right F from rfl, hFsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [evalAt1_right, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp [Fin.prod_univ_two, Polynomial.C_eq_algebraMap]
    rw [hfev, Polynomial.finsetSum_coeff]
    by_cases hk : k ≤ d
    · rw [if_pos hk]
      have hs0_0 : (s0 k + s1 (d - k)) 0 = k := by simp [s0, s1]
      have huniq : ∀ s ∈ F.support, s 0 = k → s = s0 k + s1 (d - k) := by
        intro s hs h0
        have hwt := hFwt s hs; simp only [wt, one_mul] at hwt
        ext a; fin_cases a <;> simp [s0, s1, h0] <;> omega
      by_cases hmem : s0 k + s1 (d - k) ∈ F.support
      · rw [Finset.sum_eq_single (s0 k + s1 (d - k))]
        · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hs0_0]
        · intro b hb hne
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [if_neg (fun h => hne (huniq b hb h.symm)), mul_zero]
        · exact fun h => absurd hmem h
      · rw [Finset.sum_eq_zero]
        · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
        · intro b hb
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          rw [if_neg]; · ring
          · intro h; exact hmem (huniq b hb h.symm ▸ hb)
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hwt := hFwt b hb; simp only [wt, one_mul] at hwt
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [if_neg (by omega), mul_zero]
  have hf_ne : f ≠ 0 := by
    intro h0
    apply hFne
    ext s
    rw [coeff_zero]
    by_cases hs : s ∈ F.support
    · have hwt := hFwt s hs; simp only [wt, one_mul] at hwt
      have hc := congrArg (fun p : Polynomial ℝ => p.coeff (s 0)) h0
      rw [hf_coeff, if_pos (by omega), Polynomial.coeff_zero] at hc
      have hseq : s0 (s 0) + s1 (d - s 0) = s := by
        ext a; fin_cases a <;> simp [s0, s1] <;> omega
      rw [hseq] at hc; exact hc
    · exact MvPolynomial.notMem_support_iff.mp hs
  have hode_r : Polynomial.C (d : ℝ) * f * Polynomial.derivative (Polynomial.derivative f) =
      Polynomial.C ((d : ℝ) - 1) * Polynomial.derivative f ^ 2 := by
    have h0 := homog_Hdet_eval_right hFwt
    rw [hH, map_zero] at h0
    have hd1 : (Polynomial.C ((d : ℝ) - 1) : Polynomial ℝ) ≠ 0 := by
      intro h; have := congrArg (fun p : Polynomial ℝ => p.coeff 0) h
      simp at this; have : d = 1 := by exact_mod_cast sub_eq_zero.mp this
      omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left hd1)
  by_cases hdeg0 : f.natDegree = 0
  · obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
    have hcne : c ≠ 0 := fun h => hf_ne (by rw [← hc, h, map_zero])
    refine ⟨c, 0, 1, hcne, by norm_num, ?_⟩
    simp only [map_zero, zero_mul, map_one, one_mul, zero_add]
    ext s
    rw [coeff_C_mul, X_pow_eq_monomial, coeff_monomial]
    change F.coeff s = c * (if s1 d = s then 1 else 0)
    by_cases hs : s = s1 d
    · subst hs
      rw [if_pos rfl, mul_one]
      have h0 := congrArg (fun p : Polynomial ℝ => p.coeff 0) hc
      rw [Polynomial.coeff_C_zero, hf_coeff, if_pos (by omega), Nat.sub_zero] at h0
      have hz : s0 0 + s1 d = s1 d := by simp [s0]
      rw [hz] at h0; exact h0.symm
    · rw [if_neg (Ne.symm hs), mul_zero]
      by_contra hne
      have hwt := hFwt s (mem_support_iff.mpr hne); simp only [wt, one_mul] at hwt
      have hs0 : s 0 ≠ 0 := by
        intro h0'; apply hs; ext a; fin_cases a <;> simp [s1, h0'] <;> omega
      have hfc := congrArg (fun p : Polynomial ℝ => p.coeff (s 0)) hc
      rw [Polynomial.coeff_C, if_neg hs0, hf_coeff, if_pos (by omega)] at hfc
      have hseq : s0 (s 0) + s1 (d - s 0) = s := by
        ext a; fin_cases a <;> simp [s0, s1] <;> omega
      rw [hseq] at hfc; exact hne hfc.symm
  · have hpos : 1 ≤ f.natDegree := by omega
    have hf_deg : f.natDegree = d := by
      set k := f.natDegree
      have hfp_deg : (Polynomial.derivative f).natDegree = k - 1 := natDegree_deriv_charZero f
      have hfp_lc : (Polynomial.derivative f).leadingCoeff = (k : ℝ) * f.leadingCoeff :=
        leadingCoeff_deriv_charZero hpos
      have hterm2 : (Polynomial.derivative f ^ 2).coeff (2 * k - 2) =
          ((k : ℝ) * f.leadingCoeff) ^ 2 := by
        have hdeg2 : (Polynomial.derivative f ^ 2).natDegree = 2 * k - 2 := by
          rw [Polynomial.natDegree_pow, hfp_deg]; omega
        rw [← hdeg2, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_pow, hfp_lc]
      have hterm1 : (f * Polynomial.derivative (Polynomial.derivative f)).coeff (2 * k - 2) =
          (k : ℝ) * ((k : ℝ) - 1) * f.leadingCoeff ^ 2 := by
        by_cases hk1 : k = 1
        · rw [deriv_eq_zero_of_natDegree_zero (by rw [hfp_deg, hk1]), mul_zero,
            Polynomial.coeff_zero, hk1]; norm_num
        · have hk2 : 2 ≤ k := by omega
          have hfp_pos : 1 ≤ (Polynomial.derivative f).natDegree := by omega
          have hfpp_deg : (Polynomial.derivative (Polynomial.derivative f)).natDegree = k - 2 := by
            rw [natDegree_deriv_charZero, hfp_deg]; omega
          have hfpp_lc : (Polynomial.derivative (Polynomial.derivative f)).leadingCoeff =
              (k : ℝ) * ((k : ℝ) - 1) * f.leadingCoeff := by
            rw [leadingCoeff_deriv_charZero hfp_pos, hfp_deg, hfp_lc,
              Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
            ring
          have hfpp_ne : Polynomial.derivative (Polynomial.derivative f) ≠ 0 := by
            intro h
            have hlc0 : (Polynomial.derivative (Polynomial.derivative f)).leadingCoeff = 0 := by
              rw [h, Polynomial.leadingCoeff_zero]
            rw [hfpp_lc] at hlc0
            have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
            have hk1' : (k : ℝ) - 1 ≠ 0 := by
              intro h1; have : k = 1 := by exact_mod_cast sub_eq_zero.mp h1
              omega
            exact mul_ne_zero (mul_ne_zero hk0 hk1') (Polynomial.leadingCoeff_ne_zero.mpr hf_ne) hlc0
          have hmul_deg : (f * Polynomial.derivative (Polynomial.derivative f)).natDegree = 2 * k - 2 := by
            rw [Polynomial.natDegree_mul hf_ne hfpp_ne, hfpp_deg]; omega
          rw [← hmul_deg, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul, hfpp_lc]; ring
      have heq := congrArg (fun p : Polynomial ℝ => p.coeff (2 * k - 2)) hode_r
      simp only [mul_assoc, Polynomial.coeff_C_mul] at heq
      rw [hterm1, hterm2] at heq
      have hfac : ((k : ℝ) * ((k : ℝ) - (d : ℝ))) * f.leadingCoeff ^ 2 = 0 := by linear_combination heq
      have hkd : (k : ℝ) = (d : ℝ) := by
        rcases mul_eq_zero.mp hfac with h1 | h2
        · rcases mul_eq_zero.mp h1 with hk0 | hkd0
          · have : k = 0 := by exact_mod_cast hk0
            omega
          · exact sub_eq_zero.mp hkd0
        · exact absurd (eq_zero_of_pow_eq_zero h2) (Polynomial.leadingCoeff_ne_zero.mpr hf_ne)
      exact_mod_cast hkd
    let φ : ℝ →+* ℂ := Complex.ofRealHom
    set g : Polynomial ℂ := f.map φ
    have hg_deg : g.natDegree = d := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hf_deg]
    have hg_ode : Polynomial.C (d : ℂ) * g * Polynomial.derivative (Polynomial.derivative g) =
        Polynomial.C ((d : ℂ) - 1) * Polynomial.derivative g ^ 2 := by
      have h := congrArg (Polynomial.map φ) hode_r
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        ← Polynomial.derivative_map] at h
      simpa only [φ, map_sub, map_one, map_natCast] using h
    obtain ⟨cC, rC, hcC, hg_eq⟩ := complex_homog_ode (by omega) hg_deg hg_ode
    have hcoeff_d : g.coeff d = cC := by
      rw [hg_eq, Polynomial.coeff_C_mul]
      have h1 : ((Polynomial.X - Polynomial.C rC) ^ d).coeff d = 1 := by
        have hmon : ((Polynomial.X - Polynomial.C rC) ^ d).Monic := (Polynomial.monic_X_sub_C rC).pow d
        have hnd : ((Polynomial.X - Polynomial.C rC) ^ d).natDegree = d := by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        simpa [Polynomial.leadingCoeff, hnd] using hmon.leadingCoeff
      rw [h1, mul_one]
    have hc_real : cC = ((f.coeff d : ℝ) : ℂ) := by
      rw [← hcoeff_d, Polynomial.coeff_map]; rfl
    have hfd_ne : f.coeff d ≠ 0 := fun h => hcC (by rw [hc_real, h]; simp)
    have hcoeff_d1 : ((Polynomial.X - Polynomial.C rC) ^ d).coeff (d - 1) = -(d : ℂ) * rC := by
      rw [sub_eq_add_neg, add_pow, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single (d - 1)]
      · have hd1 : d - (d - 1) = 1 := by omega
        rw [hd1, pow_one, ← map_neg, mul_comm (Polynomial.X ^ (d - 1)), mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow,
          if_pos rfl, one_mul, Nat.choose_symm_of_eq_add (by omega : d = (d - 1) + 1),
          Nat.choose_one_right]
        ring
      · intro b hb hne
        rw [Finset.mem_range] at hb
        rw [mul_comm (Polynomial.X ^ b), mul_assoc, ← map_neg, ← map_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_mul_natCast, Polynomial.coeff_X_pow,
          if_neg (Ne.symm hne), zero_mul, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hr_real : rC = ((-(f.coeff (d - 1)) / ((d : ℝ) * f.coeff d) : ℝ) : ℂ) := by
      have h1 : g.coeff (d - 1) = cC * (-(d : ℂ) * rC) := by
        rw [hg_eq, Polynomial.coeff_C_mul, hcoeff_d1]
      have h2 : g.coeff (d - 1) = ((f.coeff (d - 1) : ℝ) : ℂ) := by
        rw [Polynomial.coeff_map]; rfl
      rw [h2, hc_real] at h1
      have hdR : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hfR : (f.coeff d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfd_ne
      apply mul_left_cancel₀ (mul_ne_zero hdR hfR)
      push_cast
      have hdiv : (d : ℂ) * (f.coeff d : ℂ) * (-(f.coeff (d - 1) : ℂ) / ((d : ℂ) * (f.coeff d : ℂ))) =
          -(f.coeff (d - 1) : ℂ) := mul_div_cancel₀ _ (mul_ne_zero hdR hfR)
      rw [hdiv]
      linear_combination h1
    set r0 : ℝ := -(f.coeff (d - 1)) / ((d : ℝ) * f.coeff d)
    set c0 : ℝ := f.coeff d
    have hf_eq : f = Polynomial.C c0 * (Polynomial.X - Polynomial.C r0) ^ d := by
      apply Polynomial.map_injective φ Complex.ofReal_injective
      change g = _
      rw [hg_eq, hc_real, hr_real]
      simp [φ, c0, r0]
    have hF_eq : F = C c0 * (X 0 - C r0 * X 1) ^ d := by
      set G : Poly2 := C c0 * (X 0 - C r0 * X 1) ^ d
      have hGwt : ∀ s ∈ G.support, wt 1 1 s = d := by
        intro s hs
        have hGexp : G = ∑ k ∈ Finset.range (d + 1),
            monomial (s0 k + s1 (d - k)) (c0 * (-r0) ^ (d - k) * (d.choose k : ℝ)) := by
          simp only [G, sub_eq_add_neg, add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← neg_mul, mul_pow, ← map_neg, ← map_pow, X_pow_eq_monomial, X_pow_eq_monomial]
          change C c0 * (monomial (s0 k) 1 * (C ((-r0) ^ (d - k)) * monomial (s1 (d - k)) 1) *
            (d.choose k : Poly2)) = _
          calc
            C c0 * (monomial (s0 k) 1 * (C ((-r0) ^ (d - k)) * monomial (s1 (d - k)) 1) *
                (d.choose k : Poly2))
                = (C c0 * C ((-r0) ^ (d - k)) * C (d.choose k : ℝ)) *
                    (monomial (s0 k) 1 * monomial (s1 (d - k)) 1) := by
                  rw [← map_natCast C]; ring
            _ = C (c0 * (-r0) ^ (d - k) * (d.choose k : ℝ)) *
                  monomial (s0 k + s1 (d - k)) 1 := by
                  rw [← map_mul, ← map_mul, monomial_mul, mul_one]
            _ = monomial (s0 k + s1 (d - k)) (c0 * (-r0) ^ (d - k) * (d.choose k : ℝ)) := by
                  rw [C_mul_monomial, mul_one]
        have hcoeff_ne := mem_support_iff.mp hs
        rw [hGexp, coeff_sum] at hcoeff_ne
        obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
        rw [Finset.mem_range] at hk
        rw [coeff_monomial] at hkne
        split_ifs at hkne with hseq
        · rw [← hseq]; simp [wt, s0, s1]; omega
        · exact absurd rfl hkne
      have hGev : evalAt1_right G = f := by
        rw [hf_eq]
        simp only [G, map_mul, map_pow, map_sub, evalAt1_right_C, evalAt1_right_X0, evalAt1_right_X1,
          mul_one]
      ext s
      by_cases hwt : wt 1 1 s = d
      · have hs0 : s 0 ≤ d := by simp only [wt, one_mul] at hwt; omega
        have hseq : s0 (s 0) + s1 (d - s 0) = s := by
          simp only [wt, one_mul] at hwt
          ext a; fin_cases a <;> simp [s0, s1] <;> omega
        have h1 : f.coeff (s 0) = F.coeff s := by rw [hf_coeff, if_pos hs0, hseq]
        have h2 : (evalAt1_right G).coeff (s 0) = G.coeff s := by
          have hGsum : G = ∑ t ∈ G.support, monomial t (G.coeff t) := as_sum G
          have hGev' : evalAt1_right G =
              ∑ t ∈ G.support, Polynomial.C (G.coeff t) * Polynomial.X ^ (t 0) := by
            conv_lhs => rw [hGsum]
            rw [map_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [evalAt1_right, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
            simp [Fin.prod_univ_two, Polynomial.C_eq_algebraMap]
          rw [hGev', Polynomial.finsetSum_coeff]
          have huniq : ∀ t ∈ G.support, t 0 = s 0 → t = s := by
            intro t ht h0
            have ht_wt := hGwt t ht; simp only [wt, one_mul] at ht_wt hwt
            ext a; fin_cases a <;> simp [h0] <;> omega
          by_cases hmem : s ∈ G.support
          · rw [Finset.sum_eq_single s]
            · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
            · intro b hb hne
              simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              rw [if_neg (fun h => hne (huniq b hb h.symm)), mul_zero]
            · exact fun h => absurd hmem h
          · rw [Finset.sum_eq_zero]
            · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
            · intro b hb
              simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              rw [if_neg]; · ring
              · intro h; exact hmem (huniq b hb h.symm ▸ hb)
        rw [← h1, ← hGev, h2]
      · have h1 : F.coeff s = 0 := by
          by_contra hne; exact hwt (hFwt s (mem_support_iff.mpr hne))
        have h2 : G.coeff s = 0 := by
          by_contra hne; exact hwt (hGwt s (mem_support_iff.mpr hne))
        rw [h1, h2]
    set N : ℝ := Real.sqrt (1 + r0 ^ 2)
    have hNpos : 0 < N := Real.sqrt_pos.mpr (by positivity)
    have hNsq : N ^ 2 = 1 + r0 ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨c0 * N ^ d, 1 / N, -r0 / N, mul_ne_zero hfd_ne (pow_ne_zero d (ne_of_gt hNpos)), ?_, ?_⟩
    · field_simp [ne_of_gt hNpos]; linarith [hNsq]
    · rw [hF_eq]
      have hlin : (C N * (C (1 / N) * X 0 + C (-r0 / N) * X 1) : Poly2) = X 0 - C r0 * X 1 := by
        have h1 : (C N * C (1 / N) : Poly2) = 1 := by
          rw [← map_mul, mul_one_div_cancel (ne_of_gt hNpos), map_one]
        have h2 : (C N * C (-r0 / N) : Poly2) = -C r0 := by
          rw [← map_mul, mul_div_cancel₀ _ (ne_of_gt hNpos), map_neg]
        rw [mul_add, ← mul_assoc, ← mul_assoc, h1, h2]
        ring
      calc
        C c0 * (X 0 - C r0 * X 1) ^ d
            = C c0 * (C N * (C (1 / N) * X 0 + C (-r0 / N) * X 1)) ^ d :=
              congrArg (fun p : Poly2 => C c0 * p ^ d) hlin.symm
        _ = C (c0 * N ^ d) * (C (1 / N) * X 0 + C (-r0 / N) * X 1) ^ d := by
              rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul]

-- Case 5a helper: weighted-homogeneous F with W > m * d cannot satisfy Hdet F = 0
private lemma no_solution_W_gt {m d W : ℕ} (hd : 0 < d) {F : Poly2}
    (hFwt : ∀ s ∈ F.support, wt m d s = W) (hHF : Hdet F = 0)
    (e0 : Exp2) (he0 : e0 ∈ F.support) (he0_max : ∀ s ∈ F.support, s 0 ≤ e0 0)
    (he0_0_pos : 1 ≤ e0 0) (he0_1_pos : 1 ≤ e0 1) : False := by
  set t0 : Exp2 := s0 (2 * e0 0 - 2) + s1 (2 * e0 1 - 2)
  have huniq_F : ∀ s ∈ F.support, s 0 = e0 0 → s = e0 := by
    intro s hs h0
    have hw1 := hFwt s hs
    have hw2 := hFwt e0 he0
    simp only [wt] at hw1 hw2
    have h1 : s 1 = e0 1 := by nlinarith
    ext a; fin_cases a <;> simp [h0, h1]
  have hterm1 : (pderiv 0 (pderiv 0 F) * pderiv 1 (pderiv 1 F)).coeff t0 =
      ((e0 0 : ℝ) * ((e0 0 : ℝ) - 1) * (e0 1 : ℝ) * ((e0 1 : ℝ) - 1)) * F.coeff e0 ^ 2 := by
    classical
    rw [coeff_mul]
    set x0 : Exp2 := s0 (e0 0 - 2) + s1 (e0 1)
    set y0 : Exp2 := s0 (e0 0) + s1 (e0 1 - 2)
    have hforce : ∀ x y : Exp2, x + y = t0 →
        (pderiv 0 (pderiv 0 F)).coeff x * (pderiv 1 (pderiv 1 F)).coeff y ≠ 0 →
        x + s0 1 + s0 1 = e0 ∧ y + s1 1 + s1 1 = e0 := by
      intro x y hxy hmul
      have hxF : x + s0 1 + s0 1 ∈ F.support := by
        have h1 := left_ne_zero_of_mul hmul
        rw [coeff_pderiv0, coeff_pderiv0] at h1
        exact mem_support_iff.mpr (right_ne_zero_of_mul (right_ne_zero_of_mul h1))
      have hyF : y + s1 1 + s1 1 ∈ F.support := by
        have h2 := right_ne_zero_of_mul hmul
        rw [coeff_pderiv1, coeff_pderiv1] at h2
        exact mem_support_iff.mpr (right_ne_zero_of_mul (right_ne_zero_of_mul h2))
      have hxle : x 0 + 2 ≤ e0 0 := by
        have := he0_max _ hxF; simp only [Finsupp.add_apply, s0_0] at this; omega
      have hyle : y 0 ≤ e0 0 := by
        have := he0_max _ hyF; simp only [Finsupp.add_apply, s1_0, add_zero] at this; omega
      have hsum0 : x 0 + y 0 = 2 * e0 0 - 2 := by
        have := congrArg (fun f : Exp2 => f 0) hxy
        simp only [Finsupp.add_apply, t0, s0_0, s1_0, add_zero] at this; exact this
      have hx0eq : (x + s0 1 + s0 1) 0 = e0 0 := by simp only [Finsupp.add_apply, s0_0]; omega
      have hy0eq : (y + s1 1 + s1 1) 0 = e0 0 := by simp only [Finsupp.add_apply, s1_0, add_zero]; omega
      exact ⟨huniq_F _ hxF hx0eq, huniq_F _ hyF hy0eq⟩
    by_cases h20 : 2 ≤ e0 0 ∧ 2 ≤ e0 1
    · have hxy0 : (x0, y0) ∈ Finset.HasAntidiagonal.antidiagonal t0 := by
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        ext a; fin_cases a <;> simp [x0, y0, t0, s0, s1] <;> omega
      rw [Finset.sum_eq_single (x0, y0)]
      · rw [coeff_pderiv0, coeff_pderiv0, coeff_pderiv1, coeff_pderiv1]
        have hx' : x0 + s0 1 + s0 1 = e0 := by ext a; fin_cases a <;> simp [x0, s0, s1] <;> omega
        have hy' : y0 + s1 1 + s1 1 = e0 := by ext a; fin_cases a <;> simp [y0, s0, s1] <;> omega
        have hx0 : x0 0 + 1 = e0 0 - 1 := by simp [x0, s0, s1]; omega
        have hx1 : (x0 + s0 1) 0 + 1 = e0 0 := by simp [x0, s0, s1]; omega
        have hy0 : y0 1 + 1 = e0 1 - 1 := by simp [y0, s0, s1]; omega
        have hy1 : (y0 + s1 1) 1 + 1 = e0 1 := by simp [y0, s0, s1]; omega
        rw [hx', hy', hx0, hx1, hy0, hy1, Nat.cast_sub (by omega : 1 ≤ e0 0),
          Nat.cast_sub (by omega : 1 ≤ e0 1), Nat.cast_one]
        ring
      · intro ⟨x, y⟩ hxy hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
        by_contra hmul
        obtain ⟨hxeq, hyeq⟩ := hforce x y hxy hmul
        apply hne
        apply Prod.ext
        · ext a; have := congrArg (fun f : Exp2 => f a) hxeq
          fin_cases a <;> simp [x0, s0, s1] at this ⊢ <;> omega
        · ext a; have := congrArg (fun f : Exp2 => f a) hyeq
          fin_cases a <;> simp [y0, s0, s1] at this ⊢ <;> omega
      · exact fun h => absurd hxy0 h
    · have hrhs : ((e0 0 : ℝ) * ((e0 0 : ℝ) - 1) * (e0 1 : ℝ) * ((e0 1 : ℝ) - 1)) * F.coeff e0 ^ 2 = 0 := by
        have : e0 0 = 1 ∨ e0 1 = 1 := by omega
        rcases this with h | h <;> simp [h]
      rw [hrhs]
      refine Finset.sum_eq_zero fun ⟨x, y⟩ hxy => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      by_contra hmul
      obtain ⟨hxeq, hyeq⟩ := hforce x y hxy hmul
      have hx0 := congrArg (fun f : Exp2 => f 0) hxeq
      have hy1 := congrArg (fun f : Exp2 => f 1) hyeq
      simp only [Finsupp.add_apply, s0_0, s1_1] at hx0 hy1
      omega
  have hterm2 : (pderiv 0 (pderiv 1 F) ^ 2).coeff t0 =
      ((e0 0 : ℝ) * (e0 1 : ℝ)) ^ 2 * F.coeff e0 ^ 2 := by
    classical
    rw [sq, coeff_mul]
    set z0 : Exp2 := s0 (e0 0 - 1) + s1 (e0 1 - 1)
    have hzz0 : (z0, z0) ∈ Finset.HasAntidiagonal.antidiagonal t0 := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      ext a; fin_cases a <;> simp [z0, t0, s0, s1] <;> omega
    rw [Finset.sum_eq_single (z0, z0)]
    · rw [coeff_pderiv0, coeff_pderiv1]
      have hz' : z0 + s0 1 + s1 1 = e0 := by ext a; fin_cases a <;> simp [z0, s0, s1] <;> omega
      have hz0 : z0 0 + 1 = e0 0 := by simp [z0, s0, s1]; omega
      have hz1 : (z0 + s0 1) 1 + 1 = e0 1 := by simp [z0, s0, s1]; omega
      rw [hz', hz0, hz1]; ring
    · intro ⟨x, y⟩ hxy hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      by_contra hmul
      have hxF : x + s0 1 + s1 1 ∈ F.support := by
        have h1 := left_ne_zero_of_mul hmul
        rw [coeff_pderiv0, coeff_pderiv1] at h1
        exact mem_support_iff.mpr (right_ne_zero_of_mul (right_ne_zero_of_mul h1))
      have hyF : y + s0 1 + s1 1 ∈ F.support := by
        have h2 := right_ne_zero_of_mul hmul
        rw [coeff_pderiv0, coeff_pderiv1] at h2
        exact mem_support_iff.mpr (right_ne_zero_of_mul (right_ne_zero_of_mul h2))
      have hxle : x 0 + 1 ≤ e0 0 := by
        have := he0_max _ hxF; simp only [Finsupp.add_apply, s0_0, s1_0, add_zero] at this; omega
      have hyle : y 0 + 1 ≤ e0 0 := by
        have := he0_max _ hyF; simp only [Finsupp.add_apply, s0_0, s1_0, add_zero] at this; omega
      have hsum0 : x 0 + y 0 = 2 * e0 0 - 2 := by
        have := congrArg (fun f : Exp2 => f 0) hxy
        simp only [Finsupp.add_apply, t0, s0_0, s1_0, add_zero] at this; exact this
      have hxeq := huniq_F _ hxF (by simp only [Finsupp.add_apply, s0_0, s1_0, add_zero]; omega)
      have hyeq := huniq_F _ hyF (by simp only [Finsupp.add_apply, s0_0, s1_0, add_zero]; omega)
      apply hne
      apply Prod.ext
      · ext a; have := congrArg (fun f : Exp2 => f a) hxeq
        fin_cases a <;> simp [z0, s0, s1] at this ⊢ <;> omega
      · ext a; have := congrArg (fun f : Exp2 => f a) hyeq
        fin_cases a <;> simp [z0, s0, s1] at this ⊢ <;> omega
    · exact fun h => absurd hzz0 h
  have hcoeff0 := congrArg (coeff t0) hHF
  rw [Hdet, coeff_sub, coeff_zero, hterm1, hterm2] at hcoeff0
  have hneg : -((e0 0 : ℝ) * (e0 1 : ℝ) * ((e0 0 : ℝ) + (e0 1 : ℝ) - 1)) * F.coeff e0 ^ 2 < 0 := by
    have ha : (0 : ℝ) < (e0 0 : ℝ) := by exact_mod_cast he0_0_pos
    have hb : (0 : ℝ) < (e0 1 : ℝ) := by exact_mod_cast he0_1_pos
    have ha1 : (1 : ℝ) ≤ (e0 0 : ℝ) := by exact_mod_cast he0_0_pos
    have hb1 : (1 : ℝ) ≤ (e0 1 : ℝ) := by exact_mod_cast he0_1_pos
    have hab1 : (0 : ℝ) < (e0 0 : ℝ) + (e0 1 : ℝ) - 1 := by linarith
    have hc : 0 < F.coeff e0 ^ 2 := sq_pos_of_ne_zero (mem_support_iff.mp he0)
    have hpos' : 0 < (e0 0 : ℝ) * (e0 1 : ℝ) * ((e0 0 : ℝ) + (e0 1 : ℝ) - 1) * F.coeff e0 ^ 2 := by positivity
    linarith
  linarith

private lemma no_solution_aligned {d : ℕ} (hd : 4 ≤ d) {Q : Poly2} (hQ : Hdet Q = targetP)
    (hdeg : ∀ s ∈ Q.support, wt 1 1 s ≤ d)
    (htop : ∃ c : ℝ, c ≠ 0 ∧ wtPart 1 1 d Q = C c * X 0 ^ d) : False := by
  obtain ⟨c0, hc0, htop_eq⟩ := htop
  have hm_prop := ydeg_ge3_and_const hQ
  set m := Q.support.sup (fun s => s 1)
  have hm3 : 3 ≤ m := hm_prop.1
  have hm_const : Q.coeff (s1 m) ≠ 0 := hm_prop.2.2
  have hm_le : ∀ s ∈ Q.support, s 1 ≤ m := fun s hs => Finset.le_sup (f := fun s => s 1) hs
  have hmd : m < d := by
    have hmem : s1 m ∈ Q.support := mem_support_iff.mpr hm_const
    have hle := hdeg _ hmem
    rw [wt_s1, one_mul] at hle
    by_contra hge
    have hmeq : m = d := by omega
    have hc : (wtPart 1 1 d Q).coeff (s1 m) = Q.coeff (s1 m) := by
      rw [coeff_wtPart, if_pos (by simp [wt, s1, hmeq])]
    rw [htop_eq, coeff_C_mul, X_pow_eq_monomial, coeff_monomial] at hc
    have hne : s0 d ≠ s1 m := by
      intro h; have := congrArg (fun f : Exp2 => f 0) h; simp [s0, s1] at this; omega
    change c0 * (if s0 d = s1 m then 1 else 0) = Q.coeff (s1 m) at hc
    rw [if_neg hne, mul_zero] at hc
    exact hm_const hc.symm
  set W := Q.support.sup (wt m d)
  have hW_le : ∀ s ∈ Q.support, wt m d s ≤ W := fun s hs => Finset.le_sup (f := wt m d) hs
  have hsingle0_coeff : Q.coeff (s0 d) = c0 := by
    have hc := congrArg (coeff (s0 d)) htop_eq
    rw [coeff_wtPart, if_pos (by simp [wt, s0]), coeff_C_mul, X_pow_eq_monomial, coeff_monomial] at hc
    simpa [s0] using hc
  have hsingle0_mem : s0 d ∈ Q.support := mem_support_iff.mpr (hsingle0_coeff ▸ hc0)
  have hW_ge : m * d ≤ W := by
    have := hW_le _ hsingle0_mem
    rwa [wt_s0] at this
  have hW_big : 2 * d < 2 * W - 2 * m - 2 * d := by
    have : 2 * (m * d) > 2 * m + 4 * d := by nlinarith
    omega
  have hHF : Hdet (wtPart m d W Q) = 0 := by
    have hwt := wtPart_Hdet (w0 := m) (w1 := d) (W := W) hW_le (by nlinarith) (by nlinarith)
    rw [hQ] at hwt
    rw [← hwt]
    ext s
    rw [coeff_wtPart, coeff_zero]
    split_ifs with hs
    · have hT : targetP = monomial (0 : Exp2) 1 + monomial (s0 2) 1 + monomial (s1 2) 1 := by
        simp only [targetP, s0, s1, monomial_zero', map_one, X_pow_eq_monomial]
      rw [hT, coeff_add, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial]
      have h1 : (0 : Exp2) ≠ s := by intro h; rw [← h] at hs; simp [wt] at hs; omega
      have h2 : s0 2 ≠ s := by intro h; rw [← h] at hs; simp [wt, s0] at hs; omega
      have h3 : s1 2 ≠ s := by intro h; rw [← h] at hs; simp [wt, s1] at hs; omega
      simp [h1, h2, h3]
    · rfl
  set F := wtPart m d W Q
  have hFwt : ∀ s ∈ F.support, wt m d s = W := fun s hs => wtPart_mem_support hs
  have hFsupp_nonempty : F.support.Nonempty := by
    have hQne : Q.support.Nonempty := ⟨s0 d, hsingle0_mem⟩
    obtain ⟨s, hs, hsw⟩ := Finset.exists_mem_eq_sup Q.support hQne (wt m d)
    refine ⟨s, mem_support_iff.mpr ?_⟩
    rw [coeff_wtPart, if_pos hsw.symm]
    exact mem_support_iff.mp hs
  by_cases hWgt : m * d < W
  · obtain ⟨e0, he0, he0_max⟩ := Finset.exists_max_image F.support (fun s => s 0) hFsupp_nonempty
    have he0_wt : m * e0 0 + d * e0 1 = W := hFwt e0 he0
    have he0_in_Q : e0 ∈ Q.support := by
      have hne := mem_support_iff.mp he0
      rw [coeff_wtPart] at hne
      by_contra hnot
      rw [MvPolynomial.notMem_support_iff.mp hnot, ite_self] at hne; exact hne rfl
    have he0_0_le : e0 0 ≤ d := by
      have := hdeg e0 he0_in_Q; simp only [wt, one_mul] at this; omega
    have he0_1_le : e0 1 ≤ m := hm_le e0 he0_in_Q
    have he0_0_pos : 1 ≤ e0 0 := by
      by_contra h0; have : e0 0 = 0 := by omega
      rw [this, mul_zero, zero_add] at he0_wt
      have : d * e0 1 ≤ d * m := Nat.mul_le_mul_left d he0_1_le
      nlinarith
    have he0_1_pos : 1 ≤ e0 1 := by
      by_contra h0; have : e0 1 = 0 := by omega
      rw [this, mul_zero, add_zero] at he0_wt
      have : m * e0 0 ≤ m * d := Nat.mul_le_mul_left m he0_0_le
      nlinarith
    exact no_solution_W_gt (by omega) hFwt hHF e0 he0 he0_max he0_0_pos he0_1_pos
  · have hWeq : W = m * d := by omega
    have hFwt' : ∀ s ∈ F.support, wt m d s = m * d := fun s hs => (hFwt s hs).trans hWeq
    set h : Polynomial ℝ := evalAt1_left F
    have hh_coeff : ∀ k : ℕ, h.coeff k =
        ∑ s ∈ F.support, if s 1 = k then F.coeff s else 0 := by
      intro k
      have hFsum : F = ∑ s ∈ F.support, monomial s (F.coeff s) := as_sum F
      have hhev : h = ∑ s ∈ F.support, Polynomial.C (F.coeff s) * Polynomial.X ^ (s 1) := by
        conv_lhs => rw [show h = evalAt1_left F from rfl, hFsum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [evalAt1_left, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        simp [Fin.prod_univ_two, Polynomial.C_eq_algebraMap]
      rw [hhev, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hk : k = s 1
      · rw [if_pos hk, if_pos hk.symm, mul_one]
      · rw [if_neg hk, if_neg (Ne.symm hk), mul_zero]
    have hh_0 : h.eval 0 ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, hh_coeff]
      have hmem : s0 d ∈ F.support := by
        rw [mem_support_iff, coeff_wtPart, if_pos (by rw [wt_s0, hWeq]), hsingle0_coeff]
        exact hc0
      rw [Finset.sum_eq_single (s0 d)]
      · rw [if_pos (s0_1 d)]
        exact mem_support_iff.mp hmem
      · intro s hs hne
        rw [if_neg]; intro hs1
        have hw := hFwt' s hs; simp only [wt, hs1, mul_zero, add_zero] at hw
        have hs0 : s 0 = d := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hw
        exact hne (by ext a; fin_cases a <;> simp [s0, hs0, hs1])
      · exact fun h => absurd hmem h
    have hh_cm : h.coeff m ≠ 0 := by
      rw [hh_coeff]
      have hmem : s1 m ∈ F.support := by
        rw [mem_support_iff, coeff_wtPart, if_pos (by rw [wt_s1, hWeq, mul_comm])]
        exact hm_const
      rw [Finset.sum_eq_single (s1 m)]
      · rw [if_pos (s1_1 m)]
        exact mem_support_iff.mp hmem
      · intro s hs hne
        rw [if_neg]; intro hs1
        have hw := hFwt' s hs; simp only [wt, hs1] at hw
        have hs0 : s 0 = 0 := by nlinarith
        exact hne (by ext a; fin_cases a <;> simp [s1, hs0, hs1])
      · exact fun h => absurd hmem h
    have hh_deg : h.natDegree = m := by
      apply le_antisymm
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        rw [hh_coeff]
        refine Finset.sum_eq_zero fun s hs => ?_
        have hsQ : s ∈ Q.support := by
          have hne := mem_support_iff.mp hs; rw [coeff_wtPart] at hne
          by_contra hnot; rw [MvPolynomial.notMem_support_iff.mp hnot, ite_self] at hne; exact hne rfl
        have := hm_le s hsQ
        rw [if_neg (by omega)]
      · exact Polynomial.le_natDegree_of_ne_zero hh_cm
    have hode_r :
        (Polynomial.C ((m : ℝ) ^ 2 * ((d : ℝ) - 1)) * h -
          Polynomial.C ((d : ℝ) - (m : ℝ)) * Polynomial.X * Polynomial.derivative h) *
          Polynomial.derivative (Polynomial.derivative h) =
        Polynomial.C ((d : ℝ) * ((m : ℝ) - 1) ^ 2) * Polynomial.derivative h ^ 2 := by
      have h0 := weighted_Hdet_eval_left hFwt'
      rw [hHF, map_zero, mul_zero] at h0
      have hdne : (Polynomial.C (d : ℝ) : Polynomial ℝ) ≠ 0 := by
        intro hz; have := congrArg (fun p : Polynomial ℝ => p.coeff 0) hz
        simp at this; omega
      have hfac : Polynomial.C (d : ℝ) *
          ((Polynomial.C ((m : ℝ) ^ 2 * ((d : ℝ) - 1)) * h -
              Polynomial.C ((d : ℝ) - (m : ℝ)) * Polynomial.X * Polynomial.derivative h) *
              Polynomial.derivative (Polynomial.derivative h) -
            Polynomial.C ((d : ℝ) * ((m : ℝ) - 1) ^ 2) * Polynomial.derivative h ^ 2) = 0 := by
        have h0' := h0.symm
        simp only [map_mul, map_pow] at h0' ⊢
        linear_combination h0'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hdne)
    let φ : ℝ →+* ℂ := Complex.ofRealHom
    set g : Polynomial ℂ := h.map φ
    have hg_deg : g.natDegree = m := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hh_deg]
    have hg_0 : g.eval 0 ≠ 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero]
      exact Complex.ofReal_ne_zero.mpr hh_0
    have hg_ode : (Polynomial.C ((m : ℂ) ^ 2 * ((d : ℂ) - 1)) * g -
        Polynomial.C ((d : ℂ) - (m : ℂ)) * Polynomial.X * Polynomial.derivative g) *
        Polynomial.derivative (Polynomial.derivative g) =
      Polynomial.C ((d : ℂ) * ((m : ℂ) - 1) ^ 2) * Polynomial.derivative g ^ 2 := by
      have h1 := congrArg (Polynomial.map φ) hode_r
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, ← Polynomial.derivative_map] at h1
      simpa only [φ, map_mul, map_sub, map_pow, map_one, map_natCast] using h1
    exact complex_weighted_ode hm3 hmd hg_deg hg_0 hg_ode

private lemma no_solution_targetP : ¬ ∃ Q : Poly2, Hdet Q = targetP := by
  rintro ⟨Q, hQ⟩
  have h4 := total_deg_ge4_and_Hdet_top_zero hQ
  set d := Q.support.sup (wt 1 1)
  have hd4 : 4 ≤ d := h4.1
  have hHF : Hdet (wtPart 1 1 d Q) = 0 := h4.2
  have hFne : wtPart 1 1 d Q ≠ 0 := by
    have hQne : Q.support.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have : Q = 0 := MvPolynomial.support_eq_empty.mp hempty
      rw [this] at hQ; simp [Hdet] at hQ
      have := congrArg (eval ![0, 0]) hQ; simp [targetP] at this
    obtain ⟨s, hs, hsw⟩ := Finset.exists_mem_eq_sup Q.support hQne (wt 1 1)
    intro h0
    have := congrArg (coeff s) h0
    rw [coeff_wtPart, if_pos hsw.symm, coeff_zero] at this
    exact (mem_support_iff.mp hs) this
  have hFwt : ∀ s ∈ (wtPart 1 1 d Q).support, wt 1 1 s = d := fun s hs => wtPart_mem_support hs
  obtain ⟨c, α, β, hc, hαβ, hFeq⟩ := homog_Hdet_zero_eq_pow hd4 hFne hFwt hHF
  set Q' := rot α β Q
  have hQ' : Hdet Q' = targetP := by
    rw [Hdet_rot hαβ, hQ, rot_targetP hαβ]
  have hrot_wt_le : ∀ (P : Poly2) (k : ℕ), (∀ s ∈ P.support, wt 1 1 s ≤ k) →
      ∀ s ∈ (rot α β P).support, wt 1 1 s ≤ k := by
    intro P k hPk
    have hsum : P = ∑ t ∈ P.support, monomial t (P.coeff t) := as_sum P
    rw [hsum, map_sum]
    intro s hs
    have hne := mem_support_iff.mp hs
    rw [coeff_sum] at hne
    obtain ⟨t, ht, htne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have htk := hPk t ht
    have hmon_wt : ∀ (u v : Poly2) (a b : ℕ),
        (∀ r ∈ u.support, wt 1 1 r ≤ a) → (∀ r ∈ v.support, wt 1 1 r ≤ b) →
        ∀ r ∈ (u * v).support, wt 1 1 r ≤ a + b := by
      intro u v a b hu hv r hr
      have hne' := mem_support_iff.mp hr
      rw [coeff_mul] at hne'
      obtain ⟨xy, hxy, hmul⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
      have := wt_add 1 1 xy.1 xy.2
      rw [hxy] at this
      have := hu xy.1 (mem_support_iff.mpr (left_ne_zero_of_mul hmul))
      have := hv xy.2 (mem_support_iff.mpr (right_ne_zero_of_mul hmul))
      omega
    have hpow_wt : ∀ (u : Poly2) (n : ℕ), (∀ r ∈ u.support, wt 1 1 r ≤ 1) →
        ∀ r ∈ (u ^ n).support, wt 1 1 r ≤ n := by
      intro u n hu
      induction n with
      | zero =>
        intro r hr
        rw [pow_zero, mem_support_iff, ← C_1, coeff_C] at hr
        have : r = 0 := by by_contra hne'; rw [if_neg (Ne.symm hne')] at hr; exact hr rfl
        simp [this, wt]
      | succ n ih =>
        rw [pow_succ]
        exact hmon_wt (u ^ n) u n 1 ih hu
    have hlin_wt : ∀ (p q : ℝ) (r : Exp2),
        r ∈ (C p * X 0 + C q * X 1 : Poly2).support → wt 1 1 r ≤ 1 := by
      intro p q r hr
      rw [mem_support_iff, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X] at hr
      change p * (if s0 1 = r then 1 else 0) + q * (if s1 1 = r then 1 else 0) ≠ 0 at hr
      by_cases h0 : r = s0 1
      · simp [h0, wt, s0]
      · by_cases h1 : r = s1 1
        · simp [h1, wt, s1]
        · rw [if_neg (Ne.symm h0), if_neg (Ne.symm h1)] at hr; simp at hr
    have hrot_mon : rot α β (monomial t (P.coeff t)) =
        C (P.coeff t) * ((C α * X 0 + C (-β) * X 1) ^ (t 0) * (C β * X 0 + C α * X 1) ^ (t 1)) := by
      rw [rot, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, C_eq_algebraMap,
        map_neg, neg_mul]
      ring
    rw [hrot_mon] at htne
    have hC_wt : ∀ (a : ℝ) (r : Exp2), r ∈ (C a : Poly2).support → wt 1 1 r ≤ 0 := by
      intro a r hr
      rw [mem_support_iff, coeff_C] at hr
      have : r = 0 := by by_contra hne'; rw [if_neg (Ne.symm hne')] at hr; exact hr rfl
      simp [this, wt]
    have hle := hmon_wt _ _ 0 (t 0 + t 1) (hC_wt _)
      (hmon_wt _ _ (t 0) (t 1) (hpow_wt _ _ (hlin_wt α (-β))) (hpow_wt _ _ (hlin_wt β α)))
      s (mem_support_iff.mpr htne)
    simp only [wt, one_mul] at htk
    omega
  have hQ'_le : ∀ s ∈ Q'.support, wt 1 1 s ≤ d :=
    hrot_wt_le Q d (fun s hs => Finset.le_sup (f := wt 1 1) hs)
  have hsplit : Q = wtPart 1 1 d Q + (Q - wtPart 1 1 d Q) := by ring
  have hlow : ∀ s ∈ (Q - wtPart 1 1 d Q).support, wt 1 1 s ≤ d - 1 := by
    intro s hs
    have hne := mem_support_iff.mp hs
    rw [coeff_sub, coeff_wtPart] at hne
    by_cases hwd : wt 1 1 s = d
    · rw [if_pos hwd, sub_self] at hne; exact absurd rfl hne
    · rw [if_neg hwd, sub_zero] at hne
      have := Finset.le_sup (f := wt 1 1) (mem_support_iff.mpr hne)
      omega
  have hrot_low : ∀ s ∈ (rot α β (Q - wtPart 1 1 d Q)).support, wt 1 1 s ≤ d - 1 :=
    hrot_wt_le _ (d - 1) hlow
  have hrot_top : rot α β (wtPart 1 1 d Q) = C c * X 0 ^ d := by
    rw [hFeq, map_mul, map_pow, map_add, map_mul, map_mul, rot_C, rot_C, rot_C, rot_X0, rot_X1]
    have hlin : C α * (C α * X 0 - C β * X 1) + C β * (C β * X 0 + C α * X 1) = (X (0 : Fin 2) : Poly2) := by
      have h1 : C α ^ 2 + C β ^ 2 = (1 : Poly2) := by
        rw [← map_pow, ← map_pow, ← map_add, hαβ, map_one]
      linear_combination (X (0 : Fin 2) : Poly2) * h1
    rw [hlin]
  have hwtQ' : wtPart 1 1 d Q' = C c * X 0 ^ d := by
    ext s
    rw [coeff_wtPart]
    have hQ'split : Q' = C c * X 0 ^ d + rot α β (Q - wtPart 1 1 d Q) := by
      calc Q' = rot α β (wtPart 1 1 d Q + (Q - wtPart 1 1 d Q)) := by rw [← hsplit]
        _ = rot α β (wtPart 1 1 d Q) + rot α β (Q - wtPart 1 1 d Q) := map_add _ _ _
        _ = C c * X 0 ^ d + rot α β (Q - wtPart 1 1 d Q) := by rw [hrot_top]
    rw [hQ'split, coeff_add]
    by_cases hwd : wt 1 1 s = d
    · rw [if_pos hwd]
      have h0 : (rot α β (Q - wtPart 1 1 d Q)).coeff s = 0 := by
        by_contra hne
        have := hrot_low s (mem_support_iff.mpr hne)
        omega
      rw [h0, add_zero]
    · rw [if_neg hwd]
      rw [coeff_C_mul, X_pow_eq_monomial, coeff_monomial]
      change 0 = c * (if s0 d = s then 1 else 0)
      have hne : s0 d ≠ s := by intro h; rw [← h] at hwd; simp [wt, s0] at hwd
      rw [if_neg hne, mul_zero]
  exact no_solution_aligned hd4 hQ' hQ'_le ⟨c, hc, hwtQ'⟩

end OMA.P_mo_433201

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433201.main) := by
  intro h
  obtain ⟨Q, hQ⟩ := h 2 (by omega) OMA.P_mo_433201.targetP
  rw [OMA.P_mo_433201.hessian_det_eq_Hdet] at hQ
  exact OMA.P_mo_433201.no_solution_targetP ⟨Q, hQ⟩
