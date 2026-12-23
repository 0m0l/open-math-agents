import OMAStatements.S_mo_259202

open OMA.S_mo_259202
open MvPolynomial

namespace OMA.P_mo_259202

abbrev P2 := MvPolynomial (Fin 2) ℤ
abbrev Aut2 := P2 ≃ₐ[ℤ] P2

noncomputable def LF (p : P2) : P2 := MvPolynomial.homogeneousComponent p.totalDegree p

lemma int_not_isField : ¬ IsField ℤ := by
  intro h
  obtain ⟨u, hu⟩ := h.mul_inv_cancel (show (2 : ℤ) ≠ 0 by omega)
  omega

-- Section 1: Degree and leading homogeneous component lemmas

lemma homogeneousComponent_top_ne_zero {p : P2} (hp : p ≠ 0) : LF p ≠ 0 := by
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨s, hs, hseq⟩ := Finset.exists_mem_eq_sup p.support hne Finsupp.degree
  have hseq' : Finsupp.degree s = p.totalDegree := hseq.symm
  intro hzero
  have h1 : coeff s (LF p) = 0 := by rw [hzero]; simp
  rw [LF, coeff_homogeneousComponent, if_pos hseq'] at h1
  exact (mem_support_iff.mp hs) h1

lemma homogeneousComponent_mul_top (p q : P2) :
    homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) = LF p * LF q := by
  ext d
  rw [coeff_homogeneousComponent]
  have hhom : (LF p * LF q).IsHomogeneous (p.totalDegree + q.totalDegree) :=
    (homogeneousComponent_isHomogeneous p.totalDegree p).mul
      (homogeneousComponent_isHomogeneous q.totalDegree q)
  by_cases hd : Finsupp.degree d = p.totalDegree + q.totalDegree
  · rw [if_pos hd, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [LF, LF, coeff_homogeneousComponent, coeff_homogeneousComponent]
    have hsum : Finsupp.degree x.1 + Finsupp.degree x.2 = p.totalDegree + q.totalDegree := by
      rw [← map_add, hx, hd]
    by_cases h1 : Finsupp.degree x.1 = p.totalDegree
    · have h2 : Finsupp.degree x.2 = q.totalDegree := by omega
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1, zero_mul]
      by_cases hle1 : Finsupp.degree x.1 ≤ p.totalDegree
      · have hgt2 : q.totalDegree < Finsupp.degree x.2 := by omega
        have hc2 : coeff x.2 q = 0 := coeff_eq_zero_of_totalDegree_lt hgt2
        rw [hc2, mul_zero]
      · have hgt1 : p.totalDegree < Finsupp.degree x.1 := by omega
        have hc1 : coeff x.1 p = 0 := coeff_eq_zero_of_totalDegree_lt hgt1
        rw [hc1, zero_mul]
  · rw [if_neg hd]
    symm
    exact hhom.coeff_eq_zero hd

lemma totalDegree_mul_of_ne_zero {p q : P2} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  apply le_antisymm (totalDegree_mul p q)
  by_contra hlt
  push Not at hlt
  have h0 : homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) = 0 :=
    homogeneousComponent_eq_zero _ _ hlt
  rw [homogeneousComponent_mul_top] at h0
  exact mul_ne_zero (homogeneousComponent_top_ne_zero hp)
    (homogeneousComponent_top_ne_zero hq) h0

lemma totalDegree_C_mul_of_ne_zero {a : ℤ} (ha : a ≠ 0) (p : P2) :
    (C a * p).totalDegree = p.totalDegree := by
  by_cases hp : p = 0
  · subst hp; simp
  · have hCa : (C a : P2) ≠ 0 := by simp [ha]
    rw [totalDegree_mul_of_ne_zero hCa hp, totalDegree_C, zero_add]

lemma LF_C_mul {a : ℤ} (ha : a ≠ 0) (p : P2) : LF (C a * p) = C a * LF p := by
  rw [LF, totalDegree_C_mul_of_ne_zero ha p, homogeneousComponent_C_mul, LF]

lemma totalDegree_pow_of_ne_zero {p : P2} (hp : p ≠ 0) (n : ℕ) :
    (p ^ n).totalDegree = n * p.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, totalDegree_mul_of_ne_zero (pow_ne_zero n hp) hp, ih]
    ring

lemma LF_pow {p : P2} (hp : p ≠ 0) (n : ℕ) : LF (p ^ n) = (LF p) ^ n := by
  induction n with
  | zero =>
    simp [LF, homogeneousComponent_zero]
  | succ n ih =>
    rw [LF, pow_succ, totalDegree_mul_of_ne_zero (pow_ne_zero n hp) hp,
      homogeneousComponent_mul_top, ih, pow_succ]

lemma LF_add_eq_left_of_lt {p q : P2} (h : q.totalDegree < p.totalDegree) :
    LF (p + q) = LF p := by
  rw [LF, totalDegree_add_eq_left_of_totalDegree_lt h, map_add,
    homogeneousComponent_eq_zero _ _ h, add_zero, LF]

lemma LF_add_eq_right_of_lt {p q : P2} (h : p.totalDegree < q.totalDegree) :
    LF (p + q) = LF q := by
  rw [add_comm, LF_add_eq_left_of_lt h]

lemma ne_zero_of_one_le_totalDegree {p : P2} (h : 1 ≤ p.totalDegree) : p ≠ 0 := by
  intro hp; subst hp; simp at h

lemma totalDegree_aeval_poly_and_LF {f : P2} (hf : 1 ≤ f.totalDegree)
    {p : Polynomial ℤ} (hp : 1 ≤ p.natDegree) :
    (Polynomial.aeval f p).totalDegree = p.natDegree * f.totalDegree ∧
    LF (Polynomial.aeval f p) = C p.leadingCoeff * (LF f) ^ p.natDegree := by
  have hf0 : f ≠ 0 := ne_zero_of_one_le_totalDegree hf
  have hlc : p.leadingCoeff ≠ 0 := by
    intro h0
    have hp0 : p = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    subst hp0; simp at hp
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  set rest := ∑ i ∈ Finset.range p.natDegree, p.coeff i • f ^ i
  set top := p.coeff p.natDegree • f ^ p.natDegree
  have htop_eq : top = C p.leadingCoeff * f ^ p.natDegree := by
    simp only [top, Polynomial.coeff_natDegree, Algebra.smul_def]
    rfl
  have htop_deg : top.totalDegree = p.natDegree * f.totalDegree := by
    rw [htop_eq, totalDegree_C_mul_of_ne_zero hlc, totalDegree_pow_of_ne_zero hf0]
  have hrest_lt : rest.totalDegree < top.totalDegree := by
    rw [htop_deg]
    apply lt_of_le_of_lt (totalDegree_finsetSum_le (d := (p.natDegree - 1) * f.totalDegree) _)
    · apply Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    · intro i hi
      rw [Finset.mem_range] at hi
      calc (p.coeff i • f ^ i).totalDegree
          ≤ (f ^ i).totalDegree := totalDegree_smul_le _ _
        _ ≤ i * f.totalDegree := totalDegree_pow f i
        _ ≤ (p.natDegree - 1) * f.totalDegree := Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_, ?_⟩
  · rw [totalDegree_add_eq_right_of_totalDegree_lt hrest_lt, htop_deg]
  · rw [LF_add_eq_right_of_lt hrest_lt, htop_eq, LF_C_mul hlc, LF_pow hf0]

-- Section 2: Linear part at 0 and invertibility of Jacobian determinant

noncomputable def L (k : Fin 2) (p : P2) : ℤ := coeff (Finsupp.single k 1) p

lemma coeff_single_mul (k : Fin 2) (p q : P2) :
    coeff (Finsupp.single k 1) (p * q) =
      coeff 0 p * coeff (Finsupp.single k 1) q +
      coeff (Finsupp.single k 1) p * coeff 0 q := by
  rw [coeff_mul]
  have hset : Finset.HasAntidiagonal.antidiagonal (Finsupp.single k (1 : ℕ)) =
      {(0, Finsupp.single k 1), (Finsupp.single k 1, 0)} := by
    ext ⟨a, b⟩
    simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq]
    constructor
    · intro hab
      have hk : a k + b k = 1 := by
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f k) hab
        simpa using this
      have hother : ∀ j, j ≠ k → a j = 0 ∧ b j = 0 := by
        intro j hj
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f j) hab
        simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hj)] at this
        omega
      rcases (show (a k = 0 ∧ b k = 1) ∨ (a k = 1 ∧ b k = 0) by omega) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · left
        constructor
        · ext j; by_cases hj : j = k
          · subst hj; simp [ha]
          · simp [(hother j hj).1]
        · ext j; by_cases hj : j = k
          · subst hj; simp [hb]
          · simp [Finsupp.single_apply, if_neg (Ne.symm hj), (hother j hj).2]
      · right
        constructor
        · ext j; by_cases hj : j = k
          · subst hj; simp [ha]
          · simp [Finsupp.single_apply, if_neg (Ne.symm hj), (hother j hj).1]
        · ext j; by_cases hj : j = k
          · subst hj; simp [hb]
          · simp [(hother j hj).2]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  rw [hset, Finset.sum_pair]
  intro h
  have := congr_arg (fun x : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => x.1 k) h
  simp at this

lemma coeff_zero_map_of_const_zero (φ : P2 →ₐ[ℤ] P2) (h0 : ∀ i, coeff 0 (φ (X i)) = 0) (p : P2) :
    coeff 0 (φ p) = coeff 0 p := by
  have h1 : ∀ q : P2, coeff 0 q = eval 0 q := fun q => by rw [eval_zero, constantCoeff_eq]
  rw [h1, h1]
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hc : φ (C a) = C a := φ.commutes a
    rw [hc]
  | add p q ihp ihq =>
    rw [map_add, map_add, map_add, ihp, ihq]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, ih]
    have hi : eval 0 (φ (X i)) = 0 := by rw [← h1]; exact h0 i
    rw [hi, eval_X, Pi.zero_apply, mul_zero]

lemma L_map_of_const_zero (φ : P2 →ₐ[ℤ] P2) (h0 : ∀ i, coeff 0 (φ (X i)) = 0)
    (k : Fin 2) (p : P2) :
    L k (φ p) = L 0 p * L k (φ (X 0)) + L 1 p * L k (φ (X 1)) := by
  have h0_ne : ∀ j : Fin 2, (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single j 1 := by
    intro j h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f j) h; simp at this
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hc : φ (C a) = C a := φ.commutes a
    rw [hc]
    simp only [L, coeff_C, if_neg (h0_ne k), if_neg (h0_ne 0), if_neg (h0_ne 1), zero_mul, add_zero]
  | add p q ihp ihq =>
    simp only [L, map_add, coeff_add] at ihp ihq ⊢
    linarith
  | mul_X p i ih =>
    simp only [L, map_mul]
    rw [coeff_single_mul, coeff_single_mul, coeff_single_mul]
    rw [coeff_zero_map_of_const_zero φ h0 p, h0 i, mul_zero, add_zero]
    have hX0 : coeff 0 (X i : P2) = 0 := by
      rw [coeff_X, if_neg]
      intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f i) h; simp at this
    rw [hX0, mul_zero, mul_zero, add_zero, add_zero]
    have hne01 : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
    rcases i with ⟨_ | _ | n, hn⟩
    · have h00 : coeff (Finsupp.single (0 : Fin 2) 1) (X (0 : Fin 2) : P2) = 1 := by
        rw [coeff_X, if_pos rfl]
      have h10 : coeff (Finsupp.single (1 : Fin 2) 1) (X (0 : Fin 2) : P2) = 0 := by
        rw [coeff_X, if_neg hne01]
      change coeff 0 p * coeff (Finsupp.single k 1) (φ (X 0)) =
        coeff 0 p * coeff (Finsupp.single 0 1) (X 0) * coeff (Finsupp.single k 1) (φ (X 0)) +
        coeff 0 p * coeff (Finsupp.single 1 1) (X 0) * coeff (Finsupp.single k 1) (φ (X 1))
      rw [h00, h10]; ring
    · have h01 : coeff (Finsupp.single (0 : Fin 2) 1) (X (1 : Fin 2) : P2) = 0 := by
        rw [coeff_X, if_neg hne01.symm]
      have h11 : coeff (Finsupp.single (1 : Fin 2) 1) (X (1 : Fin 2) : P2) = 1 := by
        rw [coeff_X, if_pos rfl]
      change coeff 0 p * coeff (Finsupp.single k 1) (φ (X 1)) =
        coeff 0 p * coeff (Finsupp.single 0 1) (X 1) * coeff (Finsupp.single k 1) (φ (X 0)) +
        coeff 0 p * coeff (Finsupp.single 1 1) (X 1) * coeff (Finsupp.single k 1) (φ (X 1))
      rw [h01, h11]; ring
    · omega

noncomputable def mkAut2 (f0 f1 g0 g1 : P2)
    (hfg0 : aeval ![f0, f1] g0 = X 0) (hfg1 : aeval ![f0, f1] g1 = X 1)
    (hgf0 : aeval ![g0, g1] f0 = X 0) (hgf1 : aeval ![g0, g1] f1 = X 1) : Aut2 :=
  AlgEquiv.ofAlgHom (aeval ![f0, f1]) (aeval ![g0, g1])
    (by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simpa using hfg0
      · simpa using hfg1)
    (by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simpa using hgf0
      · simpa using hgf1)

noncomputable def transAut (c0 c1 : ℤ) : Aut2 :=
  mkAut2 (X 0 + C c0) (X 1 + C c1) (X 0 - C c0) (X 1 - C c1)
    (by simp [← C_eq_algebraMap]) (by simp [← C_eq_algebraMap])
    (by simp [← C_eq_algebraMap]) (by simp [← C_eq_algebraMap])

lemma transAut_apply_X0 (c0 c1 : ℤ) : transAut c0 c1 (X 0) = X 0 + C c0 := by
  simp [transAut, mkAut2]

lemma transAut_apply_X1 (c0 c1 : ℤ) : transAut c0 c1 (X 1) = X 1 + C c1 := by
  simp [transAut, mkAut2]

lemma aut_linear_det_isUnit (φ : Aut2) :
    IsUnit (L 0 (φ (X 0)) * L 1 (φ (X 1)) - L 1 (φ (X 0)) * L 0 (φ (X 1))) := by
  set c0 := coeff 0 (φ (X 0))
  set c1 := coeff 0 (φ (X 1))
  set φ0 : Aut2 := (transAut (-c0) (-c1)).trans φ
  have hφ0_X0 : φ0 (X 0) = φ (X 0) - C c0 := by
    change φ (transAut (-c0) (-c1) (X 0)) = φ (X 0) - C c0
    rw [transAut_apply_X0, map_add φ]
    have hc : φ (C (-c0)) = C (-c0) := φ.commutes (-c0)
    rw [hc, map_neg]
    ring
  have hφ0_X1 : φ0 (X 1) = φ (X 1) - C c1 := by
    change φ (transAut (-c0) (-c1) (X 1)) = φ (X 1) - C c1
    rw [transAut_apply_X1, map_add φ]
    have hc : φ (C (-c1)) = C (-c1) := φ.commutes (-c1)
    rw [hc, map_neg]
    ring
  have hφ0_c0 : ∀ i, coeff 0 ((φ0 : P2 →ₐ[ℤ] P2) (X i)) = 0 := by
    intro i
    rcases i with ⟨_ | _ | n, hn⟩
    · change coeff 0 (φ0 (X 0)) = 0
      rw [hφ0_X0, coeff_sub, coeff_C, if_pos rfl, sub_self]
    · change coeff 0 (φ0 (X 1)) = 0
      rw [hφ0_X1, coeff_sub, coeff_C, if_pos rfl, sub_self]
    · omega
  have hL_eq : ∀ k i, L k ((φ0 : P2 →ₐ[ℤ] P2) (X i)) = L k (φ (X i)) := by
    intro k i
    have h0k : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single k 1 := by
      intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f k) h; simp at this
    rcases i with ⟨_ | _ | n, hn⟩
    · change L k (φ0 (X 0)) = L k (φ (X 0))
      rw [L, hφ0_X0, coeff_sub, coeff_C, if_neg h0k, sub_zero]; rfl
    · change L k (φ0 (X 1)) = L k (φ (X 1))
      rw [L, hφ0_X1, coeff_sub, coeff_C, if_neg h0k, sub_zero]; rfl
    · omega
  set ψ0 : Aut2 := φ0.symm
  have h00 := L_map_of_const_zero (φ0 : P2 →ₐ[ℤ] P2) hφ0_c0 0 (ψ0 (X 0))
  have h10 := L_map_of_const_zero (φ0 : P2 →ₐ[ℤ] P2) hφ0_c0 1 (ψ0 (X 0))
  have h01 := L_map_of_const_zero (φ0 : P2 →ₐ[ℤ] P2) hφ0_c0 0 (ψ0 (X 1))
  have h11 := L_map_of_const_zero (φ0 : P2 →ₐ[ℤ] P2) hφ0_c0 1 (ψ0 (X 1))
  have hinv0 : (φ0 : P2 →ₐ[ℤ] P2) (ψ0 (X 0)) = X 0 := φ0.apply_symm_apply (X 0)
  have hinv1 : (φ0 : P2 →ₐ[ℤ] P2) (ψ0 (X 1)) = X 1 := φ0.apply_symm_apply (X 1)
  rw [hinv0] at h00 h10
  rw [hinv1] at h01 h11
  have hne01 : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  have hX00 : L 0 (X 0) = 1 := by rw [L, coeff_X, if_pos rfl]
  have hX10 : L 1 (X 0) = 0 := by rw [L, coeff_X, if_neg hne01]
  have hX01 : L 0 (X 1) = 0 := by rw [L, coeff_X, if_neg hne01.symm]
  have hX11 : L 1 (X 1) = 1 := by rw [L, coeff_X, if_pos rfl]
  rw [hX00] at h00; rw [hX10] at h10; rw [hX01] at h01; rw [hX11] at h11
  rw [hL_eq, hL_eq] at h00 h10 h01 h11
  set a := L 0 (φ (X 0))
  set b := L 1 (φ (X 0))
  set d := L 0 (φ (X 1))
  set e := L 1 (φ (X 1))
  set p := L 0 (ψ0 (X 0))
  set q := L 1 (ψ0 (X 0))
  set r := L 0 (ψ0 (X 1))
  set s := L 1 (ψ0 (X 1))
  have hdet : (a * e - b * d) * (p * s - q * r) = 1 := by
    calc (a * e - b * d) * (p * s - q * r)
        = (p * a + q * d) * (r * b + s * e) - (p * b + q * e) * (r * a + s * d) := by ring
      _ = 1 * 1 - 0 * 0 := by rw [← h00, ← h11, ← h10, ← h01]
      _ = 1 := by ring
  exact isUnit_iff_exists_inv.mpr ⟨p * s - q * r, hdet⟩

-- Section 3: Subgroups A_sub and J_sub

lemma L_affine (a b c : ℤ) :
    L 0 (C a * X 0 + C b * X 1 + C c) = a ∧ L 1 (C a * X 0 + C b * X 1 + C c) = b := by
  have h01 : Finsupp.single (0 : Fin 2) (1 : ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  have h10 : Finsupp.single (1 : Fin 2) (1 : ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := h01.symm
  have h00 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 := by
    intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h; simp at this
  have h01' : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
    intro h; have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h; simp at this
  constructor
  · rw [L, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X, coeff_C,
      if_pos rfl, if_neg h10, if_neg h00]
    ring
  · rw [L, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X, coeff_C,
      if_neg h01, if_pos rfl, if_neg h01']
    ring

lemma L_aeval_X0_one (p : Polynomial ℤ) : L 1 (Polynomial.aeval (X 0 : P2) p) = 0 := by
  rw [L, Polynomial.aeval_eq_sum_range, coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Algebra.smul_def, ← C_eq_algebraMap, coeff_C_mul]
  have h : coeff (Finsupp.single (1 : Fin 2) 1) ((X 0 : P2) ^ i) = 0 := by
    rw [X_pow_eq_monomial, coeff_monomial, if_neg]
    intro heq
    have := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) heq
    simp at this
  rw [h, mul_zero]

lemma isAffine_det_isUnit {φ : Aut2} {a b c d e f : ℤ}
    (h0 : φ (X 0) = C a * X 0 + C b * X 1 + C c)
    (h1 : φ (X 1) = C d * X 0 + C e * X 1 + C f) :
    IsUnit (a * e - b * d) := by
  have h := aut_linear_det_isUnit φ
  rw [h0, h1, (L_affine a b c).1, (L_affine a b c).2, (L_affine d e f).1, (L_affine d e f).2] at h
  exact h

lemma isTriangular_coeff_isUnit {φ : Aut2} {a b c : ℤ} {p : Polynomial ℤ}
    (h0 : φ (X 0) = C a * X 0 + C c)
    (h1 : φ (X 1) = C b * X 1 + Polynomial.aeval (X 0) p) :
    IsUnit a ∧ IsUnit b := by
  have h := aut_linear_det_isUnit φ
  have h0' : φ (X 0) = C a * X 0 + C 0 * X 1 + C c := by simpa using h0
  have hL00 : L 0 (φ (X 0)) = a := by rw [h0']; exact (L_affine a 0 c).1
  have hL10 : L 1 (φ (X 0)) = 0 := by rw [h0']; exact (L_affine a 0 c).2
  have hL11 : L 1 (φ (X 1)) = b := by
    have hLp : coeff (Finsupp.single (1 : Fin 2) 1) (Polynomial.aeval (X 0 : P2) p) = 0 :=
      L_aeval_X0_one p
    rw [h1, L, coeff_add, hLp, add_zero, coeff_C_mul, coeff_X, if_pos rfl, mul_one]
  rw [hL00, hL10, hL11, zero_mul, sub_zero] at h
  exact IsUnit.mul_iff.mp h

lemma algEquiv_ext_X {φ ψ : Aut2} (h0 : φ (X 0) = ψ (X 0)) (h1 : φ (X 1) = ψ (X 1)) :
    φ = ψ := by
  apply AlgEquiv.ext
  intro p
  change (φ : P2 →ₐ[ℤ] P2) p = (ψ : P2 →ₐ[ℤ] P2) p
  have heq : (φ : P2 →ₐ[ℤ] P2) = (ψ : P2 →ₐ[ℤ] P2) := by
    apply MvPolynomial.algHom_ext
    intro i; fin_cases i
    · exact h0
    · exact h1
  rw [heq]

def A_sub : Subgroup Aut2 where
  carrier := {φ | IsAffine φ}
  one_mem' := ⟨1, 0, 0, 0, 1, 0, by simp, by simp⟩
  mul_mem' := by
    rintro φ ψ ⟨a1, b1, c1, d1, e1, f1, hφ0, hφ1⟩ ⟨a2, b2, c2, d2, e2, f2, hψ0, hψ1⟩
    refine ⟨a2 * a1 + b2 * d1, a2 * b1 + b2 * e1, a2 * c1 + b2 * f1 + c2,
            d2 * a1 + e2 * d1, d2 * b1 + e2 * e1, d2 * c1 + e2 * f1 + f2, ?_, ?_⟩
    · change φ (ψ (X 0)) = _
      rw [hψ0, map_add, map_add, map_mul, map_mul, hφ0, hφ1]
      have hc1 : φ (C a2) = C a2 := φ.commutes a2
      have hc2 : φ (C b2) = C b2 := φ.commutes b2
      have hc3 : φ (C c2) = C c2 := φ.commutes c2
      rw [hc1, hc2, hc3]
      simp only [map_add, map_mul]
      ring
    · change φ (ψ (X 1)) = _
      rw [hψ1, map_add, map_add, map_mul, map_mul, hφ0, hφ1]
      have hc1 : φ (C d2) = C d2 := φ.commutes d2
      have hc2 : φ (C e2) = C e2 := φ.commutes e2
      have hc3 : φ (C f2) = C f2 := φ.commutes f2
      rw [hc1, hc2, hc3]
      simp only [map_add, map_mul]
      ring
  inv_mem' := by
    rintro φ ⟨a, b, c, d, e, f, h0, h1⟩
    obtain ⟨u, hu⟩ := isAffine_det_isUnit h0 h1
    set v : ℤ := ((u⁻¹ : ℤˣ) : ℤ)
    have huv : v * (a * e - b * d) = 1 := by
      dsimp only [v]
      rw [← hu, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    set a' := v * e
    set b' := -(v * b)
    set c' := v * (b * f - e * c)
    set d' := -(v * d)
    set e' := v * a
    set f' := v * (d * c - a * f)
    have hX0 : φ (C a' * X 0 + C b' * X 1 + C c') = X 0 := by
      rw [map_add φ, map_add φ, map_mul φ, map_mul φ, h0, h1]
      have hc1 : φ (C a') = C a' := φ.commutes a'
      have hc2 : φ (C b') = C b' := φ.commutes b'
      have hc3 : φ (C c') = C c' := φ.commutes c'
      rw [hc1, hc2, hc3]
      have hC : (C (v * (a * e - b * d)) : P2) = 1 := by rw [huv, map_one]
      have h1' : (C a' * (C a * X 0 + C b * X 1 + C c) + C b' * (C d * X 0 + C e * X 1 + C f) +
          C c' : P2) = C (v * (a * e - b * d)) * X 0 := by
        simp only [a', b', c', map_mul, map_neg, map_sub]
        ring
      rw [h1', hC, one_mul]
    have hX1 : φ (C d' * X 0 + C e' * X 1 + C f') = X 1 := by
      rw [map_add φ, map_add φ, map_mul φ, map_mul φ, h0, h1]
      have hc1 : φ (C d') = C d' := φ.commutes d'
      have hc2 : φ (C e') = C e' := φ.commutes e'
      have hc3 : φ (C f') = C f' := φ.commutes f'
      rw [hc1, hc2, hc3]
      have hC : (C (v * (a * e - b * d)) : P2) = 1 := by rw [huv, map_one]
      have h1' : (C d' * (C a * X 0 + C b * X 1 + C c) + C e' * (C d * X 0 + C e * X 1 + C f) +
          C f' : P2) = C (v * (a * e - b * d)) * X 1 := by
        simp only [d', e', f', map_mul, map_neg, map_sub]
        ring
      rw [h1', hC, one_mul]
    refine ⟨a', b', c', d', e', f', ?_, ?_⟩
    · change φ.symm (X 0) = _
      exact φ.injective (by rw [φ.apply_symm_apply, hX0])
    · change φ.symm (X 1) = _
      exact φ.injective (by rw [φ.apply_symm_apply, hX1])

def J_sub : Subgroup Aut2 where
  carrier := {φ | IsTriangular φ}
  one_mem' := ⟨1, 1, 0, 0, by simp, by simp⟩
  mul_mem' := by
    rintro φ ψ ⟨a1, b1, c1, p1, hφ0, hφ1⟩ ⟨a2, b2, c2, p2, hψ0, hψ1⟩
    refine ⟨a2 * a1, b2 * b1, a2 * c1 + c2,
      Polynomial.C b2 * p1 + p2.comp (Polynomial.C a1 * Polynomial.X + Polynomial.C c1), ?_, ?_⟩
    · change φ (ψ (X 0)) = _
      rw [hψ0, map_add, map_mul, hφ0]
      have hc1 : φ (C a2) = C a2 := φ.commutes a2
      have hc2 : φ (C c2) = C c2 := φ.commutes c2
      rw [hc1, hc2]
      simp only [map_add, map_mul]
      ring
    · change φ (ψ (X 1)) = _
      rw [hψ1, map_add, map_mul, hφ1]
      have hc1 : φ (C b2) = C b2 := φ.commutes b2
      have hp' : φ (Polynomial.aeval (X 0) p2) = Polynomial.aeval (φ (X 0)) p2 :=
        (Polynomial.aeval_algHom_apply (φ : P2 →ₐ[ℤ] P2) (X 0) p2).symm
      rw [hc1, hp', hφ0]
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_comp, Polynomial.aeval_X,
        ← C_eq_algebraMap]
      ring
  inv_mem' := by
    rintro φ ⟨a, b, c, p, h0, h1⟩
    obtain ⟨⟨ua, hua⟩, ⟨ub, hub⟩⟩ := isTriangular_coeff_isUnit h0 h1
    set va : ℤ := ((ua⁻¹ : ℤˣ) : ℤ)
    set vb : ℤ := ((ub⁻¹ : ℤˣ) : ℤ)
    have hva : va * a = 1 := by
      dsimp only [va]
      rw [← hua, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hvb : vb * b = 1 := by
      dsimp only [vb]
      rw [← hub, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    set q : Polynomial ℤ :=
      Polynomial.C (-vb) * p.comp (Polynomial.C va * Polynomial.X + Polynomial.C (-va * c))
    have hX0 : φ (C va * X 0 + C (-va * c)) = X 0 := by
      rw [map_add, map_mul, h0]
      have hc1 : φ (C va) = C va := φ.commutes va
      have hc2 : φ (C (-va * c)) = C (-va * c) := φ.commutes (-va * c)
      rw [hc1, hc2]
      have hCa : (C (va * a) : P2) = 1 := by rw [hva, map_one]
      calc (C va * (C a * X 0 + C c) + C (-va * c) : P2)
          = C (va * a) * X 0 := by simp only [map_mul, map_neg]; ring
        _ = X 0 := by rw [hCa, one_mul]
    have hX1 : φ (C vb * X 1 + Polynomial.aeval (X 0) q) = X 1 := by
      rw [map_add, map_mul, h1]
      have hc1 : φ (C vb) = C vb := φ.commutes vb
      have hq' : φ (Polynomial.aeval (X 0) q) = Polynomial.aeval (φ (X 0)) q :=
        (Polynomial.aeval_algHom_apply (φ : P2 →ₐ[ℤ] P2) (X 0) q).symm
      rw [hc1, hq']
      have hq : Polynomial.aeval (φ (X 0)) q = C (-vb) * Polynomial.aeval (X 0) p := by
        simp only [q, map_mul, Polynomial.aeval_C, Polynomial.aeval_comp, map_add,
          Polynomial.aeval_X, ← C_eq_algebraMap]
        have hlin : C va * φ (X 0) + C (-va * c) = X 0 := by
          have h1' : φ (C va * X 0 + C (-va * c)) = C va * φ (X 0) + C (-va * c) := by
            have hc1' : φ (C va) = C va := φ.commutes va
            have hc2' : φ (C (-va * c)) = C (-va * c) := φ.commutes (-va * c)
            rw [map_add φ, map_mul φ, hc1', hc2']
          exact h1'.symm.trans hX0
        rw [← map_mul, hlin]
      rw [hq]
      have hCb : (C (vb * b) : P2) = 1 := by rw [hvb, map_one]
      calc (C vb * (C b * X 1 + Polynomial.aeval (X 0) p) + C (-vb) * Polynomial.aeval (X 0) p : P2)
          = C (vb * b) * X 1 := by simp only [map_mul, map_neg]; ring
        _ = X 1 := by rw [hCb, one_mul]
    refine ⟨va, vb, -va * c, q, ?_, ?_⟩
    · change φ.symm (X 0) = _
      exact φ.injective (by rw [φ.apply_symm_apply, hX0])
    · change φ.symm (X 1) = _
      exact φ.injective (by rw [φ.apply_symm_apply, hX1])

lemma mem_A_not_J {φ : Aut2} (hA : φ ∈ A_sub) (hJ : φ ∉ J_sub) :
    ∃ a b c d e f : ℤ,
      φ (X 0) = C a * X 0 + C b * X 1 + C c ∧
      φ (X 1) = C d * X 0 + C e * X 1 + C f ∧
      IsUnit (a * e - b * d) ∧ b ≠ 0 := by
  obtain ⟨a, b, c, d, e, f, h0, h1⟩ := hA
  have hdet := isAffine_det_isUnit h0 h1
  refine ⟨a, b, c, d, e, f, h0, h1, hdet, ?_⟩
  intro hb
  subst hb
  apply hJ
  refine ⟨a, e, c, Polynomial.C d * Polynomial.X + Polynomial.C f, by simpa using h0, ?_⟩
  rw [h1]
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← C_eq_algebraMap]
  ring

lemma mem_J_not_A {φ : Aut2} (hJ : φ ∈ J_sub) (hA : φ ∉ A_sub) :
    ∃ (a b c : ℤ) (p : Polynomial ℤ),
      φ (X 0) = C a * X 0 + C c ∧
      φ (X 1) = C b * X 1 + Polynomial.aeval (X 0) p ∧
      IsUnit a ∧ IsUnit b ∧ 2 ≤ p.natDegree := by
  obtain ⟨a, b, c, p, h0, h1⟩ := hJ
  obtain ⟨ha, hb⟩ := isTriangular_coeff_isUnit h0 h1
  refine ⟨a, b, c, p, h0, h1, ha, hb, ?_⟩
  by_contra hlt
  push Not at hlt
  apply hA
  have hp : p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X := by
    ext n
    rcases n with _ | _ | n
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_zero, mul_zero, add_zero]
    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_one, mul_one, zero_add]
    · have hgt : p.natDegree < n + 2 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_succ, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, show 1 ≠ n + 2 by omega, ↓reduceIte, mul_zero, add_zero]
  refine ⟨a, 0, c, p.coeff 1, b, p.coeff 0, by simpa using h0, ?_⟩
  rw [h1]
  conv_lhs => rw [hp]
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← C_eq_algebraMap]
  ring

-- Section 4: Minimal-length alternating word decomposition

noncomputable def rprod : List Aut2 → Aut2
  | [] => 1
  | g :: gs => rprod gs * g

lemma rprod_append (l1 l2 : List Aut2) : rprod (l1 ++ l2) = rprod l2 * rprod l1 := by
  induction l1 with
  | nil => simp [rprod]
  | cons g gs ih => simp [rprod, ih, mul_assoc]

lemma rprod_reverse_inv (l : List Aut2) : rprod ((l.map (·⁻¹)).reverse) = (rprod l)⁻¹ := by
  induction l with
  | nil => simp [rprod]
  | cons g gs ih =>
    simp [List.map_cons, List.reverse_cons, rprod_append, ih, rprod, mul_inv_rev]

lemma exists_list_rprod {φ : Aut2}
    (h : φ ∈ Subgroup.closure ({φ : Aut2 | IsAffine φ} ∪ {φ | IsTriangular φ})) :
    ∃ l : List Aut2, (∀ g ∈ l, g ∈ A_sub ∨ g ∈ J_sub) ∧ rprod l = φ := by
  refine Subgroup.closure_induction (p := fun φ _ =>
    ∃ l : List Aut2, (∀ g ∈ l, g ∈ A_sub ∨ g ∈ J_sub) ∧ rprod l = φ) ?_ ?_ ?_ ?_ h
  · intro g hg
    refine ⟨[g], ?_, by simp [rprod]⟩
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact hg
  · exact ⟨[], by simp, rfl⟩
  · rintro x y _ _ ⟨lx, hlx, rfl⟩ ⟨ly, hly, rfl⟩
    refine ⟨ly ++ lx, ?_, rprod_append ly lx⟩
    intro g hg
    rcases List.mem_append.mp hg with h1 | h2
    · exact hly g h1
    · exact hlx g h2
  · rintro x _ ⟨lx, hlx, rfl⟩
    refine ⟨(lx.map (·⁻¹)).reverse, ?_, rprod_reverse_inv lx⟩
    intro g hg
    rw [List.mem_reverse, List.mem_map] at hg
    obtain ⟨g0, hg0, rfl⟩ := hg
    rcases hlx g0 hg0 with hA | hJ
    · exact Or.inl (A_sub.inv_mem hA)
    · exact Or.inr (J_sub.inv_mem hJ)

inductive Alt : Bool → List Aut2 → Prop
  | nil_a (a : Aut2) : a ∈ A_sub → a ∉ J_sub → Alt true [a]
  | nil_j (j : Aut2) : j ∈ J_sub → j ∉ A_sub → Alt false [j]
  | cons_a {a : Aut2} {l : List Aut2} : a ∈ A_sub → a ∉ J_sub → Alt false l → Alt true (a :: l)
  | cons_j {j : Aut2} {l : List Aut2} : j ∈ J_sub → j ∉ A_sub → Alt true l → Alt false (j :: l)

lemma alt_head_mem {b : Bool} {g : Aut2} {l : List Aut2} (h : Alt b (g :: l)) :
    if b then g ∈ A_sub ∧ g ∉ J_sub else g ∈ J_sub ∧ g ∉ A_sub := by
  cases h with
  | nil_a _ hA hnJ => exact ⟨hA, hnJ⟩
  | nil_j _ hJ hnA => exact ⟨hJ, hnA⟩
  | cons_a hA hnJ _ => exact ⟨hA, hnJ⟩
  | cons_j hJ hnA _ => exact ⟨hJ, hnA⟩

lemma alt_of_minimal : ∀ (l : List Aut2),
    2 ≤ l.length →
    (∀ g ∈ l, g ∈ A_sub ∨ g ∈ J_sub) →
    (∀ l' : List Aut2, (∀ g ∈ l', g ∈ A_sub ∨ g ∈ J_sub) → rprod l' = rprod l →
      l.length ≤ l'.length) →
    ∃ b, Alt b l
  | [], hlen, _, _ => by simp at hlen
  | [_], hlen, _, _ => by simp at hlen
  | g1 :: g2 :: rest, _, hmem, hmin => by
    have hnot_both_A : ¬ (g1 ∈ A_sub ∧ g2 ∈ A_sub) := by
      rintro ⟨h1, h2⟩
      have hlen := hmin ((g2 * g1) :: rest) (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hr
        · exact Or.inl (A_sub.mul_mem h2 h1)
        · exact hmem g (List.mem_cons_of_mem g1 (List.mem_cons_of_mem g2 hr))) (by
        simp [rprod, mul_assoc])
      simp at hlen
    have hnot_both_J : ¬ (g1 ∈ J_sub ∧ g2 ∈ J_sub) := by
      rintro ⟨h1, h2⟩
      have hlen := hmin ((g2 * g1) :: rest) (by
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hr
        · exact Or.inr (J_sub.mul_mem h2 h1)
        · exact hmem g (List.mem_cons_of_mem g1 (List.mem_cons_of_mem g2 hr))) (by
        simp [rprod, mul_assoc])
      simp at hlen
    have hg1 := hmem g1 (List.mem_cons_self ..)
    have hg2 := hmem g2 (List.mem_cons_of_mem g1 (List.mem_cons_self ..))
    have hcases : (g1 ∈ A_sub ∧ g1 ∉ J_sub ∧ g2 ∈ J_sub ∧ g2 ∉ A_sub) ∨
        (g1 ∈ J_sub ∧ g1 ∉ A_sub ∧ g2 ∈ A_sub ∧ g2 ∉ J_sub) := by
      rcases hg1 with h1A | h1J <;> rcases hg2 with h2A | h2J
      · exact absurd ⟨h1A, h2A⟩ hnot_both_A
      · exact Or.inl ⟨h1A, fun h1J => hnot_both_J ⟨h1J, h2J⟩, h2J,
          fun h2A => hnot_both_A ⟨h1A, h2A⟩⟩
      · exact Or.inr ⟨h1J, fun h1A => hnot_both_A ⟨h1A, h2A⟩, h2A,
          fun h2J => hnot_both_J ⟨h1J, h2J⟩⟩
      · exact absurd ⟨h1J, h2J⟩ hnot_both_J
    match rest with
    | [] =>
      rcases hcases with ⟨h1A, h1nJ, h2J, h2nA⟩ | ⟨h1J, h1nA, h2A, h2nJ⟩
      · exact ⟨true, Alt.cons_a h1A h1nJ (Alt.nil_j g2 h2J h2nA)⟩
      · exact ⟨false, Alt.cons_j h1J h1nA (Alt.nil_a g2 h2A h2nJ)⟩
    | g3 :: rest' =>
      have hmem_tail : ∀ g ∈ g2 :: g3 :: rest', g ∈ A_sub ∨ g ∈ J_sub := fun g hg =>
        hmem g (List.mem_cons_of_mem g1 hg)
      have hmin_tail : ∀ l' : List Aut2, (∀ g ∈ l', g ∈ A_sub ∨ g ∈ J_sub) →
          rprod l' = rprod (g2 :: g3 :: rest') → (g2 :: g3 :: rest').length ≤ l'.length := by
        intro l' hl' hprod'
        have hlen := hmin (g1 :: l') (by
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hr
          · exact hg1
          · exact hl' g hr) (by
          simp [rprod, hprod'])
        simpa using hlen
      obtain ⟨b, hb⟩ := alt_of_minimal (g2 :: g3 :: rest') (by simp) hmem_tail hmin_tail
      have hhead := alt_head_mem hb
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hhead
        rcases hcases with ⟨h1A, h1nJ, _, _⟩ | ⟨_, _, h2A, _⟩
        · exact ⟨true, Alt.cons_a h1A h1nJ hb⟩
        · exact absurd h2A hhead.2
      · simp only [↓reduceIte] at hhead
        rcases hcases with ⟨_, _, h2J, _⟩ | ⟨h1J, h1nA, _, _⟩
        · exact absurd h2J hhead.2
        · exact ⟨false, Alt.cons_j h1J h1nA hb⟩

lemma closure_decomp {φ : Aut2}
    (h : φ ∈ Subgroup.closure ({φ : Aut2 | IsAffine φ} ∪ {φ | IsTriangular φ})) :
    φ ∈ A_sub ∨ φ ∈ J_sub ∨ ∃ b l, Alt b l ∧ rprod l = φ := by
  have hex : ∃ n, ∃ l : List Aut2, l.length = n ∧ (∀ g ∈ l, g ∈ A_sub ∨ g ∈ J_sub) ∧
      rprod l = φ := by
    obtain ⟨l, hl, hprod⟩ := exists_list_rprod h
    exact ⟨l.length, l, rfl, hl, hprod⟩
  classical
  set n := Nat.find hex
  obtain ⟨l, hlen, hmem, hprod⟩ := Nat.find_spec hex
  have hmin : ∀ l' : List Aut2, (∀ g ∈ l', g ∈ A_sub ∨ g ∈ J_sub) → rprod l' = rprod l →
      l.length ≤ l'.length := by
    intro l' hl' hprod'
    rw [hlen]
    exact Nat.find_min' hex ⟨l', rfl, hl', hprod'.trans hprod⟩
  by_cases h2 : 2 ≤ l.length
  · obtain ⟨b, hb⟩ := alt_of_minimal l h2 hmem hmin
    exact Or.inr (Or.inr ⟨b, l, hb, hprod⟩)
  · match l with
    | [] =>
      rw [← hprod, rprod]
      exact Or.inl A_sub.one_mem
    | [g] =>
      rw [← hprod, rprod, rprod, one_mul]
      rcases hmem g (List.mem_cons_self ..) with hA | hJ
      · exact Or.inl hA
      · exact Or.inr (Or.inl hJ)
    | _ :: _ :: _ =>
      simp at h2

-- Section 5: Degree and leading homogeneous form induction on alternating words

def PropA (φ : Aut2) : Prop :=
  1 ≤ (φ (X 0)).totalDegree ∧
  (φ (X 1)).totalDegree ≤ (φ (X 0)).totalDegree ∧
  ((φ (X 1)).totalDegree < (φ (X 0)).totalDegree →
    ∃ d c, 2 ≤ d ∧
      (φ (X 0)).totalDegree = d * (φ (X 1)).totalDegree ∧
      LF (φ (X 0)) = C c * (LF (φ (X 1))) ^ d)

def PropJ (φ : Aut2) : Prop :=
  1 ≤ (φ (X 0)).totalDegree ∧
  (φ (X 0)).totalDegree < (φ (X 1)).totalDegree ∧
  ∃ d c, 2 ≤ d ∧
    (φ (X 1)).totalDegree = d * (φ (X 0)).totalDegree ∧
    LF (φ (X 1)) = C c * (LF (φ (X 0))) ^ d

lemma totalDegree_affine_eq_one {a b c : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    (C a * X 0 + C b * X 1 + C c : P2).totalDegree = 1 := by
  apply le_antisymm
  · apply le_trans (totalDegree_add _ _)
    simp only [totalDegree_C, max_eq_left (Nat.zero_le _)]
    apply le_trans (totalDegree_add _ _)
    have h0 : (C a * X 0 : P2).totalDegree ≤ 1 := by
      calc (C a * X 0 : P2).totalDegree ≤ (C a : P2).totalDegree + (X 0 : P2).totalDegree :=
            totalDegree_mul _ _
        _ = 1 := by rw [totalDegree_C, totalDegree_X, zero_add]
    have h1 : (C b * X 1 : P2).totalDegree ≤ 1 := by
      calc (C b * X 1 : P2).totalDegree ≤ (C b : P2).totalDegree + (X 1 : P2).totalDegree :=
            totalDegree_mul _ _
        _ = 1 := by rw [totalDegree_C, totalDegree_X, zero_add]
    exact max_le h0 h1
  · rcases hab with ha | hb
    · have hmem : Finsupp.single (0 : Fin 2) 1 ∈ (C a * X 0 + C b * X 1 + C c : P2).support := by
        rw [mem_support_iff]
        have h := (L_affine a b c).1
        rw [L] at h
        rw [h]
        exact ha
      have hle := le_totalDegree hmem
      simpa using hle
    · have hmem : Finsupp.single (1 : Fin 2) 1 ∈ (C a * X 0 + C b * X 1 + C c : P2).support := by
        rw [mem_support_iff]
        have h := (L_affine a b c).2
        rw [L] at h
        rw [h]
        exact hb
      have hle := le_totalDegree hmem
      simpa using hle

lemma totalDegree_linear_combo_le (a b c : ℤ) (f g : P2) :
    (C a * f + C b * g + C c).totalDegree ≤ max f.totalDegree g.totalDegree := by
  apply le_trans (totalDegree_add _ _)
  simp only [totalDegree_C, max_eq_left (Nat.zero_le _)]
  apply le_trans (totalDegree_add _ _)
  have h1 : (C a * f).totalDegree ≤ f.totalDegree := by
    calc (C a * f).totalDegree ≤ (C a : P2).totalDegree + f.totalDegree := totalDegree_mul _ _
      _ = f.totalDegree := by rw [totalDegree_C, zero_add]
  have h2 : (C b * g).totalDegree ≤ g.totalDegree := by
    calc (C b * g).totalDegree ≤ (C b : P2).totalDegree + g.totalDegree := totalDegree_mul _ _
      _ = g.totalDegree := by rw [totalDegree_C, zero_add]
  exact max_le (le_trans h1 (le_max_left _ _)) (le_trans h2 (le_max_right _ _))

lemma alt_prop {b : Bool} {l : List Aut2} (h : Alt b l) :
    if b then PropA (rprod l) else PropJ (rprod l) := by
  induction h with
  | nil_a a hA hnJ =>
    simp only [↓reduceIte, rprod, one_mul]
    obtain ⟨a1, b1, c1, d1, e1, f1, h0, h1, hdet, hb1⟩ := mem_A_not_J hA hnJ
    have hdeg0 : (a (X 0)).totalDegree = 1 := by
      rw [h0]; exact totalDegree_affine_eq_one (Or.inr hb1)
    have hde1 : d1 ≠ 0 ∨ e1 ≠ 0 := by
      by_contra hboth
      push_neg at hboth
      rw [hboth.1, hboth.2] at hdet
      simp at hdet
    have hdeg1 : (a (X 1)).totalDegree = 1 := by
      rw [h1]; exact totalDegree_affine_eq_one hde1
    refine ⟨by omega, by omega, by omega⟩
  | nil_j j hJ hnA =>
    simp only [Bool.false_eq_true, ↓reduceIte, rprod, one_mul]
    obtain ⟨a1, b1, c1, p, h0, h1, ha1, hb1, hp⟩ := mem_J_not_A hJ hnA
    obtain ⟨ua, hua⟩ := ha1
    set va : ℤ := ((ua⁻¹ : ℤˣ) : ℤ)
    have hva : va * a1 = 1 := by
      dsimp only [va]
      rw [← hua, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have ha1_ne : a1 ≠ 0 := by intro h; rw [h, mul_zero] at hva; omega
    have hdeg0 : (j (X 0)).totalDegree = 1 := by
      rw [h0]
      have h0' : (C a1 * X 0 + C c1 : P2) = C a1 * X 0 + C 0 * X 1 + C c1 := by simp
      rw [h0']
      exact totalDegree_affine_eq_one (Or.inl ha1_ne)
    have hcc1_lt : (C c1 : P2).totalDegree < (C a1 * X 0 : P2).totalDegree := by
      rw [totalDegree_C, totalDegree_C_mul_of_ne_zero ha1_ne, totalDegree_X]
      omega
    have hLF0 : LF (j (X 0)) = C a1 * X 0 := by
      rw [h0, LF_add_eq_left_of_lt hcc1_lt, LF_C_mul ha1_ne]
      have hX0 : LF (X 0 : P2) = X 0 := by
        rw [LF, totalDegree_X, homogeneousComponent_eq_self (isHomogeneous_X ℤ (0 : Fin 2))]
      rw [hX0]
    have hX0_eq : (X 0 : P2) = C va * LF (j (X 0)) := by
      rw [hLF0, ← mul_assoc, ← map_mul, hva, map_one, one_mul]
    have hpa := totalDegree_aeval_poly_and_LF (f := (X 0 : P2))
      (by simp [totalDegree_X]) (by omega : 1 ≤ p.natDegree)
    have hCbX1_lt : (C b1 * X 1 : P2).totalDegree < (Polynomial.aeval (X 0 : P2) p).totalDegree := by
      rw [hpa.1, totalDegree_X, mul_one]
      calc (C b1 * X 1 : P2).totalDegree ≤ (C b1 : P2).totalDegree + (X 1 : P2).totalDegree :=
            totalDegree_mul _ _
        _ = 1 := by rw [totalDegree_C, totalDegree_X, zero_add]
        _ < p.natDegree := by omega
    have hdeg1 : (j (X 1)).totalDegree = p.natDegree := by
      rw [h1, totalDegree_add_eq_right_of_totalDegree_lt hCbX1_lt, hpa.1, totalDegree_X, mul_one]
    have hLF1 : LF (j (X 1)) = C (p.leadingCoeff * va ^ p.natDegree) * (LF (j (X 0))) ^ p.natDegree := by
      rw [h1, LF_add_eq_right_of_lt hCbX1_lt, hpa.2]
      have hX0lf : LF (X 0 : P2) = X 0 := by
        rw [LF, totalDegree_X, homogeneousComponent_eq_self (isHomogeneous_X ℤ (0 : Fin 2))]
      conv_lhs => rw [hX0lf, hX0_eq]
      rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul]
    refine ⟨by omega, by omega, p.natDegree, p.leadingCoeff * va ^ p.natDegree, hp,
      by rw [hdeg1, hdeg0, mul_one], hLF1⟩
  | @cons_a a l' hA hnJ _ ih =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ih
    simp only [↓reduceIte, rprod]
    obtain ⟨h1_f', hlt', d, u, hd, hdg', hLg'⟩ := ih
    obtain ⟨a1, b1, c1, d1, e1, f1, h0, h1, hdet, hb1⟩ := mem_A_not_J hA hnJ
    set φ' := rprod l'
    set f' := φ' (X 0)
    set g' := φ' (X 1)
    have hfx : (φ' * a) (X 0) = C a1 * f' + C b1 * g' + C c1 := by
      change φ' (a (X 0)) = _
      rw [h0, map_add, map_add, map_mul, map_mul]
      have hc1 : φ' (C a1) = C a1 := φ'.commutes a1
      have hc2 : φ' (C b1) = C b1 := φ'.commutes b1
      have hc3 : φ' (C c1) = C c1 := φ'.commutes c1
      rw [hc1, hc2, hc3]
    have hgx : (φ' * a) (X 1) = C d1 * f' + C e1 * g' + C f1 := by
      change φ' (a (X 1)) = _
      rw [h1, map_add, map_add, map_mul, map_mul]
      have hc1 : φ' (C d1) = C d1 := φ'.commutes d1
      have hc2 : φ' (C e1) = C e1 := φ'.commutes e1
      have hc3 : φ' (C f1) = C f1 := φ'.commutes f1
      rw [hc1, hc2, hc3]
    have hlt_a1 : (C a1 * f' + C c1).totalDegree < (C b1 * g').totalDegree := by
      rw [totalDegree_C_mul_of_ne_zero hb1]
      calc (C a1 * f' + C c1).totalDegree
          ≤ max (C a1 * f').totalDegree (C c1).totalDegree := totalDegree_add _ _
        _ = (C a1 * f').totalDegree := by rw [totalDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ (C a1 : P2).totalDegree + f'.totalDegree := totalDegree_mul _ _
        _ = f'.totalDegree := by rw [totalDegree_C, zero_add]
        _ < g'.totalDegree := hlt'
    have hfx_rw : C a1 * f' + C b1 * g' + C c1 = C b1 * g' + (C a1 * f' + C c1) := by ring
    have hdeg_f : ((φ' * a) (X 0)).totalDegree = g'.totalDegree := by
      rw [hfx, hfx_rw, totalDegree_add_eq_left_of_totalDegree_lt hlt_a1,
        totalDegree_C_mul_of_ne_zero hb1]
    have hLF_f : LF ((φ' * a) (X 0)) = C b1 * LF g' := by
      rw [hfx, hfx_rw, LF_add_eq_left_of_lt hlt_a1, LF_C_mul hb1]
    have hdeg_g_le : ((φ' * a) (X 1)).totalDegree ≤ g'.totalDegree := by
      rw [hgx]
      calc (C d1 * f' + C e1 * g' + C f1).totalDegree
          ≤ max f'.totalDegree g'.totalDegree := totalDegree_linear_combo_le d1 e1 f1 f' g'
        _ = g'.totalDegree := max_eq_right (le_of_lt hlt')
    refine ⟨by omega, by omega, ?_⟩
    intro hglt
    have he1 : e1 = 0 := by
      by_contra he1_ne
      have hlt_d1 : (C d1 * f' + C f1).totalDegree < (C e1 * g').totalDegree := by
        rw [totalDegree_C_mul_of_ne_zero he1_ne]
        calc (C d1 * f' + C f1).totalDegree
            ≤ max (C d1 * f').totalDegree (C f1).totalDegree := totalDegree_add _ _
          _ = (C d1 * f').totalDegree := by rw [totalDegree_C, max_eq_left (Nat.zero_le _)]
          _ ≤ (C d1 : P2).totalDegree + f'.totalDegree := totalDegree_mul _ _
          _ = f'.totalDegree := by rw [totalDegree_C, zero_add]
          _ < g'.totalDegree := hlt'
      have hgx_rw : C d1 * f' + C e1 * g' + C f1 = C e1 * g' + (C d1 * f' + C f1) := by ring
      have hdeg_g_eq : ((φ' * a) (X 1)).totalDegree = g'.totalDegree := by
        rw [hgx, hgx_rw, totalDegree_add_eq_left_of_totalDegree_lt hlt_d1,
          totalDegree_C_mul_of_ne_zero he1_ne]
      omega
    rw [he1, mul_zero, zero_sub, IsUnit.neg_iff, IsUnit.mul_iff] at hdet
    obtain ⟨_, ⟨ud1, hud1⟩⟩ := hdet
    set vd1 : ℤ := ((ud1⁻¹ : ℤˣ) : ℤ)
    have hvd1 : vd1 * d1 = 1 := by
      dsimp only [vd1]
      rw [← hud1, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hd1_ne : d1 ≠ 0 := by intro h; rw [h, mul_zero] at hvd1; omega
    have hgx' : (φ' * a) (X 1) = C d1 * f' + C f1 := by rw [hgx, he1]; simp
    have hcf1_lt : (C f1 : P2).totalDegree < (C d1 * f').totalDegree := by
      rw [totalDegree_C, totalDegree_C_mul_of_ne_zero hd1_ne]; omega
    have hdeg_g : ((φ' * a) (X 1)).totalDegree = f'.totalDegree := by
      rw [hgx', totalDegree_add_eq_left_of_totalDegree_lt hcf1_lt,
        totalDegree_C_mul_of_ne_zero hd1_ne]
    have hLF_g : LF ((φ' * a) (X 1)) = C d1 * LF f' := by
      rw [hgx', LF_add_eq_left_of_lt hcf1_lt, LF_C_mul hd1_ne]
    have hLF_f'_eq : LF f' = C vd1 * LF ((φ' * a) (X 1)) := by
      rw [hLF_g, ← mul_assoc, ← map_mul, hvd1, map_one, one_mul]
    refine ⟨d, b1 * u * vd1 ^ d, hd, by rw [hdeg_f, hdeg_g, hdg'], ?_⟩
    rw [hLF_f, hLg', hLF_f'_eq, mul_pow, ← map_pow]
    simp only [map_mul]
    ring
  | @cons_j j l' hJ hnA _ ih =>
    simp only [↓reduceIte] at ih
    simp only [Bool.false_eq_true, ↓reduceIte, rprod]
    obtain ⟨h1_f', hle', _⟩ := ih
    obtain ⟨a1, b1, c1, p, h0, h1, ha1, hb1, hp⟩ := mem_J_not_A hJ hnA
    obtain ⟨ua, hua⟩ := ha1
    set va : ℤ := ((ua⁻¹ : ℤˣ) : ℤ)
    have hva : va * a1 = 1 := by
      dsimp only [va]
      rw [← hua, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have ha1_ne : a1 ≠ 0 := by intro h; rw [h, mul_zero] at hva; omega
    set φ' := rprod l'
    set f' := φ' (X 0)
    set g' := φ' (X 1)
    have hfx : (φ' * j) (X 0) = C a1 * f' + C c1 := by
      change φ' (j (X 0)) = _
      rw [h0, map_add, map_mul]
      have hc1 : φ' (C a1) = C a1 := φ'.commutes a1
      have hc2 : φ' (C c1) = C c1 := φ'.commutes c1
      rw [hc1, hc2]
    have hgx : (φ' * j) (X 1) = C b1 * g' + Polynomial.aeval f' p := by
      change φ' (j (X 1)) = _
      rw [h1, map_add, map_mul]
      have hc : φ' (C b1) = C b1 := φ'.commutes b1
      have hp' : φ' (Polynomial.aeval (X 0) p) = Polynomial.aeval f' p :=
        (Polynomial.aeval_algHom_apply (φ' : P2 →ₐ[ℤ] P2) (X 0) p).symm
      rw [hc, hp']
    have hcc1_lt : (C c1 : P2).totalDegree < (C a1 * f').totalDegree := by
      rw [totalDegree_C, totalDegree_C_mul_of_ne_zero ha1_ne]; omega
    have hdeg_f : ((φ' * j) (X 0)).totalDegree = f'.totalDegree := by
      rw [hfx, totalDegree_add_eq_left_of_totalDegree_lt hcc1_lt,
        totalDegree_C_mul_of_ne_zero ha1_ne]
    have hLF_f : LF ((φ' * j) (X 0)) = C a1 * LF f' := by
      rw [hfx, LF_add_eq_left_of_lt hcc1_lt, LF_C_mul ha1_ne]
    have hLF_f'_eq : LF f' = C va * LF ((φ' * j) (X 0)) := by
      rw [hLF_f, ← mul_assoc, ← map_mul, hva, map_one, one_mul]
    have hpa := totalDegree_aeval_poly_and_LF h1_f' (by omega : 1 ≤ p.natDegree)
    have hbg'_lt : (C b1 * g').totalDegree < (Polynomial.aeval f' p).totalDegree := by
      rw [hpa.1]
      have h1' : (C b1 * g').totalDegree ≤ g'.totalDegree := by
        calc (C b1 * g').totalDegree ≤ (C b1 : P2).totalDegree + g'.totalDegree :=
              totalDegree_mul _ _
          _ = g'.totalDegree := by rw [totalDegree_C, zero_add]
      have h2' : f'.totalDegree < p.natDegree * f'.totalDegree := by
        nlinarith
      omega
    have hdeg_g : ((φ' * j) (X 1)).totalDegree = p.natDegree * f'.totalDegree := by
      rw [hgx, totalDegree_add_eq_right_of_totalDegree_lt hbg'_lt, hpa.1]
    have hLF_g : LF ((φ' * j) (X 1)) =
        C (p.leadingCoeff * va ^ p.natDegree) * (LF ((φ' * j) (X 0))) ^ p.natDegree := by
      rw [hgx, LF_add_eq_right_of_lt hbg'_lt, hpa.2, hLF_f'_eq, mul_pow, ← map_pow]
      simp only [map_mul]
      ring
    refine ⟨by omega, ?_, p.natDegree, p.leadingCoeff * va ^ p.natDegree, hp,
      by rw [hdeg_g, hdeg_f], hLF_g⟩
    rw [hdeg_f, hdeg_g]
    nlinarith

-- Section 6: Nagata automorphism over ℤ and contradiction

noncomputable def nw : P2 := C 2 * X 0 + X 1 ^ 2

noncomputable def nagata : Aut2 :=
  mkAut2
    (X 0 - C 2 * X 1 * nw - C 2 * nw ^ 2)
    (X 1 + C 2 * nw)
    (X 0 + C 2 * X 1 * nw - C 2 * nw ^ 2)
    (X 1 - C 2 * nw)
    (by simp only [nw, map_add, map_sub, map_mul, map_pow, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat]; ring)
    (by simp only [nw, map_add, map_sub, map_mul, map_pow, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat]; ring)
    (by simp only [nw, map_add, map_sub, map_mul, map_pow, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat]; ring)
    (by simp only [nw, map_add, map_mul, map_pow, aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_ofNat]; ring)

lemma nagata_X0_eq :
    nagata (X 0) = C (-2) * X 1 ^ 4 +
      (X 0 - C 4 * X 0 * X 1 - C 2 * X 1 ^ 3 - C 8 * X 0 ^ 2 - C 8 * X 0 * X 1 ^ 2) := by
  simp only [nagata, mkAut2, nw, AlgEquiv.ofAlgHom_apply, aeval_X, Matrix.cons_val_zero,
    map_neg, map_ofNat]
  ring

lemma nagata_X1_eq : nagata (X 1) = C 2 * X 1 ^ 2 + (X 1 + C 4 * X 0) := by
  simp only [nagata, mkAut2, nw, AlgEquiv.ofAlgHom_apply, aeval_X, Matrix.cons_val_one,
    Matrix.cons_val_zero, map_ofNat]
  ring

lemma totalDegree_le_of_mul_X_pow (a : ℤ) (m n : ℕ) :
    (C a * X 0 ^ m * X 1 ^ n : P2).totalDegree ≤ m + n := by
  calc (C a * X 0 ^ m * X 1 ^ n : P2).totalDegree
      ≤ (C a * X 0 ^ m : P2).totalDegree + (X 1 ^ n : P2).totalDegree := totalDegree_mul _ _
    _ ≤ ((C a : P2).totalDegree + (X 0 ^ m : P2).totalDegree) + (X 1 ^ n : P2).totalDegree :=
        Nat.add_le_add_right (totalDegree_mul _ _) _
    _ ≤ (0 + m * (X 0 : P2).totalDegree) + n * (X 1 : P2).totalDegree := by
        rw [totalDegree_C]
        exact Nat.add_le_add (Nat.add_le_add_left (totalDegree_pow _ _) _) (totalDegree_pow _ _)
    _ = m + n := by simp [totalDegree_X]

lemma nagata_deg_and_LF :
    (nagata (X 0)).totalDegree = 4 ∧
    (nagata (X 1)).totalDegree = 2 ∧
    LF (nagata (X 0)) = C (-2) * X 1 ^ 4 ∧
    LF (nagata (X 1)) = C 2 * X 1 ^ 2 := by
  have hX1_ne : (X 1 : P2) ≠ 0 := X_ne_zero 1
  have hLF_X1 : LF (X 1 : P2) = X 1 := by
    rw [LF, totalDegree_X, homogeneousComponent_eq_self (isHomogeneous_X ℤ (1 : Fin 2))]
  have htop0_deg : (C (-2) * X 1 ^ 4 : P2).totalDegree = 4 := by
    rw [totalDegree_C_mul_of_ne_zero (by omega), totalDegree_pow_of_ne_zero hX1_ne, totalDegree_X,
      mul_one]
  have htop0_LF : LF (C (-2) * X 1 ^ 4 : P2) = C (-2) * X 1 ^ 4 := by
    rw [LF_C_mul (by omega), LF_pow hX1_ne, hLF_X1]
  have htop1_deg : (C 2 * X 1 ^ 2 : P2).totalDegree = 2 := by
    rw [totalDegree_C_mul_of_ne_zero (by omega), totalDegree_pow_of_ne_zero hX1_ne, totalDegree_X,
      mul_one]
  have htop1_LF : LF (C 2 * X 1 ^ 2 : P2) = C 2 * X 1 ^ 2 := by
    rw [LF_C_mul (by omega), LF_pow hX1_ne, hLF_X1]
  have hrest0_lt :
      (X 0 - C 4 * X 0 * X 1 - C 2 * X 1 ^ 3 - C 8 * X 0 ^ 2 - C 8 * X 0 * X 1 ^ 2 : P2).totalDegree <
      (C (-2) * X 1 ^ 4 : P2).totalDegree := by
    rw [htop0_deg]
    have h1 : (X 0 : P2).totalDegree ≤ 3 := by simp [totalDegree_X]
    have h2 : (C 4 * X 0 * X 1 : P2).totalDegree ≤ 3 := by
      have := totalDegree_le_of_mul_X_pow 4 1 1; simpa using this.trans (by omega)
    have h3 : (C 2 * X 1 ^ 3 : P2).totalDegree ≤ 3 := by
      have := totalDegree_le_of_mul_X_pow 2 0 3; simpa using this
    have h4 : (C 8 * X 0 ^ 2 : P2).totalDegree ≤ 3 := by
      have := totalDegree_le_of_mul_X_pow 8 2 0; simpa using this.trans (by omega)
    have h5 : (C 8 * X 0 * X 1 ^ 2 : P2).totalDegree ≤ 3 := by
      have := totalDegree_le_of_mul_X_pow 8 1 2; simpa using this
    have hsub : ∀ p q : P2, p.totalDegree ≤ 3 → q.totalDegree ≤ 3 → (p - q).totalDegree ≤ 3 := by
      intro p q hp hq
      rw [sub_eq_add_neg]
      apply le_trans (totalDegree_add _ _)
      rw [totalDegree_neg]
      exact max_le hp hq
    exact Nat.lt_of_le_of_lt (hsub _ _ (hsub _ _ (hsub _ _ (hsub _ _ h1 h2) h3) h4) h5) (by omega)
  have hrest1_lt : (X 1 + C 4 * X 0 : P2).totalDegree < (C 2 * X 1 ^ 2 : P2).totalDegree := by
    rw [htop1_deg]
    have h1 : (X 1 : P2).totalDegree ≤ 1 := by simp [totalDegree_X]
    have h2 : (C 4 * X 0 : P2).totalDegree ≤ 1 := by
      have := totalDegree_le_of_mul_X_pow 4 1 0; simpa using this
    exact Nat.lt_of_le_of_lt (le_trans (totalDegree_add _ _) (max_le h1 h2)) (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nagata_X0_eq, totalDegree_add_eq_left_of_totalDegree_lt hrest0_lt, htop0_deg]
  · rw [nagata_X1_eq, totalDegree_add_eq_left_of_totalDegree_lt hrest1_lt, htop1_deg]
  · rw [nagata_X0_eq, LF_add_eq_left_of_lt hrest0_lt, htop0_LF]
  · rw [nagata_X1_eq, LF_add_eq_left_of_lt hrest1_lt, htop1_LF]

lemma nagata_not_mem_closure :
    nagata ∉ Subgroup.closure ({φ : Aut2 | IsAffine φ} ∪ {φ | IsTriangular φ}) := by
  intro hmem
  obtain ⟨hd0, hd1, hLF0, hLF1⟩ := nagata_deg_and_LF
  rcases closure_decomp hmem with hA | hJ | ⟨b, l, halt, hprod⟩
  · obtain ⟨a, b, c, _, _, _, h0, _⟩ := hA
    have hle : (nagata (X 0)).totalDegree ≤ 1 := by
      rw [h0]
      calc (C a * X 0 + C b * X 1 + C c : P2).totalDegree
          ≤ max (X 0 : P2).totalDegree (X 1 : P2).totalDegree :=
            totalDegree_linear_combo_le a b c (X 0) (X 1)
        _ = 1 := by simp [totalDegree_X]
    omega
  · obtain ⟨a, _, c, _, h0, _⟩ := hJ
    have hle : (nagata (X 0)).totalDegree ≤ 1 := by
      rw [h0]
      have h0' : (C a * X 0 + C c : P2) = C a * X 0 + C 0 * X 1 + C c := by simp
      rw [h0']
      calc (C a * X 0 + C 0 * X 1 + C c : P2).totalDegree
          ≤ max (X 0 : P2).totalDegree (X 1 : P2).totalDegree :=
            totalDegree_linear_combo_le a 0 c (X 0) (X 1)
        _ = 1 := by simp [totalDegree_X]
    omega
  · have hp := alt_prop halt
    rw [hprod] at hp
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hp
      obtain ⟨_, hlt, _⟩ := hp
      omega
    · simp only [↓reduceIte] at hp
      obtain ⟨_, _, hdiv⟩ := hp
      obtain ⟨d, c, hd2, hdeq, hLFeq⟩ := hdiv (by omega)
      rw [hd0, hd1] at hdeq
      have hd_eq : d = 2 := by omega
      subst hd_eq
      rw [hLF0, hLF1] at hLFeq
      have hcoeff := congr_arg (coeff (Finsupp.single (1 : Fin 2) 4)) hLFeq
      have hR : C c * (C 2 * X 1 ^ 2 : P2) ^ 2 = C (4 * c) * X 1 ^ 4 := by
        simp only [map_mul, map_ofNat]
        ring
      rw [hR] at hcoeff
      rw [coeff_C_mul, coeff_C_mul, X_pow_eq_monomial, coeff_monomial, if_pos rfl,
        mul_one, mul_one] at hcoeff
      omega

end OMA.P_mo_259202

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259202.main) := by
  intro h
  have hZ := h ℤ OMA.P_mo_259202.int_not_isField
  have hmem : OMA.P_mo_259202.nagata ∈
      Subgroup.closure
        ({φ : MvPolynomial (Fin 2) ℤ ≃ₐ[ℤ] MvPolynomial (Fin 2) ℤ | IsAffine φ} ∪
         {φ | IsTriangular φ}) := by
    rw [hZ]
    trivial
  exact OMA.P_mo_259202.nagata_not_mem_closure hmem
