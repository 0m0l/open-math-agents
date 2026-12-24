import OMAStatements.S_mo_259758

/-!
# Disproof of MathOverflow 259758

We construct two smooth connected projective surfaces `V, V' ⊂ ℙ⁵` over `ℂ`:
* `V = V(F₁, F₂, F₃) ⊂ ℙ⁵` is the smooth complete intersection of degrees `(2, 2, 3)` defined by
  `F₁ = ∑_{k=0}^5 x_k²`, `F₂ = ∑_{k=0}^5 (k + 1) x_k²`, `F₃ = ∑_{k=0}^5 x_k³`, with
  `c(T_V) = 1 - h + 6 h²` and `c(T_V)⁻¹ = 1 + h - 5 h²`.
* `V' = V(G) ⊂ ℙ¹ × ℙ² ↪ ℙ⁵` (via the Segre embedding of multidegree `(1, 1)`) is the smooth
  hypersurface of bidegree `(6, 3)` defined by
  `G = s₀⁶ (t₀³ + t₁³ + t₂³) + s₁⁶ (t₀³ + 2 t₁³ + 4 t₂³)`, with
  `c(T_{V'}) = 1 - 4 h₁ + (18 h₁ h₂ + 3 h₂²)` and `c(T_{V'})⁻¹ = 1 + 4 h₁ - (18 h₁ h₂ + 3 h₂²)`.

In `CH*(ℙ⁵) ≅ ℤ[H]/(H⁶)`, their Chern classes have identical pushforwards in every degree:
`i_{V,*} c₀ = i_{V',*} c₀ = 12 H³`, `i_{V,*} c₁ = i_{V',*} c₁ = -12 H⁴`,
`i_{V,*} c₂ = i_{V',*} c₂ = 72 H⁵`, and `0` for `k ≥ 3`.
However, the degree-5 pushforwards of their inverse total Chern classes disagree:
`i_{V,*}(c(T_V)⁻¹)₅ = -60 ≠ -72 = i_{V',*}(c(T_{V'})⁻¹)₅`.
-/

open scoped BigOperators

namespace OMA.P_mo_259758

open OMA.S_mo_259758

/-! ### Part 1: Smooth complete intersection `V = V(F₁, F₂, F₃) ⊂ ℙ⁵` of degrees `(2, 2, 3)` -/

def nV : Fin 1 → ℕ := fun _ => 5

def dV : Fin 3 → Fin 1 → ℕ := ![fun _ => 2, fun _ => 2, fun _ => 3]

noncomputable def polyF1 : MvPolynomial (Coord nV) ℂ :=
  ∑ k : Fin 6, MvPolynomial.X ⟨0, k⟩ ^ 2

noncomputable def polyF2 : MvPolynomial (Coord nV) ℂ :=
  ∑ k : Fin 6, MvPolynomial.C (((k : ℕ) + 1 : ℕ) : ℂ) * MvPolynomial.X ⟨0, k⟩ ^ 2

noncomputable def polyF3 : MvPolynomial (Coord nV) ℂ :=
  ∑ k : Fin 6, MvPolynomial.X ⟨0, k⟩ ^ 3

noncomputable def polysV : Fin 3 → MvPolynomial (Coord nV) ℂ :=
  ![polyF1, polyF2, polyF3]

lemma coord1_ne {k i : Fin 6} (h : k ≠ i) : (⟨0, k⟩ : Coord nV) ≠ ⟨0, i⟩ :=
  fun he => h (by cases he; rfl)

lemma isMultiHom_sum_single (deg : ℕ) (coeff : Fin 6 → ℂ) :
    IsMultiHomogeneous (n := nV) (fun _ => deg)
      (∑ k : Fin 6, MvPolynomial.C (coeff k) * MvPolynomial.X ⟨0, k⟩ ^ deg) := by
  intro m hm j
  fin_cases j
  have hne : (∑ k : Fin 6,
      MvPolynomial.C (coeff k) * MvPolynomial.X (⟨0, k⟩ : Coord nV) ^ deg).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  rw [MvPolynomial.coeff_sum] at hne
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.coeff_monomial] at hk
  have hmk : Finsupp.single (⟨0, k⟩ : Coord nV) deg = m := by
    by_contra h
    exact hk (if_neg h)
  subst hmk
  change (∑ x : Fin 6, (Finsupp.single (⟨0, k⟩ : Coord nV) deg) ⟨0, x⟩) = deg
  rw [Finset.sum_eq_single k]
  · simp
  · intro x _ hxk
    exact Finsupp.single_eq_of_ne (coord1_ne hxk)
  · intro h
    exact absurd (Finset.mem_univ k) h

lemma hpolyV : ∀ l : Fin 3, IsMultiHomogeneous (dV l) (polysV l) := by
  intro l
  fin_cases l
  · simpa [polysV, polyF1, dV] using isMultiHom_sum_single 2 (fun _ => 1)
  · simpa [polysV, polyF2, dV] using isMultiHom_sum_single 2 (fun k => (((k : ℕ) + 1 : ℕ) : ℂ))
  · simpa [polysV, polyF3, dV] using isMultiHom_sum_single 3 (fun _ => 1)

noncomputable def ptV : Coord nV → ℂ
  | ⟨_, k⟩ =>
    let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I
    ![1, s, 1, -1, -s, -1] k

lemma ptV_proj : IsProjPoint nV ptV := by
  intro j
  fin_cases j
  exact ⟨0, by simp [ptV]⟩

lemma ptV_sq_s : (((Real.sqrt 2 : ℝ) : ℂ) * Complex.I) ^ 2 = -2 := by
  rw [mul_pow, Complex.I_sq]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [h2]
  ring

lemma ptV_zeros : ∀ l : Fin 3, MvPolynomial.eval ptV (polysV l) = 0 := by
  intro l
  have hs := ptV_sq_s
  fin_cases l
  · simp [polysV, polyF1, Fin.sum_univ_six, ptV]
    linear_combination 2 * hs
  · simp [polysV, polyF2, Fin.sum_univ_six, ptV]
    linear_combination 7 * hs
  · simp [polysV, polyF3, Fin.sum_univ_six, ptV]
    ring

lemma eval_pderiv_sum_single (deg : ℕ) (coeff : Fin 6 → ℂ) (p : Coord nV → ℂ)
    (i : Fin 6) :
    MvPolynomial.eval p
      (MvPolynomial.pderiv (⟨0, i⟩ : Coord nV)
        (∑ k : Fin 6, MvPolynomial.C (coeff k) * MvPolynomial.X ⟨0, k⟩ ^ deg)) =
      coeff i * (deg : ℂ) * p ⟨0, i⟩ ^ (deg - 1) := by
  rw [map_sum, map_sum]
  rw [Finset.sum_eq_single i]
  · simp [Derivation.leibniz_pow]
    ring
  · intro k _ hki
    have hne : (⟨0, k⟩ : Coord nV) ≠ ⟨0, i⟩ := coord1_ne hki
    simp [Derivation.leibniz_pow, Pi.single_eq_of_ne hne]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

lemma lagrange_pos {S : Finset (Fin 6)} (hS : 2 ≤ S.card) :
    let m0 : ℝ := ∑ _i ∈ S, (1 : ℝ)
    let m1 : ℝ := ∑ i ∈ S, ((i : ℕ) + 1 : ℝ)
    let m2 : ℝ := ∑ i ∈ S, ((i : ℕ) + 1 : ℝ) ^ 2
    0 < m0 * m2 - m1 ^ 2 := by
  intro m0 m1 m2
  have hid :
      2 * (m0 * m2 - m1 ^ 2) =
        ∑ i ∈ S, ∑ j ∈ S, (((i : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ)) ^ 2 := by
    have hexp : ∀ i j : Fin 6,
        (((i : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ)) ^ 2 =
          ((i : ℕ) + 1 : ℝ) ^ 2 - 2 * (((i : ℕ) + 1 : ℝ) * ((j : ℕ) + 1 : ℝ)) +
            ((j : ℕ) + 1 : ℝ) ^ 2 := fun i j => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [m0, m1, m2, Finset.sum_const, nsmul_eq_mul, mul_one]
    ring
  obtain ⟨i₀, hi₀, j₀, hj₀, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by norm_num) hS)
  have hterm : 0 < (((i₀ : ℕ) + 1 : ℝ) - ((j₀ : ℕ) + 1 : ℝ)) ^ 2 := by
    have hne : ((i₀ : ℕ) + 1 : ℝ) - ((j₀ : ℕ) + 1 : ℝ) ≠ 0 := by
      intro h
      apply hij
      apply Fin.ext
      exact_mod_cast (by linarith : (i₀ : ℝ) = (j₀ : ℝ))
    exact sq_pos_of_ne_zero hne
  have hsum_pos : 0 < ∑ i ∈ S, ∑ j ∈ S, (((i : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ)) ^ 2 := by
    have hinner : 0 < ∑ j ∈ S, (((i₀ : ℕ) + 1 : ℝ) - ((j : ℕ) + 1 : ℝ)) ^ 2 :=
      Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨j₀, hj₀, hterm⟩
    exact Finset.sum_pos'
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) ⟨i₀, hi₀, hinner⟩
  linarith

lemma smoothV :
    ∀ p : Coord nV → ℂ, IsProjPoint nV p →
      (∀ l : Fin 3, MvPolynomial.eval p (polysV l) = 0) →
      ∀ v : Fin 3 → ℂ,
        (∀ idx : Coord nV,
          (∑ l : Fin 3, v l * MvPolynomial.eval p (MvPolynomial.pderiv idx (polysV l))) = 0) →
        ∀ l : Fin 3, v l = 0 := by
  intro p hproj hzero v hjac
  set x : Fin 6 → ℂ := fun k => p ⟨0, k⟩
  have hF1 : ∑ k : Fin 6, x k ^ 2 = 0 := by
    have h := hzero 0
    simpa [polysV, polyF1, x] using h
  have hF2 : ∑ k : Fin 6, (((k : ℕ) + 1 : ℕ) : ℂ) * x k ^ 2 = 0 := by
    have h := hzero 1
    simpa [polysV, polyF2, x] using h
  have hJ : ∀ i : Fin 6,
      v 0 * (2 * x i) + v 1 * (2 * (((i : ℕ) + 1 : ℕ) : ℂ) * x i) + v 2 * (3 * x i ^ 2) = 0 := by
    intro i
    have h := hjac ⟨0, i⟩
    rw [Fin.sum_univ_three] at h
    have hd0 : MvPolynomial.eval p (MvPolynomial.pderiv ⟨0, i⟩ (polysV 0)) = 2 * x i := by
      have := eval_pderiv_sum_single 2 (fun _ => 1) p i
      simpa [polysV, polyF1, x] using this
    have hd1 : MvPolynomial.eval p (MvPolynomial.pderiv ⟨0, i⟩ (polysV 1)) =
        2 * (((i : ℕ) + 1 : ℕ) : ℂ) * x i := by
      have := eval_pderiv_sum_single 2 (fun k => (((k : ℕ) + 1 : ℕ) : ℂ)) p i
      simpa [polysV, polyF2, x, mul_comm, mul_left_comm, mul_assoc] using this
    have hd2 : MvPolynomial.eval p (MvPolynomial.pderiv ⟨0, i⟩ (polysV 2)) = 3 * x i ^ 2 := by
      have := eval_pderiv_sum_single 3 (fun _ => 1) p i
      simpa [polysV, polyF3, x] using this
    rw [hd0, hd1, hd2] at h
    exact h
  set S : Finset (Fin 6) := Finset.univ.filter fun k => x k ≠ 0
  have hS_ne : S.Nonempty := by
    obtain ⟨k, hk⟩ := hproj 0
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  have hS1 : ∑ k ∈ S, x k ^ 2 = 0 := by
    rw [← hF1]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hk
    have hxk : x k = 0 := by
      by_contra h
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    simp [hxk]
  have hS2 : ∑ k ∈ S, (((k : ℕ) + 1 : ℕ) : ℂ) * x k ^ 2 = 0 := by
    rw [← hF2]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hk
    have hxk : x k = 0 := by
      by_contra h
      exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    simp [hxk]
  have hS_card : 2 ≤ S.card := by
    by_contra hlt
    have hle : S.card ≤ 1 := by omega
    obtain ⟨i₀, hi₀⟩ := hS_ne
    have huniq := Finset.card_le_one.mp hle
    have hSeq : S = {i₀} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hi₀, fun j hj => huniq j hj i₀ hi₀⟩
    rw [hSeq, Finset.sum_singleton] at hS1
    have hxi : x i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
    exact hxi (sq_eq_zero_iff.mp hS1)
  have hv2 : v 2 = 0 := by
    by_contra hv2_ne
    set a : ℂ := -(2 * v 0) / (3 * v 2)
    set b : ℂ := -(2 * v 1) / (3 * v 2)
    have h3v2 : (3 : ℂ) * v 2 ≠ 0 := mul_ne_zero (by norm_num) hv2_ne
    have hx_eq : ∀ i ∈ S, x i = a + (((i : ℕ) + 1 : ℕ) : ℂ) * b := by
      intro i hi
      have hxi : x i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hJi := hJ i
      have hlin : (3 * v 2) * x i + (2 * v 0 + 2 * v 1 * (((i : ℕ) + 1 : ℕ) : ℂ)) = 0 := by
        apply mul_right_cancel₀ hxi
        linear_combination hJi
      have hsol : (3 * v 2) * x i = -(2 * v 0) + (((i : ℕ) + 1 : ℕ) : ℂ) * (-(2 * v 1)) := by
        linear_combination hlin
      simp only [a, b]
      field_simp [h3v2]
      linear_combination hsol
    have hb_ne : b ≠ 0 := by
      intro hb0
      have h1 : ∑ _i ∈ S, a ^ 2 = 0 := by
        rw [← hS1]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hx_eq i hi, hb0]
        ring
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      have hcard_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ha0 : a = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left hcard_ne)
      obtain ⟨i₀, hi₀⟩ := hS_ne
      have hxi : x i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
      exact hxi (by rw [hx_eq i₀ hi₀, ha0, hb0]; ring)
    set t : ℂ := a / b
    have ht_eq : ∀ i ∈ S, x i = b * (t + (((i : ℕ) + 1 : ℕ) : ℂ)) := by
      intro i hi
      rw [hx_eq i hi]
      simp only [t]
      field_simp [hb_ne]
    have hp_sum : ∑ i ∈ S, (t + (((i : ℕ) + 1 : ℕ) : ℂ)) ^ 2 = 0 := by
      have h : b ^ 2 * ∑ i ∈ S, (t + (((i : ℕ) + 1 : ℕ) : ℂ)) ^ 2 = 0 := by
        rw [Finset.mul_sum, ← hS1]
        apply Finset.sum_congr rfl
        intro i hi
        rw [ht_eq i hi]
        ring
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hb_ne)
    have hq_sum : ∑ i ∈ S, (((i : ℕ) + 1 : ℕ) : ℂ) * (t + (((i : ℕ) + 1 : ℕ) : ℂ)) ^ 2 = 0 := by
      have h : b ^ 2 * ∑ i ∈ S, (((i : ℕ) + 1 : ℕ) : ℂ) *
          (t + (((i : ℕ) + 1 : ℕ) : ℂ)) ^ 2 = 0 := by
        rw [Finset.mul_sum, ← hS2]
        apply Finset.sum_congr rfl
        intro i hi
        rw [ht_eq i hi]
        ring
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hb_ne)
    set m0 : ℝ := ∑ _i ∈ S, (1 : ℝ)
    set m1 : ℝ := ∑ i ∈ S, ((i : ℕ) + 1 : ℝ)
    set m2 : ℝ := ∑ i ∈ S, ((i : ℕ) + 1 : ℝ) ^ 2
    set m3 : ℝ := ∑ i ∈ S, ((i : ℕ) + 1 : ℝ) ^ 3
    have hm0 : (m0 : ℂ) = ∑ _i ∈ S, (1 : ℂ) := by simp [m0]
    have hm1 : (m1 : ℂ) = ∑ i ∈ S, (((i : ℕ) + 1 : ℕ) : ℂ) := by simp [m1]
    have hm2 : (m2 : ℂ) = ∑ i ∈ S, (((i : ℕ) + 1 : ℕ) : ℂ) ^ 2 := by simp [m2]
    have hm3 : (m3 : ℂ) = ∑ i ∈ S, (((i : ℕ) + 1 : ℕ) : ℂ) ^ 3 := by simp [m3]
    have hp : (m0 : ℂ) * t ^ 2 + 2 * (m1 : ℂ) * t + (m2 : ℂ) = 0 := by
      rw [hm0, hm1, hm2, ← hp_sum]
      calc
        (∑ _i ∈ S, (1 : ℂ)) * t ^ 2 + 2 * (∑ i ∈ S, (((i : ℕ) + 1 : ℕ) : ℂ)) * t +
            ∑ i ∈ S, (((i : ℕ) + 1 : ℕ) : ℂ) ^ 2
          = ∑ i ∈ S, (1 * t ^ 2 + 2 * (((i : ℕ) + 1 : ℕ) : ℂ) * t +
              (((i : ℕ) + 1 : ℕ) : ℂ) ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        _ = ∑ i ∈ S, (t + (((i : ℕ) + 1 : ℕ) : ℂ)) ^ 2 := by
            apply Finset.sum_congr rfl; intro i _; ring
    have hq : (m1 : ℂ) * t ^ 2 + 2 * (m2 : ℂ) * t + (m3 : ℂ) = 0 := by
      rw [hm1, hm2, hm3, ← hq_sum]
      calc
        (∑ i ∈ S, (((i : ℕ) + 1 : ℕ) : ℂ)) * t ^ 2 +
            2 * (∑ i ∈ S, (((i : ℕ) + 1 : ℕ) : ℂ) ^ 2) * t +
            ∑ i ∈ S, (((i : ℕ) + 1 : ℕ) : ℂ) ^ 3
          = ∑ i ∈ S, ((((i : ℕ) + 1 : ℕ) : ℂ) * t ^ 2 +
              2 * (((i : ℕ) + 1 : ℕ) : ℂ) ^ 2 * t +
              (((i : ℕ) + 1 : ℕ) : ℂ) ^ 3) := by
            simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        _ = ∑ i ∈ S, (((i : ℕ) + 1 : ℕ) : ℂ) * (t + (((i : ℕ) + 1 : ℕ) : ℂ)) ^ 2 := by
            apply Finset.sum_congr rfl; intro i _; ring
    set tc : ℂ := starRingEnd ℂ t
    have hpc : (m0 : ℂ) * tc ^ 2 + 2 * (m1 : ℂ) * tc + (m2 : ℂ) = 0 := by
      have h := congrArg (starRingEnd ℂ) hp
      simpa [tc, map_add, map_mul, map_pow, map_ofNat, Complex.conj_ofReal] using h
    have hqc : (m1 : ℂ) * tc ^ 2 + 2 * (m2 : ℂ) * tc + (m3 : ℂ) = 0 := by
      have h := congrArg (starRingEnd ℂ) hq
      simpa [tc, map_add, map_mul, map_pow, map_ofNat, Complex.conj_ofReal] using h
    have helim1 : 2 * ((m1 ^ 2 - m0 * m2 : ℝ) : ℂ) * t + ((m1 * m2 - m0 * m3 : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination (m1 : ℂ) * hp - (m0 : ℂ) * hq
    have helim2 : 2 * ((m1 ^ 2 - m0 * m2 : ℝ) : ℂ) * tc + ((m1 * m2 - m0 * m3 : ℝ) : ℂ) = 0 := by
      push_cast
      linear_combination (m1 : ℂ) * hpc - (m0 : ℂ) * hqc
    have hdiff : 2 * ((m1 ^ 2 - m0 * m2 : ℝ) : ℂ) * (t - tc) = 0 := by
      linear_combination helim1 - helim2
    have hlag : 0 < m0 * m2 - m1 ^ 2 := lagrange_pos hS_card
    have hcoeff_ne : (2 : ℂ) * ((m1 ^ 2 - m0 * m2 : ℝ) : ℂ) ≠ 0 := by
      apply mul_ne_zero (by norm_num)
      exact_mod_cast (by linarith : m1 ^ 2 - m0 * m2 ≠ 0)
    have ht_real : t = tc := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hcoeff_ne)
    have htim : t.im = 0 := by
      have h := congrArg Complex.im ht_real
      simp [tc] at h
      linarith
    have ht_cast : t = (t.re : ℂ) := Complex.ext rfl (by simp [htim])
    have hreal_sum : ∑ i ∈ S, (t.re + ((i : ℕ) + 1 : ℝ)) ^ 2 = 0 := by
      have h : ((∑ i ∈ S, (t.re + ((i : ℕ) + 1 : ℝ)) ^ 2 : ℝ) : ℂ) = 0 := by
        rw [← hp_sum]
        push_cast
        apply Finset.sum_congr rfl
        intro i _
        rw [ht_cast]
        simp
      exact_mod_cast h
    have hall0 : ∀ i ∈ S, t.re + ((i : ℕ) + 1 : ℝ) = 0 := by
      intro i hi
      have hsq : (t.re + ((i : ℕ) + 1 : ℝ)) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hreal_sum i hi
      exact sq_eq_zero_iff.mp hsq
    obtain ⟨i₀, hi₀, j₀, hj₀, hij⟩ :=
      Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by norm_num) hS_card)
    have hi0 := hall0 i₀ hi₀
    have hj0 := hall0 j₀ hj₀
    apply hij
    apply Fin.ext
    exact_mod_cast (by linarith : (i₀ : ℝ) = (j₀ : ℝ))
  have hlin : ∀ i ∈ S, v 0 + (((i : ℕ) + 1 : ℕ) : ℂ) * v 1 = 0 := by
    intro i hi
    have hxi : x i ≠ 0 := (Finset.mem_filter.mp hi).2
    have hJi := hJ i
    rw [hv2] at hJi
    apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hxi)
    linear_combination hJi
  obtain ⟨i₀, hi₀, j₀, hj₀, hij⟩ :=
    Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by norm_num) hS_card)
  have hv1 : v 1 = 0 := by
    have hsub : ((((i₀ : ℕ) + 1 : ℕ) : ℂ) - (((j₀ : ℕ) + 1 : ℕ) : ℂ)) * v 1 = 0 := by
      linear_combination hlin i₀ hi₀ - hlin j₀ hj₀
    have hne : ((((i₀ : ℕ) + 1 : ℕ) : ℂ) - (((j₀ : ℕ) + 1 : ℕ) : ℂ)) ≠ 0 := by
      intro h
      apply hij
      apply Fin.ext
      push_cast at h
      have h' : ((i₀ : ℕ) : ℂ) = ((j₀ : ℕ) : ℂ) := by linear_combination h
      exact Nat.cast_injective h'
    exact (mul_eq_zero.mp hsub).resolve_left hne
  have hv0 : v 0 = 0 := by
    have h := hlin i₀ hi₀
    rw [hv1] at h
    linear_combination h
  intro l
  fin_cases l
  · exact hv0
  · exact hv1
  · exact hv2

lemma ciV_hr : 0 < (1 : ℕ) := by norm_num
lemma ciV_hn : ∀ j : Fin 1, 0 < nV j := fun j => by fin_cases j; simp [nV]
lemma ciV_hc : 3 ≤ ∑ j : Fin 1, nV j := by simp [nV]
lemma ciV_hdim_pos : 1 ≤ (∑ j : Fin 1, nV j) - 3 := by simp [nV]
lemma ciV_hd : ∀ (l : Fin 3) (j : Fin 1), 0 < dV l j :=
  fun l j => by fin_cases l <;> fin_cases j <;> simp [dV]

noncomputable def ciV : SmoothProjCI where
  r := 1
  hr := ciV_hr
  n := nV
  hn := ciV_hn
  c := 3
  hc := ciV_hc
  hdim_pos := ciV_hdim_pos
  d := dV
  hd := ciV_hd
  polys := polysV
  hpoly := hpolyV
  nonempty := ⟨ptV, ptV_proj, ptV_zeros⟩
  smooth := smoothV

lemma embV_hm : ∀ _j : Fin ciV.r, 0 < (1 : ℕ) := fun _ => by norm_num
lemma embV_hdim : ciV.dim ≤ 5 := by
  change (∑ j : Fin 1, nV j) - 3 ≤ 5
  decide
lemma embV_hembed : (∏ j : Fin ciV.r, (ciV.n j + 1).choose 1) ≤ 5 + 1 := by
  change (∏ j : Fin 1, (nV j + 1).choose 1) ≤ 6
  decide

noncomputable def embV : EmbeddedSmoothCI 5 where
  ci := ciV
  m := fun _ => 1
  hm := embV_hm
  hdim := embV_hdim
  hembed := embV_hembed

/-! ### Part 2: Smooth hypersurface `V' ⊂ ℙ¹ × ℙ² ↪ ℙ⁵` of bidegree `(6, 3)` -/

def nV' : Fin 2 → ℕ := ![1, 2]

def dV' : Fin 1 → Fin 2 → ℕ := ![![6, 3]]

def gCoeff : Fin 2 → Fin 3 → ℂ
  | 0, _ => 1
  | 1, 0 => 1
  | 1, 1 => 2
  | 1, 2 => 4

noncomputable def polyG : MvPolynomial (Coord nV') ℂ :=
  ∑ a : Fin 2, ∑ b : Fin 3,
    MvPolynomial.C (gCoeff a b) * (MvPolynomial.X ⟨0, a⟩ ^ 6 * MvPolynomial.X ⟨1, b⟩ ^ 3)

noncomputable def polysV' : Fin 1 → MvPolynomial (Coord nV') ℂ := ![polyG]

lemma coord_ne_01 (a : Fin 2) (b : Fin 3) :
    (⟨0, a⟩ : Coord nV') ≠ ⟨1, b⟩ := by
  intro h; cases h

lemma coord_ne_10 (a : Fin 2) (b : Fin 3) :
    (⟨1, b⟩ : Coord nV') ≠ ⟨0, a⟩ := by
  intro h; cases h

lemma coord2_0_ne {a a₀ : Fin 2} (h : a ≠ a₀) :
    (⟨0, a⟩ : Coord nV') ≠ ⟨0, a₀⟩ :=
  fun he => h (by cases he; rfl)

lemma coord2_1_ne {b b₀ : Fin 3} (h : b ≠ b₀) :
    (⟨1, b⟩ : Coord nV') ≠ ⟨1, b₀⟩ :=
  fun he => h (by cases he; rfl)

lemma hpolyV' : ∀ l : Fin 1, IsMultiHomogeneous (dV' l) (polysV' l) := by
  intro l
  fin_cases l
  intro m hm j
  have hne : polyG.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  simp only [polyG, MvPolynomial.coeff_sum] at hne
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial] at hb
  have hmeq : Finsupp.single (⟨0, a⟩ : Coord nV') 6 +
      Finsupp.single (⟨1, b⟩ : Coord nV') 3 = m := by
    by_contra h
    exact hb (if_neg h)
  subst hmeq
  set m0 : Coord nV' →₀ ℕ :=
    Finsupp.single (⟨0, a⟩ : Coord nV') 6 + Finsupp.single (⟨1, b⟩ : Coord nV') 3
  fin_cases j
  · change (∑ k : Fin 2, m0 ⟨0, k⟩) = 6
    rw [Finset.sum_eq_single a]
    · simp only [m0, Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (coord_ne_01 a b), add_zero]
    · intro k _ hka
      simp only [m0, Finsupp.add_apply, Finsupp.single_eq_of_ne (coord2_0_ne hka),
        Finsupp.single_eq_of_ne (coord_ne_01 k b), add_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  · change (∑ k : Fin 3, m0 ⟨1, k⟩) = 3
    rw [Finset.sum_eq_single b]
    · simp only [m0, Finsupp.add_apply, Finsupp.single_eq_of_ne (coord_ne_10 a b),
        Finsupp.single_eq_same, zero_add]
    · intro k _ hkb
      simp only [m0, Finsupp.add_apply, Finsupp.single_eq_of_ne (coord_ne_10 a k),
        Finsupp.single_eq_of_ne (coord2_1_ne hkb), zero_add]
    · intro h; exact absurd (Finset.mem_univ b) h

def ptV' : Coord nV' → ℂ
  | ⟨0, 0⟩ => 1
  | ⟨0, 1⟩ => 0
  | ⟨1, 0⟩ => 1
  | ⟨1, 1⟩ => -1
  | ⟨1, 2⟩ => 0

lemma ptV'_proj : IsProjPoint nV' ptV' := by
  intro j
  fin_cases j
  · exact ⟨0, by change (1 : ℂ) ≠ 0; norm_num⟩
  · exact ⟨0, by change (1 : ℂ) ≠ 0; norm_num⟩

lemma ptV'_zeros : ∀ l : Fin 1, MvPolynomial.eval ptV' (polysV' l) = 0 := by
  intro l
  fin_cases l
  simp [polysV', polyG, Fin.sum_univ_two, Fin.sum_univ_three, gCoeff, ptV']
  norm_num

lemma eval_pderiv_G_s (p : Coord nV' → ℂ) (a₀ : Fin 2) :
    MvPolynomial.eval p (MvPolynomial.pderiv (⟨0, a₀⟩ : Coord nV') polyG) =
      6 * p ⟨0, a₀⟩ ^ 5 * ∑ b : Fin 3, gCoeff a₀ b * p ⟨1, b⟩ ^ 3 := by
  simp only [polyG, map_sum]
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    have hne : (⟨1, b⟩ : Coord nV') ≠ ⟨0, a₀⟩ := coord_ne_10 a₀ b
    simp [Derivation.leibniz_pow, Pi.single_eq_of_ne hne]
    ring
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    have hne1 : (⟨0, a⟩ : Coord nV') ≠ ⟨0, a₀⟩ := coord2_0_ne ha
    have hne2 : (⟨1, b⟩ : Coord nV') ≠ ⟨0, a₀⟩ := coord_ne_10 a₀ b
    simp [Derivation.leibniz_pow, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
  · intro h; exact absurd (Finset.mem_univ a₀) h

lemma eval_pderiv_G_t (p : Coord nV' → ℂ) (b₀ : Fin 3) :
    MvPolynomial.eval p (MvPolynomial.pderiv (⟨1, b₀⟩ : Coord nV') polyG) =
      3 * p ⟨1, b₀⟩ ^ 2 * ∑ a : Fin 2, gCoeff a b₀ * p ⟨0, a⟩ ^ 6 := by
  simp only [polyG, map_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single b₀]
  · have hne : (⟨0, a⟩ : Coord nV') ≠ ⟨1, b₀⟩ := coord_ne_01 a b₀
    simp [Derivation.leibniz_pow, Pi.single_eq_of_ne hne]
    ring
  · intro b _ hb
    have hne1 : (⟨0, a⟩ : Coord nV') ≠ ⟨1, b₀⟩ := coord_ne_01 a b₀
    have hne2 : (⟨1, b⟩ : Coord nV') ≠ ⟨1, b₀⟩ := coord2_1_ne hb
    simp [Derivation.leibniz_pow, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
  · intro h; exact absurd (Finset.mem_univ b₀) h

lemma smoothV' :
    ∀ p : Coord nV' → ℂ, IsProjPoint nV' p →
      (∀ l : Fin 1, MvPolynomial.eval p (polysV' l) = 0) →
      ∀ v : Fin 1 → ℂ,
        (∀ idx : Coord nV',
          (∑ l : Fin 1, v l * MvPolynomial.eval p (MvPolynomial.pderiv idx (polysV' l))) = 0) →
        ∀ l : Fin 1, v l = 0 := by
  intro p hproj _ v hjac l
  fin_cases l
  by_contra hv0
  have hd : ∀ idx : Coord nV', MvPolynomial.eval p (MvPolynomial.pderiv idx polyG) = 0 := by
    intro idx
    have h := hjac idx
    simp [polysV'] at h
    exact h.resolve_left hv0
  set s0 : ℂ := p ⟨0, 0⟩
  set s1 : ℂ := p ⟨0, 1⟩
  set t0 : ℂ := p ⟨1, 0⟩
  set t1 : ℂ := p ⟨1, 1⟩
  set t2 : ℂ := p ⟨1, 2⟩
  have hs0 : 6 * s0 ^ 5 * (t0 ^ 3 + t1 ^ 3 + t2 ^ 3) = 0 := by
    have h := eval_pderiv_G_s p 0
    rw [hd] at h
    simp only [Fin.sum_univ_three, gCoeff] at h
    change 0 = 6 * s0 ^ 5 * (1 * t0 ^ 3 + 1 * t1 ^ 3 + 1 * t2 ^ 3) at h
    linear_combination -h
  have hs1 : 6 * s1 ^ 5 * (t0 ^ 3 + 2 * t1 ^ 3 + 4 * t2 ^ 3) = 0 := by
    have h := eval_pderiv_G_s p 1
    rw [hd] at h
    simp only [Fin.sum_univ_three, gCoeff] at h
    change 0 = 6 * s1 ^ 5 * (1 * t0 ^ 3 + 2 * t1 ^ 3 + 4 * t2 ^ 3) at h
    linear_combination -h
  have ht0 : 3 * t0 ^ 2 * (s0 ^ 6 + s1 ^ 6) = 0 := by
    have h := eval_pderiv_G_t p 0
    rw [hd] at h
    simp only [Fin.sum_univ_two, gCoeff] at h
    change 0 = 3 * t0 ^ 2 * (1 * s0 ^ 6 + 1 * s1 ^ 6) at h
    linear_combination -h
  have ht1 : 3 * t1 ^ 2 * (s0 ^ 6 + 2 * s1 ^ 6) = 0 := by
    have h := eval_pderiv_G_t p 1
    rw [hd] at h
    simp only [Fin.sum_univ_two, gCoeff] at h
    change 0 = 3 * t1 ^ 2 * (1 * s0 ^ 6 + 2 * s1 ^ 6) at h
    linear_combination -h
  have ht2 : 3 * t2 ^ 2 * (s0 ^ 6 + 4 * s1 ^ 6) = 0 := by
    have h := eval_pderiv_G_t p 2
    rw [hd] at h
    simp only [Fin.sum_univ_two, gCoeff] at h
    change 0 = 3 * t2 ^ 2 * (1 * s0 ^ 6 + 4 * s1 ^ 6) at h
    linear_combination -h
  have hs_ne : s0 ≠ 0 ∨ s1 ≠ 0 := by
    obtain ⟨k, hk⟩ := hproj 0
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr hk
  have ht_ne : t0 ≠ 0 ∨ t1 ≠ 0 ∨ t2 ≠ 0 := by
    obtain ⟨k, hk⟩ := hproj 1
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
  have hpair01 : ¬ (s0 ^ 6 + s1 ^ 6 = 0 ∧ s0 ^ 6 + 2 * s1 ^ 6 = 0) := by
    rintro ⟨h1, h2⟩
    have hs10 : s1 = 0 := eq_zero_of_pow_eq_zero (by linear_combination h2 - h1 : s1 ^ 6 = 0)
    have hs00 : s0 = 0 :=
      eq_zero_of_pow_eq_zero (by rw [hs10] at h1; linear_combination h1 : s0 ^ 6 = 0)
    rcases hs_ne with h | h <;> contradiction
  have hpair02 : ¬ (s0 ^ 6 + s1 ^ 6 = 0 ∧ s0 ^ 6 + 4 * s1 ^ 6 = 0) := by
    rintro ⟨h1, h2⟩
    have hs10 : s1 = 0 :=
      eq_zero_of_pow_eq_zero (by linear_combination (h2 - h1) / 3 : s1 ^ 6 = 0)
    have hs00 : s0 = 0 :=
      eq_zero_of_pow_eq_zero (by rw [hs10] at h1; linear_combination h1 : s0 ^ 6 = 0)
    rcases hs_ne with h | h <;> contradiction
  have hpair12 : ¬ (s0 ^ 6 + 2 * s1 ^ 6 = 0 ∧ s0 ^ 6 + 4 * s1 ^ 6 = 0) := by
    rintro ⟨h1, h2⟩
    have hs10 : s1 = 0 :=
      eq_zero_of_pow_eq_zero (by linear_combination (h2 - h1) / 2 : s1 ^ 6 = 0)
    have hs00 : s0 = 0 :=
      eq_zero_of_pow_eq_zero (by rw [hs10] at h1; linear_combination h1 : s0 ^ 6 = 0)
    rcases hs_ne with h | h <;> contradiction
  rcases ht_ne with h0 | h1 | h2
  · have hz0 : s0 ^ 6 + s1 ^ 6 = 0 :=
      (mul_eq_zero.mp ht0).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 h0))
    have ht10 : t1 = 0 := by
      have hne : s0 ^ 6 + 2 * s1 ^ 6 ≠ 0 := fun h => hpair01 ⟨hz0, h⟩
      exact eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp ((mul_eq_zero.mp ht1).resolve_right hne)).resolve_left (by norm_num))
    have ht20 : t2 = 0 := by
      have hne : s0 ^ 6 + 4 * s1 ^ 6 ≠ 0 := fun h => hpair02 ⟨hz0, h⟩
      exact eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp ((mul_eq_zero.mp ht2).resolve_right hne)).resolve_left (by norm_num))
    rw [ht10, ht20] at hs0 hs1
    have hs00 : s0 = 0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp ((mul_eq_zero.mp hs0).resolve_right
        (by simpa using pow_ne_zero 3 h0))).resolve_left (by norm_num))
    have hs10 : s1 = 0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp ((mul_eq_zero.mp hs1).resolve_right
        (by simpa using pow_ne_zero 3 h0))).resolve_left (by norm_num))
    rcases hs_ne with h | h <;> contradiction
  · have hz1 : s0 ^ 6 + 2 * s1 ^ 6 = 0 :=
      (mul_eq_zero.mp ht1).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1))
    have ht00 : t0 = 0 := by
      have hne : s0 ^ 6 + s1 ^ 6 ≠ 0 := fun h => hpair01 ⟨h, hz1⟩
      exact eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp ((mul_eq_zero.mp ht0).resolve_right hne)).resolve_left (by norm_num))
    have ht20 : t2 = 0 := by
      have hne : s0 ^ 6 + 4 * s1 ^ 6 ≠ 0 := fun h => hpair12 ⟨hz1, h⟩
      exact eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp ((mul_eq_zero.mp ht2).resolve_right hne)).resolve_left (by norm_num))
    rw [ht00, ht20] at hs0 hs1
    have hne1 : (0 : ℂ) ^ 3 + t1 ^ 3 + (0 : ℂ) ^ 3 ≠ 0 := by
      simpa using pow_ne_zero 3 h1
    have hne2 : (0 : ℂ) ^ 3 + 2 * t1 ^ 3 + 4 * (0 : ℂ) ^ 3 ≠ 0 := by
      have h2ne : (2 : ℂ) * t1 ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 h1)
      simpa using h2ne
    have hs00 : s0 = 0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp ((mul_eq_zero.mp hs0).resolve_right hne1)).resolve_left (by norm_num))
    have hs10 : s1 = 0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp ((mul_eq_zero.mp hs1).resolve_right hne2)).resolve_left (by norm_num))
    rcases hs_ne with h | h <;> contradiction
  · have hz2 : s0 ^ 6 + 4 * s1 ^ 6 = 0 :=
      (mul_eq_zero.mp ht2).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 h2))
    have ht00 : t0 = 0 := by
      have hne : s0 ^ 6 + s1 ^ 6 ≠ 0 := fun h => hpair02 ⟨h, hz2⟩
      exact eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp ((mul_eq_zero.mp ht0).resolve_right hne)).resolve_left (by norm_num))
    have ht10 : t1 = 0 := by
      have hne : s0 ^ 6 + 2 * s1 ^ 6 ≠ 0 := fun h => hpair12 ⟨h, hz2⟩
      exact eq_zero_of_pow_eq_zero
        ((mul_eq_zero.mp ((mul_eq_zero.mp ht1).resolve_right hne)).resolve_left (by norm_num))
    rw [ht00, ht10] at hs0 hs1
    have hne1 : (0 : ℂ) ^ 3 + (0 : ℂ) ^ 3 + t2 ^ 3 ≠ 0 := by
      simpa using pow_ne_zero 3 h2
    have hne2 : (0 : ℂ) ^ 3 + 2 * (0 : ℂ) ^ 3 + 4 * t2 ^ 3 ≠ 0 := by
      have h4ne : (4 : ℂ) * t2 ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 h2)
      simpa using h4ne
    have hs00 : s0 = 0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp ((mul_eq_zero.mp hs0).resolve_right hne1)).resolve_left (by norm_num))
    have hs10 : s1 = 0 := eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp ((mul_eq_zero.mp hs1).resolve_right hne2)).resolve_left (by norm_num))
    rcases hs_ne with h | h <;> contradiction

lemma ciV'_hr : 0 < (2 : ℕ) := by norm_num
lemma ciV'_hn : ∀ j : Fin 2, 0 < nV' j := fun j => by fin_cases j <;> simp [nV']
lemma ciV'_hc : 1 ≤ ∑ j : Fin 2, nV' j := by simp [nV', Fin.sum_univ_two]
lemma ciV'_hdim_pos : 1 ≤ (∑ j : Fin 2, nV' j) - 1 := by simp [nV', Fin.sum_univ_two]
lemma ciV'_hd : ∀ (l : Fin 1) (j : Fin 2), 0 < dV' l j :=
  fun l j => by fin_cases l; fin_cases j <;> simp [dV']

noncomputable def ciV' : SmoothProjCI where
  r := 2
  hr := ciV'_hr
  n := nV'
  hn := ciV'_hn
  c := 1
  hc := ciV'_hc
  hdim_pos := ciV'_hdim_pos
  d := dV'
  hd := ciV'_hd
  polys := polysV'
  hpoly := hpolyV'
  nonempty := ⟨ptV', ptV'_proj, ptV'_zeros⟩
  smooth := smoothV'

lemma embV'_hm : ∀ j : Fin ciV'.r, 0 < (![1, 1] : Fin 2 → ℕ) j :=
  fun j => by fin_cases j <;> decide
lemma embV'_hdim : ciV'.dim ≤ 5 := by
  change (∑ j : Fin 2, nV' j) - 1 ≤ 5
  decide
lemma embV'_hembed :
    (∏ j : Fin ciV'.r, (ciV'.n j + (![1, 1] : Fin 2 → ℕ) j).choose ((![1, 1] : Fin 2 → ℕ) j)) ≤
      5 + 1 := by
  change (∏ j : Fin 2, (nV' j + (![1, 1] : Fin 2 → ℕ) j).choose ((![1, 1] : Fin 2 → ℕ) j)) ≤ 6
  decide

noncomputable def embV' : EmbeddedSmoothCI 5 where
  ci := ciV'
  m := ![1, 1]
  hm := embV'_hm
  hdim := embV'_hdim
  hembed := embV'_hembed

/-! ### Part 3: Fast exact Chow-ring computations on `ℙ⁵` and `ℙ¹ × ℙ²` -/

lemma list_finRange_1 : List.finRange 1 = [0] := rfl
lemma list_finRange_2 : List.finRange 2 = [0, 1] := rfl
lemma list_finRange_3 : List.finRange 3 = [0, 1, 2] := rfl

def toC1 (f : Fin 6 → ℤ) : ChowProd nV := fun e => f (e 0)

def mul1 (f g : Fin 6 → ℤ) : Fin 6 → ℤ :=
  fun i => ∑ j : Fin 6, ∑ k : Fin 6,
    if (j : ℕ) + (k : ℕ) = (i : ℕ) then f j * g k else 0

lemma chowZero_eq_toC1 : (chowZero : ChowProd nV) = toC1 ![0, 0, 0, 0, 0, 0] := by
  funext e; dsimp [chowZero, toC1]; generalize e 0 = x; fin_cases x <;> rfl

lemma chowOne_eq_toC1 : (chowOne : ChowProd nV) = toC1 ![1, 0, 0, 0, 0, 0] := by
  funext e; dsimp [chowOne, toC1]
  have h : (∀ j : Fin 1, (e j : ℕ) = 0) ↔ (e 0 : ℕ) = 0 :=
    ⟨fun h => h 0, fun h j => by fin_cases j; exact h⟩
  simp only [h]
  generalize e 0 = x; fin_cases x <;> rfl

lemma chowGen_eq_toC1 : (chowGen (n := nV) 0) = toC1 ![0, 1, 0, 0, 0, 0] := by
  funext e; dsimp [chowGen, toC1]
  have h : (∀ i : Fin 1, (e i : ℕ) = if i = 0 then 1 else 0) ↔ (e 0 : ℕ) = 1 :=
    ⟨fun h => by simpa using h 0, fun h i => by fin_cases i; simpa using h⟩
  simp only [h]
  generalize e 0 = x; fin_cases x <;> rfl

lemma chowAdd_toC1 (f g : Fin 6 → ℤ) :
    chowAdd (toC1 f) (toC1 g) = toC1 (fun i => f i + g i) := rfl

lemma chowSub_toC1 (f g : Fin 6 → ℤ) :
    chowSub (toC1 f) (toC1 g) = toC1 (fun i => f i - g i) := rfl

lemma equivMultiIdx1_left (e : MultiIdx nV) : (fun _ => e 0) = e := by
  funext j; fin_cases j; rfl

def equivMultiIdx1 : MultiIdx nV ≃ Fin 6 where
  toFun e := e 0
  invFun x := fun _ => x
  left_inv := equivMultiIdx1_left
  right_inv _ := rfl

lemma chowMul_toC1 (f g : Fin 6 → ℤ) :
    chowMul (toC1 f) (toC1 g) = toC1 (mul1 f g) := by
  funext e
  dsimp [chowMul, toC1, mul1]
  rw [Fintype.sum_equiv equivMultiIdx1]
  intro e₁
  rw [Fintype.sum_equiv equivMultiIdx1]
  intro e₂
  have h : (∀ j : Fin 1, (e₁ j : ℕ) + (e₂ j : ℕ) = (e j : ℕ)) ↔
      ((e₁ 0 : ℕ) + (e₂ 0 : ℕ) = (e 0 : ℕ)) :=
    ⟨fun h => h 0, fun h j => by fin_cases j; exact h⟩
  change (if ∀ j : Fin 1, (e₁ j : ℕ) + (e₂ j : ℕ) = (e j : ℕ) then f (e₁ 0) * g (e₂ 0) else 0) =
    (if (e₁ 0 : ℕ) + (e₂ 0 : ℕ) = (e 0 : ℕ) then f (e₁ 0) * g (e₂ 0) else 0)
  simp only [h]

lemma chowDegPart_toC1 (k : ℕ) (f : Fin 6 → ℤ) :
    chowDegPart k (toC1 f) = toC1 (fun i => if (i : ℕ) = k then f i else 0) := by
  funext e; simp [chowDegPart, toC1]

lemma chowIntegral_toC1 (f : Fin 6 → ℤ) : chowIntegral (toC1 f) = f 5 := rfl

lemma toC1_ext (f g : Fin 6 → ℤ) (h : ∀ i : Fin 6, f i = g i) : toC1 f = toC1 g := by
  funext e; exact h (e 0)

lemma divisorClass_dV0 : divisorClass (n := nV) (dV 0) = toC1 ![0, 2, 0, 0, 0, 0] := by
  funext e
  have h := congrFun chowGen_eq_toC1 e
  simp only [divisorClass, Fin.sum_univ_one, dV, Matrix.cons_val_zero, h, toC1]
  generalize e 0 = x; fin_cases x <;> decide

lemma divisorClass_dV1 : divisorClass (n := nV) (dV 1) = toC1 ![0, 2, 0, 0, 0, 0] := by
  funext e
  have h := congrFun chowGen_eq_toC1 e
  simp only [divisorClass, Fin.sum_univ_one, dV, Matrix.cons_val_one, Matrix.cons_val_zero, h, toC1]
  generalize e 0 = x; fin_cases x <;> decide

lemma divisorClass_dV2 : divisorClass (n := nV) (dV 2) = toC1 ![0, 3, 0, 0, 0, 0] := by
  funext e
  have h := congrFun chowGen_eq_toC1 e
  simp only [divisorClass, Fin.sum_univ_one, dV, Matrix.cons_val_two, h, toC1]
  generalize e 0 = x; fin_cases x <;> decide

lemma divisorClass_mV : divisorClass (n := nV) embV.m = toC1 ![0, 1, 0, 0, 0, 0] := by
  funext e
  have h := congrFun chowGen_eq_toC1 e
  simp only [divisorClass, Fin.sum_univ_one, embV, h, toC1]
  generalize e 0 = x; fin_cases x <;> decide

lemma sum_nV : (∑ j : Fin 1, nV j) = 5 := by decide

lemma fundClass_ciV : fundClass ciV = toC1 ![0, 0, 0, 12, 0, 0] := by
  change chowProdList ((List.finRange 3).map fun l => divisorClass (n := nV) (dV l)) = _
  rw [list_finRange_3]
  simp only [List.map_cons, List.map_nil, chowProdList, divisorClass_dV0, divisorClass_dV1,
    divisorClass_dV2, chowOne_eq_toC1, chowMul_toC1]
  apply toC1_ext; intro i; fin_cases i <;> decide

lemma totalChernAmbient_nV : totalChernAmbient nV = toC1 ![1, 6, 15, 20, 15, 6] := by
  have hn0 : nV 0 = 5 := rfl
  rw [totalChernAmbient, list_finRange_1]
  simp only [List.map_cons, List.map_nil, chowProdList, hn0, chowPow, chowOne_eq_toC1,
    chowGen_eq_toC1, chowAdd_toC1, chowMul_toC1]
  apply toC1_ext; intro i; fin_cases i <;> decide

lemma chowInv_1_2h :
    chowInv (chowAdd (chowOne : ChowProd nV) (divisorClass (dV 0))) =
      toC1 ![1, -2, 4, -8, 16, -32] := by
  rw [chowInv, sum_nV]
  simp only [chowSumRange, chowPow, divisorClass_dV0, chowOne_eq_toC1, chowZero_eq_toC1,
    chowAdd_toC1, chowSub_toC1, chowMul_toC1]
  apply toC1_ext; intro i; fin_cases i <;> decide

lemma chowInv_1_3h :
    chowInv (chowAdd (chowOne : ChowProd nV) (divisorClass (dV 2))) =
      toC1 ![1, -3, 9, -27, 81, -243] := by
  rw [chowInv, sum_nV]
  simp only [chowSumRange, chowPow, divisorClass_dV2, chowOne_eq_toC1, chowZero_eq_toC1,
    chowAdd_toC1, chowSub_toC1, chowMul_toC1]
  apply toC1_ext; intro i; fin_cases i <;> decide

lemma totalChernAdj_ciV :
    totalChernAdj ciV = toC1 ![1, -1, 6, -18, 57, -177] := by
  have h1 : divisorClass (n := nV) (dV 1) = divisorClass (n := nV) (dV 0) := by
    rw [divisorClass_dV1, divisorClass_dV0]
  change chowMul (totalChernAmbient nV)
      (chowProdList ((List.finRange 3).map fun l =>
        chowInv (chowAdd (chowOne : ChowProd nV) (divisorClass (n := nV) (dV l))))) = _
  rw [list_finRange_3]
  simp only [List.map_cons, List.map_nil, chowProdList, totalChernAmbient_nV, h1, chowInv_1_2h,
    chowInv_1_3h]
  simp only [chowOne_eq_toC1, chowMul_toC1]
  apply toC1_ext; intro i; fin_cases i <;> decide

lemma ciV_dim : ciV.dim = 2 := by
  change (∑ j : Fin 1, nV j) - 3 = 2
  decide

lemma chernClass_ciV_0 : chernClass ciV 0 = toC1 ![1, 0, 0, 0, 0, 0] := by
  rw [chernClass, ciV_dim, if_pos (by decide), totalChernAdj_ciV]
  change chowDegPart 0 (toC1 ![1, -1, 6, -18, 57, -177]) = _
  rw [chowDegPart_toC1]
  apply toC1_ext; intro i; fin_cases i <;> decide

lemma chernClass_ciV_1 : chernClass ciV 1 = toC1 ![0, -1, 0, 0, 0, 0] := by
  rw [chernClass, ciV_dim, if_pos (by decide), totalChernAdj_ciV]
  change chowDegPart 1 (toC1 ![1, -1, 6, -18, 57, -177]) = _
  rw [chowDegPart_toC1]
  apply toC1_ext; intro i; fin_cases i <;> decide

lemma chernClass_ciV_2 : chernClass ciV 2 = toC1 ![0, 0, 6, 0, 0, 0] := by
  rw [chernClass, ciV_dim, if_pos (by decide), totalChernAdj_ciV]
  change chowDegPart 2 (toC1 ![1, -1, 6, -18, 57, -177]) = _
  rw [chowDegPart_toC1]
  apply toC1_ext; intro i; fin_cases i <;> decide

lemma totalChernTrunc_ciV : totalChernTrunc ciV = toC1 ![1, -1, 6, 0, 0, 0] := by
  rw [totalChernTrunc, ciV_dim]
  change chowSumRange (chernClass ciV) 3 = _
  simp only [chowSumRange, chernClass_ciV_0, chernClass_ciV_1, chernClass_ciV_2]
  change chowAdd (chowAdd (chowAdd (chowZero : ChowProd nV) _) _) _ = _
  simp only [chowZero_eq_toC1, chowAdd_toC1]
  apply toC1_ext; intro i; fin_cases i <;> decide

lemma chowInv_trunc_ciV :
    chowInv (toC1 ![1, -1, 6, 0, 0, 0]) = toC1 ![1, 1, -5, -11, 19, 85] := by
  rw [chowInv, sum_nV]
  simp only [chowSumRange, chowPow, chowZero_eq_toC1, chowOne_eq_toC1, chowAdd_toC1,
    chowSub_toC1, chowMul_toC1]
  apply toC1_ext; intro i; fin_cases i <;> decide

lemma totalChernInv_ciV : totalChernInv ciV = toC1 ![1, 1, -5, 0, 0, 0] := by
  rw [totalChernInv, ciV_dim, totalChernTrunc_ciV]
  change chowSumRange (fun k => chowDegPart k (chowInv (toC1 ![1, -1, 6, 0, 0, 0]))) 3 = _
  rw [chowInv_trunc_ciV]
  simp only [chowSumRange, chowZero_eq_toC1, chowDegPart_toC1, chowAdd_toC1]
  apply toC1_ext; intro i; fin_cases i <;> decide

/-! Now the `ℙ¹ × ℙ²` side (`nV' = ![1, 2]`): -/

def toC2 (f : Fin 2 → Fin 3 → ℤ) : ChowProd nV' := fun e => f (e 0) (e 1)

def mul2 (f g : Fin 2 → Fin 3 → ℤ) : Fin 2 → Fin 3 → ℤ :=
  fun i j => ∑ i₁ : Fin 2, ∑ j₁ : Fin 3, ∑ i₂ : Fin 2, ∑ j₂ : Fin 3,
    if (i₁ : ℕ) + (i₂ : ℕ) = (i : ℕ) ∧ (j₁ : ℕ) + (j₂ : ℕ) = (j : ℕ)
    then f i₁ j₁ * g i₂ j₂ else 0

lemma chowZero_eq_toC2 :
    (chowZero : ChowProd nV') = toC2 ![![0, 0, 0], ![0, 0, 0]] := by
  funext e; dsimp [chowZero, toC2]
  generalize e 0 = x; generalize e 1 = y; fin_cases x <;> fin_cases y <;> rfl

lemma chowOne_eq_toC2 :
    (chowOne : ChowProd nV') = toC2 ![![1, 0, 0], ![0, 0, 0]] := by
  funext e; dsimp [chowOne, toC2]
  have h : (∀ j : Fin 2, (e j : ℕ) = 0) ↔ ((e 0 : ℕ) = 0 ∧ (e 1 : ℕ) = 0) :=
    ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ j => by fin_cases j <;> assumption⟩
  simp only [h]
  generalize e 0 = x; generalize e 1 = y; fin_cases x <;> fin_cases y <;> rfl

lemma chowGen0_eq_toC2 :
    (chowGen (n := nV') 0) = toC2 ![![0, 0, 0], ![1, 0, 0]] := by
  funext e; dsimp [chowGen, toC2]
  have h : (∀ i : Fin 2, (e i : ℕ) = if i = 0 then 1 else 0) ↔
      ((e 0 : ℕ) = 1 ∧ (e 1 : ℕ) = 0) := by
    constructor
    · intro h
      exact ⟨by simpa using h 0, by simpa using h 1⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · exact h0
      · exact h1
  simp only [h]
  generalize e 0 = x; generalize e 1 = y; fin_cases x <;> fin_cases y <;> rfl

lemma chowGen1_eq_toC2 :
    (chowGen (n := nV') 1) = toC2 ![![0, 1, 0], ![0, 0, 0]] := by
  funext e; dsimp [chowGen, toC2]
  have h : (∀ i : Fin 2, (e i : ℕ) = if i = 1 then 1 else 0) ↔
      ((e 0 : ℕ) = 0 ∧ (e 1 : ℕ) = 1) := by
    constructor
    · intro h
      exact ⟨by simpa using h 0, by simpa using h 1⟩
    · rintro ⟨h0, h1⟩ i
      fin_cases i
      · exact h0
      · exact h1
  simp only [h]
  generalize e 0 = x; generalize e 1 = y; fin_cases x <;> fin_cases y <;> rfl

lemma chowAdd_toC2 (f g : Fin 2 → Fin 3 → ℤ) :
    chowAdd (toC2 f) (toC2 g) = toC2 (fun i j => f i j + g i j) := rfl

lemma chowSub_toC2 (f g : Fin 2 → Fin 3 → ℤ) :
    chowSub (toC2 f) (toC2 g) = toC2 (fun i j => f i j - g i j) := rfl

def invMultiIdx2 (p : Fin 2 × Fin 3) : MultiIdx nV' := fun j =>
  match j with
  | ⟨0, _⟩ => p.1
  | ⟨1, _⟩ => p.2

lemma equivMultiIdx2_left (e : MultiIdx nV') : invMultiIdx2 (e 0, e 1) = e := by
  funext j; fin_cases j <;> rfl

lemma equivMultiIdx2_right (p : Fin 2 × Fin 3) :
    (invMultiIdx2 p 0, invMultiIdx2 p 1) = p := by
  cases p; rfl

def equivMultiIdx2 : MultiIdx nV' ≃ Fin 2 × Fin 3 where
  toFun e := (e 0, e 1)
  invFun := invMultiIdx2
  left_inv := equivMultiIdx2_left
  right_inv := equivMultiIdx2_right

lemma chowMul_toC2 (f g : Fin 2 → Fin 3 → ℤ) :
    chowMul (toC2 f) (toC2 g) = toC2 (mul2 f g) := by
  funext e
  dsimp [chowMul, toC2, mul2]
  have hsum : ∀ F : Fin 2 → Fin 3 → ℤ,
      (∑ p : Fin 2 × Fin 3, F p.1 p.2) = ∑ i : Fin 2, ∑ j : Fin 3, F i j :=
    fun F => Fintype.sum_prod_type (fun p : Fin 2 × Fin 3 => F p.1 p.2)
  rw [← hsum]
  rw [Fintype.sum_equiv equivMultiIdx2]
  intro e₁
  rw [← hsum]
  rw [Fintype.sum_equiv equivMultiIdx2]
  intro e₂
  have h : (∀ j : Fin 2, (e₁ j : ℕ) + (e₂ j : ℕ) = (e j : ℕ)) ↔
      (((e₁ 0 : ℕ) + (e₂ 0 : ℕ) = (e 0 : ℕ)) ∧ ((e₁ 1 : ℕ) + (e₂ 1 : ℕ) = (e 1 : ℕ))) :=
    ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ j => by fin_cases j <;> assumption⟩
  change (if ∀ j : Fin 2, (e₁ j : ℕ) + (e₂ j : ℕ) = (e j : ℕ)
      then f (e₁ 0) (e₁ 1) * g (e₂ 0) (e₂ 1) else 0) =
    (if (e₁ 0 : ℕ) + (e₂ 0 : ℕ) = (e 0 : ℕ) ∧ (e₁ 1 : ℕ) + (e₂ 1 : ℕ) = (e 1 : ℕ)
      then f (e₁ 0) (e₁ 1) * g (e₂ 0) (e₂ 1) else 0)
  simp only [h]

lemma chowDegPart_toC2 (k : ℕ) (f : Fin 2 → Fin 3 → ℤ) :
    chowDegPart k (toC2 f) =
      toC2 (fun i j => if (i : ℕ) + (j : ℕ) = k then f i j else 0) := by
  funext e; simp [chowDegPart, toC2, Fin.sum_univ_two]

lemma chowIntegral_toC2 (f : Fin 2 → Fin 3 → ℤ) : chowIntegral (toC2 f) = f 1 2 := rfl

lemma toC2_ext (f g : Fin 2 → Fin 3 → ℤ) (h : ∀ i j, f i j = g i j) :
    toC2 f = toC2 g := by
  funext e; exact h (e 0) (e 1)

lemma divisorClass_dV'0 :
    divisorClass (n := nV') (dV' 0) = toC2 ![![0, 3, 0], ![6, 0, 0]] := by
  funext e
  have h0 := congrFun chowGen0_eq_toC2 e
  have h1 := congrFun chowGen1_eq_toC2 e
  simp only [divisorClass, Fin.sum_univ_two, dV', Matrix.cons_val_zero, Matrix.cons_val_one,
    h0, h1, toC2]
  generalize e 0 = x; generalize e 1 = y; fin_cases x <;> fin_cases y <;> decide

lemma divisorClass_mV' :
    divisorClass (n := nV') embV'.m = toC2 ![![0, 1, 0], ![1, 0, 0]] := by
  funext e
  have h0 := congrFun chowGen0_eq_toC2 e
  have h1 := congrFun chowGen1_eq_toC2 e
  simp only [divisorClass, Fin.sum_univ_two, embV', Matrix.cons_val_zero, Matrix.cons_val_one,
    h0, h1, toC2]
  generalize e 0 = x; generalize e 1 = y; fin_cases x <;> fin_cases y <;> decide

lemma sum_nV' : (∑ j : Fin 2, nV' j) = 3 := by decide

lemma fundClass_ciV' : fundClass ciV' = toC2 ![![0, 3, 0], ![6, 0, 0]] := by
  change chowProdList ((List.finRange 1).map fun l => divisorClass (n := nV') (dV' l)) = _
  rw [list_finRange_1]
  simp only [List.map_cons, List.map_nil, chowProdList, divisorClass_dV'0, chowOne_eq_toC2,
    chowMul_toC2]
  apply toC2_ext; intro i j; fin_cases i <;> fin_cases j <;> decide

lemma totalChernAmbient_nV' :
    totalChernAmbient nV' = toC2 ![![1, 3, 3], ![2, 6, 6]] := by
  have hn0 : nV' 0 = 1 := rfl
  have hn1 : nV' 1 = 2 := rfl
  rw [totalChernAmbient, list_finRange_2]
  simp only [List.map_cons, List.map_nil, chowProdList, hn0, hn1, chowPow, chowOne_eq_toC2,
    chowGen0_eq_toC2, chowGen1_eq_toC2, chowAdd_toC2, chowMul_toC2]
  apply toC2_ext; intro i j; fin_cases i <;> fin_cases j <;> decide

lemma chowInv_dV'0 :
    chowInv (chowAdd (chowOne : ChowProd nV') (divisorClass (dV' 0))) =
      toC2 ![![1, -3, 9], ![-6, 36, -162]] := by
  rw [chowInv, sum_nV']
  simp only [chowSumRange, chowPow, divisorClass_dV'0, chowOne_eq_toC2, chowZero_eq_toC2,
    chowAdd_toC2, chowSub_toC2, chowMul_toC2]
  apply toC2_ext; intro i j; fin_cases i <;> fin_cases j <;> decide

lemma totalChernAdj_ciV' :
    totalChernAdj ciV' = toC2 ![![1, 0, 3], ![-4, 18, -66]] := by
  change chowMul (totalChernAmbient nV')
      (chowProdList ((List.finRange 1).map fun l =>
        chowInv (chowAdd (chowOne : ChowProd nV') (divisorClass (n := nV') (dV' l))))) = _
  rw [list_finRange_1]
  simp only [List.map_cons, List.map_nil, chowProdList, totalChernAmbient_nV', chowInv_dV'0]
  simp only [chowOne_eq_toC2, chowMul_toC2]
  apply toC2_ext; intro i j; fin_cases i <;> fin_cases j <;> decide

lemma ciV'_dim : ciV'.dim = 2 := by
  change (∑ j : Fin 2, nV' j) - 1 = 2
  decide

lemma chernClass_ciV'_0 : chernClass ciV' 0 = toC2 ![![1, 0, 0], ![0, 0, 0]] := by
  rw [chernClass, ciV'_dim, if_pos (by decide), totalChernAdj_ciV']
  change chowDegPart 0 (toC2 ![![1, 0, 3], ![-4, 18, -66]]) = _
  rw [chowDegPart_toC2]
  apply toC2_ext; intro i j; fin_cases i <;> fin_cases j <;> decide

lemma chernClass_ciV'_1 : chernClass ciV' 1 = toC2 ![![0, 0, 0], ![-4, 0, 0]] := by
  rw [chernClass, ciV'_dim, if_pos (by decide), totalChernAdj_ciV']
  change chowDegPart 1 (toC2 ![![1, 0, 3], ![-4, 18, -66]]) = _
  rw [chowDegPart_toC2]
  apply toC2_ext; intro i j; fin_cases i <;> fin_cases j <;> decide

lemma chernClass_ciV'_2 : chernClass ciV' 2 = toC2 ![![0, 0, 3], ![0, 18, 0]] := by
  rw [chernClass, ciV'_dim, if_pos (by decide), totalChernAdj_ciV']
  change chowDegPart 2 (toC2 ![![1, 0, 3], ![-4, 18, -66]]) = _
  rw [chowDegPart_toC2]
  apply toC2_ext; intro i j; fin_cases i <;> fin_cases j <;> decide

lemma totalChernTrunc_ciV' :
    totalChernTrunc ciV' = toC2 ![![1, 0, 3], ![-4, 18, 0]] := by
  rw [totalChernTrunc, ciV'_dim]
  change chowSumRange (chernClass ciV') 3 = _
  simp only [chowSumRange, chernClass_ciV'_0, chernClass_ciV'_1, chernClass_ciV'_2]
  change chowAdd (chowAdd (chowAdd (chowZero : ChowProd nV') _) _) _ = _
  simp only [chowZero_eq_toC2, chowAdd_toC2]
  apply toC2_ext; intro i j; fin_cases i <;> fin_cases j <;> decide

lemma chowInv_trunc_ciV' :
    chowInv (toC2 ![![1, 0, 3], ![-4, 18, 0]]) = toC2 ![![1, 0, -3], ![4, -18, -24]] := by
  rw [chowInv, sum_nV']
  simp only [chowSumRange, chowPow, chowZero_eq_toC2, chowOne_eq_toC2, chowAdd_toC2,
    chowSub_toC2, chowMul_toC2]
  apply toC2_ext; intro i j; fin_cases i <;> fin_cases j <;> decide

lemma totalChernInv_ciV' :
    totalChernInv ciV' = toC2 ![![1, 0, -3], ![4, -18, 0]] := by
  rw [totalChernInv, ciV'_dim, totalChernTrunc_ciV']
  change chowSumRange (fun k => chowDegPart k (chowInv (toC2 ![![1, 0, 3], ![-4, 18, 0]]))) 3 = _
  rw [chowInv_trunc_ciV']
  simp only [chowSumRange, chowZero_eq_toC2, chowDegPart_toC2, chowAdd_toC2]
  apply toC2_ext; intro i j; fin_cases i <;> fin_cases j <;> decide

/-! ### Part 4: Matching pushforwards of `c_k(T_V)` and `c_k(T_{V'})`, differing on `c(T)⁻¹` -/

lemma pushforward_embV_toC1 (f : Fin 6 → ℤ) (q : Fin 6) :
    pushforwardPN embV (toC1 f) q =
      if 3 ≤ (q : ℕ) then
        chowIntegral (chowMul (chowDegPart ((q : ℕ) - 3) (toC1 f))
          (chowMul (toC1 ![0, 0, 0, 12, 0, 0])
            (chowPow (toC1 ![0, 1, 0, 0, 0, 0]) (5 - (q : ℕ)))))
      else 0 := by
  change (if 5 - ciV.dim ≤ (q : ℕ) then
      chowIntegral (chowMul (chowDegPart ((q : ℕ) - (5 - ciV.dim)) (toC1 f))
        (chowMul (fundClass ciV) (chowPow (divisorClass embV.m) (5 - (q : ℕ)))))
    else 0) = _
  rw [ciV_dim, fundClass_ciV, divisorClass_mV]

lemma pushforward_embV'_toC2 (f : Fin 2 → Fin 3 → ℤ) (q : Fin 6) :
    pushforwardPN embV' (toC2 f) q =
      if 3 ≤ (q : ℕ) then
        chowIntegral (chowMul (chowDegPart ((q : ℕ) - 3) (toC2 f))
          (chowMul (toC2 ![![0, 3, 0], ![6, 0, 0]])
            (chowPow (toC2 ![![0, 1, 0], ![1, 0, 0]]) (5 - (q : ℕ)))))
      else 0 := by
  change (if 5 - ciV'.dim ≤ (q : ℕ) then
      chowIntegral (chowMul (chowDegPart ((q : ℕ) - (5 - ciV'.dim)) (toC2 f))
        (chowMul (fundClass ciV') (chowPow (divisorClass embV'.m) (5 - (q : ℕ)))))
    else 0) = _
  rw [ciV'_dim, fundClass_ciV', divisorClass_mV']

lemma pushforward_embV_toC1_eval (f : Fin 6 → ℤ) :
    pushforwardPN embV (toC1 f) =
      ![0, 0, 0, 12 * f 0, 12 * f 1, 12 * f 2] := by
  funext q
  rw [pushforward_embV_toC1]
  fin_cases q
  · rfl
  · rfl
  · rfl
  · change chowIntegral (chowMul (chowDegPart 0 (toC1 f))
        (chowMul (toC1 ![0, 0, 0, 12, 0, 0]) (chowPow (toC1 ![0, 1, 0, 0, 0, 0]) 2))) = 12 * f 0
    simp only [chowPow, chowOne_eq_toC1, chowDegPart_toC1, chowMul_toC1, chowIntegral_toC1]
    simp [mul1, Fin.sum_univ_six]
    ring
  · change chowIntegral (chowMul (chowDegPart 1 (toC1 f))
        (chowMul (toC1 ![0, 0, 0, 12, 0, 0]) (chowPow (toC1 ![0, 1, 0, 0, 0, 0]) 1))) = 12 * f 1
    simp only [chowPow, chowOne_eq_toC1, chowDegPart_toC1, chowMul_toC1, chowIntegral_toC1]
    simp [mul1, Fin.sum_univ_six]
    ring
  · change chowIntegral (chowMul (chowDegPart 2 (toC1 f))
        (chowMul (toC1 ![0, 0, 0, 12, 0, 0]) (chowPow (toC1 ![0, 1, 0, 0, 0, 0]) 0))) = 12 * f 2
    simp only [chowPow, chowOne_eq_toC1, chowDegPart_toC1, chowMul_toC1, chowIntegral_toC1]
    simp [mul1, Fin.sum_univ_six]
    ring

lemma pushforward_embV'_toC2_eval (f : Fin 2 → Fin 3 → ℤ) :
    pushforwardPN embV' (toC2 f) =
      ![0, 0, 0, 12 * f 0 0, 3 * f 1 0 + 9 * f 0 1, 3 * f 1 1 + 6 * f 0 2] := by
  funext q
  rw [pushforward_embV'_toC2]
  fin_cases q
  · rfl
  · rfl
  · rfl
  · change chowIntegral (chowMul (chowDegPart 0 (toC2 f))
        (chowMul (toC2 ![![0, 3, 0], ![6, 0, 0]])
          (chowPow (toC2 ![![0, 1, 0], ![1, 0, 0]]) 2))) = 12 * f 0 0
    simp only [chowPow, chowOne_eq_toC2, chowDegPart_toC2, chowMul_toC2, chowIntegral_toC2]
    simp [mul2, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  · change chowIntegral (chowMul (chowDegPart 1 (toC2 f))
        (chowMul (toC2 ![![0, 3, 0], ![6, 0, 0]])
          (chowPow (toC2 ![![0, 1, 0], ![1, 0, 0]]) 1))) = 3 * f 1 0 + 9 * f 0 1
    simp only [chowPow, chowOne_eq_toC2, chowDegPart_toC2, chowMul_toC2, chowIntegral_toC2]
    simp [mul2, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  · change chowIntegral (chowMul (chowDegPart 2 (toC2 f))
        (chowMul (toC2 ![![0, 3, 0], ![6, 0, 0]])
          (chowPow (toC2 ![![0, 1, 0], ![1, 0, 0]]) 0))) = 3 * f 1 1 + 6 * f 0 2
    simp only [chowPow, chowOne_eq_toC2, chowDegPart_toC2, chowMul_toC2, chowIntegral_toC2]
    simp [mul2, Fin.sum_univ_two, Fin.sum_univ_three]
    ring

lemma pushforward_chern_eq :
    ∀ k : ℕ, pushforwardPN embV (chernClass embV.ci k) =
      pushforwardPN embV' (chernClass embV'.ci k) := by
  intro k
  match k with
  | 0 =>
    change pushforwardPN embV (chernClass ciV 0) = pushforwardPN embV' (chernClass ciV' 0)
    rw [chernClass_ciV_0, chernClass_ciV'_0, pushforward_embV_toC1_eval,
      pushforward_embV'_toC2_eval]
    decide
  | 1 =>
    change pushforwardPN embV (chernClass ciV 1) = pushforwardPN embV' (chernClass ciV' 1)
    rw [chernClass_ciV_1, chernClass_ciV'_1, pushforward_embV_toC1_eval,
      pushforward_embV'_toC2_eval]
    decide
  | 2 =>
    change pushforwardPN embV (chernClass ciV 2) = pushforwardPN embV' (chernClass ciV' 2)
    rw [chernClass_ciV_2, chernClass_ciV'_2, pushforward_embV_toC1_eval,
      pushforward_embV'_toC2_eval]
    decide
  | k + 3 =>
    have h1 : chernClass ciV (k + 3) = toC1 ![0, 0, 0, 0, 0, 0] := by
      rw [chernClass, ciV_dim, if_neg (by omega)]
      exact chowZero_eq_toC1
    have h2 : chernClass ciV' (k + 3) = toC2 ![![0, 0, 0], ![0, 0, 0]] := by
      rw [chernClass, ciV'_dim, if_neg (by omega)]
      exact chowZero_eq_toC2
    change pushforwardPN embV (chernClass ciV (k + 3)) =
      pushforwardPN embV' (chernClass ciV' (k + 3))
    rw [h1, h2, pushforward_embV_toC1_eval, pushforward_embV'_toC2_eval]
    decide

lemma pushforward_inv_V_5 : pushforwardPN embV (totalChernInv embV.ci) 5 = -60 := by
  change pushforwardPN embV (totalChernInv ciV) 5 = -60
  rw [totalChernInv_ciV, pushforward_embV_toC1_eval]
  decide

lemma pushforward_inv_V'_5 : pushforwardPN embV' (totalChernInv embV'.ci) 5 = -72 := by
  change pushforwardPN embV' (totalChernInv ciV') 5 = -72
  rw [totalChernInv_ciV', pushforward_embV'_toC2_eval]
  decide

theorem counterexample_ne :
    pushforwardPN embV (totalChernInv embV.ci) ≠
      pushforwardPN embV' (totalChernInv embV'.ci) := by
  intro h
  have h5 := congrFun h 5
  rw [pushforward_inv_V_5, pushforward_inv_V'_5] at h5
  norm_num at h5

end OMA.P_mo_259758

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259758.main) := by
  intro h
  exact OMA.P_mo_259758.counterexample_ne
    (h 5 OMA.P_mo_259758.embV OMA.P_mo_259758.embV' OMA.P_mo_259758.pushforward_chern_eq)
