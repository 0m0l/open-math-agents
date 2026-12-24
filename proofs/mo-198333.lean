import OMAStatements.S_mo_198333
open MvPolynomial
noncomputable section
namespace TG198
abbrev P := MvPolynomial (Fin 2) ℂ
def wt : Fin 2 → ℕ := ![2, 3]
def ff : Fin 2 → P := ![X 0 * X 1, X 0 ^ 3 + X 1 ^ 2]
abbrev II : Ideal P := Ideal.span (Set.range ff)

theorem wtm (m : Fin 2 →₀ ℕ) : Finsupp.weight wt m = 2 * m 0 + 3 * m 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, wt]
  ring

theorem hom0 : IsWeightedHomogeneous wt (ff 0) 5 := by
  have : (5:ℕ) = wt 0 + wt 1 := by simp [wt]
  simp only [ff, Matrix.cons_val_zero]
  rw [this]
  exact (isWeightedHomogeneous_X ℂ wt 0).mul (isWeightedHomogeneous_X ℂ wt 1)

theorem hom1 : IsWeightedHomogeneous wt (ff 1) 6 := by
  simp only [ff, Matrix.cons_val_one]
  refine IsWeightedHomogeneous.add ?_ ?_
  · have := (isWeightedHomogeneous_X ℂ wt 0).pow 3
    simpa [wt] using this
  · have := (isWeightedHomogeneous_X ℂ wt 1).pow 2
    simpa [wt] using this

def SS : Set (Fin 2 →₀ ℕ) := {m | (1 ≤ m 0 ∧ 1 ≤ m 1) ∨ 6 ≤ 2 * m 0 + 3 * m 1}
def SS6 : Set (Fin 2 →₀ ℕ) := {m | 6 ≤ 2 * m 0 + 3 * m 1}
abbrev LL : Ideal P := Ideal.span ((fun s => monomial s (1:ℂ)) '' SS)
abbrev KK : Ideal P := Ideal.span ((fun s => monomial s (1:ℂ)) '' SS6)

theorem LL_mem {p : P} (hp : p ∈ LL) : ∀ m ∈ p.support, m ∈ SS := by
  intro m hm
  obtain ⟨s, hs, hle⟩ := mem_ideal_span_monomial_image.mp hp m hm
  have h0 : s 0 ≤ m 0 := hle 0
  have h1 : s 1 ≤ m 1 := hle 1
  rcases hs with ⟨a, b⟩ | h
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (by omega)

theorem II_le_LL : II ≤ LL := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  apply mem_ideal_span_monomial_image.mpr
  intro m hm
  refine ⟨m, ?_, le_rfl⟩
  fin_cases i
  · change m ∈ support (ff 0) at hm
    have e : ff 0 = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1:ℂ) := by
      simp [ff, X, monomial_mul]
    rw [e, support_monomial] at hm
    simp at hm
    subst hm
    left; simp
  · change m ∈ support (ff 1) at hm
    have e : ff 1 = monomial (Finsupp.single 0 3) (1:ℂ) + monomial (Finsupp.single 1 2) (1:ℂ) := by
      simp [ff, X, monomial_pow]
    rw [e] at hm
    have hm2 := support_add hm
    simp only [support_monomial, one_ne_zero, if_false, Finset.mem_union] at hm2
    simp at hm2
    rcases hm2 with h | h
    · subst h; right; simp
    · subst h; right; simp

def tau (c0 c1 : ℂ) : P →ₐ[ℂ] P := aeval ![C c0 * X 0, C c1 * X 1]

theorem coeff_tau (c0 c1 : ℂ) (p : P) (m : Fin 2 →₀ ℕ) :
    coeff m (tau c0 c1 p) = c0 ^ (m 0) * c1 ^ (m 1) * coeff m p := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have : tau c0 c1 (monomial u a) = monomial u (a * c0 ^ (u 0) * c1 ^ (u 1)) := by
      rw [tau, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, monomial_eq,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
      simp [mul_pow, C_mul]
      ring
    rw [this]
    simp only [coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp
  | add p q hp hq => simp [hp, hq, mul_add]

theorem deg2 {p : P} (h : IsWeightedHomogeneous wt p 2) :
    p = C (coeff (Finsupp.single 0 1) p) * X 0 := by
  ext m
  rw [coeff_C_mul, coeff_X']
  by_cases hm : Finsupp.single 0 1 = m
  · subst hm; simp
  · rw [if_neg hm]
    by_contra hne
    have := h (show coeff m p ≠ 0 by intro h0; apply hne; simp [h0])
    rw [wtm] at this
    apply hm
    ext i; fin_cases i <;> simp <;> omega

theorem deg3 {p : P} (h : IsWeightedHomogeneous wt p 3) :
    p = C (coeff (Finsupp.single 1 1) p) * X 1 := by
  ext m
  rw [coeff_C_mul, coeff_X']
  by_cases hm : Finsupp.single 1 1 = m
  · subst hm; simp
  · rw [if_neg hm]
    by_contra hne
    have := h (show coeff m p ≠ 0 by intro h0; apply hne; simp [h0])
    rw [wtm] at this
    apply hm
    ext i; fin_cases i <;> simp <;> omega

theorem not_dvd_b0 : ¬ (X 0 : P) ∣ (X 0 ^ 3 + X 1 ^ 2) := by
  intro h
  have := map_dvd (eval (![0, 1] : Fin 2 → ℂ)) h
  simp at this

theorem not_dvd_b1 : ¬ (X 1 : P) ∣ (X 0 ^ 3 + X 1 ^ 2) := by
  intro h
  have := map_dvd (eval (![1, 0] : Fin 2 → ℂ)) h
  simp at this

theorem not_dvd_X : ¬ (X 1 : P) ∣ X 0 := by
  intro h
  have := map_dvd (eval (![1, 0] : Fin 2 → ℂ)) h
  simp at this

theorem dvd_of (h : P) (hh : (X 0 * X 1 : P) ∣ (X 0 ^ 3 + X 1 ^ 2) * h) : (X 0 * X 1 : P) ∣ h := by
  have h0 : (X 0 : P) ∣ h := by
    have : (X 0 : P) ∣ (X 0 ^ 3 + X 1 ^ 2) * h := (dvd_mul_right _ _).trans hh
    rcases (X_prime : Prime (X 0 : P)).dvd_or_dvd this with h' | h'
    · exact absurd h' not_dvd_b0
    · exact h'
  obtain ⟨h1, rfl⟩ := h0
  have : (X 1 : P) ∣ (X 0 ^ 3 + X 1 ^ 2) * (X 0 * h1) := (dvd_mul_left _ _).trans hh
  rcases (X_prime : Prime (X 1 : P)).dvd_or_dvd this with h' | h'
  · exact absurd h' not_dvd_b1
  · rcases (X_prime : Prime (X 1 : P)).dvd_or_dvd h' with h'' | h''
    · exact absurd h'' not_dvd_X
    · obtain ⟨h2, rfl⟩ := h''
      exact ⟨h2, by ring⟩

theorem smulreg : IsSMulRegular (QuotSMulTop (X 0 * X 1 : P) P) (X 0 ^ 3 + X 1 ^ 2 : P) := by
  intro u v huv
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  simp only [← Submodule.Quotient.mk_smul] at huv
  rw [Submodule.Quotient.eq] at huv ⊢
  rw [Submodule.mem_smul_pointwise_iff_exists] at huv ⊢
  obtain ⟨t, -, ht⟩ := huv
  have hd : (X 0 * X 1 : P) ∣ (X 0 ^ 3 + X 1 ^ 2) * (u - v) := ⟨t, by
    rw [smul_eq_mul] at ht; rw [mul_sub]; simpa using ht.symm⟩
  obtain ⟨y, hy⟩ := dvd_of _ hd
  exact ⟨y, trivial, by rw [smul_eq_mul]; exact hy.symm⟩

theorem regII : RingTheory.Sequence.IsRegular P (List.ofFn ff) := by
  have hl : List.ofFn ff = [X 0 * X 1, X 0 ^ 3 + X 1 ^ 2] := by
    simp [List.ofFn_succ, ff]
  rw [hl, RingTheory.Sequence.isRegular_iff]
  refine ⟨?_, ?_⟩
  · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    refine ⟨?_, smulreg, by simp⟩
    have hne : (X 0 * X 1 : P) ≠ 0 := by
      intro h
      have := congrArg (coeff (Finsupp.single 0 1 + Finsupp.single 1 1)) h
      simp [X, monomial_mul] at this
    exact (IsRegular.of_ne_zero hne).left
  · intro h
    rw [smul_eq_mul, Ideal.mul_top] at h
    have h1 : (1 : P) ∈ Ideal.ofList [X 0 * X 1, X 0 ^ 3 + X 1 ^ 2] := by
      rw [← h]; exact Submodule.mem_top
    have hle : Ideal.ofList [(X 0 * X 1 : P), X 0 ^ 3 + X 1 ^ 2] ≤
        RingHom.ker (constantCoeff : P →+* ℂ) := by
      rw [Ideal.ofList, Ideal.span_le]
      intro x hx
      simp at hx
      rcases hx with rfl | rfl <;> simp
    have := hle h1
    simp at this

theorem nilx : (Ideal.Quotient.mk II (X 0)) ^ 4 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  have : (X 0 : P) ^ 4 = X 0 * ff 1 - X 1 * ff 0 := by simp [ff]; ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))

theorem nily : (Ideal.Quotient.mk II (X 1)) ^ 3 = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  have : (X 1 : P) ^ 3 = X 1 * ff 1 - X 0 ^ 2 * ff 0 := by simp [ff]; ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))

theorem artII : IsArtinianRing (P ⧸ II) := by
  have hX : ∀ i : Fin 2, IsIntegral ℂ (Ideal.Quotient.mk II (X i)) := by
    intro i
    fin_cases i
    · exact ⟨Polynomial.X ^ 4, Polynomial.monic_X_pow 4, by simpa using nilx⟩
    · exact ⟨Polynomial.X ^ 3, Polynomial.monic_X_pow 3, by simpa using nily⟩
  have hint : Algebra.IsIntegral ℂ (P ⧸ II) := by
    constructor
    intro q
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction p using MvPolynomial.induction_on with
    | C a => exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p i hp => rw [map_mul]; exact hp.mul (hX i)
  haveI : Module.Finite ℂ (P ⧸ II) := Algebra.IsIntegral.finite
  exact IsArtinianRing.of_finite ℂ _

theorem phi_eq (φ : P →ₐ[ℂ] (P ⧸ II)) (c0 c1 : ℂ)
    (h0 : φ (X 0) = Ideal.Quotient.mk II (C c0 * X 0))
    (h1 : φ (X 1) = Ideal.Quotient.mk II (C c1 * X 1)) (p : P) :
    φ p = Ideal.Quotient.mk II (tau c0 c1 p) := by
  have : φ = (Ideal.Quotient.mkₐ ℂ II).comp (tau c0 c1) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simpa [tau] using h0
    · simpa [tau] using h1
  rw [this]; rfl

theorem pres_false (φ : P →ₐ[ℂ] (P ⧸ II)) (g : Fin 2 → P)
    (hsurj : Function.Surjective φ)
    (hgen : ∀ j, ∃ p : P, IsWeightedHomogeneous wt p (wt j) ∧
      φ (X j) = Ideal.Quotient.mk II p)
    (hker : RingHom.ker φ.toRingHom = Ideal.span (Set.range g))
    (hg : ∀ i, (∃ d, IsWeightedHomogeneous wt (g i) d) ∧
      ∃ (j : Fin 2) (k : ℕ) (r : P), g i = X j ^ k + r ∧ ∀ a ∈ r.support, a j < k) : False := by
  obtain ⟨p0, hp0h, hp0⟩ := hgen 0
  obtain ⟨p1, hp1h, hp1⟩ := hgen 1
  have hp0h' : IsWeightedHomogeneous wt p0 2 := hp0h
  have hp1h' : IsWeightedHomogeneous wt p1 3 := hp1h
  rw [deg2 hp0h'] at hp0
  rw [deg3 hp1h'] at hp1
  set c0 := coeff (Finsupp.single 0 1) p0
  set c1 := coeff (Finsupp.single 1 1) p1
  have hφ := phi_eq φ c0 c1 hp0 hp1
  have hkerφ : ∀ p, p ∈ Ideal.span (Set.range g) → tau c0 c1 p ∈ II := by
    intro p hp
    rw [← hker] at hp
    have : φ p = 0 := hp
    rw [hφ] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  have hc0 : c0 ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := hsurj (Ideal.Quotient.mk II (X 0))
    rw [hφ] at hq
    have hmem : tau c0 c1 q - X 0 ∈ II := Ideal.Quotient.eq.mp hq
    have := LL_mem (II_le_LL hmem) (Finsupp.single 0 1) (by
      rw [mem_support_iff, coeff_sub, coeff_tau, coeff_X']
      simp [h0])
    rcases this with ⟨_, h⟩ | h <;> simp at h
  have hc1 : c1 ≠ 0 := by
    intro h0
    obtain ⟨q, hq⟩ := hsurj (Ideal.Quotient.mk II (X 1))
    rw [hφ] at hq
    have hmem : tau c0 c1 q - X 1 ∈ II := Ideal.Quotient.eq.mp hq
    have := LL_mem (II_le_LL hmem) (Finsupp.single 1 1) (by
      rw [mem_support_iff, coeff_sub, coeff_tau, coeff_X']
      simp [h0])
    rcases this with ⟨h, _⟩ | h <;> simp at h
  have hxy : X 0 * X 1 ∈ Ideal.span (Set.range g) := by
    rw [← hker]
    show φ (X 0 * X 1) = 0
    rw [hφ, Ideal.Quotient.eq_zero_iff_mem]
    have : tau c0 c1 (X 0 * X 1) = C (c0 * c1) * ff 0 := by
      simp [tau, ff, C_mul]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
  have hgood : ∀ i, ∀ m ∈ (g i).support, 6 ≤ 2 * m 0 + 3 * m 1 := by
    intro i
    obtain ⟨⟨d, hd⟩, j, k, r, hgi, hr⟩ := hg i
    have hcoef : coeff (Finsupp.single j k) (g i) = 1 := by
      have : coeff (Finsupp.single j k) r = 0 := by
        by_contra hne
        have := hr _ (mem_support_iff.mpr hne)
        simp at this
      rw [hgi, coeff_add, this, coeff_X_pow]; simp
    have hsupp : Finsupp.single j k ∈ (tau c0 c1 (g i)).support := by
      rw [mem_support_iff, coeff_tau, hcoef]
      fin_cases j <;> simp [hc0, hc1]
    have hS := LL_mem (II_le_LL (hkerφ _ (Ideal.subset_span ⟨i, rfl⟩))) _ hsupp
    have hdeg := hd (show coeff (Finsupp.single j k) (g i) ≠ 0 by rw [hcoef]; exact one_ne_zero)
    rw [wtm] at hdeg
    have h6 : 6 ≤ d := by
      fin_cases j
      · rcases hS with ⟨_, h⟩ | h
        · simp at h
        · simp at h hdeg; omega
      · rcases hS with ⟨h, _⟩ | h
        · simp at h
        · simp at h hdeg; omega
    intro m hm
    have := hd (mem_support_iff.mp hm)
    rw [wtm] at this
    omega
  have hK : Ideal.span (Set.range g) ≤ KK := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    apply mem_ideal_span_monomial_image.mpr
    intro m hm
    exact ⟨m, hgood i m hm, le_rfl⟩
  have := mem_ideal_span_monomial_image.mp (hK hxy) (Finsupp.single 0 1 + Finsupp.single 1 1) (by
    have e : (X 0 * X 1 : P) = monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (1:ℂ) := by
      simp [X, monomial_mul]
    rw [e, support_monomial]; simp)
  obtain ⟨s, hs, hle⟩ := this
  have h0 : s 0 ≤ 1 := by simpa using hle 0
  have h1 : s 1 ≤ 1 := by simpa using hle 1
  have : 6 ≤ 2 * s 0 + 3 * s 1 := hs
  omega

theorem sol : type_of% @OMA.S_mo_198333.main := by
  intro h
  have key := h 2 wt ff (by intro j; fin_cases j <;> simp [wt])
    (by intro i; fin_cases i
        · exact ⟨_, hom0⟩
        · exact ⟨_, hom1⟩) regII artII
  obtain ⟨φ, g, hsurj, hgen, hker, hg⟩ := key
  exact pres_false φ g hsurj hgen hker hg
end TG198

end

theorem OMA.solution : type_of% @OMA.S_mo_198333.main := TG198.sol
