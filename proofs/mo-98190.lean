import OMAStatements.S_mo_98190

open OMA.S_mo_98190
open MvPolynomial Finsupp Filter Topology

namespace MO98190

variable {k : Type} [Field k]

lemma isCompl_restrictSupport {σ : Type} (U : Set (σ →₀ ℕ)) :
    IsCompl (restrictSupport k U) (restrictSupport k Uᶜ) := by
  classical
  constructor
  · rw [Submodule.disjoint_def]
    intro p h1 h2
    by_contra hp
    have hp' : p ≠ 0 := hp
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hp'
    have a : s ∈ U := h1 (MvPolynomial.mem_support_iff.mpr hs)
    have b : s ∈ Uᶜ := h2 (MvPolynomial.mem_support_iff.mpr hs)
    exact b a
  · rw [codisjoint_iff, eq_top_iff]
    intro p _
    have : p = (∑ s ∈ p.support with s ∈ U, monomial s (coeff s p)) +
        ∑ s ∈ p.support with s ∉ U, monomial s (coeff s p) := by
      rw [Finset.sum_filter_add_sum_filter_not]; exact p.as_sum
    rw [this]
    apply Submodule.add_mem_sup
    · refine Submodule.sum_mem _ (fun s hs => ?_)
      have : s ∈ U := (Finset.mem_filter.mp hs).2
      simp [this]
    · refine Submodule.sum_mem _ (fun s hs => ?_)
      have : s ∉ U := (Finset.mem_filter.mp hs).2
      simp [this]

lemma finrank_quot_upper {σ : Type} (U : Set (σ →₀ ℕ)) (hU : IsUpperSet U) :
    Module.finrank k (MvPolynomial σ k ⧸ restrictSupportIdeal (R := k) U hU) =
      Nat.card (↥Uᶜ) := by
  have e1 : (MvPolynomial σ k ⧸ restrictSupportIdeal (R := k) U hU) ≃ₗ[k]
      (MvPolynomial σ k ⧸ restrictSupport k U) :=
    (Submodule.Quotient.restrictScalarsEquiv k (restrictSupportIdeal (R := k) U hU)).symm
  have e2 := Submodule.quotientEquivOfIsCompl _ _ (isCompl_restrictSupport (k := k) U)
  rw [e1.finrank_eq, e2.finrank_eq]
  exact Module.finrank_eq_nat_card_basis (basisRestrictSupport k Uᶜ)

/-- exponents of total degree at least `j` -/
def degU (σ : Type) (j : ℕ) : Set (σ →₀ ℕ) := {s | j ≤ s.degree}

lemma isUpperSet_degU (σ : Type) (j : ℕ) : IsUpperSet (degU σ j) :=
  fun _ _ hab ha => le_trans ha (Finsupp.degree_mono hab)

lemma monomial_mem_pow {σ : Type} (s : σ →₀ ℕ) (c : k) :
    monomial s c ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ s.degree := by
  induction s using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [monomial_single_add, map_add, Finsupp.degree_single]
    rw [pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self a)) b) ih

lemma mem_Iu {σ : Type} {U : Set (σ →₀ ℕ)} {hU : IsUpperSet U} {p : MvPolynomial σ k} :
    p ∈ restrictSupportIdeal (R := k) U hU ↔ ∀ s ∈ p.support, s ∈ U := Iff.rfl

lemma pow_eq_Iu {σ : Type} (j : ℕ) :
    (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ j =
      restrictSupportIdeal (R := k) (degU σ j) (isUpperSet_degU σ j) := by
  classical
  apply le_antisymm
  · induction j with
    | zero =>
      intro p _
      rw [mem_Iu]
      intro s _
      exact Nat.zero_le _
    | succ j ih =>
      rw [pow_succ]
      refine Ideal.mul_le.mpr (fun a ha b hb => ?_)
      have ha' := ih ha
      have hb' : b ∈ restrictSupportIdeal (R := k) (degU σ 1) (isUpperSet_degU σ 1) := by
        have : Ideal.span (Set.range (X : σ → MvPolynomial σ k)) ≤
            restrictSupportIdeal (R := k) (degU σ 1) (isUpperSet_degU σ 1) := by
          rw [Ideal.span_le]
          rintro _ ⟨i, rfl⟩
          rw [SetLike.mem_coe, mem_Iu]
          intro s hs
          have : s = Finsupp.single i 1 := by
            rw [X, support_monomial] at hs
            simpa using hs
          subst this
          simp [degU]
        exact this hb
      rw [mem_Iu] at ha' hb' ⊢
      intro s hs
      have hs' := MvPolynomial.support_mul a b hs
      rw [Finset.mem_add] at hs'
      obtain ⟨x, hx, y, hy, rfl⟩ := hs'
      have h1 : j ≤ x.degree := ha' x hx
      have h2 : 1 ≤ y.degree := hb' y hy
      show j + 1 ≤ (x + y).degree
      rw [map_add]
      omega
  · intro p hp
    rw [mem_Iu] at hp
    rw [p.as_sum]
    refine Ideal.sum_mem _ (fun s hs => ?_)
    have h1 := hp s hs
    have h2 := monomial_mem_pow (k := k) s (coeff s p)
    exact Ideal.pow_le_pow_right h1 h2

lemma mem_pow_iff {σ : Type} (p : MvPolynomial σ k) (j : ℕ) :
    p ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ j ↔
      ∀ s ∈ p.support, j ≤ s.degree := by
  rw [pow_eq_Iu, mem_Iu]
  rfl

lemma sum_choose_aux (m N : ℕ) :
    ∑ i ∈ Finset.range N, (m + i).choose i = (N + m).choose (m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, show N + 1 + m = (N + m) + 1 by omega, Nat.choose_succ_succ,
      add_comm m N, Nat.choose_symm_add, add_comm N m]
    ring

lemma card_lt_degree (m : ℕ) (N : ℕ) :
    Nat.card (↥(degU (Fin (m + 1)) N)ᶜ) = (N + (m + 1) - 1).choose (m + 1) := by
  classical
  let F : Finset (Fin (m + 1) →₀ ℕ) :=
    (Finset.range N).biUnion (fun i => (Finset.univ : Finset (Fin (m + 1))).finsuppAntidiag i)
  have hF : (degU (Fin (m + 1)) N)ᶜ = (F : Set (Fin (m + 1) →₀ ℕ)) := by
    ext s
    simp only [F, degU, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Finset.coe_biUnion,
      Finset.coe_range, Set.mem_iUnion, Finset.mem_coe, Finset.mem_finsuppAntidiag]
    constructor
    · intro h
      exact ⟨s.degree, h, by rw [Finsupp.degree_eq_sum], by simp⟩
    · rintro ⟨i, hi, hs, _⟩
      rw [Finsupp.degree_eq_sum, hs]
      exact hi
  rw [hF, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [Finset.card_biUnion]
  · rw [show N + (m + 1) - 1 = N + m by omega]
    rw [← sum_choose_aux m N]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.card_finsuppAntidiag_nat_eq_choose]
    simp
  · intro x _ y _ hxy
    show Disjoint (Finset.univ.finsuppAntidiag x) (Finset.univ.finsuppAntidiag y)
    rw [Finset.disjoint_left]
    intro s h1 h2
    rw [Finset.mem_finsuppAntidiag] at h1 h2
    exact hxy (h1.1.symm.trans h2.1)

lemma ord_mul {σ : Type} (f g : MvPolynomial σ k) (d N : ℕ)
    (hf : f ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ d)
    (hf' : f ∉ (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ (d + 1)) (hN : d ≤ N) :
    f * g ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ N ↔
      g ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ (N - d) := by
  classical
  constructor
  · intro h
    by_contra hg
    rw [mem_pow_iff] at hg
    push Not at hg
    obtain ⟨s1, hs1, hlt⟩ := hg
    obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image g.support Finsupp.degree ⟨s1, hs1⟩
    have he : s0.degree < N - d := lt_of_le_of_lt (hmin s1 hs1) hlt
    have hf1 : ∀ s ∈ f.support, d ≤ s.degree := (mem_pow_iff _ _).mp hf
    have hf2 : ∃ t ∈ f.support, t.degree = d := by
      rw [mem_pow_iff] at hf'
      push Not at hf'
      obtain ⟨t, ht, hlt⟩ := hf'
      exact ⟨t, ht, le_antisymm (by omega) (hf1 t ht)⟩
    obtain ⟨t, ht, htd⟩ := hf2
    have hfd : homogeneousComponent d f ≠ 0 := by
      intro h0
      have h3 : coeff t (homogeneousComponent d f) = coeff t f := by
        rw [coeff_homogeneousComponent, if_pos htd]
      rw [h0, coeff_zero] at h3
      exact (MvPolynomial.mem_support_iff.mp ht) h3.symm
    have hge : homogeneousComponent s0.degree g ≠ 0 := by
      intro h0
      have h3 : coeff s0 (homogeneousComponent s0.degree g) = coeff s0 g := by
        rw [coeff_homogeneousComponent, if_pos rfl]
      rw [h0, coeff_zero] at h3
      exact (MvPolynomial.mem_support_iff.mp hs0) h3.symm
    have hprod : homogeneousComponent d f * homogeneousComponent s0.degree g ≠ 0 :=
      mul_ne_zero hfd hge
    obtain ⟨u, hu⟩ := MvPolynomial.ne_zero_iff.mp hprod
    have hhom : (homogeneousComponent d f * homogeneousComponent s0.degree g).IsHomogeneous
        (d + s0.degree) :=
      (homogeneousComponent_isHomogeneous d f).mul (homogeneousComponent_isHomogeneous _ g)
    have hud : u.degree = d + s0.degree := by
      have := hhom hu
      have e1 : u.degree = (weight (1 : σ → ℕ)) u := by rw [degree_eq_weight_one]; rfl
      rw [e1]
      exact this
    have hcoef : coeff u (f * g) =
        coeff u (homogeneousComponent d f * homogeneousComponent s0.degree g) := by
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      have hx' : x.1 + x.2 = u := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hdeg : x.1.degree + x.2.degree = d + s0.degree := by rw [← map_add, hx', hud]
      by_cases h1 : x.1.degree = d
      · have h2 : x.2.degree = s0.degree := by omega
        rw [coeff_homogeneousComponent, coeff_homogeneousComponent, if_pos h1, if_pos h2]
      · rw [coeff_homogeneousComponent, if_neg h1, zero_mul]
        rcases lt_or_gt_of_ne h1 with hlt1 | hgt
        · have : coeff x.1 f = 0 := by
            by_contra hne
            have := hf1 x.1 (MvPolynomial.mem_support_iff.mpr hne)
            omega
          rw [this, zero_mul]
        · have : coeff x.2 g = 0 := by
            by_contra hne
            have := hmin x.2 (MvPolynomial.mem_support_iff.mpr hne)
            omega
          rw [this, mul_zero]
    have hmem : u ∈ (f * g).support := by
      rw [MvPolynomial.mem_support_iff, hcoef]
      exact hu
    have := (mem_pow_iff _ _).mp h u hmem
    omega
  · intro h
    have : f * g ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ d *
        (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ (N - d) := Ideal.mul_mem_mul hf h
    rwa [← pow_add, Nat.add_sub_cancel' hN] at this

lemma finrank_sup_eq {σ : Type} (f : MvPolynomial σ k) (d N : ℕ)
    (hf : f ∈ (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ d)
    (hf' : f ∉ (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ (d + 1)) (hN : d ≤ N)
    (hfin : Module.Finite k (MvPolynomial σ k ⧸
      (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ N)) :
    Module.finrank k (MvPolynomial σ k ⧸
      (Ideal.span {f} ⊔ (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ N)) +
    Module.finrank k (MvPolynomial σ k ⧸
      (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ (N - d)) =
    Module.finrank k (MvPolynomial σ k ⧸
      (Ideal.span (Set.range (X : σ → MvPolynomial σ k))) ^ N) := by
  classical
  set m : Ideal (MvPolynomial σ k) := Ideal.span (Set.range (X : σ → MvPolynomial σ k)) with hm
  set I : Ideal (MvPolynomial σ k) := m ^ N with hI
  set J : Ideal (MvPolynomial σ k) := Ideal.span {f} ⊔ I with hJ
  have hIJ : I ≤ J := le_sup_right
  let Ik : Submodule k (MvPolynomial σ k) := I.restrictScalars k
  let Jk : Submodule k (MvPolynomial σ k) := J.restrictScalars k
  have hle : Ik ≤ Jk := hIJ
  have : Module.Finite k (MvPolynomial σ k ⧸ Ik) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv k I).symm
  let Φ : (MvPolynomial σ k ⧸ Ik) →ₗ[k] (MvPolynomial σ k ⧸ Jk) :=
    Ik.liftQ Jk.mkQ (by rw [Submodule.ker_mkQ]; exact hle)
  let ψ : MvPolynomial σ k →ₗ[k] (MvPolynomial σ k ⧸ Ik) :=
    Ik.mkQ ∘ₗ LinearMap.mulLeft k f
  have hΦsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective Jk y
    exact ⟨Ik.mkQ r, by simp [Φ]⟩
  have hker : LinearMap.ker Φ = LinearMap.range ψ := by
    ext x
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective Ik x
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    have h1 : Φ (Ik.mkQ r) = Jk.mkQ r := by simp [Φ]
    rw [h1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hr
      have hr' : r ∈ J := hr
      obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp hr'
      refine ⟨a, ?_⟩
      show Ik.mkQ (f * a) = Ik.mkQ r
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have : f * a - r = -b := by rw [← hab]; ring
      rw [this]
      exact neg_mem hb
    · rintro ⟨a, ha⟩
      have ha' : Ik.mkQ (f * a) = Ik.mkQ r := ha
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at ha'
      show r ∈ J
      have h2 : r - f * a ∈ I := by
        have := neg_mem ha'
        rw [neg_sub] at this
        exact this
      have h3 : f * a ∈ Ideal.span {f} := Ideal.mul_mem_right a _ (Ideal.mem_span_singleton_self f)
      have : r = f * a + (r - f * a) := by ring
      rw [this]
      exact Submodule.add_mem_sup h3 h2
  have hkerψ : LinearMap.ker ψ = (m ^ (N - d)).restrictScalars k := by
    ext a
    rw [LinearMap.mem_ker]
    show Ik.mkQ (f * a) = 0 ↔ a ∈ m ^ (N - d)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ord_mul f a d N hf hf' hN
  have rn := Φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hΦsurj, finrank_top, hker] at rn
  have e1 : Module.finrank k (MvPolynomial σ k ⧸ J) = Module.finrank k (MvPolynomial σ k ⧸ Jk) :=
    ((Submodule.Quotient.restrictScalarsEquiv k J).finrank_eq).symm
  have e2 : Module.finrank k (MvPolynomial σ k ⧸ Ik) = Module.finrank k (MvPolynomial σ k ⧸ I) :=
    ((Submodule.Quotient.restrictScalarsEquiv k I).finrank_eq).symm
  have e3 : Module.finrank k (LinearMap.range ψ) =
      Module.finrank k (MvPolynomial σ k ⧸ m ^ (N - d)) := by
    rw [← (LinearMap.quotKerEquivRange ψ).finrank_eq, hkerψ]
    exact ((Submodule.Quotient.restrictScalarsEquiv k (m ^ (N - d))).finrank_eq).symm
  omega

lemma finite_quot_upper {σ : Type} (U : Set (σ →₀ ℕ)) (hU : IsUpperSet U) (hfin : Uᶜ.Finite) :
    Module.Finite k (MvPolynomial σ k ⧸ restrictSupportIdeal (R := k) U hU) := by
  have e1 : (MvPolynomial σ k ⧸ restrictSupportIdeal (R := k) U hU) ≃ₗ[k]
      (MvPolynomial σ k ⧸ restrictSupport k U) :=
    (Submodule.Quotient.restrictScalarsEquiv k (restrictSupportIdeal (R := k) U hU)).symm
  have e2 := Submodule.quotientEquivOfIsCompl _ _ (isCompl_restrictSupport (k := k) U)
  have := hfin.to_subtype
  have : Module.Finite k (restrictSupport k Uᶜ) := Module.Finite.of_basis (basisRestrictSupport k Uᶜ)
  exact Module.Finite.equiv (e1.trans e2).symm

lemma finite_pow (m N : ℕ) :
    Module.Finite k (MvPolynomial (Fin (m + 1)) k ⧸
      (Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) k))) ^ N) := by
  rw [pow_eq_Iu]
  refine finite_quot_upper _ _ ?_
  have : (degU (Fin (m + 1)) N)ᶜ = {s : Fin (m + 1) →₀ ℕ | s.degree < N} := by
    ext s
    simp [degU]
  rw [this]
  exact Finsupp.finite_of_degree_lt N

lemma finrank_pow (m N : ℕ) :
    Module.finrank k (MvPolynomial (Fin (m + 1)) k ⧸
      (Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) k))) ^ N) =
      (N + (m + 1) - 1).choose (m + 1) := by
  rw [pow_eq_Iu, finrank_quot_upper, card_lt_degree]

lemma choose_split (m N : ℕ) : ∀ d, d ≤ N →
    (N + m).choose (m + 1) = (N - d + m).choose (m + 1) +
      ∑ i ∈ Finset.range d, (N - 1 - i + m).choose m := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have h1 := ih (by omega)
    have h2 : (N - d + m).choose (m + 1) =
        (N - (d + 1) + m).choose (m + 1) + (N - 1 - d + m).choose m := by
      rw [show N - d + m = (N - (d + 1) + m) + 1 by omega, Nat.choose_succ_succ',
        show N - 1 - d + m = N - (d + 1) + m by omega]
      omega
    rw [Finset.sum_range_succ]
    omega

lemma term_bounds (m N i : ℕ) (hi : i < N) :
    (N - i) ^ m ≤ m.factorial * (N - 1 - i + m).choose m ∧
      m.factorial * (N - 1 - i + m).choose m ≤ (N + m) ^ m := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  constructor
  · have := Nat.pow_sub_le_descFactorial (N - 1 - i + m) m
    rwa [show N - 1 - i + m + 1 - m = N - i by omega] at this
  · refine le_trans (Nat.descFactorial_le_pow _ _) ?_
    exact Nat.pow_le_pow_left (by omega) m

lemma limit_aux (m d : ℕ) (a : ℕ → ℕ)
    (h : ∀ N, d ≤ N → d * (N - d) ^ m ≤ m.factorial * a N ∧
      m.factorial * a N ≤ d * (N + m) ^ m) :
    Tendsto (fun N : ℕ => (m.factorial : ℝ) * (a N : ℝ) / (N : ℝ) ^ m) atTop (𝓝 (d : ℝ)) := by
  have hL : Tendsto (fun N : ℕ => (d : ℝ) * (1 - (d : ℝ) / N) ^ m) atTop (𝓝 d) := by
    have h1 : Tendsto (fun N : ℕ => (d : ℝ) / N) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (d : ℝ)
    have := (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).pow m).const_mul (d : ℝ)
    simpa using this
  have hU : Tendsto (fun N : ℕ => (d : ℝ) * (1 + (m : ℝ) / N) ^ m) atTop (𝓝 d) := by
    have h1 : Tendsto (fun N : ℕ => (m : ℝ) / N) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)
    have := (((tendsto_const_nhds (x := (1 : ℝ))).add h1).pow m).const_mul (d : ℝ)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · filter_upwards [eventually_ge_atTop (max d 1)] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hdN : d ≤ N := le_trans (le_max_left _ _) hN
    have hc : ((d * (N - d) ^ m : ℕ) : ℝ) ≤ ((m.factorial * a N : ℕ) : ℝ) := by
      exact_mod_cast (h N hdN).1
    push_cast [Nat.cast_sub hdN] at hc
    rw [le_div_iff₀ (pow_pos hNpos m)]
    have e : (1 - (d : ℝ) / N) * N = N - d := by field_simp
    calc (d : ℝ) * (1 - (d : ℝ) / N) ^ m * (N : ℝ) ^ m
        = d * ((1 - (d : ℝ) / N) * N) ^ m := by rw [mul_assoc, ← mul_pow]
      _ = d * ((N : ℝ) - d) ^ m := by rw [e]
      _ ≤ _ := hc
  · filter_upwards [eventually_ge_atTop (max d 1)] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hdN : d ≤ N := le_trans (le_max_left _ _) hN
    have hc : ((m.factorial * a N : ℕ) : ℝ) ≤ ((d * (N + m) ^ m : ℕ) : ℝ) := by
      exact_mod_cast (h N hdN).2
    push_cast at hc
    rw [div_le_iff₀ (pow_pos hNpos m)]
    have e : (1 + (m : ℝ) / N) * N = N + m := by field_simp
    calc (m.factorial : ℝ) * (a N : ℝ) ≤ d * ((N : ℝ) + m) ^ m := hc
      _ = d * ((1 + (m : ℝ) / N) * N) ^ m := by rw [e]
      _ = (d : ℝ) * (1 + (m : ℝ) / N) ^ m * (N : ℝ) ^ m := by rw [mul_pow, mul_assoc]

lemma part1 (m : ℕ) (f : MvPolynomial (Fin (m + 1)) k) (d : ℕ)
    (hf : f ∈ (Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) k))) ^ d)
    (hf' : f ∉ (Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) k))) ^ (d + 1)) :
    (∀ N : ℕ, d ≤ N →
      Module.finrank k (MvPolynomial (Fin (m + 1)) k ⧸
        (Ideal.span {f} ⊔
          (Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) k))) ^ N)) =
        (N + (m + 1) - 1).choose (m + 1) - (N - d + (m + 1) - 1).choose (m + 1)) ∧
    Tendsto (fun N : ℕ => ((m + 1 - 1).factorial : ℝ) *
        (Module.finrank k (MvPolynomial (Fin (m + 1)) k ⧸
          (Ideal.span {f} ⊔
            (Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) k))) ^ N)) : ℝ)
        / (N : ℝ) ^ (m + 1 - 1)) atTop (𝓝 (d : ℝ)) := by
  have key : ∀ N : ℕ, d ≤ N →
      Module.finrank k (MvPolynomial (Fin (m + 1)) k ⧸
        (Ideal.span {f} ⊔
          (Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) k))) ^ N)) =
        (N + (m + 1) - 1).choose (m + 1) - (N - d + (m + 1) - 1).choose (m + 1) := by
    intro N hN
    have h1 := finrank_sup_eq f d N hf hf' hN (finite_pow m N)
    rw [finrank_pow, finrank_pow] at h1
    omega
  refine ⟨key, ?_⟩
  rw [Nat.add_sub_cancel]
  refine limit_aux m d _ (fun N hN => ?_)
  rw [key N hN]
  have hs := choose_split m N d hN
  rw [show N + (m + 1) - 1 = N + m by omega, show N - d + (m + 1) - 1 = N - d + m by omega]
  have hsum : (N + m).choose (m + 1) - (N - d + m).choose (m + 1) =
      ∑ i ∈ Finset.range d, (N - 1 - i + m).choose m := by omega
  rw [hsum, Finset.mul_sum]
  constructor
  · calc d * (N - d) ^ m = ∑ i ∈ Finset.range d, (N - d) ^ m := by simp
      _ ≤ _ := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        have hi' : i < d := Finset.mem_range.mp hi
        exact le_trans (Nat.pow_le_pow_left (by omega) m) (term_bounds m N i (by omega)).1
  · calc _ ≤ ∑ i ∈ Finset.range d, (N + m) ^ m := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hi' : i < d := Finset.mem_range.mp hi
          exact (term_bounds m N i (by omega)).2
      _ = d * (N + m) ^ m := by simp


/-- exponents of the cusp: in the ideal `(x, y^2)` -/
def cuspU : Set (Fin 2 →₀ ℕ) := {s | 1 ≤ s 0 ∨ 2 ≤ s 1}

lemma isUpperSet_cuspU : IsUpperSet cuspU := by
  intro a b hab ha
  have h0 : a 0 ≤ b 0 := hab 0
  have h1 : a 1 ≤ b 1 := hab 1
  have ha' : 1 ≤ a 0 ∨ 2 ≤ a 1 := ha
  show 1 ≤ b 0 ∨ 2 ≤ b 1
  omega

lemma cuspU_compl : cuspUᶜ = ({0, Finsupp.single 1 1} : Set (Fin 2 →₀ ℕ)) := by
  ext s
  have hmem : s ∈ cuspUᶜ ↔ s 0 = 0 ∧ s 1 ≤ 1 := by
    show ¬ (1 ≤ s 0 ∨ 2 ≤ s 1) ↔ _
    omega
  rw [hmem]
  constructor
  · rintro ⟨h0, h1⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h
    · left
      ext i
      fin_cases i <;> simp [h0, h]
    · right
      ext i
      fin_cases i <;> simp [h0, h]
  · rintro (rfl | rfl) <;> simp

lemma card_cuspU_compl : Nat.card (↥cuspUᶜ) = 2 := by
  rw [cuspU_compl, Nat.card_coe_set_eq, Set.ncard_pair]
  intro h
  have := congrArg (fun s : Fin 2 →₀ ℕ => s 1) h
  simp at this

lemma monomial_mem_Iu {σ : Type} {U : Set (σ →₀ ℕ)} {hU : IsUpperSet U} (s : σ →₀ ℕ) (c : k)
    (hs : s ∈ U) : monomial s c ∈ restrictSupportIdeal (R := k) U hU := by
  rw [mem_Iu]
  intro t ht
  have := MvPolynomial.support_monomial_subset ht
  rw [Finset.mem_singleton] at this
  rw [this]
  exact hs

lemma cusp_ideal (N : ℕ) (hN : 2 ≤ N) :
    (Ideal.span {(X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) k), (X 0 : MvPolynomial (Fin 2) k)} ⊔
      (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))) ^ N) =
    restrictSupportIdeal (R := k) cuspU isUpperSet_cuspU := by
  classical
  have hX0 : (X 0 : MvPolynomial (Fin 2) k) ∈ restrictSupportIdeal (R := k) cuspU isUpperSet_cuspU := by
    rw [X]
    exact monomial_mem_Iu _ _ (by show 1 ≤ (Finsupp.single (0 : Fin 2) 1) 0 ∨ _; simp)
  have hX1 : (X 1 ^ 2 : MvPolynomial (Fin 2) k) ∈
      restrictSupportIdeal (R := k) cuspU isUpperSet_cuspU := by
    rw [X_pow_eq_monomial]
    exact monomial_mem_Iu _ _ (by show _ ∨ 2 ≤ (Finsupp.single (1 : Fin 2) 2) 1; simp)
  have hX03 : (X 0 ^ 3 : MvPolynomial (Fin 2) k) ∈
      restrictSupportIdeal (R := k) cuspU isUpperSet_cuspU :=
    Ideal.pow_mem_of_mem _ hX0 3 (by norm_num)
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | hx
      · exact Ideal.sub_mem _ hX1 hX03
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact hX0
    · rw [pow_eq_Iu]
      intro p hp
      rw [mem_Iu] at hp ⊢
      intro s hs
      have h1 : N ≤ s.degree := hp s hs
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h1
      show 1 ≤ s 0 ∨ 2 ≤ s 1
      omega
  · intro p hp
    rw [mem_Iu] at hp
    rw [p.as_sum]
    refine Ideal.sum_mem _ (fun s hs => ?_)
    have h1 : 1 ≤ s 0 ∨ 2 ≤ s 1 := hp s hs
    have hg : (X 0 : MvPolynomial (Fin 2) k) ∈
        Ideal.span {(X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) k), (X 0 : MvPolynomial (Fin 2) k)} ⊔
          (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))) ^ N :=
      Ideal.mem_sup_left (Ideal.subset_span (by simp))
    have hg1 : (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) k) ∈
        Ideal.span {(X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) k), (X 0 : MvPolynomial (Fin 2) k)} ⊔
          (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))) ^ N :=
      Ideal.mem_sup_left (Ideal.subset_span (by simp))
    rcases h1 with h1 | h1
    · have hle : Finsupp.single (0 : Fin 2) 1 ≤ s := by
        rw [Finsupp.single_le_iff]; exact h1
      have := add_tsub_cancel_of_le hle
      rw [← this, monomial_single_add, pow_one]
      exact Ideal.mul_mem_right _ _ hg
    · have hle : Finsupp.single (1 : Fin 2) 2 ≤ s := by
        rw [Finsupp.single_le_iff]; exact h1
      have := add_tsub_cancel_of_le hle
      rw [← this, monomial_single_add]
      refine Ideal.mul_mem_right _ _ ?_
      have := Ideal.add_mem _ hg1 (Ideal.pow_mem_of_mem _ hg 3 (by norm_num))
      rwa [sub_add_cancel] at this

lemma part2 (N : ℕ) (hN : 2 ≤ N) :
    Module.finrank k (MvPolynomial (Fin 2) k ⧸
      (Ideal.span {(X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) k), (X 0 : MvPolynomial (Fin 2) k)} ⊔
        (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))) ^ N)) = 2 := by
  rw [cusp_ideal N hN, finrank_quot_upper, card_cuspU_compl]

lemma part2_mem :
    (X 0 : MvPolynomial (Fin 2) k) ∈
        Ideal.span {(X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) k)} ⊔
          (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))) ^ 1 ∧
      (X 0 : MvPolynomial (Fin 2) k) ∉
        Ideal.span {(X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) k)} ⊔
          (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))) ^ 2 := by
  constructor
  · rw [pow_one]
    exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self 0))
  · intro h
    have hg : (X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) k) ∈
        (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))) ^ 2 := by
      refine Ideal.sub_mem _ (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self 1)) 2) ?_
      exact Ideal.pow_le_pow_right (by norm_num)
        (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self 0)) 3)
    have hle : Ideal.span {(X 1 ^ 2 - X 0 ^ 3 : MvPolynomial (Fin 2) k)} ⊔
        (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))) ^ 2 ≤
        (Ideal.span (Set.range (X : Fin 2 → MvPolynomial (Fin 2) k))) ^ 2 :=
      sup_le (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hg) le_rfl
    have h2 := (mem_pow_iff _ _).mp (hle h) (Finsupp.single 0 1) (by simp [X])
    simp at h2

end MO98190

theorem OMA.solution : type_of% @OMA.S_mo_98190.main := by
  refine ⟨?_, ?_⟩
  · intro k _ n hn f d hd hd'
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact MO98190.part1 m f d hd hd'
  · intro k _
    exact ⟨(MO98190.part2_mem).1, (MO98190.part2_mem).2, fun N hN => MO98190.part2 N hN⟩
