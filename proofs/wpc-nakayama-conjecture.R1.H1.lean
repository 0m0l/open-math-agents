import OMAReductions.R_wpc_nakayama_conjecture_R1

-- Step wpc-nakayama-conjecture.R1.H1: hypothesis H1 of reduction wpc-nakayama-conjecture.R1
-- Credit: @pankajarm

namespace OMA.P_wpc_nakayama_conjecture_R1_H1

private lemma injective_of_retract {A N M : Type} [Ring A]
    [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M]
    [hM : Module.Injective A M]
    (i : N →ₗ[A] M) (r : M →ₗ[A] N) (hri : ∀ x : N, r (i x) = x) :
    Module.Injective A N := by
  refine ⟨fun X Y _ _ _ _ f hf g => ?_⟩
  obtain ⟨h, hh⟩ := hM.out f hf (i.comp g)
  refine ⟨r.comp h, fun x => ?_⟩
  have hx := hh x
  simp only [LinearMap.comp_apply] at hx ⊢
  rw [hx, hri]

private lemma exists_socle_of_maximal {k A : Type} [Field k] [CommRing A]
    [Algebra k A] [FiniteDimensional k A] (m : Ideal A) (hm : m.IsMaximal) :
    ∃ a : A, a ≠ 0 ∧ ∀ u ∈ m, u * a = 0 := by
  classical
  have : IsArtinianRing A := isArtinian_of_tower k (inferInstance : IsArtinian k A)
  have : IsNoetherianRing A := isNoetherian_of_tower k (inferInstance : IsNoetherian k A)
  obtain ⟨I, ⟨N, rfl⟩, hmin⟩ :=
    WellFounded.has_min wellFounded_lt (Set.range (fun n : ℕ => m ^ n)) ⟨m ^ 0, 0, rfl⟩
  have hle : m ^ (N + 1) ≤ m ^ N := Ideal.pow_le_pow_right (Nat.le_succ N)
  have hstab : m ^ (N + 1) = m ^ N :=
    hle.eq_or_lt.resolve_right (hmin (m ^ (N + 1)) ⟨N + 1, rfl⟩)
  have hfg : (m ^ N : Submodule A A).FG := IsNoetherian.noetherian _
  have hsmul : (m ^ N : Submodule A A) ≤ m • (m ^ N : Submodule A A) := by
    rw [smul_eq_mul, ← pow_succ', hstab]
  obtain ⟨r, hr_mem, hr_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m (m ^ N) hfg hsmul
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_sub] at hr_mem
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hr_mem isUnit_one.neg)
  have hex : ∃ t : ℕ, ∀ z ∈ m ^ t, r * z = 0 := ⟨N, fun z hz => hr_ann z hz⟩
  let t := Nat.find hex
  have ht : ∀ z ∈ m ^ t, r * z = 0 := Nat.find_spec hex
  have ht_pos : 0 < t := by
    by_contra h0
    have ht0 : t = 0 := Nat.eq_zero_of_not_pos h0
    have h1 : r * 1 = 0 := ht 1 (by rw [ht0, pow_zero, Ideal.one_eq_top]; trivial)
    exact hr_ne (by simpa using h1)
  have hprev : ¬ ∀ z ∈ m ^ (t - 1), r * z = 0 :=
    Nat.find_min hex (Nat.sub_lt ht_pos Nat.zero_lt_one)
  push Not at hprev
  obtain ⟨z, hz_mem, hz_ne⟩ := hprev
  refine ⟨r * z, hz_ne, fun u hu => ?_⟩
  have huz : u * z ∈ m ^ t := by
    have hpow : m ^ t = m * m ^ (t - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ht_pos, pow_succ']
    rw [hpow]
    exact Ideal.mul_mem_mul hu hz_mem
  have hrz : r * (u * z) = 0 := ht (u * z) huz
  calc
    u * (r * z) = r * (u * z) := by ring
    _ = 0 := hrz

private lemma split_of_injective_into_projective {k A P : Type} [Field k] [CommRing A]
    [Algebra k A] [FiniteDimensional k A]
    [AddCommGroup P] [Module A P] [Module.Projective A P]
    (d₀ : A →ₗ[A] P) (hd₀ : Function.Injective d₀) :
    ∃ r : P →ₗ[A] A, ∀ x : A, r (d₀ x) = x := by
  classical
  have hsurj : Function.Surjective (Finsupp.linearCombination A (id : P → P)) := by
    intro p
    exact ⟨Finsupp.single p 1, by simp⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Finsupp.linearCombination A (id : P → P)) LinearMap.id hsurj
  have hs_inj : Function.Injective s := by
    intro x y hxy
    have hx := LinearMap.congr_fun hs x
    have hy := LinearMap.congr_fun hs y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
    rw [← hx, ← hy, hxy]
  let v : P →₀ A := s (d₀ 1)
  let K : Ideal A := Ideal.span (Set.range (fun j : P => v j))
  have hK : K = ⊤ := by
    by_contra hK_ne
    obtain ⟨m, hm, hKm⟩ := Ideal.exists_le_maximal K hK_ne
    obtain ⟨a, ha_ne, ha_ann⟩ := exists_socle_of_maximal (k := k) m hm
    have hsda : s (d₀ a) ≠ 0 := by
      intro h0
      exact ha_ne (hd₀ (hs_inj (by rw [h0, map_zero, map_zero])))
    have hexj : ∃ j : P, s (d₀ a) j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hsda (Finsupp.ext hall)
    obtain ⟨j, hj⟩ := hexj
    have hmul : s (d₀ a) j = v j * a := by
      have ha1 : d₀ a = a • d₀ 1 := by
        rw [← map_smul, smul_eq_mul, mul_one]
      rw [ha1, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have hvj : v j ∈ m := hKm (Ideal.subset_span ⟨j, rfl⟩)
    exact hj (by rw [hmul, ha_ann (v j) hvj])
  have h1 : (1 : A) ∈ (Ideal.span (Set.range (fun j : P => v j)) : Submodule A A) := by
    change (1 : A) ∈ K
    rw [hK]
    trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1
  obtain ⟨c, hc⟩ := h1
  let r : P →ₗ[A] A := ∑ j ∈ c.support, c j • (Finsupp.lapply j).comp s
  refine ⟨r, fun x => ?_⟩
  have hx1 : d₀ x = x • d₀ 1 := by
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [hx1, map_smul, smul_eq_mul]
  have hr1 : r (d₀ 1) = 1 := by
    dsimp [r]
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, Finsupp.lapply_apply, smul_eq_mul]
    simpa [Finsupp.sum, v, smul_eq_mul] using hc
  rw [hr1, mul_one]

end OMA.P_wpc_nakayama_conjecture_R1_H1

theorem OMA.solution : OMA.R_wpc_nakayama_conjecture_R1.H1 := by
  intro k A _ _ _ _ I _ _ _ _ d₀ d _ hcomm _ _ hd₀_inj _ _
  let _ : CommRing A := { ‹Ring A› with mul_comm := hcomm }
  obtain ⟨r, hr⟩ := OMA.P_wpc_nakayama_conjecture_R1_H1.split_of_injective_into_projective
    (k := k) d₀ hd₀_inj
  exact OMA.P_wpc_nakayama_conjecture_R1_H1.injective_of_retract d₀ r hr
