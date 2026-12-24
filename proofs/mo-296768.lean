import OMAStatements.S_mo_296768

open OMA.S_mo_296768
open scoped BigOperators

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_296768.main := by
  classical
  intro R _ _ K _ _ _ hf P _
  let S := Localization.AtPrime P
  let f := Localization.mapToFractionRing K P.primeCompl S P.primeCompl_le_nonZeroDivisors
  letI : Algebra S K := f.toRingHom.toAlgebra
  letI : IsScalarTower R S K := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  letI : IsFractionRing S K :=
    IsFractionRing.isFractionRing_of_isLocalization P.primeCompl S K P.primeCompl_le_nonZeroDivisors
  obtain ⟨V, hV, hlocal⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap S K)
  let g : S →+* V := (algebraMap S K).codRestrict V.toSubring hV
  letI : IsLocalHom g := hlocal
  have hRV (r : R) : algebraMap R K r ∈ V := by
    rw [IsScalarTower.algebraMap_apply R S K]
    exact hV _
  have hint (u : K) (hu : u ∈ V) : IsLocalization.IsInteger S u := by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective R u
    have hbK : algebraMap R K b ≠ 0 := by
      exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 (nonZeroDivisors.ne_zero hb)
    have hab' : algebraMap R K b * u = algebraMap R K a := by
      rw [← hab, mul_comm, div_mul_cancel₀ _ hbK]
    let A := Algebra.adjoin R ({u} : Set K)
    letI : Module.Flat R A := hf u
    let t : A := ⟨u, Algebra.self_mem_adjoin_singleton R u⟩
    let c : Fin 2 → R := ![a, -b]
    let x : Fin 2 → A := ![1, t]
    have hre : ∑ i, c i • x i = 0 := by
      apply Subtype.ext
      change ((∑ i, c i • x i : A) : K) = 0
      simp [Fin.sum_univ_two, c, x, t, Algebra.smul_def, hab']
    obtain ⟨n, m, y, hy, hm⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hre
    have hinc (z : A) : (z : K) ∈ V := by
      apply Algebra.adjoin_induction (p := fun v _ => v ∈ V) _ _ _ _ z.2
      · intro v hv
        obtain rfl : v = u := Set.mem_singleton_iff.mp hv
        exact hu
      · exact hRV
      · intro v w _ _ hv hw
        exact V.add_mem _ _ hv hw
      · intro v w _ _ hv hw
        exact V.mul_mem _ _ hv hw
    let j : A →+* V := A.val.toRingHom.codRestrict V.toSubring hinc
    have hj (r : R) : j (algebraMap R A r) = g (algebraMap R S r) := by
      apply Subtype.ext
      change algebraMap R K r = algebraMap S K (algebraMap R S r)
      exact IsScalarTower.algebraMap_apply R S K r
    have hsum : (1 : V) = ∑ i, g (algebraMap R S (m 0 i)) * j (y i) := by
      have he : (1 : A) = ∑ i, m 0 i • y i := hy 0
      have he' := congrArg j he
      simpa only [map_one, map_sum, Algebra.smul_def, map_mul, hj] using he'
    obtain ⟨i, hi⟩ : ∃ i, IsUnit (algebraMap R S (m 0 i)) := by
      by_contra hn
      push_neg at hn
      have hmem : (1 : V) ∈ IsLocalRing.maximalIdeal V := by
        rw [hsum]
        apply Ideal.sum_mem
        intro i _
        apply Ideal.mul_mem_right
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        exact fun h => hn i (IsUnit.of_map g _ h)
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
      exact hmem isUnit_one
    obtain ⟨d, hd⟩ := isUnit_iff_exists_inv.mp hi
    have hm' : a * m 0 i = b * m 1 i := by
      have h := hm i
      simp [Fin.sum_univ_two, c] at h
      exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h)
    have hmk : algebraMap R K (m 0 i) * u = algebraMap R K (m 1 i) := by
      apply mul_left_cancel₀ hbK
      calc
        algebraMap R K b * (algebraMap R K (m 0 i) * u) =
          algebraMap R K (a * m 0 i) := by rw [map_mul, ← hab']; ring
        _ = algebraMap R K (b * m 1 i) := by rw [hm']
        _ = _ := map_mul _ _ _
    refine ⟨d * algebraMap R S (m 1 i), ?_⟩
    have hdK : algebraMap R K (m 0 i) * algebraMap S K d = 1 := by
      simpa only [map_mul, map_one, ← IsScalarTower.algebraMap_apply R S K] using
        congrArg (algebraMap S K) hd
    rw [map_mul, ← IsScalarTower.algebraMap_apply R S K, ← hmk]
    calc
      algebraMap S K d * (algebraMap R K (m 0 i) * u) =
        (algebraMap R K (m 0 i) * algebraMap S K d) * u := by ring
      _ = u := by rw [hdK, one_mul]
  apply (ValuationRing.iff_isInteger_or_isInteger S K).2
  intro u
  exact (V.mem_or_inv_mem u).imp (hint u) (hint u⁻¹)
