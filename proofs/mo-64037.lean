import OMAStatements.S_mo_64037

open OMA.S_mo_64037 MvPolynomial IsLocalRing

namespace OMA.P_mo_64037

lemma form (k : Type) [Field k] :
    chartMap k (eqX k) = ∑ i : Fin 3, X (Sum.inl i) * (1 - X (Sum.inr i)) := by
  simp only [chartMap, eqX, map_sub, map_sum, aeval_X, Sum.elim_inl, Sum.elim_inr]
  simp_rw [mul_sub, mul_one, mul_comm (X (Sum.inr _))]
  rw [Finset.sum_sub_distrib]

lemma value (k : Type) [Field k] (j : Fin 3) :
    eval (fun a : Fin 3 ⊕ Fin 3 => if a = Sum.inl j then (1 : k) else 0)
      (chartMap k (eqX k)) = 1 := by
  classical
  rw [form]
  simp [Finset.sum_ite_eq']

lemma not_dvd (k : Type) [Field k] (i : Fin 3) :
    ¬ X (Sum.inl i) ∣ chartMap k (eqX k) := by
  classical
  let j : Fin 3 := if i = 0 then 1 else 0
  have hij : i ≠ j := by
    by_cases h : i = 0
    · simp [j, h]
    · simp [j, h]
  rintro ⟨v, hv⟩
  have h := congrArg (eval (fun a : Fin 3 ⊕ Fin 3 =>
    if a = Sum.inl j then (1 : k) else 0)) hv
  rw [value] at h
  simp [hij] at h

lemma sat (k : Type) [Field k] :
    strictIdeal k = Ideal.span {chartMap k (eqX k)} := by
  classical
  let f := chartMap k (eqX k)
  have cancelX (i : Fin 3) (v : Chart k) :
      f ∣ X (Sum.inl i) * v → f ∣ v := by
    intro h
    rcases (dvd_X_mul_iff.mp h) with h | h
    · exact h
    · exact (not_dvd k i h.1).elim
  have cancelProd (s : Finset (Fin 3)) (v : Chart k) :
      f ∣ (∏ i ∈ s, X (Sum.inl i)) * v → f ∣ v := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, mul_assoc]
      exact fun h => ih (cancelX i _ h)
  have cancelPow (n : ℕ) (v : Chart k) :
      f ∣ exc k ^ n * v → f ∣ v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact fun h => ih (cancelProd Finset.univ _ h)
  apply le_antisymm
  · intro v hv
    change algebraMap (Chart k) (Localization.Away (exc k)) v ∈
      (Ideal.span {f}).map (algebraMap (Chart k) (Localization.Away (exc k))) at hv
    obtain ⟨m, hm, hmv⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers (exc k)) (Localization.Away (exc k)) (Ideal.span {f}) v).mp hv
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff m (exc k)).mp hm
    exact Ideal.mem_span_singleton.mpr (cancelPow n v (Ideal.mem_span_singleton.mp hmv))
  · exact Ideal.le_comap_map

lemma square (k : Type) [Field k] :
    strictIdeal k ≤ pt k ^ 2 := by
  rw [sat, Ideal.span_singleton_le_iff_mem, form, pow_two]
  apply Ideal.sum_mem
  intro i hi
  apply Ideal.mul_mem_mul
  · change eval _ _ = 0
    simp
  · change eval _ _ = 0
    simp

lemma liftRank {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≤ maximalIdeal R ^ 2) [IsLocalRing (R ⧸ I)]
    [IsNoetherianRing (R ⧸ I)] :
    (maximalIdeal R).spanFinrank ≤ (maximalIdeal (R ⧸ I)).spanFinrank := by
  classical
  let m := maximalIdeal R
  let q := Ideal.Quotient.mk I
  have hm : m.map q = maximalIdeal (R ⧸ I) :=
    map_maximalIdeal_of_surjective q Ideal.Quotient.mk_surjective
  let N := maximalIdeal (R ⧸ I)
  let S := N.generators
  have hs : Ideal.span S = N := N.span_generators
  have hSf : S.Finite := Submodule.FG.finite_generators N.fg_of_isNoetherianRing
  have hsurj : Set.SurjOn q (m : Set R) S := by
    intro x hx
    have hx' : x ∈ m.map q := by
      rw [hm]
      change x ∈ N
      rw [← hs]
      exact Ideal.subset_span hx
    exact Ideal.mem_image_of_mem_map_of_surjective q Ideal.Quotient.mk_surjective hx'
  obtain ⟨T, hTm, hinj, hTS⟩ := hsurj.exists_subset_injOn_image_eq
  have ht : Ideal.span T ≤ m := Ideal.span_le.mpr hTm
  have hmap : (Ideal.span T).map q = m.map q := by
    rw [Ideal.map_span, hTS, hs, hm]
  have hI' : I ≤ m := hI.trans (Ideal.pow_le_self two_ne_zero)
  have heq : m = Ideal.span T ⊔ I := by
    have h := congrArg (Ideal.comap q) hmap
    rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hI'] at h
    exact h.symm
  have hgen : m ≤ Ideal.span T := by
    apply Submodule.le_of_le_smul_of_le_jacobson_bot m.fg_of_isNoetherianRing
      (IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top).ge
    rw [Ideal.smul_eq_mul, ← pow_two]
    exact heq.le.trans (sup_le_sup_left hI _)
  have hTf : T.Finite := (hTS ▸ hSf).of_finite_image hinj
  calc
    m.spanFinrank = (Ideal.span T).spanFinrank := congrArg Submodule.spanFinrank (le_antisymm hgen ht)
    _ ≤ T.ncard := Submodule.spanFinrank_span_le_ncard_of_finite hTf
    _ = S.ncard := hTS ▸ hinj.ncard_image.symm
    _ = N.spanFinrank := Submodule.FG.generators_ncard N.fg_of_isNoetherianRing

lemma singular {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] (I : Ideal R) (hI : I ≤ maximalIdeal R ^ 2)
    (x : R) (hx : x ≠ 0) (hi : x ∈ I) :
    ¬ IsRegularLocalRing (R ⧸ I) := by
  intro hr
  letI : IsLocalRing (R ⧸ I) := hr.toIsLocalRing
  have hd : ringKrullDim (R ⧸ I) + 1 ≤ ringKrullDim R :=
    ringKrullDim_succ_le_of_surjective (R := R) (S := R ⧸ I) (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective (mem_nonZeroDivisors_of_ne_zero hx)
      (Ideal.Quotient.eq_zero_iff_mem.mpr hi)
  have hl := liftRank I hI
  have hu := ringKrullDim_le_spanFinrank_maximalIdeal (R := R)
  have he := (isRegularLocalRing_iff (R ⧸ I)).mp hr
  rw [← he] at hd
  have hcast : (↑(maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤
      ↑(maximalIdeal (R ⧸ I)).spanFinrank := by exact_mod_cast hl
  have hh := hd.trans (hu.trans hcast)
  norm_cast at hh
  omega

end OMA.P_mo_64037

open OMA.P_mo_64037

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_mo_64037.main := by
  intro k _
  have hs := square k
  refine ⟨hs.trans (Ideal.pow_le_self two_ne_zero), ?_⟩
  let R := Localization.AtPrime (pt k)
  let I := (strictIdeal k).map (algebraMap (Chart k) R)
  have hI : I ≤ maximalIdeal R ^ 2 := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.map_mono hs
  let f := chartMap k (eqX k)
  have hf : f ≠ 0 := by
    intro h
    have hv := value k 0
    change eval _ f = 1 at hv
    rw [h, map_zero] at hv
    exact zero_ne_one hv
  have hf' : algebraMap (Chart k) R f ≠ 0 := by
    intro h
    apply hf
    exact (FaithfulSMul.algebraMap_injective (Chart k) R) (by simpa using h)
  have hi : algebraMap (Chart k) R f ∈ I :=
    Ideal.mem_map_of_mem _ (by rw [sat]; exact Ideal.mem_span_singleton_self f)
  exact singular I hI _ hf' hi
