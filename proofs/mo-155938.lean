import OMAStatements.S_mo_155938

noncomputable section
open scoped nonZeroDivisors
namespace OMA.S_mo_155938.OrderIdele
section Power
open scoped nonZeroDivisors Pointwise
variable {R : Type} [CommRing R] [IsDomain R] [Ring.HasFiniteQuotients R]
  (m : MaximalSpectrum R)

omit [IsDomain R] in
lemma outsideUnit {s : R} (h : s ∉ m.asIdeal) : IsUnit (algebraMap R (B m) s) := by
  obtain ⟨y, i, hi, e⟩ := m.isMaximal.exists_inv h
  have := AdicCompletion.isAdicComplete_self m.asIdeal m.asIdeal.fg_of_isNoetherianRing
  apply isUnit_of_mul_isUnit_right (x := algebraMap R (B m) y)
  apply Ideal.isUnit_of_sub_one_mem_jacobson_bot
  apply IsAdicComplete.le_jacobson_bot (m.asIdeal.map (algebraMap R (B m)))
  have eq : y * s - 1 = -i := by rw [← e]; abel
  rw [← map_mul, ← map_one (algebraMap R (B m)), ← map_sub, eq]
  exact Ideal.mem_map_of_mem _ (m.asIdeal.neg_mem hi)

omit [IsDomain R] in
lemma localPower {d : R} (hd : d ≠ 0) :
    ∃ n : ℕ, ∃ t : R, t ∉ m.asIdeal ∧ ∀ x ∈ m.asIdeal ^ n, d ∣ t*x := by
  let D := Ideal.span ({d} : Set R)
  obtain ⟨n, k, hnk, he⟩ :=
    (Ring.HasFiniteQuotients.finite_setOfPred_mem d hd).exists_lt_map_eq_of_forall_mem
      (f := fun n : ℕ => D ⊔ m.asIdeal ^ n)
      (fun _ => show d ∈ D ⊔ _ from Ideal.mem_sup_left (Ideal.subset_span (Set.mem_singleton d)))
  have hl : m.asIdeal ^ n ≤ D ⊔ m.asIdeal • (m.asIdeal ^ n : Ideal R) := by
    rw [Ideal.smul_eq_mul, ← pow_succ']
    exact (le_sup_right : m.asIdeal ^ n ≤ D ⊔ m.asIdeal ^ n).trans
      (he.le.trans (sup_le_sup_left (Ideal.pow_le_pow_right hnk) _))
  obtain ⟨t, ht, hle⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (m.asIdeal ^ n : Ideal R).fg_of_isNoetherianRing le_rfl hl
  refine ⟨n, t, ?_, fun x hx => Ideal.mem_span_singleton.mp
    (hle (Submodule.smul_mem_pointwise_smul x t _ hx))⟩
  intro h
  apply m.isMaximal.isPrime.one_notMem
  simpa using m.asIdeal.sub_mem h ht

lemma completionInj : Function.Injective (algebraMap (B m) (C m)) := by
  apply IsLocalization.injective (M := Algebra.algebraMapSubmonoid (B m) R⁰)
  rintro _ ⟨r, hr, rfl⟩
  apply mem_nonZeroDivisors_iff_left.mpr
  intro x hx
  exact (smul_eq_zero_iff_right (nonZeroDivisors.ne_zero hr)).mp
    (show r • x = 0 by rw [Algebra.smul_def]; exact hx)

lemma localCriterion (x : FractionRing R) :
    embed m x ∈ (algebraMap (B m) (C m)).range ↔
      ∃ s : R, s ∉ m.asIdeal ∧ s • x ∈ (1 : Submodule R (FractionRing R)) := by
  have he (r : R) : embed m (algebraMap R (FractionRing R) r) =
      algebraMap (B m) (C m) (algebraMap R (B m) r) := by
    rw [embed, IsLocalization.lift_eq, IsScalarTower.algebraMap_apply R (B m) (C m)]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj R⁰ x
    change x * algebraMap R (FractionRing R) (b : R) = algebraMap R (FractionRing R) a at hab
    have e : y * algebraMap R (B m) (b : R) = algebraMap R (B m) a := by
      apply completionInj m
      rw [map_mul, hy, ← he, ← he, ← map_mul, hab]
    obtain ⟨n, t, ht, h⟩ := localPower m (nonZeroDivisors.ne_zero b.property)
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ m.asIdeal n y)
    have heq : a - w * (b : R) ∈ m.asIdeal ^ n := by
      apply Ideal.Quotient.eq.mp
      rw [map_mul, hw, ← AdicCompletion.evalₐ_of, ← AdicCompletion.evalₐ_of,
        ← map_mul]
      exact congrArg (AdicCompletion.evalₐ m.asIdeal n) e.symm
    obtain ⟨u, hu⟩ := h _ heq
    refine ⟨t, ht, Submodule.mem_one.mpr ⟨u + t*w, ?_⟩⟩
    have e' : (u + t*w) * (b : R) = t * a := by
      linear_combination -hu
    apply mul_right_cancel₀ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property)
    rw [Algebra.smul_def, mul_assoc (algebraMap R (FractionRing R) t), hab,
      ← map_mul, ← map_mul, e']
  · rintro ⟨s, hs, hx⟩
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp hx
    obtain ⟨u, hu⟩ := outsideUnit m hs
    refine ⟨(↑u⁻¹ : B m) * algebraMap R (B m) a, ?_⟩
    rw [map_mul, ← he, ha, Algebra.smul_def, map_mul, he, ← hu,
      ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

end Power

section LocalApproximation

variable {R : Type} [CommRing R] [IsDomain R] [Ring.HasFiniteQuotients R]
  (m : MaximalSpectrum R)

omit [IsDomain R] in
private lemma approximateMod (x : B m) {d : R} (hd : d ≠ 0) :
    ∃ a : R, ∃ w ∈ m.asIdeal.map (algebraMap R (B m)),
      algebraMap R (B m) d * w = algebraMap R (B m) a - x := by
  obtain ⟨n, t, ht, ht'⟩ := localPower m hd
  have hle : (m.asIdeal ^ n).map (algebraMap R (B m)) ≤
      Ideal.span {algebraMap R (B m) d} := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    rw [Ideal.mem_comap, Ideal.mem_span_singleton]
    apply (outsideUnit m ht).dvd_mul_left.mp
    rw [← map_mul]
    exact map_dvd (algebraMap R (B m)) (ht' r hr)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val (n + 1))
  refine ⟨a, Ideal.mem_span_singleton_mul.mp ?_⟩
  have hmem : algebraMap R (B m) a - x ∈
      (m.asIdeal ^ (n + 1)).map (algebraMap R (B m)) := by
    rw [← Submodule.restrictScalars_mem R, ← Ideal.smul_top_eq_map,
      AdicCompletion.pow_smul_top_eq_ker_eval m.asIdeal.fg_of_isNoetherianRing,
      LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact ha
  rw [pow_succ, Ideal.map_mul] at hmem
  exact Ideal.mul_mono_left hle hmem

lemma localApprox (z : (C m)ˣ) :
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ ∃ u : (B m)ˣ,
      algebraMap R (C m) a =
      algebraMap R (C m) b * (z : C m) * algebraMap (B m) (C m) u := by
  rcases subsingleton_or_nontrivial (C m) with h | h
  · exact ⟨1, 1, one_ne_zero, one_ne_zero, 1, Subsingleton.elim _ _⟩
  obtain ⟨x, y, s, hx, hy⟩ := IsLocalization.surj₂ (Algebra.algebraMapSubmonoid (B m) R⁰)
    (C m) (z : C m) (↑z⁻¹ : C m)
  have hs := IsLocalization.map_units (C m) s
  obtain ⟨b, hb, hbs⟩ := s.property
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have eqb : algebraMap (B m) (C m) ↑s = algebraMap R (C m) b := by
    rw [← hbs, ← IsScalarTower.algebraMap_apply R (B m) (C m)]
  rw [eqb] at hx hy hs
  obtain ⟨a, w, hw, ha⟩ := approximateMod m x (mul_ne_zero hb' hb')
  have := AdicCompletion.isAdicComplete_self m.asIdeal m.asIdeal.fg_of_isNoetherianRing
  obtain ⟨u, hu⟩ := Ideal.mem_jacobson_bot.mp
    (IsAdicComplete.le_jacobson_bot (m.asIdeal.map (algebraMap R (B m))) hw) y
  have e : algebraMap R (C m) a =
      algebraMap R (C m) b * (z : C m) * algebraMap (B m) (C m) u := by
    rw [IsScalarTower.algebraMap_apply R (B m) (C m) a, sub_eq_iff_eq_add.mp ha.symm,
      hu]
    simp only [map_add, map_mul, map_one, ← hx, ← hy,
      ← IsScalarTower.algebraMap_apply R (B m) (C m)]
    linear_combination -(algebraMap R (C m) b)^2 * algebraMap (B m) (C m) w * z.val_inv
  refine ⟨a, b, ?_, hb', u, e⟩
  intro h
  rw [h, map_zero] at e
  exact ((hs.mul z.isUnit).mul (u.isUnit.map (algebraMap (B m) (C m)))).ne_zero e.symm

end LocalApproximation

section
open scoped nonZeroDivisors
open Filter
variable {R : Type} [CommRing R] [IsDomain R] [Ring.HasFiniteQuotients R]

private lemma almostContainsOne (I : (Submodule R (FractionRing R))ˣ) :
    ∀ᶠ m : MaximalSpectrum R in cofinite, ∃ s : R, s ∉ m.asIdeal ∧
      s • (1 : FractionRing R) ∈ I.val := by
  obtain ⟨x, hx, hx0⟩ := I.val.ne_bot_iff.mp I.ne_zero
  obtain ⟨⟨a,b⟩, hab⟩ := IsLocalization.surj R⁰ x
  change x * algebraMap R (FractionRing R) (b : R) = algebraMap R (FractionRing R) a at hab
  have ha : a ≠ 0 := by
    intro h
    rw [h, map_zero] at hab
    exact mul_ne_zero hx0 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property) hab
  have hi : Function.Injective (MaximalSpectrum.asIdeal (R := R)) :=
    fun _ _ h => MaximalSpectrum.ext h
  have hf : {m : MaximalSpectrum R | a ∈ m.asIdeal}.Finite :=
    (Ring.HasFiniteQuotients.finite_setOfPred_mem a ha).preimage hi.injOn
  filter_upwards [hf.eventually_cofinite_notMem] with m hm
  refine ⟨a, hm, ?_⟩
  rw [Algebra.smul_def, mul_one, ← hab, mul_comm, ← Algebra.smul_def]
  exact I.val.smul_mem _ hx

lemma generators (I : (Submodule R (FractionRing R))ˣ) :
    ∃ f : MaximalSpectrum R → (FractionRing R)ˣ, (∀ᶠ m in Filter.cofinite, f m = 1) ∧
      ∀ m, (∃ s : R, s ∉ m.asIdeal ∧ s • (f m).val ∈ I.val) ∧
           (∃ t : R, t ∉ m.asIdeal ∧ t • ((f m)⁻¹).val ∈ (I⁻¹).val) := by
  classical
  let P (m : MaximalSpectrum R) (u : (FractionRing R)ˣ) :=
    (∃ s : R, s ∉ m.asIdeal ∧ s • u.val ∈ I.val) ∧
    (∃ t : R, t ∉ m.asIdeal ∧ t • (u⁻¹).val ∈ (I⁻¹).val)
  have hmul : I.val * (I⁻¹).val = 1 := I.mul_inv
  have hp : ∀ m, ∃ u, P m u := by
    intro m
    have hex : ∃ x ∈ I.val, ∃ y ∈ (I⁻¹).val,
        x * y ∉ IsLocalization.coeSubmodule (FractionRing R) m.asIdeal := by
      by_contra! h
      have hl := Submodule.mul_le.mpr h
      rw [hmul, ← IsLocalization.coeSubmodule_top (FractionRing R) (R := R)] at hl
      exact m.isMaximal.ne_top (top_unique (IsFractionRing.coeSubmodule_le_coeSubmodule.mp hl))
    obtain ⟨x, hx, y, hy, hxy⟩ := hex
    have hx0 : x ≠ 0 := by
      intro e
      rw [e, zero_mul] at hxy
      exact hxy (Submodule.zero_mem _)
    have hr := Submodule.mul_mem_mul hx hy
    rw [hmul, Submodule.mem_one] at hr
    obtain ⟨t, ht⟩ := hr
    refine ⟨Units.mk0 x hx0, ⟨1, m.isMaximal.isPrime.one_notMem, ?_⟩, t,
      fun h => hxy ⟨t, h, ht⟩, ?_⟩
    · simpa using hx
    · change t • x⁻¹ ∈ (I⁻¹).val
      rw [Algebra.smul_def, ht, mul_comm x y, mul_inv_cancel_right₀ hx0]
      exact hy
  choose g hg using hp
  refine ⟨fun m => if P m 1 then 1 else g m, ?_, ?_⟩
  · filter_upwards [almostContainsOne I, almostContainsOne I⁻¹] with m h k
    have hP : P m 1 := ⟨h, by simpa using k⟩
    exact if_pos hP
  · intro m
    change P m (if P m 1 then 1 else g m)
    split
    · assumption
    · exact hg m
end

variable {R : Type} [CommRing R] [IsDomain R] [Ring.HasFiniteQuotients R]
open Filter

omit [IsDomain R] [Ring.HasFiniteQuotients R] in
lemma globalMem (I : Submodule R (FractionRing R)) (x : FractionRing R)
    (h : ∀ m : MaximalSpectrum R, ∃ s : R, s ∉ m.asIdeal ∧ s • x ∈ I) : x ∈ I := by
  let J : Ideal R := I.comap (LinearMap.toSpanSingleton R _ x)
  suffices J = ⊤ by
    have hx : (1 : R) • x ∈ I := J.eq_top_iff_one.mp this
    simpa using hx
  by_contra hn
  obtain ⟨M, hM, hle⟩ := J.exists_le_maximal hn
  obtain ⟨s, hs, hmem⟩ := h ⟨M,hM⟩
  exact hs (hle hmem)

abbrev IntRing (m : MaximalSpectrum R) := (algebraMap (B m) (C m)).range

lemma clearAt (m n : MaximalSpectrum R) (hne : n ≠ m) (x : C n) :
    ∃ s : R, s ∉ m.asIdeal ∧ algebraMap R (C n) s * x ∈ IntRing n := by
  obtain ⟨⟨a,b⟩, e⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid (B n) R⁰) x
  obtain ⟨d,hd,ed⟩ := b.property
  change x * algebraMap (B n) (C n) b.val = algebraMap (B n) (C n) a at e
  rw [← ed] at e
  obtain ⟨k,t,ht,hh⟩ := localPower n (nonZeroDivisors.ne_zero hd)
  have hp : ¬ n.asIdeal ^ k ≤ m.asIdeal := by
    intro h
    exact m.isMaximal.ne_top ((sup_eq_right.mpr h).symm.trans
      (Ideal.pow_sup_eq_top (n.isMaximal.coprime_of_ne m.isMaximal
        (fun he => hne (MaximalSpectrum.ext he)))))
  obtain ⟨s,hs,hsm⟩ := SetLike.not_le_iff_exists.mp hp
  obtain ⟨r,hr⟩ := hh s hs
  have hdiv : algebraMap R (B n) d ∣ algebraMap R (B n) s := by
    apply (outsideUnit n ht).dvd_mul_left.mp
    rw [← map_mul, hr, map_mul]
    exact dvd_mul_right _ _
  obtain ⟨w, hw⟩ := hdiv
  refine ⟨s,hsm,a*w, ?_⟩
  rw [map_mul, ← e, IsScalarTower.algebraMap_apply R (B n) (C n) s, hw, map_mul]
  ring

def ratio (z : ideles R) (x : FractionRing R) (m : MaximalSpectrum R) :=
  embed m x * ((z.val m)⁻¹).val

omit [IsDomain R] [Ring.HasFiniteQuotients R] in
lemma scaleRatio (z : ideles R) (x : FractionRing R) (m : MaximalSpectrum R) (s : R) :
    ratio z (s • x) m = algebraMap R (C m) s * ratio z x m := by
  rw [ratio, Algebra.smul_def, map_mul, embed, IsLocalization.lift_eq, mul_assoc]
  rfl

omit [IsDomain R] [Ring.HasFiniteQuotients R] in
lemma scaleInt (m : MaximalSpectrum R) (x : C m) (hx : x ∈ IntRing m) (s : R) :
    algebraMap R (C m) s * x ∈ IntRing m := by
  rw [IsScalarTower.algebraMap_apply R (B m) (C m)]
  exact (IntRing m).mul_mem ⟨_,rfl⟩ hx

def lattice (z : ideles R) : Submodule R (FractionRing R) where
  carrier := {x | ∀ m, ratio z x m ∈ IntRing m}
  zero_mem' := fun m => by simp [ratio]
  add_mem' := by
    intro x y hx hy m
    simpa only [ratio, map_add, add_mul] using (IntRing m).add_mem (hx m) (hy m)
  smul_mem' := by
    intro s x hx m
    rw [scaleRatio]
    exact scaleInt m _ (hx m) s

lemma aeRatio (z : ideles R) (x : FractionRing R) :
    ∀ᶠ m in cofinite, ratio z x m ∈ IntRing m := by
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj R⁰ x
  change x * algebraMap R (FractionRing R) b.val = algebraMap R (FractionRing R) a at e
  have hf : {m : MaximalSpectrum R | b.val ∈ m.asIdeal}.Finite :=
    (Ring.HasFiniteQuotients.finite_setOfPred_mem _ (nonZeroDivisors.ne_zero b.property)).preimage
      (show Function.Injective (MaximalSpectrum.asIdeal (R := R)) from
        fun _ _ h => MaximalSpectrum.ext h).injOn
  have hz : ∀ᶠ m in cofinite, z.val m ∈ integralUnits m := z.property
  filter_upwards [hf.eventually_cofinite_notMem, hz] with m hm hu
  obtain ⟨u,eu⟩ := (integralUnits m).inv_mem hu
  unfold ratio
  refine (IntRing m).mul_mem ?_ ⟨u.val, congrArg Units.val eu⟩
  apply (localCriterion m x).mpr
  exact ⟨b.val,hm,Submodule.mem_one.mpr ⟨a,by rw [Algebra.smul_def, mul_comm, e]⟩⟩

lemma patch (z : ideles R) (x : FractionRing R) (m : MaximalSpectrum R)
    (hx : ratio z x m ∈ IntRing m) : ∃ s : R, s ∉ m.asIdeal ∧ s • x ∈ lattice z := by
  classical
  have hf := eventually_cofinite.mp (aeRatio z x)
  let S := hf.toFinset
  have H : ∀ n ∈ S, ∃ s : R, s ∉ m.asIdeal ∧
      algebraMap R (C n) s * ratio z x n ∈ IntRing n := by
    intro n hn
    exact clearAt m n (by rintro rfl; exact (hf.mem_toFinset.mp hn) hx) _
  choose! f h g using H
  refine ⟨∏ n ∈ S, f n, ?_, ?_⟩
  · rw [Ideal.IsPrime.prod_mem_iff]
    exact fun ⟨n, hn, hh⟩ => h n hn hh
  intro n
  rw [scaleRatio]
  by_cases hn : n ∈ S
  · rw [← Finset.prod_erase_mul _ _ hn, map_mul, mul_assoc]
    exact scaleInt n _ (g n hn) _
  exact scaleInt n _ (by by_contra e; exact hn (hf.mem_toFinset.mpr e)) _

lemma rep (m : MaximalSpectrum R) (z : (C m)ˣ) :
    ∃ x : (FractionRing R)ˣ, diag m x / z ∈ integralUnits m := by
  obtain ⟨a,b,ha,hb,u,e⟩ := localApprox m z
  let j := algebraMap R (FractionRing R)
  have hj : Function.Injective j := IsFractionRing.injective R _
  let x := Units.mk0 (j a / j b) (div_ne_zero ((map_ne_zero_iff j hj).mpr ha)
    ((map_ne_zero_iff j hj).mpr hb))
  refine ⟨x,u,?_⟩
  rw [eq_div_iff_mul_eq']
  apply Units.ext
  change algebraMap (B m) (C m) u.val * z.val = embed m (j a / j b)
  have h : IsUnit (embed m (j b)) :=
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff j hj).mpr hb)).map _
  apply h.mul_right_cancel
  rw [← map_mul, div_mul_cancel₀ _ ((map_ne_zero_iff j hj).mpr hb)]
  unfold j embed
  rw [IsLocalization.lift_eq, IsLocalization.lift_eq, e]
  ring

omit [IsDomain R] [Ring.HasFiniteQuotients R] in
lemma ratioUnit (z : ideles R) (a : (FractionRing R)ˣ) (m : MaximalSpectrum R)
    (h : diag m a / z.val m ∈ integralUnits m) : ratio z a.val m ∈ IntRing m := by
  obtain ⟨u,hu⟩ := h
  rw [div_eq_mul_inv] at hu
  exact ⟨u.val,congrArg Units.val hu⟩

omit [IsDomain R] [Ring.HasFiniteQuotients R] in
lemma lattice_mul (z w : ideles R) : lattice z * lattice w ≤ lattice (z*w) := by
  apply Submodule.mul_le.mpr
  intro x hx y hy m
  have e : ratio (z*w) (x*y) m = ratio z x m * ratio w y m := by
    change embed m (x*y) * ((z.val m * w.val m)⁻¹).val = _
    rw [map_mul, mul_inv, Units.val_mul, ratio, ratio]
    ring
  rw [e]
  exact (IntRing m).mul_mem (hx m) (hy m)

lemma lattice_one : lattice (1 : ideles R) = 1 := by
  apply le_antisymm
  · intro x hx
    apply globalMem
    intro m
    apply (localCriterion m x).mp
    simpa [ratio] using (show ratio 1 x m ∈ IntRing m from hx m)
  · apply Submodule.one_le.mpr
    intro m
    simp [ratio]

lemma lattice_inv (z : ideles R) : lattice z * lattice z⁻¹ = 1 := by
  apply le_antisymm
  · simpa only [mul_inv_cancel, lattice_one] using lattice_mul z z⁻¹
  apply Submodule.one_le.mpr
  apply globalMem
  intro m
  obtain ⟨a,ha⟩ := rep m (z.val m)
  obtain ⟨s,hs,hx⟩ := patch z a.val m (ratioUnit z a m ha)
  have hi : diag m a⁻¹ / (z⁻¹).val m ∈ integralUnits m := by
    change diag m a⁻¹ / (z.val m)⁻¹ ∈ _
    rw [map_inv, inv_div_inv, ← inv_div]
    exact (integralUnits m).inv_mem ha
  obtain ⟨t,ht,hy⟩ := patch z⁻¹ _ m (ratioUnit _ _ _ hi)
  refine ⟨s*t, fun h => (m.isMaximal.isPrime.mem_or_mem h).elim hs ht, ?_⟩
  simpa only [smul_mul_assoc, mul_smul_comm, Units.mul_inv, smul_smul, mul_comm t s] using
    Submodule.mul_mem_mul hx hy

abbrev Ideals (R : Type) [CommRing R] [IsDomain R] := (Submodule R (FractionRing R))ˣ

omit [Ring.HasFiniteQuotients R] in
lemma eqUnits (I J : Ideals R) (h : I.val ≤ J.val) (k : (I⁻¹).val ≤ (J⁻¹).val) : I = J := by
  apply Units.ext
  apply le_antisymm h
  calc
    J.val = J.val * (I⁻¹).val * I.val := by rw [mul_assoc, Units.inv_mul, mul_one]
    _ ≤ J.val * (J⁻¹).val * I.val := by gcongr
    _ = I.val := by rw [Units.mul_inv, one_mul]

def toIdeal : ideles R →* Ideals R where
  toFun z := ⟨lattice z, lattice z⁻¹, lattice_inv z, by rw [mul_comm, lattice_inv]⟩
  map_one' := Units.ext lattice_one
  map_mul' z w := by
    symm
    apply eqUnits
    · exact lattice_mul z w
    · change lattice w⁻¹ * lattice z⁻¹ ≤ lattice (z*w)⁻¹
      rw [mul_inv_rev]
      exact lattice_mul _ _

lemma incl (z : ideles R) (I : Ideals R)
    (h : ∀ m : MaximalSpectrum R, ∃ a : (FractionRing R)ˣ, z.val m = diag m a ∧
      ∃ t : R, t ∉ m.asIdeal ∧ t • (a⁻¹).val ∈ (I⁻¹).val) :
    I.val ≤ lattice z := by
  intro x hx m
  obtain ⟨a,e,t,ht,hy⟩ := h m
  rw [ratio, e, ← map_inv]
  change embed m x * embed m (a⁻¹).val ∈ _
  rw [← map_mul, localCriterion]
  refine ⟨t,ht,?_⟩
  rw [← mul_smul_comm, ← I.mul_inv]
  exact Submodule.mul_mem_mul hx hy

lemma onto : Function.Surjective (toIdeal (R := R)) := by
  intro I
  obtain ⟨f,hf,h⟩ := generators I
  let z : ideles R := ⟨fun m => diag m (f m), by
    change ∀ᶠ m in cofinite, diag m (f m) ∈ integralUnits m
    filter_upwards [hf] with m hm
    rw [hm,map_one]
    exact (integralUnits m).one_mem⟩
  refine ⟨z, (eqUnits I (toIdeal z) (incl z I fun m => ⟨f m,rfl,(h m).2⟩) ?_).symm⟩
  apply incl z⁻¹ I⁻¹
  intro m
  refine ⟨(f m)⁻¹, (map_inv _ _).symm, ?_⟩
  rw [inv_inv, inv_inv]
  exact (h m).1

def toPic : ideles R →* CommRing.Pic R :=
  (Submodule.unitsToPic R (FractionRing R)).comp toIdeal

lemma picSurj : Function.Surjective (toPic (R := R)) := by
  have h : Function.Surjective (Submodule.unitsToPic R (FractionRing R)) := by
    rw [← MonoidHom.range_eq_top, Submodule.range_unitsToPic, CommRing.relPic_eq_top]
  exact h.comp onto

lemma unitCheck (m : MaximalSpectrum R) (v : (C m)ˣ)
    (h : v.val ∈ IntRing m) (k : (v⁻¹).val ∈ IntRing m) : v ∈ integralUnits m := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  have e : a*b = 1 := completionInj m (by rw [map_mul, ha, hb, Units.mul_inv, map_one])
  exact ⟨⟨a,b,e,by rw [mul_comm,e]⟩, Units.ext ha⟩

abbrev princ := Units.map (Submodule.spanSingleton R (A := FractionRing R)).toMonoidHom

omit [IsDomain R] [Ring.HasFiniteQuotients R] in
lemma princMem (a : (FractionRing R)ˣ) : a.val ∈ (princ a).val :=
  Submodule.subset_span (Set.mem_singleton a.val)

lemma kerPic : (toPic (R := R)).ker = principalTimesUnits R := by
  ext z
  change toIdeal z ∈ (Submodule.unitsToPic R (FractionRing R)).ker ↔
    ∃ a : (FractionRing R)ˣ, ∀ m, diag m a / z.val m ∈ integralUnits m
  rw [Submodule.ker_unitsToPic]
  constructor
  · rintro ⟨a,ha⟩
    change princ a = toIdeal z at ha
    have hx := princMem a
    have hy := princMem a⁻¹
    rw [ha] at hx
    rw [map_inv,ha] at hy
    refine ⟨a, fun m => ?_⟩
    rw [div_eq_mul_inv]
    apply unitCheck
    · exact (show a.val ∈ lattice z from hx) m
    · rw [mul_inv, inv_inv, ← map_inv]
      have h := (show (a⁻¹).val ∈ lattice z⁻¹ from hy) m
      change embed m (a⁻¹).val * (((z.val m)⁻¹)⁻¹).val ∈ IntRing m at h
      rw [inv_inv] at h
      exact h
  · rintro ⟨a,ha⟩
    refine ⟨a,eqUnits (princ a) (toIdeal z) ?_ ?_⟩
    · change Submodule.span R {a.val} ≤ lattice z
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr fun m => ratioUnit z a m (ha m)
    · rw [← map_inv]
      change Submodule.span R {(a⁻¹).val} ≤ lattice z⁻¹
      apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      intro m
      apply ratioUnit
      change diag m a⁻¹ / (z.val m)⁻¹ ∈ _
      rw [map_inv, inv_div_inv, ← inv_div]
      exact (integralUnits m).inv_mem (ha m)

end OMA.S_mo_155938.OrderIdele
open OMA.S_mo_155938.OrderIdele

theorem OMA.solution : type_of% @OMA.S_mo_155938.main := by
  intro R _ _ _ _
  rw [← kerPic]
  exact ⟨QuotientGroup.quotientKerEquivOfSurjective toPic picSurj⟩
