import OMAStatements.S_mo_168464

/-!
We use the endomorphism ring modulo finite-rank maps suggested by Reyes in
<https://mathoverflow.net/questions/168464>. Split the standard basis into countably
many infinite blocks. The block inclusions and projections give a left and a right
generator for the countable product. The sequences of finite support form a
sub-bimodule whose finite subsets all generate proper sub-bimodules.
-/

namespace OMA.Mo168464

noncomputable section

private abbrev V := ℕ →₀ ℚ
private abbrev End := Module.End ℚ V

private def basis : Module.Basis ℕ ℚ V := Finsupp.basisSingleOne

private theorem not_finite_V : ¬ Module.Finite ℚ V := by
  intro h
  have : Finite ℕ := Module.Finite.finite_basis basis
  exact not_finite ℕ

private def finiteRank : TwoSidedIdeal End := by
  refine TwoSidedIdeal.mk' {f | Module.Finite ℚ (LinearMap.range f)} ?_ ?_ ?_ ?_ ?_
  · change Module.Finite ℚ (LinearMap.range (0 : End))
    rw [LinearMap.range_zero]
    infer_instance
  · intro f g hf hg
    have : Module.Finite ℚ (LinearMap.range f) := hf
    have : Module.Finite ℚ (LinearMap.range g) := hg
    exact Submodule.finiteDimensional_of_le (LinearMap.range_add_le f g)
  · intro f hf
    change Module.Finite ℚ (LinearMap.range (-f))
    rwa [LinearMap.range_neg]
  · intro f g hg
    have : Module.Finite ℚ (LinearMap.range g) := hg
    change Module.Finite ℚ (LinearMap.range (f.comp g))
    rw [LinearMap.range_comp]
    infer_instance
  · intro f g hf
    have : Module.Finite ℚ (LinearMap.range f) := hf
    exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range g f)

private abbrev Calkin := finiteRank.ringCon.Quotient

private def quotientMap : End →+* Calkin := finiteRank.ringCon.mk'

private theorem quotientMap_surjective : Function.Surjective quotientMap :=
  finiteRank.ringCon.mk'_surjective

private theorem quotientMap_eq_zero {f : End} :
    quotientMap f = 0 ↔ Module.Finite ℚ (LinearMap.range f) := by
  rw [← TwoSidedIdeal.mem_ker, quotientMap, TwoSidedIdeal.ker_ringCon_mk', finiteRank,
    TwoSidedIdeal.mem_mk']
  rfl

private instance : Nontrivial Calkin := by
  apply nontrivial_of_ne (1 : Calkin) 0
  intro h
  have hf : Module.Finite ℚ (LinearMap.range (1 : End)) :=
    quotientMap_eq_zero.mp (by simpa only [map_one] using h)
  rw [show (1 : End) = LinearMap.id from rfl, LinearMap.range_id] at hf
  exact not_finite_V (.of_fg_top (Module.Finite.iff_fg.mp hf))

/-- An infinite-rank endomorphism factors the identity through its range. -/
private theorem infinite_rank_factorization (f : End)
    (hf : ¬ Module.Finite ℚ (LinearMap.range f)) : ∃ a b : End, a * f * b = 1 := by
  have hdim : Module.rank ℚ V ≤ Module.rank ℚ (LinearMap.range f) := by
    simpa only [V, rank_finsupp_self', Cardinal.mk_nat] using
      (le_of_not_gt (mt Module.rank_lt_aleph0_iff.mp hf) :
        Cardinal.aleph0 ≤ Module.rank ℚ (LinearMap.range f))
  obtain ⟨u, hu⟩ := rank_le_iff_exists_linearMap.mp hdim
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have hfg : f.comp g = (LinearMap.range f).subtype :=
    LinearMap.ext fun x => congrArg Subtype.val (LinearMap.congr_fun hg x)
  obtain ⟨a, ha⟩ := ((LinearMap.range f).subtype.comp u).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Subtype.val_injective.comp hu))
  refine ⟨a, g.comp u, ?_⟩
  rw [mul_assoc]
  change a.comp (f.comp (g.comp u)) = LinearMap.id
  rwa [← LinearMap.comp_assoc u g f, hfg]

private instance : IsSimpleRing Calkin := by
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro hI
  obtain ⟨x, hx, hx0 : x ≠ 0⟩ :=
    SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr hI : ⊥ < I)
  obtain ⟨f, rfl⟩ := quotientMap_surjective x
  obtain ⟨a, b, hab⟩ := infinite_rank_factorization f (mt quotientMap_eq_zero.mpr hx0)
  have h := I.mul_mem_right (quotientMap a * quotientMap f) (quotientMap b)
    (I.mul_mem_left (quotientMap a) (quotientMap f) hx)
  rwa [← map_mul, ← map_mul, hab, map_one] at h

private def blockInclusion (i : ℕ) : End := basis.constr ℚ fun n => basis (Nat.pair i n)

private def blockProjection (i : ℕ) : End :=
  basis.constr ℚ fun n => if (Nat.unpair n).1 = i then basis (Nat.unpair n).2 else 0

private theorem blockProjection_inclusion (i j : ℕ) (v : V) :
    blockProjection i (blockInclusion j v) = if j = i then v else 0 := by
  have h : blockProjection i * blockInclusion j = if j = i then 1 else 0 := by
    apply basis.ext
    intro n
    change blockProjection i (blockInclusion j (basis n)) = _
    by_cases hji : j = i <;>
      simp [blockProjection, blockInclusion, Nat.unpair_pair, hji]
  rw [← Module.End.mul_apply, h]
  by_cases hji : j = i <;> simp [hji]

private theorem left_generator (x : ℕ → Calkin) :
    ∃ r : Calkin, ∀ i, r * quotientMap (blockInclusion i) = x i := by
  choose f hf using fun i => quotientMap_surjective (x i)
  let a : End := basis.constr ℚ fun n => f (Nat.unpair n).1 (basis (Nat.unpair n).2)
  refine ⟨quotientMap a, fun i => ?_⟩
  have h : a * blockInclusion i = f i := by
    apply basis.ext
    intro n
    change a (blockInclusion i (basis n)) = _
    simp [a, blockInclusion, Nat.unpair_pair]
  rw [← map_mul, h, hf]

private theorem right_generator (x : ℕ → Calkin) :
    ∃ r : Calkin, ∀ i, quotientMap (blockProjection i) * r = x i := by
  classical
  choose f hf using fun i => quotientMap_surjective (x i)
  -- The image of each basis vector has only finitely many block components.
  let a : End := basis.constr ℚ fun n =>
    ∑ j ∈ Finset.range (n + 1), blockInclusion j (f j (basis n))
  refine ⟨quotientMap a, fun i => ?_⟩
  rw [← map_mul, ← hf i, ← sub_eq_zero, ← map_sub, quotientMap_eq_zero]
  let d : End := blockProjection i * a - f i
  have hd (n : ℕ) : d (basis n) = if n < i then -(f i (basis n)) else 0 := by
    change blockProjection i (a (basis n)) - f i (basis n) = _
    simp only [a, Module.Basis.constr_basis, map_sum, blockProjection_inclusion,
      Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
    by_cases hn : i ≤ n
    · simp [hn, Nat.not_lt_of_ge hn]
    · simp [hn, Nat.lt_of_not_ge hn]
  let s : Finset V := (Finset.range i).image fun n => -(f i (basis n))
  change Module.Finite ℚ (LinearMap.range d)
  rw [← basis.constr_self ℚ d, basis.constr_range]
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℚ (s : Set V))
  apply Submodule.span_le.mpr
  rintro _ ⟨n, rfl⟩
  change d (basis n) ∈ Submodule.span ℚ (s : Set V)
  rw [hd]
  split_ifs with hn
  · exact Submodule.subset_span (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩)
  · exact Submodule.zero_mem _

private theorem finite_left : Module.Finite Calkin (ℕ → Calkin) := by
  apply Module.Finite.of_surjective
    (LinearMap.toSpanSingleton Calkin _ (fun i : ℕ => quotientMap (blockInclusion i)))
  intro x
  obtain ⟨r, hr⟩ := left_generator x
  exact ⟨r, funext hr⟩

private theorem finite_right : Module.Finite Calkinᵐᵒᵖ (ℕ → Calkin) := by
  apply Module.Finite.of_surjective
    (LinearMap.toSpanSingleton Calkinᵐᵒᵖ _ (fun i : ℕ => quotientMap (blockProjection i)))
  intro x
  obtain ⟨r, hr⟩ := right_generator x
  exact ⟨MulOpposite.op r, funext hr⟩

private def finiteSupport : Submodule Calkin (ℕ → Calkin) where
  carrier := {x | (Function.support x).Finite}
  zero_mem' := by simp
  add_mem' {x y} hx hy :=
    (hx.union hy).subset (Function.support_add x y)
  smul_mem' r x hx := hx.subset (Function.support_const_smul_subset r x)

private theorem finiteSupport_not_generated (T : Finset (ℕ → Calkin)) :
    S_mo_168464.bimodSpan (S := Calkin) T ≠ finiteSupport := by
  intro h
  have hT (x) (hx : x ∈ T) : x ∈ finiteSupport := by
    rw [← h]
    exact Submodule.mem_sInf.mpr fun _ hP => hP.1 hx
  obtain ⟨i, hi⟩ := (T.finite_toSet.biUnion fun x hx =>
    show (Function.support x).Finite from hT x hx).exists_notMem
  let P : Submodule Calkin (ℕ → Calkin) := LinearMap.ker (LinearMap.proj i)
  have hle : S_mo_168464.bimodSpan (S := Calkin) T ≤ P := by
    refine sInf_le ⟨?_, ?_⟩
    · intro x hx
      change x i = 0
      by_contra hxi
      exact hi (Set.mem_iUnion₂.mpr ⟨x, hx, hxi⟩)
    · intro s x hx
      change x i = 0 at hx
      change x i * MulOpposite.unop s = 0
      rw [hx, zero_mul]
  have hz : (Pi.single i (1 : Calkin) : ℕ → Calkin) ∈ P := hle (by
    rw [h]
    exact (Set.finite_singleton i).subset Pi.support_single_subset)
  change (Pi.single i (1 : Calkin) : ℕ → Calkin) i = 0 at hz
  simp at hz

end
end OMA.Mo168464

open OMA.Mo168464 in
theorem OMA.solution : type_of% @OMA.S_mo_168464.main := by
  refine ⟨Calkin, Calkin, ℕ → Calkin, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    finite_left, finite_right, finiteSupport, ?_, finiteSupport_not_generated⟩
  intro s x hx
  exact (show (Function.support x).Finite from hx).subset (Function.support_const_smul_subset s x)
