import OMAStatements.S_mo_233164

open CategoryTheory Limits

open OMA.S_mo_233164

namespace SerreCounterexample

abbrev q0 := ZMod 2

abbrev q1 := ℕ →₀ q0

def q2 := TrivSqZeroExt q0 q1

noncomputable instance : CommRing q2 := inferInstanceAs (CommRing (TrivSqZeroExt q0 q1))

noncomputable def q3 : q2 →+* q0 := (TrivSqZeroExt.fstHom q0 q0 q1).toRingHom

noncomputable instance : Module q2 q0 := Module.compHom q0 q3

noncomputable def q4 : q2 →ₗ[q2] q0 where
  toFun := q3
  map_add' := map_add q3
  map_smul' a b := map_mul q3 a b

noncomputable abbrev q5 : Submodule q2 q2 := LinearMap.ker q4

def q6 : ObjectProperty (ModuleCat.{0} q2) := fun M => Finite M

theorem q7 : q6.IsSerreClass where
  exists_zero := ⟨ModuleCat.of q2 PUnit, ModuleCat.isZero_of_subsingleton _, (inferInstance : Finite PUnit.{1})⟩
  prop_of_mono f hf h := by
    let : Finite _ := h
    exact Finite.of_injective f ((ModuleCat.mono_iff_injective f).1 hf)
  prop_of_epi f hf h := by
    let : Finite _ := h
    exact Finite.of_surjective f ((ModuleCat.epi_iff_surjective f).1 hf)
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    classical
    let : Finite S.X₁ := h₁
    let : Finite S.X₃ := h₃
    obtain ⟨lift, hlift⟩ := hS.moduleCat_surjective_g.hasRightInverse
    have hExact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact
    apply Finite.of_surjective (fun p : S.X₁ × S.X₃ => S.f p.1 + lift p.2)
    intro x
    have hg : S.g (x - lift (S.g x)) = 0 := by
      rw [map_sub, hlift, sub_self]
    obtain ⟨y, hy⟩ := (hExact _).1 hg
    exact ⟨(y, S.g x), by dsimp; rw [hy, sub_add_cancel]⟩

theorem q8 {X : ModuleCat.{0} q2} (h : q6 X) :
    directLimitClosure q6 X := by
  exact ⟨Discrete PUnit, inferInstance, inferInstance,
    ⟨{ diag := (Functor.const _).obj X
       ι := (constCocone (Discrete PUnit) X).ι
       isColimit := isColimitConstCocone _ _
       prop_diag_obj := fun _ => h }⟩⟩

noncomputable def q9 : ShortComplex (ModuleCat.{0} q2) :=
  ShortComplex.mk (ModuleCat.ofHom q5.subtype) (ModuleCat.ofHom q4) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact x.property)

theorem q10 : q9.ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
  epi_g := (ModuleCat.epi_iff_surjective _).2 (fun k => ⟨TrivSqZeroExt.inl k, rfl⟩)
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (by
    intro x
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩)

noncomputable def q11 (n : ℕ) : Submodule q2 q5 where
  carrier := {x | ∀ i, n ≤ i → x.val.snd i = 0}
  zero_mem' := by
    intro i _
    rfl
  add_mem' {x y} hx hy := by
    intro i hi
    change (x.val.snd + y.val.snd) i = 0
    rw [Finsupp.add_apply, hx i hi, hy i hi, add_zero]
  smul_mem' a x hx := by
    intro i hi
    have h : x.val.fst = 0 := x.property
    change (TrivSqZeroExt.fst a • x.val.snd + MulOpposite.op x.val.fst •
      TrivSqZeroExt.snd a) i = 0
    rw [h, MulOpposite.op_zero, zero_smul, add_zero, Finsupp.smul_apply, hx i hi, smul_zero]

theorem q12 {n m : ℕ} (h : n ≤ m) : q11 n ≤ q11 m :=
  fun _ hx i hi => hx i (h.trans hi)

theorem q13 (n : ℕ) : Finite (q11 n) := by
  apply Finite.of_injective (fun x : q11 n => fun i : Fin n => x.val.val.snd i)
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  apply TrivSqZeroExt.ext
  · exact x.val.property.trans y.val.property.symm
  · ext i
    by_cases hi : i < n
    · exact congrFun h ⟨i, hi⟩
    · exact (x.property i (Nat.le_of_not_gt hi)).trans
        (y.property i (Nat.le_of_not_gt hi)).symm

noncomputable def q14 : ℕ ⥤ ModuleCat.{0} q2 where
  obj n := ModuleCat.of q2 (q11 n)
  map f := ModuleCat.ofHom (Submodule.inclusion (q12 (leOfHom f)))
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

noncomputable def q15 : Cocone q14 where
  pt := ModuleCat.of q2 q5
  ι :=
    { app := fun n => ModuleCat.ofHom (q11 n).subtype
      naturality _ _ _ := by
        ext
        rfl }

noncomputable def q16 : IsColimit q15 := by
  apply isColimitOfReflects (forget (ModuleCat.{0} q2))
  apply Types.FilteredColimit.isColimitOf'
  · intro x
    obtain ⟨n, hn⟩ := x.val.snd.support.exists_nat_subset_range
    refine ⟨n, (⟨x, ?_⟩ : q11 n), rfl⟩
    intro i hi
    apply Finsupp.notMem_support_iff.mp
    intro hs
    exact (Nat.not_lt_of_ge hi) (Finset.mem_range.mp (hn hs))
  · intro n x y h
    have hxy : x = y := Subtype.ext h
    exact ⟨n, 𝟙 n, congrArg _ hxy⟩

theorem q17 : directLimitClosure q6 (ModuleCat.of q2 q5) :=
  ⟨ℕ, inferInstance, inferInstance,
    ⟨{ diag := q14
       ι := q15.ι
       isColimit := q16
       prop_diag_obj := q13 }⟩⟩

theorem q18 :
    ¬ directLimitClosure q6 (ModuleCat.of q2 q2) := by
  rintro ⟨J, hJ, hFiltered, ⟨p⟩⟩
  let c := (forget (ModuleCat.{0} q2)).mapCocone p.cocone
  have hc : IsColimit c := isColimitOfPreserves (forget (ModuleCat.{0} q2)) p.isColimit
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hc (1 : q2)
  change p.ι.app j y = (1 : q2) at hy
  let : Finite (p.diag.obj j) := p.prop_diag_obj j
  have hf : Function.Injective (fun r : q2 => r • y) := by
    intro a b hab
    have h := congrArg (fun t : p.diag.obj j => p.ι.app j t) hab
    change p.ι.app j (a • y) = p.ι.app j (b • y) at h
    simpa only [map_smul, hy, smul_eq_mul, mul_one] using h
  let : Finite q2 := Finite.of_injective _ hf
  let : Infinite q2 := Infinite.of_injective (fun v : q1 => (TrivSqZeroExt.inr v : q2))
    (fun _ _ h => congrArg TrivSqZeroExt.snd h)
  exact not_finite q2

end SerreCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233164.main) := by
  open SerreCounterexample in
  intro h
  have : (directLimitClosure q6).IsSerreClass := h (ModuleCat.{0} q2) q6 q7
  exact q18 ((directLimitClosure q6).prop_X₂_of_shortExact
    q10 q17 (q8 (X := ModuleCat.of q2 q0) (inferInstance : Finite q0)))
