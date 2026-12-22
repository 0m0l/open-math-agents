import OMAStatements.S_mo_474497
import Mathlib

-- Problem: mo-474497
-- Upstream: https://mathoverflow.net/questions/474497
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_474497

variable {A P Q : Type} [CommGroup A] [Fintype P] [DecidableEq P] [CommGroup Q]

lemma extendValues {g : A} (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (h : ∀ q : Q, q ^ Nat.card A = 1) (v : P → Q) :
    ∃ f : (P → A) →* Q, ∀ i, f (Pi.mulSingle i g) = v i := by
  have oneCoord (q : Q) : ∃ f : A →* Q, f g = q := by
    let u : {f : ℤ →+ Additive Q // f (Nat.card A) = 0} :=
      ⟨zmultiplesHom _ (Additive.ofMul q), by
        change q ^ (Nat.card A : ℤ) = 1
        rw [zpow_natCast, h]⟩
    let l := ZMod.lift (Nat.card A) u
    refine ⟨(AddMonoidHom.toMultiplicative l).comp
      (zmodMulEquivOfGenerator hg rfl).symm.toMonoidHom, ?_⟩
    change l ((zmodMulEquivOfGenerator hg rfl).symm g).toAdd = Additive.ofMul q
    rw [zmodMulEquivOfGenerator_symm_apply_generator]
    change l 1 = Additive.ofMul q
    simpa [u] using ZMod.lift_coe (Nat.card A) u 1
  choose t ht using oneCoord
  let e := Pi.monoidHomMulEquiv (fun _ : P => A) Q
  refine ⟨e.symm (fun i => t (v i)), fun i => ?_⟩
  exact (DFunLike.congr_fun (congrFun (e.apply_symm_apply (fun j => t (v j))) i) g).trans
    (ht (v i))

end OMA.Aux_mo_474497

open OMA.Aux_mo_474497

theorem OMA.solution : type_of% @OMA.S_mo_474497.main := by
  classical
  intro K _ _ P _ G _ _ F
  let _ := Fintype.ofFinite P
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let b : P → P → Kˣ := fun i => Pi.mulSingle i g
  constructor
  · intro hs
    choose χ hχ using fun i => hs (b i)
    let π : G →* (P → Kˣ) := MonoidHom.pi fun i => (χ i).val
    have hb (i : P) : π (F i) = b i := by
      funext j
      change (χ j).val (F i) = b i j
      have hh : (χ j).val (F i) = b j i := congrFun (hχ j) i
      rw [hh]
      simp [b, Pi.mulSingle_apply, eq_comm]
    have gen : Subgroup.closure (Set.range (π ∘ F)) = ⊤ := by
      apply top_unique
      intro x _
      rw [← Finset.univ_prod_mulSingle x]
      apply Subgroup.prod_mem
      intro i _
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (x i))
      rw [← hk, Pi.mulSingle_zpow]
      apply Subgroup.zpow_mem
      exact Subgroup.subset_closure ⟨i, hb i⟩
    refine ⟨P → Kˣ, inferInstance, inferInstance, Nat.card_fun, ?_, π, ?_, ?_, gen⟩
    · apply Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr
      intro x
      funext i
      exact pow_card_eq_one' (x := x i)
    · let _ : TopologicalSpace Kˣ := ⊥
      have : DiscreteTopology Kˣ := ⟨rfl⟩
      have hc : Continuous π := continuous_pi fun i => (χ i).property
      rw [← DiscreteTopology.eq_bot (α := P → Kˣ)]
      exact hc
    · apply MonoidHom.range_eq_top.mp
      apply top_unique
      rw [← gen, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨F i, rfl⟩
  · rintro ⟨Q, grp, fin, card, expo, π, cont, _, gen⟩ v
    obtain ⟨f, hf⟩ := extendValues hg
      (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp expo) (π ∘ F)
    have surj : Function.Surjective f := by
      apply MonoidHom.range_eq_top.mp
      apply top_unique
      rw [← gen, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨b i, hf i⟩
    let e := MulEquiv.ofBijective f ((Nat.bijective_iff_surjective_and_card f).mpr
      ⟨surj, Nat.card_fun.trans card.symm⟩)
    obtain ⟨t, ht⟩ := extendValues hg (fun _ => pow_card_eq_one') v
    let d := t.comp e.symm.toMonoidHom
    refine ⟨⟨d.comp π, ?_⟩, ?_⟩
    · let _ : TopologicalSpace Q := ⊥
      let _ : TopologicalSpace Kˣ := ⊥
      have : DiscreteTopology Q := ⟨rfl⟩
      exact (continuous_of_discreteTopology (f := d)).comp cont
    · funext i
      change t (e.symm (π (F i))) = v i
      have he : e (b i) = π (F i) := hf i
      rw [← he, e.symm_apply_apply]
      exact ht i
