import OMAStatements.S_mo_144583

open CategoryTheory FirstOrder
open scoped FirstOrder Filter
open OMA.S_mo_144583

namespace OMA.P_mo_144583

open FirstOrder.Language

universe u v w

private theorem realize_exClosure_iff {L : FirstOrder.Language} {A M : Type*}
    [L.Structure M] [Nonempty M] (φ : L.Formula A) [DecidableEq A] :
    M ⊨ φ.exClosure ↔ ∃ a : A → M, φ.Realize a := by
  rw [← Formula.exists_realize_equivSentence_iff_realize_exClosure (φ := φ)]
  apply exists_congr
  intro a
  simpa only [Equiv.symm_apply_apply] using
    (Formula.realize_equivSentence_symm M (Formula.equivSentence φ) a).symm

private theorem jointModels {L : FirstOrder.Language.{u,v}} {T : L.Theory}
    (M N : Theory.ModelType.{u,v,max u v w} T) (h : M ≅[L] N) :
    ∃ P : Theory.ModelType.{u,v,max u v w} T,
      Nonempty (M ↪ₑ[L] P) ∧ Nonempty (N ↪ₑ[L] P) := by
  classical
  let D := {φ : L.Formula N // φ.Realize (id : N → N)}
  let I := Finset D
  let U : Ultrafilter I := Ultrafilter.of Filter.atTop
  let P := (U : Filter I).Product (fun _ => (M : Type (max u v w)))
  have finiteRealization (s : I) :
      ∃ a : N → M, ∀ p ∈ s, (p : D).val.Realize a := by
    let ψ : L.Formula N := Formula.iInf (fun p : ↥s => p.val.val)
    have hN : N ⊨ ψ.exClosure := (realize_exClosure_iff ψ).2
      ⟨id, Formula.realize_iInf.2 fun p => p.val.property⟩
    obtain ⟨a, ha⟩ := (realize_exClosure_iff ψ).1
      ((elementarilyEquivalent_iff.1 h ψ.exClosure).2 hN)
    exact ⟨a, fun p hp => Formula.realize_iInf.1 ha ⟨p, hp⟩⟩
  let assignment (s : I) : N → M := (finiteRealization s).choose
  have covered (p : D) : ∀ᶠ s : I in U, p ∈ s :=
    Filter.Eventually.filter_mono (Ultrafilter.of_le Filter.atTop)
      (Filter.eventually_atTop.2
        ⟨{p}, fun s hs => hs (Finset.mem_singleton_self p)⟩)
  have transfer {n : ℕ} (φ : L.Formula (Fin n)) (x : Fin n → N)
      (hx : φ.Realize x) : ∀ᶠ s : I in U, φ.Realize (assignment s ∘ x) := by
    let p : D := ⟨φ.relabel x, Formula.realize_relabel.2 hx⟩
    filter_upwards [covered p] with s hs
    exact Formula.realize_relabel.1 ((finiteRealization s).choose_spec p hs)
  let f : M ↪ₑ[L] P :=
    { toFun := fun a => ((fun _ : I => a) : P)
      map_formula' := fun _ φ x => by
        change (φ.Realize fun i => ((fun _ : I => x i) : P)) ↔ φ.Realize x
        rw [Ultraproduct.realize_formula_cast]
        exact Filter.eventually_const }
  let g : N ↪ₑ[L] P :=
    { toFun := fun a => ((fun s : I => assignment s a) : P)
      map_formula' := fun _ φ x => by
        change (φ.Realize fun i => ((fun s : I => assignment s (x i)) : P)) ↔ φ.Realize x
        rw [Ultraproduct.realize_formula_cast]
        by_cases hx : φ.Realize x
        · exact iff_of_true (transfer φ x hx) hx
        · refine iff_of_false (fun hp => ?_) hx
          have hn := transfer φ.not x (Formula.realize_not.2 hx)
          exact Filter.eventually_const.1 ((hp.and hn).mono
            fun _ hs => (Formula.realize_not.1 hs.2) hs.1) }
  let : P ⊨ T := (f.theory_model_iff T).1 inferInstance
  exact ⟨Theory.ModelType.of T P, ⟨f⟩, ⟨g⟩⟩

theorem completeness {C : Type*} [Category C] (S : Sketch C)
    {L : FirstOrder.Language.{u,v}} (T : L.Theory)
    (e : Sketch.Models S (Type (max u v w)) ≌ Theory.ModelType.{u,v,max u v w} T) :
    T.IsComplete ↔ Nonempty (Sketch.Models S (Type (max u v w))) ∧
      ∀ A B : Sketch.Models S (Type (max u v w)),
        ∃ D : Sketch.Models S (Type (max u v w)), Nonempty (A ⟶ D) ∧ Nonempty (B ⟶ D) := by
  constructor
  · intro hc
    obtain ⟨M⟩ := hc.1
    refine ⟨⟨e.inverse.obj (M.ulift)⟩, ?_⟩
    intro A B
    obtain ⟨P, ⟨f⟩, ⟨g⟩⟩ := jointModels (e.functor.obj A) (e.functor.obj B)
      (hc.models_elementarily_equivalent (e.functor.obj A) (e.functor.obj B))
    exact ⟨e.inverse.obj P, ⟨e.unitIso.hom.app A ≫ e.inverse.map f⟩,
      ⟨e.unitIso.hom.app B ≫ e.inverse.map g⟩⟩
  · rintro ⟨⟨A⟩, hjoint⟩
    rw [Theory.IsComplete.isComplete_iff_models_elementarily_equivalent]
    refine ⟨Theory.Model.isSatisfiable (e.functor.obj A), ?_⟩
    intro M N
    let M' : Theory.ModelType.{u,v,max u v w} T := M.ulift
    let N' : Theory.ModelType.{u,v,max u v w} T := N.ulift
    let fM : M ↪ₑ[L] M' :=
      @FirstOrder.Language.Equiv.toElementaryEmbedding L M M' M.struc M'.struc
        ((_root_.Equiv.ulift.symm : M ≃ M').inducedStructureEquiv (L := L))
    let fN : N ↪ₑ[L] N' :=
      @FirstOrder.Language.Equiv.toElementaryEmbedding L N N' N.struc N'.struc
        ((_root_.Equiv.ulift.symm : N ≃ N').inducedStructureEquiv (L := L))
    obtain ⟨D, ⟨a⟩, ⟨b⟩⟩ := hjoint (e.inverse.obj M') (e.inverse.obj N')
    let f : M' ↪ₑ[L] (e.functor.obj D) := e.counitIso.inv.app M' ≫ e.functor.map a
    let g : N' ↪ₑ[L] (e.functor.obj D) := e.counitIso.inv.app N' ≫ e.functor.map b
    exact elementarilyEquivalent_iff.2 fun φ =>
      ((f.comp fM).map_sentence φ).trans ((g.comp fN).map_sentence φ).symm

end OMA.P_mo_144583

theorem OMA.solution : type_of% @OMA.S_mo_144583.main := by
  intro C inst S L T e
  exact OMA.P_mo_144583.completeness S T e
