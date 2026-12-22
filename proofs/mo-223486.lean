import OMAStatements.S_mo_223486

open FirstOrder FirstOrder.Language Filter
open OMA.S_mo_223486

namespace OMA.P_mo_223486

theorem chooseUltrafilter {I B : Type} [Nonempty I] (S : I → Set B)
    (hne : ∀ i, (S i).Nonempty)
    (hdir : ∀ i j, ∃ k, S k ⊆ S i ∩ S j) :
    ∃ U : Ultrafilter B, ∀ i, S i ∈ (U : Filter B) := by
  let f : I → Filter B := fun i => 𝓟 (S i)
  haveI : NeBot (⨅ i, f i) :=
    iInf_neBot_of_directed'
      (fun i j => by
        obtain ⟨k, hk⟩ := hdir i j
        exact ⟨k, principal_mono.2 (hk.trans Set.inter_subset_left),
          principal_mono.2 (hk.trans Set.inter_subset_right)⟩)
      (fun i => (hne i).principal_neBot)
  obtain ⟨U, hU⟩ := Filter.exists_ultrafilter_le (f := ⨅ i, f i)
  exact ⟨U, fun i => le_principal_iff.1 (hU.trans (iInf_le f i))⟩

theorem realizeClosure {L : Language.{0,0}} {B C : Type} [L.Structure B] [Nonempty B]
    [DecidableEq C] (φ : L.Formula C) :
    B ⊨ φ.exClosure ↔ ∃ v : C → B, φ.Realize v := by
  classical
  rw [Formula.realize_exClosure]
  constructor
  · rintro ⟨v, hv⟩
    let w : C → B := fun c =>
      if hc : c ∈ φ.freeVarFinset then v ⟨c, hc⟩ else Classical.choice inferInstance
    exact ⟨w, (BoundedFormula.realize_restrictFreeVar w (by simp [w])).1 hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v ∘ Subtype.val,
      (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id) v (fun _ => rfl)).2 hv⟩

theorem intoOfSentences {L : Language.{0,0}} {I P : Type} (T : I → Type)
    [∀ i, L.Structure (T i)] [∀ i, Nonempty (T i)] [L.Structure P] [Nonempty P]
    (h : ∀ φ : L.Sentence, P ⊨ φ → ∃ i, T i ⊨ φ) :
    IntoProduct (L := L) T P := by
  classical
  let D := {φ : L.Formula P // φ.Realize (id : P → P)}
  letI : Nonempty D := ⟨⟨⊤, Formula.realize_top.2 trivial⟩⟩
  let S : D → Set (TargetIndex I T P) := fun φ => {a | φ.val.Realize a.2}
  have hne (φ : D) : (S φ).Nonempty := by
    obtain ⟨i, hi⟩ := h φ.val.exClosure ((realizeClosure φ.val).2 ⟨id, φ.property⟩)
    obtain ⟨v, hv⟩ := (realizeClosure φ.val).1 hi
    exact ⟨⟨i, v⟩, hv⟩
  have hdir (φ ψ : D) : ∃ θ, S θ ⊆ S φ ∩ S ψ := by
    refine ⟨⟨φ.val ⊓ ψ.val, Formula.realize_inf.2 ⟨φ.property, ψ.property⟩⟩, ?_⟩
    intro a ha
    exact Formula.realize_inf.1 ha
  obtain ⟨W, hW⟩ := chooseUltrafilter S hne hdir
  refine ⟨W, ⟨⟨fun p => ↑(fun a : TargetIndex I T P => a.2 p), ?_⟩⟩⟩
  intro n φ x
  change (φ.Realize (fun k => (↑(fun a : TargetIndex I T P => a.2 (x k)) :
    (W : Filter (TargetIndex I T P)).Product (fun a => T a.1)))) ↔ φ.Realize x
  rw [Ultraproduct.realize_formula_cast]
  have transfer (ψ : L.Formula (Fin n)) (hp : ψ.Realize x) :
      ∀ᶠ a : TargetIndex I T P in W, ψ.Realize (fun k => a.2 (x k)) := by
    have hx : (ψ.relabel x).Realize id := by simpa [Formula.realize_relabel] using hp
    simpa only [S, Set.mem_setOf_eq, Formula.realize_relabel, Function.comp_def] using
      (show ∀ᶠ a : TargetIndex I T P in W, (ψ.relabel x).Realize a.2 from hW ⟨_, hx⟩)
  refine ⟨fun ha => ?_, transfer φ⟩
  by_contra hp
  have hn := transfer φ.not (Formula.realize_not.2 hp)
  obtain ⟨a, hpos, hneg⟩ := (ha.and hn).exists
  exact Formula.realize_not.1 hneg hpos

end OMA.P_mo_223486

open OMA.P_mo_223486

theorem OMA.solution : type_of% @OMA.S_mo_223486.main := by
  intro M J hM E A V hV
  classical
  constructor
  · intro hr
    let D := {φ : lang.Sentence // ∀ X : Set M, Expansion E A X ⊨ φ}
    letI : Nonempty D := ⟨⟨⊤, fun _ => Sentence.realize_top _⟩⟩
    let S : D → Set J := fun φ => {j | ∀ X : Set (V j), Level E A V j X ⊨ φ.val}
    have hne (φ : D) : (S φ).Nonempty := hr φ.val φ.property
    have hdir (φ ψ : D) : ∃ θ, S θ ⊆ S φ ∩ S ψ := by
      refine ⟨⟨φ.val ⊓ ψ.val, fun X => (Sentence.realize_inf _).2 ⟨φ.property X, ψ.property X⟩⟩, ?_⟩
      intro j hj
      exact ⟨fun X => ((Sentence.realize_inf _).1 (hj X)).1,
        fun X => ((Sentence.realize_inf _).1 (hj X)).2⟩
    obtain ⟨U, hU⟩ := chooseUltrafilter S hne hdir
    refine ⟨U, fun X => intoOfSentences (Expansion E A) (fun φ hp => ?_)⟩
    by_contra hn
    have hneg (Y : Set M) : Expansion E A Y ⊨ φ.not :=
      (Sentence.realize_not _).2 (fun hy => hn ⟨Y, hy⟩)
    have he : ∀ᶠ j in (U : Filter J), ∀ Y : Set (V j), Level E A V j Y ⊨ φ.not :=
      hU ⟨φ.not, hneg⟩
    have hP := (Ultraproduct.sentence_realize (M := fun j => Level E A V j (X j)) (u := U) φ.not).2
      (he.mono fun j hj => hj (X j))
    exact (Sentence.realize_not _).1 hP hp
  · rintro ⟨U, hU⟩ φ hφ
    by_contra hn
    push_neg at hn
    choose X hX using hn
    obtain ⟨W, ⟨f⟩⟩ := hU X
    have ht := (Ultraproduct.sentence_realize (u := W) φ).2
      (Eventually.of_forall fun a => hφ a.1)
    have hs := (Ultraproduct.sentence_realize (u := U) φ).1 ((f.map_sentence φ).2 ht)
    obtain ⟨j, hj⟩ := hs.exists
    exact hX j hj
