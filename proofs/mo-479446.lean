import OMAStatements.S_mo_479446
import Mathlib

-- Problem: mo-479446
-- Upstream: https://mathoverflow.net/questions/479446
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_479446
open FirstOrder Language Theory CompleteType S_mo_479446
variable {L : FirstOrder.Language.{0,0}} {M : Type} [L.Structure M] [Nonempty M] {n : ℕ}

lemma closure (φ : L.Formula (Fin n)) :
    φ.exClosure.Realize M ↔ ∃ v : Fin n → M, φ.Realize v := by
  rw [← Formula.exists_realize_equivSentence_iff_realize_exClosure]
  exact exists_congr fun v => by
    simpa only [Equiv.symm_apply_apply] using
      (Formula.realize_equivSentence_symm M (Formula.equivSentence φ) v).symm

lemma realize (σ : L[[Fin n]].Sentence)
    (h : ((L.completeTheory M).typesWith σ).Nonempty) :
    ∃ v : Fin n → M, (Formula.equivSentence.symm σ).Realize v := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨N,v,rfl⟩ := exists_modelType_is_realized_in _ p
  have hc := (completeTheory.isMaximal L M).isComplete
  rw [← closure, hc.realize_sentence_iff _ M, ← hc.realize_sentence_iff _ N, closure]
  exact ⟨v, mem_typeOf.mp hp⟩

lemma split (T : L.Theory) (σ : L[[Fin n]].Sentence)
    (h : (T.typesWith σ).Infinite) :
    ∃ τ : L[[Fin n]].Sentence, (T.typesWith τ).Infinite ∧
      T.typesWith τ ⊆ T.typesWith σ ∧ (T.typesWith σ \ T.typesWith τ).Nonempty := by
  classical
  obtain ⟨p,hp,q,hq,hne⟩ := h.nontrivial
  have hd : ¬ ∀ φ, φ ∈ p ↔ φ ∈ q := fun he => hne (SetLike.ext he)
  obtain ⟨φ,hφ⟩ := not_forall.mp hd
  have hd' : ¬ (p ∈ T.typesWith φ ↔ q ∈ T.typesWith φ) := hφ
  by_cases hi : (T.typesWith σ ∩ T.typesWith φ).Infinite
  · refine ⟨σ ⊓ φ, ?_⟩
    rw [typesWith_inf]
    exact ⟨hi, Set.inter_subset_left, by
      by_cases a : p ∈ T.typesWith φ
      · exact ⟨q,hq,fun b => hd' (iff_of_true a b.2)⟩
      · exact ⟨p,hp,fun b => a b.2⟩⟩
  · refine ⟨σ ⊓ φ.not, ?_⟩
    rw [typesWith_inf, typesWith_not]
    exact ⟨(h.sdiff (Set.not_infinite.mp hi)).mono (by grind), Set.inter_subset_left, by
      by_cases a : p ∈ T.typesWith φ
      · exact ⟨p,hp,fun b => b.2 a⟩
      · exact ⟨q,hq,fun b => hd' (iff_of_false a b.2)⟩⟩

lemma criterion :
    (∀ k : ℕ, Finite ((L.completeTheory M).CompleteType (Fin k))) ↔ Recurrent L M := by
  classical
  let T := L.completeTheory M
  constructor
  · intro hf k φ h
    choose v hv using h
    let f := fun i => T.typeOf (v i)
    let : Finite (T.CompleteType (Fin k)) := hf k
    obtain ⟨p,hp⟩ := Finite.exists_infinite_fiber f
    have hs := Set.infinite_coe_iff.mp hp
    obtain ⟨i,hi⟩ := hs.nonempty
    refine ⟨v i, hs.mono ?_⟩
    intro j hj
    have e : T.typeOf (v i) = T.typeOf (v j) := (show f i = p from hi).trans
      (show f j = p from hj).symm
    change (φ j).Realize (v i)
    rw [← formula_mem_typeOf (T := T), e, formula_mem_typeOf]
    exact hv j
  · intro hr k
    by_contra hn
    let : Infinite (T.CompleteType (Fin k)) := ⟨hn⟩
    let D := {σ : L[[Fin k]].Sentence // (T.typesWith σ).Infinite}
    have step (s : D) : ∃ t : D, T.typesWith t.val ⊆ T.typesWith s.val ∧
        (T.typesWith s.val \ T.typesWith t.val).Nonempty := by
      obtain ⟨τ,hτ,h⟩ := split T s.val s.property
      exact ⟨⟨τ,hτ⟩,h⟩
    choose g hg using step
    let s : ℕ → D := Nat.rec ⟨⊤, by rw [typesWith_top]; exact Set.infinite_univ⟩
      (fun _ x => g x)
    let A := fun i => T.typesWith (s i).val
    have ha : Antitone A := antitone_nat_of_succ_le fun i => (hg (s i)).1
    let σ := fun i => (s i).val ⊓ (s (i+1)).val.not
    have he (i) : T.typesWith (σ i) = A i \ A (i+1) := by
      unfold σ A
      rw [typesWith_inf, typesWith_not]
      rfl
    have hs (i) : (T.typesWith (σ i)).Nonempty := by
      rw [he]
      exact (hg (s i)).2
    obtain ⟨v,hv⟩ := hr k (fun i => Formula.equivSentence.symm (σ i))
      (fun i => realize (σ i) (hs i))
    obtain ⟨i,hi⟩ := hv.nonempty
    obtain ⟨j,hj,hij⟩ := hv.exists_gt i
    have h₁ : T.typeOf v ∈ T.typesWith (σ i) := mem_typeOf.mpr hi
    have h₂ : T.typeOf v ∈ T.typesWith (σ j) := mem_typeOf.mpr hj
    rw [he] at h₁ h₂
    exact h₁.2 (ha hij h₂.1)

end OMA.Aux_mo_479446

theorem OMA.solution : type_of% @OMA.S_mo_479446.main := by
  intro L M _ _
  constructor
  · rintro ⟨a,b,R,d,o,h⟩
    let := OMA.S_mo_479446.interpret R
    exact ⟨a,b,R,d,o,OMA.Aux_mo_479446.criterion.mp h⟩
  · rintro ⟨a,b,R,d,o,h⟩
    let := OMA.S_mo_479446.interpret R
    exact ⟨a,b,R,d,o,OMA.Aux_mo_479446.criterion.mpr h⟩
