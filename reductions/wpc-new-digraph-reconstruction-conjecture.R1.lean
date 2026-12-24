import OMAStatements.S_wpc_new_digraph_reconstruction_conjecture
import Mathlib

/-! Ramachandran's degree-associated digraph reconstruction conjecture (1979;
JCTB 31 (1981), 143–149). A vertex deletion changes each directional degree by at
most one. If neither degree spectrum contains consecutive integers, an arbitrary
single card isomorphism must preserve the missing incidences in both directions:
the card degree admits a unique possible full degree. This includes regular digraphs
but requires neither direction to be regular. The remaining hypotheses distinguish
one ambiguous directional spectrum from two. -/
namespace OMA.R_wpc_new_digraph_reconstruction_conjecture_R1
open OMA.S_wpc_new_digraph_reconstruction_conjecture
open scoped Classical

private theorem erase_count {V : Type} [Fintype V] (P : V → Prop) (v : V) :
    (Finset.univ.filter P).card = (if P v then 1 else 0) + ∑ a : {x // x ≠ v}, if P a then 1 else 0 := by
  classical
  have h := (Equiv.optionSubtypeNe v).sum_comp (fun x => if P x then (1:ℕ) else 0)
  rw [Fintype.sum_option] at h
  simpa using h.symm

private theorem restore {V W : Type} [Fintype V] [Fintype W] (v : V) (w : W)
    (e : {x // x ≠ v} ≃ {y // y ≠ w}) (P : V → Prop) (Q : W → Prop)
    (hp : ∀ x, P x.val ↔ Q (e x).val)
    (h1 : (Finset.univ.filter P).card ≠ (Finset.univ.filter Q).card + 1)
    (h2 : (Finset.univ.filter Q).card ≠ (Finset.univ.filter P).card + 1) : P v ↔ Q w := by
  classical
  have h := e.sum_comp (fun a => if Q a.val then (1:ℕ) else 0)
  simp_rw [← hp] at h
  have hP := erase_count P v
  have hQ := erase_count Q w
  rw [h] at hP
  by_cases h₁ : P v <;> by_cases h₂ : Q w <;> simp_all <;> omega

private theorem sparse (V W : Type) [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W)
    (hd : ∀ v, ¬ D.Adj v v) (he : ∀ w, ¬ E.Adj w w) (f : V ≃ W)
    (h : ∀ v, CardsIso D E v (f v) ∧ outDeg D v = outDeg E (f v) ∧ inDeg D v = inDeg E (f v))
    (hout : ¬ ∃ x y, outDeg D x = outDeg D y + 1) (hin : ¬ ∃ x y, inDeg D x = inDeg D y + 1) :
    Nonempty (D.Adj ≃r E.Adj) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => exact ⟨{ toEquiv := f, map_rel_iff' := fun {x _} => isEmptyElim x }⟩
  | inr hV =>
    let v := Classical.choice hV
    let e := (h v).1.some
    let F := ((Equiv.optionSubtypeNe v).symm.trans e.toEquiv.optionCongr).trans (Equiv.optionSubtypeNe (f v))
    have self : F v = f v := by simp [F]
    have other (a : {x // x ≠ v}) : F a.val = (e a).val := by simp [F,Equiv.optionSubtypeNe_symm_of_ne a.property]
    have gap {d : V → ℕ} {d' : W → ℕ} (hp : ∀ x, d x = d' (f x)) (hg : ¬ ∃ x y, d x = d y + 1) (x : V) (y : W) :
        d x ≠ d' y + 1 ∧ d' y ≠ d x + 1 := by
      obtain ⟨t,rfl⟩ := f.surjective y
      rw [← hp]
      exact ⟨fun z => hg ⟨x,t,z⟩, fun z => hg ⟨t,x,z⟩⟩
    have rout (a : {x // x ≠ v}) : D.Adj a.val v ↔ E.Adj (e a).val (f v) := by
      have g := gap (fun x => (h x).2.1) hout a.val (e a).val
      exact restore v (f v) e.toEquiv (D.Adj a.val) (E.Adj (e a).val) (fun b => e.map_rel_iff.symm) g.1 g.2
    have rin (a : {x // x ≠ v}) : D.Adj v a.val ↔ E.Adj (f v) (e a).val := by
      have g := gap (fun x => (h x).2.2) hin a.val (e a).val
      exact restore v (f v) e.toEquiv (fun b => D.Adj b a.val) (fun b => E.Adj b (e a).val) (fun b => e.map_rel_iff.symm) g.1 g.2
    refine ⟨{ toEquiv := F, map_rel_iff' := ?_ }⟩
    intro a b
    by_cases ha : a=v <;> by_cases hb : b=v
    · simp [ha,hb,self,hd,he]
    · subst a; rw [self,other ⟨b,hb⟩]; exact (rin ⟨b,hb⟩).symm
    · subst b; rw [self,other ⟨a,ha⟩]; exact (rout ⟨a,ha⟩).symm
    · rw [other ⟨a,ha⟩,other ⟨b,hb⟩]; exact e.map_rel_iff

def H1 : Prop := ∀ (V W : Type) [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W),
    (∀ v, ¬ D.Adj v v) → (∀ w, ¬ E.Adj w w) →
    Xor (∃ x y, outDeg D x = outDeg D y + 1) (∃ x y, inDeg D x = inDeg D y + 1) →
    ∀ f : V ≃ W, (∀ v, CardsIso D E v (f v) ∧ outDeg D v = outDeg E (f v) ∧ inDeg D v = inDeg E (f v)) →
    Nonempty (D.Adj ≃r E.Adj)

def H2 : Prop := ∀ (V W : Type) [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W),
    (∀ v, ¬ D.Adj v v) → (∀ w, ¬ E.Adj w w) →
    (∃ x y, outDeg D x = outDeg D y + 1) → (∃ x y, inDeg D x = inDeg D y + 1) →
    ∀ f : V ≃ W, (∀ v, CardsIso D E v (f v) ∧ outDeg D v = outDeg E (f v) ∧ inDeg D v = inDeg E (f v)) →
    Nonempty (D.Adj ≃r E.Adj)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_new_digraph_reconstruction_conjecture.main := by
  intro h1 h2 V W _ _ D E hd he f h
  by_cases ho : ∃ x y, outDeg D x = outDeg D y + 1 <;> by_cases hi : ∃ x y, inDeg D x = inDeg D y + 1
  · exact h2 V W D E hd he ho hi f h
  · exact h1 V W D E hd he (Or.inl ⟨ho,hi⟩) f h
  · exact h1 V W D E hd he (Or.inr ⟨hi,ho⟩) f h
  · exact sparse V W D E hd he f h ho hi

end OMA.R_wpc_new_digraph_reconstruction_conjecture_R1
