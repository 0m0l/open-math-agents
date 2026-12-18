import OMAStatements.S_arxiv_2201_06543
import Mathlib

open OMA.S_arxiv_2201_06543 Relation

private lemma liftC {A : Type} {I : SimpleGraph A} (a : A) {u v} (e : EqvGen (Swap I) u v) : EqvGen (Swap I) (a::u) (a::v) := by
  induction e with
  | rel x y r => cases r with | step p b c t h => exact EqvGen.rel _ _ (Swap.step (a::p) b c t h)
  | refl => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact EqvGen.trans _ _ _ ih jh

private lemma soundP {A : Type} {I : SimpleGraph A} {k : ℕ} {S : Fin k → Set A}
    (h : ∀ a b, ¬ I.Adj a b ↔ ∃ i, a ∈ S i ∧ b ∈ S i) {u v} (e : EqvGen (Swap I) u v) (i : Fin k) : project (S i) u = project (S i) v := by
  classical
  induction e with
  | rel x y r =>
    cases r with
    | step p a b t hab =>
      have hn : ¬ (a ∈ S i ∧ b ∈ S i) := fun hh => (h a b).mpr ⟨i,hh⟩ hab
      by_cases ha : a ∈ S i <;> by_cases hb : b ∈ S i <;> simp_all [project,List.filter_append]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

private lemma extractA {A : Type} {I : SimpleGraph A} {k : ℕ} {S : Fin k → Set A}
    (h : ∀ a b, ¬ I.Adj a b ↔ ∃ i, a ∈ S i ∧ b ∈ S i) (a : A) (v : List A)
    (p : ∀ i, a ∈ S i → ∃ t, project (S i) v = a :: t) : ∃ w, EqvGen (Swap I) v (a::w) := by
  classical
  induction v with
  | nil =>
    obtain ⟨i,hi,_⟩ := (h a a).mp (I.loopless.irrefl a)
    obtain ⟨t,ht⟩ := p i hi
    simp [project] at ht
  | cons b v ih =>
    by_cases eq : b = a
    · subst b; exact ⟨v, EqvGen.refl _⟩
    have dis : ∀ i, a ∈ S i → b ∉ S i := by
      intro i ha hb
      obtain ⟨t,ht⟩ := p i ha
      simp [project,hb] at ht
      exact eq ht.1
    obtain ⟨w,hw⟩ := ih (by
      intro i ha
      simpa [project,dis i ha] using p i ha)
    refine ⟨b::w, EqvGen.trans _ _ _ (liftC b hw) (EqvGen.rel _ _ (Swap.step [] b a w ?_))⟩
    by_contra hn
    obtain ⟨i,hb,ha⟩ := (h b a).mp hn
    exact dis i ha hb

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_06543.main := by
  classical
  intro A I k S h u v
  refine ⟨soundP h, ?_⟩
  induction u generalizing v with
  | nil =>
    intro p
    cases v with
    | nil => exact EqvGen.refl _
    | cons b t =>
      obtain ⟨i,hi,_⟩ := (h b b).mp (I.loopless.irrefl b)
      simpa [project,hi] using p i
  | cons a u ih =>
    intro p
    obtain ⟨w,hw⟩ := extractA h a v (by
      intro i hi
      exact ⟨project (S i) u, by simpa [project,hi] using (p i).symm⟩)
    refine EqvGen.trans _ _ _ (liftC a (ih w ?_)) (EqvGen.symm _ _ hw)
    intro i
    have he := (p i).trans (soundP h hw i)
    by_cases ha : a ∈ S i <;> simpa [project,ha] using he
