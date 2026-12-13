import OMAStatements.S_mo_360793
import Mathlib

namespace R360793

open OMA.S_mo_360793

lemma checked_some {P : Presentation} {q q' : Equation} (h : checked P q = some q') :
    q' = q ∧ Parallel P q := by
  unfold checked at h
  split_ifs at h with hp
  · exact ⟨(Option.some.inj h).symm, hp⟩

lemma checked_of {P : Presentation} {q : Equation} (hp : Parallel P q) :
    checked P q = some q := by
  unfold checked
  rw [if_pos hp]

lemma sound (P : Presentation) (t : Certificate) :
    ∀ q, replay P t = some q → Derives P q := by
  induction t with
  | given q0 =>
    intro q h
    simp only [replay] at h
    split_ifs at h with hm
    obtain ⟨rfl, hp⟩ := checked_some h
    exact Derives.given hm hp
  | coherence l =>
    intro q h
    simp only [replay] at h
    split_ifs at h with hm
    obtain ⟨rfl, hp⟩ := checked_some h
    exact Derives.coherence l hm hp
  | refl f =>
    intro q h
    simp only [replay] at h
    obtain ⟨rfl, hp⟩ := checked_some h
    exact Derives.refl f hp
  | flip t ih =>
    intro q h
    simp only [replay] at h
    cases h1 : replay P t with
    | none => rw [h1] at h; simp at h
    | some p =>
      obtain ⟨a, b⟩ := p
      rw [h1] at h
      simp at h
      subst h
      exact Derives.flip (ih _ h1)
  | chain t u iht ihu =>
    intro q h
    simp only [replay] at h
    cases h1 : replay P t with
    | none => rw [h1] at h; simp at h
    | some p =>
      obtain ⟨a, b⟩ := p
      cases h2 : replay P u with
      | none => rw [h1, h2] at h; simp at h
      | some p' =>
        obtain ⟨c, d⟩ := p'
        rw [h1, h2] at h
        simp only [Option.bind_eq_bind, Option.bind_some] at h
        split_ifs at h with hbc
        subst hbc
        simp at h
        subst h
        exact Derives.chain (iht _ h1) (ihu _ h2)
  | tensor t u iht ihu =>
    intro q h
    simp only [replay] at h
    cases h1 : replay P t with
    | none => rw [h1] at h; simp at h
    | some p =>
      obtain ⟨a, b⟩ := p
      cases h2 : replay P u with
      | none => rw [h1, h2] at h; simp at h
      | some p' =>
        obtain ⟨c, d⟩ := p'
        rw [h1, h2] at h
        simp only [Option.bind_eq_bind, Option.bind_some] at h
        obtain ⟨rfl, hp⟩ := checked_some h
        exact Derives.tensor (iht _ h1) (ihu _ h2) hp
  | compose t u iht ihu =>
    intro q h
    simp only [replay] at h
    cases h1 : replay P t with
    | none => rw [h1] at h; simp at h
    | some p =>
      obtain ⟨a, b⟩ := p
      cases h2 : replay P u with
      | none => rw [h1, h2] at h; simp at h
      | some p' =>
        obtain ⟨c, d⟩ := p'
        rw [h1, h2] at h
        simp only [Option.bind_eq_bind, Option.bind_some] at h
        obtain ⟨rfl, hp⟩ := checked_some h
        exact Derives.compose (iht _ h1) (ihu _ h2) hp

lemma complete (P : Presentation) (q : Equation) (h : Derives P q) :
    ∃ t, replay P t = some q := by
  induction h with
  | given hm hp =>
    rename_i q0
    exact ⟨Certificate.given q0, by simp only [replay]; rw [if_pos hm, checked_of hp]⟩
  | coherence l hadm hp =>
    exact ⟨Certificate.coherence l, by simp only [replay]; rw [if_pos hadm, checked_of hp]⟩
  | refl f hp =>
    exact ⟨Certificate.refl f, by simp only [replay]; rw [checked_of hp]⟩
  | flip _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨Certificate.flip t, by simp [replay, ht]⟩
  | chain _ _ ih1 ih2 =>
    obtain ⟨t, ht⟩ := ih1
    obtain ⟨u, hu⟩ := ih2
    exact ⟨Certificate.chain t u, by simp [replay, ht, hu]⟩
  | tensor _ _ hp ih1 ih2 =>
    obtain ⟨t, ht⟩ := ih1
    obtain ⟨u, hu⟩ := ih2
    exact ⟨Certificate.tensor t u, by simp only [replay, ht, hu]; simp [checked_of hp]⟩
  | compose _ _ hp ih1 ih2 =>
    obtain ⟨t, ht⟩ := ih1
    obtain ⟨u, hu⟩ := ih2
    exact ⟨Certificate.compose t u, by simp only [replay, ht, hu]; simp [checked_of hp]⟩

lemma probe_some {P : Presentation} {q : Equation} {n : ℕ} {t : Certificate}
    (h : probe P q n = some t) : replay P t = some q := by
  unfold probe at h
  cases h1 : (Encodable.decode n : Option Certificate) with
  | none => rw [h1] at h; simp at h
  | some t' =>
    rw [h1] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h with hr
    simp at h
    subst h
    exact hr

lemma search_some (P : Presentation) (q : Equation) :
    ∀ fuel t, search P q fuel = some t → replay P t = some q := by
  intro fuel
  induction fuel with
  | zero => intro t h; simp [search] at h
  | succ n ih =>
    intro t h
    simp only [search] at h
    cases h1 : probe P q n with
    | none => rw [h1] at h; exact ih t h
    | some t' =>
      rw [h1] at h
      simp at h
      subst h
      exact probe_some h1

end R360793

theorem OMA.solution : type_of% @OMA.S_mo_360793.main := by
  intro P q
  have hs := R360793.search_some P q
  refine ⟨fun fuel t h => ⟨hs fuel t h, R360793.sound P t q (hs fuel t h)⟩, ?_, ?_⟩
  · intro hd
    obtain ⟨t, ht⟩ := R360793.complete P q hd
    refine ⟨Encodable.encode t + 1, t, ?_⟩
    have hp : OMA.S_mo_360793.probe P q (Encodable.encode t) = some t := by
      unfold OMA.S_mo_360793.probe
      rw [Encodable.encodek]
      simp [ht]
    simp only [OMA.S_mo_360793.search, hp]
  · rintro ⟨fuel, t, h⟩
    exact R360793.sound P t q (hs fuel t h)
