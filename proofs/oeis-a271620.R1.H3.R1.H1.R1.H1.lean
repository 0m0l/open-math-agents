import OMAReductions.R_oeis_a271620_R1_H3_R1_H1_R1
import Mathlib

/- Sharing Nim on the six-row band. The second coordinate need not
be a finite type. Only predecessors have their second coordinate
bounded by five. This makes the rank strictly increasing even on
edges that end outside the band. -/

namespace SharingBand

private def prev (u v : ℕ × ℕ) : Prop :=
  u.2 ≤ 5 ∧ (2*u.1+3*u.2 < 2*v.1+3*v.2 ∨
    (2*u.1+3*u.2 = 2*v.1+3*v.2 ∧ u.2 < v.2)) ∧
  ∃ t : ℕ, (t = v.1 ∨ t = v.1+3*v.2 ∨ t = 2*v.1+3*v.2) ∧
    (t = u.1 ∨ t = u.1+3*u.2 ∨ t = 2*u.1+3*u.2)

private theorem wf : WellFounded prev := by
  refine Subrelation.wf ?_ (measure fun u : ℕ × ℕ => 6*(2*u.1+3*u.2)+u.2).wf
  rintro u v ⟨le,lt,_⟩
  change 6*(2*u.1+3*u.2)+u.2 < 6*(2*v.1+3*v.2)+v.2
  omega

private theorem missing (v : ℕ × ℕ) (g : ∀ u, prev u v → ℕ) :
    ∃ c : ℕ, c = 4 ∨ ∀ u (h : prev u v), g u h ≠ c :=
  ⟨4, .inl rfl⟩

private theorem greedy :
    ∃ f : ℕ × ℕ → ℕ, ∀ v, f v ≤ 4 ∧
      ∀ c : ℕ, c < 4 → c ≤ f v → (c < f v ↔ ∃ u, prev u v ∧ f u = c) := by
  classical
  let f : ℕ × ℕ → ℕ := wf.fix fun v g => Nat.find (missing v g)
  refine ⟨f, fun v => ?_⟩
  have eq : f v = Nat.find (missing v (fun u _ => f u)) := by
    dsimp only [f]
    rw [WellFounded.fix_eq]
  have minimal (c : ℕ) (h : c = 4 ∨ ∀ u, prev u v → f u ≠ c) : f v ≤ c := by
    rw [eq]
    exact Nat.find_min' _ h
  refine ⟨minimal 4 (.inl rfl), ?_⟩
  intro c low le
  constructor
  · intro lt
    by_contra! h
    exact (not_le_of_gt lt) (minimal c (.inr h))
  rintro ⟨u,hu,huv⟩
  refine lt_of_le_of_ne le ?_
  intro ce
  have spec : f v = 4 ∨ ∀ w, prev w v → f w ≠ f v := by
    rw [eq]
    exact Nat.find_spec (missing v (fun u _ => f u))
  rcases spec with e|e
  · omega
  exact e u hu (huv.trans ce)

end SharingBand

theorem OMA.solution : OMA.R_oeis_a271620_R1_H3_R1_H1_R1.H1 := by
  obtain ⟨f,h⟩ := SharingBand.greedy
  refine ⟨fun a r => f (a,r), fun a r _ => ⟨(h (a,r)).1, ?_⟩⟩
  intro c low le
  rw [(h (a,r)).2 c low le]
  constructor
  · rintro ⟨⟨b,s⟩,⟨hs,lt,touch⟩,e⟩
    exact ⟨b,s,hs,lt,touch,e⟩
  rintro ⟨b,s,hs,lt,touch,e⟩
  exact ⟨(b,s),⟨hs,lt,touch⟩,e⟩
