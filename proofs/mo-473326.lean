import OMAStatements.S_mo_473326

namespace OMA.S_mo_473326.Solution

private def prepend (n : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => n
  | x + 1 => g x

private lemma tracks_iff_eval {k : ℕ} (ρ : Fin k → ℕ) (φ : ArithNNF k) :
    (∃ f : ℕ → ℕ, Tracks f ρ φ) ↔ evalNNF ρ φ := by
  induction φ with
  | eq s t => simp [Tracks, evalNNF]
  | neq s t => simp [Tracks, evalNNF]
  | and ψ θ ihψ ihθ =>
    simp only [Tracks, evalNNF]
    constructor
    · rintro ⟨f, hψ, hθ⟩
      exact ⟨(ihψ ρ).mp ⟨_, hψ⟩, (ihθ ρ).mp ⟨_, hθ⟩⟩
    · rintro ⟨hψ, hθ⟩
      obtain ⟨g, hg⟩ := (ihψ ρ).mpr hψ
      obtain ⟨h, hh⟩ := (ihθ ρ).mpr hθ
      let f := fun n : ℕ => if n % 2 = 0 then g (n / 2) else h (n / 2)
      have even : (fun x => f (2 * x)) = g := by
        funext x
        simp [f, show (2 * x) % 2 = 0 by omega, show (2 * x) / 2 = x by omega]
      have odd : (fun x => f (2 * x + 1)) = h := by
        funext x
        simp [f, show (2 * x + 1) % 2 = 1 by omega, show (2 * x + 1) / 2 = x by omega]
      refine ⟨f, ?_⟩
      rw [even, odd]
      exact ⟨hg, hh⟩
  | or ψ θ ihψ ihθ =>
    simp only [Tracks, evalNNF]
    constructor
    · rintro ⟨f, ⟨_, hψ⟩ | ⟨_, hθ⟩⟩
      · exact Or.inl ((ihψ ρ).mp ⟨_, hψ⟩)
      · exact Or.inr ((ihθ ρ).mp ⟨_, hθ⟩)
    · rintro (hψ | hθ)
      · obtain ⟨g, hg⟩ := (ihψ ρ).mpr hψ
        exact ⟨prepend 0 g, Or.inl ⟨rfl, hg⟩⟩
      · obtain ⟨h, hh⟩ := (ihθ ρ).mpr hθ
        exact ⟨prepend 1 h, Or.inr ⟨rfl, hh⟩⟩
  | ex ψ ihψ =>
    simp only [Tracks, evalNNF]
    constructor
    · rintro ⟨f, hψ⟩
      exact ⟨f 0, (ihψ (Fin.cons (f 0) ρ)).mp ⟨_, hψ⟩⟩
    · rintro ⟨n, hψ⟩
      obtain ⟨g, hg⟩ := (ihψ (Fin.cons n ρ)).mpr hψ
      exact ⟨prepend n g, hg⟩
  | all ψ ihψ =>
    simp only [Tracks, evalNNF]
    constructor
    · rintro ⟨f, hψ⟩ n
      exact (ihψ (Fin.cons n ρ)).mp ⟨_, hψ n⟩
    · intro hψ
      have hex := fun n : ℕ => (ihψ (Fin.cons n ρ)).mpr (hψ n)
      let G := fun n => Classical.choose (hex n)
      refine ⟨fun m => G (Nat.unpair m).1 (Nat.unpair m).2, ?_⟩
      intro n
      simp only [Nat.unpair_pair]
      exact Classical.choose_spec (hex n)

end OMA.S_mo_473326.Solution

theorem OMA.solution : type_of% @OMA.S_mo_473326.main := by
  intro φ
  exact OMA.S_mo_473326.Solution.tracks_iff_eval Fin.elim0 φ
