import OMAStatements.S_mo_290333
import Mathlib.Algebra.Polynomial.Degree.Operations

theorem OMA.solution : type_of% @OMA.S_mo_290333.main := by
  intro k inst mulL actL d aug HomL
  have exactAug : ∀ x, aug x = 0 ↔ ∃ y, d y = x := by
    rintro ⟨a, b⟩
    constructor
    · intro h
      exact ⟨(b, 0), Prod.ext h.symm rfl⟩
    · rintro ⟨y, hy⟩
      exact (congrArg Prod.fst hy).symm
  refine ⟨fun _ => rfl, ?_, fun _ => rfl, exactAug, fun v => ⟨(v, 0), rfl⟩, ?_, ?_⟩
  · intro x
    rw [← exactAug]
    simp [d, aug]
  · intro f x
    simpa [mulL, actL, d] using f.property.2 (0, 1) x
  · intro phi
    constructor
    · intro p q h
      apply Polynomial.ext
      intro n
      simpa [phi] using congrArg (fun g : ℕ → HomL => (g n).val (1, 0)) h
    · intro hs
      let F : HomL := ⟨aug, fun _ _ => rfl, fun _ _ => rfl⟩
      obtain ⟨p, hp⟩ := hs (fun _ => F)
      have h := congrArg (fun g : ℕ → HomL => (g (p.natDegree + 1)).val (1, 0)) hp
      have hz := Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self p.natDegree)
        (p := p)
      simpa [phi, F, aug, hz] using h
