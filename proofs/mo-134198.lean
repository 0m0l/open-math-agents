import OMAStatements.S_mo_134198
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_134198.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G v w hvw
    constructor
    · intro h
      exact ⟨(v, w), ⟨h, Or.inl rfl⟩, ⟨h, Or.inr rfl⟩⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, h1⟩, ⟨_, h2⟩⟩
      simp only at h1 h2 hab
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hvw
      · exact hab
      · exact G.symm hab
      · exact absurd rfl hvw
  · intro G v
    constructor
    · rintro ⟨⟨a, b⟩, ⟨hab, h1⟩, _⟩
      simp only at h1 hab
      rcases h1 with rfl | rfl
      · exact ⟨b, hab⟩
      · exact ⟨a, G.symm hab⟩
    · rintro ⟨u, hu⟩
      exact ⟨(v, u), ⟨hu, Or.inl rfl⟩, ⟨hu, Or.inl rfl⟩⟩
  · intro G v w
    constructor
    · intro h
      refine ⟨?_, (v, w), ⟨h, Or.inl rfl⟩, ⟨h, Or.inr rfl⟩⟩
      intro u hu hu'
      simp only [OMA.S_mo_134198.F_undir] at hu hu'
      subst hu
      exact G.irrefl _ (hu' ▸ h)
    · rintro ⟨hne, ⟨a, b⟩, ⟨hab, h1⟩, ⟨_, h2⟩⟩
      have hvw : v ≠ w := by
        intro e
        exact hne v rfl (by simp only [OMA.S_mo_134198.F_undir]; exact e)
      simp only at h1 h2 hab
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hvw
      · exact hab
      · exact G.symm hab
      · exact absurd rfl hvw
  · intro D
    constructor
    · intro h
      refine ⟨fun x => (h x x).2 (fun a ha => ha), ?_⟩
      intro x y z hxy hyz
      exact (h x z).2 (fun a ha => ((h y z).1 hyz) a (((h x y).1 hxy) a ha))
    · rintro ⟨hr, ht⟩ v w
      constructor
      · intro h a ha
        exact ht ha h
      · intro h
        exact h v (hr v)
  · intro D
    constructor
    · intro h
      refine ⟨fun x => (h x x).2 (fun a ha => ha), ?_⟩
      intro x y z hxy hyz
      exact (h x z).2 (fun a ha => ((h x y).1 hxy) a (((h y z).1 hyz) a ha))
    · rintro ⟨hr, ht⟩ v w
      constructor
      · intro h a ha
        exact ht h ha
      · intro h
        exact h w (hr w)
  · intro D v w
    constructor
    · intro h
      exact ⟨(v, w), ⟨h, rfl⟩, ⟨h, rfl⟩⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, h1⟩, ⟨_, h2⟩⟩
      simp only at h1 h2 hab
      subst h1; subst h2; exact hab
  · intro D v w
    constructor
    · intro h
      exact ⟨(v, w), ⟨h, rfl⟩, ⟨h, rfl⟩⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, h1⟩, ⟨_, h2⟩⟩
      simp only at h1 h2 hab
      subst h1; subst h2; exact hab
  · refine ⟨⟨Bool, fun a b => a = true → b = true⟩, ⟨false, true, fun _ => rfl, fun h => absurd (h rfl) (by decide)⟩, ?_⟩
    intro v w
    constructor
    · intro h a ha hx
      exact h (ha hx)
    · intro h
      exact h v (fun x => x)
  · refine ⟨⟨Bool, fun a b => a = false ∧ b = true⟩, ⟨false, true, rfl, rfl⟩, ?_, ?_, ?_⟩
    · intro x y z hxy hyz
      exact ⟨hxy.1, hyz.2⟩
    · intro h
      have := (h false false).2 (fun a ha => ha)
      exact absurd this.2 (by decide)
    · intro v w
      constructor
      · intro h
        exact ⟨(v, w), ⟨h, rfl⟩, ⟨h, rfl⟩⟩
      · rintro ⟨⟨a, b⟩, ⟨hab, h1⟩, ⟨_, h2⟩⟩
        simp only at h1 h2 hab
        subst h1; subst h2; exact hab
  · refine ⟨⟨Bool, fun a b => a ≠ b, fun v h => h rfl, fun h e => h e.symm⟩, false,
      ⟨(false, true), ⟨by decide, Or.inl rfl⟩, ⟨by decide, Or.inl rfl⟩⟩, fun h => h rfl, ?_⟩
    intro x y
    constructor
    · intro h
      refine ⟨?_, (x, y), ⟨h, Or.inl rfl⟩, ⟨h, Or.inr rfl⟩⟩
      intro u hu hu'
      simp only [OMA.S_mo_134198.F_undir] at hu hu'
      exact h (hu.symm.trans hu')
    · rintro ⟨hne, -⟩ e
      exact hne x rfl (by simp only [OMA.S_mo_134198.F_undir]; exact e)
