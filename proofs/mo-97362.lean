import OMAStatements.S_mo_97362

namespace OMA.S_mo_97362

private theorem cover_single {V : Type} [AddCommGroup V] [Module F V] (v : V) :
    cover V (Finsupp.single v 1) = v := by
  simp [cover]

theorem solution :
    (∀ (V W : Type) [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
        (g : (V →₀ F) →ₗ[F] W),
      (∀ x y, cover V x = cover V y → g x = g y) →
        ∃! h : V →ₗ[F] W, h.comp (cover V) = g) ∧
    (∃ q : F × F → F,
      (∀ (a : F) (v : F × F), q (a • v) = a • q v) ∧
      ¬ ∃ h : (F × F) →ₗ[F] F, ∀ v, h v = q v) := by
  constructor
  · intro V W _ _ _ _ g hg
    let s : V → (V →₀ F) := fun v => Finsupp.single v 1
    have hs (v : V) : cover V (s v) = v := cover_single v
    let h : V →ₗ[F] W :=
      { toFun := fun v => g (s v)
        map_add' := by
          intro v w
          rw [← map_add]
          exact hg _ _ (by rw [hs, map_add, hs, hs])
        map_smul' := by
          intro a v
          change g (s (a • v)) = a • g (s v)
          rw [← map_smul]
          exact hg _ _ (by rw [hs, map_smul, hs]) }
    refine ⟨h, ?_, ?_⟩
    · apply LinearMap.ext
      intro x
      change g (s (cover V x)) = g x
      exact hg _ _ (hs (cover V x))
    · intro k hk
      apply LinearMap.ext
      intro v
      have he := LinearMap.congr_fun hk (s v)
      change k (cover V (s v)) = g (s v) at he
      change k v = g (s v)
      simpa only [hs] using he
  · let q : F × F → F := fun v => v.1 * v.2
    refine ⟨q, ?_, ?_⟩
    · intro a v
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
      rcases ha with rfl | rfl <;> simp [q]
    · rintro ⟨h, hh⟩
      have ha : h ((1, 0) : F × F) = 0 := by simpa [q] using hh (1, 0)
      have hb : h ((0, 1) : F × F) = 0 := by simpa [q] using hh (0, 1)
      have hc : h ((1, 1) : F × F) = 1 := by simpa [q] using hh (1, 1)
      have hab : ((1, 0) : F × F) + (0, 1) = (1, 1) := by simp
      have hz := h.map_add ((1, 0) : F × F) (0, 1)
      rw [hab, ha, hb, hc, zero_add] at hz
      exact one_ne_zero hz

end OMA.S_mo_97362

theorem OMA.solution : type_of% @OMA.S_mo_97362.main := OMA.S_mo_97362.solution
