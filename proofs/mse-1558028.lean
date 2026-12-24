import OMAStatements.S_mse_1558028

open OMA.S_mse_1558028

theorem OMA.solution : type_of% @OMA.S_mse_1558028.main := by
  have part1 :
      ∀ (H G : Type _) [Group H] [Group G] (f : H →* G) (n : ℕ),
        (∀ (k : Fin (n + 2)) (x : BarSimplex H (n + 1)),
          barMap f (barFace k x) = barFace k (barMap f x)) ∧
        (∀ (k : Fin (n + 1)) (x : BarSimplex H n),
          barMap f (barDegen k x) = barDegen k (barMap f x)) := by
    intro H G _ _ f n
    constructor
    · intro k x
      funext i
      simp only [barMap, barFace]
      split_ifs <;> simp [map_mul]
    · intro k x
      funext i
      simp only [barMap, barDegen]
      split_ifs <;> simp [map_one]
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro H G _ _ f hf
    refine ⟨{ toFun := f, map_one' := ?_, map_mul' := hf }, fun _ => rfl, ?_⟩
    · apply mul_left_cancel (a := f 1)
      simpa only [one_mul, mul_one] using (hf 1 1).symm
    · intro n k x
      exact (part1 H G _ n).1 k x
  · refine ⟨fun _ _ => false, fun a b => a && b, ?_, ?_, ?_⟩
    · intro a b c
      cases a <;> cases b <;> cases c <;> rfl
    · intro a b c
      cases a <;> cases b <;> cases c <;> rfl
    · rintro ⟨h, hh⟩
      have h0 := hh false false
      have h1 := hh true true
      simp [z2Add] at h0 h1
      cases h false <;> cases h true <;> simp_all
  · refine ⟨fun a b c => a && b && c, ?_, ?_⟩
    · intro a b c d
      cases a <;> cases b <;> cases c <;> cases d <;> rfl
    · rintro ⟨μ, hμ⟩
      have h1 := hμ true true true
      have h2 := hμ true false true
      simp [z2Add] at h1 h2
      cases μ false true <;> cases μ true false <;> cases μ true true <;> simp_all
