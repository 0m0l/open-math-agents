import OMAStatements.S_mo_272454
import Mathlib

open OMA.S_mo_272454

theorem OMA.solution : type_of% @OMA.S_mo_272454.main := by
  let S n (a b : ℤ) (h : Grid) x y :=
    if x ≤ y ∧ y ≤ n then h x y - b * x + (a + b) * y else 0
  have H {n} {α β γ : Weight n} {h} (p : IsHive α β γ h) a b :
      IsHive (addWeight α a) (addWeight β b) (addWeight γ (a + b)) (S n a b h) := by
    refine ⟨by simp [S, p.1], fun _ _ c => by simp [S, c], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hx hy; dsimp [S]; split_ifs <;> try omega
      linarith [p.3 x y hx hy]
    · intro x y hx hy; dsimp [S]; split_ifs <;> try omega
      linarith [p.4 x y hx hy]
    · intro x y hx hy; dsimp [S]; split_ifs <;> try omega
      linarith [p.5 x y hx hy]
    · intro i; have := i.2; dsimp [S, addWeight]; split_ifs <;> try omega
      linarith [p.6 i]
    · intro i; have := i.2; dsimp [S, addWeight]; split_ifs <;> try omega
      rw [show ((n - (i.1 + 1) : ℕ) : ℤ) = (n - i.1 : ℕ) - 1 by omega]; linarith [p.7 i]
    · intro i; have := i.2; dsimp [S, addWeight]; split_ifs <;> try omega
      linarith [p.8 i]
  have lr {n} {α β γ : Weight n} (h : Hive α β γ) a b :
      S n (-a) (-b) (S n a b h.1) = h.1 := by
    funext x y; by_cases c : x ≤ y ∧ y ≤ n <;> simp [S, c, h.2.2]; ring
  have E n (α β γ : Weight n) a b :
      Hive α β γ ≃ Hive (addWeight α a) (addWeight β b) (addWeight γ (a + b)) :=
    { toFun := fun h => ⟨S n a b h.1, H h.2 a b⟩
      invFun := fun h => ⟨S n (-a) (-b) h.1, by
        have p := H h.2 (-a) (-b)
        have w {v : Weight n} {c} : addWeight (addWeight v c) (-c) = v := by
          funext i; simp [addWeight]
        rwa [w, w, show -a + -b = -(a + b) by ring, w] at p⟩
      left_inv := fun h => Subtype.ext (lr h a b)
      right_inv := fun h => Subtype.ext (by simpa using lr h (-a) (-b)) }
  refine ⟨fun n α β γ a b => ⟨E n α β γ a b⟩, fun n k _ F α β γ hα hβ hγ => ?_⟩
  obtain ⟨A, hA⟩ := Finite.bddBelow_range α
  obtain ⟨B, hB⟩ := Finite.bddBelow_range β
  obtain ⟨C, hC⟩ := Finite.bddBelow_range γ
  let d := max 0 (-A) + max 0 (-B) + max 0 (-C)
  have dm {v : Weight n} (hv : dominant v) c : dominant (addWeight v c) :=
    fun i j h => add_le_add_left (hv i j h) _
  have hs := F (addWeight α d) (addWeight β d) (addWeight γ (d + d))
    (dm hα _) (dm hβ _) (dm hγ _)
    (fun i => by have := hA ⟨i, rfl⟩; dsimp [addWeight, d]; omega)
    (fun i => by have := hB ⟨i, rfl⟩; dsimp [addWeight, d]; omega)
    (fun i => by have := hC ⟨i, rfl⟩; dsimp [addWeight, d]; omega)
  have sc (v : Weight n) c :
      scaleWeight (addWeight v c) k = addWeight (scaleWeight v k) (k * c) := by
    funext i; dsimp [scaleWeight, addWeight]; ring
  unfold Saturates at hs ⊢
  rw [sc, sc, sc, mul_add _ d d] at hs
  exact (E n α β γ d d).nonempty_congr.trans <|
    hs.trans (E n _ _ _ (k * d) (k * d)).nonempty_congr.symm
