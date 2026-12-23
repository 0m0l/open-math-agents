import FormalConjectures.Paper.LatinSquare

namespace OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R2

-- Credit: @bigdegenenergy

/-- The cyclic-isotope case: independently relabel rows, columns and symbols
so that the resulting table is addition modulo the order. -/
def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 9 → Odd n → ∀ (L : LatinSquare n),
    (∃ r c s : Fin n ≃ Fin n, ∀ i j, s (L.mat i j) = r i + c j) →
    ∃ σ, IsTransversal L σ

/-- The remaining case, in which no cyclic isotopy exists. -/
def H2 : Prop :=
  ∀ (n : ℕ), n ≤ 9 → Odd n → ∀ (L : LatinSquare n),
    (¬ ∃ r c s : Fin n ≃ Fin n, ∀ i j, s (L.mat i j) = r i + c j) →
    ∃ σ, IsTransversal L σ

private theorem doubling_injective {n : ℕ} (hn : Odd n) :
    Function.Injective (fun a : Fin n => a + a) := by
  obtain ⟨k, hk⟩ := hn
  have residue (a : ℕ) (ha : a < n) :
      (a + a) % n = if a + a < n then a + a else a + a - n := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  intro a b hab
  replace hab := congrArg Fin.val hab
  simp only [Fin.val_add] at hab
  rw [residue a.val a.isLt, residue b.val b.isLt] at hab
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  split at hab <;> split at hab <;> omega

/-- Pull the cyclic diagonal back by choosing the column whose label matches
that of the current row. The symbol labels on this diagonal are the doubles. -/
theorem cyclic_case : H1 := by
  intro n _ hn L ⟨r, c, s, h⟩
  refine ⟨fun i => c.symm (r i), c.symm.injective.comp r.injective, ?_⟩
  intro a b hab
  apply r.injective
  apply doubling_injective hn
  have hs := congrArg s hab
  change s (L.mat a (c.symm (r a))) = s (L.mat b (c.symm (r b))) at hs
  simpa only [h, Equiv.apply_symm_apply] using hs

theorem main : H1 → H2 → type_of% @LatinSquare.oddOrderLeq9LatinSquareTransversal := by
  intro hcyclic hother n hle hn L
  by_cases h : ∃ r c s : Fin n ≃ Fin n, ∀ i j, s (L.mat i j) = r i + c j
  · exact hcyclic n hle hn L h
  · exact hother n hle hn L h

end OMA.R_LatinSquare_oddOrderLeq9LatinSquareTransversal_R2
