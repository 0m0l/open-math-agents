import OMAReductions.R_opg_p_vs_bpp_R1

open Computability

theorem OMA.solution : OMA.R_opg_p_vs_bpp_R1.H1 := by
  intro hcore L ⟨p, V, hV, hgap⟩
  have hsum : ∀ x : ℕ,
      ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter fun r => V (Nat.pair x r) = true).card +
      ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter fun r => V (Nat.pair x r) = false).card =
      2 ^ p.eval (encodeNat x).length := by
    intro x
    have hneg :
        (Finset.range (2 ^ p.eval (encodeNat x).length)).filter (fun r => V (Nat.pair x r) = false) =
        (Finset.range (2 ^ p.eval (encodeNat x).length)).filter (fun r => ¬ V (Nat.pair x r) = true) := by
      congr 1; ext r; cases V (Nat.pair x r) <;> simp
    rw [hneg]
    have hdisj : Disjoint ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter fun r => V (Nat.pair x r) = true)
        ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter fun r => ¬ V (Nat.pair x r) = true) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq, Finset.card_range]
  have hprom : ∀ x : ℕ,
      let m := p.eval (encodeNat x).length
      let c := ((Finset.range (2 ^ m)).filter fun r => V (Nat.pair x r) = true).card
      3 * c ≤ 2 ^ m ∨ 2 * 2 ^ m ≤ 3 * c := by
    intro x
    dsimp only
    have hs := hsum x
    have hg := hgap x
    cases hLx : L x
    · rw [hLx] at hg
      left; omega
    · rw [hLx] at hg
      right; omega
  have heq : L = (fun x : ℕ =>
      decide (2 ^ p.eval (encodeNat x).length <
        2 * ((Finset.range (2 ^ p.eval (encodeNat x).length)).filter
          fun r => V (Nat.pair x r) = true).card)) := by
    funext x
    have hs := hsum x
    have hg := hgap x
    have hpos : 0 < 2 ^ p.eval (encodeNat x).length := pow_pos (by decide) _
    cases hLx : L x
    · rw [hLx] at hg
      symm
      exact decide_eq_false (by omega)
    · rw [hLx] at hg
      symm
      exact decide_eq_true (by omega)
  rw [heq]
  exact hcore p V hV hprom
