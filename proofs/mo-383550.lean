import OMAStatements.S_mo_383550
import Mathlib

open OMA.S_mo_383550 in
theorem OMA.solution : type_of% @OMA.S_mo_383550.main := by
  intro V _ g d D hD X h
  induction h with
  | @input X hd hsum =>
    intro C hC
    have hle := g.component_le hC
    have h1 : g.dim C ≤ d := le_trans (g.dim_mono hle) hd
    refine ⟨h1, ?_⟩
    have h2 : g.degree C ≤ D := le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hC) hsum
    exact le_trans h2 (Nat.le_self_pow (pow_ne_zero _ two_ne_zero) D)
  | @inter X Y hX hY ihX ihY =>
    intro C hC
    have hCirr := g.component_irred hC
    have hCle := g.component_le hC
    obtain ⟨A, hA, hCA⟩ := g.cover hCirr (le_trans hCle inf_le_left)
    obtain ⟨B, hB, hCB⟩ := g.cover hCirr (le_trans hCle inf_le_right)
    have hAirr := g.component_irred hA
    have hBirr := g.component_irred hB
    obtain ⟨C', hC', hCC'⟩ := g.cover hCirr (le_inf hCA hCB)
    have hC'le : C' ≤ X ⊓ Y :=
      le_trans (g.component_le hC') (inf_le_inf (g.component_le hA) (g.component_le hB))
    have heq : C' = C := g.maximal hC (g.component_irred hC') hCC' hC'le
    subst heq
    have hbez := g.bezout hAirr hBirr hC'
    obtain ⟨hAd, hAD⟩ := ihX A hA
    obtain ⟨hBd, hBD⟩ := ihY B hB
    have hdimA : g.dim C' ≤ g.dim A := g.dim_mono hCA
    have hdimB : g.dim C' ≤ g.dim B := g.dim_mono hCB
    refine ⟨le_trans hdimA hAd, ?_⟩
    by_cases e1 : C' = A
    · subst e1; exact hAD
    by_cases e2 : C' = B
    · subst e2; exact hBD
    have sA : g.dim C' < g.dim A := g.dim_strict hCirr hAirr (lt_of_le_of_ne hCA e1)
    have sB : g.dim C' < g.dim B := g.dim_strict hCirr hBirr (lt_of_le_of_ne hCB e2)
    obtain ⟨k, hk⟩ : ∃ k, d - g.dim C' = k + 1 := ⟨d - g.dim C' - 1, by omega⟩
    have kA : d - g.dim A ≤ k := by omega
    have kB : d - g.dim B ≤ k := by omega
    have pA : g.degree A ≤ D ^ (2 ^ k) :=
      le_trans hAD (Nat.pow_le_pow_right hD (Nat.pow_le_pow_right two_pos kA))
    have pB : g.degree B ≤ D ^ (2 ^ k) :=
      le_trans hBD (Nat.pow_le_pow_right hD (Nat.pow_le_pow_right two_pos kB))
    rw [hk]
    calc g.degree C' ≤ g.degree A * g.degree B := hbez
      _ ≤ D ^ (2 ^ k) * D ^ (2 ^ k) := Nat.mul_le_mul pA pB
      _ = D ^ (2 ^ (k + 1)) := by rw [← pow_add, pow_succ, mul_two]
  | @bracket X C hX hC ih =>
    intro C' hC'
    have heq : C = C' := g.maximal hC' (g.component_irred hC) (g.component_le hC') le_rfl
    subst heq
    exact ih C hC
