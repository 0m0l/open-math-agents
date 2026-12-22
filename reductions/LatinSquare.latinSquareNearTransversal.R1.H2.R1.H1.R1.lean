import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1
import Mathlib

/-!
For the cyclic table of order `2m`, select column `r` for rows `r < m`, and
column `r + 1` for the remaining rows through `2m - 2`. The first part uses the
even symbols and the second uses odd symbols, with no repeats in either part.

For the addition table of a finite field, choose a scalar `a` outside `{0, -1}`.
The cells `(x, a*x)` form a full transversal because multiplication by `a` and
by `1+a` is injective. The near transversal follows by taking all but one row.
Both constructions transfer through the row, column, and symbol bijections.

For the general group-based near-transversal theorem, see Goddyn and Halasz,
*All group-based latin squares possess near transversals*,
https://doi.org/10.1002/jcd.21701.
-/

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H1_R1

private theorem cyclic_even_near (n : ℕ) (hn : 6 ≤ n) (hEven : Even n) (L : LatinSquare n)
    (f g h : Equiv.Perm (Fin n)) (hL : ∀ i j, h (L.mat i j) = f i + g j) :
    ∃ ρ σ, IsNearTransversal L ρ σ := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = 2 * m := by
    obtain ⟨m, hm⟩ := hEven
    exact ⟨m, by omega⟩
  let R (i : Fin (2 * m - 1)) : Fin (2 * m) := ⟨i.val, by have := i.isLt; omega⟩
  let C (i : Fin (2 * m - 1)) : Fin (2 * m) :=
    ⟨if i.val < m then i.val else i.val + 1, by
      have := i.isLt
      split_ifs <;> omega⟩
  have hr : Function.Injective R := fun _ _ he =>
    Fin.ext (congrArg (fun i : Fin (2 * m) => i.val) he)
  have hc : Function.Injective C := by
    intro i j he
    apply Fin.ext
    have hv := congrArg Fin.val he
    change (if i.val < m then i.val else i.val + 1) =
      (if j.val < m then j.val else j.val + 1) at hv
    split_ifs at hv <;> omega
  have hVal (i : Fin (2 * m - 1)) :
      (R i + C i).val = if i.val < m then 2 * i.val else 2 * i.val + 1 - 2 * m := by
    rw [Fin.val_add_eq_ite]
    change (if 2 * m ≤ i.val + (if i.val < m then i.val else i.val + 1) then
        i.val + (if i.val < m then i.val else i.val + 1) - 2 * m
      else i.val + (if i.val < m then i.val else i.val + 1)) =
      if i.val < m then 2 * i.val else 2 * i.val + 1 - 2 * m
    by_cases hi : i.val < m
    · simp only [if_pos hi]
      rw [if_neg (show ¬ 2 * m ≤ i.val + i.val by omega)]
      omega
    · simp only [if_neg hi]
      rw [if_pos (show 2 * m ≤ i.val + (i.val + 1) by omega)]
      omega
  have hSum : Function.Injective (fun i => R i + C i) := by
    intro i j same
    apply Fin.ext
    have he := congrArg Fin.val same
    change (R i + C i).val = (R j + C j).val at he
    rw [hVal, hVal] at he
    split_ifs at he <;> omega
  let ρ (i : Fin (2 * m - 1)) := f.symm (R i)
  let σ (i : Fin (2 * m - 1)) := g.symm (C i)
  refine ⟨ρ, σ, f.symm.injective.comp hr, g.symm.injective.comp hc, ?_⟩
  intro i j he
  have hh := congrArg h he
  change h (L.mat (f.symm (R i)) (g.symm (C i))) =
    h (L.mat (f.symm (R j)) (g.symm (C j))) at hh
  simp only [hL, Equiv.apply_symm_apply] at hh
  exact hSum hh

private theorem field_near (n : ℕ) (hn : 6 ≤ n) (L : LatinSquare n)
    (K : Type) [Field K] (f g h : Fin n ≃ K)
    (hL : ∀ i j, h (L.mat i j) = f i + g j) : ∃ ρ σ, IsNearTransversal L ρ σ := by
  classical
  let _ : Fintype K := Fintype.ofEquiv (Fin n) f
  have hCard : Fintype.card K = n := (Fintype.card_congr f).symm.trans (Fintype.card_fin _)
  have hSmall : ({0, -1} : Finset K).card ≤ 2 := by
    calc
      _ ≤ ({-1} : Finset K).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp
  have hLarge : ({0, -1} : Finset K).card < (Finset.univ : Finset K).card := by
    rw [Finset.card_univ, hCard]
    omega
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hLarge
  have ha0 : a ≠ 0 := fun he => ha (by simp [he])
  have ha1 : 1 + a ≠ 0 := by
    intro he
    have he' : a = (-1 : K) := by
      calc
        a = (1 + a) - 1 := by ring
        _ = -1 := by rw [he, zero_sub]
    exact ha (by simp [he'])
  let R (i : Fin (n - 1)) : Fin n := ⟨i.val, by have := i.isLt; omega⟩
  let C (i : Fin (n - 1)) := g.symm (a * f (R i))
  have hR : Function.Injective R := fun _ _ he =>
    Fin.ext (congrArg (fun i : Fin n => i.val) he)
  have hVal (i : Fin (n - 1)) : h (L.mat (R i) (C i)) = (1 + a) * f (R i) := by
    rw [hL, show g (C i) = a * f (R i) from g.apply_symm_apply _]
    ring
  refine ⟨R, C, hR, ?_, ?_⟩
  · intro i j he
    apply hR
    apply f.injective
    apply mul_left_cancel₀ ha0
    exact g.symm.injective he
  · intro i j he
    apply hR
    apply f.injective
    apply mul_left_cancel₀ ha1
    simpa only [hVal] using congrArg h he

/-- The remaining orders divisible by four. -/
def H1 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → Even n → n % 4 = 0 → ∀ (L : LatinSquare n),
    (¬ ∃ f g h : Equiv.Perm (Fin n), ∀ i j, h (L.mat i j) = f i + g j) →
    (¬ ∃ (K : Type) (_ : Field K) (f g h : Fin n ≃ K), ∀ i j, h (L.mat i j) = f i + g j) →
    ∃ ρ σ, IsNearTransversal L ρ σ

/-- The remaining orders congruent to two modulo four. -/
def H2 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → Even n → n % 4 = 2 → ∀ (L : LatinSquare n),
    (¬ ∃ f g h : Equiv.Perm (Fin n), ∀ i j, h (L.mat i j) = f i + g j) →
    (¬ ∃ (K : Type) (_ : Field K) (f g h : Fin n ≃ K), ∀ i j, h (L.mat i j) = f i + g j) →
    ∃ ρ σ, IsNearTransversal L ρ σ

theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1.H1 := by
  intro four two n hn he L
  by_cases hCyclic : ∃ f g h : Equiv.Perm (Fin n), ∀ i j, h (L.mat i j) = f i + g j
  · obtain ⟨f, g, h, hL⟩ := hCyclic
    exact cyclic_even_near n hn he L f g h hL
  by_cases hField : ∃ (K : Type) (_ : Field K) (f g h : Fin n ≃ K), ∀ i j, h (L.mat i j) = f i + g j
  · obtain ⟨K, hK, f, g, h, hL⟩ := hField
    letI : Field K := hK
    exact field_near n hn L K f g h hL
  by_cases hFour : n % 4 = 0
  · exact four n hn he hFour L hCyclic hField
  · have hTwo : n % 4 = 2 := by obtain ⟨m, hm⟩ := he; omega
    exact two n hn he hTwo L hCyclic hField

end OMA.R_LatinSquare_latinSquareNearTransversal_R1_H2_R1_H1_R1
