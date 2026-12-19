import OMAStatements.S_oeis_a271620
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# First-row bounds for three-pile Sharing Nim

Ho's Theorems 2 and 4 classify the zero and one values on the first row.
The remaining indices have odd 2-adic valuation at least three.
Source: https://arxiv.org/abs/1506.06961
-/

open OMA.S_oeis_a271620
open scoped BigOperators

namespace OMA.R_oeis_a271620_R1

private theorem energy_decreases {p q : Position} (h : IsMove p q) :
    (∑ i, q i ^ 2) < ∑ i, p i ^ 2 := by
  obtain ⟨i, j, hij, k, hk, hbound, hqi, hqj, hrest⟩ := h
  let s := ((Finset.univ : Finset (Fin 3)).erase i).erase j
  have hsum (x : Position) :
      (∑ l, x l ^ 2) = (∑ l ∈ s, x l ^ 2) + x j ^ 2 + x i ^ 2 := by
    have hj : j ∈ (Finset.univ : Finset (Fin 3)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ hj]
  have hsame : (∑ l ∈ s, q l ^ 2) = ∑ l ∈ s, p l ^ 2 := by
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hrest l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))
      (Finset.ne_of_mem_erase hl)]
  have hpi : p i = q i + k := by omega
  have hkj : p j + k ≤ q i := by omega
  rw [hsum q, hsum p, hsame, hpi, hqj]
  nlinarith [Nat.mul_le_mul_left k hkj, Nat.mul_pos hk hk]

private theorem moveWellFounded : WellFounded (fun q p : Position => IsMove p q) :=
  Subrelation.wf (fun h => energy_decreases h) (measure fun p : Position => ∑ i, p i ^ 2).wf

private theorem missing (p : Position) (g : ∀ q, IsMove p q → ℕ) :
    ∃ m : ℕ, ∀ q (h : IsMove p q), g q h ≠ m := by
  classical
  let energy (x : Position) : ℕ := ∑ i, x i ^ 2
  let value (q : Position) : ℕ := if h : IsMove p q then g q h else 0
  let values : Finset ℕ := Finset.univ.image (fun q : Fin 3 → Fin (energy p) =>
    value fun i => (q i).val)
  refine ⟨values.sup id + 1, ?_⟩
  intro q h
  have hq (i : Fin 3) : q i < energy p := by
    apply lt_of_le_of_lt _ (energy_decreases h)
    exact (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (q i)).trans
      (Finset.single_le_sum (fun j _ => Nat.zero_le (q j ^ 2)) (Finset.mem_univ i))
  have hmem : g q h ∈ values := by
    apply Finset.mem_image.mpr
    refine ⟨fun i => ⟨q i, hq i⟩, Finset.mem_univ _, ?_⟩
    simp [value, h]
  exact ne_of_lt (Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem))

/-- Every position has a Grundy value because legal moves decrease the sum of squared piles. -/
theorem exists_grundy : ∃ g : Position → ℕ, IsGrundy g := by
  classical
  let g : Position → ℕ := moveWellFounded.fix fun p rec => Nat.find (missing p rec)
  refine ⟨g, fun p => ?_⟩
  have he : g p = Nat.find (missing p (fun q _ => g q)) := by
    dsimp only [g]
    rw [WellFounded.fix_eq]
  rw [he]
  exact ⟨Nat.find_spec _, fun _ hm => Nat.find_min' _ hm⟩

/-- The mex recursion determines the value of every position. -/
theorem grundy_unique {g g' : Position → ℕ} (hg : IsGrundy g) (hg' : IsGrundy g') :
    g = g' := by
  funext p
  induction p using moveWellFounded.induction with
  | h p ih =>
    have he :
        {m : ℕ | ∀ q, IsMove p q → g q ≠ m} =
          {m : ℕ | ∀ q, IsMove p q → g' q ≠ m} := by
      ext m
      simp only [Set.mem_ofPred_eq]
      exact forall_congr' fun q => forall_congr' fun h => by rw [ih q h]
    have hl := hg p
    rw [he] at hl
    exact hl.unique (hg' p)

/-- Ho's Theorem 2 gives row value zero at each positive index of even 2-adic valuation. -/
def H1 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∀ k j : ℕ, g ![0, 0, 2 ^ (2 * k) * (2 * j + 1)] = 0

/-- Ho's Theorem 4 gives row value one at each index congruent to two modulo four. -/
def H2 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g → ∀ j : ℕ, g ![0, 0, 4 * j + 2] = 1

/-- It remains to bound the row of positive indices of odd 2-adic valuation at least three. -/
def H3 : Prop :=
  ∀ g : Position → ℕ, IsGrundy g →
    ∃ B : ℕ, ∀ k j : ℕ, g ![0, 0, 2 ^ (2 * k + 3) * (2 * j + 1)] ≤ B

private theorem odd_part (n : ℕ) (hn : 0 < n) : ∃ e j : ℕ, n = 2 ^ e * (2 * j + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n % 2 = 0
    · obtain ⟨e, j, he⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨e + 1, j, ?_⟩
      calc
        n = (n / 2) * 2 := by omega
        _ = _ := by rw [he, pow_succ]; ac_rfl
    · refine ⟨0, n / 2, ?_⟩
      simp
      omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a271620.main := by
  intro h1 h2 h3
  obtain ⟨g, hg⟩ := exists_grundy
  obtain ⟨B, hB⟩ := h3 g hg
  refine ⟨g, hg, max B 1, fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    have hz : g ![0, 0, 0] ≤ 0 := (hg ![0, 0, 0]).2 (by
      rintro q ⟨i, j, hij, k, hk, hcap, hqi, hqj, hrest⟩
      fin_cases i <;> simp at hcap <;> omega)
    exact hz.trans (Nat.zero_le _)
  · obtain ⟨e, j, rfl⟩ := odd_part n (by omega)
    by_cases he : e % 2 = 0
    · rw [show e = 2 * (e / 2) by omega, h1 g hg]
      exact Nat.zero_le _
    · by_cases hOne : e = 1
      · subst e
        rw [show 2 ^ (1 : ℕ) * (2 * j + 1) = 4 * j + 2 by simp; omega, h2 g hg]
        exact le_max_right _ _
      · rw [show e = 2 * ((e - 3) / 2) + 3 by omega]
        exact (hB _ _).trans (le_max_left _ _)

end OMA.R_oeis_a271620_R1
