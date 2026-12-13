import OMAStatements.S_mo_438478
import Mathlib

namespace MO438478Aux

open OMA.S_mo_438478

def gen : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, n, _ => if n = 0 then [[]] else []
  | f + 1, n, m => if n = 0 then [[]] else
      (List.range (min n m)).flatMap (fun k => (gen f (n - (k + 1)) (k + 1)).map ((k + 1) :: ·))

theorem gen_complete : ∀ f : ℕ, ∀ l : List ℕ, ∀ m : ℕ, l.Pairwise (· ≥ ·) → (∀ x ∈ l, 0 < x) →
    (∀ x ∈ l, x ≤ m) → l.length ≤ f → l ∈ gen f l.sum m := by
  intro f
  induction f with
  | zero =>
    intro l m _ _ _ hlen
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [gen]
  | succ f ih =>
    intro l m hs hpos hle hlen
    cases l with
    | nil => simp [gen]
    | cons x xs =>
      have hx : 0 < x := hpos x (by simp)
      have hxm : x ≤ m := hle x (by simp)
      rw [List.pairwise_cons] at hs
      have hsum : (x :: xs).sum = x + xs.sum := List.sum_cons
      simp only [gen]
      rw [if_neg (by rw [hsum]; omega)]
      rw [List.mem_flatMap]
      refine ⟨x - 1, ?_, ?_⟩
      · rw [List.mem_range, hsum]; omega
      · rw [List.mem_map]
        refine ⟨xs, ?_, ?_⟩
        · have e1 : x - 1 + 1 = x := by omega
          rw [e1, hsum, show x + xs.sum - x = xs.sum by omega]
          exact ih xs x hs.2 (fun y hy => hpos y (by simp [hy])) (fun y hy => hs.1 y hy)
            (by simp at hlen; omega)
        · congr 1; omega

theorem len_le (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.sum_cons]
    have h1 := hpos x (by simp)
    have h2 := ih (fun y hy => hpos y (by simp [hy]))
    omega

theorem mem_gen (n : ℕ) (l : List ℕ) (h : IsPartition n l) : l ∈ gen n n n := by
  obtain ⟨hs, hpos, hsum⟩ := h
  have := gen_complete n l n hs hpos (fun x hx => hsum ▸ List.le_sum_of_mem hx)
    (hsum ▸ len_le l hpos)
  rwa [hsum] at this

theorem c12 : ∀ l ∈ gen 12 12 12,
    (hookDim l = 3696 ↔ l = [6, 3, 1, 1, 1] ∨ l = [5, 2, 2, 1, 1, 1]) ∧ hookDim l ≠ 7392 := by
  decide +kernel

theorem c13 : ∀ l ∈ gen 13 13 13,
    (hookDim l = 6864 ↔ l = [7, 4, 1, 1] ∨ l = [4, 2, 2, 2, 1, 1, 1]) ∧ hookDim l ≠ 13728 := by
  decide +kernel

theorem c15 : ∀ l ∈ gen 15 15 15,
    (hookDim l = 32032 ↔ l = [8, 5, 2] ∨ l = [3, 3, 2, 2, 2, 1, 1, 1]) ∧ hookDim l ≠ 64064 := by
  decide +kernel

end MO438478Aux

theorem OMA.solution : type_of% @OMA.S_mo_438478.main :=
  ⟨fun l hl => MO438478Aux.c12 l (MO438478Aux.mem_gen 12 l hl),
    fun l hl => MO438478Aux.c13 l (MO438478Aux.mem_gen 13 l hl),
    fun l hl => MO438478Aux.c15 l (MO438478Aux.mem_gen 15 l hl)⟩
