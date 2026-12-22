import OMAStatements.S_mo_290654
import Mathlib

-- Problem: mo-290654
-- Upstream: https://mathoverflow.net/questions/290654
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_290654
open OMA.S_mo_290654 Polynomial

def value (g : ℕ) : ℚ := 1 / 2 * 2 ^ g

lemma inj : Function.Injective value := by
  intro i j h
  unfold value at h
  exact (pow_right_strictMono₀ (show (1 : ℚ) < 2 by norm_num)).injective
    (mul_left_cancel₀ (by norm_num : (1 / 2 : ℚ) ≠ 0) h)

lemma power (x : ℚ) (g : ℕ) : ratPow x g = x ^ g := by
  induction g <;> simp [ratPow, pow_succ, *]

noncomputable def factor (g : ℕ) : ℚ[X] := X + C (value g)

noncomputable def poly (l : List ℕ) : ℚ[X] := (l.map factor).prod

lemma root (g : ℕ) (l : List ℕ) : eval (-value g) (poly l) = 0 ↔ g ∈ l := by
  induction l with
  | nil => simp [poly]
  | cons a l ih =>
    change eval _ (factor a * poly l) = 0 ↔ _
    rw [eval_mul, mul_eq_zero, ih, List.mem_cons]
    rw [factor, eval_add, eval_X, eval_C, neg_add_eq_zero, inj.eq_iff]

lemma recover (l r : List ℕ) (h : poly l = poly r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact List.Perm.refl _
    | cons a r =>
      have ha := (root a (a :: r)).mpr (by simp)
      rw [← h] at ha
      simp [poly] at ha
  | cons a l ih =>
    have ha := (root a (a :: l)).mpr (by simp)
    rw [h] at ha
    have p := List.perm_cons_erase ((root a r).mp ha)
    have e : poly r = poly (a :: r.erase a) := (p.map factor).prod_eq
    rw [e] at h
    change factor a * poly l = factor a * poly (r.erase a) at h
    exact (List.Perm.cons a (ih _ (mul_left_cancel₀ (X_add_C_ne_zero _) h))).trans p.symm

def weights (n : ℕ) : List ℚ := 1 / 2 :: List.replicate n 1

lemma genus (n g : ℕ) : frobGenus (weights n) g = eval (n : ℚ) (factor g) := by
  have ones : frobGenus (List.replicate n 1) g = (n : ℚ) := by
    induction n with
    | zero => simp [frobGenus, ratSum]
    | succ n ih =>
      unfold frobGenus at *
      rw [List.replicate_succ, List.map_cons, ratSum, ih]
      simp [power, add_comm]
  unfold frobGenus at *
  rw [weights, List.map_cons, ratSum, ones]
  norm_num [power, factor, value, add_comm]

lemma surface (n : ℕ) (l : List ℕ) :
    frobSurface (weights n) l = eval (n : ℚ) (poly l) := by
  induction l with
  | nil => simp [frobSurface, ratProd, poly]
  | cons a l ih =>
    change frobGenus (weights n) a * frobSurface (weights n) l =
      eval _ (factor a * poly l)
    rw [genus, ih, eval_mul]

end OMA.Aux_mo_290654

open OMA.S_mo_290654 OMA.Aux_mo_290654

theorem OMA.solution : type_of% @OMA.S_mo_290654.main := by
  refine ⟨⟨1 / 2, by norm_num, ?_⟩, ?_, ?_⟩
  · intro i j h
    apply inj
    norm_num [frobGenus, ratSum, power, value] at h ⊢
    exact h
  · intro θ _
    simp only [frobSurface, List.map_cons, List.map_nil, ratProd, frobGenus,
      ratSum, ratPow, add_zero]
    ring
  · intro l r h
    apply List.Perm.count_eq
    apply recover
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨n, rfl⟩
    change Polynomial.eval (n : ℚ) (poly l) = Polynomial.eval (n : ℚ) (poly r)
    rw [← surface, ← surface]
    apply h
    intro θ ht
    simp [weights, List.mem_replicate] at ht
    rcases ht with rfl | ⟨_, rfl⟩ <;> norm_num
