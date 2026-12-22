import OMAStatements.S_mo_271192
import Mathlib

-- Problem: mo-271192
-- Upstream: https://mathoverflow.net/questions/271192
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_271192 AddMonoidAlgebra

theorem absent {l a b} (h : ∀ c, ((a, b), c) ∉ l) : coeffOf l a b = 0 := by
  induction l <;> simp_all [coeffOf]
  grind

theorem eqb (l k) : laurEqBool l k ↔ laurEq l k := by
  simp [laurEqBool, laurEq]
  grind [absent]

noncomputable def P (l : Laur2) : AddMonoidAlgebra ℤ (ℤ × ℤ) := (l.map fun p => single p.1 p.2).sum

theorem coef (l a b) : (P l).coeff (a, b) = coeffOf l a b := by
  induction l <;> simp_all [P, coeffOf, Finsupp.single_apply]
  split <;> simp_all

theorem eqP (l k) : laurEq l k ↔ P l = P k := by
  simp [laurEq, ← coef, AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]

noncomputable def E : AddMonoidAlgebra ℤ (ℤ × ℤ) →ₐ[ℤ] ℤ := lift ℤ ℤ (ℤ × ℤ) 1

theorem ev (l) : E (P l) = eval11 l := by
  induction l <;> simp_all [P, eval11, E]

theorem evalEq {l k} (h : laurEq l k) : eval11 l = eval11 k := by
  rw [← ev, (eqP _ _).1 h, ev]

theorem plus (l k) : P (laurAdd l k) = P l + P k := by simp [P, laurAdd]

theorem times (l k) : P (laurMul l k) = P l * P k := by
  induction l <;> simp_all [P, laurMul, add_mul, ← List.sum_map_mul_left, single_mul_single, Function.comp_def]
  rfl

theorem S (l k) : P (laurSub (laurMul laurKronT l) k) + P k = P laurKronT * P l := by
  rw [← times]
  induction k <;> simp_all [laurSub, laurAdd, laurNeg, P]
  grind

theorem R : ∀ m, P (kronVar m) + P (kronVar (m + 2)) = P laurKronT * P (kronVar (m + 1))
  | (n + 1 : ℕ) => (add_comm _ _).trans (S (kronPos (n + 1)) (kronPos n))
  | 0 => S _ _
  | -1 => S _ _
  | -2 => S _ _
  | .negSucc (n + 2) => S (kronNeg (n + 4)) (kronNeg (n + 3))

theorem X (m) : laurEq (laurMul (kronVar (m - 1)) (kronVar (m + 1))) (laurAdd (laurMul (kronVar m) (kronVar m)) laurOne) := by
  refine Int.induction_on m ((eqb _ _).1 (by decide)) (fun m h => ?_) fun m h => ?_ <;>
    rw [eqP, plus, times, times] at *
  · grind [R (m - 1), R m]
  · grind [R (-m - 1), R (-m - 2)]

theorem aCong (m n : ℤ) (h : m % 5 = n % 5) : a2Var m = a2Var n := by
  simp only [a2Var, show (m - 1) % 5 = (n - 1) % 5 by omega]

theorem grow {b} (hb : 2 ≤ b) (w : ℕ → ℤ) (h0 : w 0 = 1) (h1 : w 1 = 1)
    (hr : ∀ i, w i * w (i + 2) = w (i + 1) ^ b + 1) (k : ℕ) : w (k + 1) < w (k + 2) ∧ k + 1 ≤ w (k + 1) := by
  induction k with
  | zero =>
    have := hr 0
    simp_all
  | succ k ih =>
    have := hr (k + 1)
    have := pow_le_pow_right₀ (by omega : 1 ≤ w (k + 2)) hb
    push_cast
    constructor
    · by_contra!
      nlinarith
    · grind

theorem Z (b : ℕ) (v : ℤ → ℤ) (hb : 2 ≤ b) (h1 : v 1 = 1) (h2 : v 2 = 1) (h : ∀ m, v (m - 1) * v (m + 1) = v m ^ b + 1) :
    (∀ k : ℕ, v (k + 2) < v (k + 3) ∧ k + 1 ≤ v (k + 2)) ∧ (∀ k : ℕ, v (1 - k) < v (-k) ∧ k + 1 ≤ v (1 - k)) ∧
      ∀ m N, v m = N → 1 - N ≤ m ∧ m ≤ N + 2 := by
  have r := grow hb (fun i => v (i + 1)) (by simpa) (by simpa) fun i => by grind [h (i + 2)]
  have l := grow hb (fun i => v (2 - i)) (by simpa) (by simpa) fun i => by grind [h (1 - i)]
  refine ⟨by grind, by grind, ?_⟩
  rintro m _ rfl
  obtain ⟨k, rfl | rfl⟩ : ∃ k : ℕ, m = k + 2 ∨ m = 1 - k := ⟨(max (m - 2) (1 - m)).toNat, by omega⟩
  · grind [r k]
  · grind [l k]

theorem OMA.solution : type_of% @OMA.S_mo_271192.main := by
  have z := Z 2 (fun m => eval11 (kronVar m)) le_rfl rfl rfl fun m => by
    have := congrArg E ((eqP _ _).1 (X m))
    simp only [plus, times, map_mul, map_add, ev] at this
    rw [sq]
    exact this
  refine ⟨fun n B k h => ⟨fun i j => ?_, ?_⟩, fun l k => ⟨eqb l k, evalEq⟩, ⟨fun m => ⟨aCong _ _ (by omega), (eqb _ _).1 ?_⟩, fun l => ?_⟩,
    ⟨X, fun i j n h => n ((strictMono_nat_of_lt_succ (f := fun k : ℕ => eval11 (kronVar (k + 2))) fun k => (z.1 k).1).injective (evalEq h)), fun l => ?_⟩, fun b v h i j _ k => Z b v h i j k⟩
  · grind [mutateMatrix, sgnProd, IsSkewSymm]
  · ext i j
    grind [mutateMatrix, sgnProd]
  · rw [aCong (m - 1) (m % 5 - 1) (by omega), aCong (m + 1) (m % 5 + 1) (by omega), aCong m (m % 5) (by omega)]
    obtain ⟨_, _⟩ : 0 ≤ m % 5 ∧ m % 5 < 5 := by omega
    interval_cases m % 5 <;> decide
  · simp only [decideA2, List.any_eq_true, List.mem_range, eqb]
    refine ⟨fun ⟨k, _, h⟩ => ⟨_, h⟩, fun ⟨m, h⟩ => ⟨((m - 1) % 5).toNat, by omega, ?_⟩⟩
    rwa [aCong _ m (by simp only [Int.ofNat_eq_natCast]; omega)]
  · simp only [decideKronecker, List.any_eq_true, List.mem_range, eqb]
    refine ⟨fun ⟨k, _, h⟩ => ⟨_, h⟩, fun ⟨m, h⟩ => ?_⟩
    have := z.2.2 m _ (evalEq h).symm
    refine ⟨(m + eval11 l + 1).toNat, by omega, ?_⟩
    convert h using 2
    simp only [Int.ofNat_eq_natCast]
    omega
