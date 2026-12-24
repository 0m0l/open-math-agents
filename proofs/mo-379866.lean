import OMAStatements.S_mo_379866
import Mathlib

open OMA.S_mo_379866

namespace OMA_Helpers

def left (a : ℤ) : Equiv.Perm Lattice where
  toFun p := (a * p.2 - p.1, p.2)
  invFun p := (a * p.2 - p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

def right (b : ℤ) : Equiv.Perm Lattice where
  toFun p := (p.1, b * p.1 - p.2)
  invFun p := (p.1, b * p.1 - p.2)
  left_inv p := by simp
  right_inv p := by simp

lemma transfer {V : Type} (K : Lattice → V) (S T : Equiv.Perm V)
    (s t : Equiv.Perm Lattice) (hs : ∀ p, S (K p) = K (s p))
    (ht : ∀ p, T (K p) = K (t p)) (m : ℕ) (p : Lattice) :
    word S T m (K p) = K (word s t m p) := by
  induction m generalizing S T s t with
  | zero => simp [word]
  | succ m ih => rw [word, word, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      ih T S t s ht hs, hs]

lemma braid (s t : Equiv.Perm Lattice) (hs : s * s = 1) (ht : t * t = 1)
    (m : ℕ) : word s t m = (s * t) ^ m * word t s m := by
  induction m generalizing s t with
  | zero => simp [word]
  | succ m ih =>
    have h : s * (t * s) ^ m = (s * t) ^ m * s := by
      clear ih
      induction m with
      | zero => simp
      | succ n hn => rw [pow_succ, ← mul_assoc, hn, pow_succ]; simp [mul_assoc]
    rw [word, word, ih t s ht hs, ← mul_assoc, h, pow_succ]
    simp [mul_assoc, ← mul_assoc t t, ht]

def rot (a b : ℤ) := left a * right b

lemma step (a b : ℤ) (p : Lattice) :
    rot a b p = (a * (b * p.1 - p.2) - p.1, b * p.1 - p.2) := rfl

lemma infinite (a b : ℤ) (hd : 4 ≤ a * b) : orderOf (rot a b) = 0 := by
  let f := fun n : ℕ => ((rot a b) ^ n) (1, 0)
  have grow (n : ℕ) : 1 ≤ (f n).1 ∧ a * (f n).2 < 2 * (f n).1 := by
    induction n with
    | zero => norm_num [f]
    | succ n ih =>
      have h := mul_le_mul_of_nonneg_right hd (show 0 ≤ (f n).1 by omega)
      rw [show f (n+1) = rot a b (f n) by simp [f, pow_succ'], step]
      dsimp
      constructor <;> nlinarith
  by_contra hn
  obtain ⟨n, he⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have eq : rot a b (f n) = (1, 0) := by
    have h := pow_orderOf_eq_one (rot a b)
    rw [he, pow_succ'] at h
    simpa [f] using congrArg (fun e : Equiv.Perm Lattice => e (1, 0)) h
  have hx := congrArg Prod.fst eq
  rw [step] at hx
  dsimp at hx
  have g := grow n
  nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ (f n).1 by omega)]

lemma period (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a = 0 ↔ b = 0) :
    orderOf (rot a b) = lengthOf (a*b) := by
  by_cases hd : 4 ≤ a * b
  · rw [infinite a b hd]
    unfold lengthOf
    split_ifs <;> omega
  have ha' : a ≤ 3 := by
    by_cases h : b = 0
    · rw [hab.mpr h]; decide
    have : 1 ≤ b := by omega
    nlinarith
  have hb' : b ≤ 3 := by
    by_cases h : a = 0
    · rw [hab.mp h]; decide
    have : 1 ≤ a := by omega
    nlinarith
  interval_cases a <;> interval_cases b <;> norm_num at hab
  all_goals norm_num at hd
  all_goals norm_num [lengthOf]
  all_goals
    refine (orderOf_eq_iff (by decide)).mpr ⟨?_, ?_⟩
    · ext p <;> norm_num [pow_succ', step] <;> ring
    · intro m hm hp he
      have h := congrArg (fun e : Equiv.Perm Lattice => e (1, 0)) he
      interval_cases m <;> norm_num [pow_succ', step] at h

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_379866.main := by
  intro a b ha hb hab V K hK S T hS hT m
  have hs : left a * left a = 1 := by ext p <;> simp [left]
  have ht : right b * right b = 1 := by ext p <;> simp [right]
  simp_rw [transfer K S T (left a) (right b) hS hT m,
    transfer K T S (right b) (left a) hT hS m, hK.eq_iff]
  rw [← Equiv.ext_iff, braid _ _ hs ht, mul_eq_right,
    ← orderOf_dvd_iff_pow_eq_one, ← period a b ha hb hab]
  rfl
