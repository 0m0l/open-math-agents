import OMAStatements.S_mo_355717
import Mathlib

-- Problem: mo-355717
-- Upstream: https://mathoverflow.net/questions/355717
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_355717
open OMA.S_mo_355717 GaussInt

lemma roots (a b : Nat) :
    powI ((a+b)%4) = mul (powI a) (powI b) := by
  have small (i j : Nat) (hi : i < 4) (hj : j < 4) :
      powI ((i+j)%4) = mul (powI i) (powI j) := by
    interval_cases i <;> interval_cases j <;> rfl
  simpa only [← Nat.add_mod, powI, Nat.mod_mod] using
    small (a%4) (b%4) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

def total (l : List (List Bool)) (q : List Bool → Nat) :=
  l.foldl (fun z v => add z (powI (q v))) zero

lemma acc (l : List (List Bool)) (q : List Bool → Nat) (z : GaussInt) :
    l.foldl (fun w v => add w (powI (q v))) z = add z (total l q) := by
  induction l generalizing z with
  | nil => simp [total, add, zero]
  | cons v l ih =>
    unfold total
    rw [List.foldl_cons, List.foldl_cons, ih, ih (add zero _)]
    simp [add, zero, add_assoc]

lemma step (n : Nat) (q : List Bool → Nat) :
    gaussSum (n+1) q = add (gaussSum n (fun v => q (false :: v)))
      (gaussSum n (fun v => q (true :: v))) := by
  unfold OMA.S_mo_355717.gaussSum
  rw [allBits, List.foldl_append, acc, List.foldl_map]
  unfold total
  rw [List.foldl_map]

lemma scale (l : List (List Bool)) (a : Nat) (q : List Bool → Nat) :
    total l (fun v => (a + q v)%4) = mul (powI a) (total l q) := by
  induction l with
  | nil => simp [total, zero, mul]
  | cons v l ih =>
    unfold total
    rw [List.foldl_cons, List.foldl_cons, acc, acc l q, ih, roots]
    simp [zero, add, mul]
    constructor <;> ring

lemma product (m n : Nat) (p q : List Bool → Nat) :
    gaussSum (m+n) (sumQuad m p q) = mul (gaussSum m p) (gaussSum n q) := by
  induction m generalizing p with
  | zero =>
    rw [Nat.zero_add]
    change total (allBits n) (fun v => (p [] + q v)%4) = _
    rw [scale]
    simp [OMA.S_mo_355717.gaussSum, allBits, add, zero, total]
  | succ m ih =>
    rw [Nat.succ_add, step, step m p]
    change add (gaussSum (m+n) (sumQuad m (fun v => p (false :: v)) q))
      (gaussSum (m+n) (sumQuad m (fun v => p (true :: v)) q)) = _
    rw [ih, ih]
    simp [add, mul]
    constructor <;> ring

lemma powers (k : Nat) : gaussSum k (qRP2Sum k) = pow ⟨1,1⟩ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [qRP2Sum, pow, Nat.add_comm k 1, product, ih]
    rfl

lemma bits (x : List Bool) : x ∈ allBits x.length := by
  induction x with
  | nil => simp [allBits]
  | cons a x ih => cases a <;> simp [allBits, ih]

lemma diag (x : List Bool) : xorBits x x = zeroBits x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    unfold xorBits zeroBits at *
    cases a <;> simp [List.replicate_succ]

lemma torsion (G A : Type) [AddCommGroup G] [AddCommGroup A] (ω : G → A)
    (h : ∀ x : G, x + x = 0) (f : ∀ x y, ω (x+y) = ω x + ω y) (x : G) :
    ω x + ω x = 0 := by
  rw [← f, h]
  exact add_left_cancel ((f 0 0).symm.trans (by simp))

end OMA.Aux_mo_355717

open OMA.Aux_mo_355717 OMA.S_mo_355717

theorem OMA.solution : type_of% @OMA.S_mo_355717.main := by
  refine ⟨torsion, ?_, ?_, product, ⟨?_, ?_, rfl, rfl⟩,
    ⟨powers, ?_, ?_, ?_, ?_, ?_⟩, ⟨rfl, ?_, ?_, rfl, rfl⟩⟩
  · intro G inst ω h f x
    have := torsion G Int ω h f x
    omega
  · rintro n B q ⟨hz, h⟩ x rfl
    specialize h x x rfl rfl
    rw [diag, hz] at h
    cases e : B x x <;> simp [e] at h ⊢ <;> omega
  all_goals
    first
    | rw [powers]; rfl
    | rw [powers]; exact ⟨by decide, rfl⟩
    | intro k hk hu; rw [powers]; unfold GaussInt.isPosReal; interval_cases k <;> decide
    | refine ⟨rfl, ?_⟩
      intro x y hx hy
      have u := bits x
      have v := bits y
      rw [hx] at u
      rw [hy] at v
      simp [allBits] at u v
      first
      | rcases u with (rfl | rfl) <;> rcases v with (rfl | rfl) <;> rfl
      | rcases u with (rfl | rfl | rfl | rfl) <;>
          rcases v with (rfl | rfl | rfl | rfl) <;> rfl
