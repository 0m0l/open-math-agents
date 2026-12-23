import OMAStatements.S_mo_355717
import Mathlib.Data.List.Basic
import Mathlib.Tactic

open OMA.S_mo_355717

namespace OMA.P_mo_355717

open GaussInt

lemma zero_add' (a : GaussInt) : add zero a = a := by
  cases a
  simp [add, zero]

lemma add_assoc' (a b c : GaussInt) : add (add a b) c = add a (add b c) := by
  simp [add, add_assoc]

lemma mul_zero' (a : GaussInt) : mul a zero = zero := by
  simp [mul, zero]

lemma mul_add' (a b c : GaussInt) : mul a (add b c) = add (mul a b) (mul a c) := by
  simp only [mul, add, GaussInt.mk.injEq]
  constructor <;> ring

lemma add_mul' (a b c : GaussInt) : mul (add a b) c = add (mul a c) (mul b c) := by
  simp only [mul, add, GaussInt.mk.injEq]
  constructor <;> ring

lemma powI_mod' (a : Nat) : powI (a % 4) = powI a := by
  simp [powI]

lemma powI_add' (a b : Nat) : powI (a + b) = mul (powI a) (powI b) := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    simp [powI, Nat.add_mod a b 4, ha, hb] <;> rfl

def total {α : Type} (l : List α) (f : α → GaussInt) : GaussInt :=
  l.foldl (fun acc x => add acc (f x)) zero

lemma fold_total {α : Type} (l : List α) (f : α → GaussInt) (a : GaussInt) :
    l.foldl (fun acc x => add acc (f x)) a = add a (total l f) := by
  induction l generalizing a with
  | nil => cases a; simp [total, add, zero]
  | cons x l ih =>
    change l.foldl _ (add a (f x)) = add a (l.foldl _ (add zero (f x)))
    rw [zero_add', ih (add a (f x)), ih (f x), add_assoc']

lemma total_cons {α : Type} (x : α) (l : List α) (f : α → GaussInt) :
    total (x :: l) f = add (f x) (total l f) := by
  unfold total
  rw [List.foldl_cons, zero_add', fold_total]
  rfl

lemma total_mul {α : Type} (l : List α) (f : α → GaussInt) (a : GaussInt) :
    total l (fun x => mul a (f x)) = mul a (total l f) := by
  induction l with
  | nil => exact (mul_zero' a).symm
  | cons x l ih => rw [total_cons, total_cons, ih, mul_add']

lemma gauss_succ (n : Nat) (q : List Bool → Nat) :
    OMA.S_mo_355717.gaussSum (n + 1) q =
      add (OMA.S_mo_355717.gaussSum n (fun v => q (false :: v))) (OMA.S_mo_355717.gaussSum n (fun v => q (true :: v))) := by
  unfold OMA.S_mo_355717.gaussSum
  rw [allBits, List.foldl_append, List.foldl_map, List.foldl_map, fold_total]
  rfl

lemma gauss_mul (n m : Nat) (q p : List Bool → Nat) :
    OMA.S_mo_355717.gaussSum (n + m) (sumQuad n q p) = mul (OMA.S_mo_355717.gaussSum n q) (OMA.S_mo_355717.gaussSum m p) := by
  induction n generalizing q with
  | zero =>
    simp only [Nat.zero_add, OMA.S_mo_355717.gaussSum, allBits, List.foldl_cons, List.foldl_nil,
      sumQuad, List.take_zero, List.drop_zero]
    change total (allBits m) (fun v => powI ((q [] + p v) % 4)) =
      mul (add zero (powI (q []))) (total (allBits m) (fun v => powI (p v)))
    simp only [powI_mod', powI_add', zero_add', total_mul]
  | succ n ih =>
    rw [Nat.succ_add, gauss_succ, gauss_succ, add_mul']
    exact congrArg₂ add (ih (fun v => q (false :: v))) (ih (fun v => q (true :: v)))

lemma xor_self (x : List Bool) : xorBits x x = zeroBits x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    cases b <;> change false :: xorBits x x = false :: zeroBits x.length <;> rw [ih]

lemma kills_two (G A : Type) [AddCommGroup G] [AddCommGroup A] (w : G → A)
    (h : ∀ x : G, x + x = 0) (hw : ∀ x y : G, w (x + y) = w x + w y)
    (x : G) : w x + w x = 0 := by
  have hz : w 0 = 0 := by
    apply add_left_cancel (a := w 0)
    simpa only [zero_add, add_zero] using (hw 0 0).symm
  rw [← hw, h, hz]

end OMA.P_mo_355717

open OMA.P_mo_355717

lemma OMA.P_mo_355717.gauss_rp_power (k : Nat) :
    OMA.S_mo_355717.gaussSum k (qRP2Sum k) = GaussInt.pow ⟨1, 1⟩ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change OMA.S_mo_355717.gaussSum (k + 1) (sumQuad 1 qRP2Pos (qRP2Sum k)) = _
    rw [Nat.add_comm k 1, gauss_mul, ih]
    rw [Nat.add_comm 1 k]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_355717.main := by
  refine ⟨kills_two, ?_, ?_, gauss_mul, ⟨?_, ?_, rfl, rfl⟩,
    ⟨gauss_rp_power, ?_, ?_, ?_, ?_, ?_⟩, ⟨rfl, ?_, ?_, rfl, rfl⟩⟩
  · intro G _ w h hw x
    have := kills_two G Int w h hw x
    omega
  · intro n B q h x hx
    have hh := h.2 x x hx hx
    rw [OMA.P_mo_355717.xor_self, hx, h.1] at hh
    cases hb : B x x <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hh ⊢ <;> omega
  · refine ⟨rfl, ?_⟩
    intro x y hx hy
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hx
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hy
    cases a <;> cases b <;> rfl
  · refine ⟨rfl, ?_⟩
    intro x y hx hy
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hx
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hy
    cases a <;> cases b <;> rfl
  · rw [gauss_rp_power]; rfl
  · rw [gauss_rp_power]; rfl
  · rw [gauss_rp_power]; rfl
  · rw [gauss_rp_power]
    exact ⟨by decide, rfl⟩
  · intro k hk hk'
    rw [gauss_rp_power]
    unfold GaussInt.isPosReal
    interval_cases k <;> decide
  · refine ⟨rfl, ?_⟩
    intro x y hx hy
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hx
    obtain ⟨c, d, rfl⟩ := List.length_eq_two.mp hy
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  · refine ⟨rfl, ?_⟩
    intro x y hx hy
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hx
    obtain ⟨c, d, rfl⟩ := List.length_eq_two.mp hy
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
