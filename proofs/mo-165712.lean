import OMAStatements.S_mo_165712
import Mathlib.Tactic

namespace OMA.P_mo_165712
open OMA.S_mo_165712

instance instCR (R : F2Ring) : _root_.CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : Neg R.Carrier := ⟨fun a => a⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : One R.Carrier := ⟨R.one⟩
  { add_assoc := R.add_assoc
    zero_add := R.zero_add
    add_zero := fun a => by
      show R.add a R.zero = a
      rw [R.add_comm]; exact R.zero_add a
    add_comm := R.add_comm
    neg_add_cancel := R.add_self
    mul_assoc := R.mul_assoc
    one_mul := R.one_mul
    mul_one := fun a => by
      show R.mul a R.one = a
      rw [R.mul_comm]; exact R.one_mul a
    left_distrib := R.left_distrib
    right_distrib := fun a b c => by
      show R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c)
      rw [R.mul_comm, R.left_distrib, R.mul_comm c, R.mul_comm c]
    zero_mul := R.zero_mul
    mul_zero := fun a => by
      show R.mul a R.zero = R.zero
      rw [R.mul_comm]; exact R.zero_mul a
    mul_comm := R.mul_comm
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem two_eq (R : F2Ring) (a : R.Carrier) : a + a = 0 := R.add_self a

theorem sumRange_eq (R : F2Ring) (m : Nat) (f : Nat → R.Carrier) :
    sumRange R m f = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

theorem ws_eq (R : F2Ring) (u v : Nat → R.Carrier) (k : Nat) :
    whitneySum R u v k = ∑ i ∈ Finset.range (k + 1), u i * v (k - i) := sumRange_eq R _ _

theorem part1 (R : F2Ring) (n : Nat) (M : OrientedMappingTorusSW R n) (k : Nat) :
    M.total k = M.vert k := by
  rw [M.bundle_split, ws_eq, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, Nat.sub_self]
  · exact mul_one (M.vert k)
  · intro i hi
    simp only [Finset.mem_range] at hi
    obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
    rw [hj]
    exact mul_zero (M.vert i)

theorem part3 (R : F2Ring) (w : Nat → R.Carrier) (r : Nat) :
    whitneySum R w w (2 * r + 1) = R.zero ∧ whitneySum R w w (2 * r) = R.mul (w r) (w r) := by
  constructor
  · rw [ws_eq, show 2 * r + 1 + 1 = (r + 1) + (r + 1) by ring, Finset.sum_range_add]
    have : ∑ x ∈ Finset.range (r + 1), w (r + 1 + x) * w (2 * r + 1 - (r + 1 + x))
        = ∑ x ∈ Finset.range (r + 1), w x * w (2 * r + 1 - x) := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [mul_comm]
      congr 2 <;> omega
    rw [this]
    exact two_eq R _
  · rw [ws_eq, show 2 * r + 1 = r + (r + 1) by ring, Finset.sum_range_add,
      Finset.sum_range_succ']
    have : ∑ x ∈ Finset.range r, w (r + (x + 1)) * w (2 * r - (r + (x + 1)))
        = ∑ x ∈ Finset.range r, w x * w (2 * r - x) := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [mul_comm]
      congr 2 <;> omega
    have e : w (r + 0) * w (2 * r - (r + 0)) = w r * w r := by
      congr 2 <;> omega
    rw [this, e, ← add_assoc, two_eq R, zero_add]
    rfl

end OMA.P_mo_165712

/-- Transport to a Mathlib ring of characteristic 2; the trivial line bundle contributes only
its degree-0 term, and in `w ∪ w` the terms `i` and `m - i` pair up and cancel, leaving the
middle square in even degree. -/
theorem OMA.solution : type_of% @OMA.S_mo_165712.main := by
  open OMA.S_mo_165712 OMA.P_mo_165712 in
  refine ⟨part1, fun R n M k hk => by rw [part1]; exact M.vert_rank k hk, part3, ?_⟩
  intro R n M k
  have h : pontryaginMod2 R M.total k = R.mul (M.total (2 * k)) (M.total (2 * k)) := by
    unfold pontryaginMod2
    rw [show 4 * k = 2 * (2 * k) by ring]
    exact (part3 R M.total (2 * k)).2
  refine ⟨h, fun hk => ?_⟩
  rw [h, part1, M.vert_rank _ hk]
  exact R.zero_mul _
