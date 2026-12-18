import OMAReductions.R_oeis_a254680_R1
import Mathlib

/-!
# Certificates for the representation counts in A254680

The three nonnegative summands are a triangular number, an even square and
a second pentagonal number. Encode each summand as a power of a fixed radix.
Their product records all possible triples. The radix exceeds the size of
the entire coordinate box, so the digit in position m counts exactly the
triples of weight m. The coordinate bounds cover every m up to 86000.

The first 170 witnesses agree with Zhi-Wei Sun's published table. The
remaining witnesses were found by enumerating triples. The kernel checks
the representation count of every displayed witness, including 171 to 256.
Source https://oeis.org/A254680/b254680.txt
Credit: @i-qedaudit
-/

namespace RepresentationCounts

open Finset

/-- Each coefficient counts a fiber when the entire index set is smaller
than the radix. Positive degrees suffice for the witness table. -/
theorem digit_of_sum {α : Type*} (s : Finset α) (w : α → ℕ) {b m : ℕ}
    (hb : 0 < b) (hsize : s.card < b) (hm : 0 < m) :
    (∑ i ∈ s, b^(w i)) / b^m % b = (s.filter fun i ↦ w i = m).card := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let lo := s.filter fun i ↦ w i < d+1
  let rest := s.filter fun i ↦ ¬w i < d+1
  let mid := rest.filter fun i ↦ w i = d+1
  let hi := rest.filter fun i ↦ ¬w i = d+1
  have split₁ := sum_filter_add_sum_filter_not s (fun i ↦ w i < d+1) (fun i ↦ b^(w i))
  have split₂ := sum_filter_add_sum_filter_not rest (fun i ↦ w i = d+1) (fun i ↦ b^(w i))
  change (∑ i ∈ lo, b^(w i)) + (∑ i ∈ rest, b^(w i)) = _ at split₁
  change (∑ i ∈ mid, b^(w i)) + (∑ i ∈ hi, b^(w i)) = _ at split₂
  have mid_eq : mid = s.filter (fun i ↦ w i = d+1) := by
    ext i
    simp only [mid,rest,mem_filter]
    constructor
    · rintro ⟨⟨hs,_⟩,he⟩
      exact ⟨hs,he⟩
    · rintro ⟨hs,he⟩
      exact ⟨⟨hs,by omega⟩,he⟩
  have low : (∑ i ∈ lo, b^(w i)) < b^(d+1) := by
    calc
      _ ≤ ∑ _i ∈ lo, b^d := sum_le_sum (fun i hi ↦ Nat.pow_le_pow_right hb
        (by have := (mem_filter.mp hi).2; omega))
      _ = lo.card*b^d := sum_const_nat (fun _ _ ↦ rfl)
      _ < b*b^d := Nat.mul_lt_mul_of_pos_right
        ((card_filter_le _ _).trans_lt hsize) (Nat.pow_pos hb)
      _ = b^(d+1) := by rw [pow_succ, mul_comm]
  have middle : (∑ i ∈ mid, b^(w i)) = mid.card*b^(d+1) := by
    exact sum_const_nat (fun i hi ↦ congrArg (b^·) (mem_filter.mp hi).2)
  have high : b^(d+1+1) ∣ ∑ i ∈ hi, b^(w i) := by
    apply dvd_sum
    intro i h
    have h₀ := (mem_filter.mp (mem_filter.mp h).1).2
    have h₁ := (mem_filter.mp h).2
    apply Nat.pow_dvd_pow
    omega
  obtain ⟨z,hz⟩ := high
  have collect : (∑ i ∈ s, b^(w i)) =
      (∑ i ∈ lo, b^(w i)) + (mid.card+b*z)*b^(d+1) := by
    rw [← split₁, ← split₂, middle, hz, pow_succ b (d+1)]
    ring
  have small : mid.card < b := mid_eq ▸ (card_filter_le _ _).trans_lt hsize
  rw [collect, Nat.add_mul_div_right _ _ (Nat.pow_pos hb), Nat.div_eq_of_lt low, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small, mid_eq]


def tri (x : ℕ) := x*(x+1)/2
def evenSq (y : ℕ) := (2*y)^2
def pent (z : ℕ) := z*(3*z+1)/2
def base : ℕ := 16777216
def packed : ℕ :=
  (∑ x ∈ range 415, base^(tri x)) *
  ((∑ y ∈ range 147, base^(evenSq y)) * (∑ z ∈ range 240, base^(pent z)))
def coefficient (m : ℕ) := packed / base^m % base

def box : Finset (ℕ × ℕ × ℕ) := range 415 ×ˢ range 147 ×ˢ range 240
def weight (p : ℕ × ℕ × ℕ) : ℕ := tri p.1 + evenSq p.2.1 + pent p.2.2

theorem expand_packed : packed = ∑ v ∈ box, base^(weight v) := by
  simp only [box, weight, sum_product, pow_add]
  unfold packed
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro y _
  rw [← mul_assoc, mul_sum]

theorem coordinate_bounds {x y z m : ℕ} (hw : tri x + evenSq y + pent z = m) :
    x ≤ m ∧ y ≤ m ∧ z ≤ m := by
  have ht : x ≤ tri x := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    nlinarith [Nat.le_mul_self x]
  have hy : y ≤ evenSq y := by
    unfold evenSq
    nlinarith [Nat.le_mul_self y]
  have hz : z ≤ pent z := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    nlinarith [Nat.le_mul_self z]
  omega

theorem box_bounds {x y z m : ℕ} (hw : tri x + evenSq y + pent z = m) (hm : m ≤ 86000) :
    x < 415 ∧ y < 147 ∧ z < 240 := by
  have ht : 415 ≤ x → 86320 ≤ tri x := fun h ↦
    Nat.div_le_div_right (c := 2) (Nat.mul_le_mul h (Nat.add_le_add_right h 1))
  have hy : 147 ≤ y → 86436 ≤ evenSq y := fun h ↦
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h) 2
  have hz : 240 ≤ z → 86520 ≤ pent z := fun h ↦
    Nat.div_le_div_right (c := 2) (Nat.mul_le_mul h (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 1))
  omega

theorem box_count_eq {m : ℕ} (hm : m ≤ 86000) :
    OMA.S_oeis_a254680.r m = (box.filter fun v ↦ weight v=m).card := by
  unfold OMA.S_oeis_a254680.r
  apply congrArg Finset.card
  ext ⟨x,y,z⟩
  simp only [box, mem_filter, mem_product, mem_range]
  change ((x < m+1 ∧ y < m+1 ∧ z < m+1) ∧ tri x+evenSq y+pent z=m) ↔
    ((x < 415 ∧ y < 147 ∧ z < 240) ∧ tri x+evenSq y+pent z=m)
  constructor
  · rintro ⟨_,hw⟩
    obtain ⟨hx,hy,hz⟩ := box_bounds hw hm
    exact ⟨⟨hx,hy,hz⟩,hw⟩
  · rintro ⟨_,hw⟩
    obtain ⟨hx,hy,hz⟩ := coordinate_bounds hw
    exact ⟨⟨by omega,by omega,by omega⟩,hw⟩


/-- A positive witness for each requested representation count. -/
def witness (n : ℕ) : ℕ :=
  [1, 3, 7, 17, 21, 51, 66, 72, 157, 147,
   121, 136, 246, 297, 332, 367, 402, 506, 547, 577,
   677, 796, 892, 731, 926, 1216, 1116, 976, 1181, 1402,
   1556, 1416, 1507, 1496, 2287, 1622, 1977, 2112, 1942, 2131,
   2017, 2882, 2767, 2501, 3162, 3671, 3097, 3187, 3047, 3762,
   3867, 2952, 4356, 4111, 4826, 5112, 5211, 4811, 4686, 5461,
   4917, 5596, 5406, 5372, 6256, 5346, 6267, 5882, 5176, 7166,
   7572, 8657, 7607, 8146, 8137, 9207, 6802, 8976, 8881, 9431,
   8916, 8661, 9046, 9257, 9376, 10307, 10652, 10432, 10806, 11686,
   10377, 10986, 13116, 12427, 13492, 14212, 12941, 13162, 15122, 15676,
   14416, 13662, 14696, 15382, 15172, 15416, 17782, 16957, 13557, 15846,
   18231, 16992, 16511, 16747, 18062, 17582, 20751, 18686, 18601, 20361,
   19057, 19672, 20851, 21786, 22391, 23042, 21516, 21037, 23061, 23522,
   22066, 20281, 22206, 25517, 26001, 24701, 25847, 24321, 25062, 29346,
   24776, 30486, 28122, 30217, 27676, 28254, 25426, 29242, 34331, 29706,
   34386, 29412, 29906, 30837, 33402, 33127, 32681, 30371, 39532, 35387,
   34247, 36711, 37686, 38726, 39947, 35996, 37152, 38082, 35436, 38992,
   36822, 35131, 33701, 34722, 39597, 42222, 46996, 36416, 43731, 41827,
   42086, 47267, 42152, 43522, 45137, 43956, 48807, 43137, 45551, 44957,
   44336, 44866, 45467, 50452, 46931, 47007, 48697, 52167, 52201, 55547,
   56997, 53366, 51257, 59747, 57437, 55781, 57552, 52981, 55261, 53961,
   61021, 57426, 64356, 61311, 64829, 55576, 63157, 53706, 67601, 65161,
   64251, 56551, 63621, 66566, 65032, 60401, 70537, 62156, 65896, 63716,
   69891, 73257, 68021, 72242, 68106, 71011, 84957, 69471, 73386, 74756,
   75091, 73202, 76862, 69592, 79756, 76711, 84752, 84397, 79747, 69946,
   85291, 81807, 72831, 77017, 85377, 84766].getD (n-1) 0

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
theorem witness_table : ∀ i : Fin 256,
    let n := i.val+1
    0 < witness n ∧ witness n ≤ 86000 ∧ coefficient (witness n) = n := by
  decide +kernel

theorem coefficient_correct {m : ℕ} (hm : 0 < m) (hmax : m ≤ 86000) :
    coefficient m = OMA.S_oeis_a254680.r m := by
  unfold coefficient
  rw [expand_packed, digit_of_sum box weight (b:=base) (by decide)
    (by norm_num [box,base]) hm, box_count_eq hmax]

theorem certified_through_256 (n : ℕ) (hn : 0 < n) (hmax : n ≤ 256) :
    ∃ m : ℕ, 0 < m ∧ OMA.S_oeis_a254680.r m = n := by
  let i : Fin 256 := ⟨n-1,by omega⟩
  have ht := witness_table i
  change 0 < witness (n-1+1) ∧ witness (n-1+1) ≤ 86000 ∧
    coefficient (witness (n-1+1)) = n-1+1 at ht
  rw [Nat.sub_add_cancel hn] at ht
  exact ⟨witness n, ht.1, (coefficient_correct ht.1 ht.2.1).symm.trans ht.2.2⟩

end RepresentationCounts

theorem OMA.solution : OMA.R_oeis_a254680_R1.H1 := by
  intro n hn hpos
  exact RepresentationCounts.certified_through_256 n hpos (by omega)
