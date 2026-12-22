import OMAStatements.S_oeis_a291191

/-!
Sun's part (ii) follows from balanced four squares alone. For A ≤ B ≤ 2A,
write 2^A+2^B as 2^A times a number at most 2^A+1. Represent a target
by quotient and remainder using two disjoint sets of divisors.
This implements the argument in desk note #2436170 by @wzwzwz9394.
The divisor construction adapts our A210452 proof.
-/
namespace OMA.R_oeis_a291191_R2
open OMA.S_oeis_a291191 Finset

def H1 : Prop := ∀ n : ℕ, 1 < n → ∃ x y z w : ℕ,
    n = x^2+y^2+z^2+w^2 ∧ x+y ≤ 2*(z+w) ∧ z+w ≤ 2*(x+y)

def H2 : Prop :=
    (∀ n : ℕ, 0 < n → 0 < a n) ∧
    (∀ n : ℕ, 0 < n →
      (a n = 1 ↔ n ∈ ({1, 2, 3, 6, 7, 11, 12, 16, 19, 20, 23, 26, 63, 75, 98} : Finset ℕ)))

def H3 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ x y z w : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ (x + y) + 3 ^ (z + w)).Prime

def H4 : Prop := ∀ n : ℕ, 0 < n → ¬ 32 ∣ n → ∃ x y z w : ℕ,
    n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime

theorem cover {k : ℕ} (hk : IsPractical k) (t : ℕ) (ht : t ≤ k) :
    ∃ s ⊆ k.divisors, ∑ i ∈ s, i = t := by
  by_cases e : t = 0
  · exact ⟨∅,empty_subset _,by simp [e]⟩
  exact hk.2 t (by omega) ht

theorem extend {k m : ℕ} (hk : IsPractical k) (hm : 0 < m)
    (bound : m ≤ k+1) : IsPractical (k*m) := by
  have pos := Nat.mul_pos hk.1 hm
  refine ⟨pos,?_⟩
  intro n _ le
  have qle : n/m ≤ k := (Nat.div_le_div_right le).trans_eq (Nat.mul_div_cancel _ hm)
  have rem := Nat.mod_lt n hm
  obtain ⟨s,ss,hs⟩ := cover hk (n/m) qle
  obtain ⟨t,st,ht⟩ := cover hk (n%m) (by omega)
  let u := s.image (fun i => m*i)
  have su : u ⊆ (k*m).divisors := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    rw [mul_comm m]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp (ss hj)).1 m,pos.ne'⟩
  have sep : Disjoint u t := by
    apply disjoint_left.mpr
    intro i hi hit
    have low : i ≤ ∑ j ∈ t, j := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hit
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have high := Nat.mul_le_mul_left m (show 1 ≤ j from Nat.pos_of_mem_divisors (ss hj))
    omega
  refine ⟨u ∪ t,union_subset su (st.trans
    (Nat.divisors_subset_of_dvd pos.ne' (dvd_mul_right _ _))),?_⟩
  rw [sum_union sep,ht]
  unfold u
  rw [sum_image (by intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left hm h),
    ← Finset.mul_sum,hs,add_comm]
  exact Nat.mod_add_div n m

theorem binary (b : ℕ) : IsPractical (2^b) := by
  induction b with
  | zero =>
    rw [pow_zero]
    refine ⟨by decide,?_⟩
    intro k hk he
    exact ⟨{1},by decide,by simp; omega⟩
  | succ b ih =>
    rw [pow_succ]
    exact extend ih (by decide) (by have := ih.1; omega)

theorem close_powers {u v : ℕ} (h : u ≤ v) (hv : v ≤ 2*u) :
    IsPractical (2^u+2^v) := by
  have he : 2^u+2^v = 2^u*(1+2^(v-u)) := by
    rw [mul_add,mul_one,← pow_add,Nat.add_sub_of_le h]
  rw [he]
  apply extend (binary u) (by positivity)
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : v-u ≤ u)
  omega

theorem part_ii (h : H1) (n : ℕ) (hn : 1 < n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      IsPractical (2 ^ (x + y) + 2 ^ (z + w)) := by
  obtain ⟨x,y,z,w,he,hu,hv⟩ := h n hn
  refine ⟨x,y,z,w,he,?_⟩
  rcases le_total (x+y) (z+w) with e|e
  · exact close_powers e hv
  · rw [add_comm]; exact close_powers e hu

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a291191.main :=
  fun h a b c => ⟨a.1,a.2,part_ii h,b,c⟩

end OMA.R_oeis_a291191_R2
