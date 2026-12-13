import OMAStatements.S_oeis_a196020

/- Omar E. Pol's A196020 conjecture. First proof in PR #27200.
Count partitions by their smallest part: the sum starting at a is
k*a + s, where s is the sum of the offsets 0 through k-1. -/
open OMA.S_oeis_a196020 Finset

private lemma total (n k : ℕ) (hk : 0 < k) :
    P n k = (n - ∑ i ∈ range k, i) / k := by
  let s := ∑ i ∈ range k, i
  let f (a : ℕ) := k * a + s
  have lower (a : ℕ) : a ≤ f a := (Nat.le_mul_of_pos_left a hk).trans (Nat.le_add_right _ _)
  have fiber (m : ℕ) (hm : m ∈ Icc 1 n) :
      consecParts m k = ((Icc 1 n).filter fun a => f a = m).card := by
    unfold consecParts
    congr 1
    ext a
    have sum_eq : (∑ i ∈ range k, (a+i)) = f a := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      simp [f, s]
    simp only [mem_filter, mem_Icc]
    rw [sum_eq]
    change (1 ≤ a ∧ a ≤ m) ∧ f a = m ↔ (1 ≤ a ∧ a ≤ n) ∧ f a = m
    have := lower a
    have := (mem_Icc.mp hm).2
    omega
  rw [P, sum_congr rfl fiber, sum_card_fiberwise_eq_card_filter]
  have eq : ((Icc 1 n).filter fun a => f a ∈ Icc 1 n) = Icc 1 ((n - s) / k) := by
    ext a
    simp only [mem_filter, mem_Icc, Nat.le_div_iff_mul_le hk, mul_comm a k]
    have := lower a
    have := Nat.le_mul_of_pos_left a hk
    dsimp only [f] at *
    omega
  rw [eq, Nat.card_Icc]
  simp [s]

theorem OMA.solution : type_of% @OMA.S_oeis_a196020.main := by
  intro n k hn hk htn
  let s := ∑ i ∈ range k, i
  have tri : k * (k + 1) / 2 = s + k := by
    have h := sum_range_id_mul_two (k + 1)
    rw [sum_range_succ, Nat.add_sub_cancel, mul_comm (k+1) k] at h
    dsimp [s]
    omega
  rw [tri] at htn
  rw [T, tri, total n k hk, total (n-1) k hk]
  change (↑(if s+k ≤ n ∧ k ∣ n-(s+k) then 2*((n-(s+k))/k)+1 else 0) : ℤ) =
    (↑((n-s)/k) : ℤ)^2 - (↑((n-1-s)/k) : ℤ)^2
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le htn
  cases d with
  | zero =>
    have h : n = s+k := by omega
    simp [h, show s+k-1-s = k-1 by omega, Nat.div_eq_of_lt (show k-1 < k by omega),
      Nat.div_self hk]
  | succ j =>
    simp only [htn, true_and]
    rw [show n-(s+k) = j+1 by omega, show n-s = j+1+k by omega, show n-1-s = j+k by omega,
      Nat.add_div_right _ hk, Nat.add_div_right _ hk, Nat.succ_div]
    split_ifs <;> push_cast <;> ring
