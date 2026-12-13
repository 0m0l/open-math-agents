import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2

namespace OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1

/-- Transfer divisibility by a window LCM to a product independent of its origin. -/
def H1 : Prop :=
  ∀ n d k i : ℕ, k ≤ d → 1 ≤ i →
    n + d + i ∣ Finset.lcmInterval n k → n + d + i ∣ (∏ j ∈ Finset.Ioc 0 k, (d + i - j))

/-- For each gap and length, test only divisors a of the first distance product.
The remaining k-1 terms must also pass their respective divisibility tests. -/
def H2 : Prop :=
  ∀ d k : ℕ, 5 ≤ k → k ≤ d →
    ∀ a ∈ ((∏ j ∈ Finset.Ioc 0 k, (d + 1 - j))).divisors, d < a →
    (∀ i ∈ Finset.Ioc 1 k, a - 1 + i ∣ (∏ j ∈ Finset.Ioc 0 k, (d + i - j))) →
    Finset.lcmInterval (a - 1) k ≠ Finset.lcmInterval (a - 1 - d) k

lemma transfer : H1 := by
  intro n d k i hd hi h
  let x := n + d + i
  have hp : x ∣ ∏ j ∈ Finset.Ioc 0 k, (n + j) := by
    apply dvd_trans h
    unfold Finset.lcmInterval
    apply Finset.lcm_dvd
    intro b hb
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hb
    change b ∣ _
    have he : n + (b - n) = b := by omega
    exact he ▸ (Finset.dvd_prod_of_mem (fun j => n + j)
      (show b - n ∈ Finset.Ioc 0 k from Finset.mem_Ioc.mpr (by omega)))
  have aux (s : Finset ℕ) :
      Nat.gcd x (∏ j ∈ s, (n + j)) ∣ ∏ j ∈ s, (d + i - j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      apply dvd_trans (gcd_mul_dvd_mul_gcd x (n + j) (∏ t ∈ s, (n + t)))
      apply Nat.mul_dvd_mul _ ih
      rw [show d + i - j = x - (n + j) by unfold x; omega]
      exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have ht := aux (Finset.Ioc 0 k)
  rw [Nat.gcd_eq_left hp] at ht
  exact ht

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R2.H2 := by
  intro h1 h2 m n k hk hm _ he
  let d := m - n
  have hd : k ≤ d := by unfold d; omega
  have hnd : n + d = m := by unfold d; omega
  have hall (i : ℕ) (hi : 1 ≤ i) (hu : i ≤ k) : m + i ∣ (∏ j ∈ Finset.Ioc 0 k, (d + i - j)) := by
    rw [← hnd]
    apply h1 n d k i hd hi
    rw [hnd, ← he]
    exact Finset.dvd_lcm (f := id) (Finset.mem_Ioc.mpr (by omega : m < m + i ∧ m + i ≤ m + k))
  have ha : m + 1 ∈ ((∏ j ∈ Finset.Ioc 0 k, (d + 1 - j))).divisors := by
    apply Nat.mem_divisors.mpr
    refine ⟨hall 1 le_rfl (by omega), ?_⟩
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    obtain ⟨_, hu⟩ := Finset.mem_Ioc.mp hj
    omega
  apply h2 d k hk hd (m + 1) ha (by omega)
  · intro i hi
    obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hi
    simpa using hall i (by omega) hu
  · rw [Nat.add_sub_cancel, show m - d = n by omega]
    exact he

end OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1
