import OMAReductions.R_oeis_a292794_R1_H2_R1

-- Credit: @kimihiro64
namespace OMA.R_oeis_a292794_R1_H2_R1_H1_R1

open OMA.S_oeis_a292794
open scoped BigOperators

/-- Each Fibonacci term from the lower half divides a term in the upper half. -/
theorem upper_half_lcm (n : Nat) :
    fibLcm n = (Finset.Icc (n/2+1) n).lcm Nat.fib := by
  unfold fibLcm
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    let j := i*(n/i)
    have hq : 1 ≤ n/i := (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr (by simpa using hin)
    have hij : i ≤ j := by simpa [j] using Nat.mul_le_mul_left i hq
    have hdvd : i ∣ j := ⟨n/i, rfl⟩
    have hdiv : n%i+j=n := Nat.mod_add_div n i
    have hrem : n%i < i := Nat.mod_lt _ (by omega)
    have hj : j ∈ Finset.Icc (n/2+1) n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact dvd_trans (Nat.fib_dvd i j hdvd) (Finset.dvd_lcm hj)
  · apply Finset.lcm_dvd
    intro i hi
    obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, hin⟩)

private theorem product_bound (s : Finset Nat) :
    (∏ i ∈ s, Nat.fib i) ≤ Nat.fib ((∑ i ∈ s, i)+1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (Nat.mul_le_mul_left _ ih).trans
      (by simpa only [Nat.add_assoc] using
        OMA.R_oeis_a292794_R1_H2_R1.fib_mul_le i ((∑ j ∈ s, j)+1))

theorem upper_half_cutoff (n p : Nat) (hn : 4 ≤ n) (hp : Nat.fib p ≤ fibLcm n) :
    p ≤ (∑ i ∈ Finset.Icc (n/2+1) n, i)+1 := by
  let s := Finset.Icc (n/2+1) n
  let b := (∑ i ∈ s, i)+1
  have hd : s.lcm Nat.fib ∣ ∏ i ∈ s, Nat.fib i :=
    Finset.lcm_dvd (fun i hi => Finset.dvd_prod_of_mem _ hi)
  have hp0 : 0 < ∏ i ∈ s, Nat.fib i := by
    apply Finset.prod_pos
    intro i hi
    have h := (Finset.mem_Icc.mp hi).1
    exact Nat.fib_pos.mpr (by omega)
  have hL : fibLcm n ≤ Nat.fib b := by
    rw [upper_half_lcm]
    exact (Nat.le_of_dvd hp0 hd).trans (product_bound s)
  change p ≤ b
  by_contra! h
  have hb : 2 ≤ b := by
    have hns : n ∈ s := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hbn : n ≤ ∑ i ∈ s, i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le i) hns
    dsimp [b]
    omega
  have hlt : b-2 < p-2 := by omega
  have hF := Nat.fib_add_two_strictMono hlt
  change Nat.fib (b-2+2) < Nat.fib (p-2+2) at hF
  rw [show b-2+2=b by omega, show p-2+2=p by omega] at hF
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem small_check : ∀ (n : Fin 13) (p : Fin 60), 4 ≤ n.val → n.val < p.val →
    p.val.Prime → ¬ (fibLcm n.val ≡ Nat.fib (p.val-1) [MOD Nat.fib p.val]) := by
  decide +kernel

private theorem small_bound : ∀ n : Fin 13,
    (∑ i ∈ Finset.Icc (n.val/2+1) n.val, i)+1 < 60 := by
  decide +kernel

/-- Remaining prime indices in the 1 mod 4 class, with a smaller exact cutoff. -/
def H1 : Prop := ∀ n : Nat, 12 < n → ∀ p : Nat, p.Prime → n < p → p % 4 = 1 →
  p ≤ (∑ i ∈ Finset.Icc (n/2+1) n, i)+1 → Nat.fib p ≤ fibLcm n →
  ¬ (fibLcm n ≡ Nat.fib (p-1) [MOD Nat.fib p])

/-- Remaining prime indices in the 3 mod 4 class. -/
def H2 : Prop := ∀ n : Nat, 12 < n → ∀ p : Nat, p.Prime → n < p → p % 4 = 3 →
  p ≤ (∑ i ∈ Finset.Icc (n/2+1) n, i)+1 → Nat.fib p ≤ fibLcm n →
  ¬ (fibLcm n ≡ Nat.fib (p-1) [MOD Nat.fib p])

theorem main : H1 → H2 → OMA.R_oeis_a292794_R1_H2_R1.H1 := by
  intro h1 h2 n hn p hp hnp _ hL
  have hcut := upper_half_cutoff n p hn hL
  by_cases hs : n ≤ 12
  · have b := small_bound ⟨n, by omega⟩
    change (∑ i ∈ Finset.Icc (n/2+1) n, i)+1 < 60 at b
    exact small_check ⟨n,by omega⟩ ⟨p,by omega⟩ hn hnp hp
  · have hn2 : p ≠ 2 := by omega
    have hodd := hp.odd_of_ne_two hn2
    obtain ⟨k,hk⟩ := hodd
    have hs' : p%4=1 ∨ p%4=3 := by omega
    rcases hs' with h | h
    · exact h1 n (by omega) p hp hnp h hcut hL
    · exact h2 n (by omega) p hp hnp h hcut hL

end OMA.R_oeis_a292794_R1_H2_R1_H1_R1
