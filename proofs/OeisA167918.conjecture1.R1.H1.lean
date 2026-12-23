import OMAReductions.R_OeisA167918_conjecture1_R1

/-! At index 2940 the consecutive prime pair is (26801, 26813). The later
consecutive pair (53611, 53617) has twice its sum. Strict increase of the prime
sums rules out any earlier multiple. A factorial coprimality sieve certifies
the prime counts in the kernel. -/

namespace OMA.Proofs.OeisA167918RatioTwo

open OeisA167918

private def primeTest (n : ℕ) : Bool :=
  if n ≤ 231 ∨ 232^2 ≤ n then decide n.Prime else decide (n.Coprime (Nat.factorial 231))

private theorem primeTest_eq (n : ℕ) : primeTest n = decide n.Prime := by
  unfold primeTest
  split_ifs with h
  · rfl
  · have hbig : 231 < n := by omega
    have hsqrt : n.sqrt < 232 := Nat.sqrt_lt'.mpr (by omega)
    have heq : n.Coprime (Nat.factorial 231) ↔ n.Prime := by
      constructor
      · intro hc
        refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
        intro d hd hs hdn
        have hone := Nat.eq_one_of_dvd_coprimes hc hdn
          (Nat.dvd_factorial (by omega : 0 < d) (by omega : d ≤ 231))
        omega
      · exact fun hn => hn.coprime_factorial_of_lt hbig
    simp [heq]

private def countInterval (s d : ℕ) : ℕ :=
  (List.range d).countP (fun j => primeTest (s+j))

private theorem count_interval (s d : ℕ) :
    Nat.count (fun j => Nat.Prime (s+j)) d = countInterval s d := by
  simp [Nat.count, countInterval, primeTest_eq]

private def countBlocks : ℕ → ℕ
  | 0 => 0
  | n + 1 => countBlocks n + countInterval (256*n) 256

private theorem count_blocks (n : ℕ) : Nat.count Nat.Prime (256 * n) = countBlocks n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, Nat.count_add, ih, countBlocks, count_interval]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem count_witness : Nat.count Nat.Prime 26801 = 2939 := by
  rw [show 26801 = 256*104+177 by decide, Nat.count_add, count_blocks, count_interval]
  decide +kernel

private theorem consecutive_sum {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (gap : Nat.count Nat.Prime q = Nat.count Nat.Prime p + 1) :
    S (Nat.count Nat.Prime p + 1) = p + q := by
  simp only [S, P, Nat.add_sub_cancel]
  rw [← gap, Nat.nth_count hp, Nat.nth_count hq]

private theorem sum_strict {i j : ℕ} (hi : 0 < i) (h : i < j) : S i < S j := by
  have hs := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  exact Nat.add_lt_add (hs (show i-1 < j-1 by omega))
    (hs (show i+1-1 < j+1-1 by omega))

set_option maxRecDepth 8192 in
private theorem ratioWitness : OMA.R_OeisA167918_conjecture1_R1.H1 := by
  intro M hM
  refine ⟨2940, hM, by decide, by decide, ?_⟩
  let k := Nat.count Nat.Prime 53611 + 1
  have sn : S 2940 = 53614 := by
    have h := consecutive_sum (p:=26801) (q:=26813) (by norm_num) (by norm_num) (by
      rw [show 26813 = 26801 + 12 by decide, Nat.count_add, count_interval]
      exact congrArg (Nat.count Nat.Prime 26801 + ·) (show countInterval 26801 12 = 1 by decide +kernel))
    rw [count_witness] at h
    exact h
  have sk : S k = 107228 := by
    apply consecutive_sum (p:=53611) (q:=53617) (by norm_num) (by norm_num)
    rw [show 53617 = 53611 + 6 by decide, Nat.count_add, count_interval]
    exact congrArg (Nat.count Nat.Prime 53611 + ·) (show countInterval 53611 6 = 1 by decide +kernel)
  have hk : 2940 < k := by
    have inc := Nat.count_monotone Nat.Prime (show 26801+1 ≤ 53611 by decide)
    rw [Nat.count_succ, count_witness, if_pos (show Nat.Prime 26801 by norm_num)] at inc
    dsimp [k]
    omega
  have least : IsLeast {j : ℕ | 2940 < j ∧ S 2940 ∣ S j} k := by
    constructor
    · exact ⟨hk, by rw [sn, sk]; decide⟩
    · intro j hj
      rcases hj with ⟨hj, m, hm⟩
      by_contra! hjk
      have hlo := sum_strict (by decide : 0 < 2940) hj
      have hhi := sum_strict (by omega : 0 < j) hjk
      rw [hm,sn] at hlo
      rw [hm,sn,sk] at hhi
      omega
  rw [a, if_neg (by decide), least.csInf_eq, sk, sn]

end OMA.Proofs.OeisA167918RatioTwo

theorem OMA.solution : OMA.R_OeisA167918_conjecture1_R1.H1 :=
  OMA.Proofs.OeisA167918RatioTwo.ratioWitness
