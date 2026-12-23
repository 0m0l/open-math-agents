import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2
import Mathlib
/-! A finite residue sieve for the repeated-seventeen branch with a simple 5.
H1 is proved below as verified_sieve. H2 is the remaining uniform bound
after excluding binary indices 7,31 and the dyadic 17-exponent layer 13.
The obstruction candidates are from team note395566 by MechaNuggan.
All finite arithmetic and source-budget arguments are verified in this file.
The separate nonterminal-root reduction PR77135 remains available. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H1_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem hK17 (e : ℕ) : ∀ c : ℕ, c.Prime → c ∣ 17 ^ e → c ∈ ({17} : Finset ℕ) := fun c hc h =>
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 17)).mp (hc.dvd_of_dvd_pow h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem setup {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    17 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)) ∧
    (2 ^ padicValNat 2 n + 1) * (1 + 17 ^ n.factorization 17) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)), (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 17 ^ n.factorization 17 *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ)), p := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [← Nat.factorization_def n Nat.prime_two]
  exact ⟨hP, by simp, E⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma base17_8192 : 65537∣17^8192+1 := by
  have h1 : Nat.ModEq 65537 (17^1) 17 := by decide
  have h2 : Nat.ModEq 65537 (17^2) 289 := by
    simpa only [←pow_mul] using (h1.pow 2).trans
      (by decide : Nat.ModEq 65537 (17^2) 289)
  have h4 : Nat.ModEq 65537 (17^4) 17984 := by
    simpa only [←pow_mul] using (h2.pow 2).trans
      (by decide : Nat.ModEq 65537 (289^2) 17984)
  have h8 : Nat.ModEq 65537 (17^8) 64698 := by
    simpa only [←pow_mul] using (h4.pow 2).trans
      (by decide : Nat.ModEq 65537 (17984^2) 64698)
  have h16 : Nat.ModEq 65537 (17^16) 48551 := by
    simpa only [←pow_mul] using (h8.pow 2).trans
      (by decide : Nat.ModEq 65537 (64698^2) 48551)
  have h32 : Nat.ModEq 65537 (17^32) 30322 := by
    simpa only [←pow_mul] using (h16.pow 2).trans
      (by decide : Nat.ModEq 65537 (48551^2) 30322)
  have h64 : Nat.ModEq 65537 (17^64) 5111 := by
    simpa only [←pow_mul] using (h32.pow 2).trans
      (by decide : Nat.ModEq 65537 (30322^2) 5111)
  have h128 : Nat.ModEq 65537 (17^128) 38595 := by
    simpa only [←pow_mul] using (h64.pow 2).trans
      (by decide : Nat.ModEq 65537 (5111^2) 38595)
  have h256 : Nat.ModEq 65537 (17^256) 49089 := by
    simpa only [←pow_mul] using (h128.pow 2).trans
      (by decide : Nat.ModEq 65537 (38595^2) 49089)
  have h512 : Nat.ModEq 65537 (17^512) 65505 := by
    simpa only [←pow_mul] using (h256.pow 2).trans
      (by decide : Nat.ModEq 65537 (49089^2) 65505)
  have h1024 : Nat.ModEq 65537 (17^1024) 1024 := by
    simpa only [←pow_mul] using (h512.pow 2).trans
      (by decide : Nat.ModEq 65537 (65505^2) 1024)
  have h2048 : Nat.ModEq 65537 (17^2048) 65521 := by
    simpa only [←pow_mul] using (h1024.pow 2).trans
      (by decide : Nat.ModEq 65537 (1024^2) 65521)
  have h4096 : Nat.ModEq 65537 (17^4096) 256 := by
    simpa only [←pow_mul] using (h2048.pow 2).trans
      (by decide : Nat.ModEq 65537 (65521^2) 256)
  have h8192 : Nat.ModEq 65537 (17^8192) 65536 := by
    simpa only [←pow_mul] using (h4096.pow 2).trans
      (by decide : Nat.ModEq 65537 (256^2) 65536)
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,h8192]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma shifted_phase {a c b : ℕ} (h : a%(2*c)=c) : b^c+1∣b^a+1 := by
  have he : a=c*(2*(a/(2*c))+1) := by
    calc
      a = a%(2*c)+(2*c)*(a/(2*c)) := (Nat.mod_add_div ..).symm
      _ = _ := by rw [h]; ring
  have ho : Odd (2*(a/(2*c))+1) := ⟨a/(2*c),by ring⟩
  rw [he]
  simpa only [pow_mul,one_pow] using ho.nat_add_dvd_pow_add_pow (b^c) 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
lemma binary_phases {a d : ℕ} (ha : a%8=4)
    (hd : d∈({7,31}:Finset ℕ)) (dv : d∣a) : a%(8*d)=4*d := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem finite_sieve {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hiff : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17)
    (ha8 : padicValNat 2 n%8=4) (five : 5∣n) :
    ¬7∣padicValNat 2 n ∧ ¬31∣padicValNat 2 n ∧
      n.factorization 17%16384≠8192 := by
  let a := padicValNat 2 n
  let e := n.factorization 17
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r∈({17}:Finset ℕ))
  obtain ⟨hP,h17P,E⟩ := setup hn hiff
  obtain ⟨closed,seed,unique,_,_,_,oddSeed,_⟩ := facts hP (hK17 e) E
  have h5P : 5∈P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by norm_num,five,hn.2.ne'⟩⟩,by decide⟩
  have no3 : ∀ q∈P, q≠5 → ¬3∣q+1 := by
    intro q qP q5 hd
    exact q5 (unique 3 (by norm_num) (by decide) (by decide)
      q qP 5 h5P hd (by decide))
  refine ⟨?_,?_,?_⟩
  · intro dv
    have phase := binary_phases ha8 (d:=7) (by decide) dv
    have sd : 15790321∣2^a+1 :=
      (by decide : 15790321∣2^28+1).trans (shifted_phase phase)
    have root := seed 15790321 (by norm_num) (by decide) (by decide) sd
    have child := closed 1361 (by norm_num) (by decide) (by decide)
      15790321 root (by decide)
    exact no3 1361 child (by decide) (by decide)
  · intro dv
    have phase := binary_phases ha8 (d:=31) (by decide) dv
    have sd : 290657∣2^a+1 :=
      (by decide : 290657∣2^124+1).trans (shifted_phase phase)
    have root := seed 290657 (by norm_num) (by decide) (by decide) sd
    exact no3 290657 root (by decide) (by decide)
  · intro phase
    have sd : 65537∣1+17^e := by
      simpa only [Nat.add_comm] using base17_8192.trans (shifted_phase phase)
    have root := oddSeed 65537 (by norm_num) (by decide) (by decide) sd
    exact no3 65537 root (by decide) (by decide)


/-- The finite sieve, with no lower bound on the exponent of 17. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) →
    padicValNat 2 n%8=4 → 5∣n →
    ¬7∣padicValNat 2 n ∧ ¬31∣padicValNat 2 n ∧
      n.factorization 17%16384≠8192

/-- The remaining uniform bound after the finite sieve. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n → 5 ∣ n → ¬7∣padicValNat 2 n → ¬31∣padicValNat 2 n →
    n.factorization 17%16384≠8192 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2.H1 := by
  rintro sieve ⟨A,bound⟩
  refine ⟨A,?_⟩
  intro n hn hiff he256 ha8 no3 five
  obtain ⟨no7,no31,phase⟩ := sieve n hn hiff ha8 five
  exact bound n hn hiff he256 ha8 no3 five no7 no31 phase

theorem verified_sieve : H1 := by
  intro n hn hiff ha8 five
  exact finite_sieve hn hiff ha8 five

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H1_R2
