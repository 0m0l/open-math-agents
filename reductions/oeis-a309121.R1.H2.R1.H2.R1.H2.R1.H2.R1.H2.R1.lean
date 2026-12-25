import OMAReductions.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a309121.R1.H2.R1.H2.R1.H2.R1.H2.R1 at j = 820 (cases in [671, 820]). -/

namespace OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    haveI : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

private theorem exists_671 : ∃ p : ℕ, Nat.Prime p ∧ (671 ^ 2 + 3 * 671 - 2) / 2 ≤ p ∧ p ≤ 671 * (671 + 5) / 2 :=
  ⟨226129, (lucas_prime 226129 17 [2, 2, 2, 2, 3, 7, 673] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_672 : ∃ p : ℕ, Nat.Prime p ∧ (672 ^ 2 + 3 * 672 - 2) / 2 ≤ p ∧ p ≤ 672 * (672 + 5) / 2 :=
  ⟨226799, (lucas_prime 226799 11 [2, 11, 13, 13, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_673 : ∃ p : ℕ, Nat.Prime p ∧ (673 ^ 2 + 3 * 673 - 2) / 2 ≤ p ∧ p ≤ 673 * (673 + 5) / 2 :=
  ⟨227473, (lucas_prime 227473 15 [2, 2, 2, 2, 3, 7, 677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_674 : ∃ p : ℕ, Nat.Prime p ∧ (674 ^ 2 + 3 * 674 - 2) / 2 ≤ p ∧ p ≤ 674 * (674 + 5) / 2 :=
  ⟨228181, (lucas_prime 228181 2 [2, 2, 3, 5, 3803] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_675 : ∃ p : ℕ, Nat.Prime p ∧ (675 ^ 2 + 3 * 675 - 2) / 2 ≤ p ∧ p ≤ 675 * (675 + 5) / 2 :=
  ⟨228829, (lucas_prime 228829 2 [2, 2, 3, 19069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_676 : ∃ p : ℕ, Nat.Prime p ∧ (676 ^ 2 + 3 * 676 - 2) / 2 ≤ p ∧ p ≤ 676 * (676 + 5) / 2 :=
  ⟨229507, (lucas_prime 229507 3 [2, 3, 29, 1319] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_677 : ∃ p : ℕ, Nat.Prime p ∧ (677 ^ 2 + 3 * 677 - 2) / 2 ≤ p ∧ p ≤ 677 * (677 + 5) / 2 :=
  ⟨230189, (lucas_prime 230189 2 [2, 2, 7, 8221] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_678 : ∃ p : ℕ, Nat.Prime p ∧ (678 ^ 2 + 3 * 678 - 2) / 2 ≤ p ∧ p ≤ 678 * (678 + 5) / 2 :=
  ⟨230861, (lucas_prime 230861 2 [2, 2, 5, 7, 17, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_679 : ∃ p : ℕ, Nat.Prime p ∧ (679 ^ 2 + 3 * 679 - 2) / 2 ≤ p ∧ p ≤ 679 * (679 + 5) / 2 :=
  ⟨231547, (lucas_prime 231547 2 [2, 3, 7, 37, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_680 : ∃ p : ℕ, Nat.Prime p ∧ (680 ^ 2 + 3 * 680 - 2) / 2 ≤ p ∧ p ≤ 680 * (680 + 5) / 2 :=
  ⟨232259, (lucas_prime 232259 2 [2, 13, 8933] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_681 : ∃ p : ℕ, Nat.Prime p ∧ (681 ^ 2 + 3 * 681 - 2) / 2 ≤ p ∧ p ≤ 681 * (681 + 5) / 2 :=
  ⟨232901, (lucas_prime 232901 2 [2, 2, 5, 5, 17, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_682 : ∃ p : ℕ, Nat.Prime p ∧ (682 ^ 2 + 3 * 682 - 2) / 2 ≤ p ∧ p ≤ 682 * (682 + 5) / 2 :=
  ⟨233591, (lucas_prime 233591 13 [2, 5, 7, 47, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_683 : ∃ p : ℕ, Nat.Prime p ∧ (683 ^ 2 + 3 * 683 - 2) / 2 ≤ p ∧ p ≤ 683 * (683 + 5) / 2 :=
  ⟨234271, (lucas_prime 234271 6 [2, 3, 3, 5, 19, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_684 : ∃ p : ℕ, Nat.Prime p ∧ (684 ^ 2 + 3 * 684 - 2) / 2 ≤ p ∧ p ≤ 684 * (684 + 5) / 2 :=
  ⟨234959, (lucas_prime 234959 7 [2, 29, 4051] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_685 : ∃ p : ℕ, Nat.Prime p ∧ (685 ^ 2 + 3 * 685 - 2) / 2 ≤ p ∧ p ≤ 685 * (685 + 5) / 2 :=
  ⟨235661, (lucas_prime 235661 3 [2, 2, 5, 11783] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_686 : ∃ p : ℕ, Nat.Prime p ∧ (686 ^ 2 + 3 * 686 - 2) / 2 ≤ p ∧ p ≤ 686 * (686 + 5) / 2 :=
  ⟨236329, (lucas_prime 236329 13 [2, 2, 2, 3, 43, 229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_687 : ∃ p : ℕ, Nat.Prime p ∧ (687 ^ 2 + 3 * 687 - 2) / 2 ≤ p ∧ p ≤ 687 * (687 + 5) / 2 :=
  ⟨237019, (lucas_prime 237019 2 [2, 3, 39503] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_688 : ∃ p : ℕ, Nat.Prime p ∧ (688 ^ 2 + 3 * 688 - 2) / 2 ≤ p ∧ p ≤ 688 * (688 + 5) / 2 :=
  ⟨237707, (lucas_prime 237707 2 [2, 7, 16979] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_689 : ∃ p : ℕ, Nat.Prime p ∧ (689 ^ 2 + 3 * 689 - 2) / 2 ≤ p ∧ p ≤ 689 * (689 + 5) / 2 :=
  ⟨238397, (lucas_prime 238397 2 [2, 2, 107, 557] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_690 : ∃ p : ℕ, Nat.Prime p ∧ (690 ^ 2 + 3 * 690 - 2) / 2 ≤ p ∧ p ≤ 690 * (690 + 5) / 2 :=
  ⟨239087, (lucas_prime 239087 5 [2, 173, 691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_691 : ∃ p : ℕ, Nat.Prime p ∧ (691 ^ 2 + 3 * 691 - 2) / 2 ≤ p ∧ p ≤ 691 * (691 + 5) / 2 :=
  ⟨239779, (lucas_prime 239779 2 [2, 3, 3, 7, 11, 173] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_692 : ∃ p : ℕ, Nat.Prime p ∧ (692 ^ 2 + 3 * 692 - 2) / 2 ≤ p ∧ p ≤ 692 * (692 + 5) / 2 :=
  ⟨240473, (lucas_prime 240473 3 [2, 2, 2, 30059] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_693 : ∃ p : ℕ, Nat.Prime p ∧ (693 ^ 2 + 3 * 693 - 2) / 2 ≤ p ∧ p ≤ 693 * (693 + 5) / 2 :=
  ⟨241169, (lucas_prime 241169 3 [2, 2, 2, 2, 15073] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_694 : ∃ p : ℕ, Nat.Prime p ∧ (694 ^ 2 + 3 * 694 - 2) / 2 ≤ p ∧ p ≤ 694 * (694 + 5) / 2 :=
  ⟨241861, (lucas_prime 241861 18 [2, 2, 3, 5, 29, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_695 : ∃ p : ℕ, Nat.Prime p ∧ (695 ^ 2 + 3 * 695 - 2) / 2 ≤ p ∧ p ≤ 695 * (695 + 5) / 2 :=
  ⟨242591, (lucas_prime 242591 13 [2, 5, 17, 1427] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_696 : ∃ p : ℕ, Nat.Prime p ∧ (696 ^ 2 + 3 * 696 - 2) / 2 ≤ p ∧ p ≤ 696 * (696 + 5) / 2 :=
  ⟨243259, (lucas_prime 243259 2 [2, 3, 40543] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_697 : ∃ p : ℕ, Nat.Prime p ∧ (697 ^ 2 + 3 * 697 - 2) / 2 ≤ p ∧ p ≤ 697 * (697 + 5) / 2 :=
  ⟨243953, (lucas_prime 243953 3 [2, 2, 2, 2, 79, 193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_698 : ∃ p : ℕ, Nat.Prime p ∧ (698 ^ 2 + 3 * 698 - 2) / 2 ≤ p ∧ p ≤ 698 * (698 + 5) / 2 :=
  ⟨244667, (lucas_prime 244667 2 [2, 71, 1723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_699 : ∃ p : ℕ, Nat.Prime p ∧ (699 ^ 2 + 3 * 699 - 2) / 2 ≤ p ∧ p ≤ 699 * (699 + 5) / 2 :=
  ⟨245383, (lucas_prime 245383 5 [2, 3, 40897] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_700 : ∃ p : ℕ, Nat.Prime p ∧ (700 ^ 2 + 3 * 700 - 2) / 2 ≤ p ∧ p ≤ 700 * (700 + 5) / 2 :=
  ⟨246049, (lucas_prime 246049 7 [2, 2, 2, 2, 2, 3, 11, 233] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_701 : ∃ p : ℕ, Nat.Prime p ∧ (701 ^ 2 + 3 * 701 - 2) / 2 ≤ p ∧ p ≤ 701 * (701 + 5) / 2 :=
  ⟨246769, (lucas_prime 246769 7 [2, 2, 2, 2, 3, 53, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_702 : ∃ p : ℕ, Nat.Prime p ∧ (702 ^ 2 + 3 * 702 - 2) / 2 ≤ p ∧ p ≤ 702 * (702 + 5) / 2 :=
  ⟨247463, (lucas_prime 247463 5 [2, 123731] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_703 : ∃ p : ℕ, Nat.Prime p ∧ (703 ^ 2 + 3 * 703 - 2) / 2 ≤ p ∧ p ≤ 703 * (703 + 5) / 2 :=
  ⟨248161, (lucas_prime 248161 19 [2, 2, 2, 2, 2, 3, 5, 11, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_704 : ∃ p : ℕ, Nat.Prime p ∧ (704 ^ 2 + 3 * 704 - 2) / 2 ≤ p ∧ p ≤ 704 * (704 + 5) / 2 :=
  ⟨248867, (lucas_prime 248867 2 [2, 124433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_705 : ∃ p : ℕ, Nat.Prime p ∧ (705 ^ 2 + 3 * 705 - 2) / 2 ≤ p ∧ p ≤ 705 * (705 + 5) / 2 :=
  ⟨249583, (lucas_prime 249583 3 [2, 3, 41597] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_706 : ∃ p : ℕ, Nat.Prime p ∧ (706 ^ 2 + 3 * 706 - 2) / 2 ≤ p ∧ p ≤ 706 * (706 + 5) / 2 :=
  ⟨250279, (lucas_prime 250279 3 [2, 3, 7, 59, 101] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_707 : ∃ p : ℕ, Nat.Prime p ∧ (707 ^ 2 + 3 * 707 - 2) / 2 ≤ p ∧ p ≤ 707 * (707 + 5) / 2 :=
  ⟨250993, (lucas_prime 250993 5 [2, 2, 2, 2, 3, 3, 3, 7, 83] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_708 : ∃ p : ℕ, Nat.Prime p ∧ (708 ^ 2 + 3 * 708 - 2) / 2 ≤ p ∧ p ≤ 708 * (708 + 5) / 2 :=
  ⟨251701, (lucas_prime 251701 6 [2, 2, 3, 5, 5, 839] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_709 : ∃ p : ℕ, Nat.Prime p ∧ (709 ^ 2 + 3 * 709 - 2) / 2 ≤ p ∧ p ≤ 709 * (709 + 5) / 2 :=
  ⟨252409, (lucas_prime 252409 7 [2, 2, 2, 3, 13, 809] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_710 : ∃ p : ℕ, Nat.Prime p ∧ (710 ^ 2 + 3 * 710 - 2) / 2 ≤ p ∧ p ≤ 710 * (710 + 5) / 2 :=
  ⟨253133, (lucas_prime 253133 2 [2, 2, 11, 11, 523] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_711 : ∃ p : ℕ, Nat.Prime p ∧ (711 ^ 2 + 3 * 711 - 2) / 2 ≤ p ∧ p ≤ 711 * (711 + 5) / 2 :=
  ⟨253853, (lucas_prime 253853 2 [2, 2, 63463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_712 : ∃ p : ℕ, Nat.Prime p ∧ (712 ^ 2 + 3 * 712 - 2) / 2 ≤ p ∧ p ≤ 712 * (712 + 5) / 2 :=
  ⟨254557, (lucas_prime 254557 2 [2, 2, 3, 3, 3, 2357] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_713 : ∃ p : ℕ, Nat.Prime p ∧ (713 ^ 2 + 3 * 713 - 2) / 2 ≤ p ∧ p ≤ 713 * (713 + 5) / 2 :=
  ⟨255253, (lucas_prime 255253 5 [2, 2, 3, 89, 239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_714 : ∃ p : ℕ, Nat.Prime p ∧ (714 ^ 2 + 3 * 714 - 2) / 2 ≤ p ∧ p ≤ 714 * (714 + 5) / 2 :=
  ⟨255971, (lucas_prime 255971 6 [2, 5, 11, 13, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_715 : ∃ p : ℕ, Nat.Prime p ∧ (715 ^ 2 + 3 * 715 - 2) / 2 ≤ p ∧ p ≤ 715 * (715 + 5) / 2 :=
  ⟨256687, (lucas_prime 256687 3 [2, 3, 179, 239] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_716 : ∃ p : ℕ, Nat.Prime p ∧ (716 ^ 2 + 3 * 716 - 2) / 2 ≤ p ∧ p ≤ 716 * (716 + 5) / 2 :=
  ⟨257401, (lucas_prime 257401 29 [2, 2, 2, 3, 3, 5, 5, 11, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_717 : ∃ p : ℕ, Nat.Prime p ∧ (717 ^ 2 + 3 * 717 - 2) / 2 ≤ p ∧ p ≤ 717 * (717 + 5) / 2 :=
  ⟨258119, (lucas_prime 258119 7 [2, 7, 103, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_718 : ∃ p : ℕ, Nat.Prime p ∧ (718 ^ 2 + 3 * 718 - 2) / 2 ≤ p ∧ p ≤ 718 * (718 + 5) / 2 :=
  ⟨258847, (lucas_prime 258847 3 [2, 3, 7, 6163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_719 : ∃ p : ℕ, Nat.Prime p ∧ (719 ^ 2 + 3 * 719 - 2) / 2 ≤ p ∧ p ≤ 719 * (719 + 5) / 2 :=
  ⟨259577, (lucas_prime 259577 3 [2, 2, 2, 71, 457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_720 : ∃ p : ℕ, Nat.Prime p ∧ (720 ^ 2 + 3 * 720 - 2) / 2 ≤ p ∧ p ≤ 720 * (720 + 5) / 2 :=
  ⟨260317, (lucas_prime 260317 18 [2, 2, 3, 3, 7, 1033] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_721 : ∃ p : ℕ, Nat.Prime p ∧ (721 ^ 2 + 3 * 721 - 2) / 2 ≤ p ∧ p ≤ 721 * (721 + 5) / 2 :=
  ⟨261011, (lucas_prime 261011 7 [2, 5, 43, 607] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_722 : ∃ p : ℕ, Nat.Prime p ∧ (722 ^ 2 + 3 * 722 - 2) / 2 ≤ p ∧ p ≤ 722 * (722 + 5) / 2 :=
  ⟨261739, (lucas_prime 261739 2 [2, 3, 3, 3, 37, 131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_723 : ∃ p : ℕ, Nat.Prime p ∧ (723 ^ 2 + 3 * 723 - 2) / 2 ≤ p ∧ p ≤ 723 * (723 + 5) / 2 :=
  ⟨262459, (lucas_prime 262459 2 [2, 3, 3, 7, 2083] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_724 : ∃ p : ℕ, Nat.Prime p ∧ (724 ^ 2 + 3 * 724 - 2) / 2 ≤ p ∧ p ≤ 724 * (724 + 5) / 2 :=
  ⟨263183, (lucas_prime 263183 5 [2, 131591] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_725 : ∃ p : ℕ, Nat.Prime p ∧ (725 ^ 2 + 3 * 725 - 2) / 2 ≤ p ∧ p ≤ 725 * (725 + 5) / 2 :=
  ⟨263899, (lucas_prime 263899 10 [2, 3, 3, 3, 3, 3, 3, 181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_726 : ∃ p : ℕ, Nat.Prime p ∧ (726 ^ 2 + 3 * 726 - 2) / 2 ≤ p ∧ p ≤ 726 * (726 + 5) / 2 :=
  ⟨264631, (lucas_prime 264631 15 [2, 3, 5, 8821] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_727 : ∃ p : ℕ, Nat.Prime p ∧ (727 ^ 2 + 3 * 727 - 2) / 2 ≤ p ∧ p ≤ 727 * (727 + 5) / 2 :=
  ⟨265381, (lucas_prime 265381 14 [2, 2, 3, 5, 4423] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_728 : ∃ p : ℕ, Nat.Prime p ∧ (728 ^ 2 + 3 * 728 - 2) / 2 ≤ p ∧ p ≤ 728 * (728 + 5) / 2 :=
  ⟨266083, (lucas_prime 266083 2 [2, 3, 61, 727] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_729 : ∃ p : ℕ, Nat.Prime p ∧ (729 ^ 2 + 3 * 729 - 2) / 2 ≤ p ∧ p ≤ 729 * (729 + 5) / 2 :=
  ⟨266821, (lucas_prime 266821 2 [2, 2, 3, 5, 4447] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_730 : ∃ p : ℕ, Nat.Prime p ∧ (730 ^ 2 + 3 * 730 - 2) / 2 ≤ p ∧ p ≤ 730 * (730 + 5) / 2 :=
  ⟨267551, (lucas_prime 267551 13 [2, 5, 5, 5351] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_731 : ∃ p : ℕ, Nat.Prime p ∧ (731 ^ 2 + 3 * 731 - 2) / 2 ≤ p ∧ p ≤ 731 * (731 + 5) / 2 :=
  ⟨268283, (lucas_prime 268283 2 [2, 7, 19163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_732 : ∃ p : ℕ, Nat.Prime p ∧ (732 ^ 2 + 3 * 732 - 2) / 2 ≤ p ∧ p ≤ 732 * (732 + 5) / 2 :=
  ⟨269023, (lucas_prime 269023 3 [2, 3, 13, 3449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_733 : ∃ p : ℕ, Nat.Prime p ∧ (733 ^ 2 + 3 * 733 - 2) / 2 ≤ p ∧ p ≤ 733 * (733 + 5) / 2 :=
  ⟨269749, (lucas_prime 269749 2 [2, 2, 3, 3, 59, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_734 : ∃ p : ℕ, Nat.Prime p ∧ (734 ^ 2 + 3 * 734 - 2) / 2 ≤ p ∧ p ≤ 734 * (734 + 5) / 2 :=
  ⟨270493, (lucas_prime 270493 5 [2, 2, 3, 22541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_735 : ∃ p : ℕ, Nat.Prime p ∧ (735 ^ 2 + 3 * 735 - 2) / 2 ≤ p ∧ p ≤ 735 * (735 + 5) / 2 :=
  ⟨271217, (lucas_prime 271217 3 [2, 2, 2, 2, 11, 23, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_736 : ∃ p : ℕ, Nat.Prime p ∧ (736 ^ 2 + 3 * 736 - 2) / 2 ≤ p ∧ p ≤ 736 * (736 + 5) / 2 :=
  ⟨271967, (lucas_prime 271967 5 [2, 17, 19, 421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_737 : ∃ p : ℕ, Nat.Prime p ∧ (737 ^ 2 + 3 * 737 - 2) / 2 ≤ p ∧ p ≤ 737 * (737 + 5) / 2 :=
  ⟨272693, (lucas_prime 272693 2 [2, 2, 7, 9739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_738 : ∃ p : ℕ, Nat.Prime p ∧ (738 ^ 2 + 3 * 738 - 2) / 2 ≤ p ∧ p ≤ 738 * (738 + 5) / 2 :=
  ⟨273433, (lucas_prime 273433 5 [2, 2, 2, 3, 11393] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_739 : ∃ p : ℕ, Nat.Prime p ∧ (739 ^ 2 + 3 * 739 - 2) / 2 ≤ p ∧ p ≤ 739 * (739 + 5) / 2 :=
  ⟨274171, (lucas_prime 274171 7 [2, 3, 5, 13, 19, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_740 : ∃ p : ℕ, Nat.Prime p ∧ (740 ^ 2 + 3 * 740 - 2) / 2 ≤ p ∧ p ≤ 740 * (740 + 5) / 2 :=
  ⟨274909, (lucas_prime 274909 2 [2, 2, 3, 31, 739] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_741 : ∃ p : ℕ, Nat.Prime p ∧ (741 ^ 2 + 3 * 741 - 2) / 2 ≤ p ∧ p ≤ 741 * (741 + 5) / 2 :=
  ⟨275651, (lucas_prime 275651 2 [2, 5, 5, 37, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_742 : ∃ p : ℕ, Nat.Prime p ∧ (742 ^ 2 + 3 * 742 - 2) / 2 ≤ p ∧ p ≤ 742 * (742 + 5) / 2 :=
  ⟨276401, (lucas_prime 276401 3 [2, 2, 2, 2, 5, 5, 691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_743 : ∃ p : ℕ, Nat.Prime p ∧ (743 ^ 2 + 3 * 743 - 2) / 2 ≤ p ∧ p ≤ 743 * (743 + 5) / 2 :=
  ⟨277157, (lucas_prime 277157 2 [2, 2, 11, 6299] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_744 : ∃ p : ℕ, Nat.Prime p ∧ (744 ^ 2 + 3 * 744 - 2) / 2 ≤ p ∧ p ≤ 744 * (744 + 5) / 2 :=
  ⟨277883, (lucas_prime 277883 2 [2, 11, 17, 743] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_745 : ∃ p : ℕ, Nat.Prime p ∧ (745 ^ 2 + 3 * 745 - 2) / 2 ≤ p ∧ p ≤ 745 * (745 + 5) / 2 :=
  ⟨278639, (lucas_prime 278639 7 [2, 127, 1097] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_746 : ∃ p : ℕ, Nat.Prime p ∧ (746 ^ 2 + 3 * 746 - 2) / 2 ≤ p ∧ p ≤ 746 * (746 + 5) / 2 :=
  ⟨279397, (lucas_prime 279397 2 [2, 2, 3, 3, 3, 13, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_747 : ∃ p : ℕ, Nat.Prime p ∧ (747 ^ 2 + 3 * 747 - 2) / 2 ≤ p ∧ p ≤ 747 * (747 + 5) / 2 :=
  ⟨280129, (lucas_prime 280129 13 [2, 2, 2, 2, 2, 2, 3, 1459] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_748 : ∃ p : ℕ, Nat.Prime p ∧ (748 ^ 2 + 3 * 748 - 2) / 2 ≤ p ∧ p ≤ 748 * (748 + 5) / 2 :=
  ⟨280879, (lucas_prime 280879 7 [2, 3, 13, 13, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_749 : ∃ p : ℕ, Nat.Prime p ∧ (749 ^ 2 + 3 * 749 - 2) / 2 ≤ p ∧ p ≤ 749 * (749 + 5) / 2 :=
  ⟨281623, (lucas_prime 281623 3 [2, 3, 11, 17, 251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_750 : ∃ p : ℕ, Nat.Prime p ∧ (750 ^ 2 + 3 * 750 - 2) / 2 ≤ p ∧ p ≤ 750 * (750 + 5) / 2 :=
  ⟨282377, (lucas_prime 282377 3 [2, 2, 2, 47, 751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_751 : ∃ p : ℕ, Nat.Prime p ∧ (751 ^ 2 + 3 * 751 - 2) / 2 ≤ p ∧ p ≤ 751 * (751 + 5) / 2 :=
  ⟨283133, (lucas_prime 283133 2 [2, 2, 70783] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_752 : ∃ p : ℕ, Nat.Prime p ∧ (752 ^ 2 + 3 * 752 - 2) / 2 ≤ p ∧ p ≤ 752 * (752 + 5) / 2 :=
  ⟨283909, (lucas_prime 283909 2 [2, 2, 3, 59, 401] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_753 : ∃ p : ℕ, Nat.Prime p ∧ (753 ^ 2 + 3 * 753 - 2) / 2 ≤ p ∧ p ≤ 753 * (753 + 5) / 2 :=
  ⟨284633, (lucas_prime 284633 3 [2, 2, 2, 47, 757] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_754 : ∃ p : ℕ, Nat.Prime p ∧ (754 ^ 2 + 3 * 754 - 2) / 2 ≤ p ∧ p ≤ 754 * (754 + 5) / 2 :=
  ⟨285421, (lucas_prime 285421 19 [2, 2, 3, 5, 67, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_755 : ∃ p : ℕ, Nat.Prime p ∧ (755 ^ 2 + 3 * 755 - 2) / 2 ≤ p ∧ p ≤ 755 * (755 + 5) / 2 :=
  ⟨286163, (lucas_prime 286163 2 [2, 199, 719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_756 : ∃ p : ℕ, Nat.Prime p ∧ (756 ^ 2 + 3 * 756 - 2) / 2 ≤ p ∧ p ≤ 756 * (756 + 5) / 2 :=
  ⟨286927, (lucas_prime 286927 3 [2, 3, 17, 29, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_757 : ∃ p : ℕ, Nat.Prime p ∧ (757 ^ 2 + 3 * 757 - 2) / 2 ≤ p ∧ p ≤ 757 * (757 + 5) / 2 :=
  ⟨287669, (lucas_prime 287669 2 [2, 2, 71917] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_758 : ∃ p : ℕ, Nat.Prime p ∧ (758 ^ 2 + 3 * 758 - 2) / 2 ≤ p ∧ p ≤ 758 * (758 + 5) / 2 :=
  ⟨288427, (lucas_prime 288427 5 [2, 3, 53, 907] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_759 : ∃ p : ℕ, Nat.Prime p ∧ (759 ^ 2 + 3 * 759 - 2) / 2 ≤ p ∧ p ≤ 759 * (759 + 5) / 2 :=
  ⟨289181, (lucas_prime 289181 2 [2, 2, 5, 19, 761] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_760 : ∃ p : ℕ, Nat.Prime p ∧ (760 ^ 2 + 3 * 760 - 2) / 2 ≤ p ∧ p ≤ 760 * (760 + 5) / 2 :=
  ⟨289951, (lucas_prime 289951 6 [2, 3, 5, 5, 1933] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_761 : ∃ p : ℕ, Nat.Prime p ∧ (761 ^ 2 + 3 * 761 - 2) / 2 ≤ p ∧ p ≤ 761 * (761 + 5) / 2 :=
  ⟨290701, (lucas_prime 290701 2 [2, 2, 3, 3, 5, 5, 17, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_762 : ∃ p : ℕ, Nat.Prime p ∧ (762 ^ 2 + 3 * 762 - 2) / 2 ≤ p ∧ p ≤ 762 * (762 + 5) / 2 :=
  ⟨291481, (lucas_prime 291481 26 [2, 2, 2, 3, 5, 7, 347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_763 : ∃ p : ℕ, Nat.Prime p ∧ (763 ^ 2 + 3 * 763 - 2) / 2 ≤ p ∧ p ≤ 763 * (763 + 5) / 2 :=
  ⟨292231, (lucas_prime 292231 11 [2, 3, 3, 5, 17, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_764 : ∃ p : ℕ, Nat.Prime p ∧ (764 ^ 2 + 3 * 764 - 2) / 2 ≤ p ∧ p ≤ 764 * (764 + 5) / 2 :=
  ⟨292993, (lucas_prime 292993 5 [2, 2, 2, 2, 2, 2, 2, 3, 7, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_765 : ∃ p : ℕ, Nat.Prime p ∧ (765 ^ 2 + 3 * 765 - 2) / 2 ≤ p ∧ p ≤ 765 * (765 + 5) / 2 :=
  ⟨293767, (lucas_prime 293767 3 [2, 3, 11, 4451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_766 : ∃ p : ℕ, Nat.Prime p ∧ (766 ^ 2 + 3 * 766 - 2) / 2 ≤ p ∧ p ≤ 766 * (766 + 5) / 2 :=
  ⟨294529, (lucas_prime 294529 19 [2, 2, 2, 2, 2, 2, 2, 3, 13, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_767 : ∃ p : ℕ, Nat.Prime p ∧ (767 ^ 2 + 3 * 767 - 2) / 2 ≤ p ∧ p ≤ 767 * (767 + 5) / 2 :=
  ⟨295313, (lucas_prime 295313 3 [2, 2, 2, 2, 18457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_768 : ∃ p : ℕ, Nat.Prime p ∧ (768 ^ 2 + 3 * 768 - 2) / 2 ≤ p ∧ p ≤ 768 * (768 + 5) / 2 :=
  ⟨296071, (lucas_prime 296071 6 [2, 3, 5, 71, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_769 : ∃ p : ℕ, Nat.Prime p ∧ (769 ^ 2 + 3 * 769 - 2) / 2 ≤ p ∧ p ≤ 769 * (769 + 5) / 2 :=
  ⟨296833, (lucas_prime 296833 5 [2, 2, 2, 2, 2, 2, 2, 3, 773] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_770 : ∃ p : ℕ, Nat.Prime p ∧ (770 ^ 2 + 3 * 770 - 2) / 2 ≤ p ∧ p ≤ 770 * (770 + 5) / 2 :=
  ⟨297607, (lucas_prime 297607 6 [2, 3, 193, 257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_771 : ∃ p : ℕ, Nat.Prime p ∧ (771 ^ 2 + 3 * 771 - 2) / 2 ≤ p ∧ p ≤ 771 * (771 + 5) / 2 :=
  ⟨298399, (lucas_prime 298399 3 [2, 3, 41, 1213] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_772 : ∃ p : ℕ, Nat.Prime p ∧ (772 ^ 2 + 3 * 772 - 2) / 2 ≤ p ∧ p ≤ 772 * (772 + 5) / 2 :=
  ⟨299171, (lucas_prime 299171 6 [2, 5, 29917] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_773 : ∃ p : ℕ, Nat.Prime p ∧ (773 ^ 2 + 3 * 773 - 2) / 2 ≤ p ∧ p ≤ 773 * (773 + 5) / 2 :=
  ⟨299933, (lucas_prime 299933 2 [2, 2, 167, 449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_774 : ∃ p : ℕ, Nat.Prime p ∧ (774 ^ 2 + 3 * 774 - 2) / 2 ≤ p ∧ p ≤ 774 * (774 + 5) / 2 :=
  ⟨300719, (lucas_prime 300719 19 [2, 11, 13669] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_775 : ∃ p : ℕ, Nat.Prime p ∧ (775 ^ 2 + 3 * 775 - 2) / 2 ≤ p ∧ p ≤ 775 * (775 + 5) / 2 :=
  ⟨301487, (lucas_prime 301487 5 [2, 150743] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_776 : ∃ p : ℕ, Nat.Prime p ∧ (776 ^ 2 + 3 * 776 - 2) / 2 ≤ p ∧ p ≤ 776 * (776 + 5) / 2 :=
  ⟨302261, (lucas_prime 302261 10 [2, 2, 5, 7, 17, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_777 : ∃ p : ℕ, Nat.Prime p ∧ (777 ^ 2 + 3 * 777 - 2) / 2 ≤ p ∧ p ≤ 777 * (777 + 5) / 2 :=
  ⟨303029, (lucas_prime 303029 2 [2, 2, 11, 71, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_778 : ∃ p : ℕ, Nat.Prime p ∧ (778 ^ 2 + 3 * 778 - 2) / 2 ≤ p ∧ p ≤ 778 * (778 + 5) / 2 :=
  ⟨303817, (lucas_prime 303817 7 [2, 2, 2, 3, 12659] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_779 : ∃ p : ℕ, Nat.Prime p ∧ (779 ^ 2 + 3 * 779 - 2) / 2 ≤ p ∧ p ≤ 779 * (779 + 5) / 2 :=
  ⟨304597, (lucas_prime 304597 6 [2, 2, 3, 3, 8461] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_780 : ∃ p : ℕ, Nat.Prime p ∧ (780 ^ 2 + 3 * 780 - 2) / 2 ≤ p ∧ p ≤ 780 * (780 + 5) / 2 :=
  ⟨305369, (lucas_prime 305369 6 [2, 2, 2, 7, 7, 19, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_781 : ∃ p : ℕ, Nat.Prime p ∧ (781 ^ 2 + 3 * 781 - 2) / 2 ≤ p ∧ p ≤ 781 * (781 + 5) / 2 :=
  ⟨306157, (lucas_prime 306157 5 [2, 2, 3, 31, 823] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_782 : ∃ p : ℕ, Nat.Prime p ∧ (782 ^ 2 + 3 * 782 - 2) / 2 ≤ p ∧ p ≤ 782 * (782 + 5) / 2 :=
  ⟨306941, (lucas_prime 306941 2 [2, 2, 5, 103, 149] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_783 : ∃ p : ℕ, Nat.Prime p ∧ (783 ^ 2 + 3 * 783 - 2) / 2 ≤ p ∧ p ≤ 783 * (783 + 5) / 2 :=
  ⟨307733, (lucas_prime 307733 2 [2, 2, 107, 719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_784 : ∃ p : ℕ, Nat.Prime p ∧ (784 ^ 2 + 3 * 784 - 2) / 2 ≤ p ∧ p ≤ 784 * (784 + 5) / 2 :=
  ⟨308507, (lucas_prime 308507 2 [2, 11, 37, 379] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_785 : ∃ p : ℕ, Nat.Prime p ∧ (785 ^ 2 + 3 * 785 - 2) / 2 ≤ p ∧ p ≤ 785 * (785 + 5) / 2 :=
  ⟨309289, (lucas_prime 309289 26 [2, 2, 2, 3, 7, 7, 263] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_786 : ∃ p : ℕ, Nat.Prime p ∧ (786 ^ 2 + 3 * 786 - 2) / 2 ≤ p ∧ p ≤ 786 * (786 + 5) / 2 :=
  ⟨310081, (lucas_prime 310081 11 [2, 2, 2, 2, 2, 2, 3, 5, 17, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_787 : ∃ p : ℕ, Nat.Prime p ∧ (787 ^ 2 + 3 * 787 - 2) / 2 ≤ p ∧ p ≤ 787 * (787 + 5) / 2 :=
  ⟨310867, (lucas_prime 310867 2 [2, 3, 197, 263] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_788 : ∃ p : ℕ, Nat.Prime p ∧ (788 ^ 2 + 3 * 788 - 2) / 2 ≤ p ∧ p ≤ 788 * (788 + 5) / 2 :=
  ⟨311653, (lucas_prime 311653 5 [2, 2, 3, 3, 11, 787] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_789 : ∃ p : ℕ, Nat.Prime p ∧ (789 ^ 2 + 3 * 789 - 2) / 2 ≤ p ∧ p ≤ 789 * (789 + 5) / 2 :=
  ⟨312451, (lucas_prime 312451 2 [2, 3, 5, 5, 2083] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_790 : ∃ p : ℕ, Nat.Prime p ∧ (790 ^ 2 + 3 * 790 - 2) / 2 ≤ p ∧ p ≤ 790 * (790 + 5) / 2 :=
  ⟨313241, (lucas_prime 313241 3 [2, 2, 2, 5, 41, 191] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_791 : ∃ p : ℕ, Nat.Prime p ∧ (791 ^ 2 + 3 * 791 - 2) / 2 ≤ p ∧ p ≤ 791 * (791 + 5) / 2 :=
  ⟨314059, (lucas_prime 314059 11 [2, 3, 17, 3079] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_792 : ∃ p : ℕ, Nat.Prime p ∧ (792 ^ 2 + 3 * 792 - 2) / 2 ≤ p ∧ p ≤ 792 * (792 + 5) / 2 :=
  ⟨314827, (lucas_prime 314827 3 [2, 3, 137, 383] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_793 : ∃ p : ℕ, Nat.Prime p ∧ (793 ^ 2 + 3 * 793 - 2) / 2 ≤ p ∧ p ≤ 793 * (793 + 5) / 2 :=
  ⟨315613, (lucas_prime 315613 2 [2, 2, 3, 3, 11, 797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_794 : ∃ p : ℕ, Nat.Prime p ∧ (794 ^ 2 + 3 * 794 - 2) / 2 ≤ p ∧ p ≤ 794 * (794 + 5) / 2 :=
  ⟨316423, (lucas_prime 316423 3 [2, 3, 3, 17579] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_795 : ∃ p : ℕ, Nat.Prime p ∧ (795 ^ 2 + 3 * 795 - 2) / 2 ≤ p ∧ p ≤ 795 * (795 + 5) / 2 :=
  ⟨317209, (lucas_prime 317209 11 [2, 2, 2, 3, 13217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_796 : ∃ p : ℕ, Nat.Prime p ∧ (796 ^ 2 + 3 * 796 - 2) / 2 ≤ p ∧ p ≤ 796 * (796 + 5) / 2 :=
  ⟨318001, (lucas_prime 318001 13 [2, 2, 2, 2, 3, 5, 5, 5, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_797 : ∃ p : ℕ, Nat.Prime p ∧ (797 ^ 2 + 3 * 797 - 2) / 2 ≤ p ∧ p ≤ 797 * (797 + 5) / 2 :=
  ⟨318809, (lucas_prime 318809 3 [2, 2, 2, 7, 5693] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_798 : ∃ p : ℕ, Nat.Prime p ∧ (798 ^ 2 + 3 * 798 - 2) / 2 ≤ p ∧ p ≤ 798 * (798 + 5) / 2 :=
  ⟨319601, (lucas_prime 319601 3 [2, 2, 2, 2, 5, 5, 17, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_799 : ∃ p : ℕ, Nat.Prime p ∧ (799 ^ 2 + 3 * 799 - 2) / 2 ≤ p ∧ p ≤ 799 * (799 + 5) / 2 :=
  ⟨320401, (lucas_prime 320401 23 [2, 2, 2, 2, 3, 3, 5, 5, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_800 : ∃ p : ℕ, Nat.Prime p ∧ (800 ^ 2 + 3 * 800 - 2) / 2 ≤ p ∧ p ≤ 800 * (800 + 5) / 2 :=
  ⟨321199, (lucas_prime 321199 3 [2, 3, 17, 47, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_801 : ∃ p : ℕ, Nat.Prime p ∧ (801 ^ 2 + 3 * 801 - 2) / 2 ≤ p ∧ p ≤ 801 * (801 + 5) / 2 :=
  ⟨322001, (lucas_prime 322001 3 [2, 2, 2, 2, 5, 5, 5, 7, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_802 : ∃ p : ℕ, Nat.Prime p ∧ (802 ^ 2 + 3 * 802 - 2) / 2 ≤ p ∧ p ≤ 802 * (802 + 5) / 2 :=
  ⟨322807, (lucas_prime 322807 5 [2, 3, 11, 67, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_803 : ∃ p : ℕ, Nat.Prime p ∧ (803 ^ 2 + 3 * 803 - 2) / 2 ≤ p ∧ p ≤ 803 * (803 + 5) / 2 :=
  ⟨323623, (lucas_prime 323623 3 [2, 3, 3, 3, 13, 461] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_804 : ∃ p : ℕ, Nat.Prime p ∧ (804 ^ 2 + 3 * 804 - 2) / 2 ≤ p ∧ p ≤ 804 * (804 + 5) / 2 :=
  ⟨324419, (lucas_prime 324419 2 [2, 162209] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_805 : ∃ p : ℕ, Nat.Prime p ∧ (805 ^ 2 + 3 * 805 - 2) / 2 ≤ p ∧ p ≤ 805 * (805 + 5) / 2 :=
  ⟨325219, (lucas_prime 325219 2 [2, 3, 67, 809] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_806 : ∃ p : ℕ, Nat.Prime p ∧ (806 ^ 2 + 3 * 806 - 2) / 2 ≤ p ∧ p ≤ 806 * (806 + 5) / 2 :=
  ⟨326057, (lucas_prime 326057 3 [2, 2, 2, 53, 769] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_807 : ∃ p : ℕ, Nat.Prime p ∧ (807 ^ 2 + 3 * 807 - 2) / 2 ≤ p ∧ p ≤ 807 * (807 + 5) / 2 :=
  ⟨326863, (lucas_prime 326863 11 [2, 3, 3, 3, 6053] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_808 : ∃ p : ℕ, Nat.Prime p ∧ (808 ^ 2 + 3 * 808 - 2) / 2 ≤ p ∧ p ≤ 808 * (808 + 5) / 2 :=
  ⟨327647, (lucas_prime 327647 5 [2, 11, 53, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_809 : ∃ p : ℕ, Nat.Prime p ∧ (809 ^ 2 + 3 * 809 - 2) / 2 ≤ p ∧ p ≤ 809 * (809 + 5) / 2 :=
  ⟨328481, (lucas_prime 328481 3 [2, 2, 2, 2, 2, 5, 2053] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_810 : ∃ p : ℕ, Nat.Prime p ∧ (810 ^ 2 + 3 * 810 - 2) / 2 ≤ p ∧ p ≤ 810 * (810 + 5) / 2 :=
  ⟨329267, (lucas_prime 329267 2 [2, 7, 29, 811] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_811 : ∃ p : ℕ, Nat.Prime p ∧ (811 ^ 2 + 3 * 811 - 2) / 2 ≤ p ∧ p ≤ 811 * (811 + 5) / 2 :=
  ⟨330097, (lucas_prime 330097 5 [2, 2, 2, 2, 3, 13, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_812 : ∃ p : ℕ, Nat.Prime p ∧ (812 ^ 2 + 3 * 812 - 2) / 2 ≤ p ∧ p ≤ 812 * (812 + 5) / 2 :=
  ⟨330899, (lucas_prime 330899 2 [2, 165449] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_813 : ∃ p : ℕ, Nat.Prime p ∧ (813 ^ 2 + 3 * 813 - 2) / 2 ≤ p ∧ p ≤ 813 * (813 + 5) / 2 :=
  ⟨331711, (lucas_prime 331711 3 [2, 3, 5, 11057] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_814 : ∃ p : ℕ, Nat.Prime p ∧ (814 ^ 2 + 3 * 814 - 2) / 2 ≤ p ∧ p ≤ 814 * (814 + 5) / 2 :=
  ⟨332561, (lucas_prime 332561 3 [2, 2, 2, 2, 5, 4157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_815 : ∃ p : ℕ, Nat.Prime p ∧ (815 ^ 2 + 3 * 815 - 2) / 2 ≤ p ∧ p ≤ 815 * (815 + 5) / 2 :=
  ⟨333337, (lucas_prime 333337 5 [2, 2, 2, 3, 17, 19, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_816 : ∃ p : ℕ, Nat.Prime p ∧ (816 ^ 2 + 3 * 816 - 2) / 2 ≤ p ∧ p ≤ 816 * (816 + 5) / 2 :=
  ⟨334157, (lucas_prime 334157 2 [2, 2, 139, 601] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_817 : ∃ p : ℕ, Nat.Prime p ∧ (817 ^ 2 + 3 * 817 - 2) / 2 ≤ p ∧ p ≤ 817 * (817 + 5) / 2 :=
  ⟨334973, (lucas_prime 334973 2 [2, 2, 11, 23, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_818 : ∃ p : ℕ, Nat.Prime p ∧ (818 ^ 2 + 3 * 818 - 2) / 2 ≤ p ∧ p ≤ 818 * (818 + 5) / 2 :=
  ⟨335807, (lucas_prime 335807 5 [2, 19, 8837] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_819 : ∃ p : ℕ, Nat.Prime p ∧ (819 ^ 2 + 3 * 819 - 2) / 2 ≤ p ∧ p ≤ 819 * (819 + 5) / 2 :=
  ⟨336613, (lucas_prime 336613 2 [2, 2, 3, 28051] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_820 : ∃ p : ℕ, Nat.Prime p ∧ (820 ^ 2 + 3 * 820 - 2) / 2 ≤ p ∧ p ≤ 820 * (820 + 5) / 2 :=
  ⟨337453, (lucas_prime 337453 2 [2, 2, 3, 61, 461] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩

private theorem block_671_695 (j : ℕ) (hlo : 671 ≤ j) (hhi : j ≤ 695) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
  · exact exists_676
  · exact exists_677
  · exact exists_678
  · exact exists_679
  · exact exists_680
  · exact exists_681
  · exact exists_682
  · exact exists_683
  · exact exists_684
  · exact exists_685
  · exact exists_686
  · exact exists_687
  · exact exists_688
  · exact exists_689
  · exact exists_690
  · exact exists_691
  · exact exists_692
  · exact exists_693
  · exact exists_694
  · exact exists_695
private theorem block_696_720 (j : ℕ) (hlo : 696 ≤ j) (hhi : j ≤ 720) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
  · exact exists_701
  · exact exists_702
  · exact exists_703
  · exact exists_704
  · exact exists_705
  · exact exists_706
  · exact exists_707
  · exact exists_708
  · exact exists_709
  · exact exists_710
  · exact exists_711
  · exact exists_712
  · exact exists_713
  · exact exists_714
  · exact exists_715
  · exact exists_716
  · exact exists_717
  · exact exists_718
  · exact exists_719
  · exact exists_720
private theorem block_721_745 (j : ℕ) (hlo : 721 ≤ j) (hhi : j ≤ 745) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
  · exact exists_726
  · exact exists_727
  · exact exists_728
  · exact exists_729
  · exact exists_730
  · exact exists_731
  · exact exists_732
  · exact exists_733
  · exact exists_734
  · exact exists_735
  · exact exists_736
  · exact exists_737
  · exact exists_738
  · exact exists_739
  · exact exists_740
  · exact exists_741
  · exact exists_742
  · exact exists_743
  · exact exists_744
  · exact exists_745
private theorem block_746_770 (j : ℕ) (hlo : 746 ≤ j) (hhi : j ≤ 770) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750
  · exact exists_751
  · exact exists_752
  · exact exists_753
  · exact exists_754
  · exact exists_755
  · exact exists_756
  · exact exists_757
  · exact exists_758
  · exact exists_759
  · exact exists_760
  · exact exists_761
  · exact exists_762
  · exact exists_763
  · exact exists_764
  · exact exists_765
  · exact exists_766
  · exact exists_767
  · exact exists_768
  · exact exists_769
  · exact exists_770
private theorem block_771_795 (j : ℕ) (hlo : 771 ≤ j) (hhi : j ≤ 795) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
  · exact exists_776
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
private theorem block_796_820 (j : ℕ) (hlo : 796 ≤ j) (hhi : j ≤ 820) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  interval_cases j
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
  · exact exists_801
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820

private theorem of_range (j : ℕ) (hlo : 671 ≤ j) (hN : j ≤ 820) :
    ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2 := by
  rcases Nat.lt_or_ge j 696 with h696 | h696
  · exact block_671_695 j hlo (Nat.lt_succ_iff.mp h696)
  rcases Nat.lt_or_ge j 721 with h721 | h721
  · exact block_696_720 j h696 (Nat.lt_succ_iff.mp h721)
  rcases Nat.lt_or_ge j 746 with h746 | h746
  · exact block_721_745 j h721 (Nat.lt_succ_iff.mp h746)
  rcases Nat.lt_or_ge j 771 with h771 | h771
  · exact block_746_770 j h746 (Nat.lt_succ_iff.mp h771)
  rcases Nat.lt_or_ge j 796 with h796 | h796
  · exact block_771_795 j h771 (Nat.lt_succ_iff.mp h796)
  exact block_796_820 j h796 hN

def H1 : Prop := ∀ j : ℕ, 670 < j → j ≤ 820 → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

def H2 : Prop := ∀ j : ℕ, 820 < j → ∃ p : ℕ, Nat.Prime p ∧ (j ^ 2 + 3 * j - 2) / 2 ≤ p ∧ p ≤ j * (j + 5) / 2

theorem H1_holds : H1 := by
  intro j hlo hhi
  have hl : 671 ≤ j := by omega
  exact of_range j hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 j hlo
  by_cases hle : j ≤ 820
  · exact h1 j hlo hle
  · exact h2 j (by omega)

end OMA.R_oeis_a309121_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
