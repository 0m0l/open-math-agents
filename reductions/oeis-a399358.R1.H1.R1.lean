import OMAReductions.R_oeis_a399358_R1
import Mathlib

/-
  Threshold split for H1 of oeis-a399358.R1 at B = 1000.
  For B ≤ 1000, the single witness t = 1074 yields prime pair (8140099507, 8139919063).
  The leftover is the same statement for B > 1000.
-/

namespace OMA.R_oeis_a399358_R1_H1_R1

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

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 1000 → ∃ t : ℕ, B < t ∧ (7056 * t ^ 2 + 1092 * t + 43).Prime ∧ (7056 * t ^ 2 + 924 * t + 31).Prime

def H2 : Prop :=
  ∀ B : ℕ, 1000 < B → ∃ t : ℕ, B < t ∧ (7056 * t ^ 2 + 1092 * t + 43).Prime ∧ (7056 * t ^ 2 + 924 * t + 31).Prime

theorem H1_holds : H1 := by
  intro B hB
  exact ⟨1074, by omega, by convert (lucas_prime 8140099507 3 [2, 3, 7, 11, 1367, 12889] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)) using 1; norm_num, by convert (lucas_prime 8139919063 3 [2, 3, 11, 83, 1087, 1367] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)) using 1; norm_num⟩

theorem main : H1 → H2 → OMA.R_oeis_a399358_R1.H1 := by
  intro h1 h2 B
  rcases Nat.lt_or_ge 1000 B with h | h
  · exact h2 B h
  · exact h1 B h

end OMA.R_oeis_a399358_R1_H1_R1
