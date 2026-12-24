import OMAReductions.R_oeis_a285786_R1_H2_R1
import Mathlib

/-
  Explicit Oppermann-interval prime witnesses for 212 ≤ k ≤ 300 of H2 of oeis-a285786.R1.H2.R1.
  The leftover is the same statement for k > 300.
-/

namespace OMA.R_oeis_a285786_R1_H2_R1_H2_R1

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

private theorem exists_212 : ∃ p : ℕ, Nat.Prime p ∧ (212 + 1) ^ 2 < p ∧ p < (212 + 1) * (212 + 2) :=
  ⟨45377, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_213 : ∃ p : ℕ, Nat.Prime p ∧ (213 + 1) ^ 2 < p ∧ p < (213 + 1) * (213 + 2) :=
  ⟨45817, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_214 : ∃ p : ℕ, Nat.Prime p ∧ (214 + 1) ^ 2 < p ∧ p < (214 + 1) * (214 + 2) :=
  ⟨46229, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_215 : ∃ p : ℕ, Nat.Prime p ∧ (215 + 1) ^ 2 < p ∧ p < (215 + 1) * (215 + 2) :=
  ⟨46663, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_216 : ∃ p : ℕ, Nat.Prime p ∧ (216 + 1) ^ 2 < p ∧ p < (216 + 1) * (216 + 2) :=
  ⟨47093, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_217 : ∃ p : ℕ, Nat.Prime p ∧ (217 + 1) ^ 2 < p ∧ p < (217 + 1) * (217 + 2) :=
  ⟨47527, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_218 : ∃ p : ℕ, Nat.Prime p ∧ (218 + 1) ^ 2 < p ∧ p < (218 + 1) * (218 + 2) :=
  ⟨47963, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_219 : ∃ p : ℕ, Nat.Prime p ∧ (219 + 1) ^ 2 < p ∧ p < (219 + 1) * (219 + 2) :=
  ⟨48407, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_220 : ∃ p : ℕ, Nat.Prime p ∧ (220 + 1) ^ 2 < p ∧ p < (220 + 1) * (220 + 2) :=
  ⟨48847, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_221 : ∃ p : ℕ, Nat.Prime p ∧ (221 + 1) ^ 2 < p ∧ p < (221 + 1) * (221 + 2) :=
  ⟨49297, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_222 : ∃ p : ℕ, Nat.Prime p ∧ (222 + 1) ^ 2 < p ∧ p < (222 + 1) * (222 + 2) :=
  ⟨49739, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_223 : ∃ p : ℕ, Nat.Prime p ∧ (223 + 1) ^ 2 < p ∧ p < (223 + 1) * (223 + 2) :=
  ⟨50177, (lucas_prime 50177 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_224 : ∃ p : ℕ, Nat.Prime p ∧ (224 + 1) ^ 2 < p ∧ p < (224 + 1) * (224 + 2) :=
  ⟨50627, (lucas_prime 50627 2 [2, 17, 1489] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_225 : ∃ p : ℕ, Nat.Prime p ∧ (225 + 1) ^ 2 < p ∧ p < (225 + 1) * (225 + 2) :=
  ⟨51109, (lucas_prime 51109 10 [2, 2, 3, 4259] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_226 : ∃ p : ℕ, Nat.Prime p ∧ (226 + 1) ^ 2 < p ∧ p < (226 + 1) * (226 + 2) :=
  ⟨51539, (lucas_prime 51539 2 [2, 73, 353] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_227 : ∃ p : ℕ, Nat.Prime p ∧ (227 + 1) ^ 2 < p ∧ p < (227 + 1) * (227 + 2) :=
  ⟨51991, (lucas_prime 51991 7 [2, 3, 5, 1733] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_228 : ∃ p : ℕ, Nat.Prime p ∧ (228 + 1) ^ 2 < p ∧ p < (228 + 1) * (228 + 2) :=
  ⟨52453, (lucas_prime 52453 2 [2, 2, 3, 3, 31, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_229 : ∃ p : ℕ, Nat.Prime p ∧ (229 + 1) ^ 2 < p ∧ p < (229 + 1) * (229 + 2) :=
  ⟨52901, (lucas_prime 52901 3 [2, 2, 5, 5, 23, 23] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_230 : ∃ p : ℕ, Nat.Prime p ∧ (230 + 1) ^ 2 < p ∧ p < (230 + 1) * (230 + 2) :=
  ⟨53377, (lucas_prime 53377 5 [2, 2, 2, 2, 2, 2, 2, 3, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_231 : ∃ p : ℕ, Nat.Prime p ∧ (231 + 1) ^ 2 < p ∧ p < (231 + 1) * (231 + 2) :=
  ⟨53831, (lucas_prime 53831 7 [2, 5, 7, 769] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_232 : ∃ p : ℕ, Nat.Prime p ∧ (232 + 1) ^ 2 < p ∧ p < (232 + 1) * (232 + 2) :=
  ⟨54293, (lucas_prime 54293 2 [2, 2, 7, 7, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_233 : ∃ p : ℕ, Nat.Prime p ∧ (233 + 1) ^ 2 < p ∧ p < (233 + 1) * (233 + 2) :=
  ⟨54767, (lucas_prime 54767 5 [2, 139, 197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_234 : ∃ p : ℕ, Nat.Prime p ∧ (234 + 1) ^ 2 < p ∧ p < (234 + 1) * (234 + 2) :=
  ⟨55229, (lucas_prime 55229 2 [2, 2, 13807] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_235 : ∃ p : ℕ, Nat.Prime p ∧ (235 + 1) ^ 2 < p ∧ p < (235 + 1) * (235 + 2) :=
  ⟨55697, (lucas_prime 55697 3 [2, 2, 2, 2, 59, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_236 : ∃ p : ℕ, Nat.Prime p ∧ (236 + 1) ^ 2 < p ∧ p < (236 + 1) * (236 + 2) :=
  ⟨56171, (lucas_prime 56171 2 [2, 5, 41, 137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_237 : ∃ p : ℕ, Nat.Prime p ∧ (237 + 1) ^ 2 < p ∧ p < (237 + 1) * (237 + 2) :=
  ⟨56659, (lucas_prime 56659 2 [2, 3, 7, 19, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_238 : ∃ p : ℕ, Nat.Prime p ∧ (238 + 1) ^ 2 < p ∧ p < (238 + 1) * (238 + 2) :=
  ⟨57131, (lucas_prime 57131 2 [2, 5, 29, 197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_239 : ∃ p : ℕ, Nat.Prime p ∧ (239 + 1) ^ 2 < p ∧ p < (239 + 1) * (239 + 2) :=
  ⟨57601, (lucas_prime 57601 7 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_240 : ∃ p : ℕ, Nat.Prime p ∧ (240 + 1) ^ 2 < p ∧ p < (240 + 1) * (240 + 2) :=
  ⟨58099, (lucas_prime 58099 10 [2, 3, 23, 421] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_241 : ∃ p : ℕ, Nat.Prime p ∧ (241 + 1) ^ 2 < p ∧ p < (241 + 1) * (241 + 2) :=
  ⟨58567, (lucas_prime 58567 6 [2, 3, 43, 227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_242 : ∃ p : ℕ, Nat.Prime p ∧ (242 + 1) ^ 2 < p ∧ p < (242 + 1) * (242 + 2) :=
  ⟨59051, (lucas_prime 59051 10 [2, 5, 5, 1181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_243 : ∃ p : ℕ, Nat.Prime p ∧ (243 + 1) ^ 2 < p ∧ p < (243 + 1) * (243 + 2) :=
  ⟨59539, (lucas_prime 59539 2 [2, 3, 9923] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_244 : ∃ p : ℕ, Nat.Prime p ∧ (244 + 1) ^ 2 < p ∧ p < (244 + 1) * (244 + 2) :=
  ⟨60029, (lucas_prime 60029 2 [2, 2, 43, 349] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_245 : ∃ p : ℕ, Nat.Prime p ∧ (245 + 1) ^ 2 < p ∧ p < (245 + 1) * (245 + 2) :=
  ⟨60521, (lucas_prime 60521 3 [2, 2, 2, 5, 17, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_246 : ∃ p : ℕ, Nat.Prime p ∧ (246 + 1) ^ 2 < p ∧ p < (246 + 1) * (246 + 2) :=
  ⟨61027, (lucas_prime 61027 2 [2, 3, 7, 1453] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_247 : ∃ p : ℕ, Nat.Prime p ∧ (247 + 1) ^ 2 < p ∧ p < (247 + 1) * (247 + 2) :=
  ⟨61507, (lucas_prime 61507 2 [2, 3, 3, 3, 17, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_248 : ∃ p : ℕ, Nat.Prime p ∧ (248 + 1) ^ 2 < p ∧ p < (248 + 1) * (248 + 2) :=
  ⟨62003, (lucas_prime 62003 2 [2, 29, 1069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_249 : ∃ p : ℕ, Nat.Prime p ∧ (249 + 1) ^ 2 < p ∧ p < (249 + 1) * (249 + 2) :=
  ⟨62501, (lucas_prime 62501 2 [2, 2, 5, 5, 5, 5, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_250 : ∃ p : ℕ, Nat.Prime p ∧ (250 + 1) ^ 2 < p ∧ p < (250 + 1) * (250 + 2) :=
  ⟨63029, (lucas_prime 63029 2 [2, 2, 7, 2251] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_251 : ∃ p : ℕ, Nat.Prime p ∧ (251 + 1) ^ 2 < p ∧ p < (251 + 1) * (251 + 2) :=
  ⟨63521, (lucas_prime 63521 3 [2, 2, 2, 2, 2, 5, 397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_252 : ∃ p : ℕ, Nat.Prime p ∧ (252 + 1) ^ 2 < p ∧ p < (252 + 1) * (252 + 2) :=
  ⟨64013, (lucas_prime 64013 2 [2, 2, 13, 1231] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_253 : ∃ p : ℕ, Nat.Prime p ∧ (253 + 1) ^ 2 < p ∧ p < (253 + 1) * (253 + 2) :=
  ⟨64553, (lucas_prime 64553 3 [2, 2, 2, 8069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_254 : ∃ p : ℕ, Nat.Prime p ∧ (254 + 1) ^ 2 < p ∧ p < (254 + 1) * (254 + 2) :=
  ⟨65027, (lucas_prime 65027 2 [2, 13, 41, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_255 : ∃ p : ℕ, Nat.Prime p ∧ (255 + 1) ^ 2 < p ∧ p < (255 + 1) * (255 + 2) :=
  ⟨65537, (lucas_prime 65537 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_256 : ∃ p : ℕ, Nat.Prime p ∧ (256 + 1) ^ 2 < p ∧ p < (256 + 1) * (256 + 2) :=
  ⟨66067, (lucas_prime 66067 3 [2, 3, 7, 11, 11, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_257 : ∃ p : ℕ, Nat.Prime p ∧ (257 + 1) ^ 2 < p ∧ p < (257 + 1) * (257 + 2) :=
  ⟨66569, (lucas_prime 66569 3 [2, 2, 2, 53, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_258 : ∃ p : ℕ, Nat.Prime p ∧ (258 + 1) ^ 2 < p ∧ p < (258 + 1) * (258 + 2) :=
  ⟨67103, (lucas_prime 67103 5 [2, 7, 4793] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_259 : ∃ p : ℕ, Nat.Prime p ∧ (259 + 1) ^ 2 < p ∧ p < (259 + 1) * (259 + 2) :=
  ⟨67601, (lucas_prime 67601 3 [2, 2, 2, 2, 5, 5, 13, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_260 : ∃ p : ℕ, Nat.Prime p ∧ (260 + 1) ^ 2 < p ∧ p < (260 + 1) * (260 + 2) :=
  ⟨68141, (lucas_prime 68141 3 [2, 2, 5, 3407] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_261 : ∃ p : ℕ, Nat.Prime p ∧ (261 + 1) ^ 2 < p ∧ p < (261 + 1) * (261 + 2) :=
  ⟨68659, (lucas_prime 68659 2 [2, 3, 11443] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_262 : ∃ p : ℕ, Nat.Prime p ∧ (262 + 1) ^ 2 < p ∧ p < (262 + 1) * (262 + 2) :=
  ⟨69191, (lucas_prime 69191 11 [2, 5, 11, 17, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_263 : ∃ p : ℕ, Nat.Prime p ∧ (263 + 1) ^ 2 < p ∧ p < (263 + 1) * (263 + 2) :=
  ⟨69697, (lucas_prime 69697 5 [2, 2, 2, 2, 2, 2, 3, 3, 11, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_264 : ∃ p : ℕ, Nat.Prime p ∧ (264 + 1) ^ 2 < p ∧ p < (264 + 1) * (264 + 2) :=
  ⟨70229, (lucas_prime 70229 2 [2, 2, 97, 181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_265 : ∃ p : ℕ, Nat.Prime p ∧ (265 + 1) ^ 2 < p ∧ p < (265 + 1) * (265 + 2) :=
  ⟨70769, (lucas_prime 70769 3 [2, 2, 2, 2, 4423] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_266 : ∃ p : ℕ, Nat.Prime p ∧ (266 + 1) ^ 2 < p ∧ p < (266 + 1) * (266 + 2) :=
  ⟨71293, (lucas_prime 71293 5 [2, 2, 3, 13, 457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_267 : ∃ p : ℕ, Nat.Prime p ∧ (267 + 1) ^ 2 < p ∧ p < (267 + 1) * (267 + 2) :=
  ⟨71837, (lucas_prime 71837 2 [2, 2, 17959] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_268 : ∃ p : ℕ, Nat.Prime p ∧ (268 + 1) ^ 2 < p ∧ p < (268 + 1) * (268 + 2) :=
  ⟨72367, (lucas_prime 72367 3 [2, 3, 7, 1723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_269 : ∃ p : ℕ, Nat.Prime p ∧ (269 + 1) ^ 2 < p ∧ p < (269 + 1) * (269 + 2) :=
  ⟨72901, (lucas_prime 72901 2 [2, 2, 3, 3, 3, 3, 3, 3, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_270 : ∃ p : ℕ, Nat.Prime p ∧ (270 + 1) ^ 2 < p ∧ p < (270 + 1) * (270 + 2) :=
  ⟨73453, (lucas_prime 73453 2 [2, 2, 3, 6121] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_271 : ∃ p : ℕ, Nat.Prime p ∧ (271 + 1) ^ 2 < p ∧ p < (271 + 1) * (271 + 2) :=
  ⟨73999, (lucas_prime 73999 6 [2, 3, 3, 4111] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_272 : ∃ p : ℕ, Nat.Prime p ∧ (272 + 1) ^ 2 < p ∧ p < (272 + 1) * (272 + 2) :=
  ⟨74531, (lucas_prime 74531 2 [2, 5, 29, 257] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_273 : ∃ p : ℕ, Nat.Prime p ∧ (273 + 1) ^ 2 < p ∧ p < (273 + 1) * (273 + 2) :=
  ⟨75079, (lucas_prime 75079 3 [2, 3, 3, 43, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_274 : ∃ p : ℕ, Nat.Prime p ∧ (274 + 1) ^ 2 < p ∧ p < (274 + 1) * (274 + 2) :=
  ⟨75629, (lucas_prime 75629 2 [2, 2, 7, 37, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_275 : ∃ p : ℕ, Nat.Prime p ∧ (275 + 1) ^ 2 < p ∧ p < (275 + 1) * (275 + 2) :=
  ⟨76207, (lucas_prime 76207 3 [2, 3, 13, 977] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_276 : ∃ p : ℕ, Nat.Prime p ∧ (276 + 1) ^ 2 < p ∧ p < (276 + 1) * (276 + 2) :=
  ⟨76733, (lucas_prime 76733 2 [2, 2, 19183] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_277 : ∃ p : ℕ, Nat.Prime p ∧ (277 + 1) ^ 2 < p ∧ p < (277 + 1) * (277 + 2) :=
  ⟨77291, (lucas_prime 77291 2 [2, 5, 59, 131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_278 : ∃ p : ℕ, Nat.Prime p ∧ (278 + 1) ^ 2 < p ∧ p < (278 + 1) * (278 + 2) :=
  ⟨77849, (lucas_prime 77849 3 [2, 2, 2, 37, 263] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_279 : ∃ p : ℕ, Nat.Prime p ∧ (279 + 1) ^ 2 < p ∧ p < (279 + 1) * (279 + 2) :=
  ⟨78401, (lucas_prime 78401 13 [2, 2, 2, 2, 2, 2, 5, 5, 7, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_280 : ∃ p : ℕ, Nat.Prime p ∧ (280 + 1) ^ 2 < p ∧ p < (280 + 1) * (280 + 2) :=
  ⟨78977, (lucas_prime 78977 3 [2, 2, 2, 2, 2, 2, 2, 617] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_281 : ∃ p : ℕ, Nat.Prime p ∧ (281 + 1) ^ 2 < p ∧ p < (281 + 1) * (281 + 2) :=
  ⟨79531, (lucas_prime 79531 2 [2, 3, 5, 11, 241] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_282 : ∃ p : ℕ, Nat.Prime p ∧ (282 + 1) ^ 2 < p ∧ p < (282 + 1) * (282 + 2) :=
  ⟨80107, (lucas_prime 80107 2 [2, 3, 13, 13, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_283 : ∃ p : ℕ, Nat.Prime p ∧ (283 + 1) ^ 2 < p ∧ p < (283 + 1) * (283 + 2) :=
  ⟨80657, (lucas_prime 80657 3 [2, 2, 2, 2, 71, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_284 : ∃ p : ℕ, Nat.Prime p ∧ (284 + 1) ^ 2 < p ∧ p < (284 + 1) * (284 + 2) :=
  ⟨81233, (lucas_prime 81233 3 [2, 2, 2, 2, 5077] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_285 : ∃ p : ℕ, Nat.Prime p ∧ (285 + 1) ^ 2 < p ∧ p < (285 + 1) * (285 + 2) :=
  ⟨81799, (lucas_prime 81799 3 [2, 3, 13633] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_286 : ∃ p : ℕ, Nat.Prime p ∧ (286 + 1) ^ 2 < p ∧ p < (286 + 1) * (286 + 2) :=
  ⟨82373, (lucas_prime 82373 2 [2, 2, 20593] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_287 : ∃ p : ℕ, Nat.Prime p ∧ (287 + 1) ^ 2 < p ∧ p < (287 + 1) * (287 + 2) :=
  ⟨82963, (lucas_prime 82963 3 [2, 3, 3, 11, 419] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_288 : ∃ p : ℕ, Nat.Prime p ∧ (288 + 1) ^ 2 < p ∧ p < (288 + 1) * (288 + 2) :=
  ⟨83537, (lucas_prime 83537 3 [2, 2, 2, 2, 23, 227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_289 : ∃ p : ℕ, Nat.Prime p ∧ (289 + 1) ^ 2 < p ∧ p < (289 + 1) * (289 + 2) :=
  ⟨84121, (lucas_prime 84121 13 [2, 2, 2, 3, 5, 701] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_290 : ∃ p : ℕ, Nat.Prime p ∧ (290 + 1) ^ 2 < p ∧ p < (290 + 1) * (290 + 2) :=
  ⟨84691, (lucas_prime 84691 2 [2, 3, 3, 5, 941] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_291 : ∃ p : ℕ, Nat.Prime p ∧ (291 + 1) ^ 2 < p ∧ p < (291 + 1) * (291 + 2) :=
  ⟨85297, (lucas_prime 85297 15 [2, 2, 2, 2, 3, 1777] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_292 : ∃ p : ℕ, Nat.Prime p ∧ (292 + 1) ^ 2 < p ∧ p < (292 + 1) * (292 + 2) :=
  ⟨85853, (lucas_prime 85853 2 [2, 2, 13, 13, 127] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_293 : ∃ p : ℕ, Nat.Prime p ∧ (293 + 1) ^ 2 < p ∧ p < (293 + 1) * (293 + 2) :=
  ⟨86441, (lucas_prime 86441 3 [2, 2, 2, 5, 2161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_294 : ∃ p : ℕ, Nat.Prime p ∧ (294 + 1) ^ 2 < p ∧ p < (294 + 1) * (294 + 2) :=
  ⟨87037, (lucas_prime 87037 2 [2, 2, 3, 7253] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_295 : ∃ p : ℕ, Nat.Prime p ∧ (295 + 1) ^ 2 < p ∧ p < (295 + 1) * (295 + 2) :=
  ⟨87623, (lucas_prime 87623 5 [2, 193, 227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_296 : ∃ p : ℕ, Nat.Prime p ∧ (296 + 1) ^ 2 < p ∧ p < (296 + 1) * (296 + 2) :=
  ⟨88211, (lucas_prime 88211 2 [2, 5, 8821] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_297 : ∃ p : ℕ, Nat.Prime p ∧ (297 + 1) ^ 2 < p ∧ p < (297 + 1) * (297 + 2) :=
  ⟨88807, (lucas_prime 88807 5 [2, 3, 19, 19, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_298 : ∃ p : ℕ, Nat.Prime p ∧ (298 + 1) ^ 2 < p ∧ p < (298 + 1) * (298 + 2) :=
  ⟨89413, (lucas_prime 89413 2 [2, 2, 3, 7451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_299 : ∃ p : ℕ, Nat.Prime p ∧ (299 + 1) ^ 2 < p ∧ p < (299 + 1) * (299 + 2) :=
  ⟨90001, (lucas_prime 90001 13 [2, 2, 2, 2, 3, 3, 5, 5, 5, 5] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_300 : ∃ p : ℕ, Nat.Prime p ∧ (300 + 1) ^ 2 < p ∧ p < (300 + 1) * (300 + 2) :=
  ⟨90617, (lucas_prime 90617 3 [2, 2, 2, 47, 241] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_block_212_231 (k : ℕ) (hlo : 212 ≤ k) (hhi : k ≤ 231) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_212
  · exact exists_213
  · exact exists_214
  · exact exists_215
  · exact exists_216
  · exact exists_217
  · exact exists_218
  · exact exists_219
  · exact exists_220
  · exact exists_221
  · exact exists_222
  · exact exists_223
  · exact exists_224
  · exact exists_225
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230
  · exact exists_231
private theorem exists_block_232_251 (k : ℕ) (hlo : 232 ≤ k) (hhi : k ≤ 251) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_232
  · exact exists_233
  · exact exists_234
  · exact exists_235
  · exact exists_236
  · exact exists_237
  · exact exists_238
  · exact exists_239
  · exact exists_240
  · exact exists_241
  · exact exists_242
  · exact exists_243
  · exact exists_244
  · exact exists_245
  · exact exists_246
  · exact exists_247
  · exact exists_248
  · exact exists_249
  · exact exists_250
  · exact exists_251
private theorem exists_block_252_271 (k : ℕ) (hlo : 252 ≤ k) (hhi : k ≤ 271) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_252
  · exact exists_253
  · exact exists_254
  · exact exists_255
  · exact exists_256
  · exact exists_257
  · exact exists_258
  · exact exists_259
  · exact exists_260
  · exact exists_261
  · exact exists_262
  · exact exists_263
  · exact exists_264
  · exact exists_265
  · exact exists_266
  · exact exists_267
  · exact exists_268
  · exact exists_269
  · exact exists_270
  · exact exists_271
private theorem exists_block_272_291 (k : ℕ) (hlo : 272 ≤ k) (hhi : k ≤ 291) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
  · exact exists_276
  · exact exists_277
  · exact exists_278
  · exact exists_279
  · exact exists_280
  · exact exists_281
  · exact exists_282
  · exact exists_283
  · exact exists_284
  · exact exists_285
  · exact exists_286
  · exact exists_287
  · exact exists_288
  · exact exists_289
  · exact exists_290
  · exact exists_291
private theorem exists_block_292_300 (k : ℕ) (hlo : 292 ≤ k) (hhi : k ≤ 300) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  interval_cases k
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300

private theorem exists_of_range (k : ℕ) (hlo : 212 ≤ k) (hN : k ≤ 300) :
    ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2) := by
  rcases Nat.lt_or_ge k 232 with h232 | h232
  · exact exists_block_212_231 k hlo (Nat.lt_succ_iff.mp h232)
  rcases Nat.lt_or_ge k 252 with h252 | h252
  · exact exists_block_232_251 k h232 (Nat.lt_succ_iff.mp h252)
  rcases Nat.lt_or_ge k 272 with h272 | h272
  · exact exists_block_252_271 k h252 (Nat.lt_succ_iff.mp h272)
  rcases Nat.lt_or_ge k 292 with h292 | h292
  · exact exists_block_272_291 k h272 (Nat.lt_succ_iff.mp h292)
  exact exists_block_292_300 k h292 hN

def H1 : Prop :=
  ∀ k : ℕ, 212 ≤ k → k ≤ 300 → ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → (∃ m : ℕ, 150 ≤ m ∧ k * (k + 1) < 2 * m ^ 2 ∧ 2 * m ^ 2 < (k + 1) ^ 2) → ∃ p : ℕ, Nat.Prime p ∧ (k + 1) ^ 2 < p ∧ p < (k + 1) * (k + 2)

theorem H1_holds : H1 := by
  intro k hlo hhi
  exact exists_of_range k hlo hhi

theorem main : H1 → H2 → OMA.R_oeis_a285786_R1_H2_R1.H2 := by
  intro h1 h2 k hm
  have hlo : 212 ≤ k := by rcases hm with ⟨m, hm1, _, hm2⟩; nlinarith
  rcases Nat.lt_or_ge 300 k with h | h
  · exact h2 k h hm
  · exact h1 k hlo h

end OMA.R_oeis_a285786_R1_H2_R1_H2_R1
