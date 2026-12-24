import OMAReductions.R_oeis_a285786_R1_H2_R1
import Mathlib

/-
  Explicit Oppermann-interval prime witnesses for 212 ≤ k ≤ 300 of H1 of oeis-a285786.R1.H2.R1.
  The leftover is the same statement for k > 300.
-/

namespace OMA.R_oeis_a285786_R1_H2_R1_H1_R1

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

private theorem exists_212 : ∃ p : ℕ, Nat.Prime p ∧ 212 * (212 + 1) < p ∧ p < (212 + 1) ^ 2 :=
  ⟨45161, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_213 : ∃ p : ℕ, Nat.Prime p ∧ 213 * (213 + 1) < p ∧ p < (213 + 1) ^ 2 :=
  ⟨45587, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_214 : ∃ p : ℕ, Nat.Prime p ∧ 214 * (214 + 1) < p ∧ p < (214 + 1) ^ 2 :=
  ⟨46021, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_215 : ∃ p : ℕ, Nat.Prime p ∧ 215 * (215 + 1) < p ∧ p < (215 + 1) ^ 2 :=
  ⟨46441, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_216 : ∃ p : ℕ, Nat.Prime p ∧ 216 * (216 + 1) < p ∧ p < (216 + 1) ^ 2 :=
  ⟨46877, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_217 : ∃ p : ℕ, Nat.Prime p ∧ 217 * (217 + 1) < p ∧ p < (217 + 1) ^ 2 :=
  ⟨47309, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_218 : ∃ p : ℕ, Nat.Prime p ∧ 218 * (218 + 1) < p ∧ p < (218 + 1) ^ 2 :=
  ⟨47743, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_219 : ∃ p : ℕ, Nat.Prime p ∧ 219 * (219 + 1) < p ∧ p < (219 + 1) ^ 2 :=
  ⟨48187, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_220 : ∃ p : ℕ, Nat.Prime p ∧ 220 * (220 + 1) < p ∧ p < (220 + 1) ^ 2 :=
  ⟨48623, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_221 : ∃ p : ℕ, Nat.Prime p ∧ 221 * (221 + 1) < p ∧ p < (221 + 1) ^ 2 :=
  ⟨49069, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_222 : ∃ p : ℕ, Nat.Prime p ∧ 222 * (222 + 1) < p ∧ p < (222 + 1) ^ 2 :=
  ⟨49523, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_223 : ∃ p : ℕ, Nat.Prime p ∧ 223 * (223 + 1) < p ∧ p < (223 + 1) ^ 2 :=
  ⟨49957, (by norm_num), by norm_num, by norm_num⟩
private theorem exists_224 : ∃ p : ℕ, Nat.Prime p ∧ 224 * (224 + 1) < p ∧ p < (224 + 1) ^ 2 :=
  ⟨50411, (lucas_prime 50411 2 [2, 5, 71, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_225 : ∃ p : ℕ, Nat.Prime p ∧ 225 * (225 + 1) < p ∧ p < (225 + 1) ^ 2 :=
  ⟨50857, (lucas_prime 50857 19 [2, 2, 2, 3, 13, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_226 : ∃ p : ℕ, Nat.Prime p ∧ 226 * (226 + 1) < p ∧ p < (226 + 1) ^ 2 :=
  ⟨51307, (lucas_prime 51307 5 [2, 3, 17, 503] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_227 : ∃ p : ℕ, Nat.Prime p ∧ 227 * (227 + 1) < p ∧ p < (227 + 1) ^ 2 :=
  ⟨51767, (lucas_prime 51767 5 [2, 11, 13, 181] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_228 : ∃ p : ℕ, Nat.Prime p ∧ 228 * (228 + 1) < p ∧ p < (228 + 1) ^ 2 :=
  ⟨52223, (lucas_prime 52223 5 [2, 26111] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_229 : ∃ p : ℕ, Nat.Prime p ∧ 229 * (229 + 1) < p ∧ p < (229 + 1) ^ 2 :=
  ⟨52673, (lucas_prime 52673 3 [2, 2, 2, 2, 2, 2, 823] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_230 : ∃ p : ℕ, Nat.Prime p ∧ 230 * (230 + 1) < p ∧ p < (230 + 1) ^ 2 :=
  ⟨53147, (lucas_prime 53147 2 [2, 26573] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_231 : ∃ p : ℕ, Nat.Prime p ∧ 231 * (231 + 1) < p ∧ p < (231 + 1) ^ 2 :=
  ⟨53593, (lucas_prime 53593 5 [2, 2, 2, 3, 7, 11, 29] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_232 : ∃ p : ℕ, Nat.Prime p ∧ 232 * (232 + 1) < p ∧ p < (232 + 1) ^ 2 :=
  ⟨54059, (lucas_prime 54059 2 [2, 151, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_233 : ∃ p : ℕ, Nat.Prime p ∧ 233 * (233 + 1) < p ∧ p < (233 + 1) ^ 2 :=
  ⟨54539, (lucas_prime 54539 2 [2, 11, 37, 67] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_234 : ∃ p : ℕ, Nat.Prime p ∧ 234 * (234 + 1) < p ∧ p < (234 + 1) ^ 2 :=
  ⟨55001, (lucas_prime 55001 3 [2, 2, 2, 5, 5, 5, 5, 11] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_235 : ∃ p : ℕ, Nat.Prime p ∧ 235 * (235 + 1) < p ∧ p < (235 + 1) ^ 2 :=
  ⟨55469, (lucas_prime 55469 2 [2, 2, 7, 7, 283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_236 : ∃ p : ℕ, Nat.Prime p ∧ 236 * (236 + 1) < p ∧ p < (236 + 1) ^ 2 :=
  ⟨55933, (lucas_prime 55933 2 [2, 2, 3, 59, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_237 : ∃ p : ℕ, Nat.Prime p ∧ 237 * (237 + 1) < p ∧ p < (237 + 1) ^ 2 :=
  ⟨56417, (lucas_prime 56417 3 [2, 2, 2, 2, 2, 41, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_238 : ∃ p : ℕ, Nat.Prime p ∧ 238 * (238 + 1) < p ∧ p < (238 + 1) ^ 2 :=
  ⟨56891, (lucas_prime 56891 2 [2, 5, 5689] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_239 : ∃ p : ℕ, Nat.Prime p ∧ 239 * (239 + 1) < p ∧ p < (239 + 1) ^ 2 :=
  ⟨57367, (lucas_prime 57367 3 [2, 3, 3, 3187] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_240 : ∃ p : ℕ, Nat.Prime p ∧ 240 * (240 + 1) < p ∧ p < (240 + 1) ^ 2 :=
  ⟨57847, (lucas_prime 57847 3 [2, 3, 31, 311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_241 : ∃ p : ℕ, Nat.Prime p ∧ 241 * (241 + 1) < p ∧ p < (241 + 1) ^ 2 :=
  ⟨58337, (lucas_prime 58337 3 [2, 2, 2, 2, 2, 1823] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_242 : ∃ p : ℕ, Nat.Prime p ∧ 242 * (242 + 1) < p ∧ p < (242 + 1) ^ 2 :=
  ⟨58831, (lucas_prime 58831 11 [2, 3, 5, 37, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_243 : ∃ p : ℕ, Nat.Prime p ∧ 243 * (243 + 1) < p ∧ p < (243 + 1) ^ 2 :=
  ⟨59333, (lucas_prime 59333 2 [2, 2, 7, 13, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_244 : ∃ p : ℕ, Nat.Prime p ∧ 244 * (244 + 1) < p ∧ p < (244 + 1) ^ 2 :=
  ⟨59791, (lucas_prime 59791 3 [2, 3, 5, 1993] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_245 : ∃ p : ℕ, Nat.Prime p ∧ 245 * (245 + 1) < p ∧ p < (245 + 1) ^ 2 :=
  ⟨60271, (lucas_prime 60271 3 [2, 3, 5, 7, 7, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_246 : ∃ p : ℕ, Nat.Prime p ∧ 246 * (246 + 1) < p ∧ p < (246 + 1) ^ 2 :=
  ⟨60763, (lucas_prime 60763 3 [2, 3, 13, 19, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_247 : ∃ p : ℕ, Nat.Prime p ∧ 247 * (247 + 1) < p ∧ p < (247 + 1) ^ 2 :=
  ⟨61261, (lucas_prime 61261 2 [2, 2, 3, 5, 1021] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_248 : ∃ p : ℕ, Nat.Prime p ∧ 248 * (248 + 1) < p ∧ p < (248 + 1) ^ 2 :=
  ⟨61757, (lucas_prime 61757 2 [2, 2, 15439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_249 : ∃ p : ℕ, Nat.Prime p ∧ 249 * (249 + 1) < p ∧ p < (249 + 1) ^ 2 :=
  ⟨62273, (lucas_prime 62273 3 [2, 2, 2, 2, 2, 2, 7, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_250 : ∃ p : ℕ, Nat.Prime p ∧ 250 * (250 + 1) < p ∧ p < (250 + 1) ^ 2 :=
  ⟨62753, (lucas_prime 62753 3 [2, 2, 2, 2, 2, 37, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_251 : ∃ p : ℕ, Nat.Prime p ∧ 251 * (251 + 1) < p ∧ p < (251 + 1) ^ 2 :=
  ⟨63277, (lucas_prime 63277 2 [2, 2, 3, 5273] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_252 : ∃ p : ℕ, Nat.Prime p ∧ 252 * (252 + 1) < p ∧ p < (252 + 1) ^ 2 :=
  ⟨63761, (lucas_prime 63761 3 [2, 2, 2, 2, 5, 797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_253 : ∃ p : ℕ, Nat.Prime p ∧ 253 * (253 + 1) < p ∧ p < (253 + 1) ^ 2 :=
  ⟨64271, (lucas_prime 64271 7 [2, 5, 6427] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_254 : ∃ p : ℕ, Nat.Prime p ∧ 254 * (254 + 1) < p ∧ p < (254 + 1) ^ 2 :=
  ⟨64781, (lucas_prime 64781 2 [2, 2, 5, 41, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_255 : ∃ p : ℕ, Nat.Prime p ∧ 255 * (255 + 1) < p ∧ p < (255 + 1) ^ 2 :=
  ⟨65287, (lucas_prime 65287 3 [2, 3, 3, 3, 3, 13, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_256 : ∃ p : ℕ, Nat.Prime p ∧ 256 * (256 + 1) < p ∧ p < (256 + 1) ^ 2 :=
  ⟨65809, (lucas_prime 65809 11 [2, 2, 2, 2, 3, 3, 457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_257 : ∃ p : ℕ, Nat.Prime p ∧ 257 * (257 + 1) < p ∧ p < (257 + 1) ^ 2 :=
  ⟨66337, (lucas_prime 66337 5 [2, 2, 2, 2, 2, 3, 691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_258 : ∃ p : ℕ, Nat.Prime p ∧ 258 * (258 + 1) < p ∧ p < (258 + 1) ^ 2 :=
  ⟨66841, (lucas_prime 66841 7 [2, 2, 2, 3, 5, 557] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_259 : ∃ p : ℕ, Nat.Prime p ∧ 259 * (259 + 1) < p ∧ p < (259 + 1) ^ 2 :=
  ⟨67343, (lucas_prime 67343 5 [2, 11, 3061] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_260 : ∃ p : ℕ, Nat.Prime p ∧ 260 * (260 + 1) < p ∧ p < (260 + 1) ^ 2 :=
  ⟨67867, (lucas_prime 67867 2 [2, 3, 11311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_261 : ∃ p : ℕ, Nat.Prime p ∧ 261 * (261 + 1) < p ∧ p < (261 + 1) ^ 2 :=
  ⟨68389, (lucas_prime 68389 2 [2, 2, 3, 41, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_262 : ∃ p : ℕ, Nat.Prime p ∧ 262 * (262 + 1) < p ∧ p < (262 + 1) ^ 2 :=
  ⟨68909, (lucas_prime 68909 2 [2, 2, 7, 23, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_263 : ∃ p : ℕ, Nat.Prime p ∧ 263 * (263 + 1) < p ∧ p < (263 + 1) ^ 2 :=
  ⟨69439, (lucas_prime 69439 3 [2, 3, 71, 163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_264 : ∃ p : ℕ, Nat.Prime p ∧ 264 * (264 + 1) < p ∧ p < (264 + 1) ^ 2 :=
  ⟨69991, (lucas_prime 69991 3 [2, 3, 5, 2333] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_265 : ∃ p : ℕ, Nat.Prime p ∧ 265 * (265 + 1) < p ∧ p < (265 + 1) ^ 2 :=
  ⟨70501, (lucas_prime 70501 2 [2, 2, 3, 5, 5, 5, 47] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_266 : ∃ p : ℕ, Nat.Prime p ∧ 266 * (266 + 1) < p ∧ p < (266 + 1) ^ 2 :=
  ⟨71023, (lucas_prime 71023 6 [2, 3, 7, 19, 89] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_267 : ∃ p : ℕ, Nat.Prime p ∧ 267 * (267 + 1) < p ∧ p < (267 + 1) ^ 2 :=
  ⟨71563, (lucas_prime 71563 2 [2, 3, 11927] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_268 : ∃ p : ℕ, Nat.Prime p ∧ 268 * (268 + 1) < p ∧ p < (268 + 1) ^ 2 :=
  ⟨72101, (lucas_prime 72101 2 [2, 2, 5, 5, 7, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_269 : ∃ p : ℕ, Nat.Prime p ∧ 269 * (269 + 1) < p ∧ p < (269 + 1) ^ 2 :=
  ⟨72643, (lucas_prime 72643 2 [2, 3, 12107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_270 : ∃ p : ℕ, Nat.Prime p ∧ 270 * (270 + 1) < p ∧ p < (270 + 1) ^ 2 :=
  ⟨73181, (lucas_prime 73181 2 [2, 2, 5, 3659] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_271 : ∃ p : ℕ, Nat.Prime p ∧ 271 * (271 + 1) < p ∧ p < (271 + 1) ^ 2 :=
  ⟨73721, (lucas_prime 73721 6 [2, 2, 2, 5, 19, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_272 : ∃ p : ℕ, Nat.Prime p ∧ 272 * (272 + 1) < p ∧ p < (272 + 1) ^ 2 :=
  ⟨74257, (lucas_prime 74257 5 [2, 2, 2, 2, 3, 7, 13, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_273 : ∃ p : ℕ, Nat.Prime p ∧ 273 * (273 + 1) < p ∧ p < (273 + 1) ^ 2 :=
  ⟨74821, (lucas_prime 74821 6 [2, 2, 3, 5, 29, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_274 : ∃ p : ℕ, Nat.Prime p ∧ 274 * (274 + 1) < p ∧ p < (274 + 1) ^ 2 :=
  ⟨75353, (lucas_prime 75353 3 [2, 2, 2, 9419] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_275 : ∃ p : ℕ, Nat.Prime p ∧ 275 * (275 + 1) < p ∧ p < (275 + 1) ^ 2 :=
  ⟨75913, (lucas_prime 75913 5 [2, 2, 2, 3, 3163] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_276 : ∃ p : ℕ, Nat.Prime p ∧ 276 * (276 + 1) < p ∧ p < (276 + 1) ^ 2 :=
  ⟨76463, (lucas_prime 76463 5 [2, 38231] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_277 : ∃ p : ℕ, Nat.Prime p ∧ 277 * (277 + 1) < p ∧ p < (277 + 1) ^ 2 :=
  ⟨77017, (lucas_prime 77017 7 [2, 2, 2, 3, 3209] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_278 : ∃ p : ℕ, Nat.Prime p ∧ 278 * (278 + 1) < p ∧ p < (278 + 1) ^ 2 :=
  ⟨77563, (lucas_prime 77563 2 [2, 3, 3, 31, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_279 : ∃ p : ℕ, Nat.Prime p ∧ 279 * (279 + 1) < p ∧ p < (279 + 1) ^ 2 :=
  ⟨78121, (lucas_prime 78121 11 [2, 2, 2, 3, 3, 5, 7, 31] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_280 : ∃ p : ℕ, Nat.Prime p ∧ 280 * (280 + 1) < p ∧ p < (280 + 1) ^ 2 :=
  ⟨78691, (lucas_prime 78691 7 [2, 3, 5, 43, 61] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_281 : ∃ p : ℕ, Nat.Prime p ∧ 281 * (281 + 1) < p ∧ p < (281 + 1) ^ 2 :=
  ⟨79259, (lucas_prime 79259 2 [2, 23, 1723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_282 : ∃ p : ℕ, Nat.Prime p ∧ 282 * (282 + 1) < p ∧ p < (282 + 1) ^ 2 :=
  ⟨79811, (lucas_prime 79811 2 [2, 5, 23, 347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_283 : ∃ p : ℕ, Nat.Prime p ∧ 283 * (283 + 1) < p ∧ p < (283 + 1) ^ 2 :=
  ⟨80387, (lucas_prime 80387 2 [2, 40193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_284 : ∃ p : ℕ, Nat.Prime p ∧ 284 * (284 + 1) < p ∧ p < (284 + 1) ^ 2 :=
  ⟨80953, (lucas_prime 80953 7 [2, 2, 2, 3, 3373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_285 : ∃ p : ℕ, Nat.Prime p ∧ 285 * (285 + 1) < p ∧ p < (285 + 1) ^ 2 :=
  ⟨81517, (lucas_prime 81517 2 [2, 2, 3, 6793] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_286 : ∃ p : ℕ, Nat.Prime p ∧ 286 * (286 + 1) < p ∧ p < (286 + 1) ^ 2 :=
  ⟨82129, (lucas_prime 82129 13 [2, 2, 2, 2, 3, 29, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_287 : ∃ p : ℕ, Nat.Prime p ∧ 287 * (287 + 1) < p ∧ p < (287 + 1) ^ 2 :=
  ⟨82657, (lucas_prime 82657 10 [2, 2, 2, 2, 2, 3, 3, 7, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_288 : ∃ p : ℕ, Nat.Prime p ∧ 288 * (288 + 1) < p ∧ p < (288 + 1) ^ 2 :=
  ⟨83233, (lucas_prime 83233 7 [2, 2, 2, 2, 2, 3, 3, 17, 17] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_289 : ∃ p : ℕ, Nat.Prime p ∧ 289 * (289 + 1) < p ∧ p < (289 + 1) ^ 2 :=
  ⟨83813, (lucas_prime 83813 2 [2, 2, 23, 911] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_290 : ∃ p : ℕ, Nat.Prime p ∧ 290 * (290 + 1) < p ∧ p < (290 + 1) ^ 2 :=
  ⟨84391, (lucas_prime 84391 3 [2, 3, 5, 29, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_291 : ∃ p : ℕ, Nat.Prime p ∧ 291 * (291 + 1) < p ∧ p < (291 + 1) ^ 2 :=
  ⟨84977, (lucas_prime 84977 3 [2, 2, 2, 2, 47, 113] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_292 : ∃ p : ℕ, Nat.Prime p ∧ 292 * (292 + 1) < p ∧ p < (292 + 1) ^ 2 :=
  ⟨85571, (lucas_prime 85571 2 [2, 5, 43, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_293 : ∃ p : ℕ, Nat.Prime p ∧ 293 * (293 + 1) < p ∧ p < (293 + 1) ^ 2 :=
  ⟨86143, (lucas_prime 86143 3 [2, 3, 7, 7, 293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_294 : ∃ p : ℕ, Nat.Prime p ∧ 294 * (294 + 1) < p ∧ p < (294 + 1) ^ 2 :=
  ⟨86743, (lucas_prime 86743 3 [2, 3, 3, 61, 79] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_295 : ∃ p : ℕ, Nat.Prime p ∧ 295 * (295 + 1) < p ∧ p < (295 + 1) ^ 2 :=
  ⟨87323, (lucas_prime 87323 2 [2, 43661] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_296 : ∃ p : ℕ, Nat.Prime p ∧ 296 * (296 + 1) < p ∧ p < (296 + 1) ^ 2 :=
  ⟨87917, (lucas_prime 87917 2 [2, 2, 31, 709] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_297 : ∃ p : ℕ, Nat.Prime p ∧ 297 * (297 + 1) < p ∧ p < (297 + 1) ^ 2 :=
  ⟨88513, (lucas_prime 88513 10 [2, 2, 2, 2, 2, 2, 3, 461] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_298 : ∃ p : ℕ, Nat.Prime p ∧ 298 * (298 + 1) < p ∧ p < (298 + 1) ^ 2 :=
  ⟨89107, (lucas_prime 89107 2 [2, 3, 14851] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_299 : ∃ p : ℕ, Nat.Prime p ∧ 299 * (299 + 1) < p ∧ p < (299 + 1) ^ 2 :=
  ⟨89753, (lucas_prime 89753 3 [2, 2, 2, 13, 863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_300 : ∃ p : ℕ, Nat.Prime p ∧ 300 * (300 + 1) < p ∧ p < (300 + 1) ^ 2 :=
  ⟨90313, (lucas_prime 90313 5 [2, 2, 2, 3, 53, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num, by norm_num⟩
private theorem exists_block_212_231 (k : ℕ) (hlo : 212 ≤ k) (hhi : k ≤ 231) :
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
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
    ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2 := by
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
  ∀ k : ℕ, 212 ≤ k → k ≤ 300 → ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → (∃ m : ℕ, 150 ≤ m ∧ k ^ 2 ≤ 2 * m ^ 2 ∧ 2 * m ^ 2 ≤ k * (k + 1)) → ∃ p : ℕ, Nat.Prime p ∧ k * (k + 1) < p ∧ p < (k + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hlo hhi
  exact exists_of_range k hlo hhi

theorem main : H1 → H2 → OMA.R_oeis_a285786_R1_H2_R1.H1 := by
  intro h1 h2 k hm
  have hlo : 212 ≤ k := by rcases hm with ⟨m, hm1, _, hm2⟩; nlinarith
  rcases Nat.lt_or_ge 300 k with h | h
  · exact h2 k h hm
  · exact h1 k hlo h

end OMA.R_oeis_a285786_R1_H2_R1_H1_R1
