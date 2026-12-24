import OMAReductions.R_oeis_a397155_R1_H2_R1
import Mathlib

/-
  Explicit prime witnesses n^3 = 2q + r for odd n with 251 ≤ n ≤ 550 of H1 of oeis-a397155.R1.H2.R1.
  The leftover is the same statement for odd n > 550.
-/

namespace OMA.R_oeis_a397155_R1_H2_R1_H1_R1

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

private theorem exists_251 (hm : 251 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 251 ^ 3 = 2 * q + r :=
  ⟨5, 15813241, (by norm_num), (lucas_prime 15813241 14 [2, 2, 2, 3, 5, 131777] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 131777 3 [2, 2, 2, 2, 2, 2, 29, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_252 (hm : 252 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 252 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_253 (hm : 253 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 253 ^ 3 = 2 * q + r :=
  ⟨7, 16194263, (by norm_num), (lucas_prime 16194263 5 [2, 7, 41, 89, 317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_254 (hm : 254 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 254 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_255 (hm : 255 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 255 ^ 3 = 2 * q + r :=
  ⟨13, 16581349, (by norm_num), (lucas_prime 16581349 6 [2, 2, 3, 3, 3, 3, 3, 7, 2437] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_256 (hm : 256 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 256 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_257 (hm : 257 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 257 ^ 3 = 2 * q + r :=
  ⟨23, 16974547, (by norm_num), (lucas_prime 16974547 2 [2, 3, 31, 263, 347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_258 (hm : 258 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 258 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_259 (hm : 259 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 259 ^ 3 = 2 * q + r :=
  ⟨13, 17373953, (by norm_num), (lucas_prime 17373953 3 [2, 2, 2, 2, 2, 2, 2, 2, 67867] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 67867 2 [2, 3, 11311] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_260 (hm : 260 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 260 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_261 (hm : 261 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 261 ^ 3 = 2 * q + r :=
  ⟨5, 17779571, (by norm_num), (lucas_prime 17779571 2 [2, 5, 1777957] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1777957 2 [2, 2, 3, 229, 647] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_262 (hm : 262 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 262 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_263 (hm : 263 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 263 ^ 3 = 2 * q + r :=
  ⟨3, 18191441, (by norm_num), (lucas_prime 18191441 3 [2, 2, 2, 2, 5, 227393] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 227393 3 [2, 2, 2, 2, 2, 2, 11, 17, 19] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_264 (hm : 264 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 264 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_265 (hm : 265 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 265 ^ 3 = 2 * q + r :=
  ⟨37, 18609551, (by norm_num), (lucas_prime 18609551 11 [2, 5, 5, 19, 19, 1031] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_266 (hm : 266 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 266 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_267 (hm : 267 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 267 ^ 3 = 2 * q + r :=
  ⟨5, 19034153, (by norm_num), (lucas_prime 19034153 3 [2, 2, 2, 17, 173, 809] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_268 (hm : 268 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 268 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_269 (hm : 269 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 269 ^ 3 = 2 * q + r :=
  ⟨71, 19464967, (by norm_num), (lucas_prime 19464967 7 [2, 3, 3, 17, 63611] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 63611 2 [2, 5, 6361] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_270 (hm : 270 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 270 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_271 (hm : 271 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 271 ^ 3 = 2 * q + r :=
  ⟨97, 19902317, (by norm_num), (lucas_prime 19902317 2 [2, 2, 7, 607, 1171] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_272 (hm : 272 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 272 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_273 (hm : 273 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 273 ^ 3 = 2 * q + r :=
  ⟨5, 20346407, (by norm_num), (lucas_prime 20346407 5 [2, 10173203] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 10173203 2 [2, 13, 373, 1049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_274 (hm : 274 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 274 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_275 (hm : 275 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 275 ^ 3 = 2 * q + r :=
  ⟨3, 20796869, (by norm_num), (lucas_prime 20796869 2 [2, 2, 19, 273643] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 273643 3 [2, 3, 59, 773] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_276 (hm : 276 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 276 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_277 (hm : 277 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 277 ^ 3 = 2 * q + r :=
  ⟨7, 21253919, (by norm_num), (lucas_prime 21253919 7 [2, 7, 1518137] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1518137 3 [2, 2, 2, 189767] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 189767 5 [2, 239, 397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_278 (hm : 278 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 278 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_279 (hm : 279 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 279 ^ 3 = 2 * q + r :=
  ⟨5, 21717629, (by norm_num), (lucas_prime 21717629 2 [2, 2, 337, 16111] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_280 (hm : 280 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 280 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_281 (hm : 281 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 281 ^ 3 = 2 * q + r :=
  ⟨17, 22188007, (by norm_num), (lucas_prime 22188007 3 [2, 3, 3, 3, 3, 136963] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 136963 3 [2, 3, 3, 7, 1087] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_282 (hm : 282 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 282 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_283 (hm : 283 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 283 ^ 3 = 2 * q + r :=
  ⟨43, 22665101, (by norm_num), (lucas_prime 22665101 2 [2, 2, 5, 5, 19, 79, 151] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_284 (hm : 284 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 284 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_285 (hm : 285 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 285 ^ 3 = 2 * q + r :=
  ⟨7, 23149111, (by norm_num), (lucas_prime 23149111 3 [2, 3, 5, 771637] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 771637 2 [2, 2, 3, 64303] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 64303 6 [2, 3, 7, 1531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_286 (hm : 286 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 286 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_287 (hm : 287 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 287 ^ 3 = 2 * q + r :=
  ⟨3, 23639897, (by norm_num), (lucas_prime 23639897 5 [2, 2, 2, 7, 422141] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 422141 2 [2, 2, 5, 21107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_288 (hm : 288 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 288 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_289 (hm : 289 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 289 ^ 3 = 2 * q + r :=
  ⟨3, 24137563, (by norm_num), (lucas_prime 24137563 2 [2, 3, 19, 83, 2551] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_290 (hm : 290 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 290 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_291 (hm : 291 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 291 ^ 3 = 2 * q + r :=
  ⟨5, 24642161, (by norm_num), (lucas_prime 24642161 7 [2, 2, 2, 2, 5, 308027] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 308027 2 [2, 233, 661] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_292 (hm : 292 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 292 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_293 (hm : 293 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 293 ^ 3 = 2 * q + r :=
  ⟨29, 25153699, (by norm_num), (lucas_prime 25153699 2 [2, 3, 4192283] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 4192283 2 [2, 571, 3671] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_294 (hm : 294 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 294 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_295 (hm : 295 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 295 ^ 3 = 2 * q + r :=
  ⟨13, 25672349, (by norm_num), (lucas_prime 25672349 2 [2, 2, 13, 73, 6763] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_296 (hm : 296 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 296 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_297 (hm : 297 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 297 ^ 3 = 2 * q + r :=
  ⟨5, 26198063, (by norm_num), (lucas_prime 26198063 5 [2, 11, 1190821] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1190821 17 [2, 2, 3, 5, 89, 223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_298 (hm : 298 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 298 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_299 (hm : 299 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 299 ^ 3 = 2 * q + r :=
  ⟨5, 26730889, (by norm_num), (lucas_prime 26730889 7 [2, 2, 2, 3, 1113787] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1113787 2 [2, 3, 3, 43, 1439] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_300 (hm : 300 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 300 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_301 (hm : 301 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 301 ^ 3 = 2 * q + r :=
  ⟨67, 27270767, (by norm_num), (lucas_prime 27270767 5 [2, 167, 81649] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 81649 11 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 7] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_302 (hm : 302 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 302 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_303 (hm : 303 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 303 ^ 3 = 2 * q + r :=
  ⟨13, 27818101, (by norm_num), (lucas_prime 27818101 6 [2, 2, 3, 3, 3, 5, 5, 10303] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_304 (hm : 304 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 304 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_305 (hm : 305 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 305 ^ 3 = 2 * q + r :=
  ⟨23, 28372579, (by norm_num), (lucas_prime 28372579 2 [2, 3, 13, 363751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 363751 3 [2, 3, 5, 5, 5, 5, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_306 (hm : 306 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 306 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_307 (hm : 307 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 307 ^ 3 = 2 * q + r :=
  ⟨67, 28934309, (by norm_num), (lucas_prime 28934309 2 [2, 2, 13, 59, 9431] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_308 (hm : 308 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 308 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_309 (hm : 309 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 309 ^ 3 = 2 * q + r :=
  ⟨29, 29503571, (by norm_num), (lucas_prime 29503571 2 [2, 5, 571, 5167] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_310 (hm : 310 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 310 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_311 (hm : 311 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 311 ^ 3 = 2 * q + r :=
  ⟨89, 30080053, (by norm_num), (lucas_prime 30080053 2 [2, 2, 3, 3, 3, 67, 4157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_312 (hm : 312 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 312 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_313 (hm : 313 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 313 ^ 3 = 2 * q + r :=
  ⟨19, 30664259, (by norm_num), (lucas_prime 30664259 2 [2, 15332129] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 15332129 6 [2, 2, 2, 2, 2, 7, 68447] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 68447 5 [2, 7, 4889] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_314 (hm : 314 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 314 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_315 (hm : 315 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 315 ^ 3 = 2 * q + r :=
  ⟨17, 31255841, (by norm_num), (lucas_prime 31255841 12 [2, 2, 2, 2, 2, 5, 7, 11, 43, 59] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_316 (hm : 316 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 316 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_317 (hm : 317 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 317 ^ 3 = 2 * q + r :=
  ⟨3, 31855007, (by norm_num), (lucas_prime 31855007 5 [2, 15927503] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 15927503 5 [2, 467, 17053] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_318 (hm : 318 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 318 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_319 (hm : 319 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 319 ^ 3 = 2 * q + r :=
  ⟨13, 32461733, (by norm_num), (lucas_prime 32461733 2 [2, 2, 43, 79, 2389] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_320 (hm : 320 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 320 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_321 (hm : 321 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 321 ^ 3 = 2 * q + r :=
  ⟨5, 33076151, (by norm_num), (lucas_prime 33076151 11 [2, 5, 5, 19, 37, 941] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_322 (hm : 322 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 322 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_323 (hm : 323 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 323 ^ 3 = 2 * q + r :=
  ⟨5, 33698257, (by norm_num), (lucas_prime 33698257 5 [2, 2, 2, 2, 3, 251, 2797] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_324 (hm : 324 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 324 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_325 (hm : 325 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 325 ^ 3 = 2 * q + r :=
  ⟨19, 34328087, (by norm_num), (lucas_prime 34328087 5 [2, 13, 743, 1777] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_326 (hm : 326 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 326 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_327 (hm : 327 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 327 ^ 3 = 2 * q + r :=
  ⟨7, 34965769, (by norm_num), (lucas_prime 34965769 13 [2, 2, 2, 3, 31, 46997] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_328 (hm : 328 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 328 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_329 (hm : 329 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 329 ^ 3 = 2 * q + r :=
  ⟨29, 35611231, (by norm_num), (lucas_prime 35611231 3 [2, 3, 5, 53, 22397] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_330 (hm : 330 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 330 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_331 (hm : 331 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 331 ^ 3 = 2 * q + r :=
  ⟨7, 36264677, (by norm_num), (lucas_prime 36264677 2 [2, 2, 7, 811, 1597] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_332 (hm : 332 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 332 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_333 (hm : 333 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 333 ^ 3 = 2 * q + r :=
  ⟨29, 36925979, (by norm_num), (lucas_prime 36925979 2 [2, 67, 239, 1153] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_334 (hm : 334 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 334 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_335 (hm : 335 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 335 ^ 3 = 2 * q + r :=
  ⟨11, 37595353, (by norm_num), (lucas_prime 37595353 5 [2, 2, 2, 3, 71, 22063] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_336 (hm : 336 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 336 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_337 (hm : 337 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 337 ^ 3 = 2 * q + r :=
  ⟨7, 38272739, (by norm_num), (lucas_prime 38272739 2 [2, 7, 101, 27067] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_338 (hm : 338 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 338 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_339 (hm : 339 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 339 ^ 3 = 2 * q + r :=
  ⟨13, 38958193, (by norm_num), (lucas_prime 38958193 5 [2, 2, 2, 2, 3, 3, 3, 7, 13, 991] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_340 (hm : 340 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 340 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_341 (hm : 341 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 341 ^ 3 = 2 * q + r :=
  ⟨89, 39651643, (by norm_num), (lucas_prime 39651643 2 [2, 3, 3, 29, 37, 2053] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_342 (hm : 342 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 342 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_343 (hm : 343 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 343 ^ 3 = 2 * q + r :=
  ⟨3, 40353601, (by norm_num), (lucas_prime 40353601 13 [2, 2, 2, 2, 2, 2, 3, 5, 5, 7, 1201] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_344 (hm : 344 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 344 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_345 (hm : 345 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 345 ^ 3 = 2 * q + r :=
  ⟨7, 41063611, (by norm_num), (lucas_prime 41063611 3 [2, 3, 5, 7, 195541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 195541 2 [2, 2, 3, 5, 3259] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_346 (hm : 346 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 346 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_347 (hm : 347 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 347 ^ 3 = 2 * q + r :=
  ⟨5, 41781913, (by norm_num), (lucas_prime 41781913 5 [2, 2, 2, 3, 19, 59, 1553] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_348 (hm : 348 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 348 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_349 (hm : 349 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 349 ^ 3 = 2 * q + r :=
  ⟨19, 42508511, (by norm_num), (lucas_prime 42508511 11 [2, 5, 11, 11, 19, 43, 43] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_350 (hm : 350 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 350 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_351 (hm : 351 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 351 ^ 3 = 2 * q + r :=
  ⟨7, 43243537, (by norm_num), (lucas_prime 43243537 5 [2, 2, 2, 2, 3, 7, 179, 719] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_352 (hm : 352 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 352 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_353 (hm : 353 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 353 ^ 3 = 2 * q + r :=
  ⟨23, 43986931, (by norm_num), (lucas_prime 43986931 2 [2, 3, 5, 13, 112787] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 112787 2 [2, 56393] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 56393 3 [2, 2, 2, 7, 19, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_354 (hm : 354 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 354 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_355 (hm : 355 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 355 ^ 3 = 2 * q + r :=
  ⟨7, 44738861, (by norm_num), (lucas_prime 44738861 2 [2, 2, 5, 2236943] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 2236943 5 [2, 107, 10453] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_356 (hm : 356 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 356 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_357 (hm : 357 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 357 ^ 3 = 2 * q + r :=
  ⟨23, 45499247, (by norm_num), (lucas_prime 45499247 5 [2, 13, 43, 40697] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_358 (hm : 358 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 358 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_359 (hm : 359 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 359 ^ 3 = 2 * q + r :=
  ⟨3, 46268273, (by norm_num), (lucas_prime 46268273 3 [2, 2, 2, 2, 23, 59, 2131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_360 (hm : 360 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 360 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_361 (hm : 361 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 361 ^ 3 = 2 * q + r :=
  ⟨157, 47045567, (by norm_num), (lucas_prime 47045567 5 [2, 347, 67789] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 67789 6 [2, 2, 3, 3, 7, 269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_362 (hm : 362 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 362 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_363 (hm : 363 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 363 ^ 3 = 2 * q + r :=
  ⟨13, 47832121, (by norm_num), (lucas_prime 47832121 11 [2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 19, 37] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_364 (hm : 364 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 364 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_365 (hm : 365 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 365 ^ 3 = 2 * q + r :=
  ⟨17, 48627091, (by norm_num), (lucas_prime 48627091 7 [2, 3, 3, 5, 540301] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 540301 2 [2, 2, 3, 5, 5, 1801] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_366 (hm : 366 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 366 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_367 (hm : 367 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 367 ^ 3 = 2 * q + r :=
  ⟨61, 49430741, (by norm_num), (lucas_prime 49430741 2 [2, 2, 5, 31, 61, 1307] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_368 (hm : 368 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 368 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_369 (hm : 369 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 369 ^ 3 = 2 * q + r :=
  ⟨13, 50243383, (by norm_num), (lucas_prime 50243383 5 [2, 3, 3, 3, 7, 61, 2179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_370 (hm : 370 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 370 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_371 (hm : 371 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 371 ^ 3 = 2 * q + r :=
  ⟨11, 51064789, (by norm_num), (lucas_prime 51064789 2 [2, 2, 3, 4255399] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 4255399 3 [2, 3, 3, 7, 33773] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_372 (hm : 372 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 372 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_373 (hm : 373 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 373 ^ 3 = 2 * q + r :=
  ⟨79, 51894959, (by norm_num), (lucas_prime 51894959 7 [2, 25947479] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 25947479 17 [2, 47, 276037] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 276037 5 [2, 2, 3, 23003] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_374 (hm : 374 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 374 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_375 (hm : 375 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 375 ^ 3 = 2 * q + r :=
  ⟨47, 52734281, (by norm_num), (lucas_prime 52734281 3 [2, 2, 2, 5, 89, 14813] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_376 (hm : 376 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 376 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_377 (hm : 377 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 377 ^ 3 = 2 * q + r :=
  ⟨23, 53582587, (by norm_num), (lucas_prime 53582587 2 [2, 3, 37, 241363] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 241363 2 [2, 3, 3, 11, 23, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_378 (hm : 378 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 378 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_379 (hm : 379 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 379 ^ 3 = 2 * q + r :=
  ⟨73, 54439793, (by norm_num), (lucas_prime 54439793 3 [2, 2, 2, 2, 11, 309317] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 309317 2 [2, 2, 7, 11047] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_380 (hm : 380 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 380 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_381 (hm : 381 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 381 ^ 3 = 2 * q + r :=
  ⟨5, 55306331, (by norm_num), (lucas_prime 55306331 2 [2, 5, 1171, 4723] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_382 (hm : 382 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 382 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_383 (hm : 383 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 383 ^ 3 = 2 * q + r :=
  ⟨107, 56181673, (by norm_num), (lucas_prime 56181673 10 [2, 2, 2, 3, 3, 31, 25171] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_384 (hm : 384 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 384 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_385 (hm : 385 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 385 ^ 3 = 2 * q + r :=
  ⟨3, 57066619, (by norm_num), (lucas_prime 57066619 2 [2, 3, 7, 1358729] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1358729 3 [2, 2, 2, 7, 19, 1277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_386 (hm : 386 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 386 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_387 (hm : 387 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 387 ^ 3 = 2 * q + r :=
  ⟨17, 57960569, (by norm_num), (lucas_prime 57960569 3 [2, 2, 2, 7245071] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 7245071 11 [2, 5, 7, 29, 43, 83] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_388 (hm : 388 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 388 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_389 (hm : 389 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 389 ^ 3 = 2 * q + r :=
  ⟨3, 58863863, (by norm_num), (lucas_prime 58863863 5 [2, 19, 1549049] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1549049 3 [2, 2, 2, 227, 853] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_390 (hm : 390 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 390 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_391 (hm : 391 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 391 ^ 3 = 2 * q + r :=
  ⟨37, 59776397, (by norm_num), (lucas_prime 59776397 2 [2, 2, 14944099] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 14944099 2 [2, 3, 13, 283, 677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_392 (hm : 392 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 392 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_393 (hm : 393 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 393 ^ 3 = 2 * q + r :=
  ⟨5, 60698447, (by norm_num), (lucas_prime 60698447 5 [2, 30349223] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 30349223 5 [2, 15174611] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 15174611 2 [2, 5, 11, 11, 12541] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_394 (hm : 394 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 394 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_395 (hm : 395 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 395 ^ 3 = 2 * q + r :=
  ⟨11, 61629853, (by norm_num), (lucas_prime 61629853 2 [2, 2, 3, 1129, 4549] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_396 (hm : 396 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 396 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_397 (hm : 397 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 397 ^ 3 = 2 * q + r :=
  ⟨13, 62570747, (by norm_num), (lucas_prime 62570747 2 [2, 7, 7, 7, 197, 463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_398 (hm : 398 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 398 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_399 (hm : 399 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 399 ^ 3 = 2 * q + r :=
  ⟨31, 63521137, (by norm_num), (lucas_prime 63521137 15 [2, 2, 2, 2, 3, 3, 7, 29, 41, 53] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_400 (hm : 400 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 400 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_401 (hm : 401 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 401 ^ 3 = 2 * q + r :=
  ⟨5, 64481191, (by norm_num), (lucas_prime 64481191 6 [2, 3, 5, 23, 113, 827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_402 (hm : 402 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 402 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_403 (hm : 403 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 403 ^ 3 = 2 * q + r :=
  ⟨3, 65450821, (by norm_num), (lucas_prime 65450821 2 [2, 2, 3, 5, 19, 57413] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 57413 2 [2, 2, 31, 463] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_404 (hm : 404 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 404 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_405 (hm : 405 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 405 ^ 3 = 2 * q + r :=
  ⟨11, 66430103, (by norm_num), (lucas_prime 66430103 5 [2, 33215051] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 33215051 6 [2, 5, 5, 11, 131, 461] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_406 (hm : 406 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 406 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_407 (hm : 407 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 407 ^ 3 = 2 * q + r :=
  ⟨3, 67419137, (by norm_num), (lucas_prime 67419137 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 65839] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 65839 3 [2, 3, 10973] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_408 (hm : 408 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 408 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_409 (hm : 409 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 409 ^ 3 = 2 * q + r :=
  ⟨19, 68417891, (by norm_num), (lucas_prime 68417891 2 [2, 5, 499, 13711] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_410 (hm : 410 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 410 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_411 (hm : 411 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 411 ^ 3 = 2 * q + r :=
  ⟨79, 69426373, (by norm_num), (lucas_prime 69426373 2 [2, 2, 3, 347, 16673] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_412 (hm : 412 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 412 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_413 (hm : 413 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 413 ^ 3 = 2 * q + r :=
  ⟨47, 70444903, (by norm_num), (lucas_prime 70444903 3 [2, 3, 11, 1067347] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1067347 7 [2, 3, 3, 7, 43, 197] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_414 (hm : 414 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 414 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_415 (hm : 415 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 415 ^ 3 = 2 * q + r :=
  ⟨37, 71473301, (by norm_num), (lucas_prime 71473301 2 [2, 2, 5, 5, 269, 2657] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_416 (hm : 416 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 416 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_417 (hm : 417 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 417 ^ 3 = 2 * q + r :=
  ⟨17, 72511679, (by norm_num), (lucas_prime 72511679 7 [2, 36255839] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 36255839 7 [2, 19, 61, 15641] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_418 (hm : 418 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 418 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_419 (hm : 419 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 419 ^ 3 = 2 * q + r :=
  ⟨71, 73559917, (by norm_num), (lucas_prime 73559917 2 [2, 2, 3, 3, 101, 20231] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_420 (hm : 420 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 420 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_421 (hm : 421 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 421 ^ 3 = 2 * q + r :=
  ⟨139, 74618183, (by norm_num), (lucas_prime 74618183 5 [2, 37309091] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 37309091 2 [2, 5, 7, 7, 13, 5857] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_422 (hm : 422 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 422 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_423 (hm : 423 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 423 ^ 3 = 2 * q + r :=
  ⟨5, 75686957, (by norm_num), (lucas_prime 75686957 2 [2, 2, 19, 995881] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 995881 7 [2, 2, 2, 3, 5, 43, 193] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_424 (hm : 424 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 424 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_425 (hm : 425 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 425 ^ 3 = 2 * q + r :=
  ⟨41, 76765543, (by norm_num), (lucas_prime 76765543 3 [2, 3, 7, 1827751] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1827751 3 [2, 3, 5, 5, 5, 2437] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_426 (hm : 426 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 426 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_427 (hm : 427 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 427 ^ 3 = 2 * q + r :=
  ⟨3, 77854477, (by norm_num), (lucas_prime 77854477 5 [2, 2, 3, 7, 19, 48781] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_428 (hm : 428 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 428 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_429 (hm : 429 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 429 ^ 3 = 2 * q + r :=
  ⟨5, 78953579, (by norm_num), (lucas_prime 78953579 2 [2, 11, 1297, 2767] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_430 (hm : 430 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 430 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_431 (hm : 431 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 431 ^ 3 = 2 * q + r :=
  ⟨5, 80062981, (by norm_num), (lucas_prime 80062981 6 [2, 2, 3, 5, 229, 5827] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_432 (hm : 432 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 432 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_433 (hm : 433 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 433 ^ 3 = 2 * q + r :=
  ⟨7, 81182723, (by norm_num), (lucas_prime 81182723 2 [2, 811, 50051] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 50051 2 [2, 5, 5, 7, 11, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_434 (hm : 434 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 434 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_435 (hm : 435 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 435 ^ 3 = 2 * q + r :=
  ⟨13, 82312849, (by norm_num), (lucas_prime 82312849 7 [2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 7057] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_436 (hm : 436 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 436 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_437 (hm : 437 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 437 ^ 3 = 2 * q + r :=
  ⟨5, 83453443, (by norm_num), (lucas_prime 83453443 3 [2, 3, 17, 818171] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 818171 2 [2, 5, 81817] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 81817 5 [2, 2, 2, 3, 7, 487] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_438 (hm : 438 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 438 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_439 (hm : 439 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 439 ^ 3 = 2 * q + r :=
  ⟨13, 84604493, (by norm_num), (lucas_prime 84604493 2 [2, 2, 7, 19, 109, 1459] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_440 (hm : 440 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 440 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_441 (hm : 441 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 441 ^ 3 = 2 * q + r :=
  ⟨67, 85765987, (by norm_num), (lucas_prime 85765987 3 [2, 3, 3, 3, 17, 93427] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 93427 2 [2, 3, 23, 677] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_442 (hm : 442 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 442 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_443 (hm : 443 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 443 ^ 3 = 2 * q + r :=
  ⟨3, 86938301, (by norm_num), (lucas_prime 86938301 10 [2, 2, 5, 5, 19, 45757] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_444 (hm : 444 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 444 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_445 (hm : 445 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 445 ^ 3 = 2 * q + r :=
  ⟨31, 88121063, (by norm_num), (lucas_prime 88121063 5 [2, 44060531] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 44060531 6 [2, 5, 163, 27031] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_446 (hm : 446 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 446 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_447 (hm : 447 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 447 ^ 3 = 2 * q + r :=
  ⟨7, 89314609, (by norm_num), (lucas_prime 89314609 7 [2, 2, 2, 2, 3, 1860721] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1860721 13 [2, 2, 2, 2, 3, 5, 7753] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_448 (hm : 448 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 448 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_449 (hm : 449 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 449 ^ 3 = 2 * q + r :=
  ⟨89, 90518671, (by norm_num), (lucas_prime 90518671 11 [2, 3, 3, 5, 11, 91433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 91433 3 [2, 2, 2, 11, 1039] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_450 (hm : 450 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 450 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_451 (hm : 451 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 451 ^ 3 = 2 * q + r :=
  ⟨127, 91733597, (by norm_num), (lucas_prime 91733597 2 [2, 2, 19, 173, 6977] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_452 (hm : 452 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 452 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_453 (hm : 453 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 453 ^ 3 = 2 * q + r :=
  ⟨19, 92959639, (by norm_num), (lucas_prime 92959639 3 [2, 3, 17, 31, 29399] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_454 (hm : 454 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 454 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_455 (hm : 455 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 455 ^ 3 = 2 * q + r :=
  ⟨3, 94196369, (by norm_num), (lucas_prime 94196369 3 [2, 2, 2, 2, 7, 83, 10133] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_456 (hm : 456 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 456 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_457 (hm : 457 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 457 ^ 3 = 2 * q + r :=
  ⟨3, 95443987, (by norm_num), (lucas_prime 95443987 2 [2, 3, 11, 373, 3877] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_458 (hm : 458 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 458 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_459 (hm : 459 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 459 ^ 3 = 2 * q + r :=
  ⟨31, 96702517, (by norm_num), (lucas_prime 96702517 2 [2, 2, 3, 3, 31, 73, 1187] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_460 (hm : 460 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 460 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_461 (hm : 461 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 461 ^ 3 = 2 * q + r :=
  ⟨11, 97972159, (by norm_num), (lucas_prime 97972159 3 [2, 3, 47, 103, 3373] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_462 (hm : 462 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 462 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_463 (hm : 463 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 463 ^ 3 = 2 * q + r :=
  ⟨37, 99252773, (by norm_num), (lucas_prime 99252773 2 [2, 2, 43, 107, 5393] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_464 (hm : 464 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 464 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_465 (hm : 465 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 465 ^ 3 = 2 * q + r :=
  ⟨7, 100544611, (by norm_num), (lucas_prime 100544611 2 [2, 3, 5, 281, 11927] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_466 (hm : 466 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 466 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_467 (hm : 467 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 467 ^ 3 = 2 * q + r :=
  ⟨53, 101847457, (by norm_num), (lucas_prime 101847457 10 [2, 2, 2, 2, 2, 3, 3, 3, 3, 39293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_468 (hm : 468 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 468 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_469 (hm : 469 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 469 ^ 3 = 2 * q + r :=
  ⟨43, 103161623, (by norm_num), (lucas_prime 103161623 5 [2, 51580811] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 51580811 2 [2, 5, 5158081] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 5158081 7 [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 199] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_470 (hm : 470 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 470 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_471 (hm : 471 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 471 ^ 3 = 2 * q + r :=
  ⟨17, 104487077, (by norm_num), (lucas_prime 104487077 2 [2, 2, 43, 613, 991] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_472 (hm : 472 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 472 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_473 (hm : 473 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 473 ^ 3 = 2 * q + r :=
  ⟨5, 105823807, (by norm_num), (lucas_prime 105823807 5 [2, 3, 11, 19, 84389] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 84389 2 [2, 2, 17, 17, 73] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_474 (hm : 474 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 474 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_475 (hm : 475 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 475 ^ 3 = 2 * q + r :=
  ⟨7, 107171861, (by norm_num), (lucas_prime 107171861 2 [2, 2, 5, 67, 79979] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 79979 2 [2, 39989] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_476 (hm : 476 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 476 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_477 (hm : 477 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 477 ^ 3 = 2 * q + r :=
  ⟨13, 108531307, (by norm_num), (lucas_prime 108531307 3 [2, 3, 3, 3, 13, 19, 79, 103] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_478 (hm : 478 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 478 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_479 (hm : 479 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 479 ^ 3 = 2 * q + r :=
  ⟨11, 109902217, (by norm_num), (lucas_prime 109902217 5 [2, 2, 2, 3, 4579259] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 4579259 2 [2, 31, 73859] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 73859 2 [2, 36929] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_480 (hm : 480 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 480 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_481 (hm : 481 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 481 ^ 3 = 2 * q + r :=
  ⟨7, 111284627, (by norm_num), (lucas_prime 111284627 2 [2, 23, 47, 51473] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 51473 3 [2, 2, 2, 2, 3217] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_482 (hm : 482 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 482 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_483 (hm : 483 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 483 ^ 3 = 2 * q + r :=
  ⟨13, 112678561, (by norm_num), (lucas_prime 112678561 11 [2, 2, 2, 2, 2, 3, 3, 3, 5, 26083] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_484 (hm : 484 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 484 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_485 (hm : 485 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 485 ^ 3 = 2 * q + r :=
  ⟨29, 114084067, (by norm_num), (lucas_prime 114084067 5 [2, 3, 2543, 7477] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_486 (hm : 486 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 486 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_487 (hm : 487 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 487 ^ 3 = 2 * q + r :=
  ⟨97, 115501109, (by norm_num), (lucas_prime 115501109 2 [2, 2, 151, 191227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 191227 2 [2, 3, 7, 29, 157] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_488 (hm : 488 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 488 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_489 (hm : 489 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 489 ^ 3 = 2 * q + r :=
  ⟨29, 116930111, (by norm_num), (lucas_prime 116930111 17 [2, 5, 11, 1063001] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1063001 3 [2, 2, 2, 5, 5, 5, 1063] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_490 (hm : 490 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 490 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_491 (hm : 491 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 491 ^ 3 = 2 * q + r :=
  ⟨5, 118370761, (by norm_num), (lucas_prime 118370761 7 [2, 2, 2, 3, 5, 19, 193, 269] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_492 (hm : 492 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 492 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_493 (hm : 493 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 493 ^ 3 = 2 * q + r :=
  ⟨67, 119823023, (by norm_num), (lucas_prime 119823023 10 [2, 11, 47, 115883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 115883 2 [2, 13, 4457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_494 (hm : 494 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 494 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_495 (hm : 495 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 495 ^ 3 = 2 * q + r :=
  ⟨23, 121287329, (by norm_num), (lucas_prime 121287329 3 [2, 2, 2, 2, 2, 3790229] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 3790229 2 [2, 2, 13, 72889] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 72889 7 [2, 2, 2, 3, 3037] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_496 (hm : 496 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 496 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_497 (hm : 497 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 497 ^ 3 = 2 * q + r :=
  ⟨5, 122763463, (by norm_num), (lucas_prime 122763463 3 [2, 3, 20460577] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 20460577 5 [2, 2, 2, 2, 2, 3, 213131] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 213131 2 [2, 5, 21313] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_498 (hm : 498 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 498 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_499 (hm : 499 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 499 ^ 3 = 2 * q + r :=
  ⟨3, 124251493, (by norm_num), (lucas_prime 124251493 2 [2, 2, 3, 10354291] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 10354291 2 [2, 3, 5, 345143] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 345143 5 [2, 7, 89, 277] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_500 (hm : 500 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 500 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_501 (hm : 501 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 501 ^ 3 = 2 * q + r :=
  ⟨7, 125751487, (by norm_num), (lucas_prime 125751487 5 [2, 3, 7, 2994083] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 2994083 2 [2, 7, 13, 16451] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_502 (hm : 502 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 502 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_503 (hm : 503 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 503 ^ 3 = 2 * q + r :=
  ⟨5, 127263517, (by norm_num), (lucas_prime 127263517 2 [2, 2, 3, 10605293] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 10605293 2 [2, 2, 103, 25741] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_504 (hm : 504 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 504 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_505 (hm : 505 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 505 ^ 3 = 2 * q + r :=
  ⟨13, 128787599, (by norm_num), (lucas_prime 128787599 13 [2, 151, 251, 1699] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_506 (hm : 506 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 506 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_507 (hm : 507 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 507 ^ 3 = 2 * q + r :=
  ⟨5, 130323833, (by norm_num), (lucas_prime 130323833 3 [2, 2, 2, 239, 68161] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 68161 13 [2, 2, 2, 2, 2, 2, 3, 5, 71] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_508 (hm : 508 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 508 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_509 (hm : 509 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 509 ^ 3 = 2 * q + r :=
  ⟨23, 131872183, (by norm_num), (lucas_prime 131872183 3 [2, 3, 13, 1690669] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 1690669 10 [2, 2, 3, 3, 7, 6709] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_510 (hm : 510 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 510 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_511 (hm : 511 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 511 ^ 3 = 2 * q + r :=
  ⟨37, 133432757, (by norm_num), (lucas_prime 133432757 2 [2, 2, 33358189] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 33358189 2 [2, 2, 3, 23, 120863] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 120863 5 [2, 7, 89, 97] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_512 (hm : 512 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 512 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_513 (hm : 513 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 513 ^ 3 = 2 * q + r :=
  ⟨7, 135005683, (by norm_num), (lucas_prime 135005683 2 [2, 3, 7, 7, 31, 14813] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_514 (hm : 514 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 514 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_515 (hm : 515 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 515 ^ 3 = 2 * q + r :=
  ⟨41, 136590793, (by norm_num), (lucas_prime 136590793 5 [2, 2, 2, 3, 13, 89, 4919] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_516 (hm : 516 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 516 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_517 (hm : 517 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 517 ^ 3 = 2 * q + r :=
  ⟨67, 138188279, (by norm_num), (lucas_prime 138188279 11 [2, 23, 53, 56681] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 56681 3 [2, 2, 2, 5, 13, 109] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_518 (hm : 518 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 518 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_519 (hm : 519 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 519 ^ 3 = 2 * q + r :=
  ⟨5, 139798349, (by norm_num), (lucas_prime 139798349 2 [2, 2, 1627, 21481] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_520 (hm : 520 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 520 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_521 (hm : 521 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 521 ^ 3 = 2 * q + r :=
  ⟨107, 141420547, (by norm_num), (lucas_prime 141420547 2 [2, 3, 3, 3, 83, 139, 227] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_522 (hm : 522 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 522 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_523 (hm : 523 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 523 ^ 3 = 2 * q + r :=
  ⟨37, 143055593, (by norm_num), (lucas_prime 143055593 3 [2, 2, 2, 47, 101, 3767] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_524 (hm : 524 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 524 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_525 (hm : 525 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 525 ^ 3 = 2 * q + r :=
  ⟨11, 144703103, (by norm_num), (lucas_prime 144703103 5 [2, 31, 61, 38261] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_526 (hm : 526 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 526 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_527 (hm : 527 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 527 ^ 3 = 2 * q + r :=
  ⟨3, 146363177, (by norm_num), (lucas_prime 146363177 3 [2, 2, 2, 421, 43457] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_528 (hm : 528 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 528 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_529 (hm : 529 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 529 ^ 3 = 2 * q + r :=
  ⟨13, 148035863, (by norm_num), (lucas_prime 148035863 5 [2, 13, 263, 21649] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_530 (hm : 530 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 530 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_531 (hm : 531 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 531 ^ 3 = 2 * q + r :=
  ⟨5, 149721281, (by norm_num), (lucas_prime 149721281 3 [2, 2, 2, 2, 2, 2, 5, 467879] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 467879 11 [2, 233939] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 233939 2 [2, 116969] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 116969 3 [2, 2, 2, 14621] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_532 (hm : 532 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 532 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_533 (hm : 533 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 533 ^ 3 = 2 * q + r :=
  ⟨3, 151419431, (by norm_num), (lucas_prime 151419431 7 [2, 5, 47, 322169] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 322169 3 [2, 2, 2, 7, 11, 523] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_534 (hm : 534 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 534 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_535 (hm : 535 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 535 ^ 3 = 2 * q + r :=
  ⟨13, 153130349, (by norm_num), (lucas_prime 153130349 2 [2, 2, 7, 19, 73, 3943] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_536 (hm : 536 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 536 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_537 (hm : 537 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 537 ^ 3 = 2 * q + r :=
  ⟨61, 154854031, (by norm_num), (lucas_prime 154854031 3 [2, 3, 5, 173, 29837] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_538 (hm : 538 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 538 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_539 (hm : 539 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 539 ^ 3 = 2 * q + r :=
  ⟨5, 156590809, (by norm_num), (lucas_prime 156590809 13 [2, 2, 2, 3, 11, 17, 23, 37, 41] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_540 (hm : 540 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 540 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_541 (hm : 541 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 541 ^ 3 = 2 * q + r :=
  ⟨7, 158340407, (by norm_num), (lucas_prime 158340407 5 [2, 7, 29, 390001] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 390001 7 [2, 2, 2, 2, 3, 5, 5, 5, 5, 13] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_542 (hm : 542 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 542 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_543 (hm : 543 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 543 ^ 3 = 2 * q + r :=
  ⟨13, 160102981, (by norm_num), (lucas_prime 160102981 6 [2, 2, 3, 3, 3, 3, 3, 3, 5, 79, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_544 (hm : 544 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 544 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_545 (hm : 545 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 545 ^ 3 = 2 * q + r :=
  ⟨11, 161878603, (by norm_num), (lucas_prime 161878603 5 [2, 3, 113, 238759] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(lucas_prime 238759 6 [2, 3, 13, 3061] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_546 (hm : 546 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 546 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_547 (hm : 547 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 547 ^ 3 = 2 * q + r :=
  ⟨31, 163667261, (by norm_num), (lucas_prime 163667261 2 [2, 2, 5, 1637, 4999] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_548 (hm : 548 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 548 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_549 (hm : 549 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 549 ^ 3 = 2 * q + r :=
  ⟨43, 165469063, (by norm_num), (lucas_prime 165469063 11 [2, 3, 11, 19, 127, 1039] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide)), by norm_num⟩
private theorem exists_550 (hm : 550 % 2 = 1) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 550 ^ 3 = 2 * q + r :=
  by omega
private theorem exists_block_251_270 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 270) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_251 hm
  · exact exists_252 hm
  · exact exists_253 hm
  · exact exists_254 hm
  · exact exists_255 hm
  · exact exists_256 hm
  · exact exists_257 hm
  · exact exists_258 hm
  · exact exists_259 hm
  · exact exists_260 hm
  · exact exists_261 hm
  · exact exists_262 hm
  · exact exists_263 hm
  · exact exists_264 hm
  · exact exists_265 hm
  · exact exists_266 hm
  · exact exists_267 hm
  · exact exists_268 hm
  · exact exists_269 hm
  · exact exists_270 hm
private theorem exists_block_271_290 (n : ℕ) (hlo : 271 ≤ n) (hhi : n ≤ 290) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_271 hm
  · exact exists_272 hm
  · exact exists_273 hm
  · exact exists_274 hm
  · exact exists_275 hm
  · exact exists_276 hm
  · exact exists_277 hm
  · exact exists_278 hm
  · exact exists_279 hm
  · exact exists_280 hm
  · exact exists_281 hm
  · exact exists_282 hm
  · exact exists_283 hm
  · exact exists_284 hm
  · exact exists_285 hm
  · exact exists_286 hm
  · exact exists_287 hm
  · exact exists_288 hm
  · exact exists_289 hm
  · exact exists_290 hm
private theorem exists_block_291_310 (n : ℕ) (hlo : 291 ≤ n) (hhi : n ≤ 310) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_291 hm
  · exact exists_292 hm
  · exact exists_293 hm
  · exact exists_294 hm
  · exact exists_295 hm
  · exact exists_296 hm
  · exact exists_297 hm
  · exact exists_298 hm
  · exact exists_299 hm
  · exact exists_300 hm
  · exact exists_301 hm
  · exact exists_302 hm
  · exact exists_303 hm
  · exact exists_304 hm
  · exact exists_305 hm
  · exact exists_306 hm
  · exact exists_307 hm
  · exact exists_308 hm
  · exact exists_309 hm
  · exact exists_310 hm
private theorem exists_block_311_330 (n : ℕ) (hlo : 311 ≤ n) (hhi : n ≤ 330) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_311 hm
  · exact exists_312 hm
  · exact exists_313 hm
  · exact exists_314 hm
  · exact exists_315 hm
  · exact exists_316 hm
  · exact exists_317 hm
  · exact exists_318 hm
  · exact exists_319 hm
  · exact exists_320 hm
  · exact exists_321 hm
  · exact exists_322 hm
  · exact exists_323 hm
  · exact exists_324 hm
  · exact exists_325 hm
  · exact exists_326 hm
  · exact exists_327 hm
  · exact exists_328 hm
  · exact exists_329 hm
  · exact exists_330 hm
private theorem exists_block_331_350 (n : ℕ) (hlo : 331 ≤ n) (hhi : n ≤ 350) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_331 hm
  · exact exists_332 hm
  · exact exists_333 hm
  · exact exists_334 hm
  · exact exists_335 hm
  · exact exists_336 hm
  · exact exists_337 hm
  · exact exists_338 hm
  · exact exists_339 hm
  · exact exists_340 hm
  · exact exists_341 hm
  · exact exists_342 hm
  · exact exists_343 hm
  · exact exists_344 hm
  · exact exists_345 hm
  · exact exists_346 hm
  · exact exists_347 hm
  · exact exists_348 hm
  · exact exists_349 hm
  · exact exists_350 hm
private theorem exists_block_351_370 (n : ℕ) (hlo : 351 ≤ n) (hhi : n ≤ 370) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_351 hm
  · exact exists_352 hm
  · exact exists_353 hm
  · exact exists_354 hm
  · exact exists_355 hm
  · exact exists_356 hm
  · exact exists_357 hm
  · exact exists_358 hm
  · exact exists_359 hm
  · exact exists_360 hm
  · exact exists_361 hm
  · exact exists_362 hm
  · exact exists_363 hm
  · exact exists_364 hm
  · exact exists_365 hm
  · exact exists_366 hm
  · exact exists_367 hm
  · exact exists_368 hm
  · exact exists_369 hm
  · exact exists_370 hm
private theorem exists_block_371_390 (n : ℕ) (hlo : 371 ≤ n) (hhi : n ≤ 390) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_371 hm
  · exact exists_372 hm
  · exact exists_373 hm
  · exact exists_374 hm
  · exact exists_375 hm
  · exact exists_376 hm
  · exact exists_377 hm
  · exact exists_378 hm
  · exact exists_379 hm
  · exact exists_380 hm
  · exact exists_381 hm
  · exact exists_382 hm
  · exact exists_383 hm
  · exact exists_384 hm
  · exact exists_385 hm
  · exact exists_386 hm
  · exact exists_387 hm
  · exact exists_388 hm
  · exact exists_389 hm
  · exact exists_390 hm
private theorem exists_block_391_410 (n : ℕ) (hlo : 391 ≤ n) (hhi : n ≤ 410) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_391 hm
  · exact exists_392 hm
  · exact exists_393 hm
  · exact exists_394 hm
  · exact exists_395 hm
  · exact exists_396 hm
  · exact exists_397 hm
  · exact exists_398 hm
  · exact exists_399 hm
  · exact exists_400 hm
  · exact exists_401 hm
  · exact exists_402 hm
  · exact exists_403 hm
  · exact exists_404 hm
  · exact exists_405 hm
  · exact exists_406 hm
  · exact exists_407 hm
  · exact exists_408 hm
  · exact exists_409 hm
  · exact exists_410 hm
private theorem exists_block_411_430 (n : ℕ) (hlo : 411 ≤ n) (hhi : n ≤ 430) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_411 hm
  · exact exists_412 hm
  · exact exists_413 hm
  · exact exists_414 hm
  · exact exists_415 hm
  · exact exists_416 hm
  · exact exists_417 hm
  · exact exists_418 hm
  · exact exists_419 hm
  · exact exists_420 hm
  · exact exists_421 hm
  · exact exists_422 hm
  · exact exists_423 hm
  · exact exists_424 hm
  · exact exists_425 hm
  · exact exists_426 hm
  · exact exists_427 hm
  · exact exists_428 hm
  · exact exists_429 hm
  · exact exists_430 hm
private theorem exists_block_431_450 (n : ℕ) (hlo : 431 ≤ n) (hhi : n ≤ 450) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_431 hm
  · exact exists_432 hm
  · exact exists_433 hm
  · exact exists_434 hm
  · exact exists_435 hm
  · exact exists_436 hm
  · exact exists_437 hm
  · exact exists_438 hm
  · exact exists_439 hm
  · exact exists_440 hm
  · exact exists_441 hm
  · exact exists_442 hm
  · exact exists_443 hm
  · exact exists_444 hm
  · exact exists_445 hm
  · exact exists_446 hm
  · exact exists_447 hm
  · exact exists_448 hm
  · exact exists_449 hm
  · exact exists_450 hm
private theorem exists_block_451_470 (n : ℕ) (hlo : 451 ≤ n) (hhi : n ≤ 470) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_451 hm
  · exact exists_452 hm
  · exact exists_453 hm
  · exact exists_454 hm
  · exact exists_455 hm
  · exact exists_456 hm
  · exact exists_457 hm
  · exact exists_458 hm
  · exact exists_459 hm
  · exact exists_460 hm
  · exact exists_461 hm
  · exact exists_462 hm
  · exact exists_463 hm
  · exact exists_464 hm
  · exact exists_465 hm
  · exact exists_466 hm
  · exact exists_467 hm
  · exact exists_468 hm
  · exact exists_469 hm
  · exact exists_470 hm
private theorem exists_block_471_490 (n : ℕ) (hlo : 471 ≤ n) (hhi : n ≤ 490) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_471 hm
  · exact exists_472 hm
  · exact exists_473 hm
  · exact exists_474 hm
  · exact exists_475 hm
  · exact exists_476 hm
  · exact exists_477 hm
  · exact exists_478 hm
  · exact exists_479 hm
  · exact exists_480 hm
  · exact exists_481 hm
  · exact exists_482 hm
  · exact exists_483 hm
  · exact exists_484 hm
  · exact exists_485 hm
  · exact exists_486 hm
  · exact exists_487 hm
  · exact exists_488 hm
  · exact exists_489 hm
  · exact exists_490 hm
private theorem exists_block_491_510 (n : ℕ) (hlo : 491 ≤ n) (hhi : n ≤ 510) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_491 hm
  · exact exists_492 hm
  · exact exists_493 hm
  · exact exists_494 hm
  · exact exists_495 hm
  · exact exists_496 hm
  · exact exists_497 hm
  · exact exists_498 hm
  · exact exists_499 hm
  · exact exists_500 hm
  · exact exists_501 hm
  · exact exists_502 hm
  · exact exists_503 hm
  · exact exists_504 hm
  · exact exists_505 hm
  · exact exists_506 hm
  · exact exists_507 hm
  · exact exists_508 hm
  · exact exists_509 hm
  · exact exists_510 hm
private theorem exists_block_511_530 (n : ℕ) (hlo : 511 ≤ n) (hhi : n ≤ 530) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_511 hm
  · exact exists_512 hm
  · exact exists_513 hm
  · exact exists_514 hm
  · exact exists_515 hm
  · exact exists_516 hm
  · exact exists_517 hm
  · exact exists_518 hm
  · exact exists_519 hm
  · exact exists_520 hm
  · exact exists_521 hm
  · exact exists_522 hm
  · exact exists_523 hm
  · exact exists_524 hm
  · exact exists_525 hm
  · exact exists_526 hm
  · exact exists_527 hm
  · exact exists_528 hm
  · exact exists_529 hm
  · exact exists_530 hm
private theorem exists_block_531_550 (n : ℕ) (hlo : 531 ≤ n) (hhi : n ≤ 550) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  interval_cases n
  · exact exists_531 hm
  · exact exists_532 hm
  · exact exists_533 hm
  · exact exists_534 hm
  · exact exists_535 hm
  · exact exists_536 hm
  · exact exists_537 hm
  · exact exists_538 hm
  · exact exists_539 hm
  · exact exists_540 hm
  · exact exists_541 hm
  · exact exists_542 hm
  · exact exists_543 hm
  · exact exists_544 hm
  · exact exists_545 hm
  · exact exists_546 hm
  · exact exists_547 hm
  · exact exists_548 hm
  · exact exists_549 hm
  · exact exists_550 hm

private theorem exists_of_range (n : ℕ) (hlo : 251 ≤ n) (hN : n ≤ 550) (hm : n % 2 = 1) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r := by
  rcases Nat.lt_or_ge n 271 with h271 | h271
  · exact exists_block_251_270 n hlo (Nat.lt_succ_iff.mp h271) hm
  rcases Nat.lt_or_ge n 291 with h291 | h291
  · exact exists_block_271_290 n h271 (Nat.lt_succ_iff.mp h291) hm
  rcases Nat.lt_or_ge n 311 with h311 | h311
  · exact exists_block_291_310 n h291 (Nat.lt_succ_iff.mp h311) hm
  rcases Nat.lt_or_ge n 331 with h331 | h331
  · exact exists_block_311_330 n h311 (Nat.lt_succ_iff.mp h331) hm
  rcases Nat.lt_or_ge n 351 with h351 | h351
  · exact exists_block_331_350 n h331 (Nat.lt_succ_iff.mp h351) hm
  rcases Nat.lt_or_ge n 371 with h371 | h371
  · exact exists_block_351_370 n h351 (Nat.lt_succ_iff.mp h371) hm
  rcases Nat.lt_or_ge n 391 with h391 | h391
  · exact exists_block_371_390 n h371 (Nat.lt_succ_iff.mp h391) hm
  rcases Nat.lt_or_ge n 411 with h411 | h411
  · exact exists_block_391_410 n h391 (Nat.lt_succ_iff.mp h411) hm
  rcases Nat.lt_or_ge n 431 with h431 | h431
  · exact exists_block_411_430 n h411 (Nat.lt_succ_iff.mp h431) hm
  rcases Nat.lt_or_ge n 451 with h451 | h451
  · exact exists_block_431_450 n h431 (Nat.lt_succ_iff.mp h451) hm
  rcases Nat.lt_or_ge n 471 with h471 | h471
  · exact exists_block_451_470 n h451 (Nat.lt_succ_iff.mp h471) hm
  rcases Nat.lt_or_ge n 491 with h491 | h491
  · exact exists_block_471_490 n h471 (Nat.lt_succ_iff.mp h491) hm
  rcases Nat.lt_or_ge n 511 with h511 | h511
  · exact exists_block_491_510 n h491 (Nat.lt_succ_iff.mp h511) hm
  rcases Nat.lt_or_ge n 531 with h531 | h531
  · exact exists_block_511_530 n h511 (Nat.lt_succ_iff.mp h531) hm
  exact exists_block_531_550 n h531 hN hm

def H1 : Prop :=
  ∀ n : ℕ, 250 < n → n ≤ 550 → n % 2 = 1 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

def H2 : Prop :=
  ∀ n : ℕ, 550 < n → n % 2 = 1 → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ n ^ 3 = 2 * q + r

theorem H1_holds : H1 := by
  intro n hlo hhi hm
  exact exists_of_range n (Nat.succ_le_of_lt hlo) hhi hm

theorem main : H1 → H2 → OMA.R_oeis_a397155_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hm _
  rcases Nat.lt_or_ge 550 n with h | h
  · exact h2 n h hm
  · exact h1 n hlo h hm

end OMA.R_oeis_a397155_R1_H2_R1_H1_R1
