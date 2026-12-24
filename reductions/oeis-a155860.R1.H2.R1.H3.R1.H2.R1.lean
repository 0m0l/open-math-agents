import OMAReductions.R_oeis_a155860_R1_H2_R1_H3_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155860.R1.H2.R1.H3.R1 at n = 350 (cases in [201, 350]). -/

namespace OMA.R_oeis_a155860_R1_H2_R1_H3_R1_H2_R1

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

private theorem exists_201 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 201 + 5) : ∃ a b : ℕ, (6 * 201 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_202 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 202 + 5) : ∃ a b : ℕ, (6 * 202 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_203 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 203 + 5) : ∃ a b : ℕ, (6 * 203 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_204 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 204 + 5) : ∃ a b : ℕ, (6 * 204 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_205 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 205 + 5) : ∃ a b : ℕ, (6 * 205 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_206 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 206 + 5) : ∃ a b : ℕ, (6 * 206 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_207 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 207 + 5) : ∃ a b : ℕ, (6 * 207 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_208 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 208 + 5) : ∃ a b : ℕ, (6 * 208 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_209 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 209 + 5) : ∃ a b : ℕ, (6 * 209 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_210 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 210 + 5) : ∃ a b : ℕ, (6 * 210 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_211 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 211 + 5) : ∃ a b : ℕ, (6 * 211 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_212 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 212 + 5) : ∃ a b : ℕ, (6 * 212 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_213 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 213 + 5) : ∃ a b : ℕ, (6 * 213 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_214 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 214 + 5) : ∃ a b : ℕ, (6 * 214 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_215 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 215 + 5) : ∃ a b : ℕ, (6 * 215 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_216 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 216 + 5) : ∃ a b : ℕ, (6 * 216 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_217 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 217 + 5) : ∃ a b : ℕ, (6 * 217 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_218 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 218 + 5) : ∃ a b : ℕ, (6 * 218 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_219 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 219 + 5) : ∃ a b : ℕ, (6 * 219 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_220 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 220 + 5) : ∃ a b : ℕ, (6 * 220 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_221 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 221 + 5) : ∃ a b : ℕ, (6 * 221 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_222 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 222 + 5) : ∃ a b : ℕ, (6 * 222 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_223 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 223 + 5) : ∃ a b : ℕ, (6 * 223 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_224 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 224 + 5) : ∃ a b : ℕ, (6 * 224 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_225 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 225 + 5) : ∃ a b : ℕ, (6 * 225 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_226 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 226 + 5) : ∃ a b : ℕ, (6 * 226 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨1, 2, (by norm_num)⟩
private theorem exists_227 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 227 + 5) : ∃ a b : ℕ, (6 * 227 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_228 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 228 + 5) : ∃ a b : ℕ, (6 * 228 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_229 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 229 + 5) : ∃ a b : ℕ, (6 * 229 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_230 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 230 + 5) : ∃ a b : ℕ, (6 * 230 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 6, (by norm_num)⟩
private theorem exists_231 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 231 + 5) : ∃ a b : ℕ, (6 * 231 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_232 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 232 + 5) : ∃ a b : ℕ, (6 * 232 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_233 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 233 + 5) : ∃ a b : ℕ, (6 * 233 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_234 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 234 + 5) : ∃ a b : ℕ, (6 * 234 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_235 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 235 + 5) : ∃ a b : ℕ, (6 * 235 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_236 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 236 + 5) : ∃ a b : ℕ, (6 * 236 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_237 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 237 + 5) : ∃ a b : ℕ, (6 * 237 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_238 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 238 + 5) : ∃ a b : ℕ, (6 * 238 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_239 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 239 + 5) : ∃ a b : ℕ, (6 * 239 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_240 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 240 + 5) : ∃ a b : ℕ, (6 * 240 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_241 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 241 + 5) : ∃ a b : ℕ, (6 * 241 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_242 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 242 + 5) : ∃ a b : ℕ, (6 * 242 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_243 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 243 + 5) : ∃ a b : ℕ, (6 * 243 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_244 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 244 + 5) : ∃ a b : ℕ, (6 * 244 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_245 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 245 + 5) : ∃ a b : ℕ, (6 * 245 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_246 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 246 + 5) : ∃ a b : ℕ, (6 * 246 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_247 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 247 + 5) : ∃ a b : ℕ, (6 * 247 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_248 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 248 + 5) : ∃ a b : ℕ, (6 * 248 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_249 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 249 + 5) : ∃ a b : ℕ, (6 * 249 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_250 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 250 + 5) : ∃ a b : ℕ, (6 * 250 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_251 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 251 + 5) : ∃ a b : ℕ, (6 * 251 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_252 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 252 + 5) : ∃ a b : ℕ, (6 * 252 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_253 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 253 + 5) : ∃ a b : ℕ, (6 * 253 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_254 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 254 + 5) : ∃ a b : ℕ, (6 * 254 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_255 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 255 + 5) : ∃ a b : ℕ, (6 * 255 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_256 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 256 + 5) : ∃ a b : ℕ, (6 * 256 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_257 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 257 + 5) : ∃ a b : ℕ, (6 * 257 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_258 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 258 + 5) : ∃ a b : ℕ, (6 * 258 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_259 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 259 + 5) : ∃ a b : ℕ, (6 * 259 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_260 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 260 + 5) : ∃ a b : ℕ, (6 * 260 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_261 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 261 + 5) : ∃ a b : ℕ, (6 * 261 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_262 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 262 + 5) : ∃ a b : ℕ, (6 * 262 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_263 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 263 + 5) : ∃ a b : ℕ, (6 * 263 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_264 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 264 + 5) : ∃ a b : ℕ, (6 * 264 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_265 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 265 + 5) : ∃ a b : ℕ, (6 * 265 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_266 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 266 + 5) : ∃ a b : ℕ, (6 * 266 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_267 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 267 + 5) : ∃ a b : ℕ, (6 * 267 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_268 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 268 + 5) : ∃ a b : ℕ, (6 * 268 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_269 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 269 + 5) : ∃ a b : ℕ, (6 * 269 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_270 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 270 + 5) : ∃ a b : ℕ, (6 * 270 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_271 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 271 + 5) : ∃ a b : ℕ, (6 * 271 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_272 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 272 + 5) : ∃ a b : ℕ, (6 * 272 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_273 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 273 + 5) : ∃ a b : ℕ, (6 * 273 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_274 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 274 + 5) : ∃ a b : ℕ, (6 * 274 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_275 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 275 + 5) : ∃ a b : ℕ, (6 * 275 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_276 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 276 + 5) : ∃ a b : ℕ, (6 * 276 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_277 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 277 + 5) : ∃ a b : ℕ, (6 * 277 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_278 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 278 + 5) : ∃ a b : ℕ, (6 * 278 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_279 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 279 + 5) : ∃ a b : ℕ, (6 * 279 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_280 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 280 + 5) : ∃ a b : ℕ, (6 * 280 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_281 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 281 + 5) : ∃ a b : ℕ, (6 * 281 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_282 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 282 + 5) : ∃ a b : ℕ, (6 * 282 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_283 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 283 + 5) : ∃ a b : ℕ, (6 * 283 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_284 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 284 + 5) : ∃ a b : ℕ, (6 * 284 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_285 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 285 + 5) : ∃ a b : ℕ, (6 * 285 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_286 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 286 + 5) : ∃ a b : ℕ, (6 * 286 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_287 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 287 + 5) : ∃ a b : ℕ, (6 * 287 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_288 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 288 + 5) : ∃ a b : ℕ, (6 * 288 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_289 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 289 + 5) : ∃ a b : ℕ, (6 * 289 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_290 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 290 + 5) : ∃ a b : ℕ, (6 * 290 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_291 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 291 + 5) : ∃ a b : ℕ, (6 * 291 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_292 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 292 + 5) : ∃ a b : ℕ, (6 * 292 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_293 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 293 + 5) : ∃ a b : ℕ, (6 * 293 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_294 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 294 + 5) : ∃ a b : ℕ, (6 * 294 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_295 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 295 + 5) : ∃ a b : ℕ, (6 * 295 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_296 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 296 + 5) : ∃ a b : ℕ, (6 * 296 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_297 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 297 + 5) : ∃ a b : ℕ, (6 * 297 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_298 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 298 + 5) : ∃ a b : ℕ, (6 * 298 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_299 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 299 + 5) : ∃ a b : ℕ, (6 * 299 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_300 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 300 + 5) : ∃ a b : ℕ, (6 * 300 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_301 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 301 + 5) : ∃ a b : ℕ, (6 * 301 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_302 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 302 + 5) : ∃ a b : ℕ, (6 * 302 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_303 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 303 + 5) : ∃ a b : ℕ, (6 * 303 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_304 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 304 + 5) : ∃ a b : ℕ, (6 * 304 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_305 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 305 + 5) : ∃ a b : ℕ, (6 * 305 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_306 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 306 + 5) : ∃ a b : ℕ, (6 * 306 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_307 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 307 + 5) : ∃ a b : ℕ, (6 * 307 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_308 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 308 + 5) : ∃ a b : ℕ, (6 * 308 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_309 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 309 + 5) : ∃ a b : ℕ, (6 * 309 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_310 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 310 + 5) : ∃ a b : ℕ, (6 * 310 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_311 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 311 + 5) : ∃ a b : ℕ, (6 * 311 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_312 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 312 + 5) : ∃ a b : ℕ, (6 * 312 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_313 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 313 + 5) : ∃ a b : ℕ, (6 * 313 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_314 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 314 + 5) : ∃ a b : ℕ, (6 * 314 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_315 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 315 + 5) : ∃ a b : ℕ, (6 * 315 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_316 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 316 + 5) : ∃ a b : ℕ, (6 * 316 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_317 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 317 + 5) : ∃ a b : ℕ, (6 * 317 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_318 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 318 + 5) : ∃ a b : ℕ, (6 * 318 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_319 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 319 + 5) : ∃ a b : ℕ, (6 * 319 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_320 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 320 + 5) : ∃ a b : ℕ, (6 * 320 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_321 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 321 + 5) : ∃ a b : ℕ, (6 * 321 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_322 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 322 + 5) : ∃ a b : ℕ, (6 * 322 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_323 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 323 + 5) : ∃ a b : ℕ, (6 * 323 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_324 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 324 + 5) : ∃ a b : ℕ, (6 * 324 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_325 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 325 + 5) : ∃ a b : ℕ, (6 * 325 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_326 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 326 + 5) : ∃ a b : ℕ, (6 * 326 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_327 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 327 + 5) : ∃ a b : ℕ, (6 * 327 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_328 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 328 + 5) : ∃ a b : ℕ, (6 * 328 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_329 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 329 + 5) : ∃ a b : ℕ, (6 * 329 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_330 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 330 + 5) : ∃ a b : ℕ, (6 * 330 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_331 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 331 + 5) : ∃ a b : ℕ, (6 * 331 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨1, 2, (by norm_num)⟩
private theorem exists_332 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 332 + 5) : ∃ a b : ℕ, (6 * 332 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_333 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 333 + 5) : ∃ a b : ℕ, (6 * 333 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_334 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 334 + 5) : ∃ a b : ℕ, (6 * 334 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_335 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 335 + 5) : ∃ a b : ℕ, (6 * 335 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_336 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 336 + 5) : ∃ a b : ℕ, (6 * 336 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_337 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 337 + 5) : ∃ a b : ℕ, (6 * 337 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_338 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 338 + 5) : ∃ a b : ℕ, (6 * 338 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_339 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 339 + 5) : ∃ a b : ℕ, (6 * 339 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_340 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 340 + 5) : ∃ a b : ℕ, (6 * 340 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_341 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 341 + 5) : ∃ a b : ℕ, (6 * 341 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, (by norm_num)⟩
private theorem exists_342 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 342 + 5) : ∃ a b : ℕ, (6 * 342 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_343 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 343 + 5) : ∃ a b : ℕ, (6 * 343 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_344 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 344 + 5) : ∃ a b : ℕ, (6 * 344 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩
private theorem exists_345 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 345 + 5) : ∃ a b : ℕ, (6 * 345 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, (by norm_num)⟩
private theorem exists_346 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 346 + 5) : ∃ a b : ℕ, (6 * 346 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, (by norm_num)⟩
private theorem exists_347 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 347 + 5) : ∃ a b : ℕ, (6 * 347 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, (by norm_num)⟩
private theorem exists_348 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 348 + 5) : ∃ a b : ℕ, (6 * 348 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_349 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 349 + 5) : ∃ a b : ℕ, (6 * 349 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, (by norm_num)⟩
private theorem exists_350 (_ : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * 350 + 5) : ∃ a b : ℕ, (6 * 350 + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, (by norm_num)⟩

private theorem block_201_225 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 225) (h0 : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) :
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_201 h0
  · exact exists_202 h0
  · exact exists_203 h0
  · exact exists_204 h0
  · exact exists_205 h0
  · exact exists_206 h0
  · exact exists_207 h0
  · exact exists_208 h0
  · exact exists_209 h0
  · exact exists_210 h0
  · exact exists_211 h0
  · exact exists_212 h0
  · exact exists_213 h0
  · exact exists_214 h0
  · exact exists_215 h0
  · exact exists_216 h0
  · exact exists_217 h0
  · exact exists_218 h0
  · exact exists_219 h0
  · exact exists_220 h0
  · exact exists_221 h0
  · exact exists_222 h0
  · exact exists_223 h0
  · exact exists_224 h0
  · exact exists_225 h0
private theorem block_226_250 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 250) (h0 : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) :
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_226 h0
  · exact exists_227 h0
  · exact exists_228 h0
  · exact exists_229 h0
  · exact exists_230 h0
  · exact exists_231 h0
  · exact exists_232 h0
  · exact exists_233 h0
  · exact exists_234 h0
  · exact exists_235 h0
  · exact exists_236 h0
  · exact exists_237 h0
  · exact exists_238 h0
  · exact exists_239 h0
  · exact exists_240 h0
  · exact exists_241 h0
  · exact exists_242 h0
  · exact exists_243 h0
  · exact exists_244 h0
  · exact exists_245 h0
  · exact exists_246 h0
  · exact exists_247 h0
  · exact exists_248 h0
  · exact exists_249 h0
  · exact exists_250 h0
private theorem block_251_275 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 275) (h0 : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) :
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_251 h0
  · exact exists_252 h0
  · exact exists_253 h0
  · exact exists_254 h0
  · exact exists_255 h0
  · exact exists_256 h0
  · exact exists_257 h0
  · exact exists_258 h0
  · exact exists_259 h0
  · exact exists_260 h0
  · exact exists_261 h0
  · exact exists_262 h0
  · exact exists_263 h0
  · exact exists_264 h0
  · exact exists_265 h0
  · exact exists_266 h0
  · exact exists_267 h0
  · exact exists_268 h0
  · exact exists_269 h0
  · exact exists_270 h0
  · exact exists_271 h0
  · exact exists_272 h0
  · exact exists_273 h0
  · exact exists_274 h0
  · exact exists_275 h0
private theorem block_276_300 (n : ℕ) (hlo : 276 ≤ n) (hhi : n ≤ 300) (h0 : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) :
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_276 h0
  · exact exists_277 h0
  · exact exists_278 h0
  · exact exists_279 h0
  · exact exists_280 h0
  · exact exists_281 h0
  · exact exists_282 h0
  · exact exists_283 h0
  · exact exists_284 h0
  · exact exists_285 h0
  · exact exists_286 h0
  · exact exists_287 h0
  · exact exists_288 h0
  · exact exists_289 h0
  · exact exists_290 h0
  · exact exists_291 h0
  · exact exists_292 h0
  · exact exists_293 h0
  · exact exists_294 h0
  · exact exists_295 h0
  · exact exists_296 h0
  · exact exists_297 h0
  · exact exists_298 h0
  · exact exists_299 h0
  · exact exists_300 h0
private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) (h0 : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) :
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_301 h0
  · exact exists_302 h0
  · exact exists_303 h0
  · exact exists_304 h0
  · exact exists_305 h0
  · exact exists_306 h0
  · exact exists_307 h0
  · exact exists_308 h0
  · exact exists_309 h0
  · exact exists_310 h0
  · exact exists_311 h0
  · exact exists_312 h0
  · exact exists_313 h0
  · exact exists_314 h0
  · exact exists_315 h0
  · exact exists_316 h0
  · exact exists_317 h0
  · exact exists_318 h0
  · exact exists_319 h0
  · exact exists_320 h0
  · exact exists_321 h0
  · exact exists_322 h0
  · exact exists_323 h0
  · exact exists_324 h0
  · exact exists_325 h0
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) (h0 : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) :
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_326 h0
  · exact exists_327 h0
  · exact exists_328 h0
  · exact exists_329 h0
  · exact exists_330 h0
  · exact exists_331 h0
  · exact exists_332 h0
  · exact exists_333 h0
  · exact exists_334 h0
  · exact exists_335 h0
  · exact exists_336 h0
  · exact exists_337 h0
  · exact exists_338 h0
  · exact exists_339 h0
  · exact exists_340 h0
  · exact exists_341 h0
  · exact exists_342 h0
  · exact exists_343 h0
  · exact exists_344 h0
  · exact exists_345 h0
  · exact exists_346 h0
  · exact exists_347 h0
  · exact exists_348 h0
  · exact exists_349 h0
  · exact exists_350 h0

private theorem of_range (n : ℕ) (hlo : 201 ≤ n) (hN : n ≤ 350) (h0 : ¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) :
    ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  rcases Nat.lt_or_ge n 226 with h226 | h226
  · exact block_201_225 n hlo (Nat.lt_succ_iff.mp h226) h0
  rcases Nat.lt_or_ge n 251 with h251 | h251
  · exact block_226_250 n h226 (Nat.lt_succ_iff.mp h251) h0
  rcases Nat.lt_or_ge n 276 with h276 | h276
  · exact block_251_275 n h251 (Nat.lt_succ_iff.mp h276) h0
  rcases Nat.lt_or_ge n 301 with h301 | h301
  · exact block_276_300 n h276 (Nat.lt_succ_iff.mp h301) h0
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n h301 (Nat.lt_succ_iff.mp h326) h0
  exact block_326_350 n h326 hN h0

def H1 : Prop := ∀ n : ℕ, 200 < n → n ≤ 350 → (¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) → ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop := ∀ n : ℕ, 350 < n → (¬ ∃ a b : ℕ, 3 + 2 * 4 ^ a + 6 * 2 ^ b = 6 * n + 5) → ∃ a b : ℕ, (6 * n + 5 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 201 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 350
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a155860_R1_H2_R1_H3_R1_H2_R1
