import OMAReductions.R_oeis_a155860_R1_H2_R1_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a155860.R1.H2.R1.H1.R1 at n = 350 (cases in [201, 350]). -/

namespace OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1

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

private theorem exists_201 : ∃ a b : ℕ, (6 * 201 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 201 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_202 : ∃ a b : ℕ, (6 * 202 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 202 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_203 : ∃ a b : ℕ, (6 * 203 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 203 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_204 : ∃ a b : ℕ, (6 * 204 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 204 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_205 : ∃ a b : ℕ, (6 * 205 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 205 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_206 : ∃ a b : ℕ, (6 * 206 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 206 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_207 : ∃ a b : ℕ, (6 * 207 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 207 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_208 : ∃ a b : ℕ, (6 * 208 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 208 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_209 : ∃ a b : ℕ, (6 * 209 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 209 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_210 : ∃ a b : ℕ, (6 * 210 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 210 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_211 : ∃ a b : ℕ, (6 * 211 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 211 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_212 : ∃ a b : ℕ, (6 * 212 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 212 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_213 : ∃ a b : ℕ, (6 * 213 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 213 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_214 : ∃ a b : ℕ, (6 * 214 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 214 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_215 : ∃ a b : ℕ, (6 * 215 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 215 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_216 : ∃ a b : ℕ, (6 * 216 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 216 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_217 : ∃ a b : ℕ, (6 * 217 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 217 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_218 : ∃ a b : ℕ, (6 * 218 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 218 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_219 : ∃ a b : ℕ, (6 * 219 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 219 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_220 : ∃ a b : ℕ, (6 * 220 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 220 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_221 : ∃ a b : ℕ, (6 * 221 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 221 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_222 : ∃ a b : ℕ, (6 * 222 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 222 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_223 : ∃ a b : ℕ, (6 * 223 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 223 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_224 : ∃ a b : ℕ, (6 * 224 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 224 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_225 : ∃ a b : ℕ, (6 * 225 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 225 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_226 : ∃ a b : ℕ, (6 * 226 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 226 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inr (by norm_num)⟩
private theorem exists_227 : ∃ a b : ℕ, (6 * 227 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 227 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 5, Or.inl (by norm_num)⟩
private theorem exists_228 : ∃ a b : ℕ, (6 * 228 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 228 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_229 : ∃ a b : ℕ, (6 * 229 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 229 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_230 : ∃ a b : ℕ, (6 * 230 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 230 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_231 : ∃ a b : ℕ, (6 * 231 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 231 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_232 : ∃ a b : ℕ, (6 * 232 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 232 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_233 : ∃ a b : ℕ, (6 * 233 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 233 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_234 : ∃ a b : ℕ, (6 * 234 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 234 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_235 : ∃ a b : ℕ, (6 * 235 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 235 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_236 : ∃ a b : ℕ, (6 * 236 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 236 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_237 : ∃ a b : ℕ, (6 * 237 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 237 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_238 : ∃ a b : ℕ, (6 * 238 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 238 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_239 : ∃ a b : ℕ, (6 * 239 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 239 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_240 : ∃ a b : ℕ, (6 * 240 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 240 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_241 : ∃ a b : ℕ, (6 * 241 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 241 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_242 : ∃ a b : ℕ, (6 * 242 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 242 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_243 : ∃ a b : ℕ, (6 * 243 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 243 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_244 : ∃ a b : ℕ, (6 * 244 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 244 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_245 : ∃ a b : ℕ, (6 * 245 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 245 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_246 : ∃ a b : ℕ, (6 * 246 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 246 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_247 : ∃ a b : ℕ, (6 * 247 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 247 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_248 : ∃ a b : ℕ, (6 * 248 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 248 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_249 : ∃ a b : ℕ, (6 * 249 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 249 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_250 : ∃ a b : ℕ, (6 * 250 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 250 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_251 : ∃ a b : ℕ, (6 * 251 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 251 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_252 : ∃ a b : ℕ, (6 * 252 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 252 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_253 : ∃ a b : ℕ, (6 * 253 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 253 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_254 : ∃ a b : ℕ, (6 * 254 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 254 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_255 : ∃ a b : ℕ, (6 * 255 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 255 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_256 : ∃ a b : ℕ, (6 * 256 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 256 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_257 : ∃ a b : ℕ, (6 * 257 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 257 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_258 : ∃ a b : ℕ, (6 * 258 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 258 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_259 : ∃ a b : ℕ, (6 * 259 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 259 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_260 : ∃ a b : ℕ, (6 * 260 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 260 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_261 : ∃ a b : ℕ, (6 * 261 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 261 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_262 : ∃ a b : ℕ, (6 * 262 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 262 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_263 : ∃ a b : ℕ, (6 * 263 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 263 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_264 : ∃ a b : ℕ, (6 * 264 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 264 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_265 : ∃ a b : ℕ, (6 * 265 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 265 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_266 : ∃ a b : ℕ, (6 * 266 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 266 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_267 : ∃ a b : ℕ, (6 * 267 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 267 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_268 : ∃ a b : ℕ, (6 * 268 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 268 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_269 : ∃ a b : ℕ, (6 * 269 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 269 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_270 : ∃ a b : ℕ, (6 * 270 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 270 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_271 : ∃ a b : ℕ, (6 * 271 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 271 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_272 : ∃ a b : ℕ, (6 * 272 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 272 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_273 : ∃ a b : ℕ, (6 * 273 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 273 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_274 : ∃ a b : ℕ, (6 * 274 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 274 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_275 : ∃ a b : ℕ, (6 * 275 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 275 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_276 : ∃ a b : ℕ, (6 * 276 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 276 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inl (by norm_num)⟩
private theorem exists_277 : ∃ a b : ℕ, (6 * 277 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 277 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_278 : ∃ a b : ℕ, (6 * 278 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 278 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_279 : ∃ a b : ℕ, (6 * 279 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 279 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_280 : ∃ a b : ℕ, (6 * 280 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 280 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_281 : ∃ a b : ℕ, (6 * 281 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 281 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_282 : ∃ a b : ℕ, (6 * 282 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 282 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_283 : ∃ a b : ℕ, (6 * 283 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 283 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_284 : ∃ a b : ℕ, (6 * 284 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 284 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_285 : ∃ a b : ℕ, (6 * 285 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 285 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_286 : ∃ a b : ℕ, (6 * 286 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 286 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_287 : ∃ a b : ℕ, (6 * 287 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 287 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_288 : ∃ a b : ℕ, (6 * 288 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 288 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_289 : ∃ a b : ℕ, (6 * 289 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 289 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_290 : ∃ a b : ℕ, (6 * 290 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 290 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_291 : ∃ a b : ℕ, (6 * 291 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 291 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_292 : ∃ a b : ℕ, (6 * 292 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 292 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_293 : ∃ a b : ℕ, (6 * 293 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 293 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_294 : ∃ a b : ℕ, (6 * 294 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 294 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_295 : ∃ a b : ℕ, (6 * 295 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 295 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_296 : ∃ a b : ℕ, (6 * 296 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 296 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_297 : ∃ a b : ℕ, (6 * 297 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 297 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_298 : ∃ a b : ℕ, (6 * 298 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 298 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_299 : ∃ a b : ℕ, (6 * 299 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 299 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_300 : ∃ a b : ℕ, (6 * 300 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 300 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_301 : ∃ a b : ℕ, (6 * 301 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 301 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_302 : ∃ a b : ℕ, (6 * 302 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 302 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_303 : ∃ a b : ℕ, (6 * 303 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 303 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_304 : ∃ a b : ℕ, (6 * 304 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 304 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_305 : ∃ a b : ℕ, (6 * 305 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 305 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_306 : ∃ a b : ℕ, (6 * 306 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 306 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_307 : ∃ a b : ℕ, (6 * 307 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 307 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_308 : ∃ a b : ℕ, (6 * 308 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 308 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_309 : ∃ a b : ℕ, (6 * 309 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 309 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_310 : ∃ a b : ℕ, (6 * 310 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 310 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_311 : ∃ a b : ℕ, (6 * 311 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 311 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_312 : ∃ a b : ℕ, (6 * 312 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 312 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_313 : ∃ a b : ℕ, (6 * 313 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 313 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_314 : ∃ a b : ℕ, (6 * 314 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 314 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_315 : ∃ a b : ℕ, (6 * 315 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 315 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_316 : ∃ a b : ℕ, (6 * 316 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 316 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_317 : ∃ a b : ℕ, (6 * 317 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 317 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_318 : ∃ a b : ℕ, (6 * 318 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 318 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_319 : ∃ a b : ℕ, (6 * 319 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 319 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_320 : ∃ a b : ℕ, (6 * 320 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 320 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_321 : ∃ a b : ℕ, (6 * 321 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 321 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_322 : ∃ a b : ℕ, (6 * 322 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 322 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inr (by norm_num)⟩
private theorem exists_323 : ∃ a b : ℕ, (6 * 323 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 323 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_324 : ∃ a b : ℕ, (6 * 324 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 324 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_325 : ∃ a b : ℕ, (6 * 325 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 325 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 3, Or.inr (by norm_num)⟩
private theorem exists_326 : ∃ a b : ℕ, (6 * 326 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 326 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_327 : ∃ a b : ℕ, (6 * 327 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 327 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_328 : ∃ a b : ℕ, (6 * 328 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 328 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 4, Or.inl (by norm_num)⟩
private theorem exists_329 : ∃ a b : ℕ, (6 * 329 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 329 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 2, Or.inl (by norm_num)⟩
private theorem exists_330 : ∃ a b : ℕ, (6 * 330 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 330 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_331 : ∃ a b : ℕ, (6 * 331 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 331 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_332 : ∃ a b : ℕ, (6 * 332 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 332 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_333 : ∃ a b : ℕ, (6 * 333 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 333 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_334 : ∃ a b : ℕ, (6 * 334 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 334 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_335 : ∃ a b : ℕ, (6 * 335 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 335 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_336 : ∃ a b : ℕ, (6 * 336 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 336 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_337 : ∃ a b : ℕ, (6 * 337 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 337 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_338 : ∃ a b : ℕ, (6 * 338 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 338 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_339 : ∃ a b : ℕ, (6 * 339 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 339 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_340 : ∃ a b : ℕ, (6 * 340 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 340 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_341 : ∃ a b : ℕ, (6 * 341 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 341 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_342 : ∃ a b : ℕ, (6 * 342 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 342 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_343 : ∃ a b : ℕ, (6 * 343 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 343 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_344 : ∃ a b : ℕ, (6 * 344 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 344 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩
private theorem exists_345 : ∃ a b : ℕ, (6 * 345 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 345 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_346 : ∃ a b : ℕ, (6 * 346 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 346 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inr (by norm_num)⟩
private theorem exists_347 : ∃ a b : ℕ, (6 * 347 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 347 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inr (by norm_num)⟩
private theorem exists_348 : ∃ a b : ℕ, (6 * 348 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 348 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_349 : ∃ a b : ℕ, (6 * 349 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 349 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 0, Or.inl (by norm_num)⟩
private theorem exists_350 : ∃ a b : ℕ, (6 * 350 + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * 350 + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime :=
  ⟨0, 1, Or.inl (by norm_num)⟩

private theorem block_201_225 (n : ℕ) (hlo : 201 ≤ n) (hhi : n ≤ 225) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_201
  · exact exists_202
  · exact exists_203
  · exact exists_204
  · exact exists_205
  · exact exists_206
  · exact exists_207
  · exact exists_208
  · exact exists_209
  · exact exists_210
  · exact exists_211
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
private theorem block_226_250 (n : ℕ) (hlo : 226 ≤ n) (hhi : n ≤ 250) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_226
  · exact exists_227
  · exact exists_228
  · exact exists_229
  · exact exists_230
  · exact exists_231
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
private theorem block_251_275 (n : ℕ) (hlo : 251 ≤ n) (hhi : n ≤ 275) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_251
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
  · exact exists_272
  · exact exists_273
  · exact exists_274
  · exact exists_275
private theorem block_276_300 (n : ℕ) (hlo : 276 ≤ n) (hhi : n ≤ 300) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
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
  · exact exists_292
  · exact exists_293
  · exact exists_294
  · exact exists_295
  · exact exists_296
  · exact exists_297
  · exact exists_298
  · exact exists_299
  · exact exists_300
private theorem block_301_325 (n : ℕ) (hlo : 301 ≤ n) (hhi : n ≤ 325) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_301
  · exact exists_302
  · exact exists_303
  · exact exists_304
  · exact exists_305
  · exact exists_306
  · exact exists_307
  · exact exists_308
  · exact exists_309
  · exact exists_310
  · exact exists_311
  · exact exists_312
  · exact exists_313
  · exact exists_314
  · exact exists_315
  · exact exists_316
  · exact exists_317
  · exact exists_318
  · exact exists_319
  · exact exists_320
  · exact exists_321
  · exact exists_322
  · exact exists_323
  · exact exists_324
  · exact exists_325
private theorem block_326_350 (n : ℕ) (hlo : 326 ≤ n) (hhi : n ≤ 350) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  interval_cases n
  · exact exists_326
  · exact exists_327
  · exact exists_328
  · exact exists_329
  · exact exists_330
  · exact exists_331
  · exact exists_332
  · exact exists_333
  · exact exists_334
  · exact exists_335
  · exact exists_336
  · exact exists_337
  · exact exists_338
  · exact exists_339
  · exact exists_340
  · exact exists_341
  · exact exists_342
  · exact exists_343
  · exact exists_344
  · exact exists_345
  · exact exists_346
  · exact exists_347
  · exact exists_348
  · exact exists_349
  · exact exists_350

private theorem of_range (n : ℕ) (hlo : 201 ≤ n) (hN : n ≤ 350) :
    ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime := by
  rcases Nat.lt_or_ge n 226 with h226 | h226
  · exact block_201_225 n hlo (Nat.lt_succ_iff.mp h226)
  rcases Nat.lt_or_ge n 251 with h251 | h251
  · exact block_226_250 n h226 (Nat.lt_succ_iff.mp h251)
  rcases Nat.lt_or_ge n 276 with h276 | h276
  · exact block_251_275 n h251 (Nat.lt_succ_iff.mp h276)
  rcases Nat.lt_or_ge n 301 with h301 | h301
  · exact block_276_300 n h276 (Nat.lt_succ_iff.mp h301)
  rcases Nat.lt_or_ge n 326 with h326 | h326
  · exact block_301_325 n h301 (Nat.lt_succ_iff.mp h326)
  exact block_326_350 n h326 hN

def H1 : Prop := ∀ n : ℕ, 200 < n → n ≤ 350 → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

def H2 : Prop := ∀ n : ℕ, 350 < n → ∃ a b : ℕ, (6 * n + 3 - (2 * 4 ^ a + 6 * 2 ^ b)).Prime ∨ (6 * n + 3 - (4 * 4 ^ a + 6 * 2 ^ b)).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 201 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a155860_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a155860_R1_H2_R1_H1_R1_H2_R1
