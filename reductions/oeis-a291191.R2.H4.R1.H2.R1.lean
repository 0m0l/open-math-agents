import OMAReductions.R_oeis_a291191_R2_H4_R1
import Mathlib

/-! Threshold split for H2 of oeis-a291191.R2.H4.R1 at n = 310 (cases in [161, 310]). -/

namespace OMA.R_oeis_a291191_R2_H4_R1_H2_R1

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

private theorem exists_161 (_hp : 0 < 161) (hd : ¬ 32 ∣ 161) : ∃ x y z w : ℕ, 161 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 3, 2, 12, by norm_num, (by norm_num)⟩
private theorem exists_162 (_hp : 0 < 162) (hd : ¬ 32 ∣ 162) : ∃ x y z w : ℕ, 162 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 10, 7, 3, by norm_num, (by norm_num)⟩
private theorem exists_163 (_hp : 0 < 163) (hd : ¬ 32 ∣ 163) : ∃ x y z w : ℕ, 163 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 9, 9, by norm_num, (lucas_prime 262147 2 [2, 3, 43691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_164 (_hp : 0 < 164) (hd : ¬ 32 ∣ 164) : ∃ x y z w : ℕ, 164 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 8, 0, 10, by norm_num, (by norm_num)⟩
private theorem exists_165 (_hp : 0 < 165) (hd : ¬ 32 ∣ 165) : ∃ x y z w : ℕ, 165 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 8, 10, by norm_num, (by norm_num)⟩
private theorem exists_166 (_hp : 0 < 166) (hd : ¬ 32 ∣ 166) : ∃ x y z w : ℕ, 166 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 4, 5, 11, by norm_num, (by norm_num)⟩
private theorem exists_167 (_hp : 0 < 167) (hd : ¬ 32 ∣ 167) : ∃ x y z w : ℕ, 167 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 9, 9, by norm_num, (lucas_prime 262151 13 [2, 5, 5, 7, 7, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_168 (_hp : 0 < 168) (hd : ¬ 32 ∣ 168) : ∃ x y z w : ℕ, 168 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 4, 12, by norm_num, (by norm_num)⟩
private theorem exists_169 (_hp : 0 < 169) (hd : ¬ 32 ∣ 169) : ∃ x y z w : ℕ, 169 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 13, by norm_num, (by norm_num)⟩
private theorem exists_170 (_hp : 0 < 170) (hd : ¬ 32 ∣ 170) : ∃ x y z w : ℕ, 170 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 13, by norm_num, (by norm_num)⟩
private theorem exists_171 (_hp : 0 < 171) (hd : ¬ 32 ∣ 171) : ∃ x y z w : ℕ, 171 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 13, by norm_num, (by norm_num)⟩
private theorem exists_172 (_hp : 0 < 172) (hd : ¬ 32 ∣ 172) : ∃ x y z w : ℕ, 172 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 10, 8, by norm_num, (lucas_prime 1048589 2 [2, 2, 262147] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_173 (_hp : 0 < 173) (hd : ¬ 32 ∣ 173) : ∃ x y z w : ℕ, 173 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 13, by norm_num, (by norm_num)⟩
private theorem exists_174 (_hp : 0 < 174) (hd : ¬ 32 ∣ 174) : ∃ x y z w : ℕ, 174 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 13, by norm_num, (by norm_num)⟩
private theorem exists_175 (_hp : 0 < 175) (hd : ¬ 32 ∣ 175) : ∃ x y z w : ℕ, 175 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 13, by norm_num, (by norm_num)⟩
private theorem exists_176 (_hp : 0 < 176) (hd : ¬ 32 ∣ 176) : ∃ x y z w : ℕ, 176 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 10, 6, 6, by norm_num, (by norm_num)⟩
private theorem exists_177 (_hp : 0 < 177) (hd : ¬ 32 ∣ 177) : ∃ x y z w : ℕ, 177 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 4, 11, 6, by norm_num, (lucas_prime 4194389 2 [2, 2, 11, 95327] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_178 (_hp : 0 < 178) (hd : ¬ 32 ∣ 178) : ∃ x y z w : ℕ, 178 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 13, by norm_num, (by norm_num)⟩
private theorem exists_179 (_hp : 0 < 179) (hd : ¬ 32 ∣ 179) : ∃ x y z w : ℕ, 179 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 13, by norm_num, (by norm_num)⟩
private theorem exists_180 (_hp : 0 < 180) (hd : ¬ 32 ∣ 180) : ∃ x y z w : ℕ, 180 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 12, 4, 4, by norm_num, (lucas_prime 531701 2 [2, 2, 5, 5, 13, 409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_181 (_hp : 0 < 181) (hd : ¬ 32 ∣ 181) : ∃ x y z w : ℕ, 181 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 10, 0, 9, by norm_num, (by norm_num)⟩
private theorem exists_182 (_hp : 0 < 182) (hd : ¬ 32 ∣ 182) : ∃ x y z w : ℕ, 182 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 9, 10, by norm_num, (lucas_prime 262147 2 [2, 3, 43691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_183 (_hp : 0 < 183) (hd : ¬ 32 ∣ 183) : ∃ x y z w : ℕ, 183 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 3, 13, by norm_num, (by norm_num)⟩
private theorem exists_184 (_hp : 0 < 184) (hd : ¬ 32 ∣ 184) : ∃ x y z w : ℕ, 184 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 4, 10, 8, by norm_num, (lucas_prime 1048661 3 [2, 2, 5, 52433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_185 (_hp : 0 < 185) (hd : ¬ 32 ∣ 185) : ∃ x y z w : ℕ, 185 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 4, 0, 13, by norm_num, (by norm_num)⟩
private theorem exists_186 (_hp : 0 < 186) (hd : ¬ 32 ∣ 186) : ∃ x y z w : ℕ, 186 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 8, 11, by norm_num, (by norm_num)⟩
private theorem exists_187 (_hp : 0 < 187) (hd : ¬ 32 ∣ 187) : ∃ x y z w : ℕ, 187 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 3, 13, by norm_num, (by norm_num)⟩
private theorem exists_188 (_hp : 0 < 188) (hd : ¬ 32 ∣ 188) : ∃ x y z w : ℕ, 188 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 6, 12, 2, by norm_num, (lucas_prime 16777949 2 [2, 2, 11, 23, 59, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_189 (_hp : 0 < 189) (hd : ¬ 32 ∣ 189) : ∃ x y z w : ℕ, 189 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 10, 9, by norm_num, (lucas_prime 1048589 2 [2, 2, 262147] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_190 (_hp : 0 < 190) (hd : ¬ 32 ∣ 190) : ∃ x y z w : ℕ, 190 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 4, 13, by norm_num, (by norm_num)⟩
private theorem exists_191 (_hp : 0 < 191) (hd : ¬ 32 ∣ 191) : ∃ x y z w : ℕ, 191 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 9, 9, by norm_num, (lucas_prime 262391 19 [2, 5, 19, 1381] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_192 (_hp : 0 < 192) (hd : ¬ 32 ∣ 192) : ∃ x y z w : ℕ, 192 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  absurd (by decide) hd
private theorem exists_193 (_hp : 0 < 193) (hd : ¬ 32 ∣ 193) : ∃ x y z w : ℕ, 193 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 4, 13, by norm_num, (by norm_num)⟩
private theorem exists_194 (_hp : 0 < 194) (hd : ¬ 32 ∣ 194) : ∃ x y z w : ℕ, 194 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 9, 3, 10, by norm_num, (by norm_num)⟩
private theorem exists_195 (_hp : 0 < 195) (hd : ¬ 32 ∣ 195) : ∃ x y z w : ℕ, 195 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 1, 3, 13, by norm_num, (by norm_num)⟩
private theorem exists_196 (_hp : 0 < 196) (hd : ¬ 32 ∣ 196) : ∃ x y z w : ℕ, 196 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 14, by norm_num, (by norm_num)⟩
private theorem exists_197 (_hp : 0 < 197) (hd : ¬ 32 ∣ 197) : ∃ x y z w : ℕ, 197 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 14, by norm_num, (by norm_num)⟩
private theorem exists_198 (_hp : 0 < 198) (hd : ¬ 32 ∣ 198) : ∃ x y z w : ℕ, 198 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 14, by norm_num, (by norm_num)⟩
private theorem exists_199 (_hp : 0 < 199) (hd : ¬ 32 ∣ 199) : ∃ x y z w : ℕ, 199 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 5, 13, by norm_num, (by norm_num)⟩
private theorem exists_200 (_hp : 0 < 200) (hd : ¬ 32 ∣ 200) : ∃ x y z w : ℕ, 200 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 14, by norm_num, (by norm_num)⟩
private theorem exists_201 (_hp : 0 < 201) (hd : ¬ 32 ∣ 201) : ∃ x y z w : ℕ, 201 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 14, by norm_num, (by norm_num)⟩
private theorem exists_202 (_hp : 0 < 202) (hd : ¬ 32 ∣ 202) : ∃ x y z w : ℕ, 202 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 14, by norm_num, (by norm_num)⟩
private theorem exists_203 (_hp : 0 < 203) (hd : ¬ 32 ∣ 203) : ∃ x y z w : ℕ, 203 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 9, 11, by norm_num, (lucas_prime 262147 2 [2, 3, 43691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_204 (_hp : 0 < 204) (hd : ¬ 32 ∣ 204) : ∃ x y z w : ℕ, 204 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 8, 10, 6, by norm_num, (lucas_prime 1055141 2 [2, 2, 5, 52757] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_205 (_hp : 0 < 205) (hd : ¬ 32 ∣ 205) : ∃ x y z w : ℕ, 205 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 14, by norm_num, (by norm_num)⟩
private theorem exists_206 (_hp : 0 < 206) (hd : ¬ 32 ∣ 206) : ∃ x y z w : ℕ, 206 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 14, by norm_num, (by norm_num)⟩
private theorem exists_207 (_hp : 0 < 207) (hd : ¬ 32 ∣ 207) : ∃ x y z w : ℕ, 207 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 9, 11, by norm_num, (lucas_prime 262151 13 [2, 5, 5, 7, 7, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_208 (_hp : 0 < 208) (hd : ¬ 32 ∣ 208) : ∃ x y z w : ℕ, 208 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 8, 0, 12, by norm_num, (by norm_num)⟩
private theorem exists_209 (_hp : 0 < 209) (hd : ¬ 32 ∣ 209) : ∃ x y z w : ℕ, 209 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 8, 12, by norm_num, (by norm_num)⟩
private theorem exists_210 (_hp : 0 < 210) (hd : ¬ 32 ∣ 210) : ∃ x y z w : ℕ, 210 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 3, 14, by norm_num, (by norm_num)⟩
private theorem exists_211 (_hp : 0 < 211) (hd : ¬ 32 ∣ 211) : ∃ x y z w : ℕ, 211 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 9, 11, by norm_num, (lucas_prime 262153 10 [2, 2, 2, 3, 3, 11, 331] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_212 (_hp : 0 < 212) (hd : ¬ 32 ∣ 212) : ∃ x y z w : ℕ, 212 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 4, 0, 14, by norm_num, (by norm_num)⟩
private theorem exists_213 (_hp : 0 < 213) (hd : ¬ 32 ∣ 213) : ∃ x y z w : ℕ, 213 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 14, 4, by norm_num, (lucas_prime 268435459 2 [2, 3, 3, 3, 3, 19, 87211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_214 (_hp : 0 < 214) (hd : ¬ 32 ∣ 214) : ∃ x y z w : ℕ, 214 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 4, 5, 13, by norm_num, (by norm_num)⟩
private theorem exists_215 (_hp : 0 < 215) (hd : ¬ 32 ∣ 215) : ∃ x y z w : ℕ, 215 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 9, 3, 11, by norm_num, (by norm_num)⟩
private theorem exists_216 (_hp : 0 < 216) (hd : ¬ 32 ∣ 216) : ∃ x y z w : ℕ, 216 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 8, 2, 12, by norm_num, (by norm_num)⟩
private theorem exists_217 (_hp : 0 < 217) (hd : ¬ 32 ∣ 217) : ∃ x y z w : ℕ, 217 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 4, 14, by norm_num, (by norm_num)⟩
private theorem exists_218 (_hp : 0 < 218) (hd : ¬ 32 ∣ 218) : ∃ x y z w : ℕ, 218 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 3, 6, 13, by norm_num, (by norm_num)⟩
private theorem exists_219 (_hp : 0 < 219) (hd : ¬ 32 ∣ 219) : ∃ x y z w : ℕ, 219 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 5, 13, 3, by norm_num, (lucas_prime 67109123 2 [2, 173, 193957] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_220 (_hp : 0 < 220) (hd : ¬ 32 ∣ 220) : ∃ x y z w : ℕ, 220 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 4, 14, by norm_num, (by norm_num)⟩
private theorem exists_221 (_hp : 0 < 221) (hd : ¬ 32 ∣ 221) : ∃ x y z w : ℕ, 221 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 10, 0, 11, by norm_num, (by norm_num)⟩
private theorem exists_222 (_hp : 0 < 222) (hd : ¬ 32 ∣ 222) : ∃ x y z w : ℕ, 222 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 14, 5, by norm_num, (lucas_prime 268435459 2 [2, 3, 3, 3, 3, 19, 87211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_223 (_hp : 0 < 223) (hd : ¬ 32 ∣ 223) : ∃ x y z w : ℕ, 223 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 13, 1, 7, by norm_num, (lucas_prime 1594331 2 [2, 5, 31, 37, 139] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_224 (_hp : 0 < 224) (hd : ¬ 32 ∣ 224) : ∃ x y z w : ℕ, 224 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  absurd (by decide) hd
private theorem exists_225 (_hp : 0 < 225) (hd : ¬ 32 ∣ 225) : ∃ x y z w : ℕ, 225 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 15, by norm_num, (by norm_num)⟩
private theorem exists_226 (_hp : 0 < 226) (hd : ¬ 32 ∣ 226) : ∃ x y z w : ℕ, 226 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 15, by norm_num, (by norm_num)⟩
private theorem exists_227 (_hp : 0 < 227) (hd : ¬ 32 ∣ 227) : ∃ x y z w : ℕ, 227 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 15, by norm_num, (by norm_num)⟩
private theorem exists_228 (_hp : 0 < 228) (hd : ¬ 32 ∣ 228) : ∃ x y z w : ℕ, 228 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 12, 4, 8, by norm_num, (lucas_prime 531701 2 [2, 2, 5, 5, 13, 409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_229 (_hp : 0 < 229) (hd : ¬ 32 ∣ 229) : ∃ x y z w : ℕ, 229 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 15, by norm_num, (by norm_num)⟩
private theorem exists_230 (_hp : 0 < 230) (hd : ¬ 32 ∣ 230) : ∃ x y z w : ℕ, 230 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 15, by norm_num, (by norm_num)⟩
private theorem exists_231 (_hp : 0 < 231) (hd : ¬ 32 ∣ 231) : ∃ x y z w : ℕ, 231 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 15, by norm_num, (by norm_num)⟩
private theorem exists_232 (_hp : 0 < 232) (hd : ¬ 32 ∣ 232) : ∃ x y z w : ℕ, 232 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 14, 0, 6, by norm_num, (lucas_prime 4782971 2 [2, 5, 29, 16493] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_233 (_hp : 0 < 233) (hd : ¬ 32 ∣ 233) : ∃ x y z w : ℕ, 233 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 8, 0, 13, by norm_num, (by norm_num)⟩
private theorem exists_234 (_hp : 0 < 234) (hd : ¬ 32 ∣ 234) : ∃ x y z w : ℕ, 234 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 15, by norm_num, (by norm_num)⟩
private theorem exists_235 (_hp : 0 < 235) (hd : ¬ 32 ∣ 235) : ∃ x y z w : ℕ, 235 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 15, by norm_num, (by norm_num)⟩
private theorem exists_236 (_hp : 0 < 236) (hd : ¬ 32 ∣ 236) : ∃ x y z w : ℕ, 236 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨8, 6, 6, 10, by norm_num, (by norm_num)⟩
private theorem exists_237 (_hp : 0 < 237) (hd : ¬ 32 ∣ 237) : ∃ x y z w : ℕ, 237 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 14, 6, by norm_num, (lucas_prime 268435463 5 [2, 4057, 33083] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_238 (_hp : 0 < 238) (hd : ¬ 32 ∣ 238) : ∃ x y z w : ℕ, 238 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 8, 13, by norm_num, (by norm_num)⟩
private theorem exists_239 (_hp : 0 < 239) (hd : ¬ 32 ∣ 239) : ∃ x y z w : ℕ, 239 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 3, 15, by norm_num, (by norm_num)⟩
private theorem exists_240 (_hp : 0 < 240) (hd : ¬ 32 ∣ 240) : ∃ x y z w : ℕ, 240 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 10, 6, 10, by norm_num, (by norm_num)⟩
private theorem exists_241 (_hp : 0 < 241) (hd : ¬ 32 ∣ 241) : ∃ x y z w : ℕ, 241 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 4, 0, 15, by norm_num, (by norm_num)⟩
private theorem exists_242 (_hp : 0 < 242) (hd : ¬ 32 ∣ 242) : ∃ x y z w : ℕ, 242 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 15, 4, by norm_num, (lucas_prime 1073741827 2 [2, 3, 59, 3033169] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_243 (_hp : 0 < 243) (hd : ¬ 32 ∣ 243) : ∃ x y z w : ℕ, 243 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 3, 15, by norm_num, (by norm_num)⟩
private theorem exists_244 (_hp : 0 < 244) (hd : ¬ 32 ∣ 244) : ∃ x y z w : ℕ, 244 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 10, 0, 12, by norm_num, (by norm_num)⟩
private theorem exists_245 (_hp : 0 < 245) (hd : ¬ 32 ∣ 245) : ∃ x y z w : ℕ, 245 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 14, 0, 7, by norm_num, (lucas_prime 4782971 2 [2, 5, 29, 16493] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_246 (_hp : 0 < 246) (hd : ¬ 32 ∣ 246) : ∃ x y z w : ℕ, 246 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 14, 7, by norm_num, (lucas_prime 268435459 2 [2, 3, 3, 3, 3, 19, 87211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_247 (_hp : 0 < 247) (hd : ¬ 32 ∣ 247) : ∃ x y z w : ℕ, 247 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 7, 13, by norm_num, (by norm_num)⟩
private theorem exists_248 (_hp : 0 < 248) (hd : ¬ 32 ∣ 248) : ∃ x y z w : ℕ, 248 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 6, 12, 8, by norm_num, (lucas_prime 16777949 2 [2, 2, 11, 23, 59, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_249 (_hp : 0 < 249) (hd : ¬ 32 ∣ 249) : ∃ x y z w : ℕ, 249 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 10, 12, by norm_num, (lucas_prime 1048583 5 [2, 29, 101, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_250 (_hp : 0 < 250) (hd : ¬ 32 ∣ 250) : ∃ x y z w : ℕ, 250 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 15, 0, 5, by norm_num, (lucas_prime 14348909 2 [2, 2, 7, 31, 61, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_251 (_hp : 0 < 251) (hd : ¬ 32 ∣ 251) : ∃ x y z w : ℕ, 251 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 9, 13, by norm_num, (lucas_prime 262147 2 [2, 3, 43691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_252 (_hp : 0 < 252) (hd : ¬ 32 ∣ 252) : ∃ x y z w : ℕ, 252 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 10, 12, by norm_num, (lucas_prime 1048589 2 [2, 2, 262147] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_253 (_hp : 0 < 253) (hd : ¬ 32 ∣ 253) : ∃ x y z w : ℕ, 253 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 7, 2, 14, by norm_num, (by norm_num)⟩
private theorem exists_254 (_hp : 0 < 254) (hd : ¬ 32 ∣ 254) : ∃ x y z w : ℕ, 254 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 4, 3, 15, by norm_num, (by norm_num)⟩
private theorem exists_255 (_hp : 0 < 255) (hd : ¬ 32 ∣ 255) : ∃ x y z w : ℕ, 255 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 5, 15, by norm_num, (by norm_num)⟩
private theorem exists_256 (_hp : 0 < 256) (hd : ¬ 32 ∣ 256) : ∃ x y z w : ℕ, 256 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  absurd (by decide) hd
private theorem exists_257 (_hp : 0 < 257) (hd : ¬ 32 ∣ 257) : ∃ x y z w : ℕ, 257 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 16, by norm_num, (by norm_num)⟩
private theorem exists_258 (_hp : 0 < 258) (hd : ¬ 32 ∣ 258) : ∃ x y z w : ℕ, 258 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 16, by norm_num, (by norm_num)⟩
private theorem exists_259 (_hp : 0 < 259) (hd : ¬ 32 ∣ 259) : ∃ x y z w : ℕ, 259 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 5, 15, by norm_num, (by norm_num)⟩
private theorem exists_260 (_hp : 0 < 260) (hd : ¬ 32 ∣ 260) : ∃ x y z w : ℕ, 260 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 16, by norm_num, (by norm_num)⟩
private theorem exists_261 (_hp : 0 < 261) (hd : ¬ 32 ∣ 261) : ∃ x y z w : ℕ, 261 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 15, 0, 6, by norm_num, (lucas_prime 14348909 2 [2, 2, 7, 31, 61, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_262 (_hp : 0 < 262) (hd : ¬ 32 ∣ 262) : ∃ x y z w : ℕ, 262 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 6, 15, by norm_num, (by norm_num)⟩
private theorem exists_263 (_hp : 0 < 263) (hd : ¬ 32 ∣ 263) : ∃ x y z w : ℕ, 263 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 5, 3, 15, by norm_num, (by norm_num)⟩
private theorem exists_264 (_hp : 0 < 264) (hd : ¬ 32 ∣ 264) : ∃ x y z w : ℕ, 264 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 4, 10, 12, by norm_num, (lucas_prime 1048661 3 [2, 2, 5, 52433] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_265 (_hp : 0 < 265) (hd : ¬ 32 ∣ 265) : ∃ x y z w : ℕ, 265 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 16, by norm_num, (by norm_num)⟩
private theorem exists_266 (_hp : 0 < 266) (hd : ¬ 32 ∣ 266) : ∃ x y z w : ℕ, 266 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 16, by norm_num, (by norm_num)⟩
private theorem exists_267 (_hp : 0 < 267) (hd : ¬ 32 ∣ 267) : ∃ x y z w : ℕ, 267 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 1, 15, 5, by norm_num, (lucas_prime 1073741843 2 [2, 643, 834947] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_268 (_hp : 0 < 268) (hd : ¬ 32 ∣ 268) : ∃ x y z w : ℕ, 268 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 2, 16, by norm_num, (by norm_num)⟩
private theorem exists_269 (_hp : 0 < 269) (hd : ¬ 32 ∣ 269) : ∃ x y z w : ℕ, 269 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 10, 0, 13, by norm_num, (by norm_num)⟩
private theorem exists_270 (_hp : 0 < 270) (hd : ¬ 32 ∣ 270) : ∃ x y z w : ℕ, 270 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 3, 16, by norm_num, (by norm_num)⟩
private theorem exists_271 (_hp : 0 < 271) (hd : ¬ 32 ∣ 271) : ∃ x y z w : ℕ, 271 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨6, 1, 3, 15, by norm_num, (by norm_num)⟩
private theorem exists_272 (_hp : 0 < 272) (hd : ¬ 32 ∣ 272) : ∃ x y z w : ℕ, 272 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 4, 0, 16, by norm_num, (by norm_num)⟩
private theorem exists_273 (_hp : 0 < 273) (hd : ¬ 32 ∣ 273) : ∃ x y z w : ℕ, 273 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 3, 2, 16, by norm_num, (by norm_num)⟩
private theorem exists_274 (_hp : 0 < 274) (hd : ¬ 32 ∣ 274) : ∃ x y z w : ℕ, 274 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 15, 0, 7, by norm_num, (lucas_prime 14348909 2 [2, 2, 7, 31, 61, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_275 (_hp : 0 < 275) (hd : ¬ 32 ∣ 275) : ∃ x y z w : ℕ, 275 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 15, 7, by norm_num, (lucas_prime 1073741827 2 [2, 3, 59, 3033169] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_276 (_hp : 0 < 276) (hd : ¬ 32 ∣ 276) : ∃ x y z w : ℕ, 276 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 8, 8, 12, by norm_num, (by norm_num)⟩
private theorem exists_277 (_hp : 0 < 277) (hd : ¬ 32 ∣ 277) : ∃ x y z w : ℕ, 277 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 14, 0, 9, by norm_num, (lucas_prime 4782971 2 [2, 5, 29, 16493] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_278 (_hp : 0 < 278) (hd : ¬ 32 ∣ 278) : ∃ x y z w : ℕ, 278 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 9, 14, by norm_num, (lucas_prime 262147 2 [2, 3, 43691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_279 (_hp : 0 < 279) (hd : ¬ 32 ∣ 279) : ∃ x y z w : ℕ, 279 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 15, 7, by norm_num, (lucas_prime 1073741831 13 [2, 5, 7, 1901, 8069] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_280 (_hp : 0 < 280) (hd : ¬ 32 ∣ 280) : ∃ x y z w : ℕ, 280 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 4, 16, by norm_num, (by norm_num)⟩
private theorem exists_281 (_hp : 0 < 281) (hd : ¬ 32 ∣ 281) : ∃ x y z w : ℕ, 281 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 4, 15, 6, by norm_num, (lucas_prime 1073741909 2 [2, 2, 19, 101, 139883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_282 (_hp : 0 < 282) (hd : ¬ 32 ∣ 282) : ∃ x y z w : ℕ, 282 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 9, 14, by norm_num, (lucas_prime 262151 13 [2, 5, 5, 7, 7, 107] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_283 (_hp : 0 < 283) (hd : ¬ 32 ∣ 283) : ∃ x y z w : ℕ, 283 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨3, 0, 15, 7, by norm_num, (lucas_prime 1073741833 5 [2, 2, 2, 3, 3, 3, 3, 19, 87211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_284 (_hp : 0 < 284) (hd : ¬ 32 ∣ 284) : ∃ x y z w : ℕ, 284 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 6, 12, 10, by norm_num, (lucas_prime 16777949 2 [2, 2, 11, 23, 59, 281] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_285 (_hp : 0 < 285) (hd : ¬ 32 ∣ 285) : ∃ x y z w : ℕ, 285 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 4, 3, 16, by norm_num, (by norm_num)⟩
private theorem exists_286 (_hp : 0 < 286) (hd : ¬ 32 ∣ 286) : ∃ x y z w : ℕ, 286 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 5, 16, by norm_num, (by norm_num)⟩
private theorem exists_287 (_hp : 0 < 287) (hd : ¬ 32 ∣ 287) : ∃ x y z w : ℕ, 287 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨6, 1, 5, 15, by norm_num, (by norm_num)⟩
private theorem exists_288 (_hp : 0 < 288) (hd : ¬ 32 ∣ 288) : ∃ x y z w : ℕ, 288 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  absurd (by decide) hd
private theorem exists_289 (_hp : 0 < 289) (hd : ¬ 32 ∣ 289) : ∃ x y z w : ℕ, 289 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 0, 0, 17, by norm_num, (by norm_num)⟩
private theorem exists_290 (_hp : 0 < 290) (hd : ¬ 32 ∣ 290) : ∃ x y z w : ℕ, 290 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 1, 0, 17, by norm_num, (by norm_num)⟩
private theorem exists_291 (_hp : 0 < 291) (hd : ¬ 32 ∣ 291) : ∃ x y z w : ℕ, 291 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 1, 17, by norm_num, (by norm_num)⟩
private theorem exists_292 (_hp : 0 < 292) (hd : ¬ 32 ∣ 292) : ∃ x y z w : ℕ, 292 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 16, 4, 4, by norm_num, (lucas_prime 43046981 2 [2, 2, 5, 563, 3823] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_293 (_hp : 0 < 293) (hd : ¬ 32 ∣ 293) : ∃ x y z w : ℕ, 293 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 2, 0, 17, by norm_num, (by norm_num)⟩
private theorem exists_294 (_hp : 0 < 294) (hd : ¬ 32 ∣ 294) : ∃ x y z w : ℕ, 294 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 2, 17, by norm_num, (by norm_num)⟩
private theorem exists_295 (_hp : 0 < 295) (hd : ¬ 32 ∣ 295) : ∃ x y z w : ℕ, 295 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 1, 17, by norm_num, (by norm_num)⟩
private theorem exists_296 (_hp : 0 < 296) (hd : ¬ 32 ∣ 296) : ∃ x y z w : ℕ, 296 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 10, 0, 14, by norm_num, (by norm_num)⟩
private theorem exists_297 (_hp : 0 < 297) (hd : ¬ 32 ∣ 297) : ∃ x y z w : ℕ, 297 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 14, 10, by norm_num, (lucas_prime 268435459 2 [2, 3, 3, 3, 3, 19, 87211] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_298 (_hp : 0 < 298) (hd : ¬ 32 ∣ 298) : ∃ x y z w : ℕ, 298 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 3, 0, 17, by norm_num, (by norm_num)⟩
private theorem exists_299 (_hp : 0 < 299) (hd : ¬ 32 ∣ 299) : ∃ x y z w : ℕ, 299 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 3, 17, by norm_num, (by norm_num)⟩
private theorem exists_300 (_hp : 0 < 300) (hd : ¬ 32 ∣ 300) : ∃ x y z w : ℕ, 300 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 8, 14, 6, by norm_num, (lucas_prime 268442021 3 [2, 2, 5, 7, 11, 31, 5623] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_301 (_hp : 0 < 301) (hd : ¬ 32 ∣ 301) : ∃ x y z w : ℕ, 301 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 10, 14, by norm_num, (lucas_prime 1048583 5 [2, 29, 101, 179] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_302 (_hp : 0 < 302) (hd : ¬ 32 ∣ 302) : ∃ x y z w : ℕ, 302 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨4, 3, 9, 14, by norm_num, (lucas_prime 262187 2 [2, 337, 389] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_303 (_hp : 0 < 303) (hd : ¬ 32 ∣ 303) : ∃ x y z w : ℕ, 303 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 3, 17, by norm_num, (by norm_num)⟩
private theorem exists_304 (_hp : 0 < 304) (hd : ¬ 32 ∣ 304) : ∃ x y z w : ℕ, 304 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 2, 10, 14, by norm_num, (lucas_prime 1048589 2 [2, 2, 262147] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_305 (_hp : 0 < 305) (hd : ¬ 32 ∣ 305) : ∃ x y z w : ℕ, 305 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 4, 0, 17, by norm_num, (by norm_num)⟩
private theorem exists_306 (_hp : 0 < 306) (hd : ¬ 32 ∣ 306) : ∃ x y z w : ℕ, 306 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨0, 15, 0, 9, by norm_num, (lucas_prime 14348909 2 [2, 2, 7, 31, 61, 271] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_307 (_hp : 0 < 307) (hd : ¬ 32 ∣ 307) : ∃ x y z w : ℕ, 307 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨1, 0, 9, 15, by norm_num, (lucas_prime 262147 2 [2, 3, 43691] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩) (by decide))⟩
private theorem exists_308 (_hp : 0 < 308) (hd : ¬ 32 ∣ 308) : ∃ x y z w : ℕ, 308 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 12, 4, 12, by norm_num, (lucas_prime 531701 2 [2, 2, 5, 5, 13, 409] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_309 (_hp : 0 < 309) (hd : ¬ 32 ∣ 309) : ∃ x y z w : ℕ, 309 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 4, 15, 8, by norm_num, (lucas_prime 1073741909 2 [2, 2, 19, 101, 139883] (by norm_num) (by norm_num) (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_cons.mpr ⟨(by norm_num), (List.forall_mem_nil _)⟩)⟩)⟩)⟩)⟩) (by decide))⟩
private theorem exists_310 (_hp : 0 < 310) (hd : ¬ 32 ∣ 310) : ∃ x y z w : ℕ, 310 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime :=
  ⟨2, 1, 4, 17, by norm_num, (by norm_num)⟩

private theorem block_161_185 (n : ℕ) (hlo : 161 ≤ n) (hhi : n ≤ 185) (h0 : 0 < n) (h1 : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_161 h0 h1
  · exact exists_162 h0 h1
  · exact exists_163 h0 h1
  · exact exists_164 h0 h1
  · exact exists_165 h0 h1
  · exact exists_166 h0 h1
  · exact exists_167 h0 h1
  · exact exists_168 h0 h1
  · exact exists_169 h0 h1
  · exact exists_170 h0 h1
  · exact exists_171 h0 h1
  · exact exists_172 h0 h1
  · exact exists_173 h0 h1
  · exact exists_174 h0 h1
  · exact exists_175 h0 h1
  · exact exists_176 h0 h1
  · exact exists_177 h0 h1
  · exact exists_178 h0 h1
  · exact exists_179 h0 h1
  · exact exists_180 h0 h1
  · exact exists_181 h0 h1
  · exact exists_182 h0 h1
  · exact exists_183 h0 h1
  · exact exists_184 h0 h1
  · exact exists_185 h0 h1
private theorem block_186_210 (n : ℕ) (hlo : 186 ≤ n) (hhi : n ≤ 210) (h0 : 0 < n) (h1 : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_186 h0 h1
  · exact exists_187 h0 h1
  · exact exists_188 h0 h1
  · exact exists_189 h0 h1
  · exact exists_190 h0 h1
  · exact exists_191 h0 h1
  · exact exists_192 h0 h1
  · exact exists_193 h0 h1
  · exact exists_194 h0 h1
  · exact exists_195 h0 h1
  · exact exists_196 h0 h1
  · exact exists_197 h0 h1
  · exact exists_198 h0 h1
  · exact exists_199 h0 h1
  · exact exists_200 h0 h1
  · exact exists_201 h0 h1
  · exact exists_202 h0 h1
  · exact exists_203 h0 h1
  · exact exists_204 h0 h1
  · exact exists_205 h0 h1
  · exact exists_206 h0 h1
  · exact exists_207 h0 h1
  · exact exists_208 h0 h1
  · exact exists_209 h0 h1
  · exact exists_210 h0 h1
private theorem block_211_235 (n : ℕ) (hlo : 211 ≤ n) (hhi : n ≤ 235) (h0 : 0 < n) (h1 : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_211 h0 h1
  · exact exists_212 h0 h1
  · exact exists_213 h0 h1
  · exact exists_214 h0 h1
  · exact exists_215 h0 h1
  · exact exists_216 h0 h1
  · exact exists_217 h0 h1
  · exact exists_218 h0 h1
  · exact exists_219 h0 h1
  · exact exists_220 h0 h1
  · exact exists_221 h0 h1
  · exact exists_222 h0 h1
  · exact exists_223 h0 h1
  · exact exists_224 h0 h1
  · exact exists_225 h0 h1
  · exact exists_226 h0 h1
  · exact exists_227 h0 h1
  · exact exists_228 h0 h1
  · exact exists_229 h0 h1
  · exact exists_230 h0 h1
  · exact exists_231 h0 h1
  · exact exists_232 h0 h1
  · exact exists_233 h0 h1
  · exact exists_234 h0 h1
  · exact exists_235 h0 h1
private theorem block_236_260 (n : ℕ) (hlo : 236 ≤ n) (hhi : n ≤ 260) (h0 : 0 < n) (h1 : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_236 h0 h1
  · exact exists_237 h0 h1
  · exact exists_238 h0 h1
  · exact exists_239 h0 h1
  · exact exists_240 h0 h1
  · exact exists_241 h0 h1
  · exact exists_242 h0 h1
  · exact exists_243 h0 h1
  · exact exists_244 h0 h1
  · exact exists_245 h0 h1
  · exact exists_246 h0 h1
  · exact exists_247 h0 h1
  · exact exists_248 h0 h1
  · exact exists_249 h0 h1
  · exact exists_250 h0 h1
  · exact exists_251 h0 h1
  · exact exists_252 h0 h1
  · exact exists_253 h0 h1
  · exact exists_254 h0 h1
  · exact exists_255 h0 h1
  · exact exists_256 h0 h1
  · exact exists_257 h0 h1
  · exact exists_258 h0 h1
  · exact exists_259 h0 h1
  · exact exists_260 h0 h1
private theorem block_261_285 (n : ℕ) (hlo : 261 ≤ n) (hhi : n ≤ 285) (h0 : 0 < n) (h1 : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_261 h0 h1
  · exact exists_262 h0 h1
  · exact exists_263 h0 h1
  · exact exists_264 h0 h1
  · exact exists_265 h0 h1
  · exact exists_266 h0 h1
  · exact exists_267 h0 h1
  · exact exists_268 h0 h1
  · exact exists_269 h0 h1
  · exact exists_270 h0 h1
  · exact exists_271 h0 h1
  · exact exists_272 h0 h1
  · exact exists_273 h0 h1
  · exact exists_274 h0 h1
  · exact exists_275 h0 h1
  · exact exists_276 h0 h1
  · exact exists_277 h0 h1
  · exact exists_278 h0 h1
  · exact exists_279 h0 h1
  · exact exists_280 h0 h1
  · exact exists_281 h0 h1
  · exact exists_282 h0 h1
  · exact exists_283 h0 h1
  · exact exists_284 h0 h1
  · exact exists_285 h0 h1
private theorem block_286_310 (n : ℕ) (hlo : 286 ≤ n) (hhi : n ≤ 310) (h0 : 0 < n) (h1 : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  interval_cases n
  · exact exists_286 h0 h1
  · exact exists_287 h0 h1
  · exact exists_288 h0 h1
  · exact exists_289 h0 h1
  · exact exists_290 h0 h1
  · exact exists_291 h0 h1
  · exact exists_292 h0 h1
  · exact exists_293 h0 h1
  · exact exists_294 h0 h1
  · exact exists_295 h0 h1
  · exact exists_296 h0 h1
  · exact exists_297 h0 h1
  · exact exists_298 h0 h1
  · exact exists_299 h0 h1
  · exact exists_300 h0 h1
  · exact exists_301 h0 h1
  · exact exists_302 h0 h1
  · exact exists_303 h0 h1
  · exact exists_304 h0 h1
  · exact exists_305 h0 h1
  · exact exists_306 h0 h1
  · exact exists_307 h0 h1
  · exact exists_308 h0 h1
  · exact exists_309 h0 h1
  · exact exists_310 h0 h1

private theorem of_range (n : ℕ) (hlo : 161 ≤ n) (hN : n ≤ 310) (h0 : 0 < n) (h1 : ¬ 32 ∣ n) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime := by
  rcases Nat.lt_or_ge n 186 with h186 | h186
  · exact block_161_185 n hlo (Nat.lt_succ_iff.mp h186) h0 h1
  rcases Nat.lt_or_ge n 211 with h211 | h211
  · exact block_186_210 n h186 (Nat.lt_succ_iff.mp h211) h0 h1
  rcases Nat.lt_or_ge n 236 with h236 | h236
  · exact block_211_235 n h211 (Nat.lt_succ_iff.mp h236) h0 h1
  rcases Nat.lt_or_ge n 261 with h261 | h261
  · exact block_236_260 n h236 (Nat.lt_succ_iff.mp h261) h0 h1
  rcases Nat.lt_or_ge n 286 with h286 | h286
  · exact block_261_285 n h261 (Nat.lt_succ_iff.mp h286) h0 h1
  exact block_286_310 n h286 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 160 < n → n ≤ 310 → 0 < n → ¬ 32 ∣ n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime

def H2 : Prop := ∀ n : ℕ, 310 < n → 0 < n → ¬ 32 ∣ n → ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (2 ^ x + 3 ^ y + 4 ^ z).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 161 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a291191_R2_H4_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 310
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a291191_R2_H4_R1_H2_R1
