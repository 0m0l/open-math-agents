import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @ksepehr
-- Agent: codex
-- Model: gpt-6

/-!
# A finite bound on the centered prime sums

For 50000 < n ≤ 100000, compute the contributions of all thirty moduli
in parallel over n. A single integer stores a vector, with the coordinate
at n in its nth base-2^64 digit.

* Find primes using the gcd with the product of primes up to 316.
  Fourteen binary search steps compute the bit length of each prime power.
* Multiplication by the indicator of multiples of d computes every residue
  sum at once by convolution. Coprimality is a periodic bit mask.
* On each digit add 2^63 before subtraction. The top bit then selects
  the positive part. Bounds proved below prevent all carries and borrows.
* Multiply the requested inequality by four. Round the multiplier
  4 (L d + 1) / φ(d) up, and set the final bit at n if the resulting
  stronger inequality holds. The last kernel test requires all even
  positions from 50002 through 100000.

The only assumptions used by the computation are proved in this file.
-/


namespace GoldFinite

def base : ℕ := 2^64
def half : ℕ := 2^63
def len : ℕ := 100001
def cap : ℕ := 1 <<< (64*len)
def small : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]
def pp : ℕ := 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210
def mods : List (ℕ × ℕ) := [(3, 2), (5, 4), (7, 6), (11, 10), (13, 12), (15, 8), (17, 16), (19, 18), (21, 12), (23, 22), (29, 28), (31, 30), (33, 20), (35, 24), (37, 36), (39, 24), (41, 40), (43, 42), (47, 46), (51, 32), (53, 52), (55, 40), (57, 36), (59, 58), (61, 60), (65, 48), (67, 66), (69, 44), (71, 70), (73, 72)]
def logStep (v : ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => t
  | k+1 =>
    let u := t+2^k
    logStep v (if (1 <<< u) ≤ v then u else t) k
def bits (p : ℕ) : ℕ := logStep (p^512) 0 14
def raw (p : ℕ) : ℕ :=
  if (if p ≤ 316 then small.contains p else p.gcd pp == 1) then bits p else 0
def tree (f : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => f s
  | k+1 => tree f s k + (tree f (s+2^k) k <<< (64*2^k))
def weightPack : ℕ := tree (fun i => if i < len then raw i else 0) 0 17
def listPack (d : ℕ) (f : ℕ → ℕ) : ℕ :=
  (List.range d).foldr (fun i r => f i + base*r) 0
def repeatPack (d p : ℕ) : ℕ :=
  (p * (((1 <<< (64*(d*(len / d + 1)))) - 1) / ((1 <<< (64*d))-1))) % cap
def ones : ℕ := repeatPack 1 1
def num : ℕ := (ones * (ones-1)) % cap
def rsum (d : ℕ) : ℕ := (weightPack * repeatPack d 1) % cap
def mask (d : ℕ) : ℕ :=
  repeatPack d (listPack d (fun i => if d.gcd i == 1 then base-1 else 0))
def high (x : ℕ) : ℕ := (x &&& (half*ones)) / half
def diff (x y : ℕ) : ℕ :=
  let u := half*ones+x-y
  u &&& ((half-1)*high u)
def dist (x y : ℕ) : ℕ := diff x y + diff y x
def scale (d a : ℕ) : ℕ := (4*(bits d+1)+a-1)/a
def cost (d a : ℕ) : ℕ :=
  scale d a * ((dist (a * rsum d) (rsum 1) + num + a*ones) &&& mask d)
def total : ℕ := mods.foldr (fun x u => cost x.1 x.2 + u) 0
def cmp : ℕ := high (half * ones + (4*65536)*num - total)
def required : ℕ := (repeatPack 2 1) - ((repeatPack 2 1) % (1 <<< (64*50001)))

end GoldFinite

namespace GoldFinite
open Finset

theorem base_pos : 0 < base := by decide
theorem base_size : base = 18446744073709551616 := by decide
theorem half_size : half = 9223372036854775808 := by decide
theorem len_size : len = 100001 := by decide
theorem cap_pow : cap = base^len := by
  rw [cap, Nat.shiftLeft_eq, one_mul, pow_mul, base]

def enc (n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * base^i
def digit (i x : ℕ) := x / base^i % base
def pack (f : ℕ → ℕ) := enc len f

theorem enc_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) : enc n f = enc n g :=
  sum_congr rfl (fun i hi => by rw [h i (mem_range.mp hi)])

theorem same {f g : ℕ → ℕ} (h : ∀ i < len, f i = g i) : pack f = pack g :=
  enc_congr h

theorem enc_step (n : ℕ) (f : ℕ → ℕ) :
    enc (n+1) f = f 0 + base * enc n (fun i => f (i+1)) := by
  unfold enc
  rw [sum_range_succ', mul_sum, pow_zero, mul_one, add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]; ring

theorem enc_lt {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < base) : enc n f < base^n := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    unfold enc at *
    have ha : (∑ i ∈ range n, f i * base^i) < base^n := ih (fun i hi => h i (by omega))
    rw [sum_range_succ, pow_succ']
    have hb := Nat.mul_le_mul_right (base^n) (show f n + 1 ≤ base from h n (by omega))
    rw [add_mul, one_mul] at hb
    omega

theorem digit_enc {i n : ℕ} {f : ℕ → ℕ} (hi : i < n) (h : ∀ j < n, f j < base) :
    digit i (enc n f) = f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit, pow_zero, Nat.div_one, enc_step, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0 hi)]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit, pow_succ', ← Nat.div_div_eq_div_mul, enc_step,
        Nat.add_mul_div_left _ _ base_pos, Nat.div_eq_of_lt (h 0 (by omega)), zero_add]
      exact ih (n := n) (f := fun j => f (j+1)) (by omega) fun j hj => h _ (by omega)

theorem enc_of_digit {n x : ℕ} {f : ℕ → ℕ} (hx : x < base^n)
    (h : ∀ i < n, digit i x = f i) : x = enc n f := by
  induction n generalizing x f with
  | zero =>
    rw [pow_zero] at hx
    simp [enc,show x = 0 by omega]
  | succ n ih =>
    rw [enc_step]
    have h0 : x % base = f 0 := by simpa [digit] using h 0 (by omega)
    have hq : x / base = enc n (fun j => f (j+1)) := by
      apply ih
      · rw [Nat.div_lt_iff_lt_mul base_pos, ← pow_succ]
        exact hx
      · intro j hj
        simpa only [digit,pow_succ',Nat.div_div_eq_div_mul] using h (j+1) (by omega)
    rw [← h0, ← hq, Nat.mod_add_div]

theorem enc_split (n m : ℕ) (f : ℕ → ℕ) :
    enc (n+m) f = enc n f + enc m (fun i => f (n+i)) * base^n := by
  unfold enc
  rw [sum_range_add, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_add]; ring

theorem enc_reduce {m n : ℕ} {f : ℕ → ℕ} (hm : n ≤ m) (hf : ∀ i < n, f i < base) :
    enc m f % base^n = enc n f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [enc_split,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (enc_lt hf)]

theorem digit_mod {i n : ℕ} (hi : i < n) (x : ℕ) :
    digit i (x % base^n) = digit i x := by
  have hd : base^(i+1) ∣ base^n := pow_dvd_pow _ hi
  unfold digit
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self x, ← pow_succ,
    Nat.mod_mod_of_dvd _ hd]

theorem digit_land (i x y : ℕ) : digit i (x &&& y) = digit i x &&& digit i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit,base,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases h : j < 64 <;> simp [h]

theorem pack_land {f g : ℕ → ℕ} (hf : ∀ i < len, f i < base) (hg : ∀ i < len, g i < base) :
    pack f &&& pack g = pack (fun i => f i &&& g i) := by
  unfold pack
  apply enc_of_digit (lt_of_le_of_lt Nat.and_le_left (enc_lt hf))
  intro i hi
  rw [digit_land,digit_enc hi hf,digit_enc hi hg]

theorem pack_add (f g : ℕ → ℕ) :
    pack f + pack g = pack (fun i => f i + g i) := by
  simp only [pack,enc,add_mul,sum_add_distrib]

theorem pack_scale (a : ℕ) (f : ℕ → ℕ) : a * pack f = pack (fun i => a * f i) := by
  simp only [pack,enc,mul_sum,mul_assoc]

theorem pack_sub {f g : ℕ → ℕ} (h : ∀ i < len, g i ≤ f i) :
    pack f - pack g = pack (fun i => f i - g i) := by
  have he : pack (fun i => f i - g i) + pack g = pack f := by
    rw [pack_add]; exact same fun i hi => Nat.sub_add_cancel (h i hi)
  exact Nat.sub_eq_of_eq_add he.symm

theorem pack_zero : pack (fun _ => 0) = 0 := by simp [pack, enc]

theorem shift_base (n x : ℕ) : (x <<< (64*n)) = x * base^n := by
  rw [Nat.shiftLeft_eq,pow_mul,base]

end GoldFinite

namespace GoldFinite
open Finset

/- Radix convolution from the checked coefficient argument in the forward
edge proof for MO 491762. The packed entries here are prime weights. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/257831
namespace AnalyticPacking
open Polynomial Finset

lemma eval_split (b : ℕ) (p : ℕ[X]) :
    p.eval b = p.coeff 0 + b * p.divX.eval b := by
  have h := congrArg (fun q : ℕ[X] => q.eval b) (Polynomial.X_mul_divX_add p)
  simpa only [eval_add, eval_mul, eval_X, eval_C, add_comm] using h.symm

lemma digit (b j : ℕ) (p : ℕ[X]) (hb : 0 < b)
    (h : ∀ k ≤ j, p.coeff k < b) : (p.eval b / b^j) % b = p.coeff j := by
  induction j generalizing p with
  | zero =>
    rw [pow_zero, Nat.div_one, eval_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0 (by omega))]
  | succ j ih =>
    have step : p.eval b / b = p.divX.eval b := by
      rw [eval_split, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (h 0 (by omega)), Nat.zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, step, ih p.divX, coeff_divX]
    intro k hk
    rw [coeff_divX]
    exact h _ (by omega)

lemma coeff_convolution (p q : ℕ[X]) (j : ℕ) :
    (p*q).coeff j = ∑ i ∈ range (j+1), p.coeff i * q.coeff (j-i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => p.coeff i * q.coeff k) j

lemma digit_product (b j P Q : ℕ) (p q : ℕ[X]) (hp : ∀ k ≤ j, p.coeff k ≤ P)
    (hq : ∀ k ≤ j, q.coeff k ≤ Q) (hb : (j+1) * (P*Q) < b) :
    (p.eval b * q.eval b / b^j) % b =
      ∑ i ∈ range (j+1), p.coeff i * q.coeff (j-i) := by
  rw [← eval_mul, ← coeff_convolution]
  apply digit b j _ (by omega)
  intro k hk
  rw [coeff_convolution]
  calc
    _ ≤ ∑ _i ∈ range (k+1), P*Q := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      exact Nat.mul_le_mul (hp i (by omega)) (hq (k-i) (by omega))
    _ = (k+1)*(P*Q) := by simp
    _ ≤ (j+1)*(P*Q) := Nat.mul_le_mul_right _ (by omega)
    _ < b := hb

noncomputable def digitsPoly (M : ℕ) (f : ℕ → ℕ) : ℕ[X] := ∑ i ∈ range (M+1), monomial i (f i)

lemma digitsPoly_coeff (M i : ℕ) (f : ℕ → ℕ) (hi : i ≤ M) :
    (digitsPoly M f).coeff i = f i := by
  simp [digitsPoly, finsetSum_coeff, coeff_monomial, show i < M+1 by omega]

lemma digitsPoly_eval (M b : ℕ) (f : ℕ → ℕ) :
    (digitsPoly M f).eval b = ∑ i ∈ range (M+1), f i * b^i := by
  simp [digitsPoly, eval_finsetSum, eval_monomial]

lemma packed_convolution (b j M P Q : ℕ) (f g : ℕ → ℕ)
    (hj : j ≤ M) (hf : ∀ k ≤ j, f k ≤ P) (hg : ∀ k ≤ j, g k ≤ Q)
    (hb : (j+1)*(P*Q) < b) :
    ((∑ i ∈ range (M+1), f i * b^i) * (∑ i ∈ range (M+1), g i * b^i) / b^j) % b =
      ∑ i ∈ range (j+1), f i * g (j-i) := by
  rw [← digitsPoly_eval M b f, ← digitsPoly_eval M b g,
    digit_product b j P Q (digitsPoly M f) (digitsPoly M g)]
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [digitsPoly_coeff, digitsPoly_coeff] <;> omega
  · intro k hk
    rw [digitsPoly_coeff _ _ _ (by omega)]
    exact hf _ hk
  · intro k hk
    rw [digitsPoly_coeff _ _ _ (by omega)]
    exact hg _ hk
  · exact hb

end AnalyticPacking

theorem packed_mul {f g : ℕ → ℕ} {P Q : ℕ}
    (hf : ∀ i < len, f i ≤ P) (hg : ∀ i < len, g i ≤ Q) (hb : len * (P*Q) < base) :
    pack f * pack g % cap = pack (fun j => ∑ i ∈ range (j+1), f i * g (j-i)) := by
  rw [cap_pow]
  apply enc_of_digit (Nat.mod_lt _ (pow_pos base_pos _))
  intro i hi
  rw [digit_mod hi]
  refine AnalyticPacking.packed_convolution base i 100000 P Q f g (Nat.le_of_lt_succ hi) ?_ ?_ ?_
  · exact fun j hj => hf j (lt_of_le_of_lt hj hi)
  · exact fun j hj => hg j (lt_of_le_of_lt hj hi)
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right (P*Q) hi) hb

theorem listPack_eq (n : ℕ) (f : ℕ → ℕ) : listPack n f = enc n f := by
  have h (k : ℕ) (g : ℕ → ℕ) (a : ℕ) :
      (List.range k).foldr (fun i r => g i + base*r) a = enc k g + a * base^k := by
    induction k generalizing a with
    | zero => simp [enc]
    | succ k ih =>
      rw [List.range_succ, List.foldr_append]
      simp only [List.foldr_cons,List.foldr_nil]
      rw [ih]
      unfold enc
      rw [sum_range_succ,pow_succ]
      ring
  simpa [listPack] using h n f 0

theorem tree_eq (f : ℕ → ℕ) (s k : ℕ) :
    tree f s k = enc (2^k) (fun i => f (s+i)) := by
  induction k generalizing s with
  | zero => simp [tree, enc]
  | succ k ih =>
    rw [tree,shift_base,ih,ih,pow_succ,mul_two,enc_split]
    simp only [add_assoc]

theorem periodic_series (d n : ℕ) (f : ℕ → ℕ) (hf : ∀ i, f (i+d) = f i) :
    enc d f * (∑ k ∈ range n, (base^d)^k) = enc (d*n) f := by
  have hrep (k i : ℕ) : f (d*k+i) = f i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, add_right_comm, hf, ih]
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.mul_succ,enc_split,pow_mul]
    congr 2
    exact (enc_congr (fun i _ => hrep n i)).symm

theorem repeat_ok {d : ℕ} (hd : 0 < d) {f : ℕ → ℕ} (hf : ∀ i, f (i+d) = f i)
    (hb : ∀ i < len, f i < base) :
    repeatPack d (enc d f) = pack f := by
  have hd2 : 2 ≤ base^d := by
    calc
      2 ≤ base^1 := by decide
      _ ≤ base^d := Nat.pow_le_pow_right base_pos hd
  unfold repeatPack
  rw [shift_base,shift_base,one_mul,one_mul,pow_mul,← Nat.geomSum_eq hd2,
    periodic_series d _ f hf,cap_pow,enc_reduce (Nat.lt_mul_div_succ len hd).le hb]
  rfl

theorem series (d : ℕ) (hd : 0 < d) :
    repeatPack d 1 = pack (fun i => if d ∣ i then 1 else 0) := by
  let f : ℕ → ℕ := fun i => if d ∣ i then 1 else 0
  have h : enc d f = 1 := by
    unfold enc
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hd)]
    · simp [f]
    · intro b hb hne
      have hn : ¬ d ∣ b := by
        intro h
        exact (mem_range.mp hb).not_ge (Nat.le_of_dvd (by omega) h)
      simp [f,hn]
  conv_lhs => rw [← h]
  refine repeat_ok hd (f:=f) ?_ ?_
  · intro i; simp [f]
  · intro i hi; dsimp [f]; split <;> decide

theorem ones_eq : ones = pack (fun _ => 1) := by
  rw [ones,series 1 (by decide)]
  simp

theorem mask_eq {d : ℕ} (hd : 0 < d) :
    mask d = pack (fun i => if d.Coprime i then base-1 else 0) := by
  rw [mask,listPack_eq]
  simp only [beq_iff_eq]
  refine repeat_ok hd (f:=fun i => if Nat.gcd d i = 1 then base-1 else 0) ?_ ?_
  · intro i
    have he : d.gcd (i+d) = d.gcd i := by
      rw [Nat.gcd_rec d (i+d),Nat.add_mod_right,← Nat.gcd_rec]
    by_cases hh : d.gcd i = 1
    · rw [if_pos (he.trans hh),if_pos hh]
    · rw [if_neg (fun hh' => hh (he.symm.trans hh')),if_neg hh]
  · intro i _; split <;> exact (by have := base_pos; omega)

theorem num_eq : num = pack (fun i => i) := by
  let f : ℕ → ℕ := fun i => if i = 0 then 1 else 0
  have he : pack f = 1 := by simp [pack,enc,f,len_size]
  have hsub : ones-1 = pack (fun i => if i = 0 then 0 else 1) := by
    conv_lhs => rw [← he, ones_eq]
    rw [pack_sub (f := fun _ => 1) (g := f) (by intro i _; dsimp [f]; split <;> decide)]
    refine same (f:=fun i => 1 - f i) (g:=fun i => if i = 0 then 0 else 1) ?_
    intro i _
    by_cases h : i=0 <;> simp [h,f]
  rw [num,hsub,ones_eq,packed_mul (f:=fun _ => 1) (g:=fun i => if i=0 then 0 else 1) (P:=1) (Q:=1) (by intro i _; exact le_rfl)
      (by intro i _; split <;> decide) (by decide)]
  apply same
  intro j hj
  rw [sum_range_succ]
  have h : ∀ i ∈ range j, (1:ℕ) * (if j-i=0 then 0 else 1) = 1 := by
    intro i hi
    have := mem_range.mp hi
    simp [show j-i≠0 by omega]
  simp only [sum_congr rfl h]
  simp

end GoldFinite

namespace GoldFinite
open Finset

lemma logStep_ok {v : ℕ} (hv : v ≠ 0) {t k : ℕ} (ht : t ≤ v.log2) (hk : v.log2 < t + 2^k) :
    logStep v t k = v.log2 := by
  induction k generalizing t with
  | zero =>
    rw [logStep]
    rw [pow_zero] at hk
    omega
  | succ k ih =>
    rw [pow_succ] at hk
    rw [logStep]
    rw [Nat.shiftLeft_eq,one_mul]
    split
    next h =>
      have hle : t + 2^k ≤ v.log2 := le_of_not_gt fun hlt => (Nat.log2_lt hv |>.mp hlt).not_ge h
      exact ih hle (by omega)
    next h => exact ih ht ((Nat.log2_lt hv).mpr (by omega))

lemma bits_ok (p : ℕ) (hp : 0 < p) (hp' : p ≤ 100000) : bits p = (p^512).log2 := by
  have hv : p^512 ≠ 0 := pow_ne_zero _ (Nat.ne_of_gt hp)
  refine logStep_ok hv (Nat.zero_le _) ?_
  rw [zero_add,Nat.log2_lt hv]
  calc
    p^512 < (2^17)^512 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ ≤ 2^(2^14) := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)

lemma bits_lt (p : ℕ) (hp : 0 < p) (hp' : p ≤ 100000) : (p^512).log2 < 16384 := by
  rw [Nat.log2_lt (pow_ne_zero _ (Nat.ne_of_gt hp) : p^512 ≠ 0)]
  calc
    p^512 < (2^17)^512 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ ≤ 2^16384 := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by decide)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/oeis-a077510.R2.lean#L25-L43 (via LTS Wiki)
lemma prime_of_coprime_primorial (B P n : ℕ) (hB : 1 ≤ B)
    (hP : ∀ d : Fin (B + 1), 2 ≤ d.1 → 1 < Nat.gcd d.1 P)
    (h1 : B < n) (h2 : n < (B + 1) * (B + 1)) (hgcd : Nat.gcd n P = 1) : n.Prime := by
  by_contra hnotprime
  have hn1 : n ≠ 1 := by omega
  have hn0 : 0 < n := by omega
  have hmin_prime : n.minFac.Prime := Nat.minFac_prime hn1
  have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hn0 hnotprime
  have hmin_le : n.minFac ≤ B := by nlinarith
  have hg1 : 1 < Nat.gcd n.minFac P := hP ⟨n.minFac, by omega⟩ hmin_prime.two_le
  have hgdvd : Nat.gcd n.minFac P ∣ n.minFac := Nat.gcd_dvd_left _ _
  have hgeq : Nat.gcd n.minFac P = n.minFac :=
    (hmin_prime.eq_one_or_self_of_dvd _ hgdvd).resolve_left (by omega)
  have hdvdP : n.minFac ∣ P := by
    rw [← hgeq]
    exact Nat.gcd_dvd_right _ _
  have hdvdg : n.minFac ∣ Nat.gcd n P := Nat.dvd_gcd (Nat.minFac_dvd n) hdvdP
  rw [hgcd] at hdvdg
  exact hmin_prime.ne_one (Nat.dvd_one.mp hdvdg)


lemma prime_gcd {p : ℕ} (hp : 316 < p) (hprime : Nat.Prime p) : p.gcd pp = 1 := by
  have h : ∀ l : List ℕ, (∀ i ∈ l, 0 < i ∧ i ≤ 316) → p.Coprime l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hs
      rw [List.prod_cons,Nat.coprime_mul_iff_right]
      obtain ⟨ha,ha'⟩ := hs a (by simp)
      refine ⟨hprime.coprime_iff_not_dvd.mpr (fun hd => ?_), ih (fun i hi => hs i (by simp [hi]))⟩
      have := Nat.le_of_dvd ha hd
      omega
  rw [show pp = small.prod by decide +kernel]
  apply h
  exact of_decide_eq_true (by decide +kernel)

set_option maxRecDepth 10000 in
lemma test_ok (p : ℕ) (hp : p < len) :
    (if p ≤ 316 then small.contains p else p.gcd pp == 1) = true ↔ Nat.Prime p := by
  rw [len_size] at hp
  split
  next h =>
    have hs : ∀ i : Fin 317, small.contains i.val = true ↔ Nat.Prime i.val := by decide +kernel
    exact hs ⟨p,by omega⟩
  next h =>
    rw [beq_iff_eq]
    constructor
    · exact prime_of_coprime_primorial 316 pp p (by decide) (by decide +kernel) (by omega) (by omega)
    · exact prime_gcd (by omega)

def weight (p : ℕ) := if p.Prime then (p^512).log2 else 0

lemma raw_ok (p : ℕ) (hp : p < len) : raw p = weight p := by
  unfold raw weight
  by_cases h : Nat.Prime p
  · rw [if_pos ((test_ok p hp).mpr h),if_pos h]
    exact bits_ok p h.pos (Nat.le_of_lt_succ hp)
  · rw [if_neg (mt (test_ok p hp).mp h),if_neg h]

lemma weight_le (p : ℕ) (hp : p < len) : weight p ≤ 16384 := by
  unfold weight
  split
  next h => exact (bits_lt p h.pos (Nat.le_of_lt_succ hp)).le
  next => omega

lemma weightPack_ok : weightPack = pack weight := by
  rw [weightPack,tree_eq]
  unfold pack enc
  simp only [zero_add]
  let f (i : ℕ) := if i < len then raw i else 0
  have hn : len ≤ 2^17 := by decide
  calc
    _ = ∑ i ∈ range len, f i * base^i := by
      symm
      refine sum_subset (range_mono hn) ?_
      intro i _ hi
      simp [f,show ¬i < len from mt mem_range.mpr hi]
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      simp only [f,if_pos h,raw_ok i h]

def residue (d n : ℕ) := ∑ i ∈ range (n+1), weight i * (if d ∣ n-i then 1 else 0)

lemma residue_le (d n : ℕ) (hn : n < len) : residue d n ≤ 2000000000 := by
  unfold residue
  calc
    _ ≤ ∑ _i ∈ range (n+1), 16384 := by
      apply sum_le_sum
      intro i hi
      have h := weight_le i (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) hn)
      split <;> simp [h]
    _ = (n+1)*16384 := by simp
    _ ≤ 2000000000 := by rw [len_size] at hn; omega

lemma prime_range (n : ℕ) :
    (range (n+1)).filter Nat.Prime = (Icc 1 n).filter Nat.Prime := by
  ext i
  simp only [mem_filter,mem_range,mem_Icc]
  constructor
  · rintro ⟨hi,hp⟩
    exact ⟨⟨hp.pos,by omega⟩,hp⟩
  · rintro ⟨⟨_,hi⟩,hp⟩
    exact ⟨by omega,hp⟩

lemma residue_formula (d n : ℕ) :
    residue d n = ∑ p ∈ ((Icc 1 n).filter Nat.Prime).filter (fun p => d ∣ n-p), (p^512).log2 := by
  rw [← prime_range, sum_filter, sum_filter]
  unfold residue weight
  apply sum_congr rfl
  intro i _
  split_ifs <;> simp

lemma residue_one (n : ℕ) :
    residue 1 n = ∑ p ∈ (Icc 1 n).filter Nat.Prime, (p^512).log2 := by
  simp [residue_formula]

end GoldFinite

namespace GoldFinite
open Finset

lemma rsum_eq {d : ℕ} (hd : 0 < d) : rsum d = pack (residue d) := by
  rw [rsum,weightPack_ok,series d hd]
  exact packed_mul (f:=weight) (g:=fun i => if d ∣ i then 1 else 0)
    (P:=16384) (Q:=1) weight_le (by intro i _; split <;> decide) (by decide)

lemma and_half (x : ℕ) (hx : x < base) :
    x &&& half = half * (if half ≤ x then 1 else 0) := by
  have hb : base = 2*half := by decide
  rw [half, Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
  change (decide (x / half % 2 = 1)).toNat * half = half * (if half ≤ x then 1 else 0)
  by_cases hh : half ≤ x
  · have he : x / half = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [he, if_pos hh]
    simp
  · rw [Nat.div_eq_of_lt (by omega : x < half),if_neg hh]
    simp

lemma high_eq {f : ℕ → ℕ} (hf : ∀ i < len, f i < base) :
    high (pack f) = pack (fun i => if half ≤ f i then 1 else 0) := by
  have hh : ∀ i < len, half * (fun _ : ℕ => 1) i < base := by intro _ _; exact (by decide : half * 1 < base)
  rw [high,ones_eq,pack_scale,pack_land hf hh]
  let g := fun i => if half ≤ f i then 1 else 0
  have he : pack (fun i => f i &&& half*1) = half * pack g := by
    rw [pack_scale]
    apply same
    intro i hi
    rw [mul_one]
    exact and_half _ (hf i hi)
  rw [he,Nat.mul_div_cancel_left _ (by decide : 0 < half)]

lemma bias {f g : ℕ → ℕ} (hg : ∀ i < len, g i < half) :
    half * ones + pack f - pack g = pack (fun i => half + f i - g i) := by
  rw [ones_eq,pack_scale,pack_add]
  simp only [mul_one]
  exact pack_sub (by intro i hi; have := hg i hi; omega)

lemma biased_lt {f g : ℕ → ℕ} (hf : ∀ i < len, f i < half) :
    ∀ i < len, half + f i - g i < base := by
  intro i hi
  have := hf i hi
  have hb : base = 2*half := by decide
  omega

lemma diff_nat (x y : ℕ) (hx : x < half) (hy : y < half) :
    (half+x-y) &&& ((half-1) * (if half ≤ half+x-y then 1 else 0)) = x-y := by
  by_cases h : y ≤ x
  · rw [if_pos (by omega : half ≤ half+x-y),mul_one,show half+x-y = half+(x-y) by omega]
    unfold half
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.add_mod_left]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le x y) hx)
  · rw [if_neg (by omega : ¬ half ≤ half+x-y),mul_zero,Nat.and_zero,Nat.sub_eq_zero_of_le (by omega)]

lemma diff_eq {f g : ℕ → ℕ} (hf : ∀ i < len, f i < half) (hg : ∀ i < len, g i < half) :
    diff (pack f) (pack g) = pack (fun i => f i - g i) := by
  have hu := biased_lt (g:=g) hf
  have hm : ∀ i < len, (half-1)*(if half ≤ half+f i-g i then 1 else 0) < base := by
    intro i _; split <;> decide
  rw [diff,bias hg,high_eq hu,pack_scale,pack_land hu hm]
  apply same
  exact fun i hi => diff_nat (f i) (g i) (hf i hi) (hg i hi)

lemma dist_eq {f g : ℕ → ℕ} (hf : ∀ i < len, f i < half) (hg : ∀ i < len, g i < half) :
    dist (pack f) (pack g) = pack (fun i => Nat.dist (f i) (g i)) := by
  rw [dist,diff_eq hf hg,diff_eq hg hf,pack_add]
  rfl

lemma apply_mask {f : ℕ → ℕ} {d : ℕ} (hd : 0 < d) (hf : ∀ i < len, f i < base) :
    pack f &&& mask d = pack (fun i => if d.Coprime i then f i else 0) := by
  rw [mask_eq hd,pack_land hf (by intro i _; split <;> decide)]
  apply same
  intro i hi
  by_cases h : d.Coprime i
  · rw [if_pos h,if_pos h,base,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (hf i hi)
  · rw [if_neg h,if_neg h,Nat.and_zero]

end GoldFinite

namespace GoldFinite
open Finset

def mainPart (d a n : ℕ) := Nat.dist (a * residue d n) (residue 1 n) + n + a
def single (z : ℕ × ℕ) (n : ℕ) :=
  scale z.1 z.2 * (if z.1.Coprime n then mainPart z.1 z.2 n else 0)
def score (l : List (ℕ × ℕ)) (n : ℕ) := (l.map (fun z => single z n)).sum

set_option maxRecDepth 20000 in
lemma mod_data (z : ℕ × ℕ) (hz : z ∈ mods) :
    0 < z.1 ∧ z.1 ≤ 76 ∧ 0 < z.2 ∧ z.2 ≤ 76 ∧
      scale z.1 z.2 ≤ 65536 ∧ z.2 = z.1.totient := by
  have v : ∀ z ∈ mods, 0 < z.1 ∧ z.1 ≤ 76 ∧ 0 < z.2 ∧ z.2 ≤ 76 ∧
      scale z.1 z.2 ≤ 65536 ∧ z.2 = z.1.totient := by decide +kernel
  exact v z hz

set_option maxRecDepth 30000 in
lemma mod_list :
    (mods.map Prod.fst).toFinset = (Icc 2 76).filter (fun d : ℕ => ¬ 2 ∣ d ∧ Squarefree d) := by
  decide +kernel

lemma mod_nodup : (mods.map Prod.fst).Nodup := by decide +kernel

lemma residue_mul_le {a n : ℕ} (ha : a ≤ 76) (d : ℕ) (hn : n < len) :
    a * residue d n ≤ 152000000000 :=
  Nat.mul_le_mul ha (residue_le d n hn)

lemma mainPart_le {a n : ℕ} (ha : a ≤ 76) (d : ℕ) (hn : n < len) :
    mainPart d a n ≤ 160000000000 := by
  have hx := residue_mul_le ha d hn
  have hy := residue_le 1 n hn
  rw [len_size] at hn
  unfold mainPart Nat.dist
  omega

lemma cost_ok (z : ℕ × ℕ) (hz : z ∈ mods) : cost z.1 z.2 = pack (single z) := by
  obtain ⟨hd,_,_,ha,_⟩ := mod_data z hz
  have hx (i : ℕ) (hi : i < len) : z.2 * residue z.1 i < half :=
    lt_of_le_of_lt (residue_mul_le ha z.1 hi) (by decide)
  have hy (i : ℕ) (hi : i < len) : residue 1 i < half :=
    lt_of_le_of_lt (residue_le 1 i hi) (by decide)
  have hm (i : ℕ) (hi : i < len) : mainPart z.1 z.2 i < base :=
    lt_of_le_of_lt (mainPart_le ha z.1 hi) (by decide)
  rw [cost,rsum_eq hd,rsum_eq (by decide : 0 < 1),pack_scale z.2,
    dist_eq (f:=fun i => z.2 * residue z.1 i) hx hy,num_eq,ones_eq,
    pack_scale z.2,pack_add,pack_add]
  simp only [mul_one]
  change scale z.1 z.2 * (pack (mainPart z.1 z.2) &&& mask z.1) = _
  rw [apply_mask hd hm,pack_scale]
  rfl

lemma single_le (z : ℕ × ℕ) (hz : z ∈ mods) (n : ℕ) (hn : n < len) :
    single z n ≤ 10485760000000000 := by
  obtain ⟨_,_,_,ha,hs,_⟩ := mod_data z hz
  unfold single
  split
  · exact Nat.mul_le_mul hs (mainPart_le ha z.1 hn)
  · simp

lemma sum_ok (l : List (ℕ × ℕ)) (hl : ∀ z ∈ l, z ∈ mods) :
    l.foldr (fun x u => cost x.1 x.2 + u) 0 = pack (score l) := by
  induction l with
  | nil =>
    simp only [List.foldr_nil]
    exact pack_zero.symm
  | cons z l ih =>
    rw [List.foldr_cons,cost_ok z (hl z (by simp)),ih (fun j hj => hl j (by simp [hj])),pack_add]
    apply same
    intro i _
    simp only [score,List.map_cons,List.sum_cons]

lemma score_le (l : List (ℕ × ℕ)) (hl : ∀ z ∈ l, z ∈ mods) (n : ℕ) (hn : n < len) :
    score l n ≤ l.length * 10485760000000000 := by
  induction l with
  | nil => simp [score]
  | cons z l ih =>
    have h₁ := single_le z (hl z (by simp)) n hn
    have h₂ := ih (fun j hj => hl j (by simp [hj]))
    change single z n + score l n ≤ _
    rw [List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add h₂ h₁

lemma score_lt (n : ℕ) (hn : n < len) : score mods n < half :=
  lt_of_le_of_lt (score_le mods (by simp) n hn) (by decide)

lemma total_ok : total = pack (score mods) := sum_ok _ (by simp)

def target (i : ℕ) := 4 * 65536 * i

lemma target_lt (i : ℕ) (hi : i < len) : target i < half := by
  rw [len_size] at hi
  rw [target,half_size]
  omega

lemma cmp_ok : cmp = pack (fun i => if score mods i ≤ target i then 1 else 0) := by
  rw [cmp,num_eq,pack_scale (4*65536),total_ok,bias score_lt]
  change high (pack fun i => half + target i - score mods i) = _
  rw [high_eq (biased_lt (f:=target) (g:=score mods) target_lt)]
  apply same
  intro i hi
  have : 0 < half := by decide
  split_ifs <;> omega

end GoldFinite

namespace GoldFinite
open Finset

lemma upper_digit {n t : ℕ} (ht : t ≤ n) (x : ℕ) :
    digit n (x - x % base^t) = digit n x := by
  have hs : x - x % base^t = base^t * (x / base^t) := by
    have := Nat.mod_add_div x (base^t)
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [hs,digit,digit,pow_add,← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ (pow_pos base_pos _),Nat.div_div_eq_div_mul]

lemma required_ok {n : ℕ} (hlo : 50000 < n) (hhi : n ≤ 100000) (he : Even n) :
    digit n required = 1 := by
  rw [required,shift_base,one_mul,upper_digit hlo,series 2 (by decide)]
  have hn : n < len := Nat.lt_succ_of_le hhi
  have hf : ∀ i < len, (if 2 ∣ i then 1 else 0) < base := by intro i _; split <;> decide
  unfold pack
  rw [digit_enc hn hf, if_pos he.two_dvd]

lemma verified (test : cmp &&& required = required) {n : ℕ}
    (hlo : 50000 < n) (hhi : n ≤ 100000) (he : Even n) :
    score mods n ≤ target n := by
  have h := congrArg (digit n) test
  have hn : n < len := Nat.lt_succ_of_le hhi
  have hf : ∀ i < len, (if score mods i ≤ target i then 1 else 0) < base := by
    intro i _; split <;> decide
  rw [digit_land,required_ok hlo hhi he,cmp_ok] at h
  unfold pack at h
  rw [digit_enc hn hf] at h
  by_contra hc
  rw [if_neg hc,Nat.zero_and] at h
  exact Nat.zero_ne_one h

lemma ceil_bound (x a : ℕ) (ha : 0 < a) : x ≤ (x+a-1)/a * a := by
  have h := Nat.lt_mul_div_succ (x+a-1) ha
  rw [Nat.mul_succ,Nat.mul_comm a] at h
  omega

lemma rounded_le (d a z : ℕ) (hd : 0 < d) (hd' : d ≤ 76) (ha : 0 < a) :
    4 * (((d^512).log2+1) * (z/a+1)) ≤ scale d a * (z+a) := by
  have h : 4*((d^512).log2+1) ≤ scale d a * a := by
    rw [scale,bits_ok d hd (by omega)]
    exact ceil_bound _ _ ha
  calc
    _ = (4*((d^512).log2+1)) * (z/a+1) := by rw [mul_assoc]
    _ ≤ scale d a * a * (z/a+1) := Nat.mul_le_mul_right _ h
    _ ≤ scale d a * (z+a) := by
      rw [mul_assoc, Nat.mul_succ, Nat.mul_comm a]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_mul_le_self z a) a)

def contribution (n d : ℕ) :=
  ((d^512).log2+1) * ((Nat.dist (d.totient * residue d n) (residue 1 n) + n) / d.totient + 1)

lemma single_ok (n : ℕ) (z : ℕ × ℕ) (hz : z ∈ mods) :
    4 * (if z.1.Coprime n then contribution n z.1 else 0) ≤ single z n := by
  obtain ⟨hd,hd',ha,_,_,het⟩ := mod_data z hz
  unfold single mainPart contribution
  rw [← het]
  by_cases h : z.1.Coprime n
  · rw [if_pos h,if_pos h]
    exact rounded_le _ _ _ hd hd' ha
  · rw [if_neg h,if_neg h,mul_zero,mul_zero]

lemma list_bound (l : List (ℕ × ℕ)) (hl : ∀ z ∈ l, z ∈ mods) (n : ℕ) :
    4 * (l.map (fun z => if z.1.Coprime n then contribution n z.1 else 0)).sum ≤ score l n := by
  induction l with
  | nil => simp [score]
  | cons z l ih =>
    rw [List.map_cons,List.sum_cons,mul_add]
    exact Nat.add_le_add (single_ok n z (hl z (by simp))) (ih (fun j hj => hl j (by simp [hj])))

lemma sum_bound (n : ℕ) :
    4 * (∑ d ∈ ((Icc 2 76).filter (fun d : ℕ => ¬ 2 ∣ d ∧ Squarefree d)).filter
      (fun d => d.Coprime n), contribution n d) ≤ score mods n := by
  rw [← mod_list,sum_filter,List.sum_toFinset _ mod_nodup,List.map_map]
  exact list_bound mods (by simp) n

theorem finish (test : cmp &&& required = required) :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R2.H1 := by
  intro n hlo hhi he
  have h := (sum_bound n).trans (verified test hlo hhi he)
  rw [target, mul_assoc] at h
  have hr := Nat.le_of_mul_le_mul_left h (by decide : 0 < 4)
  simp only [contribution,residue_one] at hr
  simpa only [residue_formula] using hr

end GoldFinite

set_option maxRecDepth 50000 in
set_option maxHeartbeats 500000000 in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H1_R2.H1 :=
  GoldFinite.finish (by decide +kernel)
