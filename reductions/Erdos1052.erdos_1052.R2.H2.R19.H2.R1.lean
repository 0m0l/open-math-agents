import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R19
import Mathlib

-- Reduction Erdos1052.erdos_1052.R2.H2.R19.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R19.H2

/-!
# Structural and Excess-Weight Reduction for A c < B c (`Erdos1052.erdos_1052.R2.H2.R19.H2`)

For an odd powerful core `c` with strict splitting-weight deficit `A c < B c` (excess `Δ := B c - A c ≥ 1`),
every admissible solution `(a, S)` forces `W (2 ^ a + 1) = a + 1 + Δ` and hence `2 ^ W d < 2 ^ (Δ + 1) * d`
for every `d ∣ 2 ^ a + 1` (and strengthened quotient bounds for odd quotients `a / m`).

We split `H2` into four structural hypotheses by excess `Δ := B - A` and parity of `a`:
- `H1`: `Δ = 1` with `Odd a` (`9 ≤ a`), proving exact `M3 ∈ {2, 4}` (`q ≡ 3 (mod 8)` multiplicity),
  prime-factor count bound `v_3(a) + 1 + ω_{≠ 3}(a) ≤ M3`, elimination of odd divisors
  `{21, 23, 25, 27, 29, 33, 35}`, forced prime-power shape at `p ∈ {11, 13, 17, 19}`, and
  the Wagstaff weight recursion when `(2 ^ a + 1) / 3` is prime.
- `H2`: `Δ = 1` with `Even a` (`a = 2 ^ r * u`, `1 ≤ r`, `Odd u`), proving `q ≡ 1 (mod 2 ^ (r + 1))`
  for all prime divisors `q ∣ 2 ^ a + 1`, elimination of `r ∈ {5, 6, 9, 10, 11, 12, 18}` and
  small odd `u` divisors across `r ∈ {1, 2, 3}`, plus prime-Fermat constraints on `2 ^ (2 ^ r - 1) + 1`.
- `H3`: general excess `2 ≤ Δ` with `Odd a` (`9 ≤ a`), gathering the weight identity, divisor and
  quotient ratio bounds, bad-factor bound `4 ^ Mb < 3 ^ Mb * 2 ^ (Δ + 1)`, `M3` constraints, and
  Wagstaff weight recursion.
- `H4`: general excess `2 ≤ Δ` with `Even a` (`9 ≤ a`), gathering the weight identity, divisor and
  quotient ratio bounds, bad-factor bound `4 ^ Mb < 3 ^ Mb * 2 ^ (Δ + 1)`, `q ≡ 1 (mod 2 ^ (r + 1))`,
  and prime-Fermat constraints on `2 ^ (2 ^ r - 1) + 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R19_H2_R1

open Finset

/-- `Δ = 1` (`A c + 1 = B c`) with odd binary exponent `9 ≤ a`. -/
def H1 : Prop :=
  ∀ W : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) → W 2 = 1 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p)) + 1 =
        (∑ p ∈ c.primeFactors, c.factorization p * W p) →
      {a : ℕ | 9 ≤ a ∧ Odd a ∧ W (2 ^ a + 1) = a + 2 ∧
        (∀ d : ℕ, d ∣ 2 ^ a + 1 → 2 ^ W d < 4 * d) ∧
        (∀ d : ℕ, d ∣ (2 ^ a + 1) / 3 → 2 ^ W d < 3 * d) ∧
        (∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 8 = 1 ∨ q % 8 = 3) ∧
        (let M3 := ∑ q ∈ (2 ^ a + 1).primeFactors.filter (fun q => q % 8 = 3),
          (2 ^ a + 1).factorization q
         (M3 = 2 ∨ M3 = 4) ∧ a.factorization 3 + 1 + (a.primeFactors.erase 3).card ≤ M3) ∧
        (∀ d ∈ ({21, 23, 25, 27, 29, 33, 35} : Finset ℕ), ¬ d ∣ a) ∧
        (∀ p ∈ ({11, 13, 17, 19} : Finset ℕ), p ∣ a →
          a = p ^ a.factorization p ∧
          (∑ q ∈ (2 ^ a + 1).primeFactors.filter (fun q => q % 8 = 3),
            (2 ^ a + 1).factorization q) = 2) ∧
        (((2 ^ a + 1) / 3).Prime → W (2 ^ (a - 2) + 1) = a) ∧
        let b := 2 ^ a * c
        let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
        ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
          u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- `Δ = 1` (`A c + 1 = B c`) with even binary exponent `9 ≤ a`. -/
def H2 : Prop :=
  ∀ W : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) → W 2 = 1 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p)) + 1 =
        (∑ p ∈ c.primeFactors, c.factorization p * W p) →
      {a : ℕ | 9 ≤ a ∧ W (2 ^ a + 1) = a + 2 ∧
        (∀ d : ℕ, d ∣ 2 ^ a + 1 → 2 ^ W d < 4 * d) ∧
        (∃ r u : ℕ, 1 ≤ r ∧ Odd u ∧ a = 2 ^ r * u ∧
          r ∉ ({5, 6, 9, 10, 11, 12, 18} : Finset ℕ) ∧
          (∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 2 ^ (r + 1) = 1) ∧
          (r = 1 → ∀ d ∈ ({7, 9, 11, 13, 15, 17} : Finset ℕ), ¬ d ∣ u) ∧
          (r = 2 → ∀ d ∈ ({5, 7, 9} : Finset ℕ), ¬ d ∣ u) ∧
          (r = 3 → ¬ 7 ∣ u) ∧
          (4 ≤ r → (2 ^ (2 ^ r) + 1).Prime →
            (2 ^ r ≤ W (2 ^ (2 ^ r - 1) + 1) ∧ W (2 ^ (2 ^ r - 1) + 1) ≤ 2 ^ r + 1) ∧
            let Mf := ∑ q ∈ (2 ^ (2 ^ r - 1) + 1).primeFactors.filter (fun q => q % 8 = 3),
              (2 ^ (2 ^ r - 1) + 1).factorization q
            (Mf = 2 ∨ Mf = 4) ∧
            (2 ^ r - 1).factorization 3 + 1 + ((2 ^ r - 1).primeFactors.erase 3).card ≤ Mf)) ∧
        let b := 2 ^ a * c
        let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
        ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
          u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- General excess `2 ≤ Δ` (`A c + 2 ≤ B c`) with odd binary exponent `9 ≤ a`. -/
def H3 : Prop :=
  ∀ W : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) → W 2 = 1 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p)) + 2 ≤
        (∑ p ∈ c.primeFactors, c.factorization p * W p) →
      let Δ := (∑ p ∈ c.primeFactors, c.factorization p * W p) -
               (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p))
      {a : ℕ | 9 ≤ a ∧ Odd a ∧ W (2 ^ a + 1) = a + 1 + Δ ∧
        (∀ d : ℕ, d ∣ 2 ^ a + 1 → 2 ^ W d < 2 ^ (Δ + 1) * d) ∧
        (∀ m : ℕ, m ∣ a → Odd (a / m) → ∀ d : ℕ, d ∣ (2 ^ a + 1) / (2 ^ m + 1) →
          2 ^ (W (2 ^ m + 1) + W d) < 2 ^ (Δ + 1) * ((2 ^ m + 1) * d)) ∧
        (let Mb := ∑ q ∈ (2 ^ a + 1).primeFactors.filter
          (fun q => q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3), (2 ^ a + 1).factorization q
         4 ^ Mb < 3 ^ Mb * 2 ^ (Δ + 1)) ∧
        (∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 8 = 1 ∨ q % 8 = 3) ∧
        (let M3 := ∑ q ∈ (2 ^ a + 1).primeFactors.filter (fun q => q % 8 = 3),
          (2 ^ a + 1).factorization q
         Even M3 ∧ 2 ≤ M3 ∧ 4 ^ M3 < 3 ^ M3 * 2 ^ (Δ + 1) ∧
         a.factorization 3 + 1 + (a.primeFactors.erase 3).card ≤ M3) ∧
        (((2 ^ a + 1) / 3).Prime → W (2 ^ (a - 2) + 1) = (a - 2) + 1 + Δ) ∧
        let b := 2 ^ a * c
        let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
        ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
          u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

/-- General excess `2 ≤ Δ` (`A c + 2 ≤ B c`) with even binary exponent `9 ≤ a`. -/
def H4 : Prop :=
  ∀ W : ℕ → ℕ, (∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) → W 2 = 1 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p)) + 2 ≤
        (∑ p ∈ c.primeFactors, c.factorization p * W p) →
      let Δ := (∑ p ∈ c.primeFactors, c.factorization p * W p) -
               (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p))
      {a : ℕ | 9 ≤ a ∧ W (2 ^ a + 1) = a + 1 + Δ ∧
        (∀ d : ℕ, d ∣ 2 ^ a + 1 → 2 ^ W d < 2 ^ (Δ + 1) * d) ∧
        (∀ m : ℕ, m ∣ a → Odd (a / m) → ∀ d : ℕ, d ∣ (2 ^ a + 1) / (2 ^ m + 1) →
          2 ^ (W (2 ^ m + 1) + W d) < 2 ^ (Δ + 1) * ((2 ^ m + 1) * d)) ∧
        (let Mb := ∑ q ∈ (2 ^ a + 1).primeFactors.filter
          (fun q => q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3), (2 ^ a + 1).factorization q
         4 ^ Mb < 3 ^ Mb * 2 ^ (Δ + 1)) ∧
        (∃ r u : ℕ, 1 ≤ r ∧ Odd u ∧ a = 2 ^ r * u ∧
          (∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 2 ^ (r + 1) = 1) ∧
          (4 ≤ r → (2 ^ (2 ^ r) + 1).Prime →
            2 ^ r ≤ W (2 ^ (2 ^ r - 1) + 1) ∧ W (2 ^ (2 ^ r - 1) + 1) ≤ 2 ^ r + Δ ∧
            let Mf := ∑ q ∈ (2 ^ (2 ^ r - 1) + 1).primeFactors.filter (fun q => q % 8 = 3),
              (2 ^ (2 ^ r - 1) + 1).factorization q
            Even Mf ∧ 2 ≤ Mf ∧ 4 ^ Mf < 3 ^ Mf * 2 ^ (Δ + 1) ∧
            (2 ^ r - 1).factorization 3 + 1 + ((2 ^ r - 1).primeFactors.erase 3).card ≤ Mf)) ∧
        let b := 2 ^ a * c
        let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
        ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
          (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
          u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite

section PrimalityAndModular

private def modPow (p a n : ℕ) : ℕ :=
  n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1

private lemma modPow_cast (p a n : ℕ) : ((modPow p a n : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  unfold modPow
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma prime_of_lucas (p a : ℕ) (factors : List ℕ) (hp_lt : 1 < p)
    (hf : factors.prod = p - 1) (hp : ∀ q ∈ factors, q.Prime)
    (h1 : modPow p a (p - 1) = 1)
    (h2 : factors.all (fun q => decide (modPow p a ((p - 1) / q) ≠ 1 ∧ modPow p a ((p - 1) / q) < p)) = true) :
    p.Prime := by
  have : Fact (1 < p) := ⟨hp_lt⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← modPow_cast, h1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hqprop := of_decide_eq_true (List.all_eq_true.mp h2 q hmem)
    intro heq
    rw [← modPow_cast] at heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hqprop.2, ZMod.val_one] at hval
    exact hqprop.1 hval

private def sqMod (p a : ℕ) : ℕ → ℕ
  | 0 => a % p
  | r + 1 => let x := sqMod p a r; (x * x) % p

private lemma sqMod_cast (p a r : ℕ) : ((sqMod p a r : ℕ) : ZMod p) = (a : ZMod p) ^ (2 ^ r) := by
  induction r with
  | zero => simp [sqMod]
  | succ r ih =>
    simp only [sqMod, ZMod.natCast_mod, Nat.cast_mul, ih]
    rw [← pow_add, ← two_mul, ← pow_succ']

private lemma modPow_dvd_two_pow_add_one {p m : ℕ} (hp : 1 < p) (hm : modPow p 2 m = p - 1) :
    p ∣ 2 ^ m + 1 := by
  have hcast : ((2 ^ m + 1 : ℕ) : ZMod p) = 0 := by
    have h2 := modPow_cast p 2 m
    rw [hm] at h2
    have h1 : (p - 1 : ℕ) + 1 = p := by omega
    rw [Nat.cast_add, Nat.cast_pow, ← h2, ← Nat.cast_add, h1, ZMod.natCast_self]
  exact (ZMod.natCast_eq_zero_iff _ p).mp hcast

private lemma sqMod_dvd_two_pow_add_one {p r : ℕ} (hp : 1 < p) (hr : sqMod p 2 r = p - 1) :
    p ∣ 2 ^ (2 ^ r) + 1 := by
  have hcast : ((2 ^ (2 ^ r) + 1 : ℕ) : ZMod p) = 0 := by
    have h2 := sqMod_cast p 2 r
    rw [hr] at h2
    have h1 : (p - 1 : ℕ) + 1 = p := by omega
    rw [Nat.cast_add, Nat.cast_pow, ← h2, ← Nat.cast_add, h1, ZMod.natCast_self]
  exact (ZMod.natCast_eq_zero_iff _ p).mp hcast

private lemma w_list (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) :
    ∀ (K : List (ℕ × ℕ)), (∀ x ∈ K, x.1 ≠ 0) →
      W ((K.map (fun x => x.1 ^ x.2)).prod) = (K.map (fun x => x.2 * W x.1)).sum := by
  intro K
  induction K with
  | nil =>
    intro _
    simp [OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_one W hadd]
  | cons x xs ih =>
    intro hx
    have hx0 : x.1 ≠ 0 := hx x (by simp)
    have hxs0 : ∀ y ∈ xs, y.1 ≠ 0 := fun y hy => hx y (by simp [hy])
    have hp1 : x.1 ^ x.2 ≠ 0 := pow_ne_zero _ hx0
    have hlist_ne : ∀ (M : List (ℕ × ℕ)), (∀ y ∈ M, y.1 ≠ 0) →
        (M.map (fun y => y.1 ^ y.2)).prod ≠ 0 := by
      intro M
      induction M with
      | nil => intro _; simp
      | cons y ys ihy =>
        intro hy
        simp only [List.map_cons, List.prod_cons]
        exact mul_ne_zero (pow_ne_zero _ (hy y (by simp))) (ihy (fun z hz => hy z (by simp [hz])))
    have hp2' : (xs.map (fun y => y.1 ^ y.2)).prod ≠ 0 := hlist_ne xs hxs0
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [hadd _ _ hp1 hp2', OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_pow W hadd x.1 hx0 x.2, ih hxs0]

private lemma w_step (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {L : List (ℕ × ℕ)}
    (hprod : p + 1 = (L.map (fun x => x.1 ^ x.2)).prod)
    (hsum : (L.map (fun x => x.2 * W x.1)).sum = n)
    (hne : ∀ x ∈ L, x.1 ≠ 0) :
    W p = n := by
  rw [hshift p hp hp2, hprod, w_list W hadd L hne, hsum]

end PrimalityAndModular

section GeneralTheory

private lemma weight_two_pow_add_one_eq_delta (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    (c a : ℕ) (hc : Odd c) (ha : a ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p)) <
      (∑ p ∈ c.primeFactors, c.factorization p * W p))
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    W (2 ^ a + 1) = a + 1 +
      ((∑ p ∈ c.primeFactors, c.factorization p * W p) -
       (∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p))) := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2a : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2c : ¬ 2 ∣ c := hc.not_two_dvd_nat
  have h2mem : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hpf : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    rw [Nat.primeFactors_mul h2a hc0, Nat.primeFactors_prime_pow ha Nat.prime_two, Finset.insert_eq]
  have hfac : ∀ q, (2 ^ a * c).factorization q = (2 ^ a).factorization q + c.factorization q :=
    fun q => by rw [Nat.factorization_mul h2a hc0, Finsupp.add_apply]
  have hfac2 : (2 ^ a * c).factorization 2 = a := by
    rw [hfac, Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd h2c, add_zero]
  have hfacq : ∀ q ∈ c.primeFactors, (2 ^ a * c).factorization q = c.factorization q := by
    intro q hq
    have hq2 : q ≠ 2 := fun h => h2mem (h ▸ hq)
    rw [hfac, Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, zero_add]
  have hu : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (1 + 2 ^ a) * ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) := by
    rw [hpf, Finset.prod_insert h2mem, hfac2]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by rw [hfacq q hq]
  rw [hu] at heq
  have hcore0 : ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q _ => by omega
  have hS1 : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hS2 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS p hp).1.ne_zero
  have hseed0 : 1 + 2 ^ a ≠ 0 := (Nat.add_pos_left Nat.one_pos _).ne'
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero h2a hc0
  have hw := congrArg W heq
  rw [hadd _ _ (mul_ne_zero hseed0 hcore0) hS1, hadd _ _ hseed0 hcore0,
    hadd _ _ (mul_ne_zero two_ne_zero hb0) hS2, hadd _ _ two_ne_zero hb0,
    hadd _ _ h2a hc0, hW2, OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_pow W hadd 2 two_ne_zero,
    hW2, mul_one] at hw
  rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_prod W hadd c.primeFactors _ (fun q _ => by omega),
    OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_prod W hadd S _ (fun p _ => by omega),
    OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_prod W hadd S _ (fun p hp => (hS p hp).1.ne_zero)] at hw
  have hsimple : ∑ p ∈ S, W (1 + p) = ∑ p ∈ S, W p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : p ≠ 2 := fun h => (hS p hp).2 (h ▸ Dvd.dvd.mul_right (dvd_pow_self 2 ha) c)
    rw [add_comm, hshift p (hS p hp).1 hp2]
  have hWc : W c = ∑ p ∈ c.primeFactors, c.factorization p * W p := by
    have hself : ∏ q ∈ c.primeFactors, q ^ c.factorization q = c := by
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hc0]
      rw [Finsupp.prod, Nat.support_factorization]
    conv_lhs => rw [← hself]
    rw [OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_prod W hadd c.primeFactors _
      (fun q hq => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    exact Finset.sum_congr rfl fun q hq =>
      OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_pow W hadd q (Nat.prime_of_mem_primeFactors hq).ne_zero _
  rw [hsimple, hWc, add_comm 1 (2 ^ a)] at hw
  omega

private lemma two_pow_weight_lt_two_pow_mul_of_dvd (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a Δ d : ℕ} (ha : W (2 ^ a + 1) ≤ a + 1 + Δ) (hd : d ∣ 2 ^ a + 1) :
    2 ^ W d < 2 ^ (Δ + 1) * d := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by intro h; rw [h, mul_zero] at hk; exact Nat.succ_ne_zero _ hk
  have hd0 : d ≠ 0 := by intro h; rw [h, zero_mul] at hk; exact Nat.succ_ne_zero _ hk
  have hw := congrArg W hk
  rw [hadd d k hd0 hk0] at hw
  have hk_le : k ≤ 2 ^ W k := OMA.R_Erdos1052_erdos_1052_R2_H2_R19.le_two_pow_weight W hadd hW2 hshift k hk0
  have hexp_le : W d + W k ≤ a + 1 + Δ := by omega
  have h1 : 2 ^ W d * k ≤ 2 ^ (W d + W k) := by
    rw [pow_add]
    exact Nat.mul_le_mul_left _ hk_le
  have h2 : 2 ^ (W d + W k) ≤ 2 ^ (a + 1 + Δ) := pow_le_pow_right₀ (by decide) hexp_le
  have h3 : 2 ^ (a + 1 + Δ) = 2 ^ (Δ + 1) * 2 ^ a := by rw [pow_add, pow_add]; ring
  have h4 : 2 ^ (Δ + 1) * 2 ^ a < 2 ^ (Δ + 1) * (d * k) := by
    have hpos : 0 < 2 ^ (Δ + 1) := by positivity
    have : 2 ^ a < d * k := by rw [← hk]; exact Nat.lt_succ_self _
    exact Nat.mul_lt_mul_of_pos_left this hpos
  have h5 : 2 ^ W d * k < (2 ^ (Δ + 1) * d) * k := by
    calc 2 ^ W d * k ≤ 2 ^ (W d + W k) := h1
      _ ≤ 2 ^ (a + 1 + Δ) := h2
      _ = 2 ^ (Δ + 1) * 2 ^ a := h3
      _ < 2 ^ (Δ + 1) * (d * k) := h4
      _ = (2 ^ (Δ + 1) * d) * k := by ring
  exact Nat.lt_of_mul_lt_mul_right h5

private lemma quot_weight_bound (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {m a Δ d : ℕ} (hm_div : m ∣ a) (hodd : Odd (a / m))
    (hwa : W (2 ^ a + 1) ≤ a + 1 + Δ)
    (hd : d ∣ (2 ^ a + 1) / (2 ^ m + 1)) :
    2 ^ (W (2 ^ m + 1) + W d) < 2 ^ (Δ + 1) * ((2 ^ m + 1) * d) := by
  obtain ⟨t, ht⟩ := hm_div
  have htm : a / m = t := by
    by_cases hm0 : m = 0
    · simp [hm0] at ht; subst ht; simp at hodd
    · rw [ht]; exact Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hm0)
  rw [htm] at hodd
  have hdvd_base : 2 ^ m + 1 ∣ 2 ^ a + 1 := by
    rw [ht, pow_mul]
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (2 ^ m) 1
  have hmul_dvd : (2 ^ m + 1) * d ∣ 2 ^ a + 1 := Nat.mul_dvd_of_dvd_div hdvd_base hd
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul_dvd
    obtain ⟨k, hk⟩ := hmul_dvd
    rw [zero_mul] at hk
    exact Nat.succ_ne_zero _ hk
  have hq0 : 2 ^ m + 1 ≠ 0 := Nat.succ_ne_zero _
  have hlt := two_pow_weight_lt_two_pow_mul_of_dvd W hadd hW2 hshift hwa hmul_dvd
  rwa [hadd _ d hq0 hd0] at hlt

private lemma prime_mod3_ne1_weight_bound (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqm : q = 3 ∨ q % 3 = 2) :
    4 * q ≤ 3 * 2 ^ W q := by
  rcases hqm with rfl | hq2mod3
  · have hW3 : W 3 = 2 := by
      rw [hshift 3 (by decide) (by decide)]
      change W (2 * 2) = 2
      rw [hadd 2 2 two_ne_zero two_ne_zero, hW2]
    rw [hW3]; norm_num
  · have hq_odd : Odd q := hq.odd_of_ne_two hq2
    have h2 : 2 ∣ q + 1 := hq_odd.add_one.two_dvd
    have h3 : 3 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h6 : 6 ∣ q + 1 := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2 h3
    obtain ⟨t, ht⟩ := h6
    have ht0 : t ≠ 0 := by intro h; rw [h, mul_zero] at ht; omega
    have hWt : t ≤ 2 ^ W t := OMA.R_Erdos1052_erdos_1052_R2_H2_R19.le_two_pow_weight W hadd hW2 hshift t ht0
    have hW6 : W 6 = 3 := by
      change W (2 * 3) = 3
      rw [hadd 2 3 two_ne_zero (by decide), hW2, hshift 3 (by decide) (by decide)]
      change 1 + W (2 * 2) = 3
      rw [hadd 2 2 two_ne_zero two_ne_zero, hW2]
    have hWq : W q = 3 + W t := by
      rw [hshift q hq hq2, ht, hadd 6 t (by decide) ht0, hW6]
    rw [hWq, pow_add]
    have ht_mul : 4 * (6 * t) ≤ 3 * (2 ^ 3 * 2 ^ W t) := by
      have : 24 * t ≤ 24 * 2 ^ W t := Nat.mul_le_mul_left 24 hWt
      linarith
    omega

private lemma exists_prime_mod3_ne1_of_mod3_ne1 :
    ∀ t : ℕ, 1 ≤ t → Odd t → t % 3 ≠ 1 → ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ (r = 3 ∨ r % 3 = 2) ∧ r ∣ t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht1 ht_odd htmod
    have ht_gt1 : 1 < t := by omega
    obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd ht_gt1.ne'
    have hr2 : r ≠ 2 := by
      intro h
      rw [h] at hrd
      exact ht_odd.not_two_dvd_nat hrd
    by_cases hrm : r = 3 ∨ r % 3 = 2
    · exact ⟨r, hrp, hr2, hrm, hrd⟩
    · have hr1 : r % 3 = 1 := by
        have : r % 3 ≠ 0 := fun h0 => hrm (Or.inl ((Nat.prime_dvd_prime_iff_eq (by decide) hrp).mp (Nat.dvd_of_mod_eq_zero h0)).symm)
        omega
      obtain ⟨k, hk⟩ := hrd
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        omega
      have hk_lt : k < t := by
        rw [hk]
        exact lt_mul_of_one_lt_left (by omega) hrp.one_lt
      have hk_odd : Odd k := by
        rcases Nat.even_or_odd k with hev | hod
        · exfalso
          have : Even t := by rw [hk]; exact hev.mul_left r
          exact (Nat.not_even_iff_odd.mpr ht_odd) this
        · exact hod
      have hk_mod : k % 3 ≠ 1 := by
        intro hk1m
        apply htmod
        rw [hk, Nat.mul_mod, hr1, hk1m]
      obtain ⟨r', hr'p, hr'2, hr'm, hr'd⟩ := ih k hk_lt hk1 hk_odd hk_mod
      exact ⟨r', hr'p, hr'2, hr'm, hr'd.trans ⟨r, by rw [hk, mul_comm]⟩⟩

private lemma prime_mod8_eq3_weight_bound (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 3) :
    4 * p ≤ 3 * 2 ^ W p := by
  by_cases hp3 : p = 3
  · exact prime_mod3_ne1_weight_bound W hadd hW2 hshift hp (by omega) (Or.inl hp3)
  · have hp2 : p ≠ 2 := by omega
    have h4 : 4 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨t, ht⟩ := h4
    have ht1 : 1 ≤ t := by omega
    have ht_odd : Odd t := by
      rcases Nat.even_or_odd t with ⟨k, hk⟩ | hod
      · exfalso; omega
      · exact hod
    have ht_mod3 : t % 3 ≠ 1 := by
      intro h1
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      exact hp3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h3p).symm
    obtain ⟨r, hrp, hr2, hrm, hrd⟩ := exists_prime_mod3_ne1_of_mod3_ne1 t ht1 ht_odd ht_mod3
    obtain ⟨m, hm⟩ := hrd
    have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hm; omega
    have hrb := prime_mod3_ne1_weight_bound W hadd hW2 hshift hrp hr2 hrm
    have hmb := OMA.R_Erdos1052_erdos_1052_R2_H2_R19.le_two_pow_weight W hadd hW2 hshift m hm0
    have hWt : 4 * t ≤ 3 * 2 ^ W t := by
      rw [hm, hadd r m hrp.ne_zero hm0, pow_add]
      calc 4 * (r * m) = (4 * r) * m := by ring
        _ ≤ (3 * 2 ^ W r) * 2 ^ W m := Nat.mul_le_mul hrb hmb
        _ = 3 * (2 ^ W r * 2 ^ W m) := by ring
    have hW4 : W 4 = 2 := by
      change W (2 * 2) = 2
      rw [hadd 2 2 two_ne_zero two_ne_zero, hW2]
    have hWp : W p = 2 + W t := by
      rw [hshift p hp hp2, ht, hadd 4 t (by decide) (by omega), hW4]
    rw [hWp, pow_add]
    calc 4 * p ≤ 4 * (p + 1) := by omega
      _ = 4 * (4 * t) := by rw [ht]
      _ ≤ 4 * (3 * 2 ^ W t) := Nat.mul_le_mul_left 4 hWt
      _ = 3 * (2 ^ 2 * 2 ^ W t) := by ring

private lemma bad_prime_weight_bound (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hcond : q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3) :
    4 * q ≤ 3 * 2 ^ W q := by
  rcases hcond with h3 | h32 | h83
  · exact prime_mod3_ne1_weight_bound W hadd hW2 hshift hq hq2 (Or.inl h3)
  · exact prime_mod3_ne1_weight_bound W hadd hW2 hshift hq hq2 (Or.inr h32)
  · exact prime_mod8_eq3_weight_bound W hadd hW2 hshift hq h83

private lemma prod_prime_pow_dvd_self {n : ℕ} (hn : n ≠ 0) :
    ∀ F ⊆ n.primeFactors, ∀ f : ℕ → ℕ, (∀ q ∈ F, f q ≤ n.factorization q) →
      (∏ q ∈ F, q ^ f q) ∣ n := by
  classical
  intro F hsub f hf
  induction F using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hsub_s : s ⊆ n.primeFactors := fun x hx => hsub (mem_insert_of_mem hx)
    have ih' := ih hsub_s (fun r hr => hf r (mem_insert_of_mem hr))
    have hqm : q ∈ n.primeFactors := hsub (mem_insert_self q s)
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hqd : q ^ f q ∣ n :=
      (hqp.pow_dvd_iff_le_factorization hn).mpr (hf q (mem_insert_self q s))
    have hcop : Nat.Coprime (q ^ f q) (∏ r ∈ s, r ^ f r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hrp : r.Prime := Nat.prime_of_mem_primeFactors (hsub_s hr)
      have hqr : q ≠ r := fun h => hq (h ▸ hr)
      exact (hqp.coprime_iff_not_dvd.mpr fun h =>
        hqr ((Nat.prime_dvd_prime_iff_eq hqp hrp).mp h)).pow _ _
    rw [Finset.prod_insert hq]
    exact hcop.mul_dvd_of_dvd_of_dvd hqd ih'

private lemma four_pow_mul_le_three_pow_mul_weight (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    (F : Finset ℕ) (f : ℕ → ℕ)
    (hF : ∀ q ∈ F, q.Prime ∧ q ≠ 2 ∧ (q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3)) :
    let d := ∏ q ∈ F, q ^ f q
    let M := ∑ q ∈ F, f q
    4 ^ M * d ≤ 3 ^ M * 2 ^ W d := by
  intro d M
  have hpoint : ∀ q ∈ F, 4 ^ f q * q ^ f q ≤ 3 ^ f q * 2 ^ W (q ^ f q) := by
    intro q hq
    obtain ⟨hqp, hq2, hcond⟩ := hF q hq
    have hsingle := bad_prime_weight_bound W hadd hW2 hshift hqp hq2 hcond
    have hpow := Nat.pow_le_pow_left hsingle (f q)
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm (W q) (f q)] at hpow
    rwa [OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_pow W hadd q hqp.ne_zero (f q)]
  have hprod := Finset.prod_le_prod' hpoint
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  have h4 : (∏ q ∈ F, 4 ^ f q) = 4 ^ M := Finset.prod_pow_eq_pow_sum _ _ _
  have h3 : (∏ q ∈ F, 3 ^ f q) = 3 ^ M := Finset.prod_pow_eq_pow_sum _ _ _
  have h2W : (∏ q ∈ F, 2 ^ W (q ^ f q)) = 2 ^ W d := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    exact (OMA.R_Erdos1052_erdos_1052_R2_H2_R19.weight_prod W hadd F
      (fun q => q ^ f q) (fun q hq => pow_ne_zero _ (hF q hq).1.ne_zero)).symm
  simpa only [h4, h3, h2W] using hprod

private lemma four_pow_lt_three_pow_mul_of_bad_factors (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a Δ : ℕ} (ha1 : 1 ≤ a) (hwa : W (2 ^ a + 1) ≤ a + 1 + Δ)
    (F : Finset ℕ) (hFsub : F ⊆ (2 ^ a + 1).primeFactors)
    (hFbad : ∀ q ∈ F, q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3) :
    let M := ∑ q ∈ F, (2 ^ a + 1).factorization q
    4 ^ M < 3 ^ M * 2 ^ (Δ + 1) := by
  intro M
  have ha0 : 2 ^ a + 1 ≠ 0 := Nat.succ_ne_zero _
  let d := ∏ q ∈ F, q ^ (2 ^ a + 1).factorization q
  have hd_dvd : d ∣ 2 ^ a + 1 :=
    prod_prime_pow_dvd_self ha0 F hFsub _ (fun _ _ => le_rfl)
  have hd_pos : 0 < d := Finset.prod_pos fun q hq =>
    pow_pos (Nat.prime_of_mem_primeFactors (hFsub hq)).pos _
  have hF : ∀ q ∈ F, q.Prime ∧ q ≠ 2 ∧ (q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3) := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors (hFsub hq)
    have hqd := Nat.dvd_of_mem_primeFactors (hFsub hq)
    have hq2 : q ≠ 2 := by
      intro h2
      rw [h2] at hqd
      have hmod2 : (2 ^ a + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hqd
      rw [show a = (a - 1) + 1 by omega, pow_succ] at hmod2
      omega
    exact ⟨hqp, hq2, hFbad q hq⟩
  have hle := four_pow_mul_le_three_pow_mul_weight W hadd hW2 hshift F (fun q => (2 ^ a + 1).factorization q) hF
  have hlt := two_pow_weight_lt_two_pow_mul_of_dvd W hadd hW2 hshift hwa hd_dvd
  have hmul_lt : 3 ^ M * 2 ^ W d < 3 ^ M * (2 ^ (Δ + 1) * d) :=
    Nat.mul_lt_mul_of_pos_left hlt (by positivity)
  have hchain : 4 ^ M * d < (3 ^ M * 2 ^ (Δ + 1)) * d := by
    calc 4 ^ M * d ≤ 3 ^ M * 2 ^ W d := hle
      _ < 3 ^ M * (2 ^ (Δ + 1) * d) := hmul_lt
      _ = (3 ^ M * 2 ^ (Δ + 1)) * d := by ring
  exact Nat.lt_of_mul_lt_mul_right hchain

private lemma prime_dvd_two_pow_odd_add_one_mod8 {u p : ℕ} (hu : Odd u)
    (hp : p.Prime) (hdvd : p ∣ 2 ^ u + 1) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hdvd
    have hmod : (2 ^ u + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have : 1 ≤ u := hu.pos
    rw [show u = (u - 1) + 1 by omega, pow_succ] at hmod
    omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hu
  have hz : (2 : ZMod p) ^ (2 * k + 1) = -1 := by
    have h0 : ((2 ^ (2 * k + 1) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ (2 * k + 1) + 1) p).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ (k + 1), ?_⟩
    calc -2 = 2 * (-1 : ZMod p) := by ring
      _ = 2 * (2 : ZMod p) ^ (2 * k + 1) := by rw [hz]
      _ = (2 : ZMod p) ^ (k + 1) * (2 : ZMod p) ^ (k + 1) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        ring
  exact (ZMod.exists_sq_eq_neg_two_iff (p := p) hp2).mp hsq

private lemma exists_prime_mod8_eq3_of_mod8_eq3 :
    ∀ M : ℕ, 1 ≤ M → M % 8 = 3 →
      (∀ p : ℕ, p.Prime → p ∣ M → p % 8 = 1 ∨ p % 8 = 3) →
      ∃ q : ℕ, q.Prime ∧ q % 8 = 3 ∧ q ∣ M := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro hM1 hM8 hall
    have hMgt : 1 < M := by omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hMgt.ne'
    rcases hall p hp hpd with hp1 | hp3
    · obtain ⟨k, hk⟩ := hpd
      have hk1 : 1 ≤ k := by
        by_contra h0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        omega
      have hk_lt : k < M := by
        rw [hk]
        exact lt_mul_of_one_lt_left (by omega) hp.one_lt
      have hk8 : k % 8 = 3 := by
        have : M % 8 = (p * k) % 8 := by rw [hk]
        rw [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at this
        omega
      obtain ⟨q, hqp, hq3, hqd⟩ := ih k hk_lt hk1 hk8 fun r hr hrd =>
        hall r hr (hrd.trans ⟨p, by rw [hk, mul_comm]⟩)
      exact ⟨q, hqp, hq3, hqd.trans ⟨p, by rw [hk, mul_comm]⟩⟩
    · exact ⟨p, hp, hp3, hpd⟩

private lemma three_dvd_two_pow_odd_add_one {n : ℕ} (hn : Odd n) : 3 ∣ 2 ^ n + 1 := by
  have hmod : 2 ^ n % 3 = 2 := by
    obtain ⟨k, rfl⟩ := hn
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  exact Nat.dvd_of_mod_eq_zero (by omega)

private lemma odd_prime_dvd_div3_mod8_eq3 (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q % 8 = 3 ∧ q ∣ (2 ^ p + 1) / 3 := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have h3_dvd : 3 ∣ 2 ^ p + 1 := three_dvd_two_pow_odd_add_one hp_odd
  obtain ⟨M, hM⟩ := id h3_dvd
  have hMeq : (2 ^ p + 1) / 3 = M := by rw [hM, Nat.mul_div_cancel_left _ (by decide)]
  rw [hMeq]
  have hM1 : 1 ≤ M := by
    by_contra h0
    have : M = 0 := by omega
    rw [this, mul_zero] at hM
    exact Nat.succ_ne_zero _ hM
  have h8_2p : 8 ∣ 2 ^ p := by
    obtain ⟨s, hs⟩ : ∃ s, p = s + 3 := ⟨p - 3, by omega⟩
    rw [hs, pow_add]
    exact dvd_mul_left 8 (2 ^ s)
  have hM8 : M % 8 = 3 := by
    obtain ⟨t, ht⟩ := h8_2p
    have : (3 * M) % 8 = 1 := by rw [← hM, ht]; omega
    omega
  have hnot3 : ¬ 3 ∣ M := by
    intro h3M
    have h9 : 9 ∣ 2 ^ p + 1 := by
      obtain ⟨m, hm⟩ := h3M
      exact ⟨m, by rw [hM, hm]; ring⟩
    have hp3 : p % 3 ≠ 0 := by
      intro h0
      have := (Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hm9 : (2 ^ p + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h9
    have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
      have hp_mod2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
      omega
    have hq_quo : ∃ k, p = 6 * k + 1 ∨ p = 6 * k + 5 := ⟨p / 6, by omega⟩
    obtain ⟨k, hk | hk⟩ := hq_quo
    · have h26 : (2 ^ (6 * k + 1)) % 9 = 2 := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      rw [hk] at hm9
      omega
    · have h26 : (2 ^ (6 * k + 5)) % 9 = 5 := by
        rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
        norm_num
      rw [hk] at hm9
      omega
  have hall : ∀ r : ℕ, r.Prime → r ∣ M → r % 8 = 1 ∨ r % 8 = 3 := fun r hr hrd =>
    prime_dvd_two_pow_odd_add_one_mod8 hp_odd hr (hrd.trans ⟨3, by rw [hM, mul_comm]⟩)
  obtain ⟨q, hqp, hq8, hqd⟩ := exists_prime_mod8_eq3_of_mod8_eq3 M hM1 hM8 hall
  have hq3 : q ≠ 3 := fun h => hnot3 (h ▸ hqd)
  exact ⟨q, hqp, hq3, hq8, hqd⟩

private lemma wagstaff_prime_recursion (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a : ℕ} (ha5 : 5 ≤ a) (ha_odd : Odd a) (hwp : ((2 ^ a + 1) / 3).Prime) :
    W (2 ^ a + 1) = 2 + W (2 ^ (a - 2) + 1) := by
  have h3a : 3 ∣ 2 ^ a + 1 := three_dvd_two_pow_odd_add_one ha_odd
  let q := (2 ^ a + 1) / 3
  have hqeq : 2 ^ a + 1 = 3 * q := (Nat.mul_div_cancel' h3a).symm
  have hq0 : q ≠ 0 := hwp.ne_zero
  have hq_odd : Odd q := by
    rcases Nat.even_or_odd q with hev | hod
    · exfalso
      have : 2 ∣ 2 ^ a + 1 := by rw [hqeq]; exact dvd_mul_of_dvd_right hev.two_dvd 3
      have ha1 : 1 ≤ a := by omega
      rw [show a = (a - 1) + 1 by omega, pow_succ] at this
      omega
    · exact hod
  have hq2 : q ≠ 2 := by
    intro h
    rw [h] at hq_odd
    exact (by decide : ¬ Odd 2) hq_odd
  have hW3 : W 3 = 2 := by
    rw [hshift 3 (by decide) (by decide)]
    change W (2 * 2) = 2
    rw [hadd 2 2 two_ne_zero two_ne_zero, hW2]
  have ha_sub : 4 * (2 ^ (a - 2) + 1) = 2 ^ a + 4 := by
    have : a = (a - 2) + 2 := by omega
    conv_rhs => rw [this, pow_add]
    ring
  have h3_sub : 3 ∣ 2 ^ (a - 2) + 1 :=
    three_dvd_two_pow_odd_add_one (by obtain ⟨k, hk⟩ := ha_odd; exact ⟨k - 1, by omega⟩)
  have hq1_eq : q + 1 = 4 * ((2 ^ (a - 2) + 1) / 3) := by
    have hmul : 3 * (q + 1) = 3 * (4 * ((2 ^ (a - 2) + 1) / 3)) := by
      have hc := Nat.mul_div_cancel' h3_sub
      calc 3 * (q + 1) = 3 * q + 3 := by ring
        _ = 2 ^ a + 4 := by rw [← hqeq]
        _ = 4 * (2 ^ (a - 2) + 1) := ha_sub.symm
        _ = 4 * (3 * ((2 ^ (a - 2) + 1) / 3)) := by rw [hc]
        _ = 3 * (4 * ((2 ^ (a - 2) + 1) / 3)) := by ring
    exact Nat.mul_left_cancel (by decide) hmul
  have hW4 : W 4 = 2 := by
    change W (2 * 2) = 2
    rw [hadd 2 2 two_ne_zero two_ne_zero, hW2]
  have hq_sub0 : (2 ^ (a - 2) + 1) / 3 ≠ 0 := by
    have hle : 3 ≤ 2 ^ (a - 2) + 1 := by
      have : 2 ^ 3 ≤ 2 ^ (a - 2) := pow_le_pow_right₀ (by decide) (by omega)
      omega
    exact (Nat.div_pos hle (by decide)).ne'
  have hWsub : W (2 ^ (a - 2) + 1) = 2 + W ((2 ^ (a - 2) + 1) / 3) := by
    conv_lhs => rw [← Nat.mul_div_cancel' h3_sub]
    rw [hadd 3 _ (by decide) hq_sub0, hW3]
  rw [hqeq, hadd 3 q (by decide) hq0, hW3, hshift q hwp hq2, hq1_eq,
    hadd 4 _ (by decide) hq_sub0, hW4, hWsub]

private lemma three_pow_succ_dvd_two_pow_odd_mul_three_pow :
    ∀ k x : ℕ, Odd x → 3 ^ (k + 1) ∣ 2 ^ (3 ^ k * x) + 1 := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simpa using three_dvd_two_pow_odd_add_one hx
  | succ k ih =>
    intro x hx
    let y := 3 ^ k * x
    have hy_odd : Odd y := (by decide : Odd (3 : ℕ)).pow.mul hx
    obtain ⟨M, hM⟩ := ih x hx
    have hy_cubic : 2 ^ (3 ^ (k + 1) * x) + 1 = (2 ^ y + 1) * (2 ^ (2 * y) + 1 - 2 ^ y) := by
      have hle : 2 ^ y ≤ 2 ^ (2 * y) + 1 :=
        (pow_le_pow_right₀ (by decide) (by omega : y ≤ 2 * y)).trans (Nat.le_succ _)
      have hmul_eq : 2 ^ (3 ^ (k + 1) * x) + 1 = (2 ^ y) ^ 3 + 1 := by
        dsimp [y]
        have hexp : 3 ^ (k + 1) * x = (3 ^ k * x) * 3 := by rw [pow_succ]; ring
        rw [hexp, pow_mul]
      rw [hmul_eq]
      zify [hle]
      have hsq : (2 : ℤ) ^ (2 * y) = ((2 : ℤ) ^ y) ^ 2 := by rw [mul_comm, pow_mul]
      rw [hsq]
      ring
    have hK3 : 3 ∣ 2 ^ (2 * y) + 1 - 2 ^ y := by
      have hle : 2 ^ y ≤ 2 ^ (2 * y) + 1 :=
        (pow_le_pow_right₀ (by decide) (by omega : y ≤ 2 * y)).trans (Nat.le_succ _)
      have hz_dvd : (3 : ℤ) ∣ ((2 ^ (2 * y) + 1 - 2 ^ y : ℕ) : ℤ) := by
        zify [hle]
        have hsq : (2 : ℤ) ^ (2 * y) = ((2 : ℤ) ^ y) ^ 2 := by rw [mul_comm, pow_mul]
        have hrel : (2 : ℤ) ^ (2 * y) + 1 - (2 : ℤ) ^ y = ((2 : ℤ) ^ y + 1) ^ 2 - 3 * (2 : ℤ) ^ y := by
          rw [hsq]; ring
        have hMz : ((2 : ℤ) ^ y + 1) = (3 : ℤ) ^ (k + 1) * M := by exact_mod_cast hM
        rw [hrel, hMz, pow_succ 3 k]
        refine ⟨3 * ((3 ^ k : ℤ) * M) ^ 2 - (2 : ℤ) ^ y, by ring⟩
      exact Int.ofNat_dvd.mp hz_dvd
    obtain ⟨K, hK⟩ := hK3
    rw [hy_cubic, hM, hK]
    refine ⟨M * K, ?_⟩
    rw [pow_succ 3 (k + 1)]
    ring

private lemma odd_lte_three {a : ℕ} (ha_odd : Odd a) :
    3 ^ (a.factorization 3 + 1) ∣ 2 ^ a + 1 := by
  have ha0 : a ≠ 0 := ha_odd.pos.ne'
  let k := a.factorization 3
  let x := ordCompl[3] a
  have hax : 3 ^ k * x = a := Nat.ordProj_mul_ordCompl_eq_self a 3
  have hx_dvd : x ∣ a := ⟨3 ^ k, by rw [← hax, mul_comm]⟩
  have hx_odd : Odd x := by
    rcases Nat.even_or_odd x with hev | hod
    · exfalso
      have : Even a := hx_dvd.elim fun t ht => by rw [ht]; exact hev.mul_right t
      exact (Nat.not_even_iff_odd.mpr ha_odd) this
    · exact hod
  simpa only [hax] using three_pow_succ_dvd_two_pow_odd_mul_three_pow k x hx_odd

private lemma zmod8_three_pow_cases (n : ℕ) :
    (Even n → (3 : ZMod 8) ^ n = 1) ∧ (Odd n → (3 : ZMod 8) ^ n = 3) := by
  have hsq : ∀ m : ℕ, (3 : ZMod 8) ^ (2 * m) = 1 := by
    intro m
    rw [pow_mul, show (3 : ZMod 8) ^ 2 = 1 by decide, one_pow]
  constructor
  · rintro ⟨m, rfl⟩
    rw [← two_mul]
    exact hsq m
  · rintro ⟨m, rfl⟩
    rw [pow_succ, hsq m, one_mul]

private lemma odd_M3_even {a : ℕ} (ha9 : 9 ≤ a) (ha_odd : Odd a) :
    let N := 2 ^ a + 1
    let M3 := ∑ q ∈ N.primeFactors.filter (fun q => q % 8 = 3), N.factorization q
    Even M3 ∧ 2 ≤ M3 := by
  intro N M3
  have hN0 : N ≠ 0 := Nat.succ_ne_zero _
  let F := N.primeFactors.filter (fun q => q % 8 = 3)
  have hall : ∀ q ∈ N.primeFactors, q % 8 = 1 ∨ q % 8 = 3 := fun q hq =>
    prime_dvd_two_pow_odd_add_one_mod8 ha_odd (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq)
  have hN_eq : N = ∏ q ∈ N.primeFactors, q ^ N.factorization q := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hZ8_pow : ∀ q ∈ N.primeFactors,
      ((q : ZMod 8) ^ N.factorization q) = if q ∈ F then (3 : ZMod 8) ^ N.factorization q else 1 := by
    intro q hq
    split_ifs with hmem
    · have h8 : q % 8 = 3 := (Finset.mem_filter.mp hmem).2
      have : (q : ZMod 8) = 3 := by
        rw [← ZMod.natCast_mod q 8, h8]; rfl
      rw [this]
    · have h1 : q % 8 = 1 := by
        have hm := hall q hq
        have hn : q % 8 ≠ 3 := fun h => hmem (Finset.mem_filter.mpr ⟨hq, h⟩)
        omega
      have : (q : ZMod 8) = 1 := by
        rw [← ZMod.natCast_mod q 8, h1]; rfl
      rw [this, one_pow]
  have hN_mod8 : (N : ZMod 8) = 1 := by
    obtain ⟨s, hs⟩ : ∃ s, a = s + 3 := ⟨a - 3, by omega⟩
    dsimp [N]
    rw [hs, pow_add]
    push_cast
    rw [show (8 : ZMod 8) = 0 by decide, mul_zero, zero_add]
  have hZ8_prod : (N : ZMod 8) = (3 : ZMod 8) ^ M3 := by
    calc (N : ZMod 8) = ((∏ q ∈ N.primeFactors, q ^ N.factorization q : ℕ) : ZMod 8) := by
          conv_lhs => rw [hN_eq]
      _ = ∏ q ∈ N.primeFactors, (q : ZMod 8) ^ N.factorization q := by push_cast; rfl
      _ = ∏ q ∈ N.primeFactors, if q ∈ F then (3 : ZMod 8) ^ N.factorization q else 1 :=
          Finset.prod_congr rfl hZ8_pow
      _ = ∏ q ∈ F, (3 : ZMod 8) ^ N.factorization q := by
          rw [← Finset.prod_filter]
          congr 1
          rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      _ = (3 : ZMod 8) ^ M3 := Finset.prod_pow_eq_pow_sum _ _ _
  have h3pow : (3 : ZMod 8) ^ M3 = 1 := hZ8_prod.symm.trans hN_mod8
  have hM3_even : Even M3 := by
    rcases Nat.even_or_odd M3 with hev | hod
    · exact hev
    · exfalso
      have hbad := (zmod8_three_pow_cases M3).2 hod
      rw [h3pow] at hbad
      exact (by decide : (1 : ZMod 8) ≠ 3) hbad
  have h3dvd : 3 ∣ N := three_dvd_two_pow_odd_add_one ha_odd
  have h3mem : 3 ∈ F := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨by decide, h3dvd, hN0⟩, by decide⟩
  have hM3_ge1 : 1 ≤ M3 := by
    have h1 : 1 ≤ N.factorization 3 := (by decide : Nat.Prime 3).factorization_pos_of_dvd hN0 h3dvd
    have hle : N.factorization 3 ≤ M3 :=
      Finset.single_le_sum (f := N.factorization) (fun _ _ => Nat.zero_le _) h3mem
    omega
  have hM3_ge2 : 2 ≤ M3 := by
    rcases hM3_even with ⟨k, hk⟩
    omega
  exact ⟨hM3_even, hM3_ge2⟩

private lemma odd_prime_factors_lower_bound_M3 {a : ℕ} (_ha9 : 9 ≤ a) (ha_odd : Odd a) :
    let N := 2 ^ a + 1
    let M3 := ∑ q ∈ N.primeFactors.filter (fun q => q % 8 = 3), N.factorization q
    a.factorization 3 + 1 + (a.primeFactors.erase 3).card ≤ M3 := by
  classical
  intro N M3
  have ha0 : a ≠ 0 := ha_odd.pos.ne'
  have hN0 : N ≠ 0 := Nat.succ_ne_zero _
  let F := N.primeFactors.filter (fun q => q % 8 = 3)
  let P := a.primeFactors.erase 3
  let qOf : ℕ → ℕ := fun p =>
    if h : p.Prime ∧ 5 ≤ p then (odd_prime_dvd_div3_mod8_eq3 p h.1 h.2).choose else 0
  have hp_cond : ∀ p ∈ P, p.Prime ∧ 5 ≤ p := by
    intro p hp
    have hpm : p ∈ a.primeFactors := Finset.mem_of_mem_erase hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hp3 : p ≠ 3 := Finset.ne_of_mem_erase hp
    have hpd : p ∣ a := Nat.dvd_of_mem_primeFactors hpm
    have hp_odd : Odd p := by
      rcases Nat.even_or_odd p with hev | hod
      · exfalso
        have : Even a := hpd.elim fun t ht => by rw [ht]; exact hev.mul_right t
        exact (Nat.not_even_iff_odd.mpr ha_odd) this
      · exact hod
    have := hpp.two_le
    have := Nat.odd_iff.mp hp_odd
    exact ⟨hpp, by omega⟩
  have hq_spec : ∀ p ∈ P,
      (qOf p).Prime ∧ qOf p ≠ 3 ∧ qOf p % 8 = 3 ∧ qOf p ∣ (2 ^ p + 1) / 3 := by
    intro p hp
    have hc := hp_cond p hp
    dsimp [qOf]
    rw [dif_pos hc]
    exact (odd_prime_dvd_div3_mod8_eq3 p hc.1 hc.2).choose_spec
  have hq_dvd_N : ∀ p ∈ P, qOf p ∣ N := by
    intro p hp
    have hc := hp_cond p hp
    have hq := hq_spec p hp
    have hpd : p ∣ a := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    obtain ⟨t, ht⟩ := hpd
    have ht_odd : Odd t := by
      rcases Nat.even_or_odd t with hev | hod
      · exfalso
        have : Even a := by rw [ht]; exact hev.mul_left p
        exact (Nat.not_even_iff_odd.mpr ha_odd) this
      · exact hod
    have hpa : 2 ^ p + 1 ∣ N := by
      dsimp [N]
      rw [ht, pow_mul]
      simpa only [one_pow] using ht_odd.nat_add_dvd_pow_add_pow (2 ^ p) 1
    have h3p : 3 ∣ 2 ^ p + 1 := three_dvd_two_pow_odd_add_one (hc.1.odd_of_ne_two (by omega))
    exact (dvd_trans (dvd_mul_left (qOf p) 3) (Nat.mul_dvd_of_dvd_div h3p hq.2.2.2)).trans hpa
  have hq_inj : Set.InjOn qOf ↑P := by
    intro p1 hp1 p2 hp2 heq
    by_contra hne
    have h1 := hp_cond p1 hp1
    have h2 := hp_cond p2 hp2
    have hq1 := hq_spec p1 hp1
    have hq2 := hq_spec p2 hp2
    let q := qOf p1
    have hd_p1 : q ∣ 2 ^ p1 + 1 :=
      dvd_trans (dvd_mul_left q 3) (Nat.mul_dvd_of_dvd_div
        (three_dvd_two_pow_odd_add_one (h1.1.odd_of_ne_two (by omega))) hq1.2.2.2)
    have hd_p2 : q ∣ 2 ^ p2 + 1 := by
      dsimp only [q]
      rw [heq]
      exact dvd_trans (dvd_mul_left (qOf p2) 3) (Nat.mul_dvd_of_dvd_div
        (three_dvd_two_pow_odd_add_one (h2.1.odd_of_ne_two (by omega))) hq2.2.2.2)
    have : Fact q.Prime := ⟨hq1.1⟩
    have hz1 : (2 : ZMod q) ^ (2 * p1) = 1 := by
      have h0 : ((2 ^ p1 + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hd_p1
      push_cast at h0
      have hneg : (2 : ZMod q) ^ p1 = -1 := eq_neg_of_add_eq_zero_left h0
      rw [mul_comm, pow_mul, hneg]; ring
    have hz2 : (2 : ZMod q) ^ (2 * p2) = 1 := by
      have h0 : ((2 ^ p2 + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hd_p2
      push_cast at h0
      have hneg : (2 : ZMod q) ^ p2 = -1 := eq_neg_of_add_eq_zero_left h0
      rw [mul_comm, pow_mul, hneg]; ring
    have ho1 : orderOf (2 : ZMod q) ∣ 2 * p1 := orderOf_dvd_iff_pow_eq_one.mpr hz1
    have ho2 : orderOf (2 : ZMod q) ∣ 2 * p2 := orderOf_dvd_iff_pow_eq_one.mpr hz2
    have hcop : Nat.Coprime p1 p2 := h1.1.coprime_iff_not_dvd.mpr fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq h1.1 h2.1).mp h)
    have hgcd : Nat.gcd (2 * p1) (2 * p2) = 2 := by rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    have ho_gcd : orderOf (2 : ZMod q) ∣ 2 := hgcd ▸ Nat.dvd_gcd ho1 ho2
    have hsq1 : (2 : ZMod q) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp ho_gcd
    have h3dvd : q ∣ 3 := by
      have h0 : ((3 : ℕ) : ZMod q) = 0 := by
        push_cast
        have : (3 : ZMod q) = (2 : ZMod q) ^ 2 - 1 := by norm_num
        rw [this, hsq1, sub_self]
      exact (ZMod.natCast_eq_zero_iff 3 q).mp h0
    exact hq1.2.1 ((Nat.prime_dvd_prime_iff_eq hq1.1 (by decide)).mp h3dvd)
  let Q := P.image qOf
  have hQ_sub : Q ⊆ F.erase 3 := by
    intro q hqm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hqm
    have hqs := hq_spec p hp
    exact Finset.mem_erase.mpr ⟨hqs.2.1, Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hqs.1, hq_dvd_N p hp, hN0⟩, hqs.2.2.1⟩⟩
  have h3mem : 3 ∈ F := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨by decide, three_dvd_two_pow_odd_add_one ha_odd, hN0⟩, by decide⟩
  have hM3_split : M3 = N.factorization 3 + ∑ q ∈ F.erase 3, N.factorization q :=
    (Finset.add_sum_erase F N.factorization h3mem).symm
  have h3_lb : a.factorization 3 + 1 ≤ N.factorization 3 :=
    ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hN0).mp (odd_lte_three ha_odd)
  have hQ_lb : Q.card ≤ ∑ q ∈ F.erase 3, N.factorization q := by
    calc Q.card = ∑ _q ∈ Q, 1 := by simp
      _ ≤ ∑ q ∈ Q, N.factorization q := by
          refine Finset.sum_le_sum fun q hqm => ?_
          have hqF : q ∈ N.primeFactors := Finset.mem_of_mem_filter _ (Finset.mem_of_mem_erase (hQ_sub hqm))
          exact (Nat.prime_of_mem_primeFactors hqF).factorization_pos_of_dvd hN0
            (Nat.dvd_of_mem_primeFactors hqF)
      _ ≤ ∑ q ∈ F.erase 3, N.factorization q :=
          Finset.sum_le_sum_of_subset hQ_sub
  dsimp only [Q] at hQ_lb
  rw [Finset.card_image_of_injOn hq_inj] at hQ_lb
  change (a.primeFactors.erase 3).card ≤ ∑ q ∈ F.erase 3, N.factorization q at hQ_lb
  omega

private lemma four_pow_gt_three_pow_mul_four_of_ge5 :
    ∀ k : ℕ, 5 ≤ k → 3 ^ k * 4 < 4 ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm5 : 5 ≤ m
    · have ihm := ih hm5
      calc 3 ^ (m + 1) * 4 = 3 * (3 ^ m * 4) := by rw [pow_succ]; ring
        _ < 3 * 4 ^ m := Nat.mul_lt_mul_of_pos_left ihm (by decide)
        _ ≤ 4 * 4 ^ m := Nat.mul_le_mul_right _ (by decide)
        _ = 4 ^ (m + 1) := by rw [pow_succ]; ring
    · have hm4 : m = 4 := by omega
      subst hm4
      norm_num

private lemma delta1_M3_eq_two_or_four (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a : ℕ} (ha9 : 9 ≤ a) (ha_odd : Odd a) (hwa : W (2 ^ a + 1) ≤ a + 2) :
    let N := 2 ^ a + 1
    let M3 := ∑ q ∈ N.primeFactors.filter (fun q => q % 8 = 3), N.factorization q
    M3 = 2 ∨ M3 = 4 := by
  intro N M3
  obtain ⟨hM3_even, hM3_ge2⟩ := odd_M3_even ha9 ha_odd
  have hpow := four_pow_lt_three_pow_mul_of_bad_factors W hadd hW2 hshift (by omega : 1 ≤ a) (Δ := 1) hwa
    (N.primeFactors.filter (fun q => q % 8 = 3)) (Finset.filter_subset _ _)
    (fun q hq => Or.inr (Or.inr (Finset.mem_filter.mp hq).2))
  change 4 ^ M3 < 3 ^ M3 * 2 ^ (1 + 1) at hpow
  have hM3_le4 : M3 ≤ 4 := by
    by_contra hgt
    have := four_pow_gt_three_pow_mul_four_of_ge5 M3 (by omega)
    omega
  change Even M3 at hM3_even
  change 2 ≤ M3 at hM3_ge2
  rcases hM3_even with ⟨k, hk⟩
  omega

private lemma delta1_witness_forces_prime_pow (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a p q : ℕ} (ha9 : 9 ≤ a) (ha_odd : Odd a) (hwa : W (2 ^ a + 1) = a + 2)
    (hp : p.Prime) (hp3 : p ≠ 3) (hpa : p ∣ a)
    (hq : q.Prime) (hq3 : q ≠ 3) (hq8 : q % 8 = 3) (hqp : q ∣ 2 ^ p + 1)
    (hbig : 9 * q ≤ 4 * 2 ^ W q) :
    a = p ^ a.factorization p ∧
    (∑ r ∈ (2 ^ a + 1).primeFactors.filter (fun r => r % 8 = 3),
      (2 ^ a + 1).factorization r) = 2 := by
  classical
  let N := 2 ^ a + 1
  let F := N.primeFactors.filter (fun r => r % 8 = 3)
  let M3 := ∑ r ∈ F, N.factorization r
  have ha0 : a ≠ 0 := ha_odd.pos.ne'
  have hN0 : N ≠ 0 := Nat.succ_ne_zero _
  have hM3_24 := delta1_M3_eq_two_or_four W hadd hW2 hshift ha9 ha_odd (le_of_eq hwa)
  have hpa_dvd : 2 ^ p + 1 ∣ N := by
    obtain ⟨t, ht⟩ := hpa
    have ht_odd : Odd t := by
      rcases Nat.even_or_odd t with hev | hod
      · exfalso; have : Even a := by rw [ht]; exact hev.mul_left p
        exact (Nat.not_even_iff_odd.mpr ha_odd) this
      · exact hod
    dsimp [N]
    rw [ht, pow_mul]
    simpa only [one_pow] using ht_odd.nat_add_dvd_pow_add_pow (2 ^ p) 1
  have hqN : q ∣ N := hqp.trans hpa_dvd
  have h3N : 3 ∣ N := three_dvd_two_pow_odd_add_one ha_odd
  have h3F : 3 ∈ F := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide, h3N, hN0⟩, by decide⟩
  have hqF : q ∈ F := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqN, hN0⟩, hq8⟩
  have h3_fac : 1 ≤ N.factorization 3 := (by decide : Nat.Prime 3).factorization_pos_of_dvd hN0 h3N
  have hq_fac : 1 ≤ N.factorization q := hq.factorization_pos_of_dvd hN0 hqN
  have hM3_eq2 : M3 = 2 := by
    by_contra hne2
    have hM3_eq4 : M3 = 4 := hM3_24.resolve_left hne2
    let f' : ℕ → ℕ := fun r =>
      if r = 3 then N.factorization r - 1 else if r = q then N.factorization r - 1 else N.factorization r
    let d' := ∏ r ∈ F, r ^ f' r
    let M' := ∑ r ∈ F, f' r
    have hFsub : F ⊆ N.primeFactors := Finset.filter_subset _ _
    have hM'_eq2 : M' = 2 := by
      have hc1 : ∀ r ∈ F, (if r = 3 then 1 else 0) + (if r = q then 1 else 0) + f' r = N.factorization r := by
        intro r _
        by_cases hr3 : r = 3
        · subst hr3; simp [f', hq3.symm]; omega
        · by_cases hrq : r = q
          · subst hrq; simp [f', hr3]; omega
          · simp [f', hr3, hrq]
      have hsum_all := Finset.sum_congr rfl hc1
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq' F 3 (fun _ => 1), if_pos h3F,
        Finset.sum_ite_eq' F q (fun _ => 1), if_pos hqF] at hsum_all
      change 1 + 1 + M' = M3 at hsum_all
      omega
    have hf'_le : ∀ r ∈ F, f' r ≤ N.factorization r := fun r _ => by
      dsimp [f']; split_ifs <;> omega
    have h3q_dvd : 3 * q * d' ∣ N := by
      have hprod_id : ∀ r ∈ F,
          r ^ ((if r = 3 then 1 else 0) + (if r = q then 1 else 0) + f' r) = r ^ N.factorization r := by
        intro r _
        congr 1
        by_cases hr3 : r = 3
        · subst hr3; simp [f', hq3.symm]; omega
        · by_cases hrq : r = q
          · subst hrq; simp [f', hr3]; omega
          · simp [f', hr3, hrq]
      have hprod_eq : (∏ r ∈ F, r ^ N.factorization r) = (3 * q) * d' := by
        calc ∏ r ∈ F, r ^ N.factorization r
            = ∏ r ∈ F, r ^ ((if r = 3 then 1 else 0) + (if r = q then 1 else 0) + f' r) :=
              Finset.prod_congr rfl fun r hr => (hprod_id r hr).symm
          _ = (∏ r ∈ F, r ^ (if r = 3 then 1 else 0)) * (∏ r ∈ F, r ^ (if r = q then 1 else 0)) * d' := by
              simp only [pow_add, Finset.prod_mul_distrib]; rfl
          _ = (3 * q) * d' := by
              have ha1 : (∏ r ∈ F, r ^ (if r = 3 then 1 else 0)) =
                  ∏ r ∈ F, if r = 3 then 3 else 1 := Finset.prod_congr rfl fun r _ => by split_ifs <;> simp [*]
              have ha2 : (∏ r ∈ F, r ^ (if r = q then 1 else 0)) =
                  ∏ r ∈ F, if r = q then q else 1 := Finset.prod_congr rfl fun r _ => by split_ifs <;> simp [*]
              rw [ha1, ha2, Finset.prod_ite_eq' F 3 (fun _ => 3), if_pos h3F,
                Finset.prod_ite_eq' F q (fun _ => q), if_pos hqF]
      rw [← hprod_eq]
      exact prod_prime_pow_dvd_self hN0 F hFsub _ (fun _ _ => le_rfl)
    have hd'_pos : 0 < d' := Finset.prod_pos fun r hr =>
      pow_pos (Nat.prime_of_mem_primeFactors (hFsub hr)).pos _
    have hF_prop : ∀ r ∈ F, r.Prime ∧ r ≠ 2 ∧ (r = 3 ∨ r % 3 = 2 ∨ r % 8 = 3) := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors (hFsub hr)
      have hr8 : r % 8 = 3 := (Finset.mem_filter.mp hr).2
      exact ⟨hrp, by omega, Or.inr (Or.inr hr8)⟩
    have hle_d' := four_pow_mul_le_three_pow_mul_weight W hadd hW2 hshift F f' hF_prop
    dsimp only at hle_d'
    change 4 ^ M' * d' ≤ 3 ^ M' * 2 ^ W d' at hle_d'
    rw [hM'_eq2] at hle_d'
    have hlt_full := two_pow_weight_lt_two_pow_mul_of_dvd W hadd hW2 hshift (Δ := 1) (le_of_eq hwa) h3q_dvd
    have hW3 : W 3 = 2 := by
      rw [hshift 3 (by decide) (by decide)]
      change W (2 * 2) = 2
      rw [hadd 2 2 two_ne_zero two_ne_zero, hW2]
    have hWfull : W (3 * q * d') = 2 + W q + W d' := by
      rw [hadd (3 * q) d' (mul_ne_zero (by decide) hq.ne_zero) hd'_pos.ne',
        hadd 3 q (by decide) hq.ne_zero, hW3]
    rw [hWfull, pow_add, pow_add] at hlt_full
    have hbound : 48 * (3 * q * d') ≤ 9 * (2 ^ 2 * 2 ^ W q * 2 ^ W d') := by
      calc 48 * (3 * q * d') = (9 * q) * (16 * d') := by ring
        _ ≤ (4 * 2 ^ W q) * (9 * 2 ^ W d') := Nat.mul_le_mul hbig (by norm_num at hle_d'; exact hle_d')
        _ = 9 * (2 ^ 2 * 2 ^ W q * 2 ^ W d') := by ring
    omega
  have hcard_bound := odd_prime_factors_lower_bound_M3 ha9 ha_odd
  change a.factorization 3 + 1 + (a.primeFactors.erase 3).card ≤ M3 at hcard_bound
  have hp_mem : p ∈ a.primeFactors.erase 3 := Finset.mem_erase.mpr
    ⟨hp3, Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩⟩
  have hcard_ge1 : 1 ≤ (a.primeFactors.erase 3).card := Finset.card_pos.mpr ⟨p, hp_mem⟩
  have hcard_eq1 : (a.primeFactors.erase 3).card = 1 := by omega
  have hfac3_eq0 : a.factorization 3 = 0 := by omega
  have h3not : 3 ∉ a.primeFactors := by
    intro h
    have := (by decide : Nat.Prime 3).factorization_pos_of_dvd ha0 (Nat.dvd_of_mem_primeFactors h)
    omega
  have herase : a.primeFactors.erase 3 = {p} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨hp_mem, fun r hr => ?_⟩
    by_contra hne
    have htwo : ({p, r} : Finset ℕ).card ≤ (a.primeFactors.erase 3).card :=
      Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hp_mem, Finset.singleton_subset_iff.mpr hr⟩)
    rw [Finset.card_pair (Ne.symm hne)] at htwo
    omega
  have hpf_eq : a.primeFactors = {p} := by
    rw [← Finset.erase_eq_of_notMem h3not, herase]
  refine ⟨?_, hM3_eq2⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ha0]
  rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton]

private lemma prime_dvd_two_pow_even_add_one_mod {r u q : ℕ} (hr1 : 1 ≤ r) (hu : Odd u)
    (hq : q.Prime) (hdvd : q ∣ 2 ^ (2 ^ r * u) + 1) :
    q % 2 ^ (r + 1) = 1 := by
  have hq2 : q ≠ 2 := by
    intro h
    subst h
    have hpos : 1 ≤ 2 ^ r * u := Nat.mul_pos Nat.one_le_two_pow hu.pos
    have hmod : (2 ^ (2 ^ r * u) + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [show 2 ^ r * u = (2 ^ r * u - 1) + 1 by omega, pow_succ] at hmod
    omega
  have : Fact q.Prime := ⟨hq⟩
  have h2nz : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hq_2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    exact hq2 ((Nat.dvd_prime Nat.prime_two).mp hq_2 |>.resolve_left hq.ne_one)
  let x : ZMod q := (2 : ZMod q) ^ u
  have hx_pow : x ^ (2 ^ r) = -1 := by
    have h0 : ((2 ^ (2 ^ r * u) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at h0
    dsimp [x]
    rw [← pow_mul, mul_comm u (2 ^ r)]
    exact eq_neg_of_add_eq_zero_left h0
  have hx_not1 : x ^ (2 ^ r) ≠ 1 := by
    rw [hx_pow]
    intro hbad
    apply h2nz
    have htwo : (2 : ZMod q) = 0 := by linear_combination -hbad
    exact htwo
  have hx_lim : x ^ (2 ^ (r + 1)) = 1 := by
    rw [pow_succ 2 r, pow_mul, hx_pow]
    norm_num
  have hord := orderOf_eq_prime_pow (x := x) (p := 2) (n := r) hx_not1 hx_lim
  have hxnz : x ≠ 0 := pow_ne_zero u h2nz
  have hdvd_card := ZMod.orderOf_dvd_card_sub_one hxnz
  rw [hord] at hdvd_card
  obtain ⟨t, ht⟩ := hdvd_card
  have hq1 : 1 ≤ q := hq.pos
  have hpow4 : 4 ≤ 2 ^ (r + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (r + 1) := pow_le_pow_right₀ (by decide) (by omega)
  have hq_eq : q = 2 ^ (r + 1) * t + 1 := by omega
  rw [hq_eq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
  exact Nat.mod_eq_of_lt (by omega)

private lemma fermat_prime_delta_constraint (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a r u Δ : ℕ} (hr4 : 4 ≤ r) (hu : Odd u) (haru : a = 2 ^ r * u)
    (hwa : W (2 ^ a + 1) = a + 1 + Δ) (hfp : (2 ^ (2 ^ r) + 1).Prime) :
    (2 ^ r ≤ W (2 ^ (2 ^ r - 1) + 1) ∧ W (2 ^ (2 ^ r - 1) + 1) ≤ 2 ^ r + Δ) ∧
    (let Nf := 2 ^ (2 ^ r - 1) + 1
     let Mf := ∑ q ∈ Nf.primeFactors.filter (fun q => q % 8 = 3), Nf.factorization q
     Even Mf ∧ 2 ≤ Mf ∧ 4 ^ Mf < 3 ^ Mf * 2 ^ (Δ + 1) ∧
     (2 ^ r - 1).factorization 3 + 1 + ((2 ^ r - 1).primeFactors.erase 3).card ≤ Mf) := by
  have hdvd_f : 2 ^ (2 ^ r) + 1 ∣ 2 ^ a + 1 := by
    rw [haru, pow_mul]
    simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow (2 ^ (2 ^ r)) 1
  have hlt := two_pow_weight_lt_two_pow_mul_of_dvd W hadd hW2 hshift (le_of_eq hwa) hdvd_f
  have hF_ub : W (2 ^ (2 ^ r) + 1) ≤ 2 ^ r + Δ + 1 := by
    by_contra hgt
    have hge : 2 ^ r + Δ + 2 ≤ W (2 ^ (2 ^ r) + 1) := by omega
    have hpow_ge : 2 ^ (2 ^ r + Δ + 2) ≤ 2 ^ W (2 ^ (2 ^ r) + 1) := pow_le_pow_right₀ (by decide) hge
    have h4r : 2 ^ 4 ≤ 2 ^ r := pow_le_pow_right₀ (by decide) hr4
    have hpow16 : 2 ^ 16 ≤ 2 ^ (2 ^ r) := pow_le_pow_right₀ (by decide) h4r
    have hlhs : 2 ^ (2 ^ r + Δ + 2) = 2 ^ (Δ + 1) * (2 * 2 ^ (2 ^ r)) := by
      rw [pow_add, pow_add]; ring
    have hlt2 : 2 ^ (Δ + 1) * (2 * 2 ^ (2 ^ r)) < 2 ^ (Δ + 1) * (2 ^ (2 ^ r) + 1) := by
      rw [← hlhs]; exact lt_of_le_of_lt hpow_ge hlt
    have hcmp := Nat.lt_of_mul_lt_mul_left hlt2
    omega
  have hF2 : 2 ^ (2 ^ r) + 1 ≠ 2 := by
    have h4r : 2 ^ 4 ≤ 2 ^ r := pow_le_pow_right₀ (by decide) hr4
    have hpow16 : 2 ^ 16 ≤ 2 ^ (2 ^ r) := pow_le_pow_right₀ (by decide) h4r
    omega
  have hF1 : 2 ^ (2 ^ r) + 1 + 1 = 2 * (2 ^ (2 ^ r - 1) + 1) := by
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have h2 : 2 ^ r = (2 ^ r - 1) + 1 := by omega
    conv_lhs => rw [h2, pow_succ']
    ring
  have hsub_eq : W (2 ^ (2 ^ r) + 1) = 1 + W (2 ^ (2 ^ r - 1) + 1) := by
    rw [hshift _ hfp hF2, hF1, hadd 2 _ two_ne_zero (Nat.succ_ne_zero _), hW2]
  have hsub_le := OMA.R_Erdos1052_erdos_1052_R2_H2_R19.le_two_pow_weight W hadd hW2 hshift
    (2 ^ (2 ^ r - 1) + 1) (Nat.succ_ne_zero _)
  have hpow_lt : 2 ^ (2 ^ r - 1) < 2 ^ W (2 ^ (2 ^ r - 1) + 1) := by omega
  have hlt_exp : 2 ^ r - 1 < W (2 ^ (2 ^ r - 1) + 1) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hW_bounds : 2 ^ r ≤ W (2 ^ (2 ^ r - 1) + 1) ∧ W (2 ^ (2 ^ r - 1) + 1) ≤ 2 ^ r + Δ := by
    omega
  have hm9 : 9 ≤ 2 ^ r - 1 := by
    have : 2 ^ 4 ≤ 2 ^ r := pow_le_pow_right₀ (by decide) hr4
    omega
  have hm_odd : Odd (2 ^ r - 1) := by
    have hev : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := hev
    exact ⟨t - 1, by omega⟩
  have hm_ub : W (2 ^ (2 ^ r - 1) + 1) ≤ (2 ^ r - 1) + 1 + Δ := by omega
  obtain ⟨hMe, hM2⟩ := odd_M3_even hm9 hm_odd
  let Ff := (2 ^ (2 ^ r - 1) + 1).primeFactors.filter (fun q => q % 8 = 3)
  have hFf : ∀ q ∈ Ff, q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3 := fun _ hq =>
    Or.inr (Or.inr (Finset.mem_filter.mp hq).2)
  have hMlt := four_pow_lt_three_pow_mul_of_bad_factors W hadd hW2 hshift (by omega : 1 ≤ 2 ^ r - 1) hm_ub
    Ff (Finset.filter_subset _ _) hFf
  have hMlb := odd_prime_factors_lower_bound_M3 hm9 hm_odd
  exact ⟨hW_bounds, hMe, hM2, hMlt, hMlb⟩

end GeneralTheory

section Witnesses

private lemma p_2 : Nat.Prime 2 := by norm_num
private lemma p_3 : Nat.Prime 3 := by norm_num
private lemma p_5 : Nat.Prime 5 := by norm_num
private lemma p_7 : Nat.Prime 7 := by norm_num
private lemma p_11 : Nat.Prime 11 := by norm_num
private lemma p_13 : Nat.Prime 13 := by norm_num
private lemma p_17 : Nat.Prime 17 := by norm_num
private lemma p_19 : Nat.Prime 19 := by norm_num
private lemma p_23 : Nat.Prime 23 := by norm_num
private lemma p_29 : Nat.Prime 29 := by norm_num
private lemma p_31 : Nat.Prime 31 := by norm_num
private lemma p_37 : Nat.Prime 37 := by norm_num
private lemma p_41 : Nat.Prime 41 := by norm_num
private lemma p_43 : Nat.Prime 43 := by norm_num
private lemma p_47 : Nat.Prime 47 := by norm_num
private lemma p_53 : Nat.Prime 53 := by norm_num
private lemma p_67 : Nat.Prime 67 := by norm_num
private lemma p_73 : Nat.Prime 73 := by norm_num
private lemma p_79 : Nat.Prime 79 := by norm_num
private lemma p_83 : Nat.Prime 83 := by norm_num
private lemma p_89 : Nat.Prime 89 := by norm_num
private lemma p_97 : Nat.Prime 97 := by norm_num
private lemma p_103 : Nat.Prime 103 := by norm_num
private lemma p_107 : Nat.Prime 107 := by norm_num
private lemma p_109 : Nat.Prime 109 := by norm_num
private lemma p_113 : Nat.Prime 113 := by norm_num
private lemma p_149 : Nat.Prime 149 := by norm_num
private lemma p_151 : Nat.Prime 151 := by norm_num
private lemma p_157 : Nat.Prime 157 := by norm_num
private lemma p_199 : Nat.Prime 199 := by norm_num
private lemma p_227 : Nat.Prime 227 := by norm_num
private lemma p_229 : Nat.Prime 229 := by norm_num
private lemma p_239 : Nat.Prime 239 := by norm_num
private lemma p_241 : Nat.Prime 241 := by norm_num
private lemma p_251 : Nat.Prime 251 := by norm_num
private lemma p_257 : Nat.Prime 257 := by norm_num
private lemma p_269 : Nat.Prime 269 := by norm_num
private lemma p_271 : Nat.Prime 271 := by norm_num
private lemma p_281 : Nat.Prime 281 := by norm_num
private lemma p_331 : Nat.Prime 331 := by norm_num
private lemma p_349 : Nat.Prime 349 := by norm_num
private lemma p_367 : Nat.Prime 367 := by norm_num
private lemma p_397 : Nat.Prime 397 := by norm_num
private lemma p_433 : Nat.Prime 433 := by norm_num
private lemma p_457 : Nat.Prime 457 := by norm_num
private lemma p_601 : Nat.Prime 601 :=
  prime_of_lucas 601 7 [2, 2, 2, 3, 5, 5] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5) rfl rfl
private lemma p_619 : Nat.Prime 619 :=
  prime_of_lucas 619 2 [2, 3, 103] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_103) rfl rfl
private lemma p_641 : Nat.Prime 641 :=
  prime_of_lucas 641 3 [2, 2, 2, 2, 2, 2, 2, 5] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5) rfl rfl
private lemma p_683 : Nat.Prime 683 :=
  prime_of_lucas 683 5 [2, 11, 31] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_11 | exact p_31) rfl rfl
private lemma p_727 : Nat.Prime 727 :=
  prime_of_lucas 727 5 [2, 3, 11, 11] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_11) rfl rfl
private lemma p_743 : Nat.Prime 743 :=
  prime_of_lucas 743 5 [2, 7, 53] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_53) rfl rfl
private lemma p_859 : Nat.Prime 859 :=
  prime_of_lucas 859 2 [2, 3, 11, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_11 | exact p_13) rfl rfl
private lemma p_953 : Nat.Prime 953 :=
  prime_of_lucas 953 3 [2, 2, 2, 7, 17] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_17) rfl rfl
private lemma p_967 : Nat.Prime 967 :=
  prime_of_lucas 967 5 [2, 3, 7, 23] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_23) rfl rfl
private lemma p_1013 : Nat.Prime 1013 :=
  prime_of_lucas 1013 3 [2, 2, 11, 23] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_11 | exact p_23) rfl rfl
private lemma p_1259 : Nat.Prime 1259 :=
  prime_of_lucas 1259 2 [2, 17, 37] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_17 | exact p_37) rfl rfl
private lemma p_1361 : Nat.Prime 1361 :=
  prime_of_lucas 1361 3 [2, 2, 2, 2, 5, 17] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_17) rfl rfl
private lemma p_1613 : Nat.Prime 1613 :=
  prime_of_lucas 1613 3 [2, 2, 13, 31] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_13 | exact p_31) rfl rfl
private lemma p_2113 : Nat.Prime 2113 :=
  prime_of_lucas 2113 5 [2, 2, 2, 2, 2, 2, 3, 11] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_11) rfl rfl
private lemma p_2179 : Nat.Prime 2179 :=
  prime_of_lucas 2179 7 [2, 3, 3, 11, 11] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_11) rfl rfl
private lemma p_2203 : Nat.Prime 2203 :=
  prime_of_lucas 2203 5 [2, 3, 367] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_367) rfl rfl
private lemma p_2393 : Nat.Prime 2393 :=
  prime_of_lucas 2393 3 [2, 2, 2, 13, 23] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_13 | exact p_23) rfl rfl
private lemma p_2731 : Nat.Prime 2731 :=
  prime_of_lucas 2731 3 [2, 3, 5, 7, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_7 | exact p_13) rfl rfl
private lemma p_3671 : Nat.Prime 3671 :=
  prime_of_lucas 3671 13 [2, 5, 367] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_367) rfl rfl
private lemma p_3823 : Nat.Prime 3823 :=
  prime_of_lucas 3823 3 [2, 3, 7, 7, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_13) rfl rfl
private lemma p_4051 : Nat.Prime 4051 :=
  prime_of_lucas 4051 10 [2, 3, 3, 3, 3, 5, 5] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5) rfl rfl
private lemma p_5153 : Nat.Prime 5153 :=
  prime_of_lucas 5153 5 [2, 2, 2, 2, 2, 7, 23] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_23) rfl rfl
private lemma p_5419 : Nat.Prime 5419 :=
  prime_of_lucas 5419 3 [2, 3, 3, 7, 43] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_43) rfl rfl
private lemma p_5801 : Nat.Prime 5801 :=
  prime_of_lucas 5801 3 [2, 2, 2, 5, 5, 29] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_29) rfl rfl
private lemma p_11131 : Nat.Prime 11131 :=
  prime_of_lucas 11131 2 [2, 3, 5, 7, 53] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_7 | exact p_53) rfl rfl
private lemma p_13709 : Nat.Prime 13709 :=
  prime_of_lucas 13709 2 [2, 2, 23, 149] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_23 | exact p_149) rfl rfl
private lemma p_16829 : Nat.Prime 16829 :=
  prime_of_lucas 16829 2 [2, 2, 7, 601] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_601) rfl rfl
private lemma p_17449 : Nat.Prime 17449 :=
  prime_of_lucas 17449 14 [2, 2, 2, 3, 727] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_727) rfl rfl
private lemma p_27919 : Nat.Prime 27919 :=
  prime_of_lucas 27919 3 [2, 3, 3, 3, 11, 47] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_11 | exact p_47) rfl rfl
private lemma p_30841 : Nat.Prime 30841 :=
  prime_of_lucas 30841 7 [2, 2, 2, 3, 5, 257] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_257) rfl rfl
private lemma p_36709 : Nat.Prime 36709 :=
  prime_of_lucas 36709 2 [2, 2, 3, 7, 19, 23] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_19 | exact p_23) rfl rfl
private lemma p_43331 : Nat.Prime 43331 :=
  prime_of_lucas 43331 2 [2, 5, 7, 619] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_7 | exact p_619) rfl rfl
private lemma p_43691 : Nat.Prime 43691 :=
  prime_of_lucas 43691 6 [2, 5, 17, 257] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_17 | exact p_257) rfl rfl
private lemma p_55837 : Nat.Prime 55837 :=
  prime_of_lucas 55837 5 [2, 2, 3, 3, 3, 11, 47] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_11 | exact p_47) rfl rfl
private lemma p_61681 : Nat.Prime 61681 :=
  prime_of_lucas 61681 29 [2, 2, 2, 2, 3, 5, 257] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_257) rfl rfl
private lemma p_114689 : Nat.Prime 114689 :=
  prime_of_lucas 114689 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7) rfl rfl
private lemma p_137089 : Nat.Prime 137089 :=
  prime_of_lucas 137089 11 [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_17) rfl rfl
private lemma p_174763 : Nat.Prime 174763 :=
  prime_of_lucas 174763 17 [2, 3, 3, 7, 19, 73] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_19 | exact p_73) rfl rfl
private lemma p_274177 : Nat.Prime 274177 :=
  prime_of_lucas 274177 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 17] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_7 | exact p_17) rfl rfl
private lemma p_319489 : Nat.Prime 319489 :=
  prime_of_lucas 319489 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_13) rfl rfl
private lemma p_335021 : Nat.Prime 335021 :=
  prime_of_lucas 335021 2 [2, 2, 5, 7, 2393] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_5 | exact p_7 | exact p_2393) rfl rfl
private lemma p_974849 : Nat.Prime 974849 :=
  prime_of_lucas 974849 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7, 17] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_7 | exact p_17) rfl rfl
private lemma p_2424833 : Nat.Prime 2424833 :=
  prime_of_lucas 2424833 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 37] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_37) rfl rfl
private lemma p_2796203 : Nat.Prime 2796203 :=
  prime_of_lucas 2796203 5 [2, 23, 89, 683] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_23 | exact p_89 | exact p_683) rfl rfl
private lemma p_3033169 : Nat.Prime 3033169 :=
  prime_of_lucas 3033169 7 [2, 2, 2, 2, 3, 29, 2179] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_29 | exact p_2179) rfl rfl
private lemma p_3350209 : Nat.Prime 3350209 :=
  prime_of_lucas 3350209 13 [2, 2, 2, 2, 2, 2, 3, 17449] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_17449) rfl rfl
private lemma p_6700417 : Nat.Prime 6700417 :=
  prime_of_lucas 6700417 5 [2, 2, 2, 2, 2, 2, 2, 3, 17449] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_17449) rfl rfl
private lemma p_13631489 : Nat.Prime 13631489 :=
  prime_of_lucas 13631489 15 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 13] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_13) rfl rfl
private lemma p_15790321 : Nat.Prime 15790321 :=
  prime_of_lucas 15790321 19 [2, 2, 2, 2, 3, 3, 5, 7, 13, 241] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_3 | exact p_5 | exact p_7 | exact p_13 | exact p_241) rfl rfl
private lemma p_45592577 : Nat.Prime 45592577 :=
  prime_of_lucas 45592577 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 11131] (by decide) (by norm_num)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact p_2 | exact p_11131) rfl rfl

private lemma w_2 (W : ℕ → ℕ) (_hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1) (_hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 2 = 1 := hW2
private lemma w_3 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 3 = 2 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  exact w_step W hadd hshift p_3 (by decide) (L := [(2, 2)]) (by norm_num) (by simp [hW2]) (by decide)
private lemma w_5 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 5 = 3 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  exact w_step W hadd hshift p_5 (by decide) (L := [(2, 1), (3, 1)]) (by norm_num) (by simp [hW2, hW3]) (by decide)
private lemma w_7 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 7 = 3 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  exact w_step W hadd hshift p_7 (by decide) (L := [(2, 3)]) (by norm_num) (by simp [hW2]) (by decide)
private lemma w_11 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 11 = 4 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  exact w_step W hadd hshift p_11 (by decide) (L := [(2, 2), (3, 1)]) (by norm_num) (by simp [hW2, hW3]) (by decide)
private lemma w_13 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 13 = 4 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW7 : W 7 = 3 := w_7 W hadd hW2 hshift
  exact w_step W hadd hshift p_13 (by decide) (L := [(2, 1), (7, 1)]) (by norm_num) (by simp [hW2, hW7]) (by decide)
private lemma w_17 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 17 = 5 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  exact w_step W hadd hshift p_17 (by decide) (L := [(2, 1), (3, 2)]) (by norm_num) (by simp [hW2, hW3]) (by decide)
private lemma w_19 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 19 = 5 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  exact w_step W hadd hshift p_19 (by decide) (L := [(2, 2), (5, 1)]) (by norm_num) (by simp [hW2, hW5]) (by decide)
private lemma w_23 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 23 = 5 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  exact w_step W hadd hshift p_23 (by decide) (L := [(2, 3), (3, 1)]) (by norm_num) (by simp [hW2, hW3]) (by decide)
private lemma w_29 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 29 = 6 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  exact w_step W hadd hshift p_29 (by decide) (L := [(2, 1), (3, 1), (5, 1)]) (by norm_num) (by simp [hW2, hW3, hW5]) (by decide)
private lemma w_31 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 31 = 5 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  exact w_step W hadd hshift p_31 (by decide) (L := [(2, 5)]) (by norm_num) (by simp [hW2]) (by decide)
private lemma w_37 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 37 = 6 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW19 : W 19 = 5 := w_19 W hadd hW2 hshift
  exact w_step W hadd hshift p_37 (by decide) (L := [(2, 1), (19, 1)]) (by norm_num) (by simp [hW2, hW19]) (by decide)
private lemma w_41 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 41 = 6 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW7 : W 7 = 3 := w_7 W hadd hW2 hshift
  exact w_step W hadd hshift p_41 (by decide) (L := [(2, 1), (3, 1), (7, 1)]) (by norm_num) (by simp [hW2, hW3, hW7]) (by decide)
private lemma w_43 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 43 = 6 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW11 : W 11 = 4 := w_11 W hadd hW2 hshift
  exact w_step W hadd hshift p_43 (by decide) (L := [(2, 2), (11, 1)]) (by norm_num) (by simp [hW2, hW11]) (by decide)
private lemma w_47 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 47 = 6 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  exact w_step W hadd hshift p_47 (by decide) (L := [(2, 4), (3, 1)]) (by norm_num) (by simp [hW2, hW3]) (by decide)
private lemma w_53 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 53 = 7 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  exact w_step W hadd hshift p_53 (by decide) (L := [(2, 1), (3, 3)]) (by norm_num) (by simp [hW2, hW3]) (by decide)
private lemma w_67 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 67 = 7 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW17 : W 17 = 5 := w_17 W hadd hW2 hshift
  exact w_step W hadd hshift p_67 (by decide) (L := [(2, 2), (17, 1)]) (by norm_num) (by simp [hW2, hW17]) (by decide)
private lemma w_73 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 73 = 7 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW37 : W 37 = 6 := w_37 W hadd hW2 hshift
  exact w_step W hadd hshift p_73 (by decide) (L := [(2, 1), (37, 1)]) (by norm_num) (by simp [hW2, hW37]) (by decide)
private lemma w_79 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 79 = 7 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  exact w_step W hadd hshift p_79 (by decide) (L := [(2, 4), (5, 1)]) (by norm_num) (by simp [hW2, hW5]) (by decide)
private lemma w_83 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 83 = 7 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW7 : W 7 = 3 := w_7 W hadd hW2 hshift
  exact w_step W hadd hshift p_83 (by decide) (L := [(2, 2), (3, 1), (7, 1)]) (by norm_num) (by simp [hW2, hW3, hW7]) (by decide)
private lemma w_89 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 89 = 8 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  exact w_step W hadd hshift p_89 (by decide) (L := [(2, 1), (3, 2), (5, 1)]) (by norm_num) (by simp [hW2, hW3, hW5]) (by decide)
private lemma w_97 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 97 = 7 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW7 : W 7 = 3 := w_7 W hadd hW2 hshift
  exact w_step W hadd hshift p_97 (by decide) (L := [(2, 1), (7, 2)]) (by norm_num) (by simp [hW2, hW7]) (by decide)
private lemma w_103 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 103 = 7 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW13 : W 13 = 4 := w_13 W hadd hW2 hshift
  exact w_step W hadd hshift p_103 (by decide) (L := [(2, 3), (13, 1)]) (by norm_num) (by simp [hW2, hW13]) (by decide)
private lemma w_107 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 107 = 8 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  exact w_step W hadd hshift p_107 (by decide) (L := [(2, 2), (3, 3)]) (by norm_num) (by simp [hW2, hW3]) (by decide)
private lemma w_109 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 109 = 8 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW11 : W 11 = 4 := w_11 W hadd hW2 hshift
  exact w_step W hadd hshift p_109 (by decide) (L := [(2, 1), (5, 1), (11, 1)]) (by norm_num) (by simp [hW2, hW5, hW11]) (by decide)
private lemma w_113 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 113 = 8 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW19 : W 19 = 5 := w_19 W hadd hW2 hshift
  exact w_step W hadd hshift p_113 (by decide) (L := [(2, 1), (3, 1), (19, 1)]) (by norm_num) (by simp [hW2, hW3, hW19]) (by decide)
private lemma w_149 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 149 = 9 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  exact w_step W hadd hshift p_149 (by decide) (L := [(2, 1), (3, 1), (5, 2)]) (by norm_num) (by simp [hW2, hW3, hW5]) (by decide)
private lemma w_151 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 151 = 8 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW19 : W 19 = 5 := w_19 W hadd hW2 hshift
  exact w_step W hadd hshift p_151 (by decide) (L := [(2, 3), (19, 1)]) (by norm_num) (by simp [hW2, hW19]) (by decide)
private lemma w_157 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 157 = 8 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW79 : W 79 = 7 := w_79 W hadd hW2 hshift
  exact w_step W hadd hshift p_157 (by decide) (L := [(2, 1), (79, 1)]) (by norm_num) (by simp [hW2, hW79]) (by decide)
private lemma w_199 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 199 = 9 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  exact w_step W hadd hshift p_199 (by decide) (L := [(2, 3), (5, 2)]) (by norm_num) (by simp [hW2, hW5]) (by decide)
private lemma w_227 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 227 = 9 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW19 : W 19 = 5 := w_19 W hadd hW2 hshift
  exact w_step W hadd hshift p_227 (by decide) (L := [(2, 2), (3, 1), (19, 1)]) (by norm_num) (by simp [hW2, hW3, hW19]) (by decide)
private lemma w_229 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 229 = 9 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW23 : W 23 = 5 := w_23 W hadd hW2 hshift
  exact w_step W hadd hshift p_229 (by decide) (L := [(2, 1), (5, 1), (23, 1)]) (by norm_num) (by simp [hW2, hW5, hW23]) (by decide)
private lemma w_239 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 239 = 9 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  exact w_step W hadd hshift p_239 (by decide) (L := [(2, 4), (3, 1), (5, 1)]) (by norm_num) (by simp [hW2, hW3, hW5]) (by decide)
private lemma w_241 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 241 = 9 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW11 : W 11 = 4 := w_11 W hadd hW2 hshift
  exact w_step W hadd hshift p_241 (by decide) (L := [(2, 1), (11, 2)]) (by norm_num) (by simp [hW2, hW11]) (by decide)
private lemma w_251 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 251 = 9 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW7 : W 7 = 3 := w_7 W hadd hW2 hshift
  exact w_step W hadd hshift p_251 (by decide) (L := [(2, 2), (3, 2), (7, 1)]) (by norm_num) (by simp [hW2, hW3, hW7]) (by decide)
private lemma w_257 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 257 = 9 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW43 : W 43 = 6 := w_43 W hadd hW2 hshift
  exact w_step W hadd hshift p_257 (by decide) (L := [(2, 1), (3, 1), (43, 1)]) (by norm_num) (by simp [hW2, hW3, hW43]) (by decide)
private lemma w_269 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 269 = 10 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  exact w_step W hadd hshift p_269 (by decide) (L := [(2, 1), (3, 3), (5, 1)]) (by norm_num) (by simp [hW2, hW3, hW5]) (by decide)
private lemma w_271 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 271 = 9 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW17 : W 17 = 5 := w_17 W hadd hW2 hshift
  exact w_step W hadd hshift p_271 (by decide) (L := [(2, 4), (17, 1)]) (by norm_num) (by simp [hW2, hW17]) (by decide)
private lemma w_281 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 281 = 9 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW47 : W 47 = 6 := w_47 W hadd hW2 hshift
  exact w_step W hadd hshift p_281 (by decide) (L := [(2, 1), (3, 1), (47, 1)]) (by norm_num) (by simp [hW2, hW3, hW47]) (by decide)
private lemma w_331 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 331 = 9 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW83 : W 83 = 7 := w_83 W hadd hW2 hshift
  exact w_step W hadd hshift p_331 (by decide) (L := [(2, 2), (83, 1)]) (by norm_num) (by simp [hW2, hW83]) (by decide)
private lemma w_349 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 349 = 10 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW7 : W 7 = 3 := w_7 W hadd hW2 hshift
  exact w_step W hadd hshift p_349 (by decide) (L := [(2, 1), (5, 2), (7, 1)]) (by norm_num) (by simp [hW2, hW5, hW7]) (by decide)
private lemma w_367 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 367 = 9 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW23 : W 23 = 5 := w_23 W hadd hW2 hshift
  exact w_step W hadd hshift p_367 (by decide) (L := [(2, 4), (23, 1)]) (by norm_num) (by simp [hW2, hW23]) (by decide)
private lemma w_397 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 397 = 10 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW199 : W 199 = 9 := w_199 W hadd hW2 hshift
  exact w_step W hadd hshift p_397 (by decide) (L := [(2, 1), (199, 1)]) (by norm_num) (by simp [hW2, hW199]) (by decide)
private lemma w_433 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 433 = 9 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW7 : W 7 = 3 := w_7 W hadd hW2 hshift
  have hW31 : W 31 = 5 := w_31 W hadd hW2 hshift
  exact w_step W hadd hshift p_433 (by decide) (L := [(2, 1), (7, 1), (31, 1)]) (by norm_num) (by simp [hW2, hW7, hW31]) (by decide)
private lemma w_457 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 457 = 10 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW229 : W 229 = 9 := w_229 W hadd hW2 hshift
  exact w_step W hadd hshift p_457 (by decide) (L := [(2, 1), (229, 1)]) (by norm_num) (by simp [hW2, hW229]) (by decide)
private lemma w_601 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 601 = 10 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW7 : W 7 = 3 := w_7 W hadd hW2 hshift
  have hW43 : W 43 = 6 := w_43 W hadd hW2 hshift
  exact w_step W hadd hshift p_601 (by decide) (L := [(2, 1), (7, 1), (43, 1)]) (by norm_num) (by simp [hW2, hW7, hW43]) (by decide)
private lemma w_619 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 619 = 10 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW31 : W 31 = 5 := w_31 W hadd hW2 hshift
  exact w_step W hadd hshift p_619 (by decide) (L := [(2, 2), (5, 1), (31, 1)]) (by norm_num) (by simp [hW2, hW5, hW31]) (by decide)
private lemma w_641 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 641 = 11 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW107 : W 107 = 8 := w_107 W hadd hW2 hshift
  exact w_step W hadd hshift p_641 (by decide) (L := [(2, 1), (3, 1), (107, 1)]) (by norm_num) (by simp [hW2, hW3, hW107]) (by decide)
private lemma w_683 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 683 = 11 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW19 : W 19 = 5 := w_19 W hadd hW2 hshift
  exact w_step W hadd hshift p_683 (by decide) (L := [(2, 2), (3, 2), (19, 1)]) (by norm_num) (by simp [hW2, hW3, hW19]) (by decide)
private lemma w_727 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 727 = 10 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW7 : W 7 = 3 := w_7 W hadd hW2 hshift
  have hW13 : W 13 = 4 := w_13 W hadd hW2 hshift
  exact w_step W hadd hshift p_727 (by decide) (L := [(2, 3), (7, 1), (13, 1)]) (by norm_num) (by simp [hW2, hW7, hW13]) (by decide)
private lemma w_743 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 743 = 10 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW31 : W 31 = 5 := w_31 W hadd hW2 hshift
  exact w_step W hadd hshift p_743 (by decide) (L := [(2, 3), (3, 1), (31, 1)]) (by norm_num) (by simp [hW2, hW3, hW31]) (by decide)
private lemma w_859 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 859 = 11 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW43 : W 43 = 6 := w_43 W hadd hW2 hshift
  exact w_step W hadd hshift p_859 (by decide) (L := [(2, 2), (5, 1), (43, 1)]) (by norm_num) (by simp [hW2, hW5, hW43]) (by decide)
private lemma w_953 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 953 = 12 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW53 : W 53 = 7 := w_53 W hadd hW2 hshift
  exact w_step W hadd hshift p_953 (by decide) (L := [(2, 1), (3, 2), (53, 1)]) (by norm_num) (by simp [hW2, hW3, hW53]) (by decide)
private lemma w_967 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 967 = 11 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW11 : W 11 = 4 := w_11 W hadd hW2 hshift
  exact w_step W hadd hshift p_967 (by decide) (L := [(2, 3), (11, 2)]) (by norm_num) (by simp [hW2, hW11]) (by decide)
private lemma w_1013 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 1013 = 11 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW13 : W 13 = 4 := w_13 W hadd hW2 hshift
  exact w_step W hadd hshift p_1013 (by decide) (L := [(2, 1), (3, 1), (13, 2)]) (by norm_num) (by simp [hW2, hW3, hW13]) (by decide)
private lemma w_1259 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 1259 = 12 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW7 : W 7 = 3 := w_7 W hadd hW2 hshift
  exact w_step W hadd hshift p_1259 (by decide) (L := [(2, 2), (3, 2), (5, 1), (7, 1)]) (by norm_num) (by simp [hW2, hW3, hW5, hW7]) (by decide)
private lemma w_1361 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 1361 = 12 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW227 : W 227 = 9 := w_227 W hadd hW2 hshift
  exact w_step W hadd hshift p_1361 (by decide) (L := [(2, 1), (3, 1), (227, 1)]) (by norm_num) (by simp [hW2, hW3, hW227]) (by decide)
private lemma w_1613 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 1613 = 13 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW269 : W 269 = 10 := w_269 W hadd hW2 hshift
  exact w_step W hadd hshift p_1613 (by decide) (L := [(2, 1), (3, 1), (269, 1)]) (by norm_num) (by simp [hW2, hW3, hW269]) (by decide)
private lemma w_2113 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 2113 = 12 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW7 : W 7 = 3 := w_7 W hadd hW2 hshift
  have hW151 : W 151 = 8 := w_151 W hadd hW2 hshift
  exact w_step W hadd hshift p_2113 (by decide) (L := [(2, 1), (7, 1), (151, 1)]) (by norm_num) (by simp [hW2, hW7, hW151]) (by decide)
private lemma w_2179 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 2179 = 13 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW109 : W 109 = 8 := w_109 W hadd hW2 hshift
  exact w_step W hadd hshift p_2179 (by decide) (L := [(2, 2), (5, 1), (109, 1)]) (by norm_num) (by simp [hW2, hW5, hW109]) (by decide)
private lemma w_2203 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 2203 = 13 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW19 : W 19 = 5 := w_19 W hadd hW2 hshift
  have hW29 : W 29 = 6 := w_29 W hadd hW2 hshift
  exact w_step W hadd hshift p_2203 (by decide) (L := [(2, 2), (19, 1), (29, 1)]) (by norm_num) (by simp [hW2, hW19, hW29]) (by decide)
private lemma w_2393 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 2393 = 13 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW7 : W 7 = 3 := w_7 W hadd hW2 hshift
  have hW19 : W 19 = 5 := w_19 W hadd hW2 hshift
  exact w_step W hadd hshift p_2393 (by decide) (L := [(2, 1), (3, 2), (7, 1), (19, 1)]) (by norm_num) (by simp [hW2, hW3, hW7, hW19]) (by decide)
private lemma w_2731 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 2731 = 13 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW683 : W 683 = 11 := w_683 W hadd hW2 hshift
  exact w_step W hadd hshift p_2731 (by decide) (L := [(2, 2), (683, 1)]) (by norm_num) (by simp [hW2, hW683]) (by decide)
private lemma w_3671 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 3671 = 14 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW17 : W 17 = 5 := w_17 W hadd hW2 hshift
  exact w_step W hadd hshift p_3671 (by decide) (L := [(2, 3), (3, 3), (17, 1)]) (by norm_num) (by simp [hW2, hW3, hW17]) (by decide)
private lemma w_3823 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 3823 = 13 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW239 : W 239 = 9 := w_239 W hadd hW2 hshift
  exact w_step W hadd hshift p_3823 (by decide) (L := [(2, 4), (239, 1)]) (by norm_num) (by simp [hW2, hW239]) (by decide)
private lemma w_4051 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 4051 = 13 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW1013 : W 1013 = 11 := w_1013 W hadd hW2 hshift
  exact w_step W hadd hshift p_4051 (by decide) (L := [(2, 2), (1013, 1)]) (by norm_num) (by simp [hW2, hW1013]) (by decide)
private lemma w_5153 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 5153 = 14 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW859 : W 859 = 11 := w_859 W hadd hW2 hshift
  exact w_step W hadd hshift p_5153 (by decide) (L := [(2, 1), (3, 1), (859, 1)]) (by norm_num) (by simp [hW2, hW3, hW859]) (by decide)
private lemma w_5419 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 5419 = 14 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW271 : W 271 = 9 := w_271 W hadd hW2 hshift
  exact w_step W hadd hshift p_5419 (by decide) (L := [(2, 2), (5, 1), (271, 1)]) (by norm_num) (by simp [hW2, hW5, hW271]) (by decide)
private lemma w_5801 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 5801 = 14 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW967 : W 967 = 11 := w_967 W hadd hW2 hshift
  exact w_step W hadd hshift p_5801 (by decide) (L := [(2, 1), (3, 1), (967, 1)]) (by norm_num) (by simp [hW2, hW3, hW967]) (by decide)
private lemma w_11131 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 11131 = 15 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW11 : W 11 = 4 := w_11 W hadd hW2 hshift
  have hW23 : W 23 = 5 := w_23 W hadd hW2 hshift
  exact w_step W hadd hshift p_11131 (by decide) (L := [(2, 2), (11, 2), (23, 1)]) (by norm_num) (by simp [hW2, hW11, hW23]) (by decide)
private lemma w_13709 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 13709 = 16 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW457 : W 457 = 10 := w_457 W hadd hW2 hshift
  exact w_step W hadd hshift p_13709 (by decide) (L := [(2, 1), (3, 1), (5, 1), (457, 1)]) (by norm_num) (by simp [hW2, hW3, hW5, hW457]) (by decide)
private lemma w_16829 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 16829 = 17 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW11 : W 11 = 4 := w_11 W hadd hW2 hshift
  have hW17 : W 17 = 5 := w_17 W hadd hW2 hshift
  exact w_step W hadd hshift p_16829 (by decide) (L := [(2, 1), (3, 2), (5, 1), (11, 1), (17, 1)]) (by norm_num) (by simp [hW2, hW3, hW5, hW11, hW17]) (by decide)
private lemma w_17449 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 17449 = 17 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW349 : W 349 = 10 := w_349 W hadd hW2 hshift
  exact w_step W hadd hshift p_17449 (by decide) (L := [(2, 1), (5, 2), (349, 1)]) (by norm_num) (by simp [hW2, hW5, hW349]) (by decide)
private lemma w_27919 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 27919 = 17 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW349 : W 349 = 10 := w_349 W hadd hW2 hshift
  exact w_step W hadd hshift p_27919 (by decide) (L := [(2, 4), (5, 1), (349, 1)]) (by norm_num) (by simp [hW2, hW5, hW349]) (by decide)
private lemma w_30841 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 30841 = 17 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW7 : W 7 = 3 := w_7 W hadd hW2 hshift
  have hW2203 : W 2203 = 13 := w_2203 W hadd hW2 hshift
  exact w_step W hadd hshift p_30841 (by decide) (L := [(2, 1), (7, 1), (2203, 1)]) (by norm_num) (by simp [hW2, hW7, hW2203]) (by decide)
private lemma w_36709 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 36709 = 18 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW3671 : W 3671 = 14 := w_3671 W hadd hW2 hshift
  exact w_step W hadd hshift p_36709 (by decide) (L := [(2, 1), (5, 1), (3671, 1)]) (by norm_num) (by simp [hW2, hW5, hW3671]) (by decide)
private lemma w_43331 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 43331 = 17 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW23 : W 23 = 5 := w_23 W hadd hW2 hshift
  have hW157 : W 157 = 8 := w_157 W hadd hW2 hshift
  exact w_step W hadd hshift p_43331 (by decide) (L := [(2, 2), (3, 1), (23, 1), (157, 1)]) (by norm_num) (by simp [hW2, hW3, hW23, hW157]) (by decide)
private lemma w_43691 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 43691 = 17 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW11 : W 11 = 4 := w_11 W hadd hW2 hshift
  have hW331 : W 331 = 9 := w_331 W hadd hW2 hshift
  exact w_step W hadd hshift p_43691 (by decide) (L := [(2, 2), (3, 1), (11, 1), (331, 1)]) (by norm_num) (by simp [hW2, hW3, hW11, hW331]) (by decide)
private lemma w_55837 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 55837 = 18 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW27919 : W 27919 = 17 := w_27919 W hadd hW2 hshift
  exact w_step W hadd hshift p_55837 (by decide) (L := [(2, 1), (27919, 1)]) (by norm_num) (by simp [hW2, hW27919]) (by decide)
private lemma w_61681 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 61681 = 18 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW30841 : W 30841 = 17 := w_30841 W hadd hW2 hshift
  exact w_step W hadd hshift p_61681 (by decide) (L := [(2, 1), (30841, 1)]) (by norm_num) (by simp [hW2, hW30841]) (by decide)
private lemma w_114689 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 114689 = 19 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW3823 : W 3823 = 13 := w_3823 W hadd hW2 hshift
  exact w_step W hadd hshift p_114689 (by decide) (L := [(2, 1), (3, 1), (5, 1), (3823, 1)]) (by norm_num) (by simp [hW2, hW3, hW5, hW3823]) (by decide)
private lemma w_137089 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 137089 = 20 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW13709 : W 13709 = 16 := w_13709 W hadd hW2 hshift
  exact w_step W hadd hshift p_137089 (by decide) (L := [(2, 1), (5, 1), (13709, 1)]) (by norm_num) (by simp [hW2, hW5, hW13709]) (by decide)
private lemma w_174763 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 174763 = 19 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW43691 : W 43691 = 17 := w_43691 W hadd hW2 hshift
  exact w_step W hadd hshift p_174763 (by decide) (L := [(2, 2), (43691, 1)]) (by norm_num) (by simp [hW2, hW43691]) (by decide)
private lemma w_274177 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 274177 = 21 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW137089 : W 137089 = 20 := w_137089 W hadd hW2 hshift
  exact w_step W hadd hshift p_274177 (by decide) (L := [(2, 1), (137089, 1)]) (by norm_num) (by simp [hW2, hW137089]) (by decide)
private lemma w_319489 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 319489 = 20 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW43 : W 43 = 6 := w_43 W hadd hW2 hshift
  have hW743 : W 743 = 10 := w_743 W hadd hW2 hshift
  exact w_step W hadd hshift p_319489 (by decide) (L := [(2, 1), (5, 1), (43, 1), (743, 1)]) (by norm_num) (by simp [hW2, hW5, hW43, hW743]) (by decide)
private lemma w_335021 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 335021 = 21 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW55837 : W 55837 = 18 := w_55837 W hadd hW2 hshift
  exact w_step W hadd hshift p_335021 (by decide) (L := [(2, 1), (3, 1), (55837, 1)]) (by norm_num) (by simp [hW2, hW3, hW55837]) (by decide)
private lemma w_974849 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 974849 = 23 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW67 : W 67 = 7 := w_67 W hadd hW2 hshift
  have hW97 : W 97 = 7 := w_97 W hadd hW2 hshift
  exact w_step W hadd hshift p_974849 (by decide) (L := [(2, 1), (3, 1), (5, 2), (67, 1), (97, 1)]) (by norm_num) (by simp [hW2, hW3, hW5, hW67, hW97]) (by decide)
private lemma w_2424833 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 2424833 = 25 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW107 : W 107 = 8 := w_107 W hadd hW2 hshift
  have hW1259 : W 1259 = 12 := w_1259 W hadd hW2 hshift
  exact w_step W hadd hshift p_2424833 (by decide) (L := [(2, 1), (3, 2), (107, 1), (1259, 1)]) (by norm_num) (by simp [hW2, hW3, hW107, hW1259]) (by decide)
private lemma w_2796203 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 2796203 = 24 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW43 : W 43 = 6 := w_43 W hadd hW2 hshift
  have hW5419 : W 5419 = 14 := w_5419 W hadd hW2 hshift
  exact w_step W hadd hshift p_2796203 (by decide) (L := [(2, 2), (3, 1), (43, 1), (5419, 1)]) (by norm_num) (by simp [hW2, hW3, hW43, hW5419]) (by decide)
private lemma w_3033169 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 3033169 = 24 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW7 : W 7 = 3 := w_7 W hadd hW2 hshift
  have hW43331 : W 43331 = 17 := w_43331 W hadd hW2 hshift
  exact w_step W hadd hshift p_3033169 (by decide) (L := [(2, 1), (5, 1), (7, 1), (43331, 1)]) (by norm_num) (by simp [hW2, hW5, hW7, hW43331]) (by decide)
private lemma w_3350209 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 3350209 = 25 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW335021 : W 335021 = 21 := w_335021 W hadd hW2 hshift
  exact w_step W hadd hshift p_3350209 (by decide) (L := [(2, 1), (5, 1), (335021, 1)]) (by norm_num) (by simp [hW2, hW5, hW335021]) (by decide)
private lemma w_6700417 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 6700417 = 26 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3350209 : W 3350209 = 25 := w_3350209 W hadd hW2 hshift
  exact w_step W hadd hshift p_6700417 (by decide) (L := [(2, 1), (3350209, 1)]) (by norm_num) (by simp [hW2, hW3350209]) (by decide)
private lemma w_13631489 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 13631489 = 29 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift
  have hW16829 : W 16829 = 17 := w_16829 W hadd hW2 hshift
  exact w_step W hadd hshift p_13631489 (by decide) (L := [(2, 1), (3, 4), (5, 1), (16829, 1)]) (by norm_num) (by simp [hW2, hW3, hW5, hW16829]) (by decide)
private lemma w_15790321 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 15790321 = 27 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW1361 : W 1361 = 12 := w_1361 W hadd hW2 hshift
  have hW5801 : W 5801 = 14 := w_5801 W hadd hW2 hshift
  exact w_step W hadd hshift p_15790321 (by decide) (L := [(2, 1), (1361, 1), (5801, 1)]) (by norm_num) (by simp [hW2, hW1361, hW5801]) (by decide)
private lemma w_45592577 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ q : ℕ, q.Prime → q ≠ 2 → W q = W (q + 1)) : W 45592577 = 30 := by
  have hW2 : W 2 = 1 := w_2 W hadd hW2 hshift
  have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
  have hW23 : W 23 = 5 := w_23 W hadd hW2 hshift
  have hW36709 : W 36709 = 18 := w_36709 W hadd hW2 hshift
  exact w_step W hadd hshift p_45592577 (by decide) (L := [(2, 1), (3, 3), (23, 1), (36709, 1)]) (by norm_num) (by simp [hW2, hW3, hW23, hW36709]) (by decide)

private lemma kill_by_modPow_list (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a m d wd : ℕ} (hwa : W (2 ^ a + 1) = a + 2)
    (hma : m ∣ a) (hoddm : Odd (a / m))
    (hd_lt : 1 < d) (hmod : modPow d 2 m = d - 1)
    {L : List (ℕ × ℕ)} (hprod : d = (L.map (fun x => x.1 ^ x.2)).prod)
    (hne : ∀ x ∈ L, x.1 ≠ 0) (hsum : (L.map (fun x => x.2 * W x.1)).sum = wd)
    (hkill : 4 * d ≤ 2 ^ wd) :
    False := by
  obtain ⟨t, ht⟩ := hma
  have hm0 : m ≠ 0 := by intro h; rw [h] at ht; simp [ht] at hoddm
  rw [ht, Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hm0)] at hoddm
  have hdvd_m : 2 ^ m + 1 ∣ 2 ^ a + 1 := by
    rw [ht, pow_mul]
    simpa only [one_pow] using hoddm.nat_add_dvd_pow_add_pow (2 ^ m) 1
  have hdd : d ∣ 2 ^ a + 1 := (modPow_dvd_two_pow_add_one hd_lt hmod).trans hdvd_m
  have hlt := two_pow_weight_lt_two_pow_mul_of_dvd W hadd hW2 hshift (Δ := 1) (le_of_eq hwa) hdd
  have hWd : W d = wd := by rw [hprod, w_list W hadd L hne, hsum]
  rw [hWd] at hlt
  omega

private lemma kill_fermat_single_delta1 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a r u p wp : ℕ} (hwa : W (2 ^ a + 1) = a + 2)
    (haru : a = 2 ^ r * u) (hu : Odd u)
    (hp_lt : 1 < p) (hsq : sqMod p 2 r = p - 1) (hwp : W p = wp) (hkill : 4 * p ≤ 2 ^ wp) :
    False := by
  have hdvd_f : 2 ^ (2 ^ r) + 1 ∣ 2 ^ a + 1 := by
    rw [haru, pow_mul]
    simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow (2 ^ (2 ^ r)) 1
  have hpd : p ∣ 2 ^ a + 1 := (sqMod_dvd_two_pow_add_one hp_lt hsq).trans hdvd_f
  have hlt := two_pow_weight_lt_two_pow_mul_of_dvd W hadd hW2 hshift (Δ := 1) (le_of_eq hwa) hpd
  rw [hwp] at hlt
  omega

private lemma kill_fermat_pair_delta1 (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a r u p1 p2 w1 w2 : ℕ} (hwa : W (2 ^ a + 1) = a + 2)
    (haru : a = 2 ^ r * u) (hu : Odd u)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hne : p1 ≠ p2)
    (hsq1 : sqMod p1 2 r = p1 - 1) (hsq2 : sqMod p2 2 r = p2 - 1)
    (hw1 : W p1 = w1) (hw2 : W p2 = w2) (hkill : 4 * (p1 * p2) ≤ 2 ^ (w1 + w2)) :
    False := by
  have hdvd_f : 2 ^ (2 ^ r) + 1 ∣ 2 ^ a + 1 := by
    rw [haru, pow_mul]
    simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow (2 ^ (2 ^ r)) 1
  have hd1 : p1 ∣ 2 ^ a + 1 := (sqMod_dvd_two_pow_add_one hp1.one_lt hsq1).trans hdvd_f
  have hd2 : p2 ∣ 2 ^ a + 1 := (sqMod_dvd_two_pow_add_one hp2.one_lt hsq2).trans hdvd_f
  have hcop : Nat.Coprime p1 p2 := hp1.coprime_iff_not_dvd.mpr fun h =>
    hne ((Nat.prime_dvd_prime_iff_eq hp1 hp2).mp h)
  have hmul : p1 * p2 ∣ 2 ^ a + 1 := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
  have hlt := two_pow_weight_lt_two_pow_mul_of_dvd W hadd hW2 hshift (Δ := 1) (le_of_eq hwa) hmul
  rw [hadd p1 p2 hp1.ne_zero hp2.ne_zero, hw1, hw2] at hlt
  omega
private lemma mod_odd_21 : modPow 16257 2 21 = 16257 - 1 := rfl
private lemma mod_odd_23 : modPow 2796203 2 23 = 2796203 - 1 := rfl
private lemma mod_odd_25 : modPow 1016801 2 25 = 1016801 - 1 := rfl
private lemma mod_odd_27 : modPow 1539 2 27 = 1539 - 1 := rfl
private lemma mod_odd_29 : modPow 3033169 2 29 = 3033169 - 1 := rfl
private lemma mod_odd_33 : modPow 411849 2 33 = 411849 - 1 := rfl
private lemma mod_odd_35 : modPow 398739 2 35 = 398739 - 1 := rfl
private lemma mod_p_11_683 : modPow 683 2 11 = 683 - 1 := rfl
private lemma mod_p_13_2731 : modPow 2731 2 13 = 2731 - 1 := rfl
private lemma mod_p_17_43691 : modPow 43691 2 17 = 43691 - 1 := rfl
private lemma mod_p_19_174763 : modPow 174763 2 19 = 174763 - 1 := rfl
private lemma mod_even_1_7 : modPow 3277 2 14 = 3277 - 1 := rfl
private lemma mod_even_1_9 : modPow 4033 2 18 = 4033 - 1 := rfl
private lemma mod_even_1_11 : modPow 838861 2 22 = 838861 - 1 := rfl
private lemma mod_even_1_13 : modPow 1613 2 26 = 1613 - 1 := rfl
private lemma mod_even_1_15 : modPow 13325 2 30 = 13325 - 1 := rfl
private lemma mod_even_1_17 : modPow 953 2 34 = 953 - 1 := rfl
private lemma mod_even_2_5 : modPow 61681 2 20 = 61681 - 1 := rfl
private lemma mod_even_2_7 : modPow 15790321 2 28 = 15790321 - 1 := rfl
private lemma mod_even_2_9 : modPow 1774001 2 36 = 1774001 - 1 := rfl
private lemma mod_even_3_7 : modPow 1324321 2 56 = 1324321 - 1 := rfl
private lemma sqmod_f_6 : sqMod 274177 2 6 = 274177 - 1 := rfl
private lemma sqmod_f_9 : sqMod 2424833 2 9 = 2424833 - 1 := rfl
private lemma sqmod_f_10 : sqMod 45592577 2 10 = 45592577 - 1 := rfl
private lemma sqmod_f_12 : sqMod 114689 2 12 = 114689 - 1 := rfl
private lemma sqmod_f_18 : sqMod 13631489 2 18 = 13631489 - 1 := rfl
private lemma sqmod_f_5_a : sqMod 641 2 5 = 641 - 1 := rfl
private lemma sqmod_f_5_b : sqMod 6700417 2 5 = 6700417 - 1 := rfl
private lemma sqmod_f_11_a : sqMod 319489 2 11 = 319489 - 1 := rfl
private lemma sqmod_f_11_b : sqMod 974849 2 11 = 974849 - 1 := rfl

end Witnesses

section ExhaustElimination

private lemma odd_delta1_kills (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a : ℕ} (ha9 : 9 ≤ a) (ha_odd : Odd a) (hwa : W (2 ^ a + 1) = a + 2) :
    (∀ d ∈ ({21, 23, 25, 27, 29, 33, 35} : Finset ℕ), ¬ d ∣ a) ∧
    (∀ p ∈ ({11, 13, 17, 19} : Finset ℕ), p ∣ a →
      a = p ^ a.factorization p ∧
      (∑ q ∈ (2 ^ a + 1).primeFactors.filter (fun q => q % 8 = 3),
        (2 ^ a + 1).factorization q) = 2) := by
  have odd_quot : ∀ m : ℕ, m ∣ a → Odd (a / m) := by
    intro m hm
    obtain ⟨t, ht⟩ := hm
    have hm0 : m ≠ 0 := by
      intro h; rw [h, zero_mul] at ht; subst ht; simp at ha_odd
    rw [ht, Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero hm0)]
    rcases Nat.even_or_odd t with hev | hod
    · exfalso; have : Even a := by rw [ht]; exact hev.mul_left m
      exact (Nat.not_even_iff_odd.mpr ha_odd) this
    · exact hod
  refine ⟨?_, ?_⟩
  · intro d hd hd_div
    simp only [mem_insert, mem_singleton] at hd
    have ho := odd_quot d hd_div
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift; have hW5419 : W 5419 = 14 := w_5419 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hd_div ho (by norm_num) mod_odd_21
        (wd := 16) (L := [(3, 1), (5419, 1)]) (by norm_num) (by decide) (by simp [hW3, hW5419]) (by norm_num)
    · have hW2796203 : W 2796203 = 24 := w_2796203 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hd_div ho (by norm_num) mod_odd_23
        (wd := 24) (L := [(2796203, 1)]) (by norm_num) (by decide) (by simp [hW2796203]) (by norm_num)
    · have hW251 : W 251 = 9 := w_251 W hadd hW2 hshift; have hW4051 : W 4051 = 13 := w_4051 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hd_div ho (by norm_num) mod_odd_25
        (wd := 22) (L := [(251, 1), (4051, 1)]) (by norm_num) (by decide) (by simp [hW251, hW4051]) (by norm_num)
    · have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift; have hW19 : W 19 = 5 := w_19 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hd_div ho (by norm_num) mod_odd_27
        (wd := 13) (L := [(3, 4), (19, 1)]) (by norm_num) (by decide) (by simp [hW3, hW19]) (by norm_num)
    · have hW3033169 : W 3033169 = 24 := w_3033169 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hd_div ho (by norm_num) mod_odd_29
        (wd := 24) (L := [(3033169, 1)]) (by norm_num) (by decide) (by simp [hW3033169]) (by norm_num)
    · have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift; have hW67 : W 67 = 7 := w_67 W hadd hW2 hshift; have hW683 : W 683 = 11 := w_683 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hd_div ho (by norm_num) mod_odd_33
        (wd := 22) (L := [(3, 2), (67, 1), (683, 1)]) (by norm_num) (by decide) (by simp [hW3, hW67, hW683]) (by norm_num)
    · have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift; have hW11 : W 11 = 4 := w_11 W hadd hW2 hshift; have hW43 : W 43 = 6 := w_43 W hadd hW2 hshift; have hW281 : W 281 = 9 := w_281 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hd_div ho (by norm_num) mod_odd_35
        (wd := 21) (L := [(3, 1), (11, 1), (43, 1), (281, 1)]) (by norm_num) (by decide) (by simp [hW3, hW11, hW43, hW281]) (by norm_num)
  · intro p hp hpa
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have hWq : W 683 = 11 := w_683 W hadd hW2 hshift
      have hqp : (683 : ℕ) ∣ 2 ^ 11 + 1 := modPow_dvd_two_pow_add_one (by norm_num) mod_p_11_683
      have hbig : 9 * 683 ≤ 4 * 2 ^ W 683 := by rw [hWq]; norm_num
      exact delta1_witness_forces_prime_pow W hadd hW2 hshift ha9 ha_odd hwa p_11 (by decide) hpa
        p_683 (by decide) (by decide) hqp hbig
    · have hWq : W 2731 = 13 := w_2731 W hadd hW2 hshift
      have hqp : (2731 : ℕ) ∣ 2 ^ 13 + 1 := modPow_dvd_two_pow_add_one (by norm_num) mod_p_13_2731
      have hbig : 9 * 2731 ≤ 4 * 2 ^ W 2731 := by rw [hWq]; norm_num
      exact delta1_witness_forces_prime_pow W hadd hW2 hshift ha9 ha_odd hwa p_13 (by decide) hpa
        p_2731 (by decide) (by decide) hqp hbig
    · have hWq : W 43691 = 17 := w_43691 W hadd hW2 hshift
      have hqp : (43691 : ℕ) ∣ 2 ^ 17 + 1 := modPow_dvd_two_pow_add_one (by norm_num) mod_p_17_43691
      have hbig : 9 * 43691 ≤ 4 * 2 ^ W 43691 := by rw [hWq]; norm_num
      exact delta1_witness_forces_prime_pow W hadd hW2 hshift ha9 ha_odd hwa p_17 (by decide) hpa
        p_43691 (by decide) (by decide) hqp hbig
    · have hWq : W 174763 = 19 := w_174763 W hadd hW2 hshift
      have hqp : (174763 : ℕ) ∣ 2 ^ 19 + 1 := modPow_dvd_two_pow_add_one (by norm_num) mod_p_19_174763
      have hbig : 9 * 174763 ≤ 4 * 2 ^ W 174763 := by rw [hWq]; norm_num
      exact delta1_witness_forces_prime_pow W hadd hW2 hshift ha9 ha_odd hwa p_19 (by decide) hpa
        p_174763 (by decide) (by decide) hqp hbig

private lemma even_delta1_kills (W : ℕ → ℕ)
    (hadd : ∀ x y : ℕ, x ≠ 0 → y ≠ 0 → W (x * y) = W x + W y) (hW2 : W 2 = 1)
    (hshift : ∀ p : ℕ, p.Prime → p ≠ 2 → W p = W (p + 1))
    {a r u : ℕ} (hwa : W (2 ^ a + 1) = a + 2)
    (hr1 : 1 ≤ r) (hu : Odd u) (haru : a = 2 ^ r * u) :
    r ∉ ({5, 6, 9, 10, 11, 12, 18} : Finset ℕ) ∧
    (r = 1 → ∀ d ∈ ({7, 9, 11, 13, 15, 17} : Finset ℕ), ¬ d ∣ u) ∧
    (r = 2 → ∀ d ∈ ({5, 7, 9} : Finset ℕ), ¬ d ∣ u) ∧
    (r = 3 → ¬ 7 ∣ u) := by
  have lift_u : ∀ d0 : ℕ, d0 ∣ u → (2 ^ r * d0) ∣ a ∧ Odd (a / (2 ^ r * d0)) := by
    intro d0 hd0
    obtain ⟨t, ht⟩ := hd0
    have hd_pos : 0 < 2 ^ r * d0 := by
      have hd0_pos : 0 < d0 := by
        by_contra h0
        have : d0 = 0 := by omega
        rw [this, zero_mul] at ht; subst ht; simp at hu
      exact Nat.mul_pos Nat.one_le_two_pow hd0_pos
    have hmul : a = (2 ^ r * d0) * t := by rw [haru, ht]; ring
    refine ⟨⟨t, hmul⟩, ?_⟩
    rw [hmul, Nat.mul_div_cancel_left t hd_pos]
    rcases Nat.even_or_odd t with hev | hod
    · exfalso; have : Even u := by rw [ht]; exact hev.mul_left d0
      exact (Nat.not_even_iff_odd.mpr hu) this
    · exact hod
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hr; subst hr
      have hW1 : W 641 = 11 := w_641 W hadd hW2 hshift
      have hW2p : W 6700417 = 26 := w_6700417 W hadd hW2 hshift
      exact kill_fermat_pair_delta1 W hadd hW2 hshift hwa haru hu p_641 p_6700417 (by decide)
        sqmod_f_5_a sqmod_f_5_b hW1 hW2p (by norm_num)
    · intro hr; subst hr
      have hWp : W 274177 = 21 := w_274177 W hadd hW2 hshift
      exact kill_fermat_single_delta1 W hadd hW2 hshift hwa haru hu (by norm_num) sqmod_f_6 hWp (by norm_num)
    · intro hr; subst hr
      have hWp : W 2424833 = 25 := w_2424833 W hadd hW2 hshift
      exact kill_fermat_single_delta1 W hadd hW2 hshift hwa haru hu (by norm_num) sqmod_f_9 hWp (by norm_num)
    · intro hr; subst hr
      have hWp : W 45592577 = 30 := w_45592577 W hadd hW2 hshift
      exact kill_fermat_single_delta1 W hadd hW2 hshift hwa haru hu (by norm_num) sqmod_f_10 hWp (by norm_num)
    · intro hr; subst hr
      have hW1 : W 319489 = 20 := w_319489 W hadd hW2 hshift
      have hW2p : W 974849 = 23 := w_974849 W hadd hW2 hshift
      exact kill_fermat_pair_delta1 W hadd hW2 hshift hwa haru hu p_319489 p_974849 (by decide)
        sqmod_f_11_a sqmod_f_11_b hW1 hW2p (by norm_num)
    · intro hr; subst hr
      have hWp : W 114689 = 19 := w_114689 W hadd hW2 hshift
      exact kill_fermat_single_delta1 W hadd hW2 hshift hwa haru hu (by norm_num) sqmod_f_12 hWp (by norm_num)
    · intro hr; subst hr
      have hWp : W 13631489 = 29 := w_13631489 W hadd hW2 hshift
      exact kill_fermat_single_delta1 W hadd hW2 hshift hwa haru hu (by norm_num) sqmod_f_18 hWp (by norm_num)
  · intro hr1eq d hd hd_div
    subst hr1eq
    simp only [mem_insert, mem_singleton] at hd
    obtain ⟨hmd, hmo⟩ := lift_u d hd_div
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    · have hW29 : W 29 = 6 := w_29 W hadd hW2 hshift; have hW113 : W 113 = 8 := w_113 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hmd hmo (by norm_num) mod_even_1_7
        (wd := 14) (L := [(29, 1), (113, 1)]) (by norm_num) (by decide) (by simp [hW29, hW113]) (by norm_num)
    · have hW37 : W 37 = 6 := w_37 W hadd hW2 hshift; have hW109 : W 109 = 8 := w_109 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hmd hmo (by norm_num) mod_even_1_9
        (wd := 14) (L := [(37, 1), (109, 1)]) (by norm_num) (by decide) (by simp [hW37, hW109]) (by norm_num)
    · have hW397 : W 397 = 10 := w_397 W hadd hW2 hshift; have hW2113 : W 2113 = 12 := w_2113 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hmd hmo (by norm_num) mod_even_1_11
        (wd := 22) (L := [(397, 1), (2113, 1)]) (by norm_num) (by decide) (by simp [hW397, hW2113]) (by norm_num)
    · have hW1613 : W 1613 = 13 := w_1613 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hmd hmo (by norm_num) mod_even_1_13
        (wd := 13) (L := [(1613, 1)]) (by norm_num) (by decide) (by simp [hW1613]) (by norm_num)
    · have hW5 : W 5 = 3 := w_5 W hadd hW2 hshift; have hW13 : W 13 = 4 := w_13 W hadd hW2 hshift; have hW41 : W 41 = 6 := w_41 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hmd hmo (by norm_num) mod_even_1_15
        (wd := 16) (L := [(5, 2), (13, 1), (41, 1)]) (by norm_num) (by decide) (by simp [hW5, hW13, hW41]) (by norm_num)
    · have hW953 : W 953 = 12 := w_953 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hmd hmo (by norm_num) mod_even_1_17
        (wd := 12) (L := [(953, 1)]) (by norm_num) (by decide) (by simp [hW953]) (by norm_num)
  · intro hr2eq d hd hd_div
    subst hr2eq
    simp only [mem_insert, mem_singleton] at hd
    obtain ⟨hmd, hmo⟩ := lift_u d hd_div
    rcases hd with rfl | rfl | rfl
    · have hW61681 : W 61681 = 18 := w_61681 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hmd hmo (by norm_num) mod_even_2_5
        (wd := 18) (L := [(61681, 1)]) (by norm_num) (by decide) (by simp [hW61681]) (by norm_num)
    · have hW15790321 : W 15790321 = 27 := w_15790321 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hmd hmo (by norm_num) mod_even_2_7
        (wd := 27) (L := [(15790321, 1)]) (by norm_num) (by decide) (by simp [hW15790321]) (by norm_num)
    · have hW17 : W 17 = 5 := w_17 W hadd hW2 hshift; have hW241 : W 241 = 9 := w_241 W hadd hW2 hshift; have hW433 : W 433 = 9 := w_433 W hadd hW2 hshift
      exact kill_by_modPow_list W hadd hW2 hshift hwa hmd hmo (by norm_num) mod_even_2_9
        (wd := 23) (L := [(17, 1), (241, 1), (433, 1)]) (by norm_num) (by decide) (by simp [hW17, hW241, hW433]) (by norm_num)
  · intro hr3eq h7u
    subst hr3eq
    obtain ⟨hmd, hmo⟩ := lift_u 7 h7u
    have hW257 : W 257 = 9 := w_257 W hadd hW2 hshift; have hW5153 : W 5153 = 14 := w_5153 W hadd hW2 hshift
    exact kill_by_modPow_list W hadd hW2 hshift hwa hmd hmo (by norm_num) mod_even_3_7
      (wd := 23) (L := [(257, 1), (5153, 1)]) (by norm_num) (by decide) (by simp [hW257, hW5153]) (by norm_num)

end ExhaustElimination

/-- Main reduction splits `A c < B c` into `Δ = 1` (`H1` odd / `H2` even) and `2 ≤ Δ` (`H3` odd / `H4` even). -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R19.H2 := by
  intro h1 h2 h3 h4 W hadd hW2 hshift c hc hpow hlt_bal
  let A := ∑ p ∈ c.primeFactors, W (1 + p ^ c.factorization p)
  let B := ∑ p ∈ c.primeFactors, c.factorization p * W p
  by_cases hdelta1 : A + 1 = B
  · have hf1 := h1 W hadd hW2 hshift c hc hpow hdelta1
    have hf2 := h2 W hadd hW2 hshift c hc hpow hdelta1
    refine ((hf1.union hf2).union (Set.finite_Iic 8)).subset ?_
    intro a ha
    change 5 ≤ a ∧ ∃ S : Finset ℕ, _ at ha
    obtain ⟨ha5, S, hS4, hSIcc, hSp, heq⟩ := ha
    by_cases ha8 : a ≤ 8
    · exact Or.inr ha8
    have ha9 : 9 ≤ a := by omega
    have hwa_raw := weight_two_pow_add_one_eq_delta W hadd hW2 hshift c a hc (by omega) S hSp hlt_bal heq
    have hwa : W (2 ^ a + 1) = a + 2 := by change W (2 ^ a + 1) = a + 1 + (B - A) at hwa_raw; omega
    have hdvd_all : ∀ d : ℕ, d ∣ 2 ^ a + 1 → 2 ^ W d < 4 * d := fun d hd => by
      simpa using two_pow_weight_lt_two_pow_mul_of_dvd W hadd hW2 hshift (Δ := 1) (le_of_eq hwa) hd
    rcases Nat.even_or_odd a with hev | hod
    · let r := a.factorization 2
      let u := ordCompl[2] a
      have ha0 : a ≠ 0 := by omega
      have hr1 : 1 ≤ r := Nat.Prime.factorization_pos_of_dvd Nat.prime_two ha0 hev.two_dvd
      have hu_odd : Odd u := by
        have h2nd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two ha0
        rw [Nat.dvd_iff_mod_eq_zero] at h2nd
        exact Nat.odd_iff.mpr (by omega)
      have haru : a = 2 ^ r * u := by
        change a = 2 ^ a.factorization 2 * ordCompl[2] a
        exact (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
      obtain ⟨hr_not, hk1, hk2, hk3⟩ :=
        even_delta1_kills W hadd hW2 hshift hwa hr1 hu_odd haru
      have hmodq : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 2 ^ (r + 1) = 1 := fun q hqp hqd =>
        prime_dvd_two_pow_even_add_one_mod hr1 hu_odd hqp (haru ▸ hqd)
      have hferm : 4 ≤ r → (2 ^ (2 ^ r) + 1).Prime →
          (2 ^ r ≤ W (2 ^ (2 ^ r - 1) + 1) ∧ W (2 ^ (2 ^ r - 1) + 1) ≤ 2 ^ r + 1) ∧
          let Mf := ∑ q ∈ (2 ^ (2 ^ r - 1) + 1).primeFactors.filter (fun q => q % 8 = 3),
            (2 ^ (2 ^ r - 1) + 1).factorization q
          (Mf = 2 ∨ Mf = 4) ∧
          (2 ^ r - 1).factorization 3 + 1 + ((2 ^ r - 1).primeFactors.erase 3).card ≤ Mf := by
        intro hr4 hfp
        obtain ⟨hWb, _, _, _, hMlb⟩ :=
          fermat_prime_delta_constraint W hadd hW2 hshift hr4 hu_odd haru (Δ := 1) hwa hfp
        have hr16 : 2 ^ 4 ≤ 2 ^ r := pow_le_pow_right₀ (by decide) hr4
        have hm9 : 9 ≤ 2 ^ r - 1 := by omega
        have hm_odd : Odd (2 ^ r - 1) := by
          have hev2 : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
          obtain ⟨t, ht⟩ := hev2
          exact ⟨t - 1, by omega⟩
        have hm_ub : W (2 ^ (2 ^ r - 1) + 1) ≤ (2 ^ r - 1) + 2 := by omega
        have hM24 := delta1_M3_eq_two_or_four W hadd hW2 hshift hm9 hm_odd hm_ub
        exact ⟨hWb, hM24, hMlb⟩
      exact Or.inl (Or.inr ⟨ha9, hwa, hdvd_all,
        ⟨r, u, hr1, hu_odd, haru, hr_not, hmodq, hk1, hk2, hk3, hferm⟩, S, hS4, hSIcc, hSp, heq⟩)
    · have hdiv3 : ∀ d : ℕ, d ∣ (2 ^ a + 1) / 3 → 2 ^ W d < 3 * d := by
        have hW3 : W 3 = 2 := w_3 W hadd hW2 hshift
        intro d hd
        have hqb := quot_weight_bound W hadd hW2 hshift (m := 1) (one_dvd a)
          (by simpa using hod) (Δ := 1) (le_of_eq hwa) (by simpa using hd)
        rw [show (2 : ℕ) ^ 1 + 1 = 3 by norm_num, hW3, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num] at hqb
        omega
      have hmod8 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 8 = 1 ∨ q % 8 = 3 := fun q hqp hqd =>
        prime_dvd_two_pow_odd_add_one_mod8 hod hqp hqd
      have hM24 := delta1_M3_eq_two_or_four W hadd hW2 hshift ha9 hod (le_of_eq hwa)
      have hMlb := odd_prime_factors_lower_bound_M3 ha9 hod
      obtain ⟨hnot_d, hp_pow⟩ := odd_delta1_kills W hadd hW2 hshift ha9 hod hwa
      have hwag : ((2 ^ a + 1) / 3).Prime → W (2 ^ (a - 2) + 1) = a := by
        intro hwp
        have hrec := wagstaff_prime_recursion W hadd hW2 hshift (by omega) hod hwp
        omega
      exact Or.inl (Or.inl ⟨ha9, hod, hwa, hdvd_all, hdiv3, hmod8, ⟨hM24, hMlb⟩,
        hnot_d, hp_pow, hwag, S, hS4, hSIcc, hSp, heq⟩)
  · have hdelta2 : A + 2 ≤ B := by omega
    have hf3 := h3 W hadd hW2 hshift c hc hpow hdelta2
    have hf4 := h4 W hadd hW2 hshift c hc hpow hdelta2
    refine ((hf3.union hf4).union (Set.finite_Iic 8)).subset ?_
    intro a ha
    change 5 ≤ a ∧ ∃ S : Finset ℕ, _ at ha
    obtain ⟨ha5, S, hS4, hSIcc, hSp, heq⟩ := ha
    by_cases ha8 : a ≤ 8
    · exact Or.inr ha8
    have ha9 : 9 ≤ a := by omega
    have hwa := weight_two_pow_add_one_eq_delta W hadd hW2 hshift c a hc (by omega) S hSp hlt_bal heq
    let Δ := B - A
    change W (2 ^ a + 1) = a + 1 + Δ at hwa
    have hdvd_all : ∀ d : ℕ, d ∣ 2 ^ a + 1 → 2 ^ W d < 2 ^ (Δ + 1) * d := fun d hd =>
      two_pow_weight_lt_two_pow_mul_of_dvd W hadd hW2 hshift (le_of_eq hwa) hd
    have hquot : ∀ m : ℕ, m ∣ a → Odd (a / m) → ∀ d : ℕ, d ∣ (2 ^ a + 1) / (2 ^ m + 1) →
        2 ^ (W (2 ^ m + 1) + W d) < 2 ^ (Δ + 1) * ((2 ^ m + 1) * d) := fun m hm ho d hd =>
      quot_weight_bound W hadd hW2 hshift hm ho (le_of_eq hwa) hd
    let Fb := (2 ^ a + 1).primeFactors.filter (fun q => q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3)
    have hFb_bad : ∀ q ∈ Fb, q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3 := fun _ hq =>
      (Finset.mem_filter.mp hq).2
    have hMb := four_pow_lt_three_pow_mul_of_bad_factors W hadd hW2 hshift (by omega : 1 ≤ a) (le_of_eq hwa)
      Fb (Finset.filter_subset _ _) hFb_bad
    rcases Nat.even_or_odd a with hev | hod
    · let r := a.factorization 2
      let u := ordCompl[2] a
      have ha0 : a ≠ 0 := by omega
      have hr1 : 1 ≤ r := Nat.Prime.factorization_pos_of_dvd Nat.prime_two ha0 hev.two_dvd
      have hu_odd : Odd u := by
        have h2nd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two ha0
        rw [Nat.dvd_iff_mod_eq_zero] at h2nd
        exact Nat.odd_iff.mpr (by omega)
      have haru : a = 2 ^ r * u := by
        change a = 2 ^ a.factorization 2 * ordCompl[2] a
        exact (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
      have hmodq : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 2 ^ (r + 1) = 1 := fun q hqp hqd =>
        prime_dvd_two_pow_even_add_one_mod hr1 hu_odd hqp (haru ▸ hqd)
      have hferm : 4 ≤ r → (2 ^ (2 ^ r) + 1).Prime →
          2 ^ r ≤ W (2 ^ (2 ^ r - 1) + 1) ∧ W (2 ^ (2 ^ r - 1) + 1) ≤ 2 ^ r + Δ ∧
          let Mf := ∑ q ∈ (2 ^ (2 ^ r - 1) + 1).primeFactors.filter (fun q => q % 8 = 3),
            (2 ^ (2 ^ r - 1) + 1).factorization q
          Even Mf ∧ 2 ≤ Mf ∧ 4 ^ Mf < 3 ^ Mf * 2 ^ (Δ + 1) ∧
          (2 ^ r - 1).factorization 3 + 1 + ((2 ^ r - 1).primeFactors.erase 3).card ≤ Mf := by
        intro hr4 hfp
        obtain ⟨⟨h1b, h2b⟩, hMe, hM2, hMlt, hMlb⟩ :=
          fermat_prime_delta_constraint W hadd hW2 hshift hr4 hu_odd haru hwa hfp
        exact ⟨h1b, h2b, hMe, hM2, hMlt, hMlb⟩
      exact Or.inl (Or.inr ⟨ha9, hwa, hdvd_all, hquot, hMb,
        ⟨r, u, hr1, hu_odd, haru, hmodq, hferm⟩, S, hS4, hSIcc, hSp, heq⟩)
    · have hmod8 : ∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → q % 8 = 1 ∨ q % 8 = 3 := fun q hqp hqd =>
        prime_dvd_two_pow_odd_add_one_mod8 hod hqp hqd
      obtain ⟨hMe, hM2⟩ := odd_M3_even ha9 hod
      let F3 := (2 ^ a + 1).primeFactors.filter (fun q => q % 8 = 3)
      have hF3_bad : ∀ q ∈ F3, q = 3 ∨ q % 3 = 2 ∨ q % 8 = 3 := fun _ hq =>
        Or.inr (Or.inr (Finset.mem_filter.mp hq).2)
      have hMlt := four_pow_lt_three_pow_mul_of_bad_factors W hadd hW2 hshift (by omega : 1 ≤ a) (le_of_eq hwa)
        F3 (Finset.filter_subset _ _) hF3_bad
      have hMlb := odd_prime_factors_lower_bound_M3 ha9 hod
      have hwag : ((2 ^ a + 1) / 3).Prime → W (2 ^ (a - 2) + 1) = (a - 2) + 1 + Δ := by
        intro hwp
        have hrec := wagstaff_prime_recursion W hadd hW2 hshift (by omega) hod hwp
        omega
      exact Or.inl (Or.inl ⟨ha9, hod, hwa, hdvd_all, hquot, hMb, hmod8,
        ⟨hMe, hM2, hMlt, hMlb⟩, hwag, S, hS4, hSIcc, hSp, heq⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R19_H2_R1

