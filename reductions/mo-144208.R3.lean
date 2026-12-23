import OMAStatements.S_mo_144208

-- Reduction mo-144208.R3 of the power sum problem from MathOverflow 144208
-- Credit: @Qwert-ly
-- Source: https://mathoverflow.net/questions/144208
-- Earlier merged contributions are credited at the corresponding lemmas.

/-!
# A prime-by-prime sieve for powers of power sums

Put S_k = ∑ i ∈ Icc 1 n, i^k and T = n(n+1)/2. After the elementary
cases we have n ≥ 5, T odd, b ≥ 4 and c = ab + e with 1 ≤ e ≤ b-2.

For each prime p dividing T set s = v_p(T). For positive even k,
v_p(S_k) is s-1 if p-1 divides k. Otherwise it is at least s+v_p(k),
with strict inequality exactly when the nonzero residue r of k modulo
p-1 satisfies p² ∣ ∑ i ∈ range p, i^r. The proof uses the carries
in multiplication modulo p, then lifts a block by translation.
Pairing terms gives the corresponding test for odd k ≥ 3, with
r taken from k-1. See even_full and odd_full.

Use this test on the output exponent c. Write T = d f with all the
exceptional prime powers in f and the others in d. The input exponent
needs no regularity assumption. For odd c we obtain
d^(b-4) ∣ (c(c-1))², with stronger bounds for odd a and for gap one.
For even c we obtain d^(b-2) ∣ (2^e-1)^(b-2) c². The size estimates
and the finite checks below show that f = 1 forces the squarefree
case H3. In H1 and H2 each prime of f is at least 37. In particular,
small_prime_support proves the original conclusion independently of
H1 through H3 when T has a repeated prime factor and all its prime
factors are smaller than 37.

At a prime with p-1 dividing c, comparing the first-order terms
modulo p² cancels a altogether and gives the extra congruence in H2
and H3. All three hypotheses are still open in this reduction.
-/

namespace OMA.R_mo_144208_R3

open Finset

/-- Odd output exponent. All the prime factors of f must pass the
exceptional test at c-1. The complementary divisor d is controlled
by two consecutive integers, with sharper tests at gap one. -/
def H1 : Prop :=
  ∀ a b e n d f : ℕ, 0 < a → 4 ≤ b → 0 < e → e + 2 ≤ b → 37 ≤ n →
    (n % 4 = 1 ∨ n % 4 = 2) →
    let c := a * b + e
    let T := n * (n + 1)/2
    Odd c → T = d * f → Nat.Coprime d f → 37 ≤ f →
    (∀ p : ℕ, p.Prime → p ∣ f → 37 ≤ p ∧ ¬p - 1 ∣ c - 1 ∧
      p ^ 2 ∣ ∑ i ∈ Finset.range p, i ^ ((c - 1) % (p - 1))) →
    (∀ p : ℕ, p.Prime → p ∣ d → ¬p - 1 ∣ c - 1 →
      ¬p ^ 2 ∣ ∑ i ∈ Finset.range p, i ^ ((c - 1) % (p - 1))) →
    d ^ (b - 4) ∣ (c * (c - 1)) ^ 2 → (Odd a → d ^ (b - 2) ∣ c * (c - 1)) →
    (e = 1 → (b = 4 → d ∣ c ^ 2) ∧ (5 ≤ b → d ∣ b * c)) →
    (∀ p : ℕ, p.Prime → p ∣ T → p - 1 ∣ a → p ^ 2 ∣ T) →
    (Even a → Odd b → 2 ^ (a + 1) ≤ n) → (Even a → b = 4 → 2 ^ a ≤ n + 3) →
    (a + 1) ^ b * n ^ e ≤ (n + (a + 1)) ^ b → n ^ (b - e - 1) ≤ (a + 1) ^ b → c < n * b ^ 2 →
    (∑ i ∈ Finset.Icc 1 n, i ^ a) ^ b ≠ ∑ i ∈ Finset.Icc 1 n, i ^ c

/-- Even output exponent with exceptional prime factors. The input
and the gap are even. The residue test uses c itself. At primes
with p - 1 dividing c, the congruence modulo p ^ 2 is independent of a. -/
def H2 : Prop :=
  ∀ a b e n d f : ℕ, 0 < a → 4 ≤ b → 0 < e → e + 2 ≤ b → 37 ≤ n →
    (n % 4 = 1 ∨ n % 4 = 2) →
    let c := a * b + e
    let T := n * (n + 1)/2
    Even a → Even e → T = d * f → Nat.Coprime d f → 37 ≤ f →
    (∀ p : ℕ, p.Prime → p ∣ f → 37 ≤ p ∧ ¬p - 1 ∣ c ∧
      p ^ 2 ∣ ∑ i ∈ Finset.range p, i ^ (c % (p - 1))) →
    (∀ p : ℕ, p.Prime → p ∣ d → ¬p - 1 ∣ c →
      ¬p ^ 2 ∣ ∑ i ∈ Finset.range p, i ^ (c % (p - 1))) →
    d ^ (b - 2) ∣ (2 ^ e - 1) ^ (b - 2) * c ^ 2 →
    (∀ p : ℕ, p.Prime → p ∣ d → ¬p - 1 ∣ c → p ^ (b - 2) ∣ c) →
    (∀ p : ℕ, p.Prime → p ∣ T →
      (p - 1 ∣ c → ¬p ^ 2 ∣ T ∧ p - 1 ∣ a ∧ p - 1 ∣ e ∧
        ∃ q : ℕ, (n = q * p ∨ n + 1 = q * p) ∧ (q * (p - 1)) ^ (b - 1) ≡
          1 + e * (∑ i ∈ Finset.Icc 1 (p - 1), (i ^ (p - 1) - 1)) [MOD p ^ 2]) ∧
      (¬p - 1 ∣ c → p - 1 ∣ a → p ^ 2 ∣ T)) →
    (Even b → 2 ^ (a + 1) ≤ n) →
    (a + 1) ^ b * n ^ e ≤ (n + (a + 1)) ^ b → n ^ (b - e - 1) ≤ (a + 1) ^ b → c < n * b ^ 2 →
    (∑ i ∈ Finset.Icc 1 n, i ^ a) ^ b ≠ ∑ i ∈ Finset.Icc 1 n, i ^ c

/-- The squarefree case. Each prime divisor of the triangular number
has p - 1 dividing both the input exponent and the gap. -/
def H3 : Prop :=
  ∀ a b e n : ℕ, 4 ≤ a → 7 ≤ b → 4 ≤ e → e + 2 ≤ b → 5 ≤ n →
    (n % 4 = 1 ∨ n % 4 = 2) → Even a → Odd b → Even e →
    let T := n * (n + 1)/2
    T ∣ 2 ^ a - 1 → T ∣ 2 ^ e - 1 →
    (∀ p : ℕ, p.Prime → p ∣ T → ¬p ^ 2 ∣ T ∧ p - 1 ∣ a ∧ p - 1 ∣ e ∧
      ∃ q : ℕ, (n = q * p ∨ n + 1 = q * p) ∧ (q * (p - 1)) ^ (b - 1) ≡
        1 + e * (∑ i ∈ Finset.Icc 1 (p - 1), (i ^ (p - 1) - 1)) [MOD p ^ 2]) →
    (a + 1) ^ b * n ^ e ≤ (n + (a + 1)) ^ b → n ^ (b - e - 1) ≤ (a + 1) ^ b → a * b + e < n * b ^ 2 →
    (∑ i ∈ Finset.Icc 1 n, i ^ a) ^ b ≠ ∑ i ∈ Finset.Icc 1 n, i ^ (a * b + e)

/-! ## Taylor estimates and divisibility of binomial coefficients -/

namespace PowerSumSieve

/-- Two falling factors in the binomial coefficient pay for the two
powers of the step retained in a Taylor expansion. -/
lemma twice_choose (k : ℕ) : k.choose 2 * 2 = k * (k - 1) := by
  cases k with
  | zero => decide
  | succ k =>
    simpa using (Nat.add_one_mul_choose_eq k 1).symm

lemma choose_pair {k j : ℕ} (hj : 2 ≤ j) :
    k.choose j * (j * (j-1)) = k * (k-1) * (k-2).choose (j-2) := by
  rw [← twice_choose, ← mul_assoc, Nat.choose_mul hj, ← twice_choose]
  ring

section Prime
variable {p : ℕ} [hp : Fact p.Prime]

lemma index_bound (h5 : 5 ≤ p) {j : ℕ} (hj : 3 ≤ j) :
    padicValNat p j + padicValNat p (j-1) + 3 ≤ j := by
  have big : j < p ^ (j-2) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show 3+r-2 = r+1 by omega]
    induction r with
    | zero => simpa using (show 3 < p by omega)
    | succ r ih =>
      specialize ih (by omega)
      rw [pow_succ]
      nlinarith
  have small (x : ℕ) (hx : 0 < x) (hle : x ≤ j) : padicValNat p x < j-2 :=
    (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp
      (lt_of_le_of_lt ((Nat.le_of_dvd hx pow_padicValNat_dvd).trans hle) big)
  by_cases h : p ∣ j
  · have hd : ¬p ∣ j-1 := by
      intro hd
      have g := Nat.dvd_sub h hd
      rw [show j-(j-1) = 1 by omega] at g
      exact hp.out.not_dvd_one g
    rw [padicValNat.eq_zero_of_not_dvd hd]
    have := small j (by omega) le_rfl
    omega
  · rw [padicValNat.eq_zero_of_not_dvd h]
    have := small (j-1) (by omega) (by omega)
    omega

lemma coeff_bound (h5 : 5 ≤ p) {j k s : ℕ} (hj : 3 ≤ j) (hk : j ≤ k) (hs : 1 ≤ s) :
    p ^ (padicValNat p k + padicValNat p (k-1) + 2*s + 1) ∣
      k.choose j * (p^s)^j := by
  have hc := (Nat.choose_pos hk).ne'
  have h1 := congrArg (padicValNat p) (choose_pair (k:=k) (j:=j) (by omega))
  have hd := (Nat.choose_pos (show j-2 ≤ k-2 by omega)).ne'
  rw [padicValNat.mul hc (by exact mul_ne_zero (by omega) (by omega)),
      padicValNat.mul (a:=j) (by omega) (by omega),
      padicValNat.mul (mul_ne_zero (by omega) (by omega)) hd,
      padicValNat.mul (a:=k) (by omega) (by omega)] at h1
  have h2 := index_bound h5 hj
  have h3 : 2*s + j ≤ j*s + 2 := by nlinarith
  rw [padicValNat_dvd_iff_le (mul_ne_zero hc (by positivity)), padicValNat.mul hc (by positivity),
      padicValNat.pow, padicValNat.prime_pow]
  omega

lemma choose_val {k : ℕ} (h3 : 3 ≤ p) (hk : 2 ≤ k) :
    padicValNat p (k.choose 2) = padicValNat p k + padicValNat p (k-1) := by
  have h := congrArg (padicValNat p) (twice_choose k)
  have h2 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  rw [padicValNat.mul (Nat.choose_pos hk).ne' (by decide),
    padicValNat.eq_zero_of_not_dvd h2, add_zero, padicValNat.mul (by omega) (by omega)] at h
  exact h

lemma taylor (h5 : 5 ≤ p) {k s : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (x y : ℤ) (hy : (p:ℤ)^s ∣ y) :
    (x+y)^k ≡ x^k + (k:ℤ)*y*x^(k-1) + k.choose 2*y^2*x^(k-2)
       [ZMOD (p:ℤ) ^ (padicValNat p k + padicValNat p (k-1) + 2*s + 1)] := by
  rw [add_comm x y, add_pow, show k + 1 = 3 + (k-2) by omega, sum_range_add]
  have tail : (p:ℤ) ^ (padicValNat p k + padicValNat p (k-1) + 2*s + 1) ∣
      ∑ j ∈ range (k-2), y^(3+j)*x^(k-(3+j))*↑(k.choose (3+j)) := by
    apply dvd_sum
    intro j hj
    rw [mem_range] at hj
    have g : (p:ℤ) ^ (padicValNat p k + padicValNat p (k-1) + 2*s + 1) ∣
        ↑(k.choose (3+j))*((p:ℤ)^s)^(3+j) := by
      exact_mod_cast coeff_bound h5 (j:=3+j) (k:=k) (by omega) (by omega) hs
    rw [mul_comm _ (↑(k.choose (3+j)) : ℤ), ← mul_assoc]
    exact dvd_mul_of_dvd_left (g.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hy _))) _
  have main : (∑ i ∈ range 3, y^i*x^(k-i)*↑(k.choose i)) =
      x^k + (k:ℤ)*y*x^(k-1) + k.choose 2*y^2*x^(k-2) := by
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right]
    ring
  rw [main]
  simpa only [add_zero] using (Int.ModEq.refl
    (x^k + (k:ℤ)*y*x^(k-1) + k.choose 2*y^2*x^(k-2))).add
      (Int.modEq_zero_iff_dvd.mpr tail)

end Prime

lemma mod_sum {n : ℕ} {s : Finset ℕ} {f g : ℕ → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD n]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD n] := by
  rw [Nat.modEq_iff_dvd, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  exact dvd_sum (fun i hi => (h i hi).dvd)

lemma imod_sum {n : ℤ} {s : Finset ℕ} {f g : ℕ → ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD n]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD n] := by
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum (fun i hi => Int.modEq_iff_dvd.mp (h i hi))

lemma blocks (m z : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (m*z), f i = ∑ j ∈ range m, ∑ i ∈ range z, f (i+j*z) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    simp only [add_comm (m*z)]

lemma sumPos (k : ℕ) {n : ℕ} (hn : 2 ≤ n) : 0 < ∑ i ∈ range n, i^k := by
  have h := single_le_sum (f:=fun i : ℕ => i^k) (fun i _ => Nat.zero_le _)
    (show 1 ∈ range n from mem_range.mpr hn)
  rw [one_pow] at h
  exact h

lemma icc_range {k : ℕ} (n : ℕ) (hk : 0 < k) :
    ∑ j ∈ Icc 1 n, j^k = ∑ j ∈ range (n+1), j^k := by
  induction n with
  | zero => simp [hk.ne']
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ _ (n+1)]

lemma drop_zero {m a b : ℕ} (h : m ∣ b) : a+b ≡ a [MOD m] := by
  simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr h).add_left a

lemma factorVal {p : ℕ} [hp : Fact p.Prime] {a n : ℕ} (ha : a ≠ 0)
    (h : p^n ∣ a) (h' : ¬ p^(n+1) ∣ a) : padicValNat p a = n := by
  rw [padicValNat_dvd_iff_le ha] at h h'
  omega

lemma drop_unit {p a : ℕ} [hp : Fact p.Prime] (h : ¬ p ∣ a) (i n : ℕ) :
    p^i ∣ a*n ↔ p^i ∣ n :=
  ⟨(Nat.Coprime.pow_left i (hp.out.coprime_iff_not_dvd.mpr h)).dvd_of_dvd_mul_left,
    fun h => dvd_mul_of_dvd_right h _⟩

lemma step_bound {p : ℕ} [hp : Fact p.Prime] (h3 : 3 ≤ p) {j k s : ℕ}
    (hj : 2 ≤ j) (hk : j ≤ k) (hs : 1 ≤ s) :
    p ^ (padicValNat p k + 2*s) ∣ k.choose j * (p^s)^j := by
  have big : j < p^(j-1) := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show 2+r-1 = r+1 by omega]
    induction r with
    | zero => simpa using (show 2 < p by omega)
    | succ r ih =>
      specialize ih (by omega) (by omega)
      rw [pow_succ]
      nlinarith
  have hval : padicValNat p j < j-1 :=
    (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp
      (lt_of_le_of_lt (Nat.le_of_dvd (by omega) pow_padicValNat_dvd) big)
  have eq := Nat.choose_mul (n:=k) (show 1 ≤ j by omega)
  simp only [Nat.choose_one_right] at eq
  have hc := (Nat.choose_pos hk).ne'
  have hd := (Nat.choose_pos (show j-1 ≤ k-1 by omega)).ne'
  have h := congrArg (padicValNat p) eq
  rw [padicValNat.mul hc (by omega), padicValNat.mul (by omega) hd] at h
  have hjs : 2*s+j ≤ j*s+2 := by nlinarith
  rw [padicValNat_dvd_iff_le (mul_ne_zero hc (by positivity)), padicValNat.mul hc (by positivity),
      padicValNat.pow, padicValNat.prime_pow]
  omega

lemma taylor_one {p : ℕ} [hp : Fact p.Prime] (h3 : 3 ≤ p) {k s : ℕ} (hk : 1 ≤ k)
    (hs : 1 ≤ s) (x y : ℤ) (hy : (p:ℤ)^s ∣ y) :
    (x+y)^k ≡ x^k + (k:ℤ)*y*x^(k-1)
       [ZMOD (p:ℤ) ^ (padicValNat p k + 2*s)] := by
  rw [add_comm x y, add_pow, show k + 1 = 2 + (k-1) by omega, sum_range_add]
  have tail : (p:ℤ) ^ (padicValNat p k + 2*s) ∣
      ∑ j ∈ range (k-1), y^(2+j)*x^(k-(2+j))*↑(k.choose (2+j)) := by
    apply dvd_sum
    intro j hj
    rw [mem_range] at hj
    have g : (p:ℤ) ^ (padicValNat p k + 2*s) ∣
        ↑(k.choose (2+j))*((p:ℤ)^s)^(2+j) := by
      exact_mod_cast step_bound h3 (j:=2+j) (k:=k) (by omega) (by omega) hs
    rw [mul_comm _ (↑(k.choose (2+j)) : ℤ), ← mul_assoc]
    exact dvd_mul_of_dvd_left (g.trans (mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hy _))) _
  have main : (∑ i ∈ range 2, y^i*x^(k-i)*↑(k.choose i)) =
      x^k + (k:ℤ)*y*x^(k-1) := by
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, Nat.sub_zero,
      Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right]
    ring
  rw [main]
  simpa only [add_zero] using (Int.ModEq.refl
    (x^k + (k:ℤ)*y*x^(k-1))).add (Int.modEq_zero_iff_dvd.mpr tail)

end PowerSumSieve

/-! ## Carry sums and the residue test -/

namespace PowerSumSieve

section
variable {p : ℕ} [hp : Fact p.Prime]

lemma scale_permutation {d : ℕ} (hd : (d:ZMod p) ≠ 0) (k : ℕ) :
    ∑ i ∈ range p, (d*i%p)^k = ∑ i ∈ range p, i^k := by
  let f (x : ℕ) := ((d:ZMod p) * x).val
  let g (x : ℕ) := ((d:ZMod p)⁻¹ * x).val
  apply sum_bij' (fun i _ => f i) (fun i _ => g i)
  · exact fun i _ => mem_range.mpr (ZMod.val_lt _)
  · exact fun i _ => mem_range.mpr (ZMod.val_lt _)
  · intro i hi
    dsimp [f,g]
    rw [ZMod.natCast_zmod_val, inv_mul_cancel_left₀ hd, ZMod.val_natCast_of_lt (mem_range.mp hi)]
  · intro i hi
    dsimp [f,g]
    rw [ZMod.natCast_zmod_val, mul_inv_cancel_left₀ hd, ZMod.val_natCast_of_lt (mem_range.mp hi)]
  · intro i _
    dsimp [f]
    rw [← Nat.cast_mul, ZMod.val_natCast]

lemma has_multiplier {k : ℕ} (h : ¬p-1 ∣ k) :
    ∃ d : ℕ, (d:ZMod p) ≠ 0 ∧ (d:ZMod p)^k ≠ 1 := by
  have g := FiniteField.forall_pow_eq_one_iff (ZMod p) k
  rw [ZMod.card] at g
  obtain ⟨x,hx⟩ := not_forall.mp (mt g.mp h)
  refine ⟨(x : ZMod p).val, ?_, ?_⟩
  · rw [ZMod.natCast_zmod_val]
    exact x.ne_zero
  · rw [ZMod.natCast_zmod_val]
    intro eq
    exact hx (Units.ext (by simpa using eq))

lemma basic_block {k : ℕ} (hk : 1 ≤ k) :
    p ∣ ∑ i ∈ range p, i^k ↔ ¬p-1 ∣ k := by
  constructor
  · intro h dh
    obtain ⟨m,hm⟩ := dh
    have e : ∑ i ∈ range p, (i:ZMod p)^k = ((p-1:ℕ) : ZMod p) := by
      have hp1 := hp.out.two_le
      conv_lhs => arg 1; rw [show p = (p-1)+1 by omega]
      rw [sum_range_succ', Nat.cast_zero, zero_pow (by omega), add_zero]
      calc
        _ = ∑ _ ∈ range (p-1), (1:ZMod p) := by
          apply sum_congr rfl
          intro i hi
          have hne : ((i+1:ℕ):ZMod p) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff]
            intro hw
            have := Nat.le_of_dvd (by omega : 0 < i+1) hw
            rw [mem_range] at hi
            omega
          rw [hm, pow_mul, ZMod.pow_card_sub_one_eq_one hne, one_pow]
        _ = _ := by simp
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum] at h
    simp only [Nat.cast_pow] at h
    rw [e, ZMod.natCast_eq_zero_iff] at h
    have hp1 := hp.out.two_le
    have := Nat.le_of_dvd (by omega : 0 < p-1) h
    omega
  · intro h
    obtain ⟨d,hd,hd'⟩ := has_multiplier h
    have g := congrArg (fun z : ℕ => (z:ZMod p)) (scale_permutation hd k)
    simp only [Nat.cast_sum, Nat.cast_pow, ZMod.natCast_mod, Nat.cast_mul, mul_pow,
      ← mul_sum] at g
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    simp only [Nat.cast_pow]
    exact (mul_eq_zero.mp (by rw [sub_mul, one_mul, g, sub_self] :
      ((d:ZMod p)^k - 1) * (∑ i ∈ range p, (i:ZMod p)^k) = 0)).resolve_left (sub_ne_zero.mpr hd')

lemma basic_multiple {k m : ℕ} (hk : 1 ≤ k) (h : ¬p-1 ∣ k) (hm : p ∣ m) :
    p ∣ ∑ i ∈ range m, i^k := by
  obtain ⟨q, rfl⟩ := hm
  rw [mul_comm, blocks]
  apply dvd_sum
  intro j _
  have hc : ∑ i ∈ range p, (i+j*p)^k ≡ ∑ i ∈ range p, i^k [MOD p] :=
    mod_sum (fun i _ => (drop_zero (dvd_mul_left p j)).pow k)
  exact (hc.dvd_iff dvd_rfl).mpr ((basic_block hk).mpr h)

lemma not_even_dvd (h3 : 3 ≤ p) {k : ℕ} (hk : Odd k) : ¬p-1 ∣ k := by
  intro he
  have := (hp.out.even_sub_one (by omega)).two_dvd.trans he
  rw [Nat.odd_iff] at hk
  omega

lemma odd_drop (h3 : 3 ≤ p) {m k : ℕ} (hk : Odd k) (hm : p ∣ m) :
    p ∣ ∑ i ∈ range m, i^k :=
  basic_multiple hk.pos (not_even_dvd h3 hk) hm

end

section
variable {p : ℕ} [hp : Fact p.Prime]

/-- Multiplication by d permutes the residues. The first-order error is a
weighted sum of the carries in this permutation. -/
lemma carry (h3 : 3 ≤ p) {k d : ℕ} (hk : 1 ≤ k) (hd : (d:ZMod p) ≠ 0) :
    (d^k-1) * (∑ i ∈ range p, i^k) ≡
      k*p * (∑ i ∈ range p, (d*i/p)*(d*i%p)^(k-1)) [MOD p^(padicValNat p k + 2)] := by
  have pos : 1 ≤ d^k := by
    have dn : d ≠ 0 := fun h => hd (by simp [h])
    exact Nat.one_le_pow _ _ (by omega)
  have h : d^k * (∑ i ∈ range p, i^k) ≡ (∑ i ∈ range p, i^k) +
      k*p * (∑ i ∈ range p, (d*i/p)*(d*i%p)^(k-1)) [MOD p^(padicValNat p k + 2)] := by
    rw [mul_sum, mul_sum, ← scale_permutation hd k, ← sum_add_distrib]
    apply mod_sum
    intro i _
    rw [← mul_pow]
    have t := taylor_one h3 hk (s:=1) (by decide) (↑(d*i%p)) ((p:ℤ)*↑(d*i/p))
      (by rw [pow_one]; exact dvd_mul_right _ _)
    have u : (d*i%p + p*(d*i/p))^k ≡
        (d*i%p)^k + k*(p*(d*i/p))*(d*i%p)^(k-1) [MOD p^(padicValNat p k + 2)] := by
      apply Int.natCast_modEq_iff.mp
      push_cast
      exact t
    rw [Nat.mod_add_div] at u
    convert u using 1
    ring
  rw [← Nat.sub_add_cancel pos, add_comm _ 1, add_mul, one_mul] at h
  exact Nat.ModEq.add_left_cancel' _ h

lemma unit_diff {d k : ℕ} (hd : (d:ZMod p) ≠ 0) (hu : (d:ZMod p)^k ≠ 1) :
    ¬p ∣ d^k-1 := by
  intro he
  have dn : d ≠ 0 := fun h => hd (by simp [h])
  have pos : 1 ≤ d^k := Nat.one_le_pow _ _ (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub pos, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at he
  exact hu he

lemma split_val {k : ℕ} (hk : k ≠ 0) :
    ∃ q, ¬p ∣ q ∧ k = p^padicValNat p k*q := by
  obtain ⟨q,hq⟩ := (pow_padicValNat_dvd (p:=p) (n:=k))
  refine ⟨q, ?_, hq⟩
  intro he
  apply pow_succ_padicValNat_not_dvd (p:=p) hk
  rw [pow_succ]
  conv_rhs => rw [hq]
  exact mul_dvd_mul_left _ he

lemma block_test (h3 : 3 ≤ p) {k d : ℕ} (hk : 1 ≤ k)
    (hd : (d:ZMod p) ≠ 0) (hu : (d:ZMod p)^k ≠ 1) :
    p^(padicValNat p k + 1) ∣ (∑ i ∈ range p, i^k) ∧
    (p^(padicValNat p k + 2) ∣ (∑ i ∈ range p, i^k) ↔
      p ∣ ∑ i ∈ range p, (d*i/p)*(d*i%p)^(k-1)) := by
  have h := carry h3 hk hd
  have hv := unit_diff hd hu
  obtain ⟨q,hq,e⟩ := split_val (p:=p) (k:=k) (by omega)
  rw [show k*p = p^(padicValNat p k + 1) * q by
    rw [pow_succ, mul_right_comm, ← e], mul_assoc] at h
  constructor
  · rw [← drop_unit hv, h.dvd_iff (pow_dvd_pow p (by omega))]
    exact dvd_mul_right _ _
  · rw [← drop_unit hv, h.dvd_iff dvd_rfl]
    conv_lhs => lhs; rw [show padicValNat p k + 2 = padicValNat p k + 1 + 1 by omega, pow_succ]
    rw [mul_dvd_mul_iff_left (by positivity), ← pow_one p, drop_unit hq]

lemma reduce_pow {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (he : k ≡ r [MOD p-1]) (x : ZMod p) :
    x^k = x^r := by
  by_cases h : x = 0
  · rw [h, zero_pow hk.ne', zero_pow hr.ne']
  have q (i : ℕ) : x^i = x^(i%(p-1)) := by
    conv_lhs => rw [← Nat.mod_add_div i (p-1), pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one h,
      one_pow, mul_one]
  exact (q k).trans ((congrArg (x^·) he).trans (q r).symm)

/-- A Kummer-type reduction. Only the short block of length p at the
reduced index r, not the size of k, matters for this extra factor of p. -/
lemma regular_block (h3 : 3 ≤ p) {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (hlt : r < p-1) (he : k ≡ r [MOD p-1]) :
    p^(padicValNat p k + 1) ∣ (∑ i ∈ range p, i^k) ∧
    (p^(padicValNat p k + 2) ∣ (∑ i ∈ range p, i^k) ↔ p^2 ∣ ∑ i ∈ range p, i^r) := by
  have hn : ¬p-1 ∣ r := fun h => (Nat.not_le.mpr hlt) (Nat.le_of_dvd (by omega) h)
  obtain ⟨d,hd,hu⟩ := has_multiplier hn
  have hpw := reduce_pow (by omega : 0 < k) (by omega : 0 < r) he (d:ZMod p)
  have a := block_test h3 (by omega : 1 ≤ k) hd (by rw [hpw]; exact hu)
  have b := (block_test h3 (by omega : 1 ≤ r) hd hu).2
  have hn' : ¬p ∣ r := fun h => by have := Nat.le_of_dvd (by omega : 0 < r) h; omega
  rw [padicValNat.eq_zero_of_not_dvd hn', zero_add] at b
  refine ⟨a.1, ?_⟩
  rw [a.2,b]
  apply Nat.ModEq.dvd_iff _ dvd_rfl
  apply mod_sum
  intro i _
  apply Nat.ModEq.mul_left
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_pow]
  have hsub : k-1 ≡ r-1 [MOD p-1] := by
    rw [Nat.modEq_iff_dvd, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 1 ≤ k),
      sub_sub_sub_cancel_right]
    exact he.dvd
  exact reduce_pow (by omega) (by omega) hsub _

end

end PowerSumSieve

/-! ## Block lifting, pairing and exact valuations -/

namespace PowerSumSieve

section
variable {p : ℕ} [hp : Fact p.Prime]

/-- On translating one block, its linear term vanishes to one extra
power of p because the preceding exponent is odd. -/
lemma stretch (h3 : 3 ≤ p) {k s z : ℕ} (hk : 2 ≤ k) (he : Even k)
    (hs : 1 ≤ s) (hz : p^s ∣ z) (m : ℕ) :
    (∑ i ∈ range (m*z), i^k) ≡ m * (∑ i ∈ range z, i^k)
      [MOD p^(padicValNat p k + s + 1)] := by
  have ho : Odd (k-1) := by
    rw [Nat.odd_iff]
    rw [Nat.even_iff] at he
    omega
  have hsum := odd_drop h3 ho ((dvd_pow_self _ (by omega)).trans hz)
  rw [blocks]
  conv_rhs => rw [← card_range m, ← smul_eq_mul, ← sum_const]
  apply mod_sum
  intro j _
  have h : (∑ i ∈ range z, (i+j*z)^k) ≡
      ∑ i ∈ range z, (i^k + k*(j*z)*i^(k-1)) [MOD p^(padicValNat p k + 2*s)] := by
    apply mod_sum
    intro i _
    apply Int.natCast_modEq_iff.mp
    push_cast
    apply taylor_one h3 (by omega) hs
    exact_mod_cast (dvd_mul_of_dvd_right hz j)
  rw [sum_add_distrib, ← mul_sum] at h
  apply (h.of_dvd (pow_dvd_pow p (by omega))).trans
  apply drop_zero
  rw [pow_succ, pow_add]
  exact mul_dvd_mul (mul_dvd_mul pow_padicValNat_dvd (dvd_mul_of_dvd_right hz _)) hsum

/-- For p copies of the block we get one further power. Here we need
the second moment over the copy numbers to vanish modulo p. -/
lemma lift_block (h5 : 5 ≤ p) {k s z : ℕ} (hk : 2 ≤ k) (he : Even k)
    (hs : 1 ≤ s) (hz : p^s ∣ z) :
    (∑ i ∈ range (p*z), i^k) ≡ p * (∑ i ∈ range z, i^k)
      [MOD p^(padicValNat p k + s + 2)] := by
  have ho : Odd (k-1) := by
    rw [Nat.odd_iff]
    rw [Nat.even_iff] at he
    omega
  have hprev := odd_drop (by omega : 3 ≤ p) ho ((dvd_pow_self _ (by omega)).trans hz)
  have hj : p ∣ ∑ i ∈ range p, i := by
    simpa using (odd_drop (by omega : 3 ≤ p) (by decide : Odd 1) dvd_rfl)
  have hj2 : p ∣ ∑ i ∈ range p, i^2 :=
    (basic_block (by decide : 1 ≤ 2)).mpr (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)
  have h : (∑ i ∈ range (p*z), i^k) ≡ ∑ j ∈ range p, ∑ i ∈ range z,
      (i^k + (k*z*i^(k-1))*j + (k.choose 2*z^2*i^(k-2))*j^2)
      [MOD p^(padicValNat p k + s + 2)] := by
    rw [blocks]
    apply mod_sum
    intro j _
    apply mod_sum
    intro i _
    have h1 : (i+j*z)^k ≡ i^k + k*(j*z)*i^(k-1) + k.choose 2*(j*z)^2*i^(k-2)
        [MOD p^(padicValNat p k + padicValNat p (k-1) + 2*s + 1)] := by
      apply Int.natCast_modEq_iff.mp
      push_cast
      apply taylor h5 hk hs
      exact_mod_cast (dvd_mul_of_dvd_right hz j)
    apply (h1.of_dvd (pow_dvd_pow p (by omega))).trans
    convert Nat.ModEq.refl _ using 1
    ring
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, sum_const, card_range, smul_eq_mul] at h
  apply h.trans
  apply Nat.ModEq.trans (drop_zero ?_)
  · apply drop_zero
    rw [show padicValNat p k + s + 2 = (padicValNat p k + s + 1)+1 by omega,
      pow_succ, pow_succ, pow_add]
    rw [← mul_sum (f := fun i : ℕ => i)]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (pow_padicValNat_dvd (p:=p) (n:=k)) hz) hprev) hj
  · have hc : p^padicValNat p k ∣ k.choose 2 := by
      rw [padicValNat_dvd_iff_le (Nat.choose_pos hk).ne', choose_val (by omega) hk]
      omega
    have hz2 : p^(s+1) ∣ z^2 := by
      apply dvd_trans _ (pow_dvd_pow_of_dvd hz 2)
      rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)
    rw [show padicValNat p k+s+2 = padicValNat p k+(s+1)+1 by omega, pow_succ, pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_left (mul_dvd_mul hc hz2) _) hj2

lemma weak_lift (h3 : 3 ≤ p) {k : ℕ} (hk : 2 ≤ k) (he : Even k) (r m : ℕ) :
    (∑ i ∈ range (m*p^(r+1)), i^k) ≡
      m * (p^r * (∑ i ∈ range p, i^k)) [MOD p^(r+1)] := by
  have base (r : ℕ) : (∑ i ∈ range (p^(r+1)), i^k) ≡
      p^r * (∑ i ∈ range p, i^k) [MOD p^(r+1)] := by
    induction r with
    | zero => simp; rfl
    | succ r ih =>
      have j := stretch h3 hk he (s:=r+1) (by omega) (dvd_refl _) p
      have l := ih.mul_left' p
      rw [← mul_assoc, ← pow_succ', ← pow_succ'] at l
      conv_lhs => rw [pow_succ' p (r+1)]
      exact (j.of_dvd (pow_dvd_pow _ (by omega))).trans l
  exact ((stretch h3 hk he (s:=r+1) (by omega) (dvd_refl _) m).of_dvd
    (pow_dvd_pow _ (by omega))).trans ((base r).mul_left m)

lemma strong_lift (h5 : 5 ≤ p) {k : ℕ} (hk : 2 ≤ k) (he : Even k) (r m : ℕ) :
    (∑ i ∈ range (m*p^(r+1)), i^k) ≡
      m * (p^r * (∑ i ∈ range p, i^k)) [MOD p^(padicValNat p k+r+2)] := by
  have base (r : ℕ) : (∑ i ∈ range (p^(r+1)), i^k) ≡
      p^r * (∑ i ∈ range p, i^k) [MOD p^(padicValNat p k+r+2)] := by
    induction r with
    | zero => simp; rfl
    | succ r ih =>
      have j := lift_block h5 hk he (s:=r+1) (by omega) (dvd_refl _)
      have l := ih.mul_left' p
      rw [← mul_assoc, ← pow_succ', ← pow_succ'] at l
      rw [pow_succ' p (r+1)]
      exact j.trans l
  exact ((stretch (by omega : 3 ≤ p) hk he (s:=r+1) (by omega) (dvd_refl _) m).of_dvd
    (pow_dvd_pow _ (by omega))).trans ((base r).mul_left m)

end

section
variable {p : ℕ} [hp : Fact p.Prime]

lemma transfer {x y r : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≡ y [MOD p^(r+1)])
    (hv : r ≤ padicValNat p y) :
    r ≤ padicValNat p x ∧ (r < padicValNat p x ↔ r < padicValNat p y) := by
  have a := h.dvd_iff (pow_dvd_pow p (by omega : r ≤ r+1))
  have b := h.dvd_iff dvd_rfl
  rw [padicValNat_dvd_iff_le hx, padicValNat_dvd_iff_le hy] at a b
  exact ⟨a.mpr hv,b⟩

lemma transfer_eq {x y r : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≡ y [MOD p^(r+1)])
    (hv : padicValNat p y = r) : padicValNat p x = r := by
  have := transfer hx hy h hv.ge
  omega

lemma mul_unit_val {m b : ℕ} (hm : ¬p ∣ m) (hb : b ≠ 0) :
    padicValNat p (m*b) = padicValNat p b := by
  have hn : m ≠ 0 := fun e => hm (e.symm ▸ dvd_zero p)
  rw [padicValNat.mul hn hb, padicValNat.eq_zero_of_not_dvd hm, zero_add]

lemma boundary {M k n y : ℕ} (hk : 1 ≤ k) (hn : n = y ∨ n+1 = y) (hd : M ∣ y^k) :
    (∑ i ∈ Icc 1 n, i^k) ≡ (∑ i ∈ range y, i^k) [MOD M] := by
  rw [icc_range _ hk]
  rcases hn with rfl | rfl
  · rw [sum_range_succ]
    exact drop_zero hd
  · rfl

lemma icc_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 < ∑ i ∈ Icc 1 n, i^k := by
  have h := single_le_sum (f:=fun i : ℕ => i^k) (fun i _ => Nat.zero_le _)
    (show 1 ∈ Icc 1 n from mem_Icc.mpr ⟨le_rfl,hn⟩)
  rw [one_pow] at h
  exact h

lemma val_dvd_iff {s x : ℕ} (hx : x ≠ 0) :
    s < padicValNat p x ↔ p^(s+1) ∣ x :=
  (padicValNat_dvd_iff_le hx).symm

lemma even_ex (h3 : 3 ≤ p) {k y r : ℕ} (hk : 2 ≤ k) (he : Even k)
    (hy : 2 ≤ y) (hr : padicValNat p y = r+1) (hex : p-1 ∣ k) :
    padicValNat p (∑ i ∈ range y, i^k) = r := by
  obtain ⟨m,hm,e⟩ := split_val (p:=p) (k:=y) (by omega)
  rw [hr, mul_comm] at e
  have mn : m ≠ 0 := fun g => hm (g.symm ▸ dvd_zero p)
  have hn := (sumPos k hp.out.two_le).ne'
  have nv : ¬p ∣ ∑ i ∈ range p, i^k := fun h => (basic_block (by omega : 1 ≤ k)).mp h hex
  apply transfer_eq (sumPos k hy).ne' (mul_ne_zero mn (mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hn))
    (by rw [e]; exact weak_lift h3 hk he r m)
  rw [mul_unit_val hm (by positivity), padicValNat.mul (by positivity) hn, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd nv, add_zero]

lemma even_reg (h3 : 3 ≤ p) {k y r : ℕ} (hk : 2 ≤ k) (he : Even k)
    (hy : 2 ≤ y) (hr : padicValNat p y = r+1) (hex : ¬p-1 ∣ k) :
    r+1 + padicValNat p k ≤ padicValNat p (∑ i ∈ range y, i^k) ∧
      (r+1 + padicValNat p k < padicValNat p (∑ i ∈ range y, i^k) ↔
        p^2 ∣ ∑ i ∈ range p, i^(k%(p-1))) := by
  have hpar := hp.out.eq_two_or_odd
  have h5 : 5 ≤ p := by
    have h2 := he.two_dvd
    by_contra! h
    have h' : p-1 = 2 := by omega
    exact hex (h' ▸ h2)
  obtain ⟨m,hm,e⟩ := split_val (p:=p) (k:=y) (by omega)
  rw [hr, mul_comm] at e
  have mn : m ≠ 0 := fun g => hm (g.symm ▸ dvd_zero p)
  have hn := (sumPos k hp.out.two_le).ne'
  have l := Nat.mod_lt k (by omega : 0 < p-1)
  have lo : 2 ≤ k%(p-1) := by
    have hne : k%(p-1) ≠ 0 := fun eq => hex (Nat.dvd_of_mod_eq_zero eq)
    have h := Nat.mod_add_div k (p-1)
    have he2 : 2 ∣ (p-1)*(k/(p-1)) := dvd_mul_of_dvd_left
      (hp.out.even_sub_one (by omega)).two_dvd _
    have he1 := he.two_dvd
    omega
  obtain ⟨hv,ht⟩ := regular_block h3 hk lo l (Nat.mod_modEq k (p-1)).symm
  rw [padicValNat_dvd_iff_le hn] at hv
  rw [padicValNat_dvd_iff_le hn] at ht
  have v : padicValNat p (m * (p^r * (∑ i ∈ range p, i^k))) =
      r + padicValNat p (∑ i ∈ range p, i^k) := by
    rw [mul_unit_val hm (by positivity), padicValNat.mul (by positivity) hn, padicValNat.prime_pow]
  have g := transfer (p:=p) (r:=r+1+padicValNat p k) (sumPos k hy).ne'
    (mul_ne_zero mn (mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) hn))
    (by rw [e,show r+1+padicValNat p k+1 = padicValNat p k+r+2 by omega]
        exact strong_lift h5 hk he r m)
    (by rw [v];omega)
  rw [v] at g
  exact ⟨g.1, g.2.trans (Iff.trans (by omega : r+1+padicValNat p k <
      r+padicValNat p (∑ i ∈ range p, i^k) ↔ padicValNat p k+2 ≤
      padicValNat p (∑ i ∈ range p, i^k)) ht)⟩

lemma end_tc (h3 : 3 ≤ p) {k y r : ℕ} (hk : 2 ≤ k)
    (hr : padicValNat p y = r+1) :
    p^(padicValNat p k + 2*(r+1)) ∣ y^k := by
  have h := step_bound h3 hk le_rfl (by omega : 1 ≤ r+1)
  rw [Nat.choose_self, one_mul, ← hr] at h
  rw [← hr]
  exact h.trans (pow_dvd_pow_of_dvd pow_padicValNat_dvd _)

lemma end_tc2 (h5 : 5 ≤ p) {k y r : ℕ} (hk : 3 ≤ k)
    (hr : padicValNat p y = r+1) :
    p^(padicValNat p k + padicValNat p (k-1) + 2*(r+1)+1) ∣ y^k := by
  have h := coeff_bound h5 hk le_rfl (by omega : 1 ≤ r+1)
  rw [Nat.choose_self, one_mul, ← hr] at h
  rw [← hr]
  exact h.trans (pow_dvd_pow_of_dvd pow_padicValNat_dvd _)

end

section
variable {p : ℕ} [hp : Fact p.Prime]

lemma reflected {k : ℕ} (hk : 0 < k) (y : ℕ) :
    (∑ i ∈ range y, ((y:ℤ)-i)^k) = (∑ i ∈ range y, (i:ℤ)^k) + y^k := by
  have e : (∑ i ∈ range (y+1), ((y:ℤ)-i)^k) = ∑ i ∈ range (y+1), (i:ℤ)^k := by
    refine Eq.trans ?_ (sum_range_reflect (fun i : ℕ => (i:ℤ)^k) (y+1))
    apply sum_congr rfl
    intro i hi
    simp only [Nat.add_sub_cancel, Nat.cast_sub (by rw [mem_range] at hi;omega : i ≤ y)]
  rw [sum_range_succ, sub_self, zero_pow hk.ne', add_zero, sum_range_succ _ y] at e
  exact e

/-- Pair i with y-i. When the preceding even index is nonzero modulo
p-1 we must retain its p-adic order as well as the order of k. -/
lemma odd_pair (h3 : 3 ≤ p) {k y r n w : ℕ} (hk : 3 ≤ k) (ho : Odd k)
    (hr : padicValNat p y = r+1) (hn : n = y ∨ n+1 = y)
    (hw : w = 0 ∨ (5 ≤ p ∧ w = padicValNat p (k-1)+1)) :
    2*(∑ i ∈ Icc 1 n, i^k) ≡ k*y*(∑ i ∈ range y, i^(k-1))
      [MOD p^(padicValNat p k + 2*(r+1) + w)] := by
  let M := padicValNat p k + 2*(r+1) + w
  have hy : p^(r+1) ∣ y := by rw [← hr]; exact pow_padicValNat_dvd
  have hy' : (p:ℤ)^(r+1) ∣ (y:ℤ) := by exact_mod_cast hy
  have hc : p^padicValNat p k ∣ k.choose 2 := by
    rw [padicValNat_dvd_iff_le (Nat.choose_pos (by omega : 2 ≤ k)).ne', choose_val h3 (by omega)]
    omega
  have hlast : p^M ∣ y^k := by
    rcases hw with rfl|⟨h5,rfl⟩
    · exact end_tc h3 (by omega) hr
    · dsimp [M]
      rw [show padicValNat p k + 2*(r+1) + (padicValNat p (k-1)+1) =
        padicValNat p k + padicValNat p (k-1) + 2*(r+1)+1 by omega]
      exact end_tc2 h5 hk hr
  have hodd : Odd (k-2) := by rw [Nat.odd_iff] at *;omega
  have heven : Even (k-1) := by rw [Nat.even_iff]; have := Nat.odd_iff.mp ho;omega
  have hzero : p^M ∣ k.choose 2 * y^2 * (∑ i ∈ range y, i^(k-2)) := by
    have hv : p^(padicValNat p k + padicValNat p (k-1)) ∣ k.choose 2 := by
      rw [← choose_val h3 (by omega)]
      exact pow_padicValNat_dvd
    have hd := mul_dvd_mul (mul_dvd_mul hv (pow_dvd_pow_of_dvd hy 2))
      (odd_drop h3 hodd ((dvd_pow_self _ (by omega)).trans hy))
    rw [← pow_mul, ← pow_add, ← pow_succ] at hd
    exact (pow_dvd_pow p (by dsimp [M];omega)).trans hd
  have hj (i : ℕ) : ((y:ℤ)-i)^k ≡
      -((i:ℤ)^k) + (k:ℤ)*y*(i:ℤ)^(k-1) + (-(k.choose 2 : ℤ)*y^2)*(i:ℤ)^(k-2)
        [ZMOD (p:ℤ)^M] := by
    rw [sub_eq_neg_add]
    have eg : (-(k.choose 2 : ℤ)*y^2)*(i:ℤ)^(k-2) =
        (k.choose 2 : ℤ)*y^2*(-(i:ℤ))^(k-2) := by rw [hodd.neg_pow];ring
    rw [eg, ← heven.neg_pow (i:ℤ), ← ho.neg_pow (i:ℤ)]
    rcases hw with h|⟨h5,h⟩
    · dsimp [M]
      rw [h, add_zero]
      apply (taylor_one h3 (by omega : 1 ≤ k) (by omega : 1 ≤ r+1) _ _ hy').trans
      symm
      apply Int.add_modEq_left_iff.mpr
      rw [pow_add, show 2*(r+1) = (r+1)*2 by omega, pow_mul]
      have hc' : (p:ℤ)^padicValNat p k ∣ (k.choose 2 : ℤ) := by exact_mod_cast hc
      exact dvd_mul_of_dvd_left (mul_dvd_mul hc' (pow_dvd_pow_of_dvd hy' 2)) _
    · rw [show M = padicValNat p k + padicValNat p (k-1) + 2*(r+1)+1 by dsimp [M];omega]
      exact taylor h5 (by omega) (by omega) _ _ hy'
  have hsum := imod_sum (s:=range y) (fun i _ => hj i)
  simp only [reflected (by omega : 0 < k), sum_add_distrib, sum_neg_distrib, ← mul_sum] at hsum
  have hq : (p:ℤ)^M ∣ ((k.choose 2:ℤ) * (y:ℤ)^2 * (∑ i ∈ range y, (i:ℤ)^(k-2))) := by
    exact_mod_cast hzero
  have hd : (p:ℤ)^M ∣ (y:ℤ)^k := by exact_mod_cast hlast
  apply ((boundary (by omega : 1 ≤ k) hn hlast).mul_left 2).trans
  apply Int.natCast_modEq_iff.mp
  push_cast
  rw [Int.modEq_iff_dvd]
  convert (dvd_add (dvd_add (Int.modEq_iff_dvd.mp hsum) hq) hd) using 1
  all_goals try rfl
  all_goals try ring

end

section
variable {p : ℕ} [hp : Fact p.Prime]

lemma even_full (h3 : 3 ≤ p) {k y r n : ℕ} (hk : 2 ≤ k) (he : Even k)
    (hn : 2 ≤ n) (hy : n = y ∨ n+1 = y) (hr : padicValNat p y = r+1) :
    let v := padicValNat p (∑ i ∈ Icc 1 n, i^k)
    (p-1 ∣ k → v = r) ∧
    (¬p-1 ∣ k → r+1+padicValNat p k ≤ v ∧
      (r+1+padicValNat p k < v ↔ p^2 ∣ ∑ i ∈ range p, i^(k%(p-1)))) := by
  intro v
  have hz : 2 ≤ y := by omega
  have g := boundary (by omega : 1 ≤ k) hy (end_tc h3 hk hr)
  have hx := (icc_pos k (by omega : 1 ≤ n)).ne'
  have hx' := (sumPos k hz).ne'
  constructor
  · intro h
    exact transfer_eq hx hx' (g.of_dvd (pow_dvd_pow _ (by omega))) (even_ex h3 hk he hz hr h)
  · intro h
    have b := even_reg h3 hk he hz hr h
    have j := transfer hx hx' (g.of_dvd (pow_dvd_pow _ (by omega))) b.1
    exact ⟨j.1,j.2.trans b.2⟩

lemma val_one (h3 : 3 ≤ p) {n y r : ℕ} (hn : 2 ≤ n)
    (hy : n = y ∨ n+1 = y) (hr : padicValNat p y = r+1) :
    padicValNat p (∑ i ∈ Icc 1 n, i^1) = r+1 := by
  have fg : (∑ i ∈ Icc 1 n, i^1)*2 = (n+1)*n := by
    rw [icc_range _ (by decide : 1 ≤ 1)]
    simp only [pow_one, sum_range_id_mul_two, Nat.add_sub_cancel]
  have hpr : p ∣ y := dvd_of_one_le_padicValNat (by omega)
  have h : ¬p ∣ 2 := fun hh => by have := Nat.le_of_dvd (by decide : 0 < 2) hh;omega
  rw [← mul_unit_val h (icc_pos _ (by omega : 1 ≤ n)).ne', mul_comm, fg,
    padicValNat.mul (by omega) (by omega)]
  have d : p ∣ n → p ∣ n+1 → False := by
    intro h1 h2
    have := Nat.dvd_sub h2 h1
    rw [show n+1-n = 1 by omega] at this
    exact hp.out.not_dvd_one this
  rcases hy with rfl|rfl
  · rw [padicValNat.eq_zero_of_not_dvd (d hpr), zero_add, hr]
  · rw [padicValNat.eq_zero_of_not_dvd (fun h => d h hpr), add_zero, hr]

lemma odd_full (h3 : 3 ≤ p) {k y r n : ℕ} (hk : 3 ≤ k) (ho : Odd k)
    (hn : 2 ≤ n) (hy : n = y ∨ n+1 = y) (hr : padicValNat p y = r+1) :
    let v := padicValNat p (∑ i ∈ Icc 1 n, i^k)
    let b := padicValNat p k + 2*r + 1
    (p-1 ∣ k-1 → v = b) ∧
    (¬p-1 ∣ k-1 → b+1+padicValNat p (k-1) ≤ v ∧
      (b+1+padicValNat p (k-1) < v ↔ p^2 ∣ ∑ i ∈ range p, i^((k-1)%(p-1)))) := by
  intro v b
  have hz : 2 ≤ y := by omega
  have he : Even (k-1) := by rw [Nat.even_iff];have := Nat.odd_iff.mp ho;omega
  have h2 : ¬p ∣ 2 := fun hh => by have := Nat.le_of_dvd (by decide : 0 < 2) hh;omega
  have hx := (icc_pos k (by omega : 1 ≤ n)).ne'
  have hx' := (sumPos (k-1) hz).ne'
  have hu : padicValNat p (2*(∑ i ∈ Icc 1 n, i^k)) = v := mul_unit_val h2 hx
  have hw : padicValNat p (k*y*(∑ i ∈ range y, i^(k-1))) =
      padicValNat p k + (r+1) + padicValNat p (∑ i ∈ range y, i^(k-1)) := by
    rw [padicValNat.mul (by positivity) hx', padicValNat.mul (by omega) (by omega), hr]
  constructor
  · intro h
    have g := odd_pair h3 hk ho hr hy (w:=0) (.inl rfl)
    have q := even_ex h3 (by omega : 2 ≤ k-1) he hz hr h
    rw [show padicValNat p k+2*(r+1)+0 = b+1 by dsimp [b];omega] at g
    rw [← hu]
    apply transfer_eq (mul_ne_zero (by decide) hx) (mul_ne_zero (by positivity) hx') g
    rw [hw,q]
    dsimp [b];omega
  · intro h
    have hp2 := hp.out.eq_two_or_odd
    have h5 : 5 ≤ p := by
      by_contra! hn5
      apply h
      rw [show p-1 = 2 by omega]
      exact he.two_dvd
    have g := odd_pair h3 hk ho hr hy (w:=padicValNat p (k-1)+1) (.inr ⟨h5,rfl⟩)
    have q := even_reg h3 (by omega : 2 ≤ k-1) he hz hr h
    rw [show padicValNat p k + 2*(r+1) + (padicValNat p (k-1)+1) =
      b+1+padicValNat p (k-1)+1 by dsimp [b];omega] at g
    have j := transfer (mul_ne_zero (by decide : (2:ℕ) ≠ 0) hx)
      (mul_ne_zero (by positivity) hx') g (by rw [hw]; dsimp [b];omega)
    rw [hu,hw] at j
    rw [← q.2]
    dsimp [b] at *
    omega

end

end PowerSumSieve

/-! ## Local inequalities and their products -/

namespace PowerSumSieve

section
variable {p : ℕ} [hp : Fact p.Prime]

/-- At an odd prime, the order of T is that of exactly one endpoint. -/
lemma endpoint (h3 : 3 ≤ p) {T n : ℕ} (hn : 2 ≤ n) (ht : T*2 = n*(n+1))
    (hd : p ∣ T) :
    ∃ y r : ℕ, (n = y ∨ n+1 = y) ∧ padicValNat p y = r+1 ∧ padicValNat p T = r+1 := by
  have nt : T ≠ 0 := by intro e; rw [e,zero_mul] at ht; nlinarith
  have h0 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h;omega
  have hw := congrArg (padicValNat p) ht
  rw [padicValNat.mul nt (by decide), padicValNat.eq_zero_of_not_dvd h0, add_zero,
    padicValNat.mul (by omega) (by omega)] at hw
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero
    (show padicValNat p T ≠ 0 by have := one_le_padicValNat_of_dvd nt hd;omega)
  by_cases h : p ∣ n
  · have hn' : ¬p ∣ n+1 := by
      intro g
      have q := Nat.dvd_sub g h
      rw [show n+1-n = 1 by omega] at q
      exact hp.out.not_dvd_one q
    rw [padicValNat.eq_zero_of_not_dvd hn'] at hw
    exact ⟨n,r,Or.inl rfl,by omega,hr⟩
  · rw [padicValNat.eq_zero_of_not_dvd h] at hw
    exact ⟨n+1,r,Or.inr rfl,by omega,hr⟩

lemma input_order (h3 : 3 ≤ p) {k y r n : ℕ} (hk : 1 ≤ k)
    (hn : 2 ≤ n) (hy : n = y ∨ n+1 = y) (hr : padicValNat p y = r+1) :
    let v := padicValNat p (∑ i ∈ Icc 1 n, i^k)
    (p-1 ∣ k → v = r) ∧ (¬p-1 ∣ k → r+1+padicValNat p k ≤ v) := by
  intro v
  rcases Nat.even_or_odd k with he|ho
  · have hk' : 2 ≤ k := by have := Nat.even_iff.mp he;omega
    have h := even_full h3 hk' he hn hy hr
    exact ⟨h.1,fun hh => (h.2 hh).1⟩
  refine ⟨fun h => (not_even_dvd h3 ho h).elim,fun _ => ?_⟩
  by_cases hk1 : k = 1
  · subst k
    dsimp [v]
    rw [val_one h3 hn hy hr, padicValNat.eq_zero_of_not_dvd hp.out.not_dvd_one]
  · have hk' : 3 ≤ k := by have := Nat.odd_iff.mp ho;omega
    have h := odd_full h3 hk' ho hn hy hr
    dsimp [v]
    by_cases g : p-1 ∣ k-1
    · rw [h.1 g];omega
    · have := (h.2 g).1;omega

lemma prime_pow_four (h3 : 3 ≤ p) : padicValNat p 4 = 0 := by
  have h0 : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h;omega
  rw [show (4:ℕ) = 2^2 by decide,padicValNat.pow,padicValNat.eq_zero_of_not_dvd h0,mul_zero]

/-- If the output index is odd, compare the valuations at one prime.
An even input of index divisible by p-1 can lose one factor. This
forces a repeated prime in T, which recovers half the exponent. -/
lemma odd_local (h3 : 3 ≤ p) {a b c n T : ℕ} (ha : 0 < a) (hb : 4 ≤ b)
    (hc : 3 ≤ c) (ho : Odd c) (hn : 2 ≤ n) (ht : T*2 = n*(n+1)) (hd : p ∣ T)
    (reg : ¬p-1 ∣ c-1 → ¬p^2 ∣ ∑ i ∈ range p, i^((c-1)%(p-1)))
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^c) :
    let s := padicValNat p T
    let v := padicValNat p (c*(c-1))
    (b-4)*s ≤ 2*v ∧
    (Odd a → (b-2)*s ≤ v) ∧
    (c = a*b+1 → (b = 4 → s ≤ 2*padicValNat p c) ∧ (5 ≤ b → s ≤ padicValNat p (b*c))) := by
  obtain ⟨y,r,hy,hr,ht'⟩ := endpoint h3 hn ht hd
  have hA := input_order h3 ha hn hy hr
  have hC := odd_full h3 hc ho hn hy hr
  have eq := congrArg (padicValNat p) h
  rw [padicValNat.pow] at eq
  let A := padicValNat p (∑ i ∈ Icc 1 n, i^a)
  have bounds : 1 ≤ b*A ∧ b*A ≤ 2*(r+1)+padicValNat p c+padicValNat p (c-1) := by
    dsimp [A]
    rw [eq]
    by_cases g : p-1 ∣ c-1
    · rw [hC.1 g];omega
    · obtain ⟨lb,ub⟩ := hC.2 g
      have := mt ub.mp (reg g)
      omega
  dsimp only
  rw [ht',padicValNat.mul (by omega : c ≠ 0) (by omega : c-1 ≠ 0), Nat.sub_mul,
    Nat.sub_mul]
  by_cases g : p-1 ∣ a
  · have e : A = r := hA.1 g
    rw [e] at bounds
    have rp : 1 ≤ r := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at bounds;omega)
    refine ⟨?_,fun ho => (not_even_dvd h3 ho g).elim,?_⟩
    · have := Nat.le_mul_of_pos_right b rp
      rw [mul_add b, mul_one]
      omega
    · intro h1
      have dvd : p-1 ∣ c-1 := by rw [h1, Nat.add_sub_cancel];exact dvd_mul_of_dvd_left g b
      rw [hA.1 g, hC.1 dvd] at eq
      constructor
      · intro hb4
        rw [hb4] at eq;omega
      · intro hb5
        rw [padicValNat.mul (by omega) (by omega)]
        have := Nat.mul_le_mul_right r hb5
        omega
  · have low : r+1+padicValNat p a ≤ A := hA.2 g
    have q := Nat.mul_le_mul_left b low
    rw [mul_add b (r+1)] at q
    have f : b*(r+1) ≤ 2*(r+1)+padicValNat p c+padicValNat p (c-1) := by omega
    refine ⟨by omega,fun _ => by omega,?_⟩
    intro h1
    have hv : padicValNat p (c-1) = padicValNat p a + padicValNat p b := by
      rw [h1, Nat.add_sub_cancel, padicValNat.mul ha.ne' (by omega)]
    rw [hv] at bounds
    have := Nat.le_mul_of_pos_left (padicValNat p a) (by omega : 0 < b)
    constructor
    · rintro rfl
      rw [prime_pow_four h3] at bounds
      omega
    · intro _
      rw [padicValNat.mul (by omega) (by omega)]
      have := Nat.mul_le_mul_right (r+1) hb
      omega

lemma even_local (h3 : 3 ≤ p) {a b c e n T : ℕ} (ha : 0 < a) (hb : 4 ≤ b)
    (hc : 2 ≤ c) (he : Even c) (hgap : c = a*b+e)
    (hn : 2 ≤ n) (ht : T*2 = n*(n+1)) (hd : p ∣ T)
    (reg : ¬p-1 ∣ c → ¬p^2 ∣ ∑ i ∈ range p, i^(c%(p-1)))
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^c) :
    (p-1 ∣ c → padicValNat p T = 1 ∧ p-1 ∣ a ∧ p-1 ∣ e) ∧
    (¬p-1 ∣ c → b-2 ≤ padicValNat p c ∧ (b-2)*padicValNat p T ≤ 2*padicValNat p c) := by
  obtain ⟨y,r,hy,hr,ht'⟩ := endpoint h3 hn ht hd
  have hA := input_order h3 ha hn hy hr
  have hC := even_full h3 hc he hn hy hr
  have eq := congrArg (padicValNat p) h
  rw [padicValNat.pow] at eq
  rw [ht']
  constructor
  · intro hex
    rw [hC.1 hex] at eq
    have g : p-1 ∣ a := by
      by_contra hh
      have v := hA.2 hh
      have := Nat.le_mul_of_pos_left (padicValNat p (∑ i ∈ Icc 1 n, i^a)) (by omega : 0 < b)
      omega
    rw [hA.1 g] at eq
    have := Nat.mul_le_mul_right r hb
    refine ⟨by omega,g,?_⟩
    rw [hgap] at hex
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left g b)).mp hex
  · intro g
    obtain ⟨l,u⟩ := hC.2 g
    have v := mt u.mp (reg g)
    rw [Nat.sub_mul]
    by_cases ga : p-1 ∣ a
    · rw [hA.1 ga] at eq
      have rp : 1 ≤ r := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at eq;omega)
      have gg : b+r ≤ b*r+1 := by nlinarith
      rw [mul_add b, mul_one]
      omega
    · have q := Nat.mul_le_mul_left b (hA.2 ga)
      rw [mul_add b (r+1), mul_add b r, mul_one] at q
      rw [mul_add b, mul_one]
      have := Nat.mul_le_mul_right r hb
      omega

end

lemma by_orders {T X k : ℕ} (ht : 0 < T) (ho : Odd T) (hx : 0 < X)
    (h : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ T → k*padicValNat p T ≤ padicValNat p X) :
    T^k ∣ X := by
  apply (Nat.factorization_le_iff_dvd (by positivity) hx.ne').mp
  intro p
  by_cases hp : p.Prime
  · let _ : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,padicValNat.pow]
    by_cases hd : p ∣ T
    · have h3 : 3 ≤ p := by
        have := hp.two_le
        have := Nat.odd_iff.mp ho
        by_contra! g
        have : p = 2 := by omega
        subst p;omega
      exact h p hp h3 hd
    · rw [padicValNat.eq_zero_of_not_dvd hd,mul_zero]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

lemma fermat_sub {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) {j : ℕ} (hj : p-1 ∣ j) :
    p ∣ 2^j-1 := by
  have hn : ¬p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h;omega
  obtain ⟨l,rfl⟩ := hj
  apply (Nat.modEq_iff_dvd' (show 1 ≤ 2^((p-1)*l) from Nat.one_le_pow _ _ (by decide))).mp
  rw [pow_mul]
  simpa using ((Nat.ModEq.pow_card_sub_one_eq_one hp
    (hp.coprime_iff_not_dvd.mpr hn).symm).pow l).symm

/-- Keep every usable prime power, even if some other factors of T
satisfy the exceptional congruence. -/
lemma by_divisor {T D X k : ℕ} (ht : 0 < T) (ho : Odd T) (hD : D ∣ T) (hx : 0 < X)
    (h : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ D → k*padicValNat p T ≤ padicValNat p X) :
    D^k ∣ X := by
  have dp := Nat.pos_of_dvd_of_pos hD ht
  have odd : Odd D := by
    apply Nat.not_even_iff_odd.mp
    intro g
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (g.two_dvd.trans hD))
  apply by_orders dp odd hx
  intro p hp h3 hd
  let _ : Fact p.Prime := ⟨hp⟩
  have v : padicValNat p D ≤ padicValNat p T :=
    (padicValNat_dvd_iff_le ht.ne').mp (pow_padicValNat_dvd.trans hD)
  exact (Nat.mul_le_mul_left _ v).trans (h p hp h3 hd)

/-- The odd-index sieve, after multiplication over all odd prime powers
in a divisor D of T. There is no regularity requirement on the input index a. -/
lemma odd_global {a b c n T D : ℕ} (ha : 0 < a) (hb : 4 ≤ b)
    (hc : 3 ≤ c) (ho : Odd c) (hn : 2 ≤ n) (ht : T*2 = n*(n+1)) (hodd : Odd T) (hD : D ∣ T)
    (reg : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ D → ¬p-1 ∣ c-1 →
       ¬p^2 ∣ ∑ i ∈ range p, i^((c-1)%(p-1)))
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^c) :
    D^(b-4) ∣ (c*(c-1))^2 ∧ (Odd a → D^(b-2) ∣ c*(c-1)) ∧
      (c = a*b+1 → (b = 4 → D ∣ c^2) ∧ (5 ≤ b → D ∣ b*c)) := by
  have pos : 0 < T := by nlinarith
  have hc1 : 0 < c-1 := by omega
  refine ⟨by_divisor pos hodd hD (by positivity) ?_, fun g => by_divisor pos hodd hD (by positivity) ?_,
    fun e => ⟨fun h4 => ?_, fun h5 => ?_⟩⟩
  · intro p hp h3 hd
    let _ : Fact p.Prime := ⟨hp⟩
    rw [padicValNat.pow]
    exact (odd_local h3 ha hb hc ho hn ht (hd.trans hD) (reg p hp h3 hd) h).1
  · intro p hp h3 hd
    let _ : Fact p.Prime := ⟨hp⟩
    exact (odd_local h3 ha hb hc ho hn ht (hd.trans hD) (reg p hp h3 hd) h).2.1 g
  · rw [← pow_one D]
    apply by_divisor pos hodd hD (by positivity)
    intro p hp h3 hd
    let _ : Fact p.Prime := ⟨hp⟩
    rw [one_mul, padicValNat.pow]
    exact ((odd_local h3 ha hb hc ho hn ht (hd.trans hD) (reg p hp h3 hd) h).2.2 e).1 h4
  · rw [← pow_one D]
    apply by_divisor pos hodd hD (by positivity)
    intro p hp h3 hd
    let _ : Fact p.Prime := ⟨hp⟩
    rw [one_mul]
    exact ((odd_local h3 ha hb hc ho hn ht (hd.trans hD) (reg p hp h3 hd) h).2.2 e).2 h5

lemma even_global {a b c e n T D : ℕ} (ha : 0 < a) (hb : 4 ≤ b)
    (hc : 2 ≤ c) (he : Even c) (hgap : c = a*b+e) (ep : 0 < e)
    (hn : 2 ≤ n) (ht : T*2 = n*(n+1)) (hodd : Odd T) (hD : D ∣ T)
    (reg : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ D → ¬p-1 ∣ c →
       ¬p^2 ∣ ∑ i ∈ range p, i^(c%(p-1)))
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^c) :
    D^(b-2) ∣ (2^e-1)^(b-2)*c^2 ∧
    ((∀ p : ℕ, p.Prime → p ∣ D → padicValNat p T = 1 ∧ p-1 ∣ a ∧ p-1 ∣ e) ∨
      5^(b-2) ≤ c) := by
  have pos : 0 < T := by nlinarith
  have u : 0 < 2^e-1 := by have := Nat.one_lt_two_pow ep.ne';omega
  constructor
  · apply by_divisor pos hodd hD (by positivity)
    intro p hp h3 hd
    let _ : Fact p.Prime := ⟨hp⟩
    have q := even_local h3 ha hb hc he hgap hn ht (hd.trans hD) (reg p hp h3 hd) h
    rw [padicValNat.mul (by positivity) (by positivity),padicValNat.pow,padicValNat.pow]
    by_cases g : p-1 ∣ c
    · obtain ⟨h1,_,h2⟩ := q.1 g
      rw [h1, mul_one]
      exact (Nat.le_mul_of_pos_right _ (one_le_padicValNat_of_dvd u.ne'
        (fermat_sub hp h3 h2))).trans (Nat.le_add_right _ _)
    · exact (q.2 g).2.trans (Nat.le_add_left _ _)
  · by_cases hbig : 5^(b-2) ≤ c
    · exact Or.inr hbig
    left
    intro p hp hd
    let _ : Fact p.Prime := ⟨hp⟩
    have h3 : 3 ≤ p := by
      have := hp.two_le
      have := Nat.odd_iff.mp hodd
      have := hd.trans hD
      by_contra! g
      have : p = 2 := by omega
      subst p;omega
    have q := even_local h3 ha hb hc he hgap hn ht (hd.trans hD) (reg p hp h3 hd) h
    apply q.1
    by_contra g
    have h5 : 5 ≤ p := by
      have := hp.eq_two_or_odd
      have := he.two_dvd
      by_contra! hp5
      apply g
      rwa [show p-1 = 2 by omega]
    have hd' := (padicValNat_dvd_iff_le (by omega : c ≠ 0)).mpr (q.2 g).1
    exact hbig ((Nat.pow_le_pow_left h5 _).trans (Nat.le_of_dvd (by omega) hd'))

end PowerSumSieve

/-! ## Elementary cases from the merged reductions and proofs -/

namespace EarlierCases

-- Credit: @wispiANt
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fe31dc109ccb4e794182752b8536711444d437d9/reductions/mo-144208.R1.H4.R1.lean (via LTS Wiki)
lemma dvd_of_eq (a b c : ℤ) (h : a ∣ b) (e : b = c) : a ∣ c := e ▸ h

lemma icc_eq_P (c n : ℕ) (hc : 0 < c) :
    ((∑ k ∈ Icc 1 n, k ^ c : ℕ) : ℤ) = (∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ c) := by
  induction n with
  | zero => simp [hc.ne']
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih,
      Finset.sum_range_succ _ (n + 1)]
    push_cast; ring

lemma shift_dvd (y x : ℤ) (c : ℕ) : y ∣ (x + y) ^ c - x ^ c := by
  simpa using sub_dvd_pow_sub_pow (x + y) x c

lemma P_double (j c : ℕ) : (∑ k ∈ Finset.range (2 ^ (j + 1 + 1)), (k : ℤ) ^ c) =
    (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) + ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1)) ^ c := by
  rw [show 2 ^ (j + 1 + 1) = 2 ^ (j + 1) + 2 ^ (j + 1) by ring, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  push_cast; ring

lemma E_dvd (j c : ℕ) : (2 : ℤ) ^ j ∣ (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [P_double]
    have h1 : (2 : ℤ) ^ (j + 1) ∣
        ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1)) ^ c - (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro x _
      exact shift_dvd _ _ _
    have h2 : (2 : ℤ) ^ (j + 1) ∣ 2 * (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
      rw [pow_succ']; exact mul_dvd_mul_left 2 ih
    have := dvd_add h2 h1
    exact dvd_of_eq _ _ _ this (by ring)

lemma block (j c m : ℕ) :
    (2 : ℤ) ^ (2 * j + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1) * m), (k : ℤ) ^ c) - m * (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (∑ k ∈ Finset.range (2 ^ (j + 1) * (m + 1)), (k : ℤ) ^ c) = (∑ k ∈ Finset.range (2 ^ (j + 1) * m), (k : ℤ) ^ c) +
        ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1) * m) ^ c := by
      rw [show 2 ^ (j + 1) * (m + 1) = 2 ^ (j + 1) * m + 2 ^ (j + 1) by ring,
        Finset.sum_range_add]
      congr 1; apply Finset.sum_congr rfl; intro x _; push_cast; ring
    have hb : (2 : ℤ) ^ (2 * j + 1) ∣
        ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1) * m) ^ c - (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
      have hE := E_dvd j (c - 1)
      have e : ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1) * m) ^ c - (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c)
          = ∑ x ∈ range (2 ^ (j + 1)), (((x : ℤ) + 2 ^ (j + 1) * m) ^ c
              - (x : ℤ) ^ (c - 1) * (2 ^ (j + 1) * m) * c - (x : ℤ) ^ c)
            + (2 ^ (j + 1) * m * c) * (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ (c - 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [e]
      apply dvd_add
      · apply Finset.dvd_sum
        intro x _
        have hs := sq_dvd_add_pow_sub_sub ((2 : ℤ) ^ (j + 1) * m) (x : ℤ) c
        have h4 : (2 : ℤ) ^ (2 * j + 1) ∣ ((2 : ℤ) ^ (j + 1) * m) ^ 2 :=
          ⟨2 * m ^ 2, by ring⟩
        exact h4.trans hs
      · obtain ⟨r, hr⟩ := hE
        exact ⟨m * c * r, by rw [hr]; ring⟩
    have := dvd_add ih hb
    exact dvd_of_eq _ _ _ this (by rw [hsplit]; push_cast; ring)

lemma Ev (j c : ℕ) (hc : Even c) (hc0 : c ≠ 0) :
    (2 : ℤ) ^ (j + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) - 2 ^ j := by
  induction j with
  | zero => simp [Finset.sum_range_succ, hc0]
  | succ j ih =>
    rw [P_double]
    have h1 : (2 : ℤ) ^ (j + 1 + 1) ∣
        ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1)) ^ c - (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro x _
      have hs := sq_dvd_add_pow_sub_sub ((2 : ℤ) ^ (j + 1)) (x : ℤ) c
      obtain ⟨d, hd⟩ := hc
      have hcd : (c : ℤ) = 2 * d := by rw [hd]; push_cast; ring
      have h3 : (2 : ℤ) ^ (j + 1 + 1) ∣ (x : ℤ) ^ (c - 1) * 2 ^ (j + 1) * c :=
        ⟨(x : ℤ) ^ (c - 1) * d, by rw [hcd]; ring⟩
      have h4 : (2 : ℤ) ^ (j + 1 + 1) ∣ ((2 : ℤ) ^ (j + 1)) ^ 2 := ⟨2 ^ j, by ring⟩
      have := dvd_add (h4.trans hs) h3
      convert this using 1; ring
    have h2 : (2 : ℤ) ^ (j + 1 + 1) ∣ 2 * ((∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) - 2 ^ j) := by
      rw [pow_succ']; exact mul_dvd_mul_left 2 ih
    exact dvd_of_eq _ _ _ (dvd_add h2 h1) (by ring)

lemma reflect_sum (q c : ℕ) :
    ∑ k ∈ range (q + 1), ((q : ℤ) - k) ^ c = ∑ k ∈ range (q + 1), (k : ℤ) ^ c := by
  have h := Finset.sum_range_reflect (fun k : ℕ => (k : ℤ) ^ c) (q + 1)
  rw [← h]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have e : q + 1 - 1 - k = q - k := by omega
  simp only [e]
  rw [Nat.cast_sub (by omega)]

lemma pair (q c : ℕ) (hc : Odd c) : (q : ℤ) ^ 2 ∣ 2 * ∑ k ∈ range (q + 1), (k : ℤ) ^ c
    - c * q * ∑ k ∈ range (q + 1), (k : ℤ) ^ (c - 1) := by
  have e : 2 * ∑ k ∈ range (q + 1), (k : ℤ) ^ c - c * q * ∑ k ∈ range (q + 1), (k : ℤ) ^ (c - 1)
      = ∑ k ∈ range (q + 1), (((q : ℤ) - k) ^ c + (k : ℤ) ^ c - c * q * (k : ℤ) ^ (c - 1)) := by
    rw [two_mul]
    nth_rewrite 1 [← reflect_sum q c]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [e]
  apply Finset.dvd_sum
  intro k _
  have hs := sq_dvd_add_pow_sub_sub (q : ℤ) (-(k : ℤ)) c
  have e1 : (-(k : ℤ)) ^ c = -(k : ℤ) ^ c := hc.neg_pow _
  have e2 : (-(k : ℤ)) ^ (c - 1) = (k : ℤ) ^ (c - 1) := (Nat.Odd.sub_odd hc odd_one).neg_pow _
  rw [e1, e2] at hs
  convert hs using 1; ring

lemma Od (j c : ℕ) (hc : Odd c) (hc3 : 3 ≤ c) :
    (2 : ℤ) ^ (2 * j + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) - c * 2 ^ (2 * j) := by
  have hp := pair (2 ^ (j + 1)) c hc
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hp
  rw [show ∑ k ∈ range (2 ^ (j + 1)), (k : ℤ) ^ c = (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) from rfl,
    show ∑ k ∈ range (2 ^ (j + 1)), (k : ℤ) ^ (c - 1) = (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ (c - 1)) from rfl] at hp
  push_cast at hp
  have h1 := Ev j (c - 1) (Nat.Odd.sub_odd hc odd_one) (by omega)
  obtain ⟨d, rfl⟩ := hc
  simp only [Nat.add_sub_cancel] at hp h1
  set A := (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ (2 * d + 1))
  set B := (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ (2 * d))
  have key : (2 : ℤ) ^ (2 * j + 1 + 1) ∣ 2 * (A - ((2 * d + 1 : ℕ) : ℤ) * 2 ^ (2 * j)) := by
    have e : 2 * (A - ((2 * d + 1 : ℕ) : ℤ) * 2 ^ (2 * j)) =
        (2 * (A + ((2 : ℤ) ^ (j + 1)) ^ (2 * d + 1)) - (2 * (d : ℤ) + 1) * 2 ^ (j + 1) *
          (B + ((2 : ℤ) ^ (j + 1)) ^ (2 * d)))
        + (2 * (d : ℤ) + 1) * (2 ^ (j + 1) * (B - 2 ^ j))
        + (2 * (d : ℤ) - 1) * ((2 : ℤ) ^ (j + 1)) ^ (2 * d + 1) := by
      push_cast; ring
    rw [e, show (2 : ℤ) ^ (2 * j + 1 + 1) = ((2 : ℤ) ^ (j + 1)) ^ 2 by ring]
    refine dvd_add (dvd_add hp ?_) ?_
    · apply dvd_mul_of_dvd_right
      rw [sq]; exact mul_dvd_mul_left _ h1
    · apply dvd_mul_of_dvd_right
      exact pow_dvd_pow _ (by omega)
  rw [pow_succ'] at key
  exact (mul_dvd_mul_iff_left two_ne_zero).mp key

lemma not_dvd_of (e : ℕ) (S u : ℤ) (hu : Odd u) (h : (2 : ℤ) ^ (e + 1) ∣ S - u * 2 ^ e) :
    ¬ (2 : ℤ) ^ (e + 1) ∣ S := by
  intro hS
  have h2 : (2 : ℤ) ^ (e + 1) ∣ u * 2 ^ e := by
    have := dvd_sub hS h; simpa using this
  rw [pow_succ, mul_comm u] at h2
  have := (mul_dvd_mul_iff_left (pow_ne_zero e two_ne_zero)).mp h2
  exact (Int.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr this)

lemma core (c j m : ℕ) (hm : Odd m) (hc : 0 < c) (hc1 : c ≠ 1) :
    ∃ e : ℕ, ∃ u : ℤ, e ≤ 2 * j ∧ Odd u ∧
      (2 : ℤ) ^ (e + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1) * m), (k : ℤ) ^ c) - u * 2 ^ e ∧
      (2 : ℤ) ^ (e + 1) ∣ ((2 : ℤ) ^ (j + 1) * m) ^ c := by
  have hb := block j c m
  rcases Nat.even_or_odd c with hce | hco
  · refine ⟨j, m, by omega, by exact_mod_cast hm, ?_, ?_⟩
    · have hev := Ev j c hce (by omega)
      have hb' : (2 : ℤ) ^ (j + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1) * m), (k : ℤ) ^ c) - m * (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) :=
        (pow_dvd_pow 2 (by omega)).trans hb
      have := dvd_add hb' (dvd_mul_of_dvd_right hev (m : ℤ))
      exact dvd_of_eq _ _ _ this (by ring)
    · exact (dvd_mul_right _ _).trans (dvd_pow_self _ (by omega))
  · refine ⟨2 * j, (m : ℤ) * c, le_refl _, ?_, ?_, ?_⟩
    · exact Odd.mul (by exact_mod_cast hm) (by exact_mod_cast hco)
    · have hod := Od j c hco (by obtain ⟨d, hd⟩ := hco; omega)
      have := dvd_add hb (dvd_mul_of_dvd_right hod (m : ℤ))
      exact dvd_of_eq _ _ _ this (by ring)
    · rw [mul_pow]
      apply dvd_mul_of_dvd_left
      rw [← pow_mul]
      have hc3 : 3 ≤ c := by obtain ⟨d, hd⟩ := hco; omega
      exact pow_dvd_pow _ (by nlinarith)

lemma tri_eq (n : ℕ) : n * (n + 1) = (n * (n + 1) / 2) * 2 :=
  (Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd).symm

theorem pow_two_dvd_powersum (c n T : ℕ) (hc : 0 < c) (hT : 2 ^ T ∣ n * (n + 1) / 2) :
    2 ^ T ∣ ∑ k ∈ Finset.Icc 1 n, k ^ c := by
  have h2 : 2 ^ (T + 1) ∣ n * (n + 1) := by
    rw [tri_eq, pow_succ]; exact mul_dvd_mul_right hT 2
  rw [← Int.natCast_dvd_natCast, icc_eq_P c n hc]
  push_cast
  have hblk : ∀ m : ℕ, (2 : ℤ) ^ T ∣ (∑ k ∈ Finset.range (2 ^ (T + 1) * m), (k : ℤ) ^ c) := by
    intro m
    have hb := block T c m
    have hE := E_dvd T c
    have h1 : (2 : ℤ) ^ T ∣ (∑ k ∈ Finset.range (2 ^ (T + 1) * m), (k : ℤ) ^ c) - m * (∑ k ∈ Finset.range (2 ^ (T + 1)), (k : ℤ) ^ c) :=
      (pow_dvd_pow 2 (by omega)).trans hb
    have := dvd_add h1 (dvd_mul_of_dvd_right hE (m : ℤ))
    simpa using this
  rcases Nat.even_or_odd n with hne | hno
  · have hco : Nat.Coprime (2 ^ (T + 1)) (n + 1) :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hne.add_one)
    obtain ⟨m, hm⟩ := hco.dvd_of_dvd_mul_right h2
    rw [Finset.sum_range_succ, show ∑ k ∈ range n, (k : ℤ) ^ c = (∑ k ∈ Finset.range n, (k : ℤ) ^ c) from rfl, hm]
    apply dvd_add (hblk m)
    push_cast
    exact (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _).trans (dvd_pow_self _ (by omega))
  · have hco : Nat.Coprime (2 ^ (T + 1)) n :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hno)
    obtain ⟨m, hm⟩ := hco.dvd_of_dvd_mul_left h2
    rw [hm]; exact hblk m

lemma sum_one (n : ℕ) : (∑ k ∈ Icc 1 n, k ^ 1) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]; ring

theorem not_pow_two_dvd_powersum (c n T : ℕ) (hc : 0 < c) (hn : 0 < n)
    (hT : ¬ 2 ^ (T + 1) ∣ n * (n + 1) / 2) :
    ¬ 2 ^ (2 * T + 1) ∣ ∑ k ∈ Finset.Icc 1 n, k ^ c := by
  by_cases hc1 : c = 1
  · subst hc1
    have hS : n * (n + 1) / 2 = ∑ k ∈ Icc 1 n, k ^ 1 :=
      Nat.div_eq_of_eq_mul_left (by norm_num) (sum_one n).symm
    rw [← hS]
    intro h
    exact hT ((pow_dvd_pow 2 (by omega)).trans h)
  -- the even one among n, n+1
  have key : ∀ E : ℕ, E ≠ 0 → Even E → ∀ o : ℕ, n * (n + 1) = E * o →
      ∃ j m : ℕ, Odd m ∧ E = 2 ^ (j + 1) * m ∧ j ≤ T := by
    intro E hE0 hEe o ho
    obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd hE0
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
      rcases k with _ | j
      · exfalso; rw [pow_zero, one_mul] at hkm; rw [hkm] at hEe
        exact (Nat.not_even_iff_odd.mpr hm) hEe
      · exact ⟨j, rfl⟩
    refine ⟨j, m, hm, hkm, ?_⟩
    by_contra hj
    apply hT
    have : n * (n + 1) / 2 = 2 ^ j * (m * o) := by
      apply Nat.div_eq_of_eq_mul_left (by norm_num)
      rw [ho, hkm]; ring
    rw [this]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  rw [← Int.natCast_dvd_natCast, icc_eq_P c n hc]
  push_cast
  have fin : ∀ j : ℕ, j ≤ T → ∀ S : ℤ, ∀ e : ℕ, ∀ u : ℤ, e ≤ 2 * j → Odd u →
      (2 : ℤ) ^ (e + 1) ∣ S - u * 2 ^ e → ¬ (2 : ℤ) ^ (2 * T + 1) ∣ S := by
    intro j hj S e u he hu h hS
    exact not_dvd_of e S u hu h ((pow_dvd_pow 2 (by omega)).trans hS)
  rcases Nat.even_or_odd n with hne | hno
  · obtain ⟨j, m, hm, hE, hj⟩ := key n (by omega) hne (n + 1) rfl
    obtain ⟨e, u, he, hu, h1, h2⟩ := core c j m hm hc hc1
    apply fin j hj _ e u he hu
    rw [Finset.sum_range_succ, show ∑ k ∈ range n, (k : ℤ) ^ c = (∑ k ∈ Finset.range n, (k : ℤ) ^ c) from rfl, hE]
    push_cast
    have := dvd_add h1 h2
    exact dvd_of_eq _ _ _ this (by ring)
  · obtain ⟨j, m, hm, hE, hj⟩ := key (n + 1) (by omega) hno.add_one n (by ring)
    obtain ⟨e, u, he, hu, h1, h2⟩ := core c j m hm hc hc1
    apply fin j hj _ e u he hu
    rw [hE]; exact h1

lemma P_succ (c M : ℕ) : (∑ k ∈ Finset.range (M + 1), (k : ℤ) ^ c) = (∑ k ∈ Finset.range M, (k : ℤ) ^ c) + (M : ℤ) ^ c := by
  rw [Finset.sum_range_succ]

lemma YE (i t m : ℕ) (ht : Even t) (ht0 : t ≠ 0) :
    (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2) * m + 1), (k : ℤ) ^ t) - m * 2 ^ (i + 1) := by
  have hb : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2) * m), (k : ℤ) ^ t) - m * (∑ k ∈ Finset.range (2 ^ (i + 2)), (k : ℤ) ^ t) :=
    (pow_dvd_pow 2 (by omega)).trans (block (i + 1) t m)
  have hev : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2)), (k : ℤ) ^ t) - 2 ^ (i + 1) := Ev (i + 1) t ht ht0
  have hN : (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 2) * m : ℕ) : ℤ) ^ t := by
    push_cast
    exact (dvd_mul_right _ _).trans (dvd_pow_self _ ht0)
  rw [P_succ]
  have := dvd_add (dvd_add hb (dvd_mul_of_dvd_right hev (m : ℤ))) hN
  exact dvd_of_eq _ _ _ this (by ring)

lemma YO (i t m : ℕ) (ht : Odd t) (ht3 : 3 ≤ t) :
    (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2) * m + 1), (k : ℤ) ^ t) := by
  have hb : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2) * m), (k : ℤ) ^ t) - m * (∑ k ∈ Finset.range (2 ^ (i + 2)), (k : ℤ) ^ t) :=
    (pow_dvd_pow 2 (by omega)).trans (block (i + 1) t m)
  have hod : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2)), (k : ℤ) ^ t) - t * 2 ^ (2 * (i + 1)) :=
    (pow_dvd_pow 2 (by omega)).trans (Od (i + 1) t ht ht3)
  have h2 : (2 : ℤ) ^ (i + 2) ∣ (t : ℤ) * 2 ^ (2 * (i + 1)) :=
    dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _
  have hN : (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 2) * m : ℕ) : ℤ) ^ t := by
    push_cast
    exact (dvd_mul_right _ _).trans (dvd_pow_self _ (by omega))
  rw [P_succ]
  have := dvd_add (dvd_add hb (dvd_mul_of_dvd_right (dvd_add hod h2) (m : ℤ))) hN
  exact dvd_of_eq _ _ _ this (by ring)

lemma npow (i t m : ℕ) : (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 2) * m + 1 : ℕ) : ℤ) ^ t - 1 := by
  have h := shift_dvd ((2 : ℤ) ^ (i + 2) * m) 1 t
  rw [one_pow] at h
  have := (dvd_mul_right ((2 : ℤ) ^ (i + 2)) (m : ℤ)).trans h
  exact dvd_of_eq _ _ _ this (by push_cast; ring)

lemma alg_odd (M Ya Yb na nb : ℤ) (hr : M ∣ Ya) (hu : M ∣ na - 1) (hv : M ∣ nb - 1)
    (heq : (Ya + na) ^ 3 = Yb + nb) : M ∣ Yb := by
  obtain ⟨r, rfl⟩ := hr
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  obtain rfl : na = M * u + 1 := by linarith
  obtain rfl : nb = M * v + 1 := by linarith
  exact ⟨3 * (r + u) + 3 * M * (r + u) ^ 2 + M ^ 2 * (r + u) ^ 3 - v,
    by linear_combination (-1 : ℤ) * heq⟩

lemma alg_even (i : ℕ) (m Ya Yb na nb : ℤ) (hE : (2 : ℤ) ^ (i + 2) ∣ Ya - m * 2 ^ (i + 1))
    (hO : (2 : ℤ) ^ (i + 2) ∣ Yb) (hu : (2 : ℤ) ^ (i + 2) ∣ na - 1)
    (hv : (2 : ℤ) ^ (i + 2) ∣ nb - 1)
    (heq : (Ya + na) ^ 3 = Yb + nb) : (2 : ℤ) ^ (i + 2) ∣ 3 * Ya := by
  obtain ⟨r, hr⟩ := hE
  obtain ⟨s, rfl⟩ := hO
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  obtain rfl : Ya = m * 2 ^ (i + 1) + 2 ^ (i + 2) * r := by linarith
  obtain rfl : na = 2 ^ (i + 2) * u + 1 := by linarith
  obtain rfl : nb = 2 ^ (i + 2) * v + 1 := by linarith
  exact ⟨s + v - 2 ^ i * (m + 2 * r + 2 * u) ^ 2 * (3 + 2 ^ (i + 1) * (m + 2 * r + 2 * u))
    - 3 * u, by linear_combination heq⟩

lemma decomp (n : ℕ) (hn : 5 ≤ n) (hmod : n % 4 = 1) :
    ∃ i m : ℕ, Odd m ∧ n = 2 ^ (i + 2) * m + 1 := by
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (n := n - 1) (by omega)
  obtain ⟨t, rfl⟩ := hm
  obtain _ | _ | i := k
  · norm_num at hkm; omega
  · norm_num at hkm; omega
  · rw [show i + 1 + 1 = i + 2 from rfl] at hkm
    exact ⟨i, 2 * t + 1, ⟨t, rfl⟩, by omega⟩

lemma cube_gt (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Icc 1 n, k ^ 4 < (∑ k ∈ Icc 1 n, k ^ 1) ^ 3 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have hs := sum_one n
    set s := ∑ k ∈ Icc 1 n, k ^ 1
    set S := ∑ k ∈ Icc 1 n, k ^ 4
    have h2 : 4 * (n + 1) ≤ 3 * n ^ 2 := by nlinarith
    have h3 : 4 * (n + 1) ^ 4 ≤ 4 * (3 * s ^ 2 * (n + 1)) := by
      calc 4 * (n + 1) ^ 4 = 4 * (n + 1) * (n + 1) ^ 3 := by ring
        _ ≤ 3 * n ^ 2 * (n + 1) ^ 3 := Nat.mul_le_mul_right _ h2
        _ = 3 * (n * (n + 1)) ^ 2 * (n + 1) := by ring
        _ = 3 * (s * 2) ^ 2 * (n + 1) := by rw [hs]
        _ = 4 * (3 * s ^ 2 * (n + 1)) := by ring
    have h5 : (n + 1) ^ 4 ≤ 3 * s ^ 2 * (n + 1) := Nat.le_of_mul_le_mul_left h3 (by norm_num)
    have hp : 0 < (n + 1) ^ 3 := by positivity
    nlinarith

theorem cube_mod4_one (a n : ℕ) (ha : 0 < a) (hn : 5 ≤ n) (hmod : n % 4 = 1) :
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 ≠ ∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1) := by
  intro h
  by_cases ha1 : a = 1
  · subst ha1
    exact (ne_of_gt (cube_gt n (by omega))) h
  obtain ⟨i, m, hm, rfl⟩ := decomp n hn hmod
  have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
  simp only [Nat.cast_pow] at hZ
  rw [icc_eq_P _ _ ha, icc_eq_P _ _ (by omega), P_succ a (2 ^ (i + 2) * m + 1),
    P_succ (3 * a + 1) (2 ^ (i + 2) * m + 1)] at hZ
  have hmz : Odd (m : ℤ) := by exact_mod_cast hm
  rcases Nat.even_or_odd a with hae | hao
  · have hE := YE i a m hae (by omega)
    have hO := YO i (3 * a + 1) m (by obtain ⟨d, hd⟩ := hae; exact ⟨3 * d, by omega⟩) (by omega)
    have h3 := alg_even i m _ _ _ _ hE hO (npow i a m) (npow i (3 * a + 1) m) hZ
    have h4 : (2 : ℤ) ^ (i + 1 + 1) ∣ 3 * (∑ k ∈ Finset.range (2 ^ (i + 2) * m + 1), (k : ℤ) ^ a) - (3 * m) * 2 ^ (i + 1) :=
      dvd_of_eq _ _ _ (dvd_mul_of_dvd_right hE 3) (by ring)
    exact not_dvd_of (i + 1) _ (3 * m) (Odd.mul ⟨1, by norm_num⟩ hmz) h4 h3
  · have hO := YO i a m hao (by obtain ⟨d, hd⟩ := hao; omega)
    have hE := YE i (3 * a + 1) m (by obtain ⟨d, hd⟩ := hao; exact ⟨3 * d + 2, by omega⟩)
      (by omega)
    have h3 := alg_odd _ _ _ _ _ hO (npow i a m) (npow i (3 * a + 1) m) hZ
    exact not_dvd_of (i + 1) _ m hmz hE h3

lemma S_split (t N : ℕ) : (∑ k ∈ Finset.range (N + 2 + 1), (k : ℤ) ^ t) =
    (∑ k ∈ Finset.range (N + 1), (k : ℤ) ^ t) + (((N + 1 : ℕ) : ℤ) ^ t + ((N + 2 : ℕ) : ℤ) ^ t) := by
  have h : (∑ k ∈ Finset.range (N + 2), (k : ℤ) ^ t) = (∑ k ∈ Finset.range (N + 1), (k : ℤ) ^ t) + ((N + 1 : ℕ) : ℤ) ^ t := P_succ t (N + 1)
  rw [P_succ, h]; ring

lemma twopow (i t m : ℕ) (ht : i + 2 ≤ t) :
    (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 2) * m + 2 : ℕ) : ℤ) ^ t := by
  have h := shift_dvd ((2 : ℤ) ^ (i + 2) * m) 2 t
  have h1 := (dvd_mul_right ((2 : ℤ) ^ (i + 2)) (m : ℤ)).trans h
  have h2 : (2 : ℤ) ^ (i + 2) ∣ (2 : ℤ) ^ t := pow_dvd_pow 2 ht
  exact dvd_of_eq _ _ _ (dvd_add h1 h2) (by push_cast; ring)

lemma nsum (i t m : ℕ) (ht : i + 2 ≤ t) :
    (2 : ℤ) ^ (i + 2) ∣ (((2 ^ (i + 2) * m + 1 : ℕ) : ℤ) ^ t
      + ((2 ^ (i + 2) * m + 2 : ℕ) : ℤ) ^ t) - 1 :=
  dvd_of_eq _ _ _ (dvd_add (npow i t m) (twopow i t m ht)) (by ring)

theorem cube_two_mod8 (a i m : ℕ) (hm : Odd m) (ha : i + 2 ≤ a) (ha2 : 2 ≤ a) :
    (∑ k ∈ Finset.Icc 1 (2 ^ (i + 2) * m + 2), k ^ a) ^ 3
      ≠ ∑ k ∈ Finset.Icc 1 (2 ^ (i + 2) * m + 2), k ^ (3 * a + 1) := by
  intro h
  have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
  simp only [Nat.cast_pow] at hZ
  rw [icc_eq_P _ _ (by omega), icc_eq_P _ _ (by omega), S_split, S_split] at hZ
  have hu := nsum i a m ha
  have hv := nsum i (3 * a + 1) m (by omega)
  have hmz : Odd (m : ℤ) := by exact_mod_cast hm
  rcases Nat.even_or_odd a with hae | hao
  · have hE := YE i a m hae (by omega)
    have hO := YO i (3 * a + 1) m (by obtain ⟨d, hd⟩ := hae; exact ⟨3 * d, by omega⟩) (by omega)
    have h3 := alg_even i m _ _ _ _ hE hO hu hv hZ
    have h4 : (2 : ℤ) ^ (i + 1 + 1) ∣ 3 * (∑ k ∈ Finset.range (2 ^ (i + 2) * m + 1), (k : ℤ) ^ a) - (3 * m) * 2 ^ (i + 1) :=
      dvd_of_eq _ _ _ (dvd_mul_of_dvd_right hE 3) (by ring)
    exact not_dvd_of (i + 1) _ (3 * m) (Odd.mul ⟨1, by norm_num⟩ hmz) h4 h3
  · have hO := YO i a m hao (by obtain ⟨d, hd⟩ := hao; omega)
    have hE := YE i (3 * a + 1) m (by obtain ⟨d, hd⟩ := hao; exact ⟨3 * d + 2, by omega⟩)
      (by omega)
    have h3 := alg_odd _ _ _ _ _ hO hu hv hZ
    exact not_dvd_of (i + 1) _ m hmz hE h3

lemma P_mod4 (c n : ℕ) (hn : n % 8 = 6) : (4 : ℤ) ∣ (∑ k ∈ Finset.range (n + 2), (k : ℤ) ^ c) := by
  obtain ⟨k, hk⟩ : ∃ k, n + 2 = 2 ^ (2 + 1) * k := ⟨(n + 2) / 8, by norm_num; omega⟩
  rw [hk]
  have hb := dvd_trans (⟨8, by norm_num⟩ : (4 : ℤ) ∣ 2 ^ (2 * 2 + 1)) (block 2 c k)
  have he := dvd_trans (⟨1, by norm_num⟩ : (4 : ℤ) ∣ 2 ^ 2) (E_dvd 2 c)
  have := dvd_add hb (dvd_mul_of_dvd_right he (k : ℤ))
  exact dvd_of_eq _ _ _ this (by ring)

lemma S_mod4 (c n : ℕ) (hc : 0 < c) (hn : n % 8 = 6) :
    (4 : ℤ) ∣ ((∑ k ∈ Icc 1 n, k ^ c : ℕ) : ℤ) + (-1) ^ c := by
  rw [icc_eq_P c n hc]
  have hP := P_mod4 c n hn
  have hs : (∑ k ∈ Finset.range (n + 2), (k : ℤ) ^ c) = (∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ c) + ((n + 1 : ℕ) : ℤ) ^ c := by
    rw [Finset.sum_range_succ]
  have hx : (4 : ℤ) ∣ ((n + 1 : ℕ) : ℤ) - (-1) := by push_cast; omega
  have hpow := hx.trans (sub_dvd_pow_sub_pow ((n + 1 : ℕ) : ℤ) (-1) c)
  have := dvd_sub hP hpow
  exact dvd_of_eq _ _ _ this (by rw [hs]; ring)

theorem cube_mod8_six (a n : ℕ) (ha : 2 ≤ a) (hmod : n % 8 = 6) :
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 ≠ ∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1) := by
  intro h
  have hA := S_mod4 a n (by omega) hmod
  have hB := S_mod4 (3 * a + 1) n (by omega) hmod
  have hZ : ((∑ k ∈ Icc 1 n, k ^ a : ℕ) : ℤ) ^ 3 =
      ((∑ k ∈ Icc 1 n, k ^ (3 * a + 1) : ℕ) : ℤ) := by exact_mod_cast h
  generalize ((∑ k ∈ Icc 1 n, k ^ a : ℕ) : ℤ) = A at hA hZ
  generalize ((∑ k ∈ Icc 1 n, k ^ (3 * a + 1) : ℕ) : ℤ) = B at hB hZ
  rcases Nat.even_or_odd a with he | ho
  · have ho : Odd (3 * a + 1) := by obtain ⟨d, hd⟩ := he; exact ⟨3 * d, by omega⟩
    rw [he.neg_one_pow] at hA
    rw [ho.neg_one_pow] at hB
    obtain ⟨q, hq⟩ := hA
    obtain ⟨r, hr⟩ := hB
    have e1 : A = 4 * q - 1 := by linarith
    have e2 : B = 4 * r + 1 := by linarith
    subst e1 e2
    have h4 : (4 : ℤ) * (16 * q ^ 3 - 12 * q ^ 2 + 3 * q - r) = 2 := by linear_combination hZ
    have h2 : (4 : ℤ) ∣ 2 := ⟨_, h4.symm⟩
    norm_num at h2
  · have he : Even (3 * a + 1) := by obtain ⟨d, hd⟩ := ho; exact ⟨3 * d + 2, by omega⟩
    rw [ho.neg_one_pow] at hA
    rw [he.neg_one_pow] at hB
    obtain ⟨q, hq⟩ := hA
    obtain ⟨r, hr⟩ := hB
    have e1 : A = 4 * q + 1 := by linarith
    have e2 : B = 4 * r - 1 := by linarith
    subst e1 e2
    have h4 : (4 : ℤ) * (16 * q ^ 3 + 12 * q ^ 2 + 3 * q - r) = -2 := by linear_combination hZ
    have h2 : (4 : ℤ) ∣ -2 := ⟨_, h4.symm⟩
    norm_num at h2

lemma S_zero (t : ℕ) : (∑ k ∈ Finset.Icc 1 0, k ^ t) = 0 := by
  simp

lemma S_succ (t n : ℕ) : (∑ k ∈ Finset.Icc 1 (n + 1), k ^ t) = (∑ k ∈ Finset.Icc 1 n, k ^ t) + (n + 1) ^ t := by
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma two_S_le (b n : ℕ) : 2 * (∑ k ∈ Finset.Icc 1 n, k ^ (b + 1)) ≤ n * (n + 1) ^ (b + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ]
    have h1 : (n + 1) ^ b ≤ (n + 2) ^ b := Nat.pow_le_pow_left (by omega) b
    have h2 : (n + 2) * (n + 1) ^ (b + 1) ≤ (n + 1) * (n + 1 + 1) ^ (b + 1) := by
      rw [pow_succ, pow_succ]
      have : (n + 2) * ((n + 1) ^ b * (n + 1)) = ((n + 1) * (n + 2)) * (n + 1) ^ b := by ring
      rw [this]
      have : (n + 1) * ((n + 1 + 1) ^ b * (n + 1 + 1)) = ((n + 1) * (n + 2)) * (n + 2) ^ b := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ h1
    nlinarith

lemma step (s t x n : ℕ) (h2 : 2 * s ≤ n * x) :
    (s + x) ^ 2 + t ≤ s ^ 2 + t + x * x * (n + 1) := by
  have := Nat.mul_le_mul_right x h2
  nlinarith

lemma pow_two_succ (m a : ℕ) : m ^ (2 * a + 1) = m ^ a * m ^ a * m := by
  rw [pow_succ, two_mul, pow_add]

lemma sq_le (b n : ℕ) : (∑ k ∈ Finset.Icc 1 n, k ^ (b + 1)) ^ 2 ≤ (∑ k ∈ Finset.Icc 1 n, k ^ (2 * (b + 1) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ, S_succ, pow_two_succ]
    have := step ((∑ k ∈ Finset.Icc 1 n, k ^ (b + 1))) 0 ((n + 1) ^ (b + 1)) n (two_S_le b n)
    omega

lemma sq_lt (b n : ℕ) (hb : 1 ≤ b) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k ^ (b + 1)) ^ 2 < (∑ k ∈ Finset.Icc 1 n, k ^ (2 * (b + 1) + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, S_succ, S_succ, S_succ, S_succ, S_zero, S_zero]
    have h4 : 4 ≤ 2 ^ (b + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [zero_add, one_pow]
    norm_num
    rw [pow_two_succ 2 (b + 1)]
    nlinarith
  | succ n hn ih =>
    rw [S_succ, S_succ, pow_two_succ]
    have := step ((∑ k ∈ Finset.Icc 1 n, k ^ (b + 1))) 0 ((n + 1) ^ (b + 1)) n (two_S_le b n)
    omega

lemma S_mono (n : ℕ) {t u : ℕ} (h : t ≤ u) : (∑ k ∈ Finset.Icc 1 n, k ^ t) ≤ (∑ k ∈ Finset.Icc 1 n, k ^ u) := by
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact Nat.pow_le_pow_right (by omega) h

lemma S_strict (n : ℕ) (hn : 2 ≤ n) {t u : ℕ} (h : t < u) : (∑ k ∈ Finset.Icc 1 n, k ^ t) < (∑ k ∈ Finset.Icc 1 n, k ^ u) := by
  apply Finset.sum_lt_sum
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact Nat.pow_le_pow_right (by omega) h.le
  · refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, hn⟩, ?_⟩
    exact Nat.pow_lt_pow_right (by norm_num) h

lemma two_S_one (n : ℕ) : 2 * (∑ k ∈ Finset.Icc 1 n, k ^ 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ]
    nlinarith

lemma nicomachus (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, k ^ 1) ^ 2 = (∑ k ∈ Finset.Icc 1 n, k ^ 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ, S_succ, ← ih]
    have := two_S_one n
    nlinarith

theorem sq_case (a c n : ℕ) (ha : 0 < a) (hn : 2 ≤ n) (hc : 2 * a < c)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 2 = ∑ k ∈ Finset.Icc 1 n, k ^ c) : a = 1 ∧ c = 3 := by
  change (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 2 = (∑ k ∈ Finset.Icc 1 n, k ^ c) at h
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    refine ⟨rfl, ?_⟩
    rw [nicomachus] at h
    by_contra hne
    have := S_strict n hn (show 3 < c by omega)
    omega
  · exfalso
    have h1 := sq_lt b n hb hn
    have h2 := S_mono n (show 2 * (b + 1) + 1 ≤ c by omega)
    omega

lemma mul_step (A B _C P Q n : ℕ) (h1 : 2 * B ≤ n * Q) (h2 : 2 * A ≤ n * P) :
    (A + P) * (B + Q) ≤ A * B + P * Q * (n + 1) := by
  have e1 := Nat.mul_le_mul_left P h1
  have e2 := Nat.mul_le_mul_left Q h2
  nlinarith

lemma S_mul_le (u a n : ℕ) (hu : 0 < u) (ha : 0 < a) : (∑ k ∈ Finset.Icc 1 n, k ^ u) * (∑ k ∈ Finset.Icc 1 n, k ^ a) ≤ (∑ k ∈ Finset.Icc 1 n, k ^ (u + a + 1)) := by
  obtain ⟨u, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ v, a = v + 1 := ⟨a - 1, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ, S_succ, S_succ]
    have hst := mul_step ((∑ k ∈ Finset.Icc 1 n, k ^ (u + 1))) ((∑ k ∈ Finset.Icc 1 n, k ^ (a + 1))) 0 ((n + 1) ^ (u + 1)) ((n + 1) ^ (a + 1)) n
      (two_S_le a n) (two_S_le u n)
    have e : (n + 1) ^ (u + 1 + (a + 1) + 1) = (n + 1) ^ (u + 1) * (n + 1) ^ (a + 1) * (n + 1) := by
      rw [pow_succ, pow_add]
    rw [e]
    omega

lemma S_two (t : ℕ) : (∑ k ∈ Finset.Icc 1 2, k ^ t) = 1 + 2 ^ t := by
  rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, S_succ, S_succ, S_zero]
  norm_num

lemma S_mul_lt (u a n : ℕ) (hu : 2 ≤ u) (ha : 0 < a) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k ^ u) * (∑ k ∈ Finset.Icc 1 n, k ^ a) < (∑ k ∈ Finset.Icc 1 n, k ^ (u + a + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [S_two, S_two, S_two, pow_succ, pow_add]
    have hP : 4 ≤ 2 ^ u := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
    have hQ : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    nlinarith
  | succ n hn ih =>
    obtain ⟨u, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    obtain ⟨a, rfl⟩ : ∃ v, a = v + 1 := ⟨a - 1, by omega⟩
    rw [S_succ, S_succ, S_succ]
    have hst := mul_step ((∑ k ∈ Finset.Icc 1 n, k ^ (u + 1))) ((∑ k ∈ Finset.Icc 1 n, k ^ (a + 1))) 0 ((n + 1) ^ (u + 1)) ((n + 1) ^ (a + 1)) n
      (two_S_le a n) (two_S_le u n)
    have e : (n + 1) ^ (u + 1 + (a + 1) + 1) = (n + 1) ^ (u + 1) * (n + 1) ^ (a + 1) * (n + 1) := by
      rw [pow_succ, pow_add]
    rw [e]
    omega

lemma S_pow_le' (a n b : ℕ) (ha : 0 < a) : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ (b + 1) ≤ (∑ k ∈ Finset.Icc 1 n, k ^ (a * (b + 1) + b)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ]
    have h1 := Nat.mul_le_mul_right ((∑ k ∈ Finset.Icc 1 n, k ^ a)) ih
    have h2 := S_mul_le (a * (b + 1) + b) a n (by positivity) ha
    have e : a * (b + 1) + b + a + 1 = a * (b + 1 + 1) + (b + 1) := by ring
    rw [e] at h2
    exact h1.trans h2

lemma S_pow_le (a n b : ℕ) (ha : 0 < a) (hb : 1 ≤ b) : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≤ (∑ k ∈ Finset.Icc 1 n, k ^ (a * b + b - 1)) := by
  obtain ⟨b, rfl⟩ : ∃ v, b = v + 1 := ⟨b - 1, by omega⟩
  have e : a * (b + 1) + (b + 1) - 1 = a * (b + 1) + b := by
    rw [← add_assoc, Nat.add_sub_cancel]
  rw [e]
  exact S_pow_le' a n b ha

lemma S_pow_lt (a n b : ℕ) (ha : 0 < a) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ (b + 3) < (∑ k ∈ Finset.Icc 1 n, k ^ (a * (b + 3) + b + 2)) := by
  induction b with
  | zero =>
    rw [pow_succ]
    have h1 := Nat.mul_le_mul_right ((∑ k ∈ Finset.Icc 1 n, k ^ a)) (S_pow_le' a n 1 ha)
    have h2 := S_mul_lt (a * (1 + 1) + 1) a n (by nlinarith) ha hn
    have e : a * (1 + 1) + 1 + a + 1 = a * (0 + 3) + 0 + 2 := by ring
    rw [e] at h2
    exact lt_of_le_of_lt h1 h2
  | succ b ih =>
    rw [pow_succ]
    have h1 := Nat.mul_le_mul_right ((∑ k ∈ Finset.Icc 1 n, k ^ a)) ih.le
    have h2 := S_mul_lt (a * (b + 3) + b + 2) a n (by omega) ha hn
    have e : a * (b + 3) + b + 2 + a + 1 = a * (b + 1 + 3) + (b + 1) + 2 := by ring
    rw [e] at h2
    exact lt_of_le_of_lt h1 h2

theorem delta_bound (a b c n : ℕ) (ha : 0 < a) (hb : 3 ≤ b) (hn : 2 ≤ n)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = ∑ k ∈ Finset.Icc 1 n, k ^ c) : c + 2 ≤ a * b + b := by
  change (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = (∑ k ∈ Finset.Icc 1 n, k ^ c) at h
  obtain ⟨b, rfl⟩ : ∃ v, b = v + 3 := ⟨b - 3, by omega⟩
  have h1 := S_pow_lt a n b ha hn
  generalize a * (b + 3) = m at h1 ⊢
  by_contra hne
  have h2 := S_mono n (show m + b + 2 ≤ c by omega)
  omega

theorem cube_case (a c n : ℕ) (ha : 0 < a) (hn : 2 ≤ n)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 = ∑ k ∈ Finset.Icc 1 n, k ^ c) : c ≤ 3 * a + 1 := by
  have := delta_bound a 3 c n ha le_rfl hn h
  omega

lemma succ_pow_le (a n : ℕ) : (n + 1) ^ (a + 1) ≤ n ^ (a + 1) + (a + 1) * (n + 1) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hm : n ^ (a + 1) ≤ (n + 1) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
    have e1 : (n + 1) ^ (a + 1 + 1) = (n + 1) * (n + 1) ^ (a + 1) := by ring
    have e2 : n ^ (a + 1 + 1) = n * n ^ (a + 1) := by ring
    have e3 : (n + 1) ^ (a + 1) = (n + 1) * (n + 1) ^ a := by ring
    rw [e1, e2]
    nlinarith

lemma bernoulli_nat (t n : ℕ) : n ^ (t + 1) + (t + 1) * n ^ t ≤ (n + 1) ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e1 : (n + 1) ^ (t + 1 + 1) = (n + 1) * (n + 1) ^ (t + 1) := by ring
    have e2 : n ^ (t + 1 + 1) = n * n ^ (t + 1) := by ring
    have e3 : n ^ (t + 1) = n * n ^ t := by ring
    have h := Nat.mul_le_mul_left (n + 1) ih
    rw [e1, e2]
    rw [e3] at h ⊢
    nlinarith [h, Nat.zero_le (n ^ t)]

lemma S_lower (a n : ℕ) : n ^ (a + 1) ≤ (a + 1) * (∑ k ∈ Finset.Icc 1 n, k ^ a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ]
    have := succ_pow_le a n
    nlinarith

lemma S_upper (t n : ℕ) : (t + 1) * (∑ k ∈ Finset.Icc 1 n, k ^ t) ≤ n ^ (t + 1) + (t + 1) * n ^ t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ]
    have := bernoulli_nat t n
    nlinarith

lemma sq_le_two_pow (a : ℕ) (ha : 3 ≤ a) : (a + 1) ^ 2 ≤ 2 ^ (a + 1) := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    have e : 2 ^ (a + 1 + 1) = 2 * 2 ^ (a + 1) := by ring
    rw [e]
    nlinarith

lemma small_a_key (a n : ℕ) (ha : 0 < a) (h : 2 ^ (a + 1) + 2 ≤ n) :
    (a + 1) ^ 3 * (n + (3 * a + 2)) < (3 * a + 2) * n ^ 2 := by
  have h1 : 3 * a + 2 ≤ n ∧ 2 * (a + 1) ^ 3 < (3 * a + 2) * n := by
    rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | h3
    · norm_num at h ⊢; omega
    · norm_num at h ⊢; omega
    · have hp := sq_le_two_pow a h3
      constructor
      · nlinarith
      · have e : (a + 1) ^ 3 = (a + 1) * (a + 1) ^ 2 := by ring
        rw [e]
        nlinarith
  obtain ⟨h1, h2⟩ := h1
  have e : (a + 1) ^ 3 * (n + (3 * a + 2)) ≤ (a + 1) ^ 3 * (2 * n) :=
    Nat.mul_le_mul_left _ (by omega)
  have e2 : (a + 1) ^ 3 * (2 * n) = (2 * (a + 1) ^ 3) * n := by ring
  have hn : 0 < n := by omega
  have e3 : (3 * a + 2) * n ^ 2 = ((3 * a + 2) * n) * n := by ring
  rw [e3]
  calc (a + 1) ^ 3 * (n + (3 * a + 2)) ≤ (2 * (a + 1) ^ 3) * n := e2 ▸ e
    _ < ((3 * a + 2) * n) * n := Nat.mul_lt_mul_of_pos_right h2 hn

theorem cube_small_a (a n : ℕ) (ha : 0 < a) (h : 2 ^ (a + 1) + 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1)) < (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by
  have hL := S_lower a n
  have hU := S_upper (3 * a + 1) n
  have hK := small_a_key a n ha h
  have hn : 0 < n := by have : 0 < 2 ^ (a + 1) := by positivity
                        omega
  have hL3 : n ^ (3 * a + 3) ≤ (a + 1) ^ 3 * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by
    have := Nat.pow_le_pow_left hL 3
    calc n ^ (3 * a + 3) = (n ^ (a + 1)) ^ 3 := by ring
      _ ≤ ((a + 1) * (∑ k ∈ Finset.Icc 1 n, k ^ a)) ^ 3 := this
      _ = (a + 1) ^ 3 * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by ring
  have hK' : (a + 1) ^ 3 * (n ^ (3 * a + 2) + (3 * a + 2) * n ^ (3 * a + 1))
      < (3 * a + 2) * n ^ (3 * a + 3) := by
    have hp : 0 < n ^ (3 * a + 1) := pow_pos hn _
    have := Nat.mul_lt_mul_of_pos_right hK hp
    calc (a + 1) ^ 3 * (n ^ (3 * a + 2) + (3 * a + 2) * n ^ (3 * a + 1))
        = (a + 1) ^ 3 * (n + (3 * a + 2)) * n ^ (3 * a + 1) := by ring
      _ < (3 * a + 2) * n ^ 2 * n ^ (3 * a + 1) := this
      _ = (3 * a + 2) * n ^ (3 * a + 3) := by ring
  have hU' : (3 * a + 2) * (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1)) ≤ n ^ (3 * a + 2) + (3 * a + 2) * n ^ (3 * a + 1) := by
    simpa [show 3 * a + 1 + 1 = 3 * a + 2 by ring] using hU
  have hfin : ((3 * a + 2) * (a + 1) ^ 3) * (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1))
      < ((3 * a + 2) * (a + 1) ^ 3) * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by
    calc ((3 * a + 2) * (a + 1) ^ 3) * (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1))
        = (a + 1) ^ 3 * ((3 * a + 2) * (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1))) := by ring
      _ ≤ (a + 1) ^ 3 * (n ^ (3 * a + 2) + (3 * a + 2) * n ^ (3 * a + 1)) :=
          Nat.mul_le_mul_left _ hU'
      _ < (3 * a + 2) * n ^ (3 * a + 3) := hK'
      _ ≤ (3 * a + 2) * ((a + 1) ^ 3 * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3) := Nat.mul_le_mul_left _ hL3
      _ = ((3 * a + 2) * (a + 1) ^ 3) * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by ring
  exact Nat.lt_of_mul_lt_mul_left hfin

/-- H4 of mo-144208.R1 in the case `n ≡ 0, 3 (mod 4)` follows. -/
theorem mod4_case
    (a b c n : ℕ) (ha : 0 < a) (hb : 2 ≤ b) (hc : a * b < c) (hn : 2 ≤ n)
    (hmod : n % 4 = 0 ∨ n % 4 = 3)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = ∑ k ∈ Finset.Icc 1 n, k ^ c) :
    (a, b, c) = (1, 2, 3) := by
  have heven : 2 ∣ n * (n + 1) / 2 := by
    rcases hmod with h0 | h3
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
      refine ⟨q * (4 * q + 1), ?_⟩
      rw [show 4 * q * (4 * q + 1) = 2 * (2 * (q * (4 * q + 1))) by ring]
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
      refine ⟨(4 * q + 3) * (q + 1), ?_⟩
      rw [show (4 * q + 3) * (4 * q + 3 + 1) = 2 * (2 * ((4 * q + 3) * (q + 1))) by ring]
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
  have hm : n * (n + 1) / 2 ≠ 0 := by
    have : 2 ≤ n * (n + 1) := by nlinarith
    omega
  set T := padicValNat 2 (n * (n + 1) / 2) with hT
  have hT1 : 1 ≤ T := one_le_padicValNat_of_dvd hm heven
  have d1 := pow_two_dvd_powersum a n T ha pow_padicValNat_dvd
  have d2 : 2 ^ (T * b) ∣ ∑ k ∈ Finset.Icc 1 n, k ^ c := by
    rw [← h, pow_mul]; exact pow_dvd_pow_of_dvd d1 b
  have d3 := not_pow_two_dvd_powersum c n T (by omega) (by omega) (pow_succ_padicValNat_not_dvd hm)
  have hlt : T * b < 2 * T + 1 := by
    by_contra hh
    exact d3 (dvd_trans (pow_dvd_pow 2 (Nat.le_of_not_lt hh)) d2)
  have hb2 : b = 2 := by
    by_contra hne
    have h3 : 3 ≤ b := by omega
    have := Nat.mul_le_mul_left T h3
    omega
  subst hb2
  obtain ⟨rfl, rfl⟩ := sq_case a c n ha hn (by omega) h
  rfl

/-- The case b = 3 for every n ≥ 5 outside the class 2 (mod 8). -/
theorem cube_solved (a c n : ℕ) (ha : 0 < a) (hc : a * 3 < c) (hn : 5 ≤ n) (hmod : n % 8 ≠ 2)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 = ∑ k ∈ Finset.Icc 1 n, k ^ c) : False := by
  have hc1 := cube_case a c n ha (by omega) h
  obtain rfl : c = 3 * a + 1 := by omega
  by_cases h1 : n % 4 = 1
  · exact cube_mod4_one a n ha hn h1 h
  by_cases h6 : n % 8 = 6
  · by_cases ha1 : a = 1
    · subst ha1
      have := cube_gt n (by omega)
      rw [h] at this
      exact lt_irrefl _ this
    · exact cube_mod8_six a n (by omega) h6 h
  · have h3 := mod4_case a 3 (3 * a + 1) n ha (by norm_num) (by omega) (by omega) (by omega) h
    have : (3 : ℕ) = 2 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h3
    omega

/-- The case b = 3, complete: every n ≥ 5. -/
theorem cube_all (a c n : ℕ) (ha : 0 < a) (hc : a * 3 < c) (hn : 5 ≤ n)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 = ∑ k ∈ Finset.Icc 1 n, k ^ c) : False := by
  by_cases h2 : n % 8 = 2
  · have hc1 := cube_case a c n ha (by omega) h
    obtain rfl : c = 3 * a + 1 := by omega
    obtain ⟨i, m, hm, hnm⟩ := decomp (n - 1) (by omega) (by omega)
    obtain rfl : n = 2 ^ (i + 2) * m + 2 := by omega
    by_cases hbig : i + 2 ≤ a
    · exact cube_two_mod8 a i m hm hbig (by omega) h
    · have hm1 : 1 ≤ m := hm.pos
      have h1 : 2 ^ (a + 1) ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (i + 2) ≤ 2 ^ (i + 2) * m := Nat.le_mul_of_pos_right _ hm1
      have := cube_small_a a (2 ^ (i + 2) * m + 2) ha (by omega)
      rw [h] at this
      exact lt_irrefl _ this
  · exact cube_solved a c n ha hc hn h2 h

lemma F1 (i t m : ℕ) (ht : 0 < t) : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ t) := by
  have hb : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m), (k : ℤ) ^ t) - m * (∑ k ∈ Finset.range (2 ^ (i + 3)), (k : ℤ) ^ t) :=
    (pow_dvd_pow 2 (by omega)).trans (block (i + 2) t m)
  have hE : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3)), (k : ℤ) ^ t) := E_dvd (i + 2) t
  have hN : (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 3) * m : ℕ) : ℤ) ^ t := by
    push_cast
    exact (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _).trans (dvd_pow_self _ (by omega))
  rw [P_succ]
  have := dvd_add (dvd_add hb (dvd_mul_of_dvd_right hE (m : ℤ))) hN
  exact dvd_of_eq _ _ _ this (by ring)

lemma F3 (i t m : ℕ) (ht : Odd t) (ht3 : 3 ≤ t) :
    (2 : ℤ) ^ (i + 4) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ t) := by
  have hb : (2 : ℤ) ^ (i + 4) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m), (k : ℤ) ^ t) - m * (∑ k ∈ Finset.range (2 ^ (i + 3)), (k : ℤ) ^ t) :=
    (pow_dvd_pow 2 (by omega)).trans (block (i + 2) t m)
  have hod : (2 : ℤ) ^ (i + 4) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3)), (k : ℤ) ^ t) - t * 2 ^ (2 * (i + 2)) :=
    (pow_dvd_pow 2 (by omega)).trans (Od (i + 2) t ht ht3)
  have h2 : (2 : ℤ) ^ (i + 4) ∣ (t : ℤ) * 2 ^ (2 * (i + 2)) :=
    dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _
  have hN : (2 : ℤ) ^ (i + 4) ∣ ((2 ^ (i + 3) * m : ℕ) : ℤ) ^ t := by
    push_cast
    have e : ((2 : ℤ) ^ (i + 3) * m) ^ t = 2 ^ (i + 4) * (2 ^ (i + 2) * m ^ 2 * ((2 : ℤ) ^ (i + 3) * m) ^ (t - 2)) := by
      rw [show t = (t - 2) + 2 by omega, pow_add]
      rw [show t - 2 + 2 - 2 = t - 2 by omega]; ring
    rw [e]; exact dvd_mul_right _ _
  rw [P_succ]
  have := dvd_add (dvd_add hb (dvd_mul_of_dvd_right (dvd_add hod h2) (m : ℤ))) hN
  exact dvd_of_eq _ _ _ this (by ring)

-- Credit: @futurum-dev
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3f9b36e5f03929badf02463a5ea9c6f870a3db0f/reductions/mo-144208.R1.lean (via LTS Wiki)
theorem sum_two (a : ℕ) : (∑ k ∈ Finset.Icc 1 2, k ^ a) = 1 + 2 ^ a := by
  rw [show Finset.Icc 1 2 = {1, 2} from rfl]; simp

/-- If `c ≤ ab` the right side is strictly smaller than the left side. -/
theorem size (a b c n : ℕ) (hb : 2 ≤ b) (hn : 2 ≤ n) (hc : c ≤ a * b) :
    ∑ k ∈ Finset.Icc 1 n, k ^ c < (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b := by
  set T := ∑ k ∈ Finset.Icc 1 n, k ^ a with hT
  have hT1 : 1 + n ^ a ≤ T := by
    have hsub : ({1, n} : Finset ℕ) ⊆ Finset.Icc 1 n := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp <;> omega
    have := Finset.sum_le_sum_of_subset (f := fun k => k ^ a) hsub
    rw [Finset.sum_pair (by omega), one_pow] at this
    exact this
  have h1 : ∑ k ∈ Finset.Icc 1 n, k ^ c ≤ ∑ k ∈ Finset.Icc 1 n, k ^ (a * b) := by
    apply Finset.sum_le_sum
    intro k hk
    exact Nat.pow_le_pow_right (by simp at hk; omega) hc
  have h2 : ∑ k ∈ Finset.Icc 1 n, k ^ (a * b) ≤ T * (n ^ a) ^ (b - 1) := by
    rw [hT, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    have hkn : k ≤ n := by simp at hk; omega
    have : k ^ (a * b) = k ^ a * (k ^ a) ^ (b - 1) := by
      rw [← pow_mul, ← pow_add]; congr 1
      obtain ⟨e, rfl⟩ : ∃ e, b = e + 1 := ⟨b - 1, by omega⟩
      simp [Nat.mul_succ]; ring
    rw [this]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hkn a) _)
  have h3 : (n ^ a) ^ (b - 1) < T ^ (b - 1) :=
    Nat.pow_lt_pow_left (by omega) (by omega)
  have hTpos : 0 < T := by omega
  have h4 : T * (n ^ a) ^ (b - 1) < T ^ b := by
    calc T * (n ^ a) ^ (b - 1) < T * T ^ (b - 1) := Nat.mul_lt_mul_of_pos_left h3 hTpos
      _ = T ^ b := by
        obtain ⟨e, rfl⟩ : ∃ e, b = e + 1 := ⟨b - 1, by omega⟩
        simp [pow_succ]; ring
  omega

-- Credit: @vubui
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/95e1e2bed204bd32676a26d0d04ac57ed4eaf695/proofs/mo-144208.R1.H1.lean (via LTS Wiki)
lemma two_terms : ∀ a b c : ℕ, 0 < a → 2 ≤ b → 0 < c →
    (1+2^a)^b = 1+2^c → (a,b,c) = (1,2,3) := by
  have E (P b : ℕ) : ∃ t, (1 + P) ^ b = 1 + b * P + t * P ^ 2 := b.rec ⟨0, by simp⟩ fun b ⟨t, q⟩ => ⟨b + t * (1 + P), by simp [pow_succ, q]; ring⟩
  rintro (_ | d) b c a s - h
  · omega
  obtain ⟨t, q⟩ := E (2 ^ (d + 1)) b
  have p : 1 < 2 ^ (d + 1) := Nat.one_lt_two_pow (by omega)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt ((Nat.pow_lt_pow_iff_right one_lt_two).1 (by nlinarith : 2 ^ (d + 1) < 2 ^ c))
  have : b + t * 2 ^ (d + 1) = 2 ^ (e + 1) := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt p) (by rw [← pow_add, ← add_assoc]; linarith)
  obtain ⟨m, rfl⟩ : ∃ m, b = 2 * m := ⟨b / 2, by rw [pow_succ, pow_succ, ← mul_assoc] at this; omega⟩
  have k := Nat.le_self_pow (by omega : m ≠ 0) (1 + 2 ^ (d + 1))
  obtain ⟨z, y⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_right 1 _).trans k)
  rw [pow_mul', y] at h
  have g : z * (z + 2) = 2 ^ (d + 1 + e + 1) := by nlinarith
  obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ g)
  obtain ⟨j, -, l⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro_left _ g)
  rcases i with _ | _ | i
  · omega
  · obtain rfl : d = 0 := Nat.succ_injective (Nat.pow_right_injective le_rfl (by omega : 2 ^ (d + 1) = 2 ^ 1))
    simp_all [Nat.pow_eq_self_iff]
    have : 1 + e + 1 = 3 := Nat.pow_right_injective le_rfl g.symm; omega
  · rcases j with _ | _ | j <;> simp [pow_succ] at l; omega

end EarlierCases

/-! ## Size estimates and the even output bound -/

namespace PowerSumSieve

open EarlierCases

/-- An elementary upper bound for the compound interest factor.
Apply the tangent-line estimate to (1-1/(2b))^b and square. -/
lemma compound (b : ℕ) (hb : 1 ≤ b) : (b+1)^b ≤ 4*b^b := by
  let u := 2*b-1
  have hu : u+1 = 2*b := by dsimp [u];omega
  have up : 0 < u := by omega
  have h := succ_pow_le (b-1) u
  rw [hu,Nat.sub_add_cancel hb] at h
  have e : 2*(b*(2*b)^(b-1)) = (2*b)^b := by
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hb]
  have v : (2*b)^b ≤ 2*u^b := by omega
  have w : (b+1)*u^2 ≤ b*(2*b)^2 := by
    calc
      _ = (b+1)*u^2 := rfl
      _ ≤ b*(u+1)^2 := by nlinarith [Nat.mul_le_mul_right u (show u ≤ 2*b by omega)]
      _ = _ := by rw [hu]
  apply le_of_mul_le_mul_right _ (show 0 < (u^b)^2 by positivity)
  calc
    _ = ((b+1)*u^2)^b := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm b 2]
    _ ≤ (b*(2*b)^2)^b := Nat.pow_le_pow_left w b
    _ = b^b*((2*b)^b)^2 := by rw [mul_pow,← pow_mul,← pow_mul,mul_comm b 2]
    _ ≤ b^b*(2*u^b)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v 2)
    _ = _ := by ring

lemma comparison {a b e n : ℕ} (ha : 0 < a) (hb : 4 ≤ b)
    (he : 0 < e) (hn : 5 ≤ n)
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^(a*b+e)) :
    (a+1)^b*n^e ≤ (n+(a+1))^b ∧
    n^(b-e-1) ≤ (a+1)^b ∧ a+1 < n*b ∧ a*b+e < n*b^2 := by
  have np : 0 < n := by omega
  have hp : 0 < a+1 := by omega
  have hgap := delta_bound a b (a*b+e) n ha (by omega) (by omega) h
  have u : (a+1)^b*n^e ≤ (n+(a+1))^b := by
    have sub : n^(a*b+e) ≤ ∑ i ∈ Icc 1 n, i^(a*b+e) :=
      single_le_sum (f:=fun i : ℕ => i^(a*b+e)) (fun i _ => Nat.zero_le _)
        (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    apply le_of_mul_le_mul_right _ (show 0 < (n^a)^b by positivity)
    calc
      _ = (a+1)^b*n^(a*b+e) := by rw [pow_add,pow_mul];ring
      _ ≤ (a+1)^b * (∑ i ∈ Icc 1 n, i^(a*b+e)) := Nat.mul_le_mul_left _ sub
      _ = ((a+1)*(∑ i ∈ Icc 1 n, i^a))^b := by rw [← h,mul_pow]
      _ ≤ (n^(a+1)+(a+1)*n^a)^b := Nat.pow_le_pow_left (S_upper a n) _
      _ = _ := by rw [pow_succ',← add_mul, mul_pow]
  have v : n^(b-e-1) ≤ (a+1)^b := by
    have ub : (∑ i ∈ Icc 1 n, i^(a*b+e)) ≤ n^(a*b+e+1) := by
      rw [pow_succ']
      calc
        _ ≤ ∑ _ ∈ Icc 1 n, n^(a*b+e) :=
          sum_le_sum (fun i hi => Nat.pow_le_pow_left (mem_Icc.mp hi).2 _)
        _ = _ := by simp
    apply le_of_mul_le_mul_right _ (show 0 < n^(a*b+e+1) by positivity)
    calc
      _ = (n^(a+1))^b := by rw [← pow_mul,← pow_add,add_mul,one_mul];congr 1;omega
      _ ≤ ((a+1)*(∑ i ∈ Icc 1 n, i^a))^b := Nat.pow_le_pow_left (S_lower a n) _
      _ = (a+1)^b*(∑ i ∈ Icc 1 n, i^(a*b+e)) := by rw [mul_pow,h]
      _ ≤ _ := Nat.mul_le_mul_left _ ub
  have z : a+1 < n*b := by
    by_contra! hx
    have h' : (n+(a+1))*b ≤ (a+1)*(b+1) := by nlinarith
    have low := Nat.le_self_pow he.ne' n
    have pr : 0 < (a+1)^b*b^b := by positivity
    have w : n*((a+1)^b*b^b) ≤ 4*((a+1)^b*b^b) := by
      calc
        _ = (a+1)^b*n*b^b := by ring
        _ ≤ ((n+(a+1))*b)^b := by
          rw [mul_pow]
          exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ low).trans u)
        _ ≤ ((a+1)*(b+1))^b := Nat.pow_le_pow_left h' b
        _ ≤ (a+1)^b*(4*b^b) := by
          rw [mul_pow]
          exact Nat.mul_le_mul_left _ (compound b (by omega))
        _ = _ := by ring
    have := le_of_mul_le_mul_right w pr
    omega
  exact ⟨u,v,z,by nlinarith [Nat.mul_lt_mul_of_pos_right z (by omega : 0 < b)]⟩

/-- Bounding the ratio n/(a+1) controls the gap e. -/
lemma ratio {A b e n x y : ℕ} (ha : 0 < A) (h : A^b*n^e ≤ (n+A)^b)
    (hu : y*n ≤ x*A) : y^b*n^e ≤ (x+y)^b := by
  apply le_of_mul_le_mul_right _ (show 0 < A^b by positivity)
  calc
    _ = y^b*(A^b*n^e) := by ring
    _ ≤ (y*(n+A))^b := by rw [mul_pow];exact Nat.mul_le_mul_left _ h
    _ ≤ ((x+y)*A)^b := Nat.pow_le_pow_left (by nlinarith) _
    _ = _ := by rw [mul_pow]

lemma tri_lower {n T : ℕ} (ht : T*2 = n*(n+1)) (hn : 5 ≤ n) :
    15 ≤ T ∧ n^2 < 2*T := by
  constructor <;> nlinarith

lemma tri_scale {n b c T : ℕ} (hb : 4 ≤ b) (ht : T*2 = n*(n+1))
    (hn : 5 ≤ n) (hc : c < n*b^2) : c^2 < 2*b^4*T := by
  calc
    _ < (n*b^2)^2 := by gcongr
    _ = n^2*b^4 := by ring
    _ < 2*T*b^4 := Nat.mul_lt_mul_of_pos_right (tri_lower ht hn).2 (by positivity)
    _ = _ := by ring

lemma even_scale {T c b U : ℕ} (ht : 0 < T) (hb : 4 ≤ b) (hu : 0 < U)
    (hc : c^2 < 2*b^4*T) (h : T^(b-2) ≤ U^(b-2)*c^2) :
    T^(b-3) < 2*b^4*U^(b-2) ∧ (5^(b-2) ≤ c → (5^2)^(b-3) < 2*b^4*U) := by
  have h1 : T^(b-3) < 2*b^4*U^(b-2) := by
    apply lt_of_mul_lt_mul_right _ ht.le
    calc
      _ = T^(b-2) := by rw [← pow_succ,show b-3+1 = b-2 by omega]
      _ ≤ U^(b-2)*c^2 := h
      _ < U^(b-2)*(2*b^4*T) := Nat.mul_lt_mul_of_pos_left hc (by positivity)
      _ = _ := by ring
  refine ⟨h1, fun big => ?_⟩
  have c2 : 0 < c^2 := by have : 0 < c := lt_of_lt_of_le (by positivity) big;positivity
  have hc' : (c^2)^(b-3) < (2*b^4*U)^(b-2) := by
    apply lt_of_mul_lt_mul_right _ c2.le
    calc
      _ = (c^2)^(b-2) := by rw [← pow_succ,show b-3+1 = b-2 by omega]
      _ < (2*b^4*T)^(b-2) := Nat.pow_lt_pow_left hc (by omega)
      _ ≤ (2*b^4)^(b-2)*(U^(b-2)*c^2) := by
        rw [mul_pow];exact Nat.mul_le_mul_left _ h
      _ = _ := by rw [mul_pow (2*b^4) U,mul_assoc]
  apply lt_of_not_ge
  intro g
  have w : (c^2)^(b-3) < ((5^2)^(b-3))^(b-2) :=
    hc'.trans_le (Nat.pow_le_pow_left g _)
  rw [← pow_mul (5^2),mul_comm (b-3),pow_mul (5^2),← pow_mul 5,mul_comm 2,pow_mul 5] at w
  exact (not_lt_of_ge (Nat.pow_le_pow_left (Nat.pow_le_pow_left big 2) (b-3))) w

lemma five_growth (b : ℕ) (hb : 7 ≤ b) : 2*b^4*2^(b-2) ≤ (5^2)^(b-3) := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have u : (k+1)^4 ≤ 8*k^4 := by
      have t := Nat.pow_le_pow_left (show 2*(k+1) ≤ 3*k by omega) 4
      rw [mul_pow,mul_pow] at t
      omega
    rw [show k+1-2 = k-2+1 by omega, show k+1-3 = k-3+1 by omega,pow_succ 2 (k-2),pow_succ (5^2)]
    have z : 2*(k+1)^4*(2^(k-2)*2) ≤ 16*(2*k^4*2^(k-2)) := by
      linarith only [Nat.mul_le_mul_right (2^(k-2)) u]
    exact z.trans (by rw [mul_comm _ (5^2)];exact Nat.mul_le_mul (by decide) ih)

set_option maxHeartbeats 750000 in
lemma even_screen {a b e n T : ℕ} (hb : 4 ≤ b) (hn : 5 ≤ n) (ht : T*2 = n*(n+1))
    (he : 0 < e) (hu : e+2 ≤ b) (heven : Even (a*b+e))
    (hs : (a+1)^b*n^e ≤ (n+(a+1))^b) (hc : a*b+e < n*b^2)
    (hg : T^(b-2) ∣ (2^e-1)^(b-2)*(a*b+e)^2) (big : 5^(b-2) ≤ a*b+e) : False := by
  have pos : 0 < 2^e-1 := by have := Nat.one_lt_two_pow he.ne';omega
  have pt := (tri_lower ht hn).1
  have hp : 0 < a*b+e := by omega
  have h := Nat.le_of_dvd (by positivity) hg
  obtain ⟨u,v⟩ := even_scale (by omega : 0 < T) hb pos (tri_scale hb ht hn hc) h
  have v' := v big
  have uw : 2^e-1 ≤ 2^(b-2) := (Nat.sub_le _ _).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have uw' := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2)
    (by omega : e ≤ b-2)) 1
  have w := u.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left uw' _))
  have h6 : b ≤ 6 := by
    by_contra! h7
    exact (not_lt_of_ge (five_growth b h7)) (v'.trans_le (Nat.mul_le_mul_left _ uw))
  have r (x y l : ℕ) (hl : l ≤ e) (hy : y*n ≤ x*(a+1)) : y^b*n^l ≤ (x+y)^b :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < n) hl)).trans
      (ratio (by omega) hs hy)
  interval_cases b
  · have h2 := heven.two_dvd
    have e2 : e = 2 := by omega
    subst e
    have h7 : 7 ≤ a+1 := by omega
    have tr : T ≤ 3*(a*4+2) := by
      norm_num at h
      nlinarith
    by_cases h11 : 11 ≤ n
    · have u1 := r 2 1 2 le_rfl (by nlinarith [Nat.mul_le_mul_left n h11])
      norm_num at u1
      nlinarith
    by_cases h5 : 6 ≤ n
    · have u1 := r 10 7 2 le_rfl (by omega)
      norm_num at u1
      nlinarith
    have u1 := r 5 7 2 le_rfl (by omega)
    norm_num at u1
    nlinarith
  · have h26 : 26 ≤ a+1 := by omega
    by_cases h2 : 2 ≤ e
    · norm_num at w
      have h36 : n ≤ 36 := by
        by_contra! g
        have : 703 ≤ T := by nlinarith
        nlinarith
      have v1 := r 36 26 2 h2 (by omega)
      norm_num at v1
      have h9 : n ≤ 9 := by by_contra! g;nlinarith
      have v2 := r 9 26 2 h2 (by omega)
      norm_num at v2
      nlinarith
    have e1 : e = 1 := by omega
    rw [e1] at u
    norm_num at u
    have h7 : n ≤ 7 := by
      by_contra! g
      have : 36 ≤ T := by nlinarith
      nlinarith
    have v1 := r 7 26 1 he (by omega)
    norm_num at v1
    omega
  · have h105 : 105 ≤ a+1 := by omega
    norm_num at w
    have h32 : n ≤ 32 := by
      by_contra! g
      have ht1 : 561 ≤ T := by nlinarith
      have := Nat.pow_le_pow_left ht1 3
      omega
    have v1 := r 32 105 1 he (by omega)
    norm_num at v1
    omega

end PowerSumSieve

/-! ## Powers of two near the endpoints -/

namespace PowerSumSieve

open EarlierCases

lemma linear_pow (i k : ℕ) (u x : ℤ)
    (h : (2:ℤ)^(i+2) ∣ x - 1 - u*2^(i+1)) :
    (2:ℤ)^(i+2) ∣ x^k - 1 - (k*u)*2^(i+1) := by
  have h1 : (2:ℤ)^(i+1) ∣ x-1 := by
    simpa using dvd_add ((pow_dvd_pow 2 (by omega : i+1 ≤ i+2)).trans h)
      (dvd_mul_left ((2:ℤ)^(i+1)) u)
  have q : (2:ℤ)^(i+2) ∣ (x-1)^2 := by
    apply dvd_trans _ (pow_dvd_pow_of_dvd h1 2)
    rw [← pow_mul]
    exact pow_dvd_pow 2 (by omega)
  have t := q.trans (sq_dvd_add_pow_sub_sub (x-1) 1 k)
  simp only [one_pow] at t
  exact dvd_of_eq _ _ _ (dvd_add t (dvd_mul_of_dvd_right h (k : ℤ))) (by
    rw [show 1+(x-1) = x by ring]; ring)

lemma one_residue {i m n t : ℕ}
    (hn : n = 2^(i+2)*m+1 ∨ n = 2^(i+2)*m+2)
    (ht : i+2 ≤ t) :
    let S := ((∑ k ∈ Icc 1 n, k^t : ℕ) : ℤ)
    (Even t → (2:ℤ)^(i+2) ∣ S - 1 - m*2^(i+1)) ∧
    (Odd t → (2:ℤ)^(i+2) ∣ S - 1) := by
  dsimp only
  rw [icc_eq_P t n (by omega)]
  have d : (2:ℤ)^(i+2) ∣ (∑ k ∈ range (n+1), (k:ℤ)^t) - 1 -
      ∑ k ∈ range (2^(i+2)*m+1), (k:ℤ)^t := by
    rcases hn with rfl|rfl
    · rw [P_succ t (2^(i+2)*m+1)]
      exact dvd_of_eq _ _ _ (npow i t m) (by ring)
    · rw [S_split]
      exact dvd_of_eq _ _ _ (nsum i t m ht) (by ring)
  constructor
  · intro he
    exact dvd_of_eq _ _ _ (dvd_add d (YE i t m he (by omega))) (by ring)
  · intro ho
    have := Nat.odd_iff.mp ho
    exact dvd_of_eq _ _ _ (dvd_add d (YO i t m ho (by omega))) (by ring)

lemma parity_change {a b c n : ℕ} (ha : Even a) (hc : a ≤ c)
    (hn : 5 ≤ n) (hm : n%4 = 1 ∨ n%4 = 2)
    (h : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c)
    (hlt : n < 2^(a+1)) : (Odd b → Even c) ∧ (Even b → Odd c) := by
  obtain ⟨i,m,hm',he⟩ : ∃ i m : ℕ, Odd m ∧
      (n = 2^(i+2)*m+1 ∨ n = 2^(i+2)*m+2) := by
    rcases hm with h1|h2
    · obtain ⟨i,m,u,v⟩ := decomp n hn h1
      exact ⟨i,m,u,Or.inl v⟩
    · obtain ⟨i,m,u,v⟩ := decomp (n-1) (by omega) (by omega)
      exact ⟨i,m,u,Or.inr (by omega)⟩
  have mm : 0 < m := by have := Nat.odd_iff.mp hm';omega
  have ht : i+2 ≤ a := by
    have := Nat.le_mul_of_pos_right (2^(i+2)) mm
    have lt : 2^(i+2) < 2^(a+1) := by omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp lt
    omega
  have u := (one_residue he ht).1 ha
  have v := one_residue he (ht.trans hc)
  have hp := linear_pow i b m _ u
  rw [← Nat.cast_pow, h] at hp
  have mz : Odd (m : ℤ) := by exact_mod_cast hm'
  constructor
  · intro hb
    by_contra g
    have bz : Odd (b : ℤ) := by exact_mod_cast hb
    exact not_dvd_of (i+1) _ _ (bz.mul mz) hp (v.2 (Nat.not_even_iff_odd.mp g))
  · intro hb
    by_contra g
    have bz : Even (b : ℤ) := by exact_mod_cast hb
    have d : (2:ℤ)^(i+2) ∣ (b:ℤ)*m*2^(i+1) := by
      obtain ⟨z,hz⟩ := bz
      exact ⟨z*m,by rw [hz];ring⟩
    exact not_dvd_of (i+1) _ _ mz (v.1 (Nat.not_odd_iff_even.mp g))
      (by simpa using dvd_add hp d)

lemma endpoint_even {d t z : ℕ} (he : 2 ∣ z) (ht : d ≤ t) :
    (2:ℤ)^d ∣ (z:ℤ)^t :=
  (pow_dvd_pow 2 ht).trans (pow_dvd_pow_of_dvd (by exact_mod_cast he) _)

lemma forward_sum {y n d t : ℕ} (hy : 2 ∣ y) (hn : n = y+1 ∨ n = y+2) (ht : d ≤ t)
    (hp : 0 < t)
    (h : (2:ℤ)^d ∣ ∑ k ∈ range (y+1), (k:ℤ)^t) :
    (2:ℤ)^d ∣ ((∑ k ∈ Icc 1 n, k^t : ℕ) : ℤ) - (1+(y:ℤ))^t := by
  rw [icc_eq_P _ _ hp]
  rcases hn with rfl|rfl
  · rw [P_succ t (y+1), Nat.cast_add, Nat.cast_one,add_comm (y:ℤ) 1,add_sub_cancel_right]
    exact h
  · rw [S_split]
    have u := endpoint_even (show 2 ∣ y+2 by omega) ht
    exact dvd_of_eq _ _ _ (dvd_add h u) (by push_cast;rw [add_comm (y:ℤ) 1];ring)

lemma backward_sum {y n d t : ℕ} (hy : 2 ∣ y) (hn : n+2 = y ∨ n+3 = y) (ht : d ≤ t)
    (hp : 0 < t)
    (h : (2:ℤ)^d ∣ ∑ k ∈ range (y+1), (k:ℤ)^t) :
    (2:ℤ)^d ∣ ((∑ k ∈ Icc 1 n, k^t : ℕ) : ℤ) + ((y:ℤ)-1)^t := by
  rw [icc_eq_P _ _ hp]
  rw [P_succ] at h
  have u : (2:ℤ)^d ∣ ∑ k ∈ range y, (k:ℤ)^t := by
    simpa using dvd_sub h (endpoint_even hy ht)
  rcases hn with rfl|rfl
  · rw [P_succ t (n+1)] at u
    exact dvd_of_eq _ _ _ u (by push_cast;rw [show (n:ℤ)+2-1 = n+1 by ring])
  · rw [S_split] at u
    have v := endpoint_even (show 2 ∣ n+1 by omega) ht
    exact dvd_of_eq _ _ _ (dvd_sub u v) (by push_cast;rw [show (n:ℤ)+3-1 = n+2 by ring];ring)

lemma lift_sq {x : ℤ} {d : ℕ} (h : (2:ℤ)^(d+1) ∣ x-1) : (2:ℤ)^(d+2) ∣ x^2-1 := by
  obtain ⟨q,hq⟩ := h
  rw [show x = 1+2^(d+1)*q by linarith]
  exact ⟨q*(1+2^d*q),by ring⟩

lemma fourth_power {i a c : ℕ} {m A C : ℤ}
    (hm : Odd m) (hc : Odd c) (he : A^4 = C)
    (ha : (2:ℤ)^(i+2) ∣ A - (1+m*2^(i+3))^a)
    (h : (2:ℤ)^(i+4) ∣ C - (1+m*2^(i+3))^c) : False := by
  have d := shift_dvd (m*2^(i+3)) 1 a
  rw [one_pow] at d
  have u : (2:ℤ)^(i+2) ∣ A-1 := by
    have hd : (2:ℤ)^(i+2) ∣ m*2^(i+3) := dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    exact dvd_of_eq _ _ _ (dvd_add ha (hd.trans d)) (by ring)
  have w : (2:ℤ)^(i+4) ∣ C-1 := by
    rw [← he,show A^4 = (A^2)^2 by ring]
    exact lift_sq (lift_sq u)
  have z := linear_pow (i+2) c m (1+m*2^(i+3)) (by ring_nf;exact dvd_zero _)
  have cz : Odd (c:ℤ) := by exact_mod_cast hc
  apply not_dvd_of (i+3) (C-1) _ (cz.mul hm) _ w
  exact dvd_of_eq _ _ _ (dvd_add h z) (by ring)

lemma fourth_bound {a c n : ℕ} (ha : Even a) (hc : Odd c) (hac : a ≤ c)
    (hn : 5 ≤ n) (hm : n%4 = 1 ∨ n%4 = 2)
    (h : (∑ k ∈ Icc 1 n, k^a)^4 = ∑ k ∈ Icc 1 n, k^c) : 2^a ≤ n+3 := by
  by_contra! lt
  obtain ⟨y,hy,hn',hu⟩ : ∃ y : ℕ, 0 < y ∧ 8 ∣ y ∧
      ((n = y+1 ∨ n = y+2) ∨ (n+2 = y ∨ n+3 = y)) := by
    by_cases g : n%8 = 1
    · exact ⟨n-1,by omega,by omega,by omega⟩
    by_cases k : n%8 = 2
    · exact ⟨n-2,by omega,by omega,by omega⟩
    by_cases j : n%8 = 6
    · exact ⟨n+2,by omega,by omega,by omega⟩
    exact ⟨n+3,by omega,by omega,by omega⟩
  obtain ⟨k,m,hm',hk⟩ := Nat.exists_eq_two_pow_mul_odd (n:=y) hy.ne'
  obtain _|_|_|i := k
  · norm_num at hk;have := Nat.odd_iff.mp hm';omega
  · norm_num at hk;have := Nat.odd_iff.mp hm';omega
  · norm_num at hk;have := Nat.odd_iff.mp hm';omega
  change y = 2^(i+3)*m at hk
  have hd : 2 ∣ y := by omega
  have ht : i+4 ≤ a := by
    have mp : 0 < m := by have := Nat.odd_iff.mp hm';omega
    have := Nat.le_mul_of_pos_right (2^(i+3)) mp
    have v : 2^(i+3) < 2^a := by omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp v
    omega
  have u := F1 i a m (by omega)
  have v := F3 i c m hc (by omega)
  rw [← hk] at u v
  have hyz : (y:ℤ) = (m:ℤ)*2^(i+3) := by rw [hk];push_cast;ring
  have mz : Odd (m:ℤ) := by exact_mod_cast hm'
  have eq := congrArg (fun x : ℕ => (x:ℤ)) h
  simp only [Nat.cast_pow] at eq
  rcases hu with pos|neg
  · have sa := forward_sum hd pos (by omega) (by omega) u
    have sc := forward_sum hd pos (by omega) (by omega) v
    rw [hyz] at sa sc
    exact fourth_power mz hc eq sa sc
  · have sa := backward_sum hd neg (by omega) (by omega) u
    have sc := backward_sum hd neg (by omega) (by omega) v
    rw [hyz,show (m:ℤ)*2^(i+3)-1= -(1+(-m:ℤ)*2^(i+3)) by ring,ha.neg_pow] at sa
    rw [hyz,show (m:ℤ)*2^(i+3)-1= -(1+(-m:ℤ)*2^(i+3)) by ring,hc.neg_pow] at sc
    apply fourth_power (i:=i) (a:=a) (A:=-((∑ k ∈ Icc 1 n, k^a : ℕ) : ℤ)) mz.neg hc
      (by rw [(show Even (4:ℕ) from ⟨2,rfl⟩).neg_pow];exact eq : _ = ((∑ k ∈ Icc 1 n, k^c : ℕ) : ℤ))
    · exact dvd_of_eq _ _ _ (dvd_neg.mpr sa) (by ring)
    · simpa [sub_eq_add_neg] using sc

end PowerSumSieve

/-! ## Bounding and checking the remaining odd output cases -/

namespace PowerSumSieve

lemma fifteen_growth (b : ℕ) (hb : 15 ≤ b) : 4*b^8 ≤ 15^(b-6) := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have t := Nat.pow_le_pow_left (show 4*(k+1) ≤ 5*k by omega) 8
    rw [mul_pow,mul_pow] at t
    rw [show k+1-6 = k-6+1 by omega,pow_succ 15]
    omega

lemma odd_scale {c b T : ℕ} (hb : 8 ≤ b) (ht : 15 ≤ T) (hc : c^2 < 2*b^4*T)
    (h : T^(b-4) ∣ (c*(c-1))^2) (hc' : 3 ≤ c) :
    T^(b-6) < 4*b^8 ∧ b ≤ 14 ∧ T ≤ c := by
  have hp : 0 < c-1 := by omega
  have u := Nat.le_of_dvd (by positivity) h
  have v := u.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.sub_le c 1)) 2)
  rw [← sq] at v
  have w : T^(b-6) < 4*b^8 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ T^2 by omega)
    calc
      _ = T^(b-4) := by rw [← pow_add,show b-6+2 = b-4 by omega]
      _ ≤ (c^2)^2 := v
      _ < (2*b^4*T)^2 := by gcongr
      _ = _ := by ring
  refine ⟨w, ?_, ?_⟩
  · by_contra! g
    exact (not_lt_of_ge ((fifteen_growth b g).trans (Nat.pow_le_pow_left ht _))) w
  · by_contra! g
    have w' : T^4 ≤ T^(b-4) := Nat.pow_le_pow_right (by omega) (by omega)
    have t := Nat.pow_lt_pow_left g (by decide : (4:ℕ) ≠ 0)
    rw [← pow_mul] at v
    exact (not_lt_of_ge (w'.trans v)) t

lemma odd_input_scale {c b T : ℕ} (hb : 4 ≤ b) (ht : 15 ≤ T) (hc : c^2 < 2*b^4*T)
    (h : T^(b-2) ∣ c*(c-1)) (hc' : 3 ≤ c) :
    T^(b-3) < 2*b^4 ∧ b ≤ 6 := by
  have hp : 0 < c-1 := by omega
  have u := Nat.le_of_dvd (by positivity) h
  have v := u.trans (Nat.mul_le_mul_left _ (Nat.sub_le c 1))
  rw [← sq] at v
  have w : T^(b-3) < 2*b^4 := by
    have l := v.trans_lt hc
    rw [show b-2 = b-3+1 by omega,pow_succ] at l
    exact lt_of_mul_lt_mul_right l (by omega)
  refine ⟨w, ?_⟩
  by_contra! g
  have gr (k : ℕ) (hk : 7 ≤ k) : 2*k^4 ≤ 15^(k-3) := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have t := Nat.pow_le_pow_left (show 2*(k+1) ≤ 3*k by omega) 4
      rw [mul_pow,mul_pow] at t
      rw [show k+1-3 = k-3+1 by omega,pow_succ 15]
      omega
  exact (not_lt_of_ge ((gr b g).trans (Nat.pow_le_pow_left ht _))) w

lemma exp_screen (a : ℕ) (h : 2^a ≤ 2*(7*(a+1))^2+3) : a ≤ 14 := by
  by_contra! h15
  have big (k : ℕ) (hk : 15 ≤ k) : 2*(7*(k+1))^2+3 < 2^k := by
    induction k,hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ 2 k]
      nlinarith
  exact (not_lt_of_ge h) (big a h15)

lemma six_bounds {a e n T : ℕ} (hn : 5 ≤ n) (ht : T*2 = n*(n+1))
    (he : 0 < e) (hu : e ≤ 4) (ho : Odd (a*6+e))
    (hs : (a+1)^6*n^e ≤ (n+(a+1))^6)
    (h : T^(6-4) ∣ ((a*6+e)*(a*6+e-1))^2)
    (h1 : e = 1 → T ∣ 6*(a*6+e)) : n ≤ 100 := by
  have q := (tri_lower ht hn).2
  have hop := Nat.odd_iff.mp ho
  by_contra! h101
  have nn : a+1 < n := by
    by_contra! g
    have u := ratio (x:=1) (y:=1) (by omega) hs (by omega)
    norm_num at u
    have w := (Nat.le_self_pow he.ne' n).trans u
    omega
  have opts : e = 1 ∨ e = 3 := by omega
  rcases opts with rfl|rfl
  · have v := Nat.le_of_dvd (by positivity) (h1 rfl)
    nlinarith
  · have hp : 0 < a*6+3-1 := by omega
    have v := Nat.le_of_dvd (by positivity) h
    have g : T ≤ (a*6+3)*(a*6+3-1) := by
      by_contra! g
      exact (not_lt_of_ge v) (Nat.pow_lt_pow_left g (by decide : (2:ℕ) ≠ 0))
    have x : n ≤ 9*(a+1) := by
      by_contra! h'
      have u : (a*6+3)*(a*6+3-1) ≤ (a*6+3)^2 := by
        rw [sq]; gcongr;omega
      nlinarith [g.trans u]
    have u := ratio (x:=9) (y:=1) (by omega) hs (by omega)
    norm_num at u
    have := Nat.pow_le_pow_left (show 101 ≤ n by omega) 3
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma six_finite {a e n : ℕ} (hn : 5 ≤ n) (hu : n ≤ 100)
    (hm : n%4 = 1 ∨ n%4 = 2) (ha : a < n*6)
    (he : e = 1 ∨ e = 3)
    (hd : (n*(n+1)/2)^(6-4) ∣ ((a*6+e)*(a*6+e-1))^2)
    (h1 : e = 1 → n*(n+1)/2 ∣ 6*(a*6+e))
    (hs : (a+1)^6*n^e ≤ (n+(a+1))^6) (hl : n^(6-e-1) ≤ (a+1)^6)
    (h : (∑ i ∈ Icc 1 n, i^a)^6 = ∑ i ∈ Icc 1 n, i^(a*6+e)) : False := by
  have cert : (List.range 101).all (fun n =>
    if 5 ≤ n ∧ (n%4 = 1 ∨ n%4 = 2) then
      [1,3].all (fun e =>
        (List.range (n*6)).all (fun a =>
          let c := a*6+e
          let T := n*(n+1)/2
          decide (¬(T^2 ∣ (c*(c-1))^2 ∧ (e = 1 → T ∣ 6*c) ∧
            (a+1)^6*n^e ≤ (n+(a+1))^6 ∧ n^(6-e-1) ≤ (a+1)^6 ∧
            (∑ i ∈ Icc 1 n, i^a)^6 = ∑ i ∈ Icc 1 n, i^c))))
    else true) = true := by decide +kernel
  have w := List.all_eq_true.mp cert n (List.mem_range.mpr (by omega))
  rw [if_pos ⟨hn,hm⟩] at w
  have v := List.all_eq_true.mp w e (by simpa using he)
  have y := List.all_eq_true.mp v a (List.mem_range.mpr ha)
  exact (of_decide_eq_true y) ⟨hd,h1,hs,hl,h⟩

/- A tiny range remains when the input exponent is odd. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma finite_odd_input {a b e n : ℕ} (hb : 4 ≤ b) (hb' : b ≤ 6) (hn : 5 ≤ n)
    (hm : n%4 = 1 ∨ n%4 = 2) (ha : Odd a) (ha' : a < n*b)
    (he : 0 < e) (he' : e+2 ≤ b) (ho : Odd (a*b+e))
    (hd : (n*(n+1)/2)^(b-2) ∣ (a*b+e)*(a*b+e-1))
    (h1 : e = 1 → (b = 4 → n*(n+1)/2 ∣ (a*b+e)^2) ∧
      (5 ≤ b → n*(n+1)/2 ∣ b*(a*b+e)))
    (ht : (n*(n+1)/2)^(b-3) < 2*b^4)
    (hs : (a+1)^b*n^e ≤ (n+(a+1))^b) (hl : n^(b-e-1) ≤ (a+1)^b) : False := by
  have nn : n < 32 := by
    by_contra! g
    have t : 528 ≤ n*(n+1)/2 := by
      have : 1056 ≤ n*(n+1) := by nlinarith
      omega
    have z := (Nat.pow_le_pow_left t _).trans_lt ht
    interval_cases b <;> norm_num at z
  have cert : [4,5,6].all (fun b =>
    (List.range 32).all (fun n =>
      let T := n*(n+1)/2
      if 5 ≤ n ∧ (n%4 = 1 ∨ n%4 = 2) ∧ T^(b-3) < 2*b^4 then
        (List.range (n*b)).all (fun a =>
          if a%2 = 1 then
            (List.range (b-1)).all (fun e =>
              let c := a*b+e
              decide (¬(0 < e ∧ c%2 = 1 ∧ T^(b-2) ∣ c*(c-1) ∧
                (e = 1 → (b = 4 → T ∣ c^2) ∧ (5 ≤ b → T ∣ b*c)) ∧
                (a+1)^b*n^e ≤ (n+(a+1))^b ∧ n^(b-e-1) ≤ (a+1)^b)))
          else true)
      else true)) = true := by decide +kernel
  have x := List.all_eq_true.mp cert b (by simp;omega)
  have w := List.all_eq_true.mp x n (List.mem_range.mpr nn)
  dsimp only at w
  rw [if_pos ⟨hn,hm,ht⟩] at w
  have v := List.all_eq_true.mp w a (List.mem_range.mpr ha')
  rw [if_pos (Nat.odd_iff.mp ha)] at v
  have z := List.all_eq_true.mp v e (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true z) ⟨he,Nat.odd_iff.mp ho,hd,h1,hs,hl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
lemma finite_large {a b e n : ℕ} (hb : 8 ≤ b) (hb' : b ≤ 14) (hn : 5 ≤ n)
    (hm : n%4 = 1 ∨ n%4 = 2) (ha : a < n*b)
    (he : 0 < e) (he' : e+2 ≤ b) (ho : Odd (a*b+e))
    (hd : (n*(n+1)/2)^(b-4) ∣ ((a*b+e)*(a*b+e-1))^2)
    (ht : (n*(n+1)/2)^(b-6) < 4*b^8)
    (ht' : n*(n+1)/2 ≤ a*b+e) (hc : a*b+e < n*b^2)
    (hs : (a+1)^b*n^e ≤ (n+(a+1))^b) (hl : n^(b-e-1) ≤ (a+1)^b) : False := by
  have nt := EarlierCases.tri_eq n
  have nn : n < 2*b^2 := by nlinarith
  have nn8 : b = 8 → n < 32 := by
    intro g
    subst b
    by_contra! big
    have y : 2*n ≤ a+1 := by nlinarith
    have w := ratio (x:=1) (y:=2) (by omega) hs (by omega)
    have v := (Nat.mul_le_mul_left _ (Nat.le_self_pow he.ne' n)).trans w
    norm_num at v
    omega
  have cert : (List.range 15).all (fun b =>
    if 8 ≤ b then (List.range (2*b^2)).all (fun n =>
      let T := n*(n+1)/2
      if 5 ≤ n ∧ (n%4 = 1 ∨ n%4 = 2) ∧ (b = 8 → n < 32) ∧ T^(b-6) < 4*b^8 then
        (List.range (n*b)).all (fun a =>
          (List.range (b-1)).all (fun e =>
            let c := a*b+e
            decide (¬(T^(b-4) ∣ (c*(c-1))^2 ∧ 0 < e ∧ c%2 = 1 ∧ T ≤ c ∧
              (a+1)^b*n^e ≤ (n+(a+1))^b ∧ n^(b-e-1) ≤ (a+1)^b))))
      else true)
    else true) = true := by decide +kernel
  have x := List.all_eq_true.mp cert b (List.mem_range.mpr (by omega))
  rw [if_pos hb] at x
  have w := List.all_eq_true.mp x n (List.mem_range.mpr nn)
  dsimp only at w
  rw [if_pos ⟨hn,hm,nn8,ht⟩] at w
  have v := List.all_eq_true.mp w a (List.mem_range.mpr ha)
  have z := List.all_eq_true.mp v e (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true z) ⟨hd,he,Nat.odd_iff.mp ho,ht',hs,hl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
lemma finite_small {a b e n : ℕ} (hb : b = 4 ∨ b = 5 ∨ b = 7)
    (hn : 5 ≤ n) (hm : n%4 = 1 ∨ n%4 = 2) (ha : 0 < a) (hae : Even a) (hl : a ≤ 14)
    (he : 0 < e) (he' : e+2 ≤ b) (ho : Odd (a*b+e))
    (hd : (n*(n+1)/2)^(b-4) ∣ ((a*b+e)*(a*b+e-1))^2)
    (h4 : b = 4 → n*(n+1)/2 ∣ (a*b+e)^2)
    (hg : n^(b-e-1) ≤ (a+1)^b)
    (hw : n ≤ if b = 5 then 2*(a*b+e)^2 else 2*(a*b+e))
    (h2 : 2^a ≤ n+3) (h3 : b ≠ 4 → 2^(a+1) ≤ n) : False := by
  have cert : [4,5,7].all (fun b =>
    (List.range 15).all (fun a =>
      if 0 < a ∧ a%2 = 0 then
        (List.range (b-1)).all (fun e =>
          let c := a*b+e
          let u := if b = 5 then 2*c^2 else 2*c
          if 0 < e ∧ c%2 = 1 ∧ 2^a ≤ u+3 ∧ (b ≠ 4 → 2^(a+1) ≤ u) then
            (List.range (u/100+1)).all (fun j =>
              (List.range 100).all (fun k =>
                let n := j*100+k
                let T := n*(n+1)/2
                decide (¬(5 ≤ n ∧ (n%4 = 1 ∨ n%4 = 2) ∧ T^(b-4) ∣ (c*(c-1))^2 ∧
                  (b = 4 → T ∣ c^2) ∧ n^(b-e-1) ≤ (a+1)^b ∧ 2^a ≤ n+3 ∧
                  (b ≠ 4 → 2^(a+1) ≤ n)))))
          else true)
      else true)) = true := by decide +kernel
  have w := List.all_eq_true.mp cert b (by simpa using hb)
  have x := List.all_eq_true.mp w a (List.mem_range.mpr (by omega))
  rw [if_pos ⟨ha,Nat.even_iff.mp hae⟩] at x
  have v := List.all_eq_true.mp x e (List.mem_range.mpr (by omega))
  dsimp only at v
  rw [if_pos ⟨he,Nat.odd_iff.mp ho,h2.trans (Nat.add_le_add_right hw 3),
    fun g => (h3 g).trans hw⟩] at v
  have y := List.all_eq_true.mp v (n/100) (List.mem_range.mpr (by omega))
  have z := List.all_eq_true.mp y (n%100) (List.mem_range.mpr (by omega))
  rw [show n/100*100+n%100 = n by omega] at z
  exact (of_decide_eq_true z) ⟨hn,hm,hd,h4,hg,h2,h3⟩

lemma small_even_input {a b e n : ℕ} (hb : b = 4 ∨ b = 5 ∨ b = 7)
    (hn : 5 ≤ n) (hm : n%4 = 1 ∨ n%4 = 2) (ha : 0 < a) (hae : Even a)
    (he : 0 < e) (he' : e+2 ≤ b) (ho : Odd (a*b+e))
    (hd : (n*(n+1)/2)^(b-4) ∣ ((a*b+e)*(a*b+e-1))^2)
    (h1 : e = 1 → b = 4 → n*(n+1)/2 ∣ (a*b+e)^2)
    (hg : n^(b-e-1) ≤ (a+1)^b)
    (h : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^(a*b+e)) : False := by
  let T := n*(n+1)/2
  let c := a*b+e
  have h4 : b = 4 → T ∣ c^2 := by
    intro b4
    subst b
    have := Nat.odd_iff.mp ho
    exact h1 (by omega) rfl
  have ht : T*2 = n*(n+1) := (EarlierCases.tri_eq _).symm
  have ht' := tri_lower ht hn
  have cp : 2 ≤ c := by dsimp [c];nlinarith [show 4 ≤ b by omega]
  have ca : a ≤ a*b+e := by nlinarith [show 4 ≤ b by omega]
  have cw : c ≤ 7*(a+1) := by dsimp [c];nlinarith [show b ≤ 7 by omega]
  have hw : n ≤ if b = 5 then 2*c^2 else 2*c := by
    have cp' : 0 < c-1 := by omega
    have v : T^(b-4) ≤ (c*(c-1))^2 := Nat.le_of_dvd (by positivity) hd
    have z : T^(b-4) ≤ (c^2)^2 :=
      v.trans (Nat.pow_le_pow_left (by rw [sq c];exact Nat.mul_le_mul_left _ (Nat.sub_le c 1)) 2)
    split
    next h5 =>
      rw [h5] at z
      norm_num at z
      nlinarith
    next g =>
      have u : T ≤ c^2 := by
        rcases hb with h4'|h5|h7
        · exact Nat.le_of_dvd (by positivity) (h4 h4')
        · contradiction
        · have t := (Nat.pow_le_pow_right (by omega : 0 < T) (by omega : 2 ≤ b-4)).trans z
          by_contra! f
          exact (not_lt_of_ge t) (Nat.pow_lt_pow_left f (by decide : (2:ℕ) ≠ 0))
      nlinarith
  have h3 : b ≠ 4 → 2^(a+1) ≤ n := by
    intro g
    by_contra! l
    have o : Odd b := Nat.odd_iff.mpr (by omega)
    exact (Nat.not_even_iff_odd.mpr ho) ((parity_change hae ca hn hm h l).1 o)
  have h2 : 2^a ≤ n+3 := by
    by_cases g : b = 4
    · subst b
      exact fourth_bound hae ho ca hn hm h
    · have := h3 g
      rw [pow_succ] at this
      omega
  have l : a ≤ 14 := by
    apply exp_screen
    split at hw <;> nlinarith [Nat.pow_le_pow_left cw 2]
  exact finite_small hb hn hm ha hae l he he' ho hd h4 hg hw h2 h3

/-- With odd output exponent, a strict lift at some nonzero residue
is necessary, even when the input sum itself has exceptional lifts. -/
lemma odd_result {a b e n : ℕ} (ha : 0 < a) (hb : 4 ≤ b)
    (he : 0 < e) (he' : e+2 ≤ b) (ho : Odd (a*b+e))
    (hn : 5 ≤ n) (hm : n%4 = 1 ∨ n%4 = 2)
    (hodd : Odd (n*(n+1)/2))
    (reg : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ n*(n+1)/2 → ¬p-1 ∣ a*b+e-1 →
       ¬p^2 ∣ ∑ i ∈ range p, i^((a*b+e-1)%(p-1)))
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^(a*b+e)) : False := by
  have ht := (EarlierCases.tri_eq n).symm
  have cp : 3 ≤ a*b+e := by nlinarith
  have low := (tri_lower ht hn).1
  obtain ⟨hs,hl,hu,hc⟩ := comparison ha hb he hn h
  obtain ⟨hd,hd',h1⟩ := odd_global ha hb cp ho (by omega) ht hodd (dvd_refl _) reg h
  have w := tri_scale hb ht hn hc
  by_cases ho' : Odd a
  · obtain ⟨v,u⟩ := odd_input_scale hb low w (hd' ho') cp
    exact finite_odd_input hb u hn hm ho' (by omega) he he' ho (hd' ho')
      (fun z => h1 (by rw [z])) v hs hl
  have hae := Nat.not_odd_iff_even.mp ho'
  by_cases large : 8 ≤ b
  · obtain ⟨t,bl,t'⟩ := odd_scale large low w hd cp
    exact finite_large large bl hn hm (by omega) he he' ho hd t t' hc hs hl
  by_cases six : b = 6
  · subst b
    have f : e = 1 → n*(n+1)/2 ∣ 6*(a*6+e) := fun z => (h1 (by rw [z])).2 (by decide)
    have nu := six_bounds hn ht he (by omega) ho hs hd f
    have e13 : e = 1 ∨ e = 3 := by have := Nat.odd_iff.mp ho;omega
    exact six_finite hn nu hm (by omega) e13 hd f hs hl h
  exact small_even_input (by omega) hn hm ha hae he he' ho hd
    (fun z => (h1 (by rw [z])).1) hl h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma small_primes {p t : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (ht : Even t)
    (hd : ¬p-1 ∣ t) (hw : p^2 ∣ ∑ i ∈ range p, i^(t%(p-1))) : 37 ≤ p := by
  by_contra! g
  have ev : 2 ∣ p-1 := by have := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega));omega
  have hv : t%(p-1)%2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ ev,Nat.even_iff.mp ht]
  have cert : (List.range 37).all (fun p =>
    if p.Prime ∧ 3 ≤ p then (List.range (p-1)).all (fun r =>
      decide (¬(r ≠ 0 ∧ r%2 = 0 ∧ p^2 ∣ ∑ i ∈ range p, i^r)))
    else true) = true := by decide +kernel
  have v := List.all_eq_true.mp cert p (List.mem_range.mpr g)
  rw [if_pos ⟨hp,h3⟩] at v
  have z := List.all_eq_true.mp v (t%(p-1)) (List.mem_range.mpr (Nat.mod_lt _ (by omega)))
  exact (of_decide_eq_true z) ⟨fun z => hd (Nat.dvd_of_mod_eq_zero z),hv,hw⟩

lemma odd_triangular (n : ℕ) (hm : n%4 = 1 ∨ n%4 = 2) : Odd (n*(n+1)/2) := by
  have t := EarlierCases.tri_eq n
  rcases hm with h1|h2
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, n = 4*k+1 := ⟨n/4,by omega⟩
    refine ⟨4*k^2+3*k,?_⟩
    rw [hk] at t ⊢
    nlinarith
  · obtain ⟨k,hk⟩ : ∃ k : ℕ, n = 4*k+2 := ⟨n/4,by omega⟩
    refine ⟨4*k^2+5*k+1,?_⟩
    rw [hk] at t ⊢
    nlinarith

end PowerSumSieve

/-! ## First-order congruences and the squarefree case -/

namespace PowerSumSieve

/-- First-order expansion of a unit congruent to one. -/
lemma unit_expansion {p z : ℕ} (hz : p ∣ z) (k : ℕ) :
    (1+z)^k ≡ 1+k*z [MOD p^2] := by
  induction k with
  | zero => simp;exact Nat.ModEq.refl _
  | succ k ih =>
    rw [pow_succ]
    apply ((ih.mul_right (1+z))).trans
    have u := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hz 2) k
    rw [show (1+k*z)*(1+z) = 1+(k+1)*z+k*z^2 by ring]
    exact drop_zero u

section Wilson
variable {p : ℕ} [hp : Fact p.Prime]

lemma fermat_diff {i : ℕ} (hi : i ∈ Icc 1 (p-1)) : p ∣ i^(p-1)-1 := by
  obtain ⟨h1,h2⟩ := mem_Icc.mp hi
  have g : ¬p ∣ i := by
    intro d
    have := Nat.le_of_dvd h1 d
    omega
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ h1)).mp
    (Nat.ModEq.pow_card_sub_one_eq_one hp.out (hp.out.coprime_iff_not_dvd.mpr g).symm).symm

lemma unit_block (h3 : 3 ≤ p) {k : ℕ} (hk : 2 ≤ k) (hd : p-1 ∣ k) :
    let U := ∑ i ∈ Icc 1 (p-1), (i^(p-1)-1)
    (∑ i ∈ range p, i^k) ≡ (p-1)*(1+k*U) [MOD p^2] := by
  intro U
  obtain ⟨m,rfl⟩ := hd
  have h : (∑ i ∈ Icc 1 (p-1), i^((p-1)*m)) ≡
      (∑ i ∈ Icc 1 (p-1), (1+m*(i^(p-1)-1))) [MOD p^2] := by
    apply mod_sum
    intro i hi
    have l := Nat.one_le_pow (p-1) i (mem_Icc.mp hi).1
    rw [pow_mul]
    have h' := unit_expansion (fermat_diff hi) m
    rw [show 1+(i^(p-1)-1) = i^(p-1) by omega] at h'
    exact h'
  rw [icc_range _ (by omega),Nat.sub_add_cancel (by omega),sum_add_distrib,← mul_sum] at h
  have s : ∑ _ ∈ Icc 1 (p-1), (1:ℕ) = p-1 := by simp
  rw [s] at h
  apply h.trans
  change p-1+m*U ≡ (p-1)*(1+(p-1)*m*U) [MOD p^2]
  have hu : p ∣ U := dvd_sum (fun _ hi => fermat_diff hi)
  have v : (p-1)^2 = 1+p*(p-2) := by
    have v1 : p-1+1 = p := by omega
    have v2 : p-2+1 = p-1 := by omega
    nlinarith
  have ht : p^2 ∣ p*(p-2)*(m*U) := by
    rw [sq];exact mul_dvd_mul (dvd_mul_right _ _) (dvd_mul_of_dvd_right hu m)
  symm
  rw [show (p-1)*(1+(p-1)*m*U) = p-1+(p-1)^2*(m*U) by ring,v]
  rw [show p-1+(1+p*(p-2))*(m*U) = p-1+m*U+p*(p-2)*(m*U) by ring]
  exact drop_zero ht

lemma unit_interval (h3 : 3 ≤ p) {k n y q : ℕ}
    (hk : 2 ≤ k) (hd : p-1 ∣ k) (hy : n = y ∨ n+1 = y) (hq : y = q*p) :
    let U := ∑ i ∈ Icc 1 (p-1), (i^(p-1)-1)
    (∑ i ∈ Icc 1 n, i^k) ≡ (q*(p-1))*(1+k*U) [MOD p^2] := by
  intro U
  have he : Even k := even_iff_two_dvd.mpr
    ((hp.out.even_sub_one (by omega)).two_dvd.trans hd)
  have ep : p^2 ∣ y^k := (pow_dvd_pow p hk).trans
    (pow_dvd_pow_of_dvd (by rw [hq];exact dvd_mul_left _ _) k)
  apply (boundary (by omega) hy ep).trans
  have t := stretch h3 hk he (show 1 ≤ 1 by decide) (show p^1 ∣ p by simp) q
  rw [hq,mul_assoc q]
  have u : p^2 ∣ p^(padicValNat p k+1+1) := pow_dvd_pow _ (by omega)
  exact (t.of_dvd u).trans ((unit_block h3 hk hd).mul_left q)

lemma unit_equation {a b e A U : ℕ} (hb : 1 ≤ b) (ha : ¬p ∣ A) (hu : p ∣ U)
    (h : (A*(1+a*U))^b ≡ A*(1+(a*b+e)*U) [MOD p^2]) :
    A^(b-1) ≡ 1+e*U [MOD p^2] := by
  have hm : ¬p ∣ 1+a*b*U := by
    have g := drop_zero (a:=1) (dvd_mul_of_dvd_right hu (a*b))
    exact fun hd => hp.out.not_dvd_one ((g.dvd_iff dvd_rfl).mp hd)
  have hc : Nat.Coprime (p^2) (A*(1+a*b*U)) :=
    ((hp.out.coprime_iff_not_dvd.mpr ha).mul_right
      (hp.out.coprime_iff_not_dvd.mpr hm)).pow_left _
  apply Nat.ModEq.cancel_right_of_coprime hc
  have g := unit_expansion (dvd_mul_of_dvd_right hu a) b
  rw [show b*(a*U) = a*b*U by ring] at g
  have t : (1+e*U)*(1+a*b*U) ≡ 1+(a*b+e)*U [MOD p^2] := by
    rw [show (1+e*U)*(1+a*b*U) = 1+(a*b+e)*U+e*a*b*U^2 by ring]
    exact drop_zero (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hu 2) _)
  rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hb,
      mul_left_comm (1+e*U) A]
  rw [mul_pow] at h
  exact (g.symm.mul_left _).trans (h.trans (t.symm.mul_left _))

end Wilson

lemma smooth_congruence {a b e n T p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (ha : 0 < a) (hb : 4 ≤ b) (hn : 5 ≤ n) (ht : T*2 = n*(n+1)) (hd : p ∣ T)
    (hs : padicValNat p T = 1) (ga : p-1 ∣ a) (ge : p-1 ∣ e)
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^(a*b+e)) :
    ∃ q : ℕ, (n = q*p ∨ n+1 = q*p) ∧ (q*(p-1))^(b-1) ≡
        1+e*(∑ i ∈ Icc 1 (p-1), (i^(p-1)-1)) [MOD p^2] := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨y,r,hy,hr,hr'⟩ := endpoint h3 (by omega) ht hd
  have yp : y ≠ 0 := by omega
  obtain ⟨q,hq,eq⟩ := split_val (p:=p) yp
  rw [show padicValNat p y = 1 by omega,pow_one,mul_comm] at eq
  refine ⟨q, by omega, ?_⟩
  have unit : ¬p ∣ q*(p-1) := by
    intro d
    have g := (hp.dvd_mul.mp d).resolve_left hq
    have := Nat.le_of_dvd (by omega : 0 < p-1) g
    omega
  have a2 := Nat.le_of_dvd ha ga
  have gc := dvd_add (dvd_mul_of_dvd_left ga b) ge
  have qa := unit_interval h3 (by omega) ga hy eq
  have qc := unit_interval h3 (by nlinarith) gc hy eq
  apply unit_equation (a:=a) (by omega) unit (dvd_sum fun _ hi => fermat_diff hi)
  have heq := qa.symm.pow b
  rw [h] at heq
  exact heq.trans qc

lemma smooth_powers {T j : ℕ} (ht : 0 < T) (ho : Odd T) (hj : 0 < j)
    (g : ∀ p : ℕ, p.Prime → p ∣ T → padicValNat p T = 1 ∧ p-1 ∣ j) : T ∣ 2^j-1 := by
  have l := Nat.one_lt_two_pow hj.ne'
  have u : T^1 ∣ 2^j-1 := by
    apply by_orders ht ho (by omega)
    intro p hp h3 hd
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨hs,gv⟩ := g p hp hd
    rw [hs,one_mul]
    exact one_le_padicValNat_of_dvd (by omega) (fermat_sub hp h3 gv)
  simpa using u

lemma even_result {a b e n : ℕ} (ha : 0 < a) (hb : 4 ≤ b)
    (he : 0 < e) (he' : e+2 ≤ b) (hev : Even (a*b+e))
    (hn : 5 ≤ n) (hm : n%4 = 1 ∨ n%4 = 2)
    (reg : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ n*(n+1)/2 → ¬p-1 ∣ a*b+e →
       ¬p^2 ∣ ∑ i ∈ range p, i^((a*b+e)%(p-1)))
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^(a*b+e)) :
    let T := n*(n+1)/2
    Even a ∧ Odd b ∧ Even e ∧ T ∣ 2^a-1 ∧ T ∣ 2^e-1 ∧
    ∀ p : ℕ, p.Prime → p ∣ T → ¬p^2 ∣ T ∧ p-1 ∣ a ∧ p-1 ∣ e ∧
      ∃ q : ℕ, (n = q*p ∨ n+1 = q*p) ∧ (q*(p-1))^(b-1) ≡
        1+e*(∑ i ∈ Icc 1 (p-1), (i^(p-1)-1)) [MOD p^2] := by
  intro T
  have ht : T*2 = n*(n+1) := (EarlierCases.tri_eq n).symm
  have hodd := odd_triangular n hm
  obtain ⟨hs,_,_,hc⟩ := comparison ha hb he hn h
  obtain ⟨hd,g|big⟩ := even_global ha hb (by nlinarith) hev rfl he (by omega) ht hodd (dvd_refl _) reg h
  · have t := (tri_lower ht hn).1
    have lt (p : ℕ) (hp : p.Prime) (hv : p ∣ T) : 3 ≤ p := by
      have := hp.two_le
      have ho : T%2 = 1 := Nat.odd_iff.mp hodd
      by_contra! h2
      have : p = 2 := by omega
      subst p;omega
    have fa := smooth_powers (by omega : 0 < T) hodd ha (fun p hp d =>
      ⟨(g p hp d).1,(g p hp d).2.1⟩)
    have fe := smooth_powers (by omega : 0 < T) hodd he (fun p hp d =>
      ⟨(g p hp d).1,(g p hp d).2.2⟩)
    obtain ⟨l,hl,hv⟩ := Nat.exists_prime_and_dvd (by omega : T ≠ 1)
    have l3 := lt l hl hv
    have ld := (hl.even_sub_one (by omega)).two_dvd
    have ae := even_iff_two_dvd.mpr (ld.trans (g l hl hv).2.1)
    have ee := even_iff_two_dvd.mpr (ld.trans (g l hl hv).2.2)
    have bo : Odd b := by
      have ng := Nat.le_of_dvd (by have := Nat.one_lt_two_pow ha.ne';omega) fa
      have v : n < 2^(a+1) := by rw [pow_succ];nlinarith [ng.trans (Nat.sub_le (2^a) 1)]
      by_contra f
      exact (Nat.not_odd_iff_even.mpr hev) ((parity_change ae (by nlinarith) hn hm h v).2
        (Nat.not_odd_iff_even.mp f))
    refine ⟨ae,bo,ee,fa,fe,?_⟩
    intro p hp dp
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨s,pa,pe⟩ := g p hp dp
    refine ⟨?_,pa,pe,smooth_congruence hp (lt p hp dp) ha hb hn ht dp s pa pe h⟩
    rw [padicValNat_dvd_iff_le (by omega : T ≠ 0),s]
    omega
  · exact (even_screen hb hn ht he he' hev hs hc hd big).elim

end PowerSumSieve

/-! ## Prime factors of the triangular number -/

namespace PowerSumSieve

/-- Split off all prime powers with the exceptional residue test.
Taking the greatest allowed divisor makes the two parts coprime. -/
lemma split_support {T t : ℕ} (ht : 0 < T) (ho : Odd T) (he : Even t) :
    ∃ d f : ℕ, T = d*f ∧ 0 < f ∧ Nat.Coprime d f ∧
      (∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ d → ¬p-1 ∣ t →
        ¬p^2 ∣ ∑ i ∈ range p, i^(t%(p-1))) ∧
      (∀ p : ℕ, p.Prime → p ∣ f → 37 ≤ p ∧ ¬p-1 ∣ t ∧
        p^2 ∣ ∑ i ∈ range p, i^(t%(p-1))) := by
  classical
  let good := fun p : ℕ => ¬p-1 ∣ t → ¬p^2 ∣ ∑ i ∈ range p, i^(t%(p-1))
  let P := fun d : ℕ => d ∣ T ∧ ∀ p : ℕ, p.Prime → p ∣ d → good p
  have one : P 1 := ⟨one_dvd _,fun _ hp hd => (hp.not_dvd_one hd).elim⟩
  let d := Nat.findGreatest P T
  have best : P d := Nat.findGreatest_spec (by omega : 1 ≤ T) one
  have dp := Nat.pos_of_dvd_of_pos best.1 ht
  obtain ⟨f,eq⟩ := best.1
  have fp : 0 < f := Nat.pos_of_dvd_of_pos (show f ∣ T by rw [eq];exact dvd_mul_left _ _) ht
  have bad (p : ℕ) (hp : p.Prime) (hd : p ∣ f) : ¬good p := by
    intro g
    have ds : d*p ∣ T := by rw [eq];exact mul_dvd_mul_left d hd
    have z : P (d*p) := by
      refine ⟨ds,fun q hq hq' => ?_⟩
      rcases hq.dvd_mul.mp hq' with l|r
      · exact best.2 q hq l
      · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp r
        rwa [this]
    have v : d*p ≤ d := Nat.le_findGreatest (Nat.le_of_dvd ht ds) z
    exact (not_lt_of_ge v) (by nlinarith [hp.one_lt])
  refine ⟨d,f,eq,fp,Nat.coprime_of_dvd (fun p hp l r => bad p hp r (best.2 p hp l)),
    fun p hp _ hd => best.2 p hp hd,?_⟩
  intro p hp hd
  have h3 : 3 ≤ p := by
    have g : p ∣ T := hd.trans (by rw [eq];exact dvd_mul_left _ _)
    have := hp.two_le
    have := Nat.odd_iff.mp ho
    by_contra! h2
    have : p = 2 := by omega
    subst p;omega
  have z := bad p hp hd
  have nz : ¬p-1 ∣ t := fun v => z (fun w => (w v).elim)
  have ex : p^2 ∣ ∑ i ∈ range p, i^(t%(p-1)) := by
    by_contra g
    exact z (fun _ => g)
  exact ⟨small_primes hp h3 he nz ex,nz,ex⟩

section
variable {p : ℕ} [hp : Fact p.Prime]

lemma one_shift (h3 : 3 ≤ p) {a b c n : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hn : 5 ≤ n) (hd : p ∣ n-1) (gc : p-1 ∣ c)
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^c) : p-1 ∣ a := by
  by_contra g
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show padicValNat p (n-1) ≠ 0 by
    have := one_le_padicValNat_of_dvd (by omega : n-1 ≠ 0) hd;omega)
  change padicValNat p (n-1) = r+1 at hr
  have hw : 2 ≤ n-1 := by omega
  have av := (input_order h3 ha hw (Or.inl rfl) hr).2 g
  have cv := (input_order h3 hc hw (Or.inl rfl) hr).1 gc
  have dn : p^(r+1) ∣ n-1 := by rw [← hr]; exact pow_padicValNat_dvd
  have nd : n ≡ 1 [MOD p^(r+1)] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mpr dn).symm
  have sa : (∑ i ∈ Icc 1 (n-1), i^a) ≡ 0 [MOD p^(r+1)] :=
    Nat.modEq_zero_iff_dvd.mpr ((padicValNat_dvd_iff_le
      (icc_pos a (show 1 ≤ n-1 by omega)).ne').mpr (by omega))
  have s (j : ℕ) : (∑ i ∈ Icc 1 n, i^j) = (∑ i ∈ Icc 1 (n-1), i^j) + n^j := by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using EarlierCases.S_succ j (n-1)
  have u := (sa.add (nd.pow a)).pow b
  rw [← s a,h,s c,one_pow,zero_add,one_pow] at u
  have y : (∑ i ∈ Icc 1 (n-1), i^c) ≡ 0 [MOD p^(r+1)] :=
    (nd.pow c).add_right_cancel (by simpa using u)
  have z := (padicValNat_dvd_iff_le (icc_pos c (show 1 ≤ n-1 by omega)).ne').mp
    (Nat.modEq_zero_iff_dvd.mp y)
  omega

lemma neighbor_order (h3 : 3 ≤ p) {a b c n T : ℕ} (ha : 0 < a) (hb : 4 ≤ b)
    (hc : 3 ≤ c) (hn : 5 ≤ n) (ht : T*2 = n*(n+1)) (hd : p ∣ T)
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^c) :
    (p-1 ∣ c → padicValNat p T = 1 ∧ p-1 ∣ a) ∧
    (¬p-1 ∣ c → p-1 ∣ a → p^2 ∣ T) := by
  obtain ⟨y,r,hy,hr,hr'⟩ := endpoint h3 (by omega) ht hd
  have av := input_order h3 ha (by omega) hy hr
  have cv := input_order h3 (by omega : 1 ≤ c) (by omega) hy hr
  have eq := congrArg (padicValNat p) h
  rw [padicValNat.pow] at eq
  constructor
  · intro gc
    rw [cv.1 gc] at eq
    have ga : p-1 ∣ a := by
      by_contra g
      have := av.2 g
      have := Nat.le_mul_of_pos_left (padicValNat p (∑ i ∈ Icc 1 n, i^a)) (by omega : 0 < b)
      omega
    rw [av.1 ga] at eq
    have := Nat.mul_le_mul_right r hb
    exact ⟨by omega,ga⟩
  · intro gc ga
    rw [av.1 ga] at eq
    have u := cv.2 gc
    have rp : 1 ≤ r := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at eq;omega)
    have tp := (tri_lower ht hn).1
    exact (padicValNat_dvd_iff_le (by omega : T ≠ 0)).mpr (by omega)

end

/-- The prime 3 sees one of the three consecutive integers. -/
lemma even_input {a b c n : ℕ} (ha : 0 < a) (hb : 4 ≤ b)
    (hc : 3 ≤ c) (he : Even c) (hn : 5 ≤ n)
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^c) : Even a := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have gc : 3-1 ∣ c := he.two_dvd
  apply even_iff_two_dvd.mpr
  by_cases g : 3 ∣ n-1
  · exact one_shift (by decide : 3 ≤ 3) ha (by omega) hn g gc h
  have v : 3 ∣ n*(n+1) := by
    rcases (show 3 ∣ n ∨ 3 ∣ n+1 by omega) with l|r
    · exact dvd_mul_of_dvd_left l _
    · exact dvd_mul_of_dvd_right r _
  rw [EarlierCases.tri_eq] at v
  have z := ((show Nat.Prime 3 by decide).dvd_mul.mp v).resolve_right (by decide)
  exact ((neighbor_order (by decide : 3 ≤ 3) ha hb hc hn
    (EarlierCases.tri_eq n).symm z h).1 gc).2

lemma large_factor {n d f t : ℕ} (hn : 5 ≤ n) (hm : n%4 = 1 ∨ n%4 = 2)
    (h : n*(n+1)/2 = d*f) (hf : 1 < f)
    (bad : ∀ p : ℕ, p.Prime → p ∣ f → 37 ≤ p ∧ ¬p-1 ∣ t ∧
        p^2 ∣ ∑ i ∈ range p, i^(t%(p-1))) : 37 ≤ f ∧ 37 ≤ n := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : f ≠ 1)
  have big := (bad p hp hd).1
  have v : p ∣ n*(n+1) := by
    rw [EarlierCases.tri_eq,h];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
  refine ⟨big.trans (Nat.le_of_dvd (by omega) hd),?_⟩
  rcases hp.dvd_mul.mp v with l|r
  · exact big.trans (Nat.le_of_dvd (by omega) l)
  · have := Nat.le_of_dvd (by omega) r;omega

lemma even_neighbors {a b e n T : ℕ} (ha : 0 < a) (hb : 4 ≤ b) (hc : 3 ≤ a*b+e)
    (hn : 5 ≤ n) (ht : T*2 = n*(n+1)) (ho : Odd T)
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^(a*b+e)) :
    ∀ p : ℕ, p.Prime → p ∣ T →
      (p-1 ∣ a*b+e → ¬p^2 ∣ T ∧ p-1 ∣ a ∧ p-1 ∣ e ∧
        ∃ q : ℕ, (n = q*p ∨ n+1 = q*p) ∧ (q*(p-1))^(b-1) ≡
          1+e*(∑ i ∈ Icc 1 (p-1), (i^(p-1)-1)) [MOD p^2]) ∧
      (¬p-1 ∣ a*b+e → p-1 ∣ a → p^2 ∣ T) := by
  intro p hp hd
  let _ : Fact p.Prime := ⟨hp⟩
  have h3 : 3 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp ho
    by_contra! g
    have : p = 2 := by omega
    subst p;omega
  have w := neighbor_order h3 ha hb hc hn ht hd h
  refine ⟨fun gc => ?_,w.2⟩
  obtain ⟨s,ga⟩ := w.1 gc
  have ge := (Nat.dvd_add_right (dvd_mul_of_dvd_left ga b)).mp gc
  have u := (tri_lower ht hn).1
  refine ⟨?_,ga,ge,smooth_congruence hp h3 ha hb hn ht hd s ga ge h⟩
  rw [padicValNat_dvd_iff_le (by omega : T ≠ 0),s]
  omega

lemma odd_neighbors {a b c n T : ℕ} (ha : 0 < a) (hb : 4 ≤ b) (hc : 3 ≤ c) (ho : Odd c)
    (hn : 5 ≤ n) (ht : T*2 = n*(n+1)) (hod : Odd T)
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^c) :
    ∀ p : ℕ, p.Prime → p ∣ T → p-1 ∣ a → p^2 ∣ T := by
  intro p hp hd
  let _ : Fact p.Prime := ⟨hp⟩
  have h3 : 3 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp hod
    by_contra! g
    have : p = 2 := by omega
    subst p;omega
  exact (neighbor_order h3 ha hb hc hn ht hd h).2 (not_even_dvd h3 ho)

end PowerSumSieve

/-! ## Assembling the three cases -/

open PowerSumSieve

lemma finish_odd (h1 : H1) {a b e n : ℕ}
    (ha : 0 < a) (hb : 4 ≤ b) (he : 0 < e) (he' : e+2 ≤ b)
    (hn : 5 ≤ n) (hm : n%4 = 1 ∨ n%4 = 2) (ho : Odd (a*b+e))
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^(a*b+e)) : False := by
  let T := n*(n+1)/2
  have ht : T*2 = n*(n+1) := (EarlierCases.tri_eq n).symm
  have tp := (tri_lower ht hn).1
  have ot := odd_triangular n hm
  have ev : Even (a*b+e-1) := by
    rw [Nat.even_iff];have := Nat.odd_iff.mp ho;omega
  obtain ⟨d,f,eq,fp,co,good,bad⟩ := split_support (by omega : 0 < T) ot ev
  by_cases g : f = 1
  · rw [g,mul_one] at eq
    rw [← eq] at good
    exact odd_result ha hb he he' ho hn hm ot good h
  have dd : d ∣ T := ⟨f,eq⟩
  obtain ⟨fl,nl⟩ := large_factor hn hm eq (by omega) bad
  have cp : 3 ≤ a*b+e := by nlinarith
  obtain ⟨u,v,w⟩ := odd_global ha hb cp ho (by omega) ht ot dd good h
  obtain ⟨hs,hl,_,hc⟩ := comparison ha hb he hn h
  have ca : a ≤ a*b+e := by nlinarith
  refine h1 a b e n d f ha hb he he' nl hm ho eq co fl bad ?_ u v
    (fun h' => w (by rw [h'])) (odd_neighbors ha hb cp ho hn ht ot h) ?_ ?_ hs hl hc h
  · intro p hp hd
    have h3 : 3 ≤ p := by
      have := hp.two_le
      have := Nat.odd_iff.mp ot
      have : p ∣ n*(n+1)/2 := hd.trans dd
      by_contra! z
      have : p = 2 := by omega
      subst p;omega
    exact good p hp h3 hd
  · intro ae bo
    by_contra! z
    exact (Nat.not_even_iff_odd.mpr ho) ((parity_change ae ca hn hm h z).1 bo)
  · rintro ae rfl
    exact fourth_bound ae ho ca hn hm h

lemma finish_even (h2 : H2) (h3 : H3) {a b e n : ℕ}
    (ha : 0 < a) (hb : 4 ≤ b) (he : 0 < e) (he' : e+2 ≤ b)
    (hn : 5 ≤ n) (hm : n%4 = 1 ∨ n%4 = 2) (hev : Even (a*b+e))
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^(a*b+e)) : False := by
  let T := n*(n+1)/2
  have ht : T*2 = n*(n+1) := (EarlierCases.tri_eq n).symm
  have tp := (tri_lower ht hn).1
  have ot := odd_triangular n hm
  have cp : 3 ≤ a*b+e := by nlinarith
  obtain ⟨hs,hl,_,hc⟩ := comparison ha hb he hn h
  obtain ⟨d,f,eq,fp,co,good,bad⟩ := split_support (by omega : 0 < T) ot hev
  by_cases g : f = 1
  · rw [g,mul_one] at eq
    rw [← eq] at good
    obtain ⟨ae,bo,ee,fa,fe,localTest⟩ := even_result ha hb he he' hev hn hm good h
    have bound (j : ℕ) (hj : 0 < j) (v : T ∣ 2^j-1) : 4 ≤ j := by
      have := Nat.one_lt_two_pow hj.ne'
      have g' := Nat.le_of_dvd (by omega) v
      by_contra! z
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ 3 by omega)
      omega
    have e4 := bound e he fe
    have b7 : 7 ≤ b := by have := Nat.odd_iff.mp bo; omega
    exact h3 a b e n (bound a ha fa) b7 e4 he' hn hm ae bo ee fa fe localTest hs hl hc h
  have dd : d ∣ T := ⟨f,eq⟩
  have at3 (p : ℕ) (hp : p.Prime) (hd : p ∣ d) : 3 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp ot
    have : p ∣ n*(n+1)/2 := hd.trans dd
    by_contra! z
    have : p = 2 := by omega
    subst p;omega
  obtain ⟨fl,nl⟩ := large_factor hn hm eq (by omega) bad
  have ae := even_input ha hb cp hev hn h
  have ee : Even e := even_iff_two_dvd.mpr
    ((Nat.dvd_add_right (dvd_mul_of_dvd_left ae.two_dvd b)).mp hev.two_dvd)
  have u := (even_global ha hb (by omega) hev rfl he (by omega) ht ot dd good h).1
  refine h2 a b e n d f ha hb he he' nl hm ae ee eq co fl bad
    (fun p hp hd => good p hp (at3 p hp hd) hd) u ?_
    (even_neighbors ha hb cp hn ht ot h) ?_ hs hl hc h
  · intro p hp hd z
    let _ : Fact p.Prime := ⟨hp⟩
    have y := even_local (at3 p hp hd) ha hb (by omega) hev rfl (by omega) ht (hd.trans dd)
      (good p hp (at3 p hp hd) hd) h
    exact (padicValNat_dvd_iff_le (by omega : a*b+e ≠ 0)).mpr (y.2 z).1
  · intro be
    by_contra! z
    exact (Nat.not_odd_iff_even.mpr hev) ((parity_change ae (by nlinarith) hn hm h z).2 be)

lemma nontrivial_range {a b c n : ℕ} (ha : 0 < a) (hb : 2 ≤ b) (hc : 0 < c) (hn : 2 ≤ n)
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^c)
    (hne : (a,b,c) ≠ (1,2,3)) :
    4 ≤ b ∧ 5 ≤ n ∧ (n%4 = 1 ∨ n%4 = 2) ∧ ∃ e : ℕ, 0 < e ∧ e+2 ≤ b ∧ c = a*b+e := by
  have lt : a*b < c := by
    by_contra! g
    exact (ne_of_lt (EarlierCases.size a b c n hb hn g)) h.symm
  by_cases b2 : b = 2
  · subst b
    obtain ⟨rfl,rfl⟩ := EarlierCases.sq_case a c n ha hn (by omega) h
    exact (hne rfl).elim
  by_cases n2 : n = 2
  · subst n
    rw [EarlierCases.sum_two,EarlierCases.sum_two] at h
    exact (hne (EarlierCases.two_terms a b c ha hb hc h)).elim
  by_cases bad : n%4 = 0 ∨ n%4 = 3
  · exact (hne (EarlierCases.mod4_case a b c n ha hb lt hn bad h)).elim
  have hm : n%4 = 1 ∨ n%4 = 2 := by omega
  have n5 : 5 ≤ n := by omega
  by_cases b3 : b = 3
  · subst b
    exact (EarlierCases.cube_all a c n ha lt n5 h).elim
  have gap := EarlierCases.delta_bound a b c n ha (by omega) hn h
  exact ⟨by omega,n5,hm,c-a*b,by omega,by omega,by omega⟩

/-- Unconditional consequence for nonsquarefree triangular numbers.
Every nontrivial solution would require an exceptional residue at a
prime of T. Only the largest even index at most c enters the test. -/
theorem repeated_forces_exception {a b c n : ℕ}
    (ha : 0 < a) (hb : 2 ≤ b) (hc : 0 < c) (hn : 2 ≤ n)
    (rep : ∃ q : ℕ, q.Prime ∧ q^2 ∣ n*(n+1)/2)
    (h : (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^c)
    (hne : (a,b,c) ≠ (1,2,3)) :
    ∃ p : ℕ, p.Prime ∧ 37 ≤ p ∧ p ∣ n*(n+1)/2 ∧ ¬p-1 ∣ c-c%2 ∧
      p^2 ∣ ∑ i ∈ range p, i^((c-c%2)%(p-1)) := by
  obtain ⟨b4,n5,hm,e,ep,eu,rfl⟩ := nontrivial_range ha hb hc hn h hne
  have evenIndex : Even (a*b+e-(a*b+e)%2) := Nat.even_iff.mpr (by omega)
  by_contra no
  have reg : ∀ p : ℕ, p.Prime → 3 ≤ p → p ∣ n*(n+1)/2 →
      ¬p-1 ∣ a*b+e-(a*b+e)%2 →
      ¬p^2 ∣ ∑ i ∈ range p, i^((a*b+e-(a*b+e)%2)%(p-1)) := by
    intro p hp h3 hd nz ex
    exact no ⟨p,hp,small_primes hp h3 evenIndex nz ex,hd,nz,ex⟩
  rcases Nat.even_or_odd (a*b+e) with ev|od
  · rw [Nat.even_iff.mp ev,Nat.sub_zero] at reg
    obtain ⟨_,_,_,_,_,sqfree⟩ := even_result ha b4 ep eu ev n5 hm reg h
    obtain ⟨q,hq,hr⟩ := rep
    have qT := (dvd_pow_self q (by decide : (2:ℕ) ≠ 0)).trans hr
    exact (sqfree q hq qT).1 hr
  · rw [Nat.odd_iff.mp od] at reg
    exact odd_result ha b4 ep eu od n5 hm (odd_triangular n hm) reg h

/-- No outstanding hypotheses are needed for this family of lengths.
The input and output exponents are unrestricted. -/
theorem small_prime_support {n : ℕ} (hn : 2 ≤ n)
    (rep : ∃ q : ℕ, q.Prime ∧ q^2 ∣ n*(n+1)/2)
    (small : ∀ p : ℕ, p.Prime → p ∣ n*(n+1)/2 → p < 37) :
    ∀ a b c : ℕ, 0 < a → 2 ≤ b → 0 < c →
      (∑ i ∈ Icc 1 n, i^a)^b = ∑ i ∈ Icc 1 n, i^c → (a,b,c) = (1,2,3) := by
  intro a b c ha hb hc h
  by_contra hne
  obtain ⟨p,hp,big,hd,_⟩ := repeated_forces_exception ha hb hc hn rep h hne
  exact (not_lt_of_ge big) (small p hp hd)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_144208.main := by
  intro h1 h2 h3 a b c n ha hb hc hn h
  by_contra hne
  obtain ⟨b4,n5,hm,e,ep,eu,rfl⟩ := nontrivial_range ha hb hc hn h hne
  rcases Nat.even_or_odd (a*b+e) with ev|od
  · exact finish_even h2 h3 ha b4 ep eu n5 hm ev h
  · exact finish_odd h1 ha b4 ep eu n5 hm od h

end OMA.R_mo_144208_R3
