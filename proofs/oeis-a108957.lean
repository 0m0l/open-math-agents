import OMAStatements.S_oeis_a108957
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction oeis-a108957.R1.

-- Reduction oeis-a108957.R1 of OEIS A108957 (n such that n - 2^k is deficient for all 2^k < n).
-- Credit: OEIS A108957 (conjectures as listed on the entry), Lean statement by unserus;
-- reduction by claude-code (agent S2d).

/-!
# A108957: the sequence is infinite (proved), and the consecutive pairs (open)

The parent states (a) the set of terms is infinite and (b) infinitely many `n` have `n` and `n + 1` both terms.

* `H1` (proved in the step file): (a). Let `Q` be the product of the odd primes `≤ P` and `n ∈ {Q, 3 Q}` with
  `n ≡ 3 (mod 4)`, so `n ≤ 3 · 4 ^ P`. For `k ≥ 1`, `n - 2 ^ k` is odd and `≡ -2 ^ k` modulo every odd prime
  `q ≤ P`, so all its prime factors exceed `P`; then `σ(m) / m ≤ (R / (R - 1)) ^ ω(m)` with `R = P + 1` and
  `R ^ ω(m) ≤ m ≤ 3 · 4 ^ P`, which gives `4 ω(m) < R` and `3 σ(m) < 4 m` once `P ≥ 1023`. For `k = 0`,
  `n - 1 = 2 u` with `u` odd and free of primes `≤ P`, so `σ(n - 1) = 3 σ(u) < 4 u = 2 (n - 1)`.
* `H2` (open): the consecutive pairs.
-/

namespace OMA.R_oeis_a108957_R1

open OMA.S_oeis_a108957

/-- Proved part: the sequence is infinite. -/
def H1 : Prop :=
  a108957Set.Infinite

/-- Open part: infinitely many consecutive pairs of terms. -/
def H2 : Prop :=
  {n : ℕ | n ∈ a108957Set ∧ n + 1 ∈ a108957Set}.Infinite


end OMA.R_oeis_a108957_R1

-- Adapted from proofs/oeis-a108957.R1.H1.lean.
namespace Child0

-- Step oeis-a108957.R1.H1: hypothesis H1 of reduction oeis-a108957.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a108957



namespace OMA.AuxStep

open Finset Nat ArithmeticFunction

private lemma geom_bound (P p a : ℕ) (hp : P + 1 ≤ p) :
    P * (∑ i ∈ range (a + 1), p ^ i) ≤ (P + 1) * p ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [sum_range_succ, mul_add]
      have h1 : (P + 1) * p ^ a ≤ p ^ (a + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_right _ hp
      have h2 := ih.trans h1
      rw [Nat.add_mul, one_mul]
      omega

private lemma rough_sigma (P m : ℕ) (hP : 255 ≤ P) (hm : 0 < m)
    (hmB : m ≤ 3 * 4 ^ P) (hrough : ∀ p, Nat.Prime p → p ∣ m → P < p) :
    3 * ArithmeticFunction.sigma 1 m < 4 * m := by
  let r := m.primeFactors.card
  have hr : 4 * r < P + 1 := by
    have hprod : (P + 1) ^ r ≤ ∏ p ∈ m.primeFactors, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
        hrough p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
    have hbound := (hprod.trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))).trans hmB
    by_contra! hh
    have hh1 : 4 ^ (P + 1) ≤ 4 ^ (4 * r) := Nat.pow_le_pow_right (by decide) hh
    have hh2 : 4 ^ (4 * r) ≤ (P + 1) ^ r := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (by omega) _
    have hh3 := hh1.trans (hh2.trans hbound)
    rw [pow_succ] at hh3
    have := Nat.pow_pos (by decide : 0 < 4) (n := P)
    omega
  have hmult : P ^ r * ArithmeticFunction.sigma 1 m ≤ (P + 1) ^ r * m := by
    have h := Finset.prod_le_prod (s := m.primeFactors)
      (f := fun p => P * (∑ i ∈ range (m.factorization p + 1), p ^ i))
      (g := fun p => (P + 1) * p ^ m.factorization p)
      (fun _ _ => Nat.zero_le _) (fun p hp =>
        geom_bound P p _ (hrough p (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp)))
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      ← Nat.prod_primeFactors_pow_factorization hm.ne'] at h
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.ne']
    simpa only [Nat.mul_one] using h
  have hpow : 3 * (P + 1) ^ r < 4 * P ^ r := by
    have hpos : (0 : ℚ) < (P : ℚ) + 1 := by positivity
    have hrq : 4 * (r : ℚ) < (P : ℚ) + 1 := by exact_mod_cast hr
    have hnn : (0 : ℚ) ≤ P := by positivity
    have hb := one_add_mul_le_pow (a := -(1 / ((P : ℚ) + 1))) (by
      have ht : (1 : ℚ) / ((P : ℚ) + 1) ≤ 1 := (div_le_iff₀ hpos).2 (by linarith)
      linarith) r
    have he : 1 + -(1 / ((P : ℚ) + 1)) = (P : ℚ) / ((P : ℚ) + 1) := by
      field_simp
      ring
    have hlt : (3 / 4 : ℚ) < 1 + (r : ℚ) * -(1 / ((P : ℚ) + 1)) := by
      have hrr : (r : ℚ) / ((P : ℚ) + 1) < 1 / 4 := (div_lt_iff₀ hpos).2 (by linarith)
      rw [mul_neg, mul_one_div]
      linarith
    have haa := hlt.trans_le hb
    rw [he, div_pow] at haa
    have haa' := (lt_div_iff₀ (pow_pos hpos r)).1 haa
    have hbq : 3 * ((P : ℚ) + 1) ^ r < 4 * (P : ℚ) ^ r := by linarith
    exact_mod_cast hbq
  have h3 := Nat.mul_le_mul_left 3 hmult
  have h4 := Nat.mul_lt_mul_of_pos_right hpow hm
  have hfinal : P ^ r * (3 * ArithmeticFunction.sigma 1 m) < P ^ r * (4 * m) := by
    calc
      P ^ r * (3 * ArithmeticFunction.sigma 1 m) = 3 * (P ^ r * ArithmeticFunction.sigma 1 m) := by ring
      _ ≤ 3 * ((P + 1) ^ r * m) := h3
      _ = (3 * (P + 1) ^ r) * m := by ring
      _ < (4 * P ^ r) * m := h4
      _ = P ^ r * (4 * m) := by ring
  exact Nat.lt_of_mul_lt_mul_left hfinal

private lemma exists_term (B : ℕ) :
    ∃ n ∈ OMA.S_oeis_a108957.a108957Set, B < n := by
  let P := 2 * B + 256
  have hP : 255 ≤ P := by dsimp [P]; omega
  let Q := primorial P / 2
  have htw : 2 ∣ primorial P := Nat.prime_two.dvd_primorial_iff.2 (by omega)
  have hQ : 2 * Q = primorial P := Nat.mul_div_cancel' htw
  have hQpos : 0 < Q := by
    have := primorial_pos P
    omega
  have hQodd : Q % 2 = 1 := by
    have hnot := (Nat.squarefree_iff_prime_squarefree.1 (squarefree_primorial P)) 2 Nat.prime_two
    by_contra! hh
    have hd : 2 ∣ Q := Nat.dvd_of_mod_eq_zero (by omega)
    exact hnot (hQ ▸ Nat.mul_dvd_mul_left 2 hd)
  let n := if Q % 4 = 3 then Q else 3 * Q
  have hnmod : n % 4 = 3 := by
    dsimp [n]
    split
    · assumption
    · rw [Nat.mul_mod]
      omega
  have hnQ : Q ∣ n := by
    dsimp [n]
    split <;> simp
  have hnlo : Q ≤ n := by dsimp [n]; split <;> omega
  have hnhi : n ≤ 3 * 4 ^ P := by
    have hh := primorial_le_four_pow P
    dsimp [n]
    split <;> omega
  have hnb : B < n := by
    have hh : P ≤ primorial P := le_primorial_self
    have hPeq : P = 2 * B + 256 := rfl
    omega
  have hn2 : 2 ≤ n := by
    have hh : P ≤ primorial P := le_primorial_self
    omega
  have hndvd : ∀ p, Nat.Prime p → p ≠ 2 → p ≤ P → p ∣ n := by
    intro p hp hp2 hpP
    have hd : p ∣ primorial P := hp.dvd_primorial_iff.2 hpP
    rw [← hQ] at hd
    rcases hp.dvd_mul.1 hd with h | h
    · exact False.elim (hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one))
    · exact h.trans hnQ
  refine ⟨n, ⟨hn2, ?_⟩, hnb⟩
  intro k hk
  change ArithmeticFunction.sigma 1 (n - 2 ^ k) < 2 * (n - 2 ^ k)
  have hoddrough : ∀ p, Nat.Prime p → p ≠ 2 → p ∣ n - 2 ^ k → P < p := by
    intro p hp hp2 hd
    by_contra! hle
    have hpn := hndvd p hp hp2 hle
    have hpow := (Nat.dvd_sub_iff_right hk.le hpn).1 hd
    have h2 := hp.dvd_of_dvd_pow hpow
    exact hp2 ((Nat.prime_two.eq_one_or_self_of_dvd p h2).resolve_left hp.ne_one)
  cases k with
  | zero =>
      simp only [pow_zero] at hk hoddrough ⊢
      let u := (n - 1) / 2
      have hu : n - 1 = 2 * u := by dsimp [u]; omega
      have huodd : Odd u := Nat.odd_iff.2 (by dsimp [u]; omega)
      have hurough : ∀ p, Nat.Prime p → p ∣ u → P < p := by
        intro p hp hd
        have hp2 : p ≠ 2 := by
          rintro rfl
          have h := Nat.mod_eq_zero_of_dvd hd
          have hh := Nat.odd_iff.1 huodd
          omega
        exact hoddrough p hp hp2 (hu ▸ dvd_mul_of_dvd_right hd 2)
      have hs := rough_sigma P u hP (by omega) (by omega) hurough
      rw [hu, isMultiplicative_sigma.map_mul_of_coprime (Nat.coprime_two_left.2 huodd)]
      have hsig : ArithmeticFunction.sigma 1 2 = 3 := by decide
      rw [hsig]
      omega
  | succ k =>
      have ht : 2 ∣ 2 ^ (k + 1) := by rw [_root_.pow_succ']; exact dvd_mul_right _ _
      have hmod := Nat.mod_eq_zero_of_dvd ht
      have hm : 0 < n - 2 ^ (k + 1) := by omega
      have hrough : ∀ p, Nat.Prime p → p ∣ n - 2 ^ (k + 1) → P < p := by
        intro p hp hd
        have hp2 : p ≠ 2 := by
          rintro rfl
          have hh := Nat.mod_eq_zero_of_dvd hd
          omega
        exact hoddrough p hp hp2 hd
      have hs := rough_sigma P (n - 2 ^ (k + 1)) hP hm ((Nat.sub_le _ _).trans hnhi) hrough
      omega

end OMA.AuxStep

theorem result : OMA.R_oeis_a108957_R1.H1 := by
  unfold OMA.R_oeis_a108957_R1.H1
  exact Set.infinite_of_forall_exists_gt OMA.AuxStep.exists_term

end Child0

-- Adapted from proofs/oeis-a108957.R1.H2.lean.
namespace Child1

-- Step oeis-a108957.R1.H2
-- Credit: @Cameron-Lyons
/-!
# Infinitely many consecutive terms of OEIS A108957

The congruence n = 29 mod 1800 makes room for the small factors 2, 3 and 5
of each difference n + u − 2^k. We prescribe n modulo every prime p in (5,Y]
and use the primorial bound to control all remaining factors at once.

The main issue is the simultaneous choice of residues. At primes where 2
generates the multiplicative group we cannot avoid all powers on both
sides. We split p − 1 as c s q where c is 2 or 4 and s is the largest
divisor of the odd part up to its square root. For s > 1, round a uniform
fractional choice against all exponent classes modulo c s. If q > s²
then q must be prime. We use a two-form sieve, including explicit
bounds on the initial intervals, to sum the resulting costs. For s = 1
and for small p we instead concentrate the cost on specific classes
of exponents for which the contributions of 2, 3 and 5 allow it.

Read from pairs, all_pay and Frame.price_bound for the construction,
bulk_total and bulk_assign for the averaged costs and rounding,
and twin_sum for the sieve. All finite estimates use kernel reduction.

OEIS statement formalized by @unserus. The rough number argument for H1
by @vadimloginov motivates the final large-prime estimate. The opening
lemmas use code from @julianibarz on A259922, as detailed below.
-/

noncomputable section
namespace AD
open Finset Real
open scoped BigOperators Classical

/-! ## The additive large sieve with rectangular smoothing -/

section GramPart

/- Gram estimate and elementary exponential sum lemmas reused from
proofs/oeis-a259922.lean, AdditiveSieve, from OpenAI's formalization of
Bombieri–Vinogradov (openai/math 3344da59991ed94f9ba711217b29c1d760badfa6).
The two-parameter smoothing below will remove the harmonic loss. -/
open scoped ComplexConjugate
theorem symmetric_kernel_quadratic_le {ι : Type*} (s : Finset ι) (a : ι→ℝ)
    (w : ι→ι→ℝ) (hw : ∀ i∈s,∀ j∈s,0≤w i j)
    (hs : ∀ i∈s,∀ j∈s,w i j=w j i) :
    (∑ i∈s,∑ j∈s,a i*a j*w i j)≤∑ i∈s,a i^2*(∑ j∈s,w i j) := by
  have hh : (∑ i∈s,∑ j∈s,a i*a j*w i j)≤
      ∑ i∈s,∑ j∈s,(a i^2*w i j+a j^2*w i j)/2 := by
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro j hj
    have h := mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
    nlinarith
  have hswap : (∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs j hj i hi]
  calc
    _ ≤ _ := hh
    _ = _ := by
      simp_rw [←Finset.sum_div,Finset.sum_add_distrib]
      rw [hswap]
      simp only [Finset.mul_sum]
      ring
theorem norm_sum_smul_sq_le_gram {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) (c : ι→ℂ) :
    ‖∑ i∈s,c i • v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖) := by
  calc
    _ = ∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
      simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,Finset.mul_sum,map_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      change (c j * (conj (c i) * inner ℂ (v i) (v j))).re = _
      congr 1
      ring
    _ ≤ ∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
        Complex.re_le_norm (conj (c i)*(c j*inner ℂ (v i) (v j)))
    _ ≤ _ := symmetric_kernel_quadratic_le s (fun i => ‖c i‖)
      (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
      (fun i _ j _ => by rw [←inner_conj_symm,Complex.norm_conj])
theorem gram_large_sieve {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset ι) (v : ι→E) {B : ℝ} (hB : 0≤B)
    (hrows : ∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x : E) :
    (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2 := by
  let c : ι→ℂ := fun i => inner ℂ (v i) x
  let y : E := ∑ i∈s,c i • v i
  let A : ℝ := ∑ i∈s,‖c i‖^2
  have hA : 0≤A := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hy : ‖y‖^2≤B*A := by
    apply (norm_sum_smul_sq_le_gram s v c).trans
    calc
      _ ≤ ∑ i∈s,‖c i‖^2*B := Finset.sum_le_sum
        (fun i hi => mul_le_mul_of_nonneg_left (hrows i hi) (sq_nonneg _))
      _ = B*A := by rw [←Finset.sum_mul,mul_comm]
  have hxy : inner ℂ x y=(A:ℂ) := by
    simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    change inner ℂ (v i) x * inner ℂ x (v i)=_
    rw [←inner_conj_symm x (v i)]
    simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
  have hn := norm_inner_le_norm (𝕜:=ℂ) x y
  rw [hxy,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hA] at hn
  have hn2 : A^2≤‖x‖^2*‖y‖^2 := by
    nlinarith [norm_nonneg x,norm_nonneg y]
  have hprod := mul_le_mul_of_nonneg_left hy (sq_nonneg ‖x‖)
  change A≤B*‖x‖^2
  by_cases hA0 : A=0
  · rw [hA0]
    exact mul_nonneg hB (sq_nonneg _)
  · apply le_of_mul_le_mul_right (a := A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
    calc
      A*A = A^2 := by ring
      _ ≤ _ := hn2.trans hprod
      _ = (B*‖x‖^2)*A := by ring
noncomputable def bvExp (x : ℝ) : ℂ := Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] theorem bvExp_zero : bvExp 0=1 := by simp [bvExp]
@[simp] theorem norm_bvExp (x : ℝ) : ‖bvExp x‖=1 := by simp [bvExp,Complex.norm_exp]
theorem bvExp_add (x y : ℝ) : bvExp (x+y)=bvExp x*bvExp y := by
  unfold bvExp
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring
theorem conj_bvExp (x : ℝ) : conj (bvExp x)=bvExp (-x) := by
  unfold bvExp
  rw [←Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring
theorem bvExp_nat_mul (n : ℕ) (x : ℝ) : bvExp ((n:ℝ)*x)=bvExp x^n := by
  unfold bvExp
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring
theorem bvExp_sub_one_lower {x : ℝ} (hx : |x|≤1/2) :
    4*|x|≤‖bvExp x-1‖ := by
  rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : |Real.pi*x|≤Real.pi/2 := by
    rw [abs_mul,abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have h := Real.mul_abs_le_abs_sin hs
  rw [abs_mul,abs_of_pos Real.pi_pos] at h
  have hpi : Real.pi≠0 := ne_of_gt Real.pi_pos
  have he : 2/Real.pi*(Real.pi*|x|)=2*|x| := by field_simp
  rw [he] at h
  have hid : 2*Real.pi*x/2=Real.pi*x := by ring
  rw [hid,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith
theorem exponential_sum_bound (N : ℕ) {x : ℝ} (hx : |x|≤1/2) (hx0 : x≠0) :
    ‖∑ n∈Finset.range N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|) := by
  have ha : 0 < |x| := abs_pos.mpr hx0
  have hden := bvExp_sub_one_lower hx
  have hn : 0<‖bvExp x-1‖ := lt_of_lt_of_le (by positivity : 0<4*|x|) hden
  have he := geom_sum_mul (bvExp x) N
  have hnorm := congrArg norm he
  rw [norm_mul] at hnorm
  have hu : ‖bvExp x^N-1‖≤2 := by
    calc
      _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow]; norm_num
  have htimes : ‖∑ n∈Finset.range N,bvExp x^n‖*(4*|x|)≤2 := by
    exact (mul_le_mul_of_nonneg_left hden (norm_nonneg _)).trans (hnorm.trans_le hu)
  simp_rw [bvExp_nat_mul]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<2*|x|)).mpr
  nlinarith
@[simp] theorem bvExp_int (m : ℤ) : bvExp m=1 := by
  unfold bvExp
  have he : Complex.I * ((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
theorem bvExp_sub_int (x : ℝ) (m : ℤ) : bvExp (x-m)=bvExp x := by
  rw [sub_eq_add_neg,bvExp_add]
  have h : bvExp (-(m:ℝ))=1 := by simpa using bvExp_int (-m)
  rw [h,mul_one]
noncomputable def bvCentered (x : ℝ) : ℝ := x-(⌊x+1/2⌋:ℤ)
theorem abs_bvCentered_le (x : ℝ) : |bvCentered x|≤1/2 := by
  have hl := Int.floor_le (x+1/2)
  have hu := Int.lt_floor_add_one (x+1/2)
  dsimp [bvCentered]
  exact abs_le.mpr ⟨by linarith,by linarith⟩
theorem bvExp_centered (x : ℝ) : bvExp (bvCentered x)=bvExp x := bvExp_sub_int _ _
theorem exponential_sum_centered (N : ℕ) (x : ℝ) :
    (∑ n∈Finset.range N,bvExp ((n:ℝ)*bvCentered x))=
      ∑ n∈Finset.range N,bvExp ((n:ℝ)*x) := by
  simp_rw [bvExp_nat_mul,bvExp_centered]
theorem centered_difference_separated {ι : Type*} (s : Finset ι) (θ : ι→ℝ) {D : ℕ}
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (a : ℝ) {i j : ι} (hi : i∈s) (hj : j∈s) (hij : i≠j) :
    1/(D:ℝ)≤|bvCentered (θ i-a)-bvCentered (θ j-a)| := by
  have h := hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
  dsimp [bvCentered]
  convert h using 2
  push_cast
  ring

end GramPart

section SquarePart

lemma sqCut (D : ℕ) : (∑ n ∈ Icc 1 D, (1 : ℝ) / (n : ℝ)^2) ≤ 2 := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · norm_num
  suffices (∑ n ∈ Icc 1 D, (1 : ℝ) / (n : ℝ)^2) ≤ 2 - 1 / (D:ℝ) from
    this.trans (sub_le_self _ (by positivity))
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    push_cast
    apply (add_le_add_left ih _).trans
    have hn' : 0 < (n:ℝ) := by positivity
    field_simp
    nlinarith

theorem recipSq {ι : Type*} (s : Finset ι) (t : ι→ℝ) (D : ℕ)
    (ht : ∀ i∈s,1≤t i ∧ t i≤D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
    (∑ i∈s,1/(t i)^2)≤2 := by
  classical
  let r : ι→ℕ := fun i => ⌊t i⌋₊
  have hr : ∀ i∈s,r i∈Finset.Icc 1 D := by
    intro i hi
    exact Finset.mem_Icc.mpr ⟨Nat.le_floor (by simpa using (ht i hi).1),
      Nat.floor_le_of_le (ht i hi).2⟩
  have hinj : Set.InjOn r s := by
    intro i hi j hj he
    by_contra hij
    have h := hsep i hi j hj hij
    have hil := Nat.floor_le (le_trans (by norm_num : (0:ℝ)≤1) (ht i hi).1)
    have hjl := Nat.floor_le (le_trans (by norm_num : (0:ℝ)≤1) (ht j hj).1)
    have hiu := Nat.lt_floor_add_one (t i)
    have hju := Nat.lt_floor_add_one (t j)
    change ⌊t i⌋₊=⌊t j⌋₊ at he
    rw [he] at hil hiu
    rcases le_abs.mp h with h|h <;> linarith
  calc
    _ ≤ ∑ i∈s,1/(r i:ℝ)^2 := by
      refine sum_le_sum fun i hi => one_div_le_one_div_of_le ?_ ?_
      · have hp : 1 ≤ (r i : ℝ) := by exact_mod_cast (mem_Icc.mp (hr i hi)).1
        positivity
      · have ht' : (r i : ℝ) ≤ t i := Nat.floor_le (by linarith [(ht i hi).1])
        gcongr
    _ = ∑ k∈s.image r,1/(k:ℝ)^2 := (sum_image (f := fun k : ℕ => (1:ℝ)/k^2) hinj).symm
    _ ≤ ∑ k∈Icc 1 D,1/(k:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hr) (fun _ _ _ => by positivity)
    _ ≤ 2 := sqCut D

theorem scaledSq {ι : Type*} (s : Finset ι) (t : ι→ℝ)
    {D : ℕ} (hD : 0<D) (ht : ∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
    (∑ i∈s,1/(t i)^2)≤ (D:ℝ)^2 * 2 := by
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hh := recipSq s (fun i => (D:ℝ)*t i) D
    (fun i hi => ⟨by have h := mul_le_mul_of_nonneg_left (ht i hi).1 hDr.le
                     field_simp at h
                     nlinarith,
      by nlinarith [(ht i hi).2]⟩)
    (fun i hi j hj hij => by
      rw [←mul_sub,abs_mul,abs_of_pos hDr]
      have h := (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
      nlinarith)
  have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg (D:ℝ))
  rw [mul_sum] at hm
  calc
    _ = ∑ i∈s,(D:ℝ)^2*(1/((D:ℝ)*t i)^2) := by
      refine sum_congr rfl fun i hi => ?_
      field_simp
    _ ≤ _ := hm

theorem smoothRow {ι : Type*} (s : Finset ι) (θ : ι→ℝ)
    {D : ℕ} (hD : 0<D)
    (hsep : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
    (N : ℕ) {i : ι} (hi : i∈s) :
    (∑ j∈s,‖∑ n∈Finset.range N,bvExp ((n:ℝ)*(θ j-θ i))‖ * ‖∑ n∈range D,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
      (N:ℝ)*D+(D:ℝ)^2 := by
  classical
  let t := s.erase i
  let r := fun j => bvCentered (θ j-θ i)
  have hDr : 0<(D:ℝ) := by exact_mod_cast hD
  have hr : ∀ j∈t,1/(D:ℝ)≤|r j| := by
    intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hji,hjs⟩
    exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
  have hn : ∀ j∈t,r j≠0 := by
    intro j hj hj0
    have h := hr j hj
    rw [hj0,abs_zero] at h
    exact (not_le_of_gt (one_div_pos.mpr hDr)) h
  have hpair : ∀ j∈t,∀ k∈t,j≠k→1/(D:ℝ)≤|r j-r k| := by
    intro j hj k hk hjk
    exact centered_difference_separated s θ hsep (θ i)
      (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
  have hhalf : ∀ b:Bool,
      (∑ j∈t.filter (fun j => decide (0≤r j)=b),1/|r j|^2)≤(D:ℝ)^2*2 := by
    intro b
    apply scaledSq _ _ hD
    · intro j hj
      exact ⟨hr j ((Finset.mem_filter.mp hj).1),(abs_bvCentered_le _).trans (by norm_num)⟩
    · intro j hj k hk hjk
      have h := hpair j ((Finset.mem_filter.mp hj).1) k ((Finset.mem_filter.mp hk).1) hjk
      have hjb := (Finset.mem_filter.mp hj).2
      have hkb := (Finset.mem_filter.mp hk).2
      cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
      · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
      · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
  have hrec : (∑ j∈t,1/|r j|^2)≤2*(D:ℝ)^2*2 := by
    have hp := hhalf true
    have hm := hhalf false
    simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
    have he := Finset.sum_filter_add_sum_filter_not t (fun j => 0≤r j) (fun j => 1/|r j|^2)
    linarith
  have hoff : (∑ j∈t,‖∑ n∈range N,bvExp ((n:ℝ)*(θ j-θ i))‖ *
      ‖∑ n∈range D,bvExp ((n:ℝ)*(θ j-θ i))‖) ≤ (D:ℝ)^2 := by
    calc
      _ ≤ ∑ j∈t,1/(2*|r j|)* (1/(2*|r j|)) := by
        refine sum_le_sum fun j hj => ?_
        rw [←exponential_sum_centered N,←exponential_sum_centered D]
        exact mul_le_mul (exponential_sum_bound N (abs_bvCentered_le _) (hn j hj))
          (exponential_sum_bound D (abs_bvCentered_le _) (hn j hj)) (norm_nonneg _) (by positivity)
      _ = (∑ j∈t,1/|r j|^2)/4 := by
        rw [sum_div]
        refine sum_congr rfl fun j _ => ?_
        ring
      _ ≤ _ := by linarith
  rw [←sum_erase_add _ _ hi]
  simp only [sub_self,mul_zero,bvExp_zero,sum_const,card_range,nsmul_eq_mul,mul_one,Complex.norm_natCast]
  exact (add_le_add_left hoff _).trans (le_of_eq (add_comm _ _))

end SquarePart

section RectPart

open scoped ComplexConjugate

def V (N D : ℕ) (x : ℝ) : EuclideanSpace ℂ (Fin D × Fin N) :=
  WithLp.toLp 2 (fun j => bvExp ((j.1.val:ℝ)*x - (j.2.val:ℝ)*x))

lemma rectInner (N D : ℕ) (x y : ℝ) :
    ‖inner ℂ (V N D x) (V N D y)‖ =
    ‖∑ n∈range N, bvExp ((n:ℝ)*(y-x))‖ * ‖∑ n∈range D,bvExp ((n:ℝ)*(y-x))‖ := by
  rw [mul_comm, ← Complex.norm_conj (∑ n∈range N, _), ← norm_mul,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, map_sum, sum_mul]
  simp only [PiLp.inner_apply,RCLike.inner_apply,V,Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [conj_bvExp, conj_bvExp, ← bvExp_add, ← bvExp_add]
  congr 1
  ring

def cloud (D : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  ((range D) ×ˢ A).image (fun j => (j.1,j.2+j.1))

lemma cloud_le {N D : ℕ} {A : Finset ℕ} (ha : ∀ b ∈ A, b < N) :
    ∀ j ∈ cloud D A, j.1 < D ∧ j.2 < N + D := by
  intro j hj
  obtain ⟨⟨a,b⟩,ht,rfl⟩ := mem_image.mp hj
  obtain ⟨ha',hb⟩ := mem_product.mp ht
  exact ⟨mem_range.mp ha',add_lt_add (ha b hb) (mem_range.mp ha')⟩

def PVec (N D : ℕ) (A : Finset ℕ) : EuclideanSpace ℂ (Fin D × Fin (N+D)) :=
  WithLp.toLp 2 fun j => if (j.1.val,j.2.val) ∈ cloud D A then 1 else 0

lemma cloud_sum {N D : ℕ} {A : Finset ℕ} (ha : ∀ b ∈ A, b < N) (f : ℕ × ℕ → ℂ) :
    (∑ j : Fin D × Fin (N+D), if (j.1.val,j.2.val) ∈ cloud D A then f (j.1.val,j.2.val) else 0)
    = ∑ k ∈ range D, ∑ b ∈ A, f (k,b+k) := by
  rw [← sum_filter]
  calc
    _ = ∑ j ∈ cloud D A, f j := by
      refine sum_bij (fun j _ => (j.1.val,j.2.val)) (fun j hj => (mem_filter.mp hj).2)
        (fun j _ k _ h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))) ?_
        (fun _ _ => rfl)
      intro j hj
      obtain ⟨u,v⟩ := cloud_le ha j hj
      exact ⟨(⟨j.1,u⟩,⟨j.2,v⟩), mem_filter.mpr ⟨mem_univ _,hj⟩, rfl⟩
    _ = _ := by
      unfold cloud
      rw [sum_image, sum_product]
      intro a _ b _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by omega)

def wave (A : Finset ℕ) (x : ℝ) := ∑ b ∈ A, bvExp (b * x)

lemma PVec_inner {N D : ℕ} {A : Finset ℕ} (ha : ∀ b ∈ A, b < N) (x : ℝ) :
    inner ℂ (V (N+D) D x) (PVec N D A) = (D:ℂ) * wave A x := by
  simp only [PiLp.inner_apply,RCLike.inner_apply,V,PVec,conj_bvExp,ite_mul,one_mul,zero_mul]
  rw [cloud_sum ha (fun j => bvExp (-((j.1:ℝ)*x - (j.2:ℝ)*x)))]
  conv_rhs => rw [←card_range D,←nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  congr 1
  push_cast
  ring

lemma PVec_sq {N D : ℕ} {A : Finset ℕ} (ha : ∀ b ∈ A, b < N) :
    ‖PVec N D A‖^2 = (D:ℝ) * A.card := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
  have one (p : Prop) [Decidable p] :
      (if p then (1:ℂ) else 0) * conj (if p then (1:ℂ) else 0) = if p then 1 else 0 := by
    split <;> simp
  simp only [PiLp.inner_apply,RCLike.inner_apply,PVec,one]
  rw [cloud_sum (D := D) ha (fun _ => 1)]
  simp

theorem rectLarge {N D : ℕ} {A : Finset ℕ} (ha : ∀ b ∈ A, b < N) (hD : 0 < D)
    (s : Finset ℝ) (hs : ∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|i-j-m|) :
    ∑ x ∈ s, ‖wave A x‖^2 ≤ ((N:ℝ) + 2*D) * A.card := by
  have h : ∀ i ∈ s, ∑ j ∈ s, ‖inner ℂ (V (N+D) D i) (V (N+D) D j)‖ ≤
      ((N+D:ℕ):ℝ) * D + (D:ℝ)^2 := by
    intro i hi
    simp_rw [rectInner]
    exact smoothRow s id hD hs (N+D) hi
  have h1 := gram_large_sieve s (V (N+D) D) (by positivity) h (PVec N D A)
  simp_rw [PVec_inner ha,norm_mul,Complex.norm_natCast,mul_pow,PVec_sq ha] at h1
  rw [← mul_sum] at h1
  apply le_of_mul_le_mul_left _ (show 0 < (D:ℝ)^2 by positivity)
  push_cast at h1
  exact h1.trans (le_of_eq (by ring))

end RectPart

section ParsePart

open scoped ComplexConjugate

lemma exp_one {x : ℝ} (h : bvExp x = 1) : ∃ n : ℤ, x = n := by
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨m,Complex.ofReal_injective ?_⟩
  apply mul_right_cancel₀ (show (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero)
  push_cast at hm ⊢
  rw [←hm]
  ring

lemma orth {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    ∑ k ∈ range p, bvExp ((k:ℝ) * ((a - (b:ℝ)) / p)) =
    if b % p = a % p then (p:ℂ) else 0 := by
  have hp' : (p:ℝ) ≠ 0 := by positivity
  simp_rw [bvExp_nat_mul]
  split
  · rename_i h
    obtain ⟨m,hm⟩ := Nat.modEq_iff_dvd.mp (show b ≡ a [MOD p] from h)
    have hd : ((a:ℝ) - b)/p = (m:ℝ) := by
      rw [div_eq_iff hp',mul_comm]
      exact_mod_cast hm
    simp [hd]
  · rename_i h
    have hn : bvExp ((a - (b:ℝ)) / p) ≠ 1 := by
      intro he
      obtain ⟨m,hm⟩ := exp_one he
      rw [div_eq_iff hp',mul_comm] at hm
      exact h (Nat.modEq_iff_dvd.mpr ⟨m,by exact_mod_cast hm⟩)
    apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
    rw [zero_mul,geom_sum_mul,←bvExp_nat_mul,mul_div_cancel₀ _ hp']
    have h := bvExp_int ((a:ℤ)-b)
    push_cast at h
    rw [h,sub_self]

def row (A : Finset ℕ) (p : ℕ) (x : ℝ) (r : ℕ) :=
  wave (A.filter fun a => a % p = r) x

lemma wave_sum_row (A : Finset ℕ) {p : ℕ} (hp : 0 < p) (x : ℝ) :
    ∑ r ∈ range p, row A p x r = wave A x :=
  sum_fiberwise_of_maps_to (g := fun a => a % p)
    (fun a _ => mem_range.mpr (Nat.mod_lt a hp)) _

lemma parse (A : Finset ℕ) {p : ℕ} (hp : 0 < p) (x : ℝ) :
    ∑ k ∈ range p, ‖wave A (x + k/p)‖^2 = p * ∑ r ∈ range p, ‖row A p x r‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,
    ←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
  calc
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ k ∈ range p, bvExp (a * x) * conj (bvExp (b * x)) *
        bvExp ((k:ℝ) * ((a - (b:ℝ))/p)) := by
      simp only [wave,map_sum]
      simp only [sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun k _ => ?_
      rw [conj_bvExp,conj_bvExp,←bvExp_add,←bvExp_add,←bvExp_add]
      congr 1
      ring
    _ = p * ∑ a ∈ A, bvExp (a*x) * conj (row A p x (a%p)) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      simp only [row,wave,map_sum,sum_filter,mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [← mul_sum,orth hp]
      split
      · ring
      · simp
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to (s:=A) (t:=range p) (g:=fun a => a%p)
        (fun a _ => mem_range.mpr (Nat.mod_lt a hp))]
      congr 1
      refine sum_congr rfl fun r _ => ?_
      conv_rhs => lhs; unfold row wave
      rw [sum_mul]
      refine sum_congr rfl fun a ha => ?_
      rw [(mem_filter.mp ha).2]

def avoids (A : Finset ℕ) (p v : ℕ) : Prop :=
  v < p ∧ ∃ U ⊆ range p, U.card = v ∧ ∀ a ∈ A, a % p ∉ U

def odds (p v : ℕ) : ℝ := v / ((p:ℝ) - v)

lemma omitted {A : Finset ℕ} {p v : ℕ} (h : avoids A p v) (x : ℝ) :
    odds p v * ‖wave A x‖^2 ≤ ∑ k ∈ (range p).erase 0, ‖wave A (x + k/p)‖^2 := by
  obtain ⟨hv,U,hU,hvU,hA⟩ := h
  have hp : 0 < p := by omega
  let T := range p \ U
  have hc : (T.card:ℝ) + v = p := by
    exact_mod_cast (by rw [←hvU,card_sdiff_add_card_eq_card hU,card_range] : T.card + v = p)
  have hsum : ∑ r ∈ T, row A p x r = wave A x :=
    sum_fiberwise_of_maps_to (g := fun a => a % p)
      (fun a ha => mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt a hp),hA a ha⟩) _
  have hcs : ‖wave A x‖^2 ≤ (T.card:ℝ) * ∑ r ∈ range p, ‖row A p x r‖^2 := by
    rw [←hsum]
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le T (row A p x)) 2).trans
    have h0 := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun r => ‖row A p x r‖)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)) (by positivity))
  have hall := sum_erase_add (range p) (fun k => ‖wave A (x+k/p)‖^2) (mem_range.mpr hp)
  rw [parse A hp,Nat.cast_zero,zero_div,add_zero] at hall
  change (v:ℝ) / (p-v) * _ ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ (show 0 < (p:ℝ)-v from sub_pos.mpr (by exact_mod_cast hv))]
  rw [show (T.card:ℝ) = p-v by linarith] at hcs
  linear_combination (p:ℝ) * hcs + ((v:ℝ)-p) * hall

end ParsePart

/-! ## Adjoin the forbidden residues one prime at a time -/

section MassPart

/-- Truncated product. -/
def mass (P : Finset ℕ) (w : ℕ → ℝ) (Q : ℝ) : ℝ :=
  ∑ T ∈ P.powerset, if ((∏ p ∈ T, p : ℕ):ℝ) ≤ Q then ∏ p ∈ T, w p else 0

lemma mass_step {P : Finset ℕ} {p : ℕ} (hn : p ∉ P) (hp : 0 < p)
    (w : ℕ → ℝ) (Q : ℝ) :
    mass (insert p P) w Q = mass P w Q + w p * mass P w (Q/p) := by
  unfold mass
  rw [sum_powerset_insert hn,mul_sum]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have h : p ∉ T := fun ht => hn (mem_powerset.mp hT ht)
  rw [prod_insert h,prod_insert h,Nat.cast_mul,mul_comm (p:ℝ)]
  simp only [le_div_iff₀ (show 0 < (p:ℝ) by positivity)]
  split <;> simp

lemma mass_mono {P : Finset ℕ} {w : ℕ → ℝ} {Q R : ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (h : Q ≤ R) : mass P w Q ≤ mass P w R := by
  refine sum_le_sum fun T hT => ?_
  have h0 : 0 ≤ ∏ p ∈ T, w p := prod_nonneg fun p hp => hw p (mem_powerset.mp hT hp)
  split <;> split <;> first | assumption | rfl | linarith

def mesh (M : ℕ) (x : ℝ) : Prop := ∃ a : ℤ, (M:ℝ)*x = a

def lowDen (Q x : ℝ) : Prop := ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ Q ∧ mesh n x

lemma mesh.mul {M : ℕ} {x : ℝ} (h : mesh M x) (p : ℕ) : mesh (p*M) x := by
  obtain ⟨a,ha⟩ := h
  exact ⟨p*a,by push_cast; rw [mul_assoc,ha]⟩

def shiftF (p : ℕ) (v : ℝ × ℕ) := v.1 + (v.2:ℝ)/p

lemma mesh.shift {M p : ℕ} {x : ℝ} (h : mesh M x) (hp : 0 < p) (k : ℕ) :
    mesh (p*M) (shiftF p (x,k)) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨p*a+M*k,?_⟩
  simp only [shiftF]
  push_cast
  rw [←ha]
  field_simp

lemma shift_eq {p M : ℕ} (hp : 0 < p) (hc : p.Coprime M) {x y : ℝ}
    (hx : mesh M x) (hy : mesh M y) {k l : ℕ} (hk : k < p) (hl : l < p) (m : ℤ)
    (he : shiftF p (x,k) - shiftF p (y,l) = m) : k = l ∧ x-y = m := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  simp only [shiftF] at he
  have hm : M*k ≡ M*l [MOD p] := by
    refine Nat.modEq_iff_dvd.mpr ⟨a-b-M*m,?_⟩
    have h : (M:ℝ)*l - M*k = p * ((a:ℝ)-b-M*m) := by
      rw [←ha,←hb,←he]
      field_simp
      ring
    exact_mod_cast h
  have hkl := (Nat.ModEq.cancel_left_of_coprime hc hm).eq_of_lt_of_lt hk hl
  rw [hkl,add_sub_add_right_eq_sub] at he
  exact ⟨hkl,he⟩

structure GoodF (M : ℕ) (Q : ℝ) (T : Finset ℝ) : Prop where
  mesh' : ∀ x ∈ T, mesh M x
  den : ∀ x ∈ T, lowDen Q x
  sep : ∀ x ∈ T, ∀ y ∈ T, ∀ m : ℤ, x-y = m → x = y

def expandF (p : ℕ) (T : Finset ℝ) : Finset ℝ :=
  (T ×ˢ ((range p).erase 0)).image (shiftF p)

lemma mem_expandF {p : ℕ} {T : Finset ℝ} {a : ℝ} (h : a ∈ expandF p T) :
    ∃ x ∈ T, ∃ k : ℕ, k ≠ 0 ∧ k < p ∧ shiftF p (x,k) = a := by
  obtain ⟨⟨x,k⟩,h1,h2⟩ := mem_image.mp h
  simp only [mem_product,mem_erase,mem_range] at h1
  exact ⟨x,h1.1,k,h1.2.1,h1.2.2,h2⟩

lemma joinF {M p : ℕ} {Q : ℝ} {T U : Finset ℝ} (hp : 0 < p) (hc : p.Coprime M)
    (hT : GoodF M Q T) (hU : GoodF M (Q/p) U) :
    GoodF (p*M) Q (T ∪ expandF p U) ∧ Disjoint T (expandF p U) := by
  have hcross : ∀ x ∈ T, ∀ y ∈ expandF p U, ∀ m : ℤ, x-y ≠ m := by
    intro x hx a ha m he
    obtain ⟨y,hy,k,hk,hkp,rfl⟩ := mem_expandF ha
    apply hk
    exact (shift_eq hp hc (hT.mesh' x hx) (hU.mesh' y hy) hp hkp m
      (by simpa [shiftF] using he)).1.symm
  refine ⟨⟨?_,?_,?_⟩,disjoint_left.mpr ?_⟩
  · intro a ha
    rcases mem_union.mp ha with h|h
    · exact (hT.mesh' a h).mul p
    obtain ⟨y,hy,k,_,_,rfl⟩ := mem_expandF h
    exact (hU.mesh' y hy).shift hp k
  · intro a ha
    rcases mem_union.mp ha with h|h
    · exact hT.den a h
    obtain ⟨y,hy,k,_,_,rfl⟩ := mem_expandF h
    obtain ⟨n,hn,hnQ,hny⟩ := hU.den y hy
    exact ⟨p*n,mul_pos hp hn,by
      rw [Nat.cast_mul,mul_comm]
      exact (le_div_iff₀ (by positivity)).mp hnQ,hny.shift hp k⟩
  · intro a ha b hb m he
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact hT.sep a ha b hb m he
    · exact (hcross a ha b hb m he).elim
    · exact (hcross b hb a ha (-m) (by push_cast; linarith)).elim
    obtain ⟨x,hx,k,_,hkp,rfl⟩ := mem_expandF ha
    obtain ⟨y,hy,l,_,hlp,rfl⟩ := mem_expandF hb
    obtain ⟨rfl,hxy⟩ := shift_eq hp hc (hU.mesh' x hx) (hU.mesh' y hy) hkp hlp m he
    rw [hU.sep x hx y hy m hxy]
  · intro a ha hb
    exact hcross a ha a hb 0 (by simp)

lemma expand_sum {M p v : ℕ} {Q : ℝ} {U : Finset ℝ} (hc : p.Coprime M)
    (hU : GoodF M Q U) {A : Finset ℕ} (h : avoids A p v) :
    odds p v * ∑ x ∈ U, ‖wave A x‖^2 ≤ ∑ y ∈ expandF p U, ‖wave A y‖^2 := by
  have hp := (Nat.zero_le _).trans_lt h.1
  unfold expandF
  rw [sum_image, sum_product,mul_sum]
  · exact sum_le_sum fun x _ => omitted h x
  rintro ⟨x,k⟩ hx ⟨y,l⟩ hy he
  simp only [mem_coe,mem_product,mem_erase,mem_range] at hx hy
  obtain ⟨rfl,hxy⟩ := shift_eq hp hc (hU.mesh' x hx.1) (hU.mesh' y hy.1)
    hx.2.2 hy.2.2 0 (by rw [he];simp)
  rw [hU.sep x hx.1 y hy.1 0 hxy]

lemma odds_nn {p v : ℕ} (h : v < p) : 0 ≤ odds p v :=
  div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast h.le))

lemma mass_lower (A P : Finset ℕ) (v : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ avoids A p (v p)) (Q : ℝ) :
    ∃ T, GoodF (∏ p ∈ P, p) Q T ∧
      mass P (fun p => odds p (v p)) Q * (A.card:ℝ)^2 ≤ ∑ y ∈ T, ‖wave A y‖^2 := by
  induction P using Finset.induction_on generalizing Q with
  | empty =>
    by_cases hQ : 1 ≤ Q
    · refine ⟨{0},⟨?_,?_,?_⟩,?_⟩
      · simp [mesh]
        exact ⟨0,by simp⟩
      · simpa using (show lowDen Q 0 from ⟨1,by decide,by simpa,0,by simp⟩)
      · simp
      · simp [mass,hQ,wave]
    · refine ⟨∅,⟨by simp,by simp,by simp⟩,?_⟩
      simp [mass,hQ]
  | @insert p P hnp ih =>
    obtain ⟨hp,hv⟩ := hP p (mem_insert_self ..)
    have hP' := fun i (hi : i ∈ P) => hP i (mem_insert_of_mem hi)
    have hc : p.Coprime (∏ i ∈ P, i) := Nat.coprime_prod_right_iff.mpr fun i hi =>
      (Nat.coprime_primes hp (hP' i hi).1).mpr (by rintro rfl; contradiction)
    obtain ⟨T,hT,ht⟩ := ih hP' Q
    obtain ⟨U,hU,hu⟩ := ih hP' (Q/p)
    obtain ⟨hg,hd⟩ := joinF hp.pos hc hT hU
    rw [prod_insert hnp,mass_step hnp hp.pos,add_mul,mul_assoc]
    refine ⟨_,hg,?_⟩
    rw [sum_union hd]
    exact add_le_add ht ((mul_le_mul_of_nonneg_left hu
      (odds_nn hv.1)).trans (expand_sum hc hU hv))

lemma den_sep {M : ℕ} {Q : ℝ} {T : Finset ℝ} (hT : GoodF M Q T) :
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ m : ℤ, 1/((⌊Q⌋₊^2:ℕ):ℝ) ≤ |x-y-m| := by
  intro x hx y hy hxy m
  obtain ⟨a,ha,haQ,b,hb⟩ := hT.den x hx
  obtain ⟨c,hc,hcQ,d,hd⟩ := hT.den y hy
  have hpos : 0 < (a:ℝ) * c := by positivity
  have hm : x-y-m ≠ 0 := fun h => hxy (hT.sep x hx y hy m (sub_eq_zero.mp h))
  have h : (x-y-m)*(a*c:ℝ) = ((b*c-d*a-m*a*c : ℤ):ℝ) := by
    push_cast
    rw [←hb,←hd]
    ring
  have hn : (b*c-d*a-m*a*c : ℤ) ≠ 0 := by
    intro e
    apply mul_ne_zero hm hpos.ne'
    rw [h,e,Int.cast_zero]
  have hd' : (a:ℝ) * c ≤ (↑(⌊Q⌋₊^2:ℕ):ℝ) := by
    exact_mod_cast (show a*c ≤ ⌊Q⌋₊^2 by
      rw [sq]
      exact Nat.mul_le_mul (Nat.le_floor haQ) (Nat.le_floor hcQ))
  apply (one_div_le_one_div_of_le hpos hd').trans
  rw [div_le_iff₀ hpos,←abs_of_pos hpos,←abs_mul,h]
  exact_mod_cast Int.one_le_abs hn

theorem largeSieve {N : ℕ} (A P : Finset ℕ) (v : ℕ → ℕ)
    (ha : ∀ a ∈ A, a < N) (hP : ∀ p ∈ P, p.Prime ∧ avoids A p (v p))
    {Q : ℝ} (hQ : 1 ≤ Q) :
    mass P (fun p => odds p (v p)) Q * A.card ≤ N + 2*Q^2 := by
  obtain ⟨T,hT,ht⟩ := mass_lower A P v hP Q
  have hp : 0 < ⌊Q⌋₊ := Nat.le_floor (by simpa)
  have hg := ht.trans (rectLarge ha (show 0 < ⌊Q⌋₊^2 by positivity) T (den_sep hT))
  by_cases h : A.card = 0
  · rw [h,Nat.cast_zero,mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ (show 0 < (A.card:ℝ) by positivity)
  rw [mul_assoc,←sq]
  apply hg.trans
  push_cast
  have h' := Nat.floor_le (show 0 ≤ Q by linarith)
  gcongr

end MassPart

/-! ## Lower bound for the sieve denominator via shifted harmonic sums -/

section ActPart

/-- A truncated Euler product acting on a test function of the log cutoff. -/
def act (P : Finset ℕ) (w : ℕ → ℝ) (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ S ∈ P.powerset, (∏ p ∈ S, w p) * F (u - ∑ p ∈ S, log p)

def gate (u : ℝ) : ℝ := if 0 ≤ u then 1 else 0
lemma gate_nn (u : ℝ) : 0 ≤ gate u := by unfold gate; split <;> norm_num
lemma gate_mono : Monotone gate := by
  intro x y h
  unfold gate
  split <;> split <;> linarith

lemma act_mass {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) (w : ℕ → ℝ)
    {Q : ℝ} (hQ : 0 < Q) : act P w gate (log Q) = mass P w Q := by
  refine sum_congr rfl fun S hS => ?_
  have hs : ∀ p ∈ S, 0 < (p:ℝ) := fun p hp => by
    exact_mod_cast hP p (mem_powerset.mp hS hp)
  simp only [gate,sub_nonneg,←Real.log_prod (fun p hp => (hs p hp).ne'),
    Real.log_le_log_iff (prod_pos hs) hQ,Nat.cast_prod,mul_ite,mul_one,mul_zero]

@[simp] lemma act_empty (w : ℕ → ℝ) (F : ℝ → ℝ) (u : ℝ) : act ∅ w F u = F u := by
  simp [act]

lemma act_step {p : ℕ} {P : Finset ℕ} (hp : p ∉ P)
    (w : ℕ → ℝ) (F : ℝ → ℝ) (u : ℝ) :
    act (insert p P) w F u = act P w F u + w p * act P w F (u-log p) := by
  unfold act
  rw [sum_powerset_insert hp,mul_sum]
  congr 1
  refine sum_congr rfl fun T hT => ?_
  have hn : p ∉ T := fun h => hp (mem_powerset.mp hT h)
  rw [prod_insert hn,sum_insert hn,←sub_sub,mul_assoc]

lemma act_inside {p : ℕ} {P : Finset ℕ} (hp : p ∉ P)
    (T : Finset ℕ) (v w : ℕ → ℝ) (F : ℝ → ℝ) (u : ℝ) :
    act T v (act (insert p P) w F) u =
      act T v (act P w F) u + w p * act T v (act P w F) (u - log p) := by
  change (∑ S ∈ T.powerset, (∏ q ∈ S, v q) *
    act (insert p P) w F (u-∑ q ∈ S, log q)) = _
  simp_rw [act_step hp]
  simp only [act,mul_add,sum_add_distrib,mul_sum]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rw [sub_right_comm]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma act_mono {P : Finset ℕ} {w : ℕ → ℝ} {F : ℝ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    (hF : Monotone F) : Monotone (act P w F) := by
  intro x y h
  exact sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
    (hF (sub_le_sub h (le_refl _))) (prod_nonneg fun p hp => hw p (mem_powerset.mp hS hp))

lemma act_func {P : Finset ℕ} {w : ℕ → ℝ} {F G : ℝ → ℝ} {u : ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    (h : ∀ t ≤ u, F t ≤ G t) : act P w F u ≤ act P w G u := by
  exact sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
    (h _ (sub_le_self _ (sum_nonneg fun p _ => log_natCast_nonneg p)))
    (prod_nonneg fun p hp => hw p (mem_powerset.mp hS hp))

lemma act_nn {P : Finset ℕ} {w : ℕ → ℝ} {F : ℝ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p)
    (hF : ∀ t, 0 ≤ F t) (u : ℝ) : 0 ≤ act P w F u :=
  sum_nonneg fun _ hS => mul_nonneg (prod_nonneg fun p hp => hw p (mem_powerset.mp hS hp)) (hF _)

lemma act_fold {P : Finset ℕ} {v w z : ℕ → ℝ} {F : ℝ → ℝ}
    (hv : ∀ p ∈ P, 0 ≤ v p) (hw : ∀ p ∈ P, 0 ≤ w p)
    (hz : ∀ p ∈ P, v p + w p + v p * w p = z p)
    (hF : Monotone F) (u : ℝ) :
    act P v (act P w F) u ≤ act P z F u := by
  induction P using Finset.induction_on generalizing u with
  | empty => simp
  | @insert p P hn ih =>
    have vp := hv p (mem_insert_self ..)
    have wp := hw p (mem_insert_self ..)
    have hv' := fun i (hi : i ∈ P) => hv i (mem_insert_of_mem hi)
    have hw' := fun i (hi : i ∈ P) => hw i (mem_insert_of_mem hi)
    have ih' := ih hv' hw' (fun i hi => hz i (mem_insert_of_mem hi))
    have hm := act_mono hv' (act_mono hw' hF)
    rw [act_step hn,act_inside hn,act_inside hn,act_step hn,←hz p (mem_insert_self ..)]
    have h := (hm (sub_le_self (u - log p) (log_natCast_nonneg p))).trans (ih' _)
    linear_combination ih' u + (v p + w p) * ih' (u - log p) + (v p * w p) * h

end ActPart

section HarmPart

def recipAct (S : Finset ℕ) (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∑ a ∈ S, F (u-log a) / a

lemma recip_sub {S T : Finset ℕ} (h : S ⊆ T) {F : ℝ → ℝ}
    (hF : ∀ t, 0 ≤ F t) (u : ℝ) : recipAct S F u ≤ recipAct T F u :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => div_nonneg (hF _) (by positivity)

lemma recip_mono (S : Finset ℕ) {F : ℝ → ℝ} (hF : Monotone F) : Monotone (recipAct S F) :=
  fun _ _ h => sum_le_sum fun _ _ => div_le_div_of_nonneg_right
    (hF (sub_le_sub h (le_refl _))) (by positivity)

def smoothN (P : Finset ℕ) (D : ℕ) :=
  (Icc 1 D).filter (fun a => a.primeFactors ⊆ P)

lemma recip_step (P : Finset ℕ) (D : ℕ) {p : ℕ} (hp : 1 < p) {F : ℝ → ℝ}
    (hF : ∀ t, 0 ≤ F t) (u : ℝ) :
    (p:ℝ) * recipAct (smoothN (insert p P) D) F u ≤
    p * recipAct (smoothN P D) F u + recipAct (smoothN (insert p P) D) F (u-log p) := by
  let S := smoothN (insert p P) D
  let T := S.filter (fun a => p ∣ a)
  let U := S.filter (fun a => ¬p ∣ a)
  have he : recipAct S F u = recipAct T F u + recipAct U F u :=
    (sum_filter_add_sum_filter_not S (fun a => p ∣ a) _).symm
  have hU : U ⊆ smoothN P D := by
    intro a ha
    obtain ⟨has,hn⟩ := mem_filter.mp ha
    obtain ⟨ham,hS⟩ := mem_filter.mp has
    refine mem_filter.mpr ⟨ham, fun l hl => ?_⟩
    rcases mem_insert.mp (hS hl) with rfl|h
    · exact (hn (Nat.dvd_of_mem_primeFactors hl)).elim
    exact h
  have hT : T.image (· / p) ⊆ S := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨has,hd⟩ := mem_filter.mp ha
    obtain ⟨ham,hS⟩ := mem_filter.mp has
    obtain ⟨hal,hau⟩ := mem_Icc.mp ham
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hal hd) (by omega),
      (Nat.div_le_self a p).trans hau⟩, fun l hl => hS ?_⟩
    obtain ⟨hl,hd',_⟩ := Nat.mem_primeFactors.mp hl
    exact Nat.mem_primeFactors.mpr ⟨hl,hd'.trans (Nat.div_dvd_of_dvd hd),by omega⟩
  have hprod : (p:ℝ) * recipAct T F u = recipAct (T.image (· / p)) F (u-log p) := by
    unfold recipAct
    rw [sum_image,mul_sum]
    · refine sum_congr rfl fun a ha => ?_
      obtain ⟨has,hd⟩ := mem_filter.mp ha
      have ha' := (mem_Icc.mp (mem_filter.mp has).1).1
      have hp' : (0:ℝ) < p := by positivity
      have hb := Nat.div_pos (Nat.le_of_dvd ha' hd) (show 0 < p by omega)
      have hx : (a:ℝ) = p * (↑(a/p):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
      rw [hx,Real.log_mul hp'.ne' (by positivity),←sub_sub]
      field_simp
    intro a ha b hb hab
    exact (Nat.mul_div_cancel' (mem_filter.mp ha).2).symm.trans
      ((congrArg (p * ·) hab).trans (Nat.mul_div_cancel' (mem_filter.mp hb).2))
  rw [he,mul_add,hprod,add_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left (recip_sub hU hF u) (by positivity))
    (recip_sub hT hF _)

def singleW (p : ℕ) := 1 / ((p:ℝ) - 1)
lemma single_nn {p : ℕ} (hp : 1 < p) : 0 ≤ singleW p :=
  one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp.le))

lemma smooth_le_act (P : Finset ℕ) (D : ℕ) (hP : ∀ p ∈ P, 1 < p)
    {F : ℝ → ℝ} (hF : ∀ t, 0 ≤ F t) (hm : Monotone F) (u : ℝ) :
    recipAct (smoothN P D) F u ≤ act P singleW F u := by
  induction P using Finset.induction_on generalizing u with
  | empty =>
    have h : smoothN ∅ D ⊆ {1} := by
      intro a ha
      obtain ⟨ham,hP⟩ := mem_filter.mp ha
      have ha := (mem_Icc.mp ham).1
      rw [mem_singleton]
      by_contra h
      obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
      exact notMem_empty _ (hP (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))
    exact (recip_sub h hF u).trans (by simp [recipAct])
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self ..)
    have ih' := ih (fun i hi => hP i (mem_insert_of_mem hi))
    rw [act_step hn]
    apply le_trans _ (add_le_add (ih' u) (mul_le_mul_of_nonneg_left (ih' (u-log p)) (single_nn hp)))
    have h1 := recip_step P D hp hF u
    have h2 := recip_step P D hp hF (u - log p)
    have h3 := recip_mono (smoothN (insert p P) D) hm (sub_le_self (u-log p) (log_natCast_nonneg p))
    have hp' : (1:ℝ) < p := by exact_mod_cast hp
    unfold singleW
    rw [div_mul_eq_mul_div,one_mul,← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr hp')]
    apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ) by linarith)
    linear_combination ((p:ℝ)-1) * h1 + h2 + h3

end HarmPart

section LadderPart

lemma log_shift {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log y ≤ log x + (y - x) / x := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  rw [sub_div,div_self hx.ne']
  linarith

lemma log7up : log 7 ≤ 1.955 := by
  have h := log_shift (x:=2^3) (y:=7) (by norm_num) (by norm_num)
  rw [log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

lemma log11up : log 11 ≤ 2.402 := by
  have h := log_shift (x:=3*2^2) (y:=11) (by norm_num) (by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num),log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]

lemma log13up : log 13 ≤ 2.569 := by
  have h := log_shift (x:=3*2^2) (y:=13) (by norm_num) (by norm_num)
  rw [Real.log_mul (by norm_num) (by norm_num),log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9,Real.log_three_lt_d9]

lemma log17up : log 17 ≤ 2.836 := by
  have h := log_shift (x:=2^4) (y:=17) (by norm_num) (by norm_num)
  rw [log_pow] at h
  norm_num at h
  linarith [Real.log_two_lt_d9]

def wheel (n : ℕ) := (range n).filter (fun a => a%6 = 1 ∨ a%6 = 5)
def wsum (n : ℕ) := ∑ a ∈ wheel n, 1 / (a:ℝ)

lemma wheel_ge {n : ℕ} (hn : n % 6 = 1 ∨ n % 6 = 5) {m : ℕ} (hm : n < m) :
    wsum n + 1 / (n:ℝ) ≤ wsum m := by
  have h : insert n (wheel n) ⊆ wheel m := by
    intro a ha
    simp only [wheel,mem_filter,mem_range,mem_insert] at ha ⊢
    rcases ha with rfl|⟨h,h'⟩
    · exact ⟨hm,hn⟩
    exact ⟨h.trans hm,h'⟩
  rw [wsum,add_comm,←sum_insert (f:=fun a : ℕ => 1 / (a:ℝ)) (show n ∉ wheel n by simp [wheel])]
  exact sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

lemma wheel0 : 0 ≤ wsum 1 := sum_nonneg fun _ _ => by positivity

lemma wheel_first : log 5 + 1.39 ≤ 3 * wsum 5 := by
  have h := wheel_ge (n:=1) (by decide) (m:=5) (by decide)
  have h0 := wheel0
  norm_num at h
  linarith [Real.log_five_lt_d9]

lemma wheel_seven : log 7 + 1.39 ≤ 3 * wsum 7 := by
  have h1 := wheel_ge (n:=1) (by decide) (m:=5) (by decide)
  have h2 := wheel_ge (n:=5) (by decide) (m:=7) (by decide)
  have h0 := wheel0
  norm_num at h1 h2
  linarith [log7up]

lemma wheel_eleven : log 11 + 1.39 ≤ 3 * wsum 11 := by
  have h := wheel_ge (n:=7) (by decide) (m:=11) (by decide)
  have hx := wheel_ge (n:=5) (by decide) (m:=7) (by decide)
  have hy := wheel_ge (n:=1) (by decide) (m:=5) (by decide)
  have h0 := wheel0
  norm_num at h hx hy
  linarith [log11up]

lemma wheel_init : 4.30 ≤ 3 * wsum 13 := by
  have h := wheel_ge (n:=7) (by decide) (m:=11) (by decide)
  have hx := wheel_ge (n:=5) (by decide) (m:=7) (by decide)
  have hy := wheel_ge (n:=1) (by decide) (m:=5) (by decide)
  have hz := wheel_ge (n:=11) (by decide) (m:=13) (by decide)
  have h0 := wheel0
  norm_num at h hx hy hz
  linarith

lemma wheel_far {n : ℕ} (hn : n % 6 = 5) (hb : 17 ≤ n) :
    log n + 1.69 ≤ 3 * wsum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 17
    · subst n
      have hx := wheel_ge (n:=13) (by decide) (m:=17) (by decide)
      norm_num at hx ⊢
      linarith [wheel_init,log17up]
    let a := n-6
    have ha : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by unfold a;omega)
    have he : n = a+6 := by unfold a;omega
    have h1 := ih a (by omega) (by omega) (by omega)
    have h2 := wheel_ge (n:=a) (by omega) (m:=a+2) (by omega)
    have h3 := wheel_ge (n:=a+2) (by omega) (m:=n) (by omega)
    have h4 := log_shift ha (show 0 < (a:ℝ)+3 by positivity)
    have h5 := log_shift (show 0 < (a:ℝ)+3 by positivity)
      (show 0 < (a:ℝ)+6 by positivity)
    rw [add_sub_cancel_left] at h4
    rw [show (a:ℝ)+6-((a:ℝ)+3)=3 by ring] at h5
    have h6 : (3:ℝ)/(a+3) ≤ 3/(a+2) := by gcongr; norm_num
    have he' : (n:ℝ) = a+6 := by exact_mod_cast he
    rw [he']
    push_cast at h3
    linear_combination h1 + 3*h2 + 3*h3 + h4 + h5 + h6

lemma wheel_gate {n : ℕ} (hn : n % 6 = 1 ∨ n % 6 = 5) (hb : 1 < n)
    {u : ℝ} (hu : u < log n) : u + 1.39 + 0.30 * gate (u-3) ≤ 3 * wsum n := by
  by_cases h : n = 5 ∨ n = 7 ∨ n = 11 ∨ n = 13
  · have hg : gate (u-3) = 0 := by
      have h' : u < 3 := by
        rcases h with rfl|rfl|rfl|rfl <;> norm_num at hu <;>
          linarith [Real.log_five_lt_d9,log7up,log11up,log13up]
      exact if_neg (by linarith : ¬0 ≤ u-3)
    rw [hg,mul_zero,add_zero]
    rcases h with rfl|rfl|rfl|rfl <;> norm_num at hu
    · linarith [wheel_first]
    · linarith [wheel_seven]
    · linarith [wheel_eleven]
    · linarith [wheel_init,log13up]
  have hg : gate (u-3) ≤ 1 := by unfold gate; split <;> norm_num
  by_cases hh : n % 6 = 5
  · linarith [wheel_far hh (by omega)]
  let a := n-2
  have ha : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by unfold a;omega)
  have he : (n:ℝ) = a + 2 := by exact_mod_cast (show n = a + 2 by omega)
  have h1 := wheel_far (n:=a) (by omega) (by omega)
  have h2 := wheel_ge (n:=a) (by omega) (m:=n) (by omega)
  have h3 := log_shift ha (show 0 < (a:ℝ)+2 by positivity)
  rw [add_sub_cancel_left] at h3
  rw [he] at hu
  have h4 : 0 ≤ 1 / (a:ℝ) := by positivity
  linear_combination h1 + 3*h2 + h3 + hu + 0.30*hg + h4

def enough (P : Finset ℕ) (D : ℝ) : Prop :=
  (∀ p ∈ P, 5 ≤ p) ∧ (∀ p : ℕ, p.Prime → 5 ≤ p → (p:ℝ) ≤ D → p ∈ P)

lemma sieve_harm {P : Finset ℕ} {D u : ℝ} (hP : enough P D)
    (hu : 0 ≤ u) (hD : exp u ≤ D) :
    u + 1.39 + 0.30 * gate (u-3) ≤ 3 * act P singleW gate u := by
  have hex : ∃ n : ℕ, exp u < (n:ℝ) ∧ (n%6 = 1 ∨ n%6 = 5) := by
    obtain ⟨k,hk⟩ := exists_nat_gt (exp u)
    refine ⟨6*k+1,?_,by omega⟩
    push_cast
    linarith [Real.exp_pos u]
  let n := Nat.find hex
  have hn : exp u < (n:ℝ) ∧ (n%6 = 1 ∨ n%6 = 5) := Nat.find_spec hex
  have h1 : (1:ℝ) < n := (Real.one_le_exp_iff.mpr hu).trans_lt hn.1
  have hb : 1 < n := by exact_mod_cast h1
  have ht : u < log n := (lt_log_iff_exp_lt (by positivity)).mpr hn.1
  apply (wheel_gate hn.2 hb ht).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have ex : ∀ a ∈ wheel n, 0 < a ∧ (a:ℝ) ≤ exp u := by
    intro a ha
    obtain ⟨ha,hw⟩ := mem_filter.mp ha
    refine ⟨by omega,le_of_not_gt ?_⟩
    intro h
    exact Nat.find_min hex (mem_range.mp ha) ⟨h,hw⟩
  have hs : wheel n ⊆ smoothN P n := by
    intro a ha
    obtain ⟨h0,hx⟩ := ex a ha
    obtain ⟨ha,hw⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h0,(mem_range.mp ha).le⟩, fun p hp => ?_⟩
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    refine hP.2 p hpp ?_ ((show (p:ℝ) ≤ a by exact_mod_cast Nat.le_of_dvd h0 hpd).trans
      (hx.trans hD))
    by_contra! h
    have hd : p = 2 ∨ p = 3 := by
      have h2 := hpp.two_le
      have h4 : p ≠ 4 := by rintro rfl;exact (by decide : ¬ Nat.Prime 4) hpp
      omega
    rcases hd with rfl|rfl <;> omega
  have hw : wsum n = recipAct (wheel n) gate u := by
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨h0,hx⟩ := ex a ha
    rw [gate,if_pos (sub_nonneg.mpr ((Real.log_le_iff_le_exp (by positivity)).mpr hx))]
  rw [hw]
  exact (recip_sub hs gate_nn _).trans (smooth_le_act P n
    (fun p hp => by have := hP.1 p hp; omega) gate_nn gate_mono u)

end LadderPart

section PairPart

/-- Sum a first-difference bound on equal subdivisions. -/
lemma ramp_bound (G : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b)
    (h : ∀ t, a ≤ t → t ≤ b → ∀ d ≥ 0, d * (t+c) ≤ G (t+d) - G t) :
    (b^2-a^2)/2 + c*(b-a) ≤ G b - G a := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)^2/ε)
  have hn' : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  let d := (b-a) / n
  have hd : 0 ≤ d := div_nonneg (by linarith) hn'.le
  have he : (n:ℝ)*d = b-a := mul_div_cancel₀ _ hn'.ne'
  have hsum : ∀ k : ℕ, k ≤ n → ((a+k*d)^2-a^2)/2 + c*(k*d) ≤
      G (a+k*d) - G a + k*d^2/2 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hu : (k:ℝ)*d ≤ n*d := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show k ≤ n by omega)) hd
      have hh := h (a + k*d) (le_add_of_nonneg_right (by positivity)) (by linarith) d hd
      push_cast
      rw [show a+((k:ℝ)+1)*d=a+k*d+d by ring]
      linear_combination ih (by omega) + hh
  have hh := hsum n le_rfl
  rw [he,add_sub_cancel] at hh
  have herr : n*d^2/2 ≤ ε := by
    apply le_of_mul_le_mul_left _ hn'
    have ht := (div_lt_iff₀ hε).mp hn
    rw [←he,mul_pow] at ht
    nlinarith [sq_nonneg ((n:ℝ)*d)]
  linarith

def ramp (x : ℝ) : ℝ := max x 0

lemma ramp_incr (x : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    d * gate x ≤ ramp (x+d) - ramp x := by
  unfold ramp gate
  split
  · rename_i hx
    rw [max_eq_left hx,max_eq_left (by linarith)]
    linarith
  · rename_i hx
    rw [max_eq_right (by linarith : x ≤ 0)]
    linarith [le_max_right (x+d) (0:ℝ)]

lemma ramp_act {P : Finset ℕ} (hp : ∀ p ∈ P, 0 ≤ singleW p) (t : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    d * act P singleW gate t ≤ act P singleW ramp (t+d) - act P singleW ramp t := by
  unfold act
  rw [mul_sum,←sum_sub_distrib]
  refine sum_le_sum fun S hS => ?_
  rw [←mul_sub,mul_left_comm,add_sub_right_comm]
  exact mul_le_mul_of_nonneg_left (ramp_incr _ hd) (prod_nonneg fun p h =>
    hp p (mem_powerset.mp hS h))

lemma enough.pos {P : Finset ℕ} {D : ℝ} (hP : enough P D) : ∀ p ∈ P, 0 ≤ singleW p :=
  fun p hp => single_nn (by have := hP.1 p hp; omega)

lemma ramp_lower {P : Finset ℕ} {D u : ℝ} (hP : enough P D)
    (hu : 0 ≤ u) (hD : exp u ≤ D) :
    u^2/2 + 1.69*u - 0.9 ≤ 3 * act P singleW ramp u := by
  let G := fun x => 3 * act P singleW ramp x
  have aux (a b c : ℝ) (ha : 0 ≤ a) (hb : b ≤ u) (hab : a ≤ b)
      (hc : ∀ t ≥ a, c ≤ 1.39 + 0.30 * gate (t-3)) :
      (b^2-a^2)/2 + c*(b-a) ≤ G b - G a := by
    apply ramp_bound G a b c hab
    intro t hat htb d hd
    have h := sieve_harm hP (ha.trans hat) ((Real.exp_le_exp.mpr (htb.trans hb)).trans hD)
    have hh : t + c ≤ 3 * act P singleW gate t := by linarith [hc t hat]
    unfold G
    linear_combination d * hh + 3 * ramp_act hP.pos t hd
  have h0 : 0 ≤ G 0 :=
    mul_nonneg (by norm_num) (act_nn hP.pos (fun t => le_max_right t 0) 0)
  have hc : ∀ t ≥ (0:ℝ), (1.39:ℝ) ≤ 1.39 + 0.30 * gate (t-3) :=
    fun t _ => le_add_of_nonneg_right (mul_nonneg (by norm_num) (gate_nn _))
  change _ ≤ G u
  rcases le_total u 3 with h|h
  · linarith [aux 0 u 1.39 le_rfl le_rfl hu hc]
  have h1 := aux 0 3 1.39 le_rfl h (by norm_num) hc
  have h2 := aux 3 u 1.69 (by norm_num) le_rfl h (by
    intro t ht
    rw [gate,if_pos (sub_nonneg.mpr ht)]
    norm_num)
  linarith

lemma pair_lower {P : Finset ℕ} {D u : ℝ} (hP : enough P D)
    (hu : 0 ≤ u) (hD : exp u ≤ D) :
    u^2 + 6.76*u ≤ 18 * act P singleW (act P singleW gate) u := by
  have aux : act P singleW ramp u + 1.39 * act P singleW gate u +
      0.30 * act P singleW gate (u-3) ≤
      3 * act P singleW (act P singleW gate) u := by
    let W := act P singleW gate
    change _ ≤ 3 * act P singleW W u
    unfold act
    rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun S hs => ?_
    rw [mul_left_comm (1.39:ℝ),mul_left_comm (0.30:ℝ),mul_left_comm (3:ℝ),
      ←mul_add,←mul_add,sub_right_comm u (3:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p hp => hP.pos p (mem_powerset.mp hs hp))
    let t := u - ∑ p ∈ S, log p
    have ht : t ≤ u := sub_le_self _ (sum_nonneg fun p _ => log_natCast_nonneg p)
    change ramp t + 1.39 * gate t + 0.30 * gate (t-3) ≤ 3 * W t
    by_cases h : 0 ≤ t
    · rw [ramp,max_eq_left h,gate,if_pos h,mul_one]
      exact sieve_harm hP h ((Real.exp_le_exp.mpr ht).trans hD)
    have hn : 0 ≤ W t := act_nn hP.pos gate_nn t
    simp only [ramp,max_eq_right (not_le.mp h).le,gate,if_neg h,if_neg (show ¬0 ≤ t-3 by linarith)]
    linarith
  have h1 := ramp_lower hP hu hD
  have h2 : u+1.39 ≤ 3 * act P singleW gate u := by
    linarith [sieve_harm hP hu hD,gate_nn (u-3)]
  have h3 : u-3 ≤ 3 * act P singleW gate (u-3) := by
    rcases le_total (u-3) 0 with h|h
    · linarith [act_nn hP.pos gate_nn (u-3)]
    have h' := sieve_harm hP h ((Real.exp_le_exp.mpr (by linarith : u-3 ≤ u)).trans hD)
    linarith [gate_nn (u-3-3)]
  linarith

lemma pair_tangent {P : Finset ℕ} {D u z : ℝ} (hP : enough P D)
    (hz : 0 ≤ z) (hD : exp u ≤ D) :
    (2*z*(u+3.38)-z^2-11.43)/18 ≤ act P singleW (act P singleW gate) u := by
  rcases le_total 0 u with hu|hu
  · linarith [pair_lower hP hu hD,sq_nonneg (u+3.38-z)]
  have h0 := act_nn hP.pos (act_nn hP.pos gate_nn) u
  linarith [mul_nonpos_of_nonneg_of_nonpos hz hu,sq_nonneg (z-3.38)]

end PairPart

section BoostPart

def twoW (p : ℕ) := odds p 2
def bonus (p : ℕ) := 1/((p:ℝ)*(p-2))
def twice (p : ℕ) := singleW p + singleW p + singleW p * singleW p

lemma bonus_nn {p : ℕ} (hp : 5 ≤ p) : 0 ≤ bonus p := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast hp
  exact one_div_nonneg.mpr (mul_nonneg (by positivity) (by linarith))

lemma twice_nn {p : ℕ} (hp : 5 ≤ p) : 0 ≤ twice p := by
  have := single_nn (show 1 < p by omega)
  unfold twice
  positivity

lemma bonus_local {p : ℕ} (hp : 5 ≤ p) :
    bonus p + twice p + bonus p * twice p = twoW p := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  unfold bonus twice twoW odds singleW
  push_cast
  field_simp
  ring

lemma act_sub {S P : Finset ℕ} {w : ℕ → ℝ} {F : ℝ → ℝ}
    (hw : ∀ p ∈ P, 0 ≤ w p) (hF : ∀ u, 0 ≤ F u) (h : S ⊆ P) (u : ℝ) :
    act S w F u ≤ act P w F u := by
  apply sum_le_sum_of_subset_of_nonneg (powerset_mono.mpr h)
  intro T ht _
  exact mul_nonneg (prod_nonneg fun p hp => hw p (mem_powerset.mp ht hp)) (hF _)

def linLB (D z : ℝ) (G : ℝ → ℝ) (k l : ℝ) : Prop :=
  ∀ u : ℝ, exp u ≤ D → k*(2*z*(u+l)-z^2-11.43) ≤ G u

lemma lin_step {D z k l w t b : ℝ} {G : ℝ → ℝ} (h : linLB D z G k l)
    (hz : 0 ≤ z) (hk : 0 ≤ k) (hw : 0 ≤ w) (ht : 0 ≤ t) (hb : t ≤ b) :
    linLB D z (fun u => G u + w * G (u-t)) (k*(1+w)) (l-w*b/(1+w)) := by
  intro u hu
  have h0 := h u hu
  have h1 := h (u-t) ((Real.exp_le_exp.mpr (sub_le_self _ ht)).trans hu)
  apply le_trans _ (add_le_add h0 (mul_le_mul_of_nonneg_left h1 hw))
  have hn : 0 < 1+w := by positivity
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 2*k*z*w by positivity)]

lemma lin_insert {D z k l b : ℝ} {F : ℝ → ℝ} {p : ℕ} {S : Finset ℕ}
    (h : linLB D z (act S bonus F) k l)
    (hz : 0 ≤ z) (hk : 0 ≤ k) (hp : 5 ≤ p) (hn : p ∉ S) (hb : log p ≤ b) :
    linLB D z (act (insert p S) bonus F)
      (k*(1+bonus p)) (l - bonus p*b/(1+bonus p)) := by
  intro u hu
  rw [act_step hn]
  exact lin_step h hz hk (bonus_nn hp) (log_natCast_nonneg p) hb u hu

lemma base_bonus {P : Finset ℕ} {D z : ℝ} (hP : enough P D) (hz : 0 ≤ z) :
    linLB D z (act ∅ bonus (act P twice gate)) (1/18) 3.38 := by
  intro u hu
  rw [act_empty,div_mul_eq_mul_div,one_mul]
  exact (pair_tangent hP hz hu).trans (act_fold hP.pos hP.pos
    (z:=twice) (fun _ _ => rfl) gate_mono u)

lemma boosted {P : Finset ℕ} {D z : ℝ} (hP : enough P D) (hz : 0 ≤ z) :
    ∃ k l, (0.1859:ℝ) ≤ 3*k ∧ 2.45 + 2*1.099/3 ≤ l ∧
      linLB D z (act {13,11,7,5} bonus (act P twice gate)) k l := by
  have h5 := lin_insert (base_bonus hP hz) hz (by norm_num) (p:=5) (b:=1.61)
    (by decide) (by simp) (by norm_num;linarith [Real.log_five_lt_d9])
  norm_num [bonus] at h5
  have h7 := lin_insert h5 hz (by norm_num) (p:=7) (b:=1.955)
    (by decide) (by simp) (by simpa using log7up)
  norm_num [bonus] at h7
  have h11 := lin_insert h7 hz (by norm_num) (p:=11) (b:=2.402)
    (by decide) (by simp) (by simpa using log11up)
  norm_num [bonus] at h11
  have h13 := lin_insert h11 hz (by norm_num) (p:=13) (b:=2.569)
    (by decide) (by simp) (by simpa using log13up)
  norm_num [bonus] at h13
  exact ⟨_,_,by norm_num,by norm_num,h13⟩

lemma boosted_le {P : Finset ℕ} {D : ℝ} (hP : enough P D) (hd : 13 ≤ D) (u : ℝ) :
    act {13,11,7,5} bonus (act P twice gate) u ≤ act P twoW gate u := by
  have hp : {13,11,7,5} ⊆ P := by
    intro p h
    apply hP.2
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl <;> decide
    · simp only [mem_insert,mem_singleton] at h;omega
    · simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl <;> norm_num <;> linarith
  have hw := fun p (h : p ∈ P) => bonus_nn (hP.1 p h)
  have hv := fun p (h : p ∈ P) => twice_nn (hP.1 p h)
  exact (act_sub hw (act_nn hv gate_nn) hp u).trans
    (act_fold hw hv (fun p h => bonus_local (hP.1 p h)) gate_mono u)

lemma two_lower {P : Finset ℕ} {D : ℝ} (hP : enough P D) (hd : 13 ≤ D) :
    0.1859 * ((log D + 2.45)^2 - 11.43) ≤ mass (insert 3 P) twoW D := by
  have hd' : 0 < D := by linarith
  have hl : 0 ≤ log D := log_nonneg (by linarith)
  let z := log D+2.45
  have hz : 0 ≤ z := by unfold z; linarith
  have h3 : 3 ∉ P := fun h => by have := hP.1 3 h;omega
  have hpp : ∀ p ∈ insert 3 P, 0 < p := by
    intro p h
    rcases mem_insert.mp h with rfl|h
    · decide
    have := hP.1 p h
    omega
  obtain ⟨k,l,hk,hl',h⟩ := boosted hP hz
  have h' : linLB D z (act P twoW gate) k l := fun u hu =>
    (h u hu).trans (boosted_le hP hd _)
  have h'' := lin_step h' hz (by linarith) (w:=2) (by norm_num) (t:=log 3)
    (log_nonneg (by norm_num)) (b:=1.099) (by linarith [Real.log_three_lt_d9]) (log D)
    (exp_log hd').le
  rw [←act_mass hpp _ hd',act_step h3,show twoW 3 = 2 by norm_num [twoW,odds]]
  apply le_trans _ h''
  change 0.1859 * (z^2-11.43) ≤ _
  have hlog : log 3 ≤ log D := log_le_log (by norm_num) (by linarith)
  have h0 : 0 ≤ z^2-11.43 := by
    have hv : 3.5 ≤ z := by unfold z;linarith [Real.log_three_gt_d9]
    nlinarith
  apply mul_le_mul (by linarith : 0.1859 ≤ k*(1+2)) _ h0 (by linarith)
  have h1 : z ≤ log D+(l-2*1.099/(1+2)) := by unfold z;linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hz]

end BoostPart

section KapPart

def nu (s p : ℕ) := if p ∣ s then 1 else 2
def localW (s p : ℕ) := odds p (nu s p)
def liftW (p : ℕ) := ((p:ℝ)-1)/(p-2)
def bad (s : ℕ) := s.primeFactors.erase 2
def kap (s : ℕ) := ∏ p ∈ bad s, liftW p

lemma bad_large {s p : ℕ} (h : p ∈ bad s) : 2 < p := by
  obtain ⟨hne,hs⟩ := mem_erase.mp h
  have := (Nat.prime_of_mem_primeFactors hs).two_le
  omega

lemma lift_ge {p : ℕ} (hp : 2 < p) : 1 ≤ liftW p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  unfold liftW
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma kap_ge (s : ℕ) : 1 ≤ kap s := one_le_prod fun _ h => lift_ge (bad_large h)

lemma local_nn (s : ℕ) {p : ℕ} (hp : 2 < p) : 0 ≤ localW s p :=
  odds_nn (by unfold nu;split <;> omega)

lemma two_nn {p : ℕ} (hp : 2 < p) : 0 ≤ twoW p := odds_nn hp

lemma compare_one (s : ℕ) {p : ℕ} (hp : 2 < p) {a b : ℝ} (h : b ≤ a) :
    a + twoW p * b ≤ (if p ∣ s then liftW p else 1) * (a + localW s p * b) := by
  unfold localW nu
  split
  · have h' : (2:ℝ) < p := by exact_mod_cast hp
    have hp1 : 0 < (p:ℝ)-1 := by linarith
    have hp2 : 0 < (p:ℝ)-2 := by linarith
    unfold liftW twoW odds
    push_cast
    field_simp
    linarith
  · simp [twoW]

lemma mass_comparison (s : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, 2 < p)
    {Q : ℝ} (hQ : 0 ≤ Q) :
    mass P twoW Q ≤ (∏ p ∈ P, if p ∣ s then liftW p else 1) * mass P (localW s) Q := by
  induction P using Finset.induction_on generalizing Q with
  | empty => simp [mass]
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self ..)
    have hp0 : 0 < p := by omega
    have hP' := fun q (hq : q ∈ P) => hP q (mem_insert_of_mem hq)
    have hprod : 0 ≤ ∏ l ∈ P, if l ∣ s then liftW l else 1 := by
      apply prod_nonneg
      intro l hl
      split
      · linarith [lift_ge (hP' l hl)]
      exact zero_le_one
    have hm := mass_mono (w:=localW s) (fun l hl => local_nn s (hP' l hl))
      (div_le_self hQ (by exact_mod_cast (show 1 ≤ p by omega)) : Q / p ≤ Q)
    rw [mass_step hn hp0,mass_step hn hp0,prod_insert hn]
    apply (add_le_add (ih hP' hQ) (mul_le_mul_of_nonneg_left
      (ih hP' (show 0 ≤ Q/p by positivity)) (two_nn hp))).trans
    linear_combination (∏ l ∈ P, if l ∣ s then liftW l else 1) * compare_one s hp hm

lemma mass_kap {s : ℕ} (hs : 0 < s) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 2 < p) {Q : ℝ} (hQ : 0 ≤ Q) :
    mass P twoW Q ≤ kap s * mass P (localW s) Q := by
  apply (mass_comparison s (fun p hp => (hP p hp).2) hQ).trans
  apply mul_le_mul_of_nonneg_right
  · rw [←prod_filter]
    have h : P.filter (· ∣ s) ⊆ bad s := by
      intro p hp
      obtain ⟨hp,hd⟩ := mem_filter.mp hp
      obtain ⟨hpr,hg⟩ := hP p hp
      exact mem_erase.mpr ⟨hg.ne',Nat.mem_primeFactors.mpr ⟨hpr,hd,hs.ne'⟩⟩
    exact prod_le_prod_of_subset_of_one_le h
      (fun p hp => le_trans zero_le_one (lift_ge (bad_large (h hp))))
      (fun p hp _ => lift_ge (bad_large hp))
  apply sum_nonneg
  intro S hS
  split
  · exact prod_nonneg fun p hp => local_nn s (hP p (mem_powerset.mp hS hp)).2
  exact le_rfl

end KapPart

/-! ## Count pairs of primes on two affine forms -/

section RootsPart

/-- Simultaneously test q and csq+1 with q=dt+i and cd=8. -/
def fstN (d i t : ℕ) := d*t+i
def sndN (c s d i t : ℕ) := c*s*fstN d i t+1
def twin (c s d i t : ℕ) : Prop := (fstN d i t).Prime ∧ (sndN c s d i t).Prime

lemma affine_root {l a : ℕ} (hl : 0 < l) (hc : l.Coprime a) (b : ℕ) :
    ∃ r < l, ∀ t : ℕ, t%l = r → l ∣ a*t+b := by
  let f := fun n => (a*n+b)%l
  have hi : Set.InjOn f ↑(range l) := by
    intro x hx y hy hxy
    have h := Nat.ModEq.add_right_cancel (Nat.ModEq.refl b)
      (show a*x+b ≡ a*y+b [MOD l] from hxy)
    exact (Nat.ModEq.cancel_left_of_coprime hc h).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  have he : (range l).image f = range l :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ hl))
      (card_image_of_injOn hi).ge
  obtain ⟨r,hr,hr0⟩ := mem_image.mp (show 0 ∈ (range l).image f by rw [he]; exact mem_range.mpr hl)
  refine ⟨r,mem_range.mp hr,fun t ht => Nat.modEq_zero_iff_dvd.mp ?_⟩
  have h : t ≡ r [MOD l] := ht.trans (Nat.mod_eq_of_lt (mem_range.mp hr)).symm
  exact ((h.mul_left a).add_right b).trans (by simpa [Nat.ModEq,f] using hr0)

lemma mod_avoid {c s d i l : ℕ} {A : Finset ℕ}
    (hcd : c*d=8) (hl : l.Prime) (hl2 : 2 < l)
    (ha : ∀ t ∈ A, ¬ l ∣ fstN d i t ∧ ¬ l ∣ sndN c s d i t) :
    avoids A l (nu s l) := by
  have h8 : l.Coprime (c*d) := by
    rw [hcd,show 8=2^3 by decide,hl.coprime_iff_not_dvd]
    intro h
    have h' := Nat.le_of_dvd (by decide) (hl.dvd_of_dvd_pow h)
    omega
  have hd : l.Coprime d := Nat.Coprime.of_dvd_right (dvd_mul_left _ _) h8
  obtain ⟨x,hx,hx0⟩ := affine_root hl.pos hd i
  have hxn : ∀ a ∈ A, a % l ≠ x := fun a h b => (ha a h).1 (hx0 a b)
  unfold nu
  split
  · refine ⟨by omega,{x},singleton_subset_iff.mpr (mem_range.mpr hx),card_singleton _,?_⟩
    exact fun a h => fun h' => hxn a h (mem_singleton.mp h')
  rename_i hls
  have hc : l.Coprime c := Nat.Coprime.of_dvd_right (dvd_mul_right _ _) h8
  have hcs := (hc.mul_right (hl.coprime_iff_not_dvd.mpr hls)).mul_right hd
  obtain ⟨y,hy,hy0⟩ := affine_root hl.pos hcs (c*s*i+1)
  have hy1 : ∀ t : ℕ, t % l = y → l ∣ sndN c s d i t := by
    intro t ht
    simpa only [sndN,fstN,mul_add,←mul_assoc,add_assoc] using hy0 t ht
  have hxy : x ≠ y := by
    rintro rfl
    have h1 := hy1 x (Nat.mod_eq_of_lt hx)
    have h2 := dvd_mul_of_dvd_right (hx0 x (Nat.mod_eq_of_lt hx)) (c*s)
    exact hl.not_dvd_one ((Nat.dvd_add_right h2).mp h1)
  refine ⟨hl2,{x,y},?_,card_pair hxy,?_⟩
  · simp [insert_subset_iff,hx,hy]
  intro t ht h
  rcases mem_insert.mp h with h|h
  · exact hxn t ht h
  exact (ha t ht).2 (hy1 t (mem_singleton.mp h))

def bigPs (Q : ℝ) : Finset ℕ :=
  (Icc 5 ⌊Q⌋₊).filter Nat.Prime

lemma sufficient (Q : ℝ) : enough (bigPs Q) Q := by
  constructor
  · exact fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).1
  · exact fun p hp h h' => mem_filter.mpr ⟨mem_Icc.mpr ⟨h,Nat.le_floor h'⟩,hp⟩

lemma prime_mem_odd {Q : ℝ} (hQ : 13 ≤ Q) {l : ℕ}
    (hl : l ∈ insert 3 (bigPs Q)) : l.Prime ∧ 2 < l ∧ (l:ℝ) ≤ Q := by
  rcases mem_insert.mp hl with rfl|hl
  · exact ⟨by decide,by decide,by norm_num;linarith⟩
  obtain ⟨ht,hp⟩ := mem_filter.mp hl
  obtain ⟨h1,h2⟩ := mem_Icc.mp ht
  exact ⟨hp,by omega,(show (l:ℝ) ≤ ⌊Q⌋₊ by exact_mod_cast h2).trans
    (Nat.floor_le (by linarith))⟩

lemma twin_le {c s d i t : ℕ} (hcd : c*d = 8) (hs : 0 < s) :
    t ≤ fstN d i t ∧ t ≤ sndN c s d i t := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun e => by simp [e] at hcd
  have hc : 0 < c := Nat.pos_of_ne_zero fun e => by simp [e] at hcd
  have h : t ≤ fstN d i t := (Nat.le_mul_of_pos_left t hd).trans (Nat.le_add_right _ _)
  exact ⟨h,h.trans ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hc hs)).trans (Nat.le_add_right _ _))⟩

lemma twin_sieve {c s d i N : ℕ} {Q : ℝ} (hcd : c*d=8)
    (hs : 0 < s) (hQ : 13 ≤ Q) (A : Finset ℕ)
    (ha : ∀ t ∈ A, twin c s d i t ∧ Q < t ∧ t < N) :
    0.1859*((log Q + 2.45)^2-11.43)*A.card ≤ kap s * ((N:ℝ) + 2*Q^2) := by
  let P := insert 3 (bigPs Q)
  have h : ∀ p ∈ P, p.Prime ∧ avoids A p (nu s p) := by
    intro p hp
    obtain ⟨hl,hl',hq⟩ := prime_mem_odd hQ hp
    refine ⟨hl,mod_avoid (i:=i) hcd hl hl' ?_⟩
    intro t ht
    obtain ⟨⟨hq',hp'⟩,ht',_⟩ := ha t ht
    have hpt : p < t := by exact_mod_cast hq.trans_lt ht'
    obtain ⟨h1,h2⟩ := twin_le (i:=i) (t:=t) hcd hs
    exact ⟨fun e => (hpt.trans_le h1).ne ((Nat.prime_dvd_prime_iff_eq hl hq').mp e),
      fun e => (hpt.trans_le h2).ne ((Nat.prime_dvd_prime_iff_eq hl hp').mp e)⟩
  have hsieve := largeSieve A P (nu s) (fun t ht => (ha t ht).2.2) h (show 1 ≤ Q by linarith)
  have hlow := (two_lower (sufficient Q) hQ).trans (mass_kap hs (fun p hp =>
    ⟨(prime_mem_odd hQ hp).1,(prime_mem_odd hQ hp).2.1⟩) (by linarith))
  apply (mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg A.card)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsieve (le_trans zero_le_one (kap_ge s))

lemma log45up : log 4.5 ≤ 1.505 := by
  rw [show (4.5:ℝ)=3^2/2 by norm_num,log_div (by norm_num) (by norm_num),log_pow]
  norm_num
  linarith [Real.log_two_gt_d9,Real.log_three_lt_d9]

def edge (x : ℝ) := log x + 1.88

lemma edge_big {x : ℝ} (hx : 4096 ≤ x) : 10.19 ≤ edge x := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2^12)
    (show (2:ℝ)^12 ≤ x by norm_num; linarith)
  rw [log_pow] at h
  norm_num at h
  unfold edge
  linarith [Real.log_two_gt_d9]

lemma twin_count {c s d i n : ℕ} (hcd : c*d=8)
    (hs : 0 < s) (hn : 4096 ≤ n) (A : Finset ℕ)
    (ha : ∀ t ∈ A, twin c s d i t ∧ t ≤ n) :
    (A.card:ℝ) ≤ kap s * n * (23.7 / (edge ((n:ℝ)+1)^2-45.72)) + √(n:ℝ) := by
  have hn' : (4096:ℝ) ≤ n := by exact_mod_cast hn
  let Q := √((n:ℝ)+1) / 4.5
  have hQ : 13 ≤ Q := by
    unfold Q
    rw [le_div_iff₀ (by norm_num),Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  let B := A.filter fun t : ℕ => Q < (t:ℝ)
  let U := A.filter fun t : ℕ => ¬Q < (t:ℝ)
  have hu : (U.card:ℝ) ≤ √(n:ℝ) := by
    have h : U ⊆ range (⌊Q⌋₊ + 1) := by
      intro t ht
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_not_gt (mem_filter.mp ht).2)))
    have h' := card_le_card h
    rw [card_range] at h'
    have h'' : (U.card:ℝ) ≤ ⌊Q⌋₊ + (1:ℝ) := by exact_mod_cast h'
    apply h''.trans
    apply (add_le_add_left (Nat.floor_le (by linarith : 0 ≤ Q)) 1).trans
    rw [Real.le_sqrt (by linarith) (by positivity)]
    have hsQ : Q^2 = ((n:ℝ)+1)/4.5^2 := by
      unfold Q
      rw [div_pow,sq_sqrt (by positivity)]
    norm_num at hsQ
    nlinarith [sq_nonneg (Q-1)]
  rw [←card_filter_add_card_filter_not (s:=A) (fun t => Q < (t:ℝ)),Nat.cast_add]
  apply add_le_add _ hu
  have h := twin_sieve (i:=i) (N:=n+1) hcd hs hQ B (by
    intro t ht
    obtain ⟨ha',hq⟩ := mem_filter.mp ht
    exact ⟨(ha t ha').1,hq,Nat.lt_succ_of_le (ha t ha').2⟩)
  have hg := edge_big (show (4096:ℝ) ≤ n+1 by linarith)
  have hpos : 0 < edge ((n:ℝ)+1)^2-45.72 := by nlinarith
  have he : edge ((n:ℝ)+1) ≤ 2*(log Q+2.45) := by
    unfold Q edge
    rw [log_div (by positivity) (by norm_num),log_sqrt (by positivity)]
    linarith [log45up]
  have hd : edge ((n:ℝ)+1)^2-45.72 ≤ 4*((log Q+2.45)^2-11.43) := by
    nlinarith
  have hk := kap_ge s
  have hr : ((n+1:ℕ):ℝ) + 2*Q^2 ≤ 23.7*0.1859/4*n := by
    push_cast
    unfold Q
    rw [div_pow,sq_sqrt (by positivity)]
    norm_num
    linarith
  rw [←mul_div_assoc,le_div_iff₀ hpos]
  change (B.card:ℝ) * _ ≤ _
  apply (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg B.card)).trans
  have hr' := mul_le_mul_of_nonneg_left hr (show 0 ≤ kap s by linarith)
  linear_combination (4/0.1859) * h + (4/0.1859) * hr'

end RootsPart

/-! ## Partial summation with an explicit majorant -/

section TailPart

def cut (A : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ t ∈ A, if t ≤ n then (1:ℝ)/t - 1/n else 0

lemma cut_diff (A : Finset ℕ) (n : ℕ) :
    cut A (n+1) - cut A n = ((A.filter (· ≤ n)).card:ℝ) * (1/n - 1/((n:ℝ)+1)) := by
  unfold cut
  rw [←sum_sub_distrib,←nsmul_eq_mul,←sum_const,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : t ≤ n
  · simp only [if_pos h,if_pos (show t ≤ n+1 by omega),Nat.cast_add,Nat.cast_one]
    ring
  by_cases h' : t = n+1
  · subst t
    simp
  simp [h,show ¬ t ≤ n+1 by omega]

lemma cut_upper {A : Finset ℕ} {B : ℕ} (hB : ∀ t ∈ A, B ≤ t) (G : ℕ → ℝ)
    (hg : ∀ n ≥ B, 0 ≤ G n)
    (hh : ∀ n ≥ B, ((A.filter (· ≤ n)).card:ℝ) * (1/n - 1/((n:ℝ)+1)) ≤ G n - G (n+1)) :
    ∑ t ∈ A, (1:ℝ)/t ≤ G B := by
  have h : ∀ n ≥ B, cut A n + G n ≤ G B := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hc : cut A B = 0 := by
        apply sum_eq_zero
        intro t ht
        split
        · rw [show t=B by have := hB t ht;omega,sub_self]
        · rfl
      rw [hc,zero_add]
    | succ n hn ih => linarith [cut_diff A n,hh n hn]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (max (B:ℝ) (A.card/ε))
  obtain ⟨hn1,hn2⟩ := max_lt_iff.mp hn
  have hn' : B ≤ n := by exact_mod_cast hn1.le
  have hn0 := lt_of_le_of_lt (Nat.cast_nonneg B) hn1
  have hh' : (A.card:ℝ) * (1/(n:ℝ)) ≤ ε := by
    rw [←mul_div_assoc,mul_one,div_le_iff₀ hn0,mul_comm]
    exact ((div_lt_iff₀ hε).mp hn2).le
  apply le_trans _ (add_le_add (show cut A n ≤ G B by linarith [h n hn',hg n hn']) hh')
  unfold cut
  rw [←nsmul_eq_mul,←sum_const,←sum_add_distrib]
  refine sum_le_sum fun t _ => ?_
  split
  · linarith
  · rename_i ht
    rw [zero_add]
    exact one_div_le_one_div_of_le hn0 (by exact_mod_cast le_of_not_ge ht)

def major (K z : ℝ) := 1/z + K/(3*z^3)

lemma major_ge {K z : ℝ} (hk : 0 ≤ K) (hz : 0 < z) : 0 ≤ major K z := by
  unfold major; positivity

lemma major_diff {K x y : ℝ} (hK : 0 ≤ K) (hx : 0 < x) (hxy : x ≤ y) :
    (y-x)*(1/y^2+K/y^4) ≤ major K x - major K y := by
  have hy := hx.trans_le hxy
  have h1 : (y-x)*(1/y^2) ≤ 1/x-1/y := by
    field_simp
    nlinarith [sq_nonneg (y-x)]
  have h2 : (y-x)*(1/y^4) ≤ 1/(3*x^3)-1/(3*y^3) := by
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg (y-x))
      (show 0 ≤ 3*x^2 + 2*x*y + y^2 by positivity)]
  unfold major
  linear_combination h1 + K * h2

lemma sqrt_diff {x : ℝ} (hx : 0 < x) :
    √x * (1/x - 1/(x+1)) ≤ 2/√x - 2/√(x+1) := by
  have aux (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      a * (1/a^2 - 1/b^2) ≤ 2/a - 2/b := by
    field_simp
    nlinarith [sq_nonneg (a-b)]
  simpa only [Real.sq_sqrt hx.le,Real.sq_sqrt (show 0 ≤ x+1 by positivity)] using
    aux (√x) (√(x+1)) (by positivity) (by positivity)

lemma major_recip {K z : ℝ} (hK : 45.72 ≤ K) (hz : 10.19 ≤ z)
    (h : 45.72 * K ≤ (K-45.72)*z^2) :
    1/(z^2-45.72) ≤ 1/z^2 + K/z^4 := by
  have hz' : 0 < z := by linarith
  have hp : 0 < z^2 - 45.72 := by nlinarith
  field_simp
  linarith

lemma major_edge {K x : ℝ} (hx : 4096 ≤ x) (hK : 45.72 ≤ K)
    (hkx : 45.72 * K ≤ (K-45.72)*(edge x)^2) :
    x * (1/(edge (x+1)^2-45.72)) * (1/x - 1/(x+1)) ≤
      major K (edge x) - major K (edge (x+1)) := by
  have hx0 : 0 < x := by linarith
  have h1 : edge x ≤ edge (x+1) :=
    add_le_add_left (log_le_log hx0 (by linarith)) _
  have he := edge_big hx
  have h2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ edge x by linarith) h1 2) (sub_nonneg.mpr hK)
  apply le_trans _ (major_diff (by linarith : 0 ≤ K)
    (by linarith : 0 < edge x) h1)
  rw [mul_right_comm]
  have h3 : x * (1/x - 1/(x+1)) ≤ edge (x+1) - edge x := by
    have h := log_shift (show 0 < x+1 by positivity) hx0
    rw [show x-(x+1) = -1 by ring,neg_div] at h
    rw [show x * (1/x - 1/(x+1)) = 1/(x+1) by field_simp; ring]
    unfold edge
    linarith
  exact mul_le_mul h3 (major_recip hK (he.trans h1) (hkx.trans h2))
    (one_div_nonneg.mpr (by nlinarith)) (sub_nonneg.mpr h1)

def pot (s : ℕ) (K : ℝ) (n : ℕ) := kap s * 23.7 * major K (edge n) + 2 / √(n:ℝ)

lemma twin_tail {c s d i B : ℕ} (hcd : c*d=8)
    (hs : 0 < s) (hB : 4096 ≤ B) (A : Finset ℕ)
    (ha : ∀ t ∈ A, twin c s d i t ∧ B ≤ t)
    {K : ℝ} (hK : 45.72 ≤ K) (hkB : 45.72 * K ≤ (K-45.72)*(edge B)^2) :
    ∑ t ∈ A, (1:ℝ)/t ≤ pot s K B := by
  have hb : (4096:ℝ) ≤ B := by exact_mod_cast hB
  have hk : 0 ≤ kap s := zero_le_one.trans (kap_ge s)
  apply cut_upper (fun t ht => (ha t ht).2) (pot s K)
  · intro n hn
    have he := edge_big (hb.trans (Nat.cast_le.mpr hn))
    exact add_nonneg (mul_nonneg (by positivity) (major_ge (by linarith)
      (by linarith))) (by positivity)
  intro n hn
  have hn' : (4096:ℝ) ≤ n := hb.trans (Nat.cast_le.mpr hn)
  have hn0 : 0 < (n:ℝ) := by linarith
  have he := edge_big hb
  have h1 : edge B ≤ edge n := add_le_add_left
    (log_le_log (by linarith) (Nat.cast_le.mpr hn)) _
  have h2 := hkB.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ edge B) h1 2) (sub_nonneg.mpr hK))
  have hm := major_edge hn' hK h2
  have hA := twin_count (i:=i) hcd hs (hB.trans hn) (A.filter (· ≤ n))
    (fun t ht => ⟨(ha t (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩)
  have hpos : (0:ℝ) ≤ 1/n - 1/((n:ℝ)+1) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hn0 (by linarith))
  apply (mul_le_mul_of_nonneg_right hA hpos).trans
  unfold pot
  push_cast
  linear_combination kap s * 23.7 * hm + sqrt_diff hn0

lemma tail_by_numbers {c s d i B : ℕ} (hcd : c*d=8)
    (hs : 0 < s) (hB : 4096 ≤ B) (A : Finset ℕ)
    (ha : ∀ t ∈ A, twin c s d i t ∧ B ≤ t) {K L R J : ℝ}
    (hK : 45.72 ≤ K) (hL : 0 < L) (hLB : L ≤ edge B)
    (hJ : 0 < J) (hB' : J^2 ≤ B)
    (hkB : 45.72 * K ≤ (K-45.72)*L^2)
    (h : 23.7 * (1/L+K/(3*L^3)) + 2/J ≤ R) :
    ∑ t ∈ A, (1:ℝ)/t ≤ kap s * R := by
  have hK' : 0 ≤ K := by linarith
  have hk := kap_ge s
  have hk' : 0 ≤ kap s := by linarith
  have h1 := hkB.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hL.le hLB 2) (sub_nonneg.mpr hK))
  apply (twin_tail hcd hs hB A ha hK h1).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h hk')
  rw [mul_add,←mul_assoc]
  unfold pot major
  apply add_le_add
  · have h0 := hL.trans_le hLB
    gcongr
  have hj := (Real.le_sqrt hJ.le (by positivity)).mpr hB'
  exact (div_le_div_of_nonneg_left (by norm_num) hJ hj).trans
    (le_mul_of_one_le_left (by positivity) hk)

lemma edge_pow (n : ℕ) : (n:ℝ)*0.693 + 1.88 ≤ edge ((2^n:ℕ):ℝ) := by
  unfold edge
  push_cast
  rw [Real.log_pow]
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg n)) _

lemma tail24 {c s d i : ℕ} (hcd : c*d=8) (hs : 0 < s) (A : Finset ℕ)
    (ha : ∀ t ∈ A, twin c s d i t ∧ 16777216 ≤ t) :
    ∑ t ∈ A, (1:ℝ)/t ≤ kap s * 1.35 := by
  exact tail_by_numbers (K:=53) (L:=18.512) (J:=4096) hcd hs (by decide) A ha
    (by norm_num) (by norm_num) (by have := edge_pow 24;norm_num at this ⊢;linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma tail22 {c s d i : ℕ} (hcd : c*d=8) (hs : 0 < s) (A : Finset ℕ)
    (ha : ∀ t ∈ A, twin c s d i t ∧ 4194304 ≤ t) :
    ∑ t ∈ A, (1:ℝ)/t ≤ kap s * 1.48 := by
  exact tail_by_numbers (K:=55) (L:=17.126) (J:=2048) hcd hs (by decide) A ha
    (by norm_num) (by norm_num) (by have := edge_pow 22;norm_num at this ⊢;linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end TailPart

/-! ## Certified finite sieving using bit masks and parallel counting -/

section BitsPart

/- Parallel counting. Each bit position represents a possible t. The sieve
sets a bit only when one of the two forms has a proper divisor. -/
def ones (N : ℕ) : ℕ := (1 <<< N) - 1
def stripe (p b n : ℕ) := ones (p*n) / ones p * ones b

lemma ones_eq (N : ℕ) : ones N = 2^N - 1 := by simp [ones,Nat.shiftLeft_eq]

lemma stripe_succ {p : ℕ} (hp : 0 < p) (b n : ℕ) :
    stripe p b (n+1) = 2^p * stripe p b n + ones b := by
  have h : 0 < 2^p - 1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hp.ne')
  have he : 2^(p*(n+1))-1 = (2^p * ((2^(p*n)-1)/(2^p-1)) + 1) * (2^p - 1) := by
    have hd : 2^p - 1 ∣ 2^(p*n) - 1 :=
      Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right _ _)
    rw [add_mul,one_mul,mul_assoc,Nat.div_mul_cancel hd,Nat.mul_succ,pow_add]
    have h0 := Nat.two_pow_pos (p*n)
    have h1 := Nat.two_pow_pos p
    rw [Nat.mul_sub_left_distrib,mul_one,mul_comm (2^p) (2^(p*n))]
    have := Nat.mul_le_mul_right (2^p) h0
    omega
  unfold stripe
  simp only [ones_eq]
  rw [Nat.div_eq_of_eq_mul_left h he]
  ring

lemma stripe_bit {p b : ℕ} (hp : 0 < p) (hb : b ≤ p) (n i : ℕ) :
    (stripe p b n).testBit i = true ↔ i < p*n ∧ i%p < b := by
  induction n generalizing i with
  | zero => simp [stripe,ones_eq]
  | succ n ih =>
    have hb' : ones b < 2^p := by
      rw [ones_eq]
      exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.pow_le_pow_right
        (by decide) hb)
    rw [stripe_succ hp,Nat.testBit_two_pow_mul_add _ hb',Nat.mul_succ]
    split
    · rename_i h
      rw [ones_eq,Nat.testBit_two_pow_sub_one,decide_eq_true_eq,Nat.mod_eq_of_lt h]
      omega
    · rename_i h
      rw [ih]
      have he : (i-p)%p = i%p := by
        conv_rhs => rw [←Nat.sub_add_cancel (le_of_not_gt h)]
        rw [Nat.add_mod_right]
      rw [he]
      omega

def piece (x a b : ℕ) := (x >>> a) % 2^b

lemma piece_bit (x a b i : ℕ) :
    (piece x a b).testBit i = true ↔ i < b ∧ x.testBit (a+i) = true := by
  simp [piece,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

lemma piece_lt (x a b : ℕ) : piece x a b < 2^b := Nat.mod_lt _ (Nat.two_pow_pos _)

def checker (M b : ℕ) := stripe (2*b) b (M/(2*b))

lemma piece_mask (x M b j : ℕ) (hb : 0 < b) (hj : (j+1)*(2*b) ≤ M) :
    piece (x &&& checker M b) (j*(2*b)) (2*b) = piece x (j*(2*b)) b := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [piece_bit,piece_bit,Nat.testBit_and,Bool.and_eq_true,checker,
    stripe_bit (by omega) (by omega),Nat.add_comm (j*(2*b)),Nat.add_mul_mod_self_right]
  rw [Nat.add_mul,one_mul] at hj
  have hq : (j+1)*(2*b) ≤ (2*b)*(M/(2*b)) := by
    rw [mul_comm (2*b)]
    exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le (by omega)).mpr
      (by rw [Nat.add_mul,one_mul];exact hj))
  rw [Nat.add_mul,one_mul] at hq
  by_cases hi : i < 2*b
  · rw [Nat.mod_eq_of_lt hi,Nat.add_comm i (j*(2*b))]
    simp only [hi,show j*(2*b)+i < (2*b)*(M/(2*b)) by omega,true_and]
    exact and_comm
  simp [hi,show ¬ i < b by omega]

lemma low_zero (x M b j : ℕ) (hb : 0 < b) :
    (x &&& checker M b) % 2^((j+1)*(2*b)) < 2^(j*(2*b)+(2*b-1)) := by
  let a := j*(2*b)+(2*b-1)
  have ha : (j+1)*(2*b) = a+1 := by unfold a;rw [add_mul,one_mul];omega
  have he : (checker M b).testBit a ≠ true := by
    rw [ne_eq,checker,stripe_bit (by omega) (by omega)]
    unfold a
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : 2*b-1 < 2*b)]
    omega
  rw [ha]
  have hh : (x &&& checker M b) % 2^(a+1) = (x &&& checker M b) % 2^a := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : i = a
    · subst i
      simp [Nat.testBit_mod_two_pow,Nat.testBit_and,he]
    simp only [Nat.testBit_mod_two_pow,show (i < a+1) = (i < a) by
      apply propext;omega]
  rw [hh]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

def mix (M b x : ℕ) :=
  (x &&& checker M b) + ((x >>> b) &&& checker M b)

lemma piece_mix (x M b j : ℕ) (hb : 0 < b) (hj : (j+1)*(2*b) ≤ M) :
    piece (mix M b x) (j*(2*b)) (2*b) =
      piece x (2*j*b) b + piece x ((2*j+1)*b) b := by
  have hc : (x &&& checker M b) % 2^(j*(2*b)) +
      ((x >>> b) &&& checker M b) % 2^(j*(2*b)) < 2^(j*(2*b)) := by
    cases j with
    | zero => simp [Nat.mod_one]
    | succ j =>
      have h1 := low_zero x M b j hb
      have h2 := low_zero (x >>> b) M b j hb
      have he : (j+1)*(2*b) = j*(2*b)+(2*b-1)+1 := by rw [add_mul,one_mul];omega
      apply (Nat.add_lt_add h1 h2).trans_le
      rw [he,pow_succ]
      omega
  have h : ∀ a y z k : ℕ, y % 2^a + z % 2^a < 2^a →
      piece (y+z) a k = (piece y a k + piece z a k) % 2^k := by
    intro a y z k ht
    simp only [piece,Nat.shiftRight_eq_div_pow,Nat.add_div_eq_of_add_mod_lt ht]
    exact Nat.add_mod _ _ _
  rw [mix,h _ _ _ _ hc,piece_mask x M b j hb hj,piece_mask _ M b j hb hj]
  have h1 : j*(2*b) = 2*j*b := by ring
  have h2 : piece (x >>> b) (j*(2*b)) b = piece x ((2*j+1)*b) b := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [piece_bit,piece_bit,Nat.testBit_shiftRight,show b+(j*(2*b)+i)=(2*j+1)*b+i by ring]
  rw [h2,h1,Nat.mod_eq_of_lt]
  apply (Nat.add_lt_add (piece_lt _ _ _) (piece_lt _ _ _)).trans_le
  rw [←mul_two,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def reduceBits (M x k : ℕ) :=
  (List.range k).foldl (fun y i => mix M (2^i) y) x

def pc (e x : ℕ) := reduceBits (2^e) x e % (1 <<< (2^e))

lemma reduced (M x k j : ℕ) (hj : (j+1)*2^k ≤ M) :
    piece (reduceBits M x k) (j*2^k) (2^k) =
      ∑ t ∈ range (2^k), if x.testBit (j*2^k+t) then 1 else 0 := by
  induction k generalizing j with
  | zero =>
    simp only [reduceBits,List.range_zero,List.foldl_nil,pow_zero,mul_one,range_one,
      sum_singleton,add_zero,piece,Nat.shiftRight_eq_div_pow,Nat.testBit_eq_decide_div_mod_eq,
      decide_eq_true_eq,pow_one]
    split <;> omega
  | succ k ih =>
    have he : reduceBits M x (k+1) = mix M (2^k) (reduceBits M x k) := by
      simp [reduceBits,List.range_succ]
    rw [pow_succ'] at hj
    rw [pow_succ',he,piece_mix _ _ _ _ (by positivity) hj]
    have h1 : (2*j+1)*2^k ≤ M := by
      apply le_trans _ hj
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    have h2 : (2*j+1+1)*2^k ≤ M := by
      apply le_trans _ hj
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    rw [ih _ h1,ih _ h2,show j*(2*2^k)=2*j*2^k by ring,show 2*2^k=2^k+2^k by ring,
      sum_range_add]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [show (2*j+1)*2^k+i=2*j*2^k+(2^k+i) by ring]

lemma pc_eq (e x : ℕ) :
    pc e x = ((range (2^e)).filter (fun t => x.testBit t)).card := by
  have h := reduced (2^e) x e 0 (by simp)
  simp only [zero_mul,zero_add,piece,Nat.shiftRight_zero,sum_boole,Nat.cast_id] at h
  simpa only [pc,Nat.shiftLeft_eq,one_mul] using h

lemma pc_remaining (e x a : ℕ) :
    2^e - pc e (x >>> a) = ((Ico a (a+2^e)).filter (fun t => x.testBit t ≠ true)).card := by
  rw [pc_eq]
  have h := card_filter_add_card_filter_not (s:=range (2^e)) (fun t => (x >>> a).testBit t)
  rw [card_range] at h
  conv_lhs => lhs; rw [←h]
  rw [Nat.add_sub_cancel_left]
  apply card_bij (fun t _ => a+t)
  · intro t ht
    simp only [mem_filter,mem_range,Nat.testBit_shiftRight] at ht
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,ht.2⟩
  · intro i _ j _ h
    omega
  · intro t ht
    obtain ⟨h1,h2⟩ := mem_filter.mp ht
    obtain ⟨h1,h3⟩ := mem_Ico.mp h1
    refine ⟨t-a,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
    rw [Nat.testBit_shiftRight,Nat.add_sub_of_le h1]
    exact h2

end BitsPart

section SieveBitsPart

def smallTests : List ℕ :=
  [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,
    71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,
    163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257]
def tests (s : ℕ) : List ℕ :=
  if s = 1 then smallTests ++
    [263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,
    373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,
    479,487,491,499]
  else smallTests

def rod (M p a b : ℕ) : ℕ :=
  let r := (p-b%p)*((a%p)^(p-2)%p)%p
  if 1 < p ∧ p ≤ 499 ∧ (a*r+b)%p=0 then stripe p 1 (M/p+1) <<< r else 0

lemma rod_safe {a b t : ℕ} (h : (a*t+b).Prime) (ht : 499 < a*t+b) (M p : ℕ) :
    (rod M p a b).testBit t ≠ true := by
  unfold rod
  dsimp only
  split
  · rename_i hr
    let r := (p-b%p)*((a%p)^(p-2)%p)%p
    have hp := hr.1
    have h0 : p ∣ a*r+b := Nat.dvd_of_mod_eq_zero hr.2.2
    change (stripe p 1 (M/p+1) <<< r).testBit t ≠ true
    rw [ne_eq,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      stripe_bit (by omega) (by omega)]
    rintro ⟨htr,_,he⟩
    have hd : p ∣ t-r := Nat.dvd_of_mod_eq_zero (by omega)
    have h1 := dvd_add (dvd_mul_of_dvd_right hd a) h0
    rw [←add_assoc,←mul_add,Nat.sub_add_cancel htr] at h1
    rcases (Nat.dvd_prime h).mp h1 with e|e <;> omega
  · simp

def marked (M c s d i : ℕ) : ℕ :=
  (tests s).foldl (fun x p => x ||| rod M p d i ||| rod M p (c*s*d) (c*s*i+1)) 0

lemma marked_safe {c s d i t : ℕ} (hcd : c*d=8) (hs : 0 < s) (ht : 512 ≤ t)
    (htw : twin c s d i t) (M : ℕ) : (marked M c s d i).testBit t ≠ true := by
  have h1 := twin_le (t:=t) (i:=i) hcd hs
  have hq : 499 < d*t+i := by unfold fstN at h1;omega
  have he : c*s*d*t+(c*s*i+1) = sndN c s d i t := by unfold sndN fstN;ring
  have h2 : 499 < c*s*d*t+(c*s*i+1) := he.symm ▸ (by omega : 499 < sndN c s d i t)
  have h3 : (c*s*d*t+(c*s*i+1)).Prime := he.symm ▸ htw.2
  suffices h : ∀ l : List ℕ, ∀ x : ℕ, x.testBit t ≠ true →
      (l.foldl (fun y p => y ||| rod M p d i ||| rod M p (c*s*d) (c*s*i+1)) x).testBit t ≠ true from
    h (tests s) 0 (by simp)
  intro l
  induction l with
  | nil => exact fun _ hx => hx
  | cons p l ih =>
    intro x hx
    apply ih
    simp only [ne_eq,Nat.testBit_or,Bool.or_eq_true]
    exact fun h => h.elim (fun h' => h'.elim hx (rod_safe htw.1 hq M p))
      (rod_safe h3 h2 M p)

def seg (s e j x : ℕ) : ℕ :=
  let a := (8+j)*2^e
  if a+2^e ≤ 16384/s then 0 else
    ((2^e-pc e (x >>> a))*1000000000+a-1)/a

def midCount (m c s d i : ℕ) : ℕ :=
  let x := marked (2^m) c s d i
  (List.range (m-9)).foldl (fun h e =>
    (List.range 8).foldl (fun y j => y + seg s (e+6) j x) h) 0

def scale (s : ℕ) := if s = 1 then 23 else 22
def indexN (c s : ℕ) := if c = 2 then s%4 else 1

def mill (s : ℕ) : ℕ :=
  match s with
  | 1 => 132
  | 3 => 370
  | 5 => 270
  | 7 => 250
  | 9 => 440
  | 11 => 250
  | 13 => 250
  | 15 => 640
  | 17 => 260
  | 19 => 260
  | 21 => 590
  | 23 => 260
  | 25 => 340
  | 27 => 510
  | 29 => 280
  | 31 => 270
  | _ => 0

def passed (c s : ℕ) : Prop :=
  midCount (scale s) c s (8/c) (indexN c s) ≤ mill s * 1000000

end SieveBitsPart

section CertPart

set_option maxRecDepth 2048 in
lemma valid_2_1 : passed 2 1 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_1 : passed 4 1 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_3 : passed 2 3 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_3 : passed 4 3 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_5 : passed 2 5 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_5 : passed 4 5 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_7 : passed 2 7 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_7 : passed 4 7 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_9 : passed 2 9 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_9 : passed 4 9 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_11 : passed 2 11 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_11 : passed 4 11 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_13 : passed 2 13 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_13 : passed 4 13 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_15 : passed 2 15 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_15 : passed 4 15 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_17 : passed 2 17 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_17 : passed 4 17 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_19 : passed 2 19 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_19 : passed 4 19 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_21 : passed 2 21 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_21 : passed 4 21 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_23 : passed 2 23 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_23 : passed 4 23 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_25 : passed 2 25 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_25 : passed 4 25 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_27 : passed 2 27 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_27 : passed 4 27 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_29 : passed 2 29 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_29 : passed 4 29 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_2_31 : passed 2 31 := by
  unfold passed
  decide +kernel
set_option maxRecDepth 2048 in
lemma valid_4_31 : passed 4 31 := by
  unfold passed
  decide +kernel

end CertPart

section MiddlePart

lemma ceil_quot (x a : ℕ) (ha : 0 < a) : x ≤ (x+a-1)/a*a := by
  have h := Nat.mod_lt (x+a-1) ha
  have h' := Nat.div_add_mod (x+a-1) a
  rw [mul_comm]
  omega

def fee (A : Finset ℕ) (t : ℕ) : ℝ := if t ∈ A then 1/(t:ℝ) else 0

lemma seg_le {s x : ℕ} {A : Finset ℕ} (ha : ∀ t ∈ A, 16384/s ≤ t ∧ x.testBit t ≠ true)
    (e j : ℕ) :
    (∑ t ∈ Ico ((8+j)*2^e) ((8+j)*2^e+2^e), fee A t) ≤ (seg s e j x:ℝ)/1000000000 := by
  let a := (8+j)*2^e
  let T := Ico a (a+2^e)
  have hpos : 0 < a := by unfold a;positivity
  have hsum : (∑ t ∈ T, fee A t) = ∑ t ∈ T ∩ A, 1/(t:ℝ) :=
    sum_ite_mem _ _ _
  rw [hsum]
  unfold seg
  dsimp only
  split
  · rename_i h
    have he : T ∩ A = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨ht,ht'⟩ := mem_inter.mp ht
      exact (lt_of_lt_of_le (mem_Ico.mp ht).2 h).not_ge (ha t ht').1
    rw [he,sum_empty,Nat.cast_zero,zero_div]
  · let m := 2^e - pc e (x >>> a)
    have hc : (T ∩ A).card ≤ m := by
      unfold m
      rw [pc_remaining]
      refine card_le_card fun t ht => ?_
      exact mem_filter.mpr ⟨(mem_inter.mp ht).1,(ha t (mem_inter.mp ht).2).2⟩
    calc
      _ ≤ ∑ _t ∈ T ∩ A, 1/(a:ℝ) := by
        refine sum_le_sum fun t ht => one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast (mem_Ico.mp (mem_inter.mp ht).1).1
      _ ≤ (m:ℝ)/a := by
        rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast ceil_quot (m*1000000000) a hpos

lemma fold_range (n : ℕ) (f : ℕ → ℕ) (b : ℕ) :
    (List.range n).foldl (fun x j => x + f j) b = b + ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,ih,sum_range_succ,add_assoc]

lemma count_eq (m c s d i : ℕ) :
    midCount m c s d i = ∑ r ∈ range (m-9), ∑ j ∈ range 8,
      seg s (r+6) j (marked (2^m) c s d i) := by
  simp only [midCount,fold_range,zero_add]

lemma mid_le (b : ℕ) {s M x : ℕ} {A : Finset ℕ}
    (ha : ∀ t ∈ A, 16384/s ≤ t ∧ x.testBit t ≠ true) :
    (∑ t ∈ Ico (2^(b+3)) (2^(M+(b+3))), fee A t) ≤
    (↑(∑ r ∈ range M, ∑ j ∈ range 8, seg s (r+b) j x):ℝ)/1000000000 := by
  have aux (e n : ℕ) : (∑ t ∈ Ico (8*2^e) ((8+n)*2^e), fee A t) ≤
      (↑(∑ j ∈ range n, seg s e j x):ℝ)/1000000000 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h : 8*2^e ≤ (8+n)*2^e := Nat.mul_le_mul_right _ (by omega)
      rw [←add_assoc,add_mul (8+n),one_mul,
        ← sum_Ico_consecutive _ h (Nat.le_add_right _ _),sum_range_succ,Nat.cast_add,add_div]
      exact add_le_add ih (seg_le ha e n)
  induction M with
  | zero => simp
  | succ M ih =>
    have h : (2^(b+3)) ≤ 2^(M+(b+3)) := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show b+3 ≤ M+(b+3) by omega)
    have he : 2^(M+1+(b+3))=2^(M+(b+3))*2 := by rw [show M+1+(b+3)=M+(b+3)+1 by omega,pow_succ]
    rw [he,←sum_Ico_consecutive _ h (by omega),sum_range_succ,Nat.cast_add,add_div]
    apply add_le_add ih
    have hh := aux (M+b) 8
    rw [show 2^(M+(b+3)) = 8*2^(M+b) by rw [show M+(b+3)=3+(M+b) by omega,pow_add];rfl,
      show 8*2^(M+b)*2=(8+8)*2^(M+b) by ring]
    exact hh

lemma trials_done {c s : ℕ} (hc : c = 2 ∨ c = 4) (hs : s % 2 = 1) (hs' : s ≤ 31) :
    passed c s := by
  have h : s = 1 ∨ s = 3 ∨ s = 5 ∨ s = 7 ∨ s = 9 ∨ s = 11 ∨ s = 13 ∨ s = 15 ∨ s = 17 ∨ s = 19 ∨ s = 21 ∨ s = 23 ∨ s = 25 ∨ s = 27 ∨ s = 29 ∨ s = 31 := by omega
  rcases hc with rfl|rfl
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact valid_2_1
    · exact valid_2_3
    · exact valid_2_5
    · exact valid_2_7
    · exact valid_2_9
    · exact valid_2_11
    · exact valid_2_13
    · exact valid_2_15
    · exact valid_2_17
    · exact valid_2_19
    · exact valid_2_21
    · exact valid_2_23
    · exact valid_2_25
    · exact valid_2_27
    · exact valid_2_29
    · exact valid_2_31
  · rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact valid_4_1
    · exact valid_4_3
    · exact valid_4_5
    · exact valid_4_7
    · exact valid_4_9
    · exact valid_4_11
    · exact valid_4_13
    · exact valid_4_15
    · exact valid_4_17
    · exact valid_4_19
    · exact valid_4_21
    · exact valid_4_23
    · exact valid_4_25
    · exact valid_4_27
    · exact valid_4_29
    · exact valid_4_31

lemma coef {c : ℕ} (hc : c = 2 ∨ c = 4) : c * (8/c) = 8 := by
  rcases hc with rfl|rfl <;> decide

lemma t_min {c s t : ℕ} (hc : c = 2 ∨ c = 4) (hs : 0 < s)
    (ht : 131072 < sndN c s (8/c) (indexN c s) t) : 16384/s ≤ t := by
  have h : c * indexN c s < 8 := by
    unfold indexN
    rcases hc with rfl|rfl <;> norm_num
    omega
  have hk : c*s*indexN c s + 1 ≤ 8*s := by
    rw [mul_right_comm]
    exact Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_right h hs)
  have he : sndN c s (8/c) (indexN c s) t = 8*s*t + c*s*indexN c s+1 := by
    unfold sndN fstN
    rw [mul_add,←mul_assoc,mul_right_comm c s (8/c),coef hc]
  by_contra! h'
  have h'' : (t+1)*s ≤ 16384 := (Nat.le_div_iff_mul_le hs).mp h'
  rw [he] at ht
  rw [add_mul,one_mul,mul_comm t s] at h''
  rw [mul_assoc] at ht
  omega

lemma checked_middle {c s : ℕ} (hc : c = 2 ∨ c = 4) (hs : s%2=1) (h31 : s ≤ 31)
    (A : Finset ℕ) (ha : ∀ t ∈ A, twin c s (8/c) (indexN c s) t ∧
      131072 < sndN c s (8/c) (indexN c s) t ∧ t < 2^scale s) :
    ∑ t ∈ A, (1:ℝ)/t ≤ (mill s:ℝ)/1000 := by
  have hs0 : 0 < s := by omega
  have hlo : 512 ≤ 16384/s := (Nat.le_div_iff_mul_le hs0).mpr (by omega)
  have ha' : A ⊆ Ico 512 (2^scale s) := by
    intro t ht
    exact mem_Ico.mpr ⟨hlo.trans (t_min hc hs0 (ha t ht).2.1),(ha t ht).2.2⟩
  have hb := trials_done hc hs h31
  unfold passed at hb
  rw [count_eq] at hb
  have hm := mid_le 6 (M:=scale s-9) (s:=s) (x:=marked (2^scale s) c s (8/c) (indexN c s))
    (A:=A) (fun t ht => ⟨t_min hc hs0 (ha t ht).2.1,
      marked_safe (coef hc) hs0 (mem_Ico.mp (ha' ht)).1 (ha t ht).1 _⟩)
  have he : 9 ≤ scale s := by unfold scale;split <;> decide
  rw [show 6+3=9 by decide,show (2:ℕ)^9=512 by decide] at hm
  unfold fee at hm
  rw [Nat.sub_add_cancel he,sum_ite_mem,inter_eq_right.mpr ha'] at hm
  apply hm.trans
  have hbc := Nat.cast_le (α:=ℝ) |>.mpr hb
  push_cast at hbc ⊢
  linarith

end MiddlePart

section GainPart

/- The two largest windows for s=1 are checked independently to keep
the memory use of each kernel calculation small. -/
def window (c a : ℕ) := marked (2^22) c 1 (8/c) ((8/c)*a+1)

lemma window_safe {c a t : ℕ} (hc : c=2 ∨ c=4) (ha : 8388608 ≤ a)
    (h : twin c 1 (8/c) 1 (a+t)) : (window c a).testBit t ≠ true := by
  have he : fstN (8/c) 1 (a+t) = (8/c)*t+((8/c)*a+1) := by unfold fstN;ring
  let d := 8/c
  let i := (8/c)*a+1
  have h1 : (d*t+i).Prime := he ▸ h.1
  have h2 : (c*1*d*t+(c*1*i+1)).Prime := by
    have hh := h.2
    unfold sndN at hh
    rw [he,mul_add,←mul_assoc,add_assoc] at hh
    exact hh
  have hp : 499 < d*t+i := by
    unfold d i
    rcases hc with rfl|rfl <;> norm_num <;> omega
  have hq : 499 < c*1*d*t+(c*1*i+1) := by
    unfold d i
    rcases hc with rfl|rfl <;> norm_num <;> omega
  suffices aux : ∀ l : List ℕ, ∀ x : ℕ, x.testBit t ≠ true →
      (l.foldl (fun y p => y ||| rod (2^22) p d i |||
        rod (2^22) p (c*1*d) (c*1*i+1)) x).testBit t ≠ true from
    aux (tests 1) 0 (by simp)
  intro l
  induction l with
  | nil => exact fun _ hx => hx
  | cons p l ih =>
    intro x hx
    apply ih
    simp only [ne_eq,Nat.testBit_or,Bool.or_eq_true]
    exact fun h => h.elim (fun h' => h'.elim hx (rod_safe h1 hp _ p))
      (rod_safe h2 hq _ p)

lemma window_count {c a : ℕ} (hc : c=2 ∨ c=4) (ha : a=8388608 ∨ a=12582912) :
    2^22 - pc 22 (window c a) ≤ 90596 := by
  rcases hc with rfl|rfl <;> rcases ha with rfl|rfl <;> decide +kernel

lemma window_sum {c a : ℕ} (hc : c=2 ∨ c=4) (ha : a=8388608 ∨ a=12582912)
    (A : Finset ℕ) (h : ∀ t ∈ A, twin c 1 (8/c) 1 t ∧ a ≤ t ∧ t < a+2^22) :
    ∑ t ∈ A, (1:ℝ)/t ≤ 90596 / (a:ℝ) := by
  have ha0 : 0 < a := by omega
  have ht : A.card ≤ ((range (2^22)).filter fun t => (window c a).testBit t ≠ true).card := by
    apply card_le_card_of_injOn (fun t => t-a)
    · intro t ht
      obtain ⟨h1,h2,h3⟩ := h t ht
      refine mem_filter.mpr ⟨mem_range.mpr (by dsimp only;omega),window_safe hc (by omega) ?_⟩
      rwa [Nat.add_sub_of_le h2]
    intro t ht u hu e
    have := (h t ht).2.1
    have := (h u hu).2.1
    dsimp only at e
    omega
  have hc' : A.card ≤ 90596 := by
    have hh := window_count hc ha
    rw [pc_eq] at hh
    have h' := card_filter_add_card_filter_not (s:=range (2^22))
      (fun t => (window c a).testBit t)
    rw [card_range] at h'
    apply ht.trans
    have hs := Nat.sub_eq_of_eq_add' h'.symm
    simpa only [hs] using hh
  apply (sum_le_sum (g:=fun _ => 1/(a:ℝ)) (fun t ht => one_div_le_one_div_of_le
    (by positivity) (by exact_mod_cast (h t ht).2.1))).trans
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc') (by positivity)

lemma single_tail {c : ℕ} (hc : c=2 ∨ c=4) (A : Finset ℕ)
    (h : ∀ t ∈ A, twin c 1 (8/c) 1 t ∧ 8388608 ≤ t) :
    ∑ t ∈ A, (1:ℝ)/t ≤ 1.368 := by
  let B := A.filter (· < 16777216)
  have h1 := window_sum hc (Or.inl rfl : 8388608=8388608 ∨ 8388608=12582912)
    (B.filter (· < 12582912)) (by
      intro t ht
      obtain ⟨ht1,ht2⟩ := mem_filter.mp ht
      exact ⟨(h t (mem_filter.mp ht1).1).1,(h t (mem_filter.mp ht1).1).2,ht2⟩)
  have h2 := window_sum (a:=12582912) hc (Or.inr rfl)
    (B.filter fun t => ¬t < 12582912) (by
      intro t ht
      obtain ⟨ht1,ht2⟩ := mem_filter.mp ht
      exact ⟨(h t (mem_filter.mp ht1).1).1,le_of_not_gt ht2,(mem_filter.mp ht1).2⟩)
  have h3 := tail24 (i:=1) (coef hc) (s:=1) (by decide)
    (A.filter fun t => ¬t < 16777216)
    (fun t ht => ⟨(h t (mem_filter.mp ht).1).1,le_of_not_gt (mem_filter.mp ht).2⟩)
  rw [←sum_filter_add_sum_filter_not A (· < 16777216)]
  have he : kap 1 = 1 := by simp [kap,bad]
  rw [he] at h3
  apply (add_le_add _ h3).trans (show (0.018:ℝ)+1*1.35 ≤ 1.368 by norm_num)
  change (∑ t ∈ B, (1:ℝ)/t) ≤ _
  rw [←sum_filter_add_sum_filter_not B (· < 12582912)]
  exact (add_le_add h1 h2).trans (by norm_num)

/-- For larger s the first form alone suffices up to 2^16. -/
def qmask (d i : ℕ) := smallTests.foldl (fun x p => x ||| rod (2^16) p d i) 0

lemma qmask_safe {d i t : ℕ} (h : (d*t+i).Prime) (ht : 499 < d*t+i) :
    (qmask d i).testBit t ≠ true := by
  suffices aux : ∀ l : List ℕ, ∀ x : ℕ, x.testBit t ≠ true →
      (l.foldl (fun y p => y ||| rod (2^16) p d i) x).testBit t ≠ true from
    aux smallTests 0 (by simp)
  intro l
  induction l with
  | nil => exact fun _ hx => hx
  | cons p l ih =>
    intro x hx
    apply ih
    simp only [ne_eq,Nat.testBit_or,Bool.or_eq_true]
    exact fun h' => h'.elim hx (rod_safe h ht _ p)

def qCount (d i : ℕ) : ℕ :=
  let x := qmask d i
  (List.range 8).foldl (fun h e =>
    (List.range 8).foldl (fun y j => y + seg 0 (e+5) j x) h) 0

lemma qCount_le {c s : ℕ} (hc : c=2 ∨ c=4) (hs : s%2=1) :
    qCount (8/c) (indexN c s) ≤ 1330000000 := by
  unfold indexN
  rcases hc with rfl|rfl
  · rw [if_pos rfl]
    rcases (by omega : s%4=1 ∨ s%4=3) with h|h <;> rw [h] <;> decide +kernel
  rw [if_neg (by decide)]
  decide +kernel

lemma qSum_le {c s : ℕ} (hc : c=2 ∨ c=4) (hs : s%2=1)
    (A : Finset ℕ) (h : ∀ t ∈ A, twin c s (8/c) (indexN c s) t ∧
      256 ≤ t ∧ t < 65536) :
    ∑ t ∈ A, (1:ℝ)/t ≤ 1.33 := by
  let x := qmask (8/c) (indexN c s)
  have hm := mid_le 5 (M:=8) (s:=0) (x:=x) (A:=A) (by
    intro t ht
    obtain ⟨h1,h2,_⟩ := h t ht
    refine ⟨by simp,qmask_safe h1.1 ?_⟩
    rcases hc with rfl|rfl <;> norm_num <;> omega)
  have hs' : A ⊆ Ico (2^(5+3)) (2^(8+(5+3))) := fun t ht => mem_Ico.mpr (h t ht).2
  unfold fee at hm
  rw [sum_ite_mem,inter_eq_right.mpr hs'] at hm
  apply hm.trans
  have hq := qCount_le hc hs
  simp only [qCount,fold_range,zero_add] at hq
  unfold x
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hq) (by norm_num : (0:ℝ) ≤ 1000000000)).trans
    (by norm_num)

lemma large_tail {c s : ℕ} (hc : c=2 ∨ c=4) (hs : s%2=1)
    (A : Finset ℕ) (h : ∀ t ∈ A, twin c s (8/c) (indexN c s) t ∧ 256 ≤ t) :
    ∑ t ∈ A, (1:ℝ)/t ≤ kap s * 3.4 := by
  have hh := qSum_le hc hs (A.filter (· < 65536)) (fun t ht =>
    ⟨(h t (mem_filter.mp ht).1).1,(h t (mem_filter.mp ht).1).2,(mem_filter.mp ht).2⟩)
  have ht : ∑ t ∈ A with ¬t < 65536, 1/(t:ℝ) ≤ kap s * 2.07 :=
    tail_by_numbers (i:=indexN c s) (K:=63) (L:=12.968) (J:=256) (B:=65536)
      (coef hc) (by omega) (by decide) _ (fun t ht =>
        ⟨(h t (mem_filter.mp ht).1).1,le_of_not_gt (mem_filter.mp ht).2⟩)
      (by norm_num) (by norm_num) (by have := edge_pow 16;norm_num at this ⊢;linarith)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [←sum_filter_add_sum_filter_not A (· < 65536)]
  exact (add_le_add hh ht).trans (by linarith [kap_ge s])

def allowance (s : ℕ) :=
  if s = 1 then (1.5:ℝ) else
  if s ≤ 31 then (mill s:ℝ)/1000 + kap s * 1.48 else kap s * 3.4

lemma allowance_ge (s : ℕ) : 0 ≤ allowance s := by
  have hk := kap_ge s
  unfold allowance
  split_ifs <;> linarith [Nat.cast_nonneg (α:=ℝ) (mill s)]

lemma twin_sum {c s : ℕ} (hc : c = 2 ∨ c = 4) (hs : s%2=1)
    (A : Finset ℕ) (ha : ∀ t ∈ A, twin c s (8/c) (indexN c s) t ∧
      131072 < sndN c s (8/c) (indexN c s) t ∧ s^2 < fstN (8/c) (indexN c s) t) :
    ∑ t ∈ A, (1:ℝ)/t ≤ allowance s := by
  have hs0 : 0 < s := by omega
  by_cases h : s ≤ 31
  · rw [←sum_filter_add_sum_filter_not A (fun t => t < 2^scale s)]
    have hb := checked_middle hc hs h (A.filter (· < 2^scale s))
      (fun t ht => ⟨(ha t (mem_filter.mp ht).1).1,
        (ha t (mem_filter.mp ht).1).2.1,(mem_filter.mp ht).2⟩)
    by_cases h1 : s = 1
    · subst s
      have hi : indexN c 1 = 1 := by simp [indexN]
      have ht := single_tail hc (A.filter fun t => ¬t < 2^scale 1) (by
        intro t ht
        exact ⟨by simpa only [hi] using (ha t (mem_filter.mp ht).1).1,
          le_of_not_gt (mem_filter.mp ht).2⟩)
      apply (add_le_add hb ht).trans
      norm_num [mill,allowance]
    rw [allowance,if_neg h1,if_pos h]
    apply add_le_add hb
    apply tail22 (i:=indexN c s) (coef hc) hs0
    intro t ht
    refine ⟨(ha t (mem_filter.mp ht).1).1,?_⟩
    have h' := le_of_not_gt (mem_filter.mp ht).2
    rwa [scale,if_neg h1] at h'
  rw [allowance,if_neg (by omega : s ≠ 1),if_neg h]
  apply large_tail hc hs
  intro t ht
  refine ⟨(ha t ht).1,?_⟩
  have h1 := (ha t ht).2.2
  have h2 := Nat.pow_le_pow_left (show 33 ≤ s by omega) 2
  unfold fstN indexN at h1
  rcases hc with rfl|rfl <;> norm_num at h1 h2 <;> omega

end GainPart

/-! ## Sum the costs of sparse classes over odd divisors -/

section KSumPart

/-- The loss at primes dividing s has a small mean after weighting by s⁻². -/
def pn (s i : ℕ) := (s.primeFactorsList.dedup.map (·-i)).prod
def kc (s : ℕ) := pn s 1 * 1000000000 / (pn s 2 * s^2) + 1
def kcSum (m n : ℕ) := (List.range n).foldl (fun r j => r + kc (m+2*j)) 0

lemma pn_cast {s i : ℕ} (hs : s%2=1) (hi : i ≤ 2) :
    (pn s i:ℝ) = ∏ p ∈ bad s, ((p:ℝ)-i) := by
  have he : s.primeFactorsList.dedup.toFinset = bad s := by
    have h : 2 ∉ s.primeFactors := fun h => by have := Nat.dvd_of_mem_primeFactors h;omega
    rw [bad,erase_eq_of_notMem h,←Nat.toFinset_factors]
    ext
    simp
  unfold pn
  rw [←List.prod_toFinset (fun p => p-i) (List.nodup_dedup _),he,Nat.cast_prod]
  exact prod_congr rfl fun p hp => Nat.cast_sub (hi.trans (bad_large hp).le)

lemma kc_bound {s : ℕ} (hs : s%2 = 1) :
    kap s / (s:ℝ)^2 ≤ (kc s:ℝ) / 1000000000 := by
  have h0 : 0 < s := by omega
  have h2 : 0 < (pn s 2:ℝ) := by
    rw [pn_cast hs le_rfl]
    refine prod_pos fun p hp => sub_pos.mpr ?_
    exact_mod_cast bad_large hp
  have he : kap s = pn s 1 / (pn s 2:ℝ) := by
    unfold kap liftW
    rw [prod_div_distrib,pn_cast hs (by decide),pn_cast hs le_rfl]
    norm_num
  have hp : 0 < pn s 2 := by exact_mod_cast h2
  have h := Nat.lt_mul_div_succ (pn s 1 * 1000000000) (show 0 < pn s 2 * s^2 by positivity)
  rw [he,div_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [mul_comm (kc s:ℝ)]
  exact_mod_cast h.le

lemma nat_check_small : kcSum 3 15 ≤ 374000000 := by decide +kernel

lemma sum_kc (m n : ℕ) (h : m%2=1) :
    ∑ j ∈ range n, kap (m+2*j)/((m+2*j:ℕ):ℝ)^2 ≤ (kcSum m n:ℝ)/1000000000 := by
  unfold kcSum
  rw [fold_range,zero_add,Nat.cast_sum,sum_div]
  exact sum_le_sum fun j _ => kc_bound (by omega)

lemma lift_four {p : ℕ} (hp : p.Prime) (h : 2 < p) :
    liftW p ^ 4 ≤ (if p = 3 then 6 else 1) * (p:ℝ) := by
  split
  · rename_i e
    subst p
    norm_num [liftW]
  · rename_i hn
    have h4 : p ≠ 4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hp
    have h5 : (5:ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
    have hl : liftW p ≤ 4/3 := by
      rw [liftW,div_le_iff₀ (by linarith)];linarith
    apply (pow_le_pow_left₀ (zero_le_one.trans (lift_ge h)) hl 4).trans
    linarith

lemma kap_four {s : ℕ} (hs : 0 < s) : kap s ^ 4 ≤ 6 * (s:ℝ) := by
  have hprod : (∏ p ∈ bad s, (p:ℝ)) ≤ s := by
    have h : (∏ p ∈ bad s, p) ∣ s :=
      (prod_dvd_prod_of_subset (bad s) s.primeFactors id (erase_subset ..)).trans
        (Nat.prod_primeFactors_dvd s)
    rw [←Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hs h
  rw [kap,←prod_pow]
  apply (prod_le_prod (fun p _ => by positivity : ∀ p ∈ bad s, 0 ≤ liftW p ^ 4)
    (fun p hp => lift_four (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2)
      (bad_large hp))).trans
  rw [prod_mul_distrib,prod_ite_one (h:=fun _ _ _ _ h₁ h₂ => h₁.trans h₂.symm)]
  split <;> linarith

lemma kap_big {s : ℕ} (hs : 4097 ≤ s) : kap s ≤ 0.2 * √(s:ℝ) := by
  have hs' : (4097:ℝ) ≤ s := by exact_mod_cast hs
  have h : kap s ^ 4 ≤ (0.2 * √(s:ℝ))^4 := by
    rw [mul_pow,show (√(s:ℝ))^4 = (s:ℝ)^2 by rw [show 4=2*2 by decide,pow_mul,
      sq_sqrt (by positivity)]]
    apply (kap_four (by omega : 0 < s)).trans
    nlinarith
  exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h

lemma step_sqrt {x : ℝ} (hx : 2 < x) :
    √x / x^2 ≤ 1/√(x-2) - 1/√x := by
  let a := √(x-2)
  let b := √x
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb' : b^2=x := sq_sqrt (by linarith)
  have ha' : a^2=x-2 := sq_sqrt (by linarith)
  have h1 : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have h2 : (b-a)*(a+b) = 2 := by nlinarith
  change b / x^2 ≤ 1 / a - 1 / b
  rw [←hb']
  field_simp
  have h3 : 0 ≤ b-a := sub_nonneg.mpr h1
  have h4 : (a+b)*a ≤ 2*b^2 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left h4 h3,congrArg (fun v => v*a) h2]

lemma kap_extra (n : ℕ) :
    (∑ j ∈ range n, kap (4097+2*j) / ((4097+2*j:ℕ):ℝ)^2) ≤ 0.0032 := by
  have he : (∑ j ∈ range n, kap (4097+2*j) / ((4097+2*j:ℕ):ℝ)^2) ≤
      0.2 / √4095 - 0.2 / √((4095:ℝ)+2*n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h1 := kap_big (by omega : 4097 ≤ 4097+2*n)
      have h2 := step_sqrt (x:=(4097:ℝ)+2*n) (by have := Nat.cast_nonneg (α:=ℝ) n;linarith)
      rw [show (4097:ℝ)+2*n-2=4095+2*n by ring] at h2
      have h3 := div_le_div_of_nonneg_right h1 (sq_nonneg ((4097+2*n:ℕ):ℝ))
      apply (add_le_add ih h3).trans
      push_cast
      rw [show (4095:ℝ)+2*(n+1)=4097+2*n by ring]
      linear_combination 0.2 * h2
  apply he.trans
  have h63 : 63 ≤ √(4095:ℝ) := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h := div_le_div_of_nonneg_left (show 0 ≤ (0.2:ℝ) by norm_num) (by norm_num) h63
  linarith [show 0 ≤ (0.2:ℝ) / √((4095:ℝ)+2*n) by positivity]

def mc (s : ℕ) := mill s * 1000000 / s^2 + 1
def msum := (List.range 15).foldl (fun r j => r + mc (3+2*j)) 0
lemma msum_test : msum ≤ 75000000 := by decide +kernel

lemma sum_mill :
    (∑ j ∈ range 15, (mill (3+2*j):ℝ)/1000 / ((3+2*j:ℕ):ℝ)^2) ≤ 0.075 := by
  have h : (msum:ℝ)/1000000000 ≤ 0.075 := by
    linarith [show (msum:ℝ) ≤ 75000000 by exact_mod_cast msum_test]
  apply le_trans _ h
  unfold msum
  rw [fold_range,zero_add,Nat.cast_sum,sum_div]
  apply sum_le_sum
  intro j _
  let s := 3+2*j
  have hs : 0 < s := by unfold s;omega
  have ht := Nat.lt_mul_div_succ (mill s*1000000) (show 0 < s^2 by positivity)
  have he : (mill s:ℝ)*1000000 ≤ (s:ℝ)^2 * mc s := by exact_mod_cast ht.le
  change (mill s:ℝ)/1000/(s:ℝ)^2 ≤ (mc s:ℝ)/1000000000
  field_simp
  linarith

lemma early_cost :
    (∑ j ∈ range 15, allowance (3+2*j)/((3+2*j:ℕ):ℝ)^2) ≤ 0.629 := by
  have h1 := sum_kc 3 15 (by decide)
  have h2 : (kcSum 3 15:ℝ) ≤ 374000000 := by exact_mod_cast nat_check_small
  have he : (∑ j ∈ range 15, allowance (3+2*j)/((3+2*j:ℕ):ℝ)^2) =
      (∑ j ∈ range 15, (mill (3+2*j):ℝ)/1000 / ((3+2*j:ℕ):ℝ)^2) +
      (∑ j ∈ range 15, kap (3+2*j)/((3+2*j:ℕ):ℝ)^2) * 1.48 := by
    rw [sum_mul,←sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [allowance,if_neg (by omega),if_pos (by omega)]
    ring
  rw [he]
  linarith [sum_mill]

lemma odd_prefix {S : Finset ℕ} (hS : ∀ s ∈ S, 3 ≤ s ∧ s%2=1)
    (f : ℕ → ℝ) (hf : ∀ s, 0 ≤ f s) (N : ℕ) :
    ∑ s ∈ S, f s ≤ ∑ j ∈ range (N+S.sup id), f (3+2*j) := by
  let g : ℕ → ℕ := fun j => 3+2*j
  have hi : Set.InjOn g ↑(range (N+S.sup id)) := fun a _ b _ h => by unfold g at h;omega
  rw [←sum_image (f:=f) hi]
  apply sum_le_sum_of_subset_of_nonneg _ fun s _ _ => hf s
  intro s hs
  obtain ⟨h1,h2⟩ := hS s hs
  have h : s ≤ S.sup id := le_sup (f:=id) hs
  exact mem_image.mpr ⟨(s-3)/2,mem_range.mpr (by omega),by unfold g;omega⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
lemma nat_check_more : kcSum 33 2032 ≤ 24100000 := by decide +kernel

lemma sum_allowance (S : Finset ℕ) (hS : ∀ s ∈ S, 3 ≤ s ∧ s%2=1) :
    ∑ s ∈ S, allowance s / (s:ℝ)^2 ≤ 0.722 := by
  have h1 := sum_kc 33 2032 (by decide)
  have h2 : (kcSum 33 2032:ℝ) ≤ 24100000 := by exact_mod_cast nat_check_more
  apply (odd_prefix hS (fun s => allowance s / (s:ℝ)^2)
    (fun s => div_nonneg (allowance_ge s) (sq_nonneg _)) (15+2032)).trans
  rw [add_assoc,sum_range_add,sum_range_add]
  have h3 (j : ℕ) : 3+2*(15+j) = 33+2*j := by omega
  have h4 (j : ℕ) : 33+2*(2032+j) = 4097+2*j := by omega
  simp only [h3,h4]
  have h5 (s : ℕ) (h : 31 < s) : allowance s/(s:ℝ)^2 = kap s/(s:ℝ)^2 * 3.4 := by
    rw [allowance,if_neg (by omega),if_neg (by omega)];ring
  simp_rw [fun j : ℕ => h5 (33+2*j) (by omega),fun j : ℕ => h5 (4097+2*j) (by omega),
    ←sum_mul]
  linarith [kap_extra (S.sup id),early_cost]

end KSumPart

/-! ## Finite bounds for primes through 131072 -/

section PrimeCostPart

def checks : List ℕ := [3,5,7,11,13,17,19,23,29,31]

def flag (p : ℕ) : Bool :=
  ((1 <<< (p-1)) % p == 1) &&
    checks.all (fun l => (p-1)%l != 0 || (1 <<< ((p-1)/l)) % p != 1)

def band (c p : ℕ) : ℕ :=
  if (if c = 2 then (p ≤ 5059 ∧ 3 ∣ p-1) else (p ≤ 661 ∧ 5 ∣ p-1)) then 0
  else if c = 2 ∧ p ≤ 83 then 1 else 2

def budget (c j : ℕ) : ℕ :=
  if c=2 then (if j=0 then 117000000 else if j=1 then 130000000 else 131000000)
  else (if j=0 then 40200000 else 323000000)

def cents (c j n : ℕ) : ℕ :=
  let p := 8*n+c+1
  if n != 0 && band c p == j && flag p then 1000000000/(p-1)+1 else 0

def chunks (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => f a
  | k+1, a => chunks f k a + chunks f k (a+2^k)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
lemma cap22 : chunks (cents 2 2) 14 0 ≤ budget 2 2 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
lemma cap20 : chunks (cents 2 0) 14 0 ≤ budget 2 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
lemma cap21 : chunks (cents 2 1) 14 0 ≤ budget 2 1 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
lemma cap40 : chunks (cents 4 0) 14 0 ≤ budget 4 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2048 in
lemma cap42 : chunks (cents 4 2) 14 0 ≤ budget 4 2 := by decide +kernel

end PrimeCostPart

/-! ## Primitive roots and the odd part of p − 1 -/

section FamilyPart

structure Full (p : ℕ) : Prop where
  prime : p.Prime
  gt : 5 < p
  ord : orderOf (2 : ZMod p) = p-1

structure Tribe (c p : ℕ) : Prop extends Full p where
  res : p%8 = c+1

def wt (p : ℕ) : ℝ := 1 / ((p-1:ℕ):ℝ)

lemma wt_nn (p : ℕ) : 0 ≤ wt p := by unfold wt; positivity

lemma two_ne {p : ℕ} (h : 2 < p) : (2 : ZMod p) ≠ 0 := by
  have hn := Nat.not_dvd_of_pos_of_lt (by decide) h
  have hh := mt (ZMod.natCast_eq_zero_iff 2 p).mp hn
  simpa using hh

lemma Full.modes {p : ℕ} (h : Full p) {k l : ℕ} :
    (2:ZMod p)^k = 2^l ↔ k ≡ l [MOD p-1] := by
  have hh : IsOfFinOrder (2:ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p-1,by have := h.gt;omega,
      by rw [←h.ord,pow_orderOf_eq_one]⟩
  rw [hh.pow_eq_pow_iff_modEq,h.ord]

lemma Full.to_tribe {p : ℕ} (h : Full p) : Tribe 2 p ∨ Tribe 4 p := by
  have hp := h.gt
  have : Fact p.Prime := ⟨h.prime⟩
  have hodd := (h.prime.mod_two_eq_one_iff_ne_two).mpr (by omega)
  have hn : ¬(p % 8 = 1 ∨ p % 8 = 7) := by
    intro hh
    obtain ⟨x,hx⟩ := (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).mpr hh
    have hne : x ≠ 0 := by
      intro e
      rw [e,zero_mul] at hx
      exact two_ne (by omega : 2 < p) hx
    have hh : (2:ZMod p)^((p-1)/2) = 1 := by
      rw [hx,←sq,←pow_mul,show 2*((p-1)/2)=p-1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hne
    have hd := orderOf_dvd_iff_pow_eq_one.mpr hh
    rw [h.ord] at hd
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
  rcases (by omega : p%8=2+1 ∨ p%8=4+1) with e|e
  · exact Or.inl ⟨h,e⟩
  exact Or.inr ⟨h,e⟩

lemma powtest {p : ℕ} (hp : 5 < p) (k : ℕ) :
    (1 <<< k) % p = 1 ↔ (2 : ZMod p)^k = 1 := by
  have h := ZMod.natCast_eq_natCast_iff (2^k) 1 p
  simpa only [Nat.shiftLeft_eq,one_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    Nat.ModEq,Nat.mod_eq_of_lt (by omega : 1 < p)] using h.symm

lemma Full.flag {p : ℕ} (hp : Full p) : AD.flag p = true := by
  rw [AD.flag,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  refine ⟨(powtest hp.gt _).mpr (by rw [←hp.ord,pow_orderOf_eq_one]),?_⟩
  intro l hl
  have hl' : 1 < l := by
    simp [checks] at hl
    omega
  rw [Bool.or_eq_true,bne_iff_ne,bne_iff_ne]
  by_cases hd : (p-1)%l = 0
  · right
    intro e
    have h := orderOf_dvd_iff_pow_eq_one.mpr ((powtest hp.gt _).mp e)
    rw [hp.ord] at h
    have h0 : 0 < p-1 := by have := hp.gt;omega
    exact Nat.not_dvd_of_pos_of_lt
      (Nat.div_pos (Nat.le_of_dvd h0 (Nat.dvd_of_mod_eq_zero hd)) (by omega))
      (Nat.div_lt_self h0 hl') h
  exact Or.inl hd

lemma chunks_eq (f : ℕ → ℕ) (k a : ℕ) :
    chunks f k a = ∑ i ∈ range (2^k), f (a+i) := by
  induction k generalizing a with
  | zero => simp [chunks]
  | succ k ih =>
    rw [chunks,pow_succ,mul_two,sum_range_add,ih,ih]
    simp only [add_assoc]

lemma small_charge {c j : ℕ} (hc : c=2 ∨ c=4) (A : Finset ℕ)
    (ha : ∀ p ∈ A, Tribe c p ∧ p ≤ 131072 ∧ band c p = j)
    (hb : chunks (cents c j) 14 0 ≤ budget c j) :
    ∑ p ∈ A, wt p ≤ (budget c j : ℝ)/1000000000 := by
  let g : ℕ → ℕ := fun p => p/8
  have he (p : ℕ) (hp : p ∈ A) : 8*g p+c+1=p ∧ 0 < g p ∧ g p < 2^14 := by
    obtain ⟨hp,hb,_⟩ := ha p hp
    have h := hp.res
    have h' := hp.gt
    unfold g
    omega
  have hs : A.image g ⊆ range (2^14) := image_subset_iff.mpr fun p hp =>
    mem_range.mpr (he p hp).2.2
  have hi : Set.InjOn g ↑A := by
    intro p hp q hq e
    exact (he p hp).1.symm.trans ((congrArg (fun x => 8*x+c+1) e).trans (he q hq).1)
  rw [chunks_eq] at hb
  simp only [zero_add] at hb
  have hu : ∑ p ∈ A, (cents c j (g p):ℝ) ≤ (budget c j:ℝ) := by
    rw [←sum_image (f:=fun n => (cents c j n:ℝ)) hi,←Nat.cast_sum]
    exact Nat.cast_le.mpr ((sum_le_sum_of_subset hs).trans hb)
  apply le_trans _ (div_le_div_of_nonneg_right hu (by norm_num))
  rw [sum_div]
  refine sum_le_sum fun p hp => ?_
  have h1 := (ha p hp).1
  have h2 := (ha p hp).2.2
  have h3 : 0 < p-1 := by have := h1.gt;omega
  have h4 : cents c j (g p) = 1000000000/(p-1)+1 := by
    simp only [cents,(he p hp).1,h2,h1.toFull.flag]
    simp [(he p hp).2.1.ne']
  rw [wt,h4,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ 1000000000 h3).le

end FamilyPart

/-! ## The smooth contribution by rank and partial summation -/

section SmoothPart

/-- The rank below a prime within a set of primes beyond 2^17. -/
def rk (P : Finset ℕ) (p : ℕ) := (P.filter (· < p)).card

lemma rk_inj (P : Finset ℕ) : Set.InjOn (rk P) (P : Set ℕ) := by
  have h : ∀ p ∈ P, ∀ q, p < q → rk P p < rk P q := by
    intro p hp q hpq
    apply card_lt_card
    exact ⟨fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,
      (mem_filter.mp ha).2.trans hpq⟩,fun hs =>
        (Nat.lt_irrefl p) ((mem_filter.mp (hs (mem_filter.mpr ⟨hp,hpq⟩))).2)⟩
  intro p hp q hq he
  rcases lt_trichotomy p q with h'|h'|h'
  · exact ((h p hp q h').ne he).elim
  · exact h'
  · exact ((h q hq p h').ne he.symm).elim

lemma rk_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 131072 < p)
    {p : ℕ} (hp : p ∈ P) : 8*(rk P p + 1) ≤ p-1 := by
  let T := P.filter (· < p)
  have hu : ∑ q ∈ T, log q ≤ log 4 * p := by
    apply le_trans _ (Chebyshev.theta_le_log4_mul_x (show 0 ≤ (p:ℝ) by positivity))
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => log_natCast_nonneg q
    intro q hq
    obtain ⟨hq,hlt⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(hP q hq).1.pos,hlt.le⟩,(hP q hq).1⟩
  have hl : (T.card:ℝ) * log (2^17) ≤ ∑ q ∈ T, log q := by
    rw [←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun q hq => log_le_log (by norm_num) ?_
    exact_mod_cast (hP q (mem_filter.mp hq).1).2.le
  have h := hl.trans hu
  rw [log_pow,show (4:ℝ)=2^2 by norm_num,log_pow] at h
  push_cast at h
  have h1 : 17 * (T.card:ℝ) ≤ 2*p := by
    apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ)<2))
    linear_combination h
  have h2 : 17 * T.card ≤ 2*p := by exact_mod_cast h1
  have h3 := (hP p hp).2
  change 8*(T.card+1) ≤ p-1
  omega

def cb (j : ℕ) := (32*(j:ℝ)) ^ ((↑(3:ℕ):ℝ)⁻¹)

lemma cb_cube (j : ℕ) : cb j ^ 3 = 32*(j:ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by decide)

lemma cb_pos {j : ℕ} (hj : 0 < j) : 0 < cb j := by unfold cb; positivity

lemma cb_incr {j : ℕ} (hj : 0 < j) :
    1/(8*((j:ℝ)+1)*cb (j+1)) ≤ 3/(8*cb j) - 3/(8*cb (j+1)) := by
  let x := cb j
  let y := cb (j+1)
  have hx : 0 < x := cb_pos hj
  have hy : 0 < y := cb_pos (by omega)
  have hxy : x ≤ y := le_of_pow_le_pow_left₀ (n:=3) (by decide) hy.le (by
    unfold x y
    rw [cb_cube,cb_cube]
    push_cast
    linarith)
  have h : y^3 = x^3+32 := by unfold x y;rw [cb_cube,cb_cube];push_cast;ring
  have he : (j:ℝ)+1 = y^3/32 := by unfold y;rw [cb_cube];push_cast;ring
  change 1/(8*((j:ℝ)+1)*y) ≤ 3/(8*x)-3/(8*y)
  rw [he]
  field_simp
  have h0 : 0 ≤ (y-x)*(3*y^3 - (y^2+x*y+x^2)*x) := by
    apply mul_nonneg (by linarith)
    have hx2 := pow_le_pow_left₀ hx.le hxy 2
    have hu : y^2+x*y+x^2 ≤ 3*y^2 := by nlinarith
    exact sub_nonneg.mpr ((mul_le_mul hu hxy hx.le (by positivity)).trans (by exact le_of_eq (by ring)))
  linear_combination h0 - x*h

def capF (j : ℕ) :=
  ((16384-j:ℕ):ℝ)/(131072*80) + 3/(8*cb (max j 16384))

lemma cap_incr (j : ℕ) :
    1/(8*((max (j+1) 16384:ℕ):ℝ)*cb (max (j+1) 16384)) ≤ capF j-capF (j+1) := by
  unfold capF
  rcases lt_or_ge j 16384 with h|h
  · rw [max_eq_right h.le,max_eq_right (by omega : j+1 ≤ 16384)]
    have hcb : 80 ≤ cb 16384 := le_of_pow_le_pow_left₀ (n:=3) (by decide)
      (cb_pos (by decide)).le (by rw [cb_cube];norm_num)
    have h1 : ((16384-j:ℕ):ℝ) = ((16384-(j+1):ℕ):ℝ)+1 := by
      exact_mod_cast (by omega : 16384-j=16384-(j+1)+1)
    rw [h1]
    have hl := one_div_le_one_div_of_le (show (0:ℝ)<8*16384*80 by norm_num)
      (mul_le_mul_of_nonneg_left hcb (by norm_num))
    norm_num at hl ⊢
    linarith
  · rw [max_eq_left h,max_eq_left (by omega : 16384 ≤ j+1),Nat.sub_eq_zero_of_le h,
      Nat.sub_eq_zero_of_le (by omega : 16384 ≤ j+1)]
    simp only [Nat.cast_zero,zero_div,zero_add,Nat.cast_add,Nat.cast_one]
    exact cb_incr (by omega)

lemma cap0 : capF 0 ≤ 0.00625 := by
  have hcb : 80 ≤ cb 16384 := le_of_pow_le_pow_left₀ (n:=3) (by decide)
    (cb_pos (by decide)).le (by rw [cb_cube];norm_num)
  have h := div_le_div_of_nonneg_left (show 0 ≤ (3:ℝ) by norm_num)
    (show (0:ℝ) < 8*80 by norm_num) (mul_le_mul_of_nonneg_left hcb (by norm_num))
  norm_num [capF] at h ⊢
  linarith

lemma smooth_total {P : Finset ℕ} (d : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 131072 < p ∧ 4*(p-1) ≤ d p ^ 3) :
    ∑ p ∈ P, wt p / d p ≤ 0.00625 := by
  let f := fun j => capF j - capF (j+1)
  have hn (j : ℕ) : 0 ≤ f j := by
    have h := cb_pos (j:=max (j+1) 16384) (by omega)
    exact le_trans (by positivity) (cap_incr j)
  calc
    _ ≤ ∑ p ∈ P, f (rk P p) := by
      refine sum_le_sum fun p hp => ?_
      have h := rk_bound (fun p h => ⟨(hP p h).1,(hP p h).2.1⟩) hp
      let j := max (rk P p + 1) 16384
      have h0 : 0 < j := by unfold j;omega
      have h1 : 8*j ≤ p-1 := by have := (hP p hp).2.1;unfold j;omega
      have h2 : 32*j ≤ d p ^ 3 := by have := (hP p hp).2.2;omega
      have h3 : cb j ≤ d p := by
        apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
        rw [cb_cube]
        exact_mod_cast h2
      apply le_trans _ (cap_incr (rk P p))
      rw [wt,div_div]
      exact one_div_le_one_div_of_le (mul_pos (by positivity) (cb_pos h0))
        (mul_le_mul (by exact_mod_cast h1) h3 (cb_pos h0).le (by positivity))
    _ = ∑ j ∈ P.image (rk P), f j := (sum_image (f:=f) (rk_inj P)).symm
    _ ≤ ∑ j ∈ range (P.card+1), f j := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hn j)
      exact image_subset_iff.mpr fun p _ => mem_range.mpr (Nat.lt_succ_of_le (card_filter_le P _))
    _ ≤ _ := by
      unfold f
      rw [sum_range_sub']
      exact (sub_le_self _ (by unfold capF cb; positivity)).trans cap0

end SmoothPart

/-! ## Round simultaneous linear constraints by reducing the support -/

section FloatPart

/- Rounding a fractional choice with bounded total contribution per option.
At each step only rows whose possible increase exceeds L are kept. -/
lemma kernel_dir {α β : Type} (S : Finset α) (T : Finset β)
    (M : α → β → ℝ) (h : T.card < S.card) :
    ∃ r : α → ℝ, (∃ x ∈ S, 0 < r x) ∧ ∀ y ∈ T, ∑ x ∈ S, r x * M x y = 0 := by
  let f : ↥S → (↥T → ℝ) := fun x y => M x y
  have hn : ¬LinearIndependent ℝ f := by
    intro hi
    have hc := hi.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_coe,Fintype.card_coe] at hc
    omega
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨a,ha,x,hx⟩ := hn
  let b : α → ℝ := fun i => if hi : i ∈ S then a ⟨i,hi⟩ else 0
  have he : ∀ y ∈ T, ∑ i ∈ S, b i * M i y = 0 := by
    intro y hy
    rw [←sum_attach]
    have hval := congrFun ha (⟨y,hy⟩ : ↥T)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,f] at hval
    simpa [b] using hval
  have hbx : b x = a x := by simp [b]
  rcases lt_or_gt_of_ne hx with h'|h'
  · refine ⟨fun i => -b i,⟨x,x.2,by change 0 < -b x;linarith⟩,?_⟩
    intro y hy
    simp only [neg_mul,sum_neg_distrib,he y hy,neg_zero]
  exact ⟨b,⟨x,x.2,hbx.symm ▸ h'⟩,he⟩

lemma shrink {α β : Type} (S : Finset α) (T : Finset β) (M : α → β → ℝ)
    (h : T.card < S.card) {v : α → ℝ} (hv : ∀ x ∈ S, 0 < v x) :
    ∃ U ⊂ S, ∃ w : α → ℝ, (∀ x ∈ U, 0 < w x) ∧
      ∀ y ∈ T, (∑ x ∈ U, w x * M x y) = ∑ x ∈ S, v x * M x y := by
  obtain ⟨r,⟨i,hi,hri⟩,hr⟩ := kernel_dir S T M h
  let P := S.filter (fun x => 0 < r x)
  obtain ⟨a,ha,hm⟩ := exists_min_image P (fun x => v x / r x)
    ⟨i,mem_filter.mpr ⟨hi,hri⟩⟩
  obtain ⟨haS,hra⟩ := mem_filter.mp ha
  let t := v a / r a
  have ht : 0 < t := div_pos (hv a haS) hra
  let w := fun x => v x - t*r x
  have h0 : w a = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ hra.ne').symm
  let U := S.filter (fun x => w x ≠ 0)
  refine ⟨U,⟨filter_subset _ _,fun hs => (mem_filter.mp (hs haS)).2 h0⟩,w,?_,?_⟩
  · intro x hx
    obtain ⟨hx,hne⟩ := mem_filter.mp hx
    apply lt_of_le_of_ne _ hne.symm
    apply sub_nonneg.mpr
    by_cases h : 0 < r x
    · exact (le_div_iff₀ h).mp (hm x (mem_filter.mpr ⟨hx,h⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos ht.le (le_of_not_gt h)).trans (hv x hx).le
  intro y hy
  unfold U
  rw [sum_filter_of_ne (s:=S) (f:=fun x => w x*M x y) (p:=fun x => w x ≠ 0) (fun x _ h' h0' => h' (by rw [h0',zero_mul]))]
  simp only [w,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,hr y hy,mul_zero,sub_zero]

lemma sparse_round {α β γ : Type} [DecidableEq β] (S : Finset α)
    (I : Finset β) (g : α → β) (K : Finset γ) (a : α → γ → ℝ) (L : ℝ)
    (hL : 0 < L) (hg : ∀ x ∈ S, g x ∈ I)
    (ha : ∀ x ∈ S, ∀ y ∈ K, 0 ≤ a x y)
    (hL' : ∀ x ∈ S, ∑ y ∈ K, a x y ≤ L)
    (v : α → ℝ) (hv : ∀ x ∈ S, 0 < v x)
    (hs : ∀ i ∈ I, ∑ x ∈ S with g x = i, v x = 1) :
    ∃ U ⊆ S, (∀ i ∈ I, (U.filter (fun x => g x = i)).card = 1) ∧
      ∀ y ∈ K, ∑ x ∈ U, a x y ≤ (∑ x ∈ S, v x * a x y) + L := by
  induction S using Finset.strongInductionOn generalizing K v with
  | _ S ih =>
    have huv (x : α) (hx : x ∈ S) : v x ≤ 1 := by
      have hh := hs (g x) (hg x hx)
      exact (single_le_sum (f:=v) (fun t ht => (hv t (mem_filter.mp ht).1).le)
        (mem_filter.mpr ⟨hx,rfl⟩ : x ∈ S.filter (fun t => g t = g x))).trans_eq hh
    by_cases hb : ∀ x ∈ S, v x = 1
    · refine ⟨S,Subset.rfl,?_,?_⟩
      · intro i hi
        have he : (∑ x ∈ S with g x = i, (1:ℝ)) = 1 :=
          (sum_congr rfl (fun x hx => (hb x (mem_filter.mp hx).1).symm)).trans (hs i hi)
        simpa using he
      intro y _
      have he : (∑ x ∈ S, v x * a x y) = ∑ x ∈ S, a x y :=
        sum_congr rfl (fun x hx => by rw [hb x hx,one_mul])
      rw [he]
      linarith
    push Not at hb
    obtain ⟨x,hx,hx'⟩ := hb
    have he : (∑ x ∈ S, v x) = (I.card:ℝ) := by
      rw [←sum_fiberwise_of_maps_to (g:=g) hg]
      exact (sum_congr rfl hs).trans (by simp)
    have hlt : I.card < S.card := by
      have h := sum_lt_sum huv ⟨x,hx,lt_of_le_of_ne (huv x hx) hx'⟩
      rw [he] at h
      simpa using h
    let T := K.filter fun y => L < ∑ x ∈ S, (1-v x)*a x y
    have ht : I.card+T.card < S.card := by
      rcases T.eq_empty_or_nonempty with h|h
      · simpa [h] using hlt
      have h1 : (T.card:ℝ) * L < ∑ y ∈ T, ∑ x ∈ S, (1-v x)*a x y := by
        rw [←nsmul_eq_mul,←sum_const]
        exact sum_lt_sum_of_nonempty h fun y hy => (mem_filter.mp hy).2
      have h2 : (∑ y ∈ T, ∑ x ∈ S, (1-v x)*a x y) ≤
          ((S.card:ℝ)-I.card) * L := by
        rw [sum_comm]
        have hc : ((S.card:ℝ)-I.card) = ∑ x ∈ S, (1 - v x) := by
          rw [sum_sub_distrib,he]
          simp
        rw [hc,sum_mul]
        refine sum_le_sum fun x hx => ?_
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg (filter_subset _ K) (fun y hy _ =>
            ha x hx y hy)).trans (hL' x hx)) (sub_nonneg.mpr (huv x hx))
      have h3 := lt_of_mul_lt_mul_right (h1.trans_le h2) hL.le
      exact_mod_cast (show (I.card:ℝ)+T.card < S.card by linarith)
    let M : α → β ⊕ γ → ℝ := fun x => Sum.elim
      (fun i => if g x = i then 1 else 0) (a x)
    obtain ⟨U,hU,w,hw,hwM⟩ := shrink S (I.disjSum T) M (by rw [card_disjSum];exact ht) hv
    have hs' (i : β) (hi : i ∈ I) : ∑ x ∈ U with g x = i, w x = 1 := by
      have h := hwM (.inl i) (inl_mem_disjSum.mpr hi)
      simp only [M,Sum.elim_inl,mul_ite,mul_one,mul_zero,←sum_filter] at h
      exact h.trans (hs i hi)
    obtain ⟨V,hV,h1,h2⟩ := ih U hU T (fun x h => hg x (hU.1 h))
      (fun x h y hy => ha x (hU.1 h) y (mem_filter.mp hy).1)
      (fun x h => (sum_le_sum_of_subset_of_nonneg (filter_subset _ K)
        (fun y hy _ => ha x (hU.1 h) y hy)).trans (hL' x (hU.1 h))) w hw hs'
    refine ⟨V,hV.trans hU.1,h1,?_⟩
    intro y hy
    by_cases ht : y ∈ T
    · have he : (∑ x ∈ U, w x*a x y) = ∑ x ∈ S, v x * a x y :=
        hwM (.inr y) (inr_mem_disjSum.mpr ht)
      rw [←he]
      exact h2 y ht
    have hh : ∑ x ∈ S, (1-v x)*a x y ≤ L :=
      le_of_not_gt (fun h => ht (mem_filter.mpr ⟨hy,h⟩))
    simp only [sub_mul,one_mul,sum_sub_distrib] at hh
    exact (sum_le_sum_of_subset_of_nonneg (hV.trans hU.1) (fun x hx _ =>
      ha x hx y hy)).trans (by linarith)

end FloatPart

section ChoosePart

abbrev OptionN := Sigma (fun _ : ℕ => ℕ)
abbrev Residues := (p : ℕ) → ZMod p

def hit (p : ℕ) (r : ZMod p) (u k : ℕ) : ℝ :=
  if r+(u:ZMod p) = 2^k then wt p else 0

def bill (P : Finset ℕ) (r : Residues) (u k : ℕ) := ∑ p ∈ P, hit p (r p) u k

def occurs (p d u j r : ℕ) : Prop :=
  ∃ k : ℕ, k%d = j ∧ (r:ZMod p) + u = 2^k

def cell (d : ℕ) (x : OptionN) (y : ℕ × ℕ) :=
  if occurs x.1 d y.1 y.2 x.2 then wt x.1 else 0

lemma cell_nn (d : ℕ) (x : OptionN) (y : ℕ × ℕ) : 0 ≤ cell d x y := by
  unfold cell;split
  · exact wt_nn _
  exact le_rfl

lemma hit_cell (p d r u k : ℕ) : hit p r u k ≤ cell d ⟨p,r⟩ (u,k%d) := by
  unfold hit
  split
  · rename_i h
    have he : occurs p d u (k%d) r := ⟨k,rfl,h⟩
    simp [cell,he]
  exact cell_nn ..

lemma cell_row {p d : ℕ} (h : Full p) (hd : d ∣ p-1) (r u : ℕ) :
    ∑ j ∈ range d, cell d ⟨p,r⟩ (u,j) ≤ wt p := by
  have hc : ((range d).filter fun j => occurs p d u j r).card ≤ 1 := by
    refine card_le_one_iff.mpr ?_
    intro j j' hj hj'
    obtain ⟨k,rfl,hk⟩ := (mem_filter.mp hj).2
    obtain ⟨l,rfl,hl⟩ := (mem_filter.mp hj').2
    exact (h.modes.mp (hk.symm.trans hl)).of_dvd hd
  simp only [cell,←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (wt_nn _) (by exact_mod_cast hc)

lemma cell_cost {p d : ℕ} (h : Full p) (hd : d ∣ p-1) (r : ℕ) :
    ∑ y ∈ range 2 ×ˢ range d, cell d ⟨p,r⟩ y ≤ 2 * wt p := by
  rw [sum_product]
  apply (sum_le_sum (fun u _ => cell_row h hd r u)).trans
  simp

lemma cell_count {p d : ℕ} (h : Full p) (hd : d ∣ p-1) (hd0 : 0 < d) (u j : ℕ) :
    ((range p).filter fun r => occurs p d u j r).card ≤ (p-1)/d := by
  let f := fun m : ℕ => ((2:ZMod p)^(d*m+j) - u).val
  have hs : (range p).filter (fun r => occurs p d u j r) ⊆ (range ((p-1)/d)).image f := by
    intro r hr
    obtain ⟨hr',⟨k,rfl,hk⟩⟩ := mem_filter.mp hr
    let l := k%(p-1)
    refine mem_image.mpr ⟨l/d,mem_range.mpr ?_,?_⟩
    · rw [Nat.div_lt_iff_lt_mul hd0,Nat.div_mul_cancel hd]
      exact Nat.mod_lt _ (by have := h.gt;omega)
    have e : d*(l/d)+k%d = l := by
      have he : l%d=k%d := Nat.mod_mod_of_dvd k hd
      rw [←he,Nat.div_add_mod]
    have hl : (2:ZMod p)^l = 2^k := by
      unfold l
      rw [←h.ord,pow_mod_orderOf]
    unfold f
    rw [e,hl,←hk,add_sub_cancel_right,ZMod.val_natCast_of_lt (mem_range.mp hr')]
  exact (card_le_card hs).trans (card_image_le.trans_eq (card_range _))

lemma cell_avg {p d : ℕ} (h : Full p) (hd : d ∣ p-1) (hd0 : 0 < d) (u j : ℕ) :
    ∑ r ∈ range p, 1/(p:ℝ) * cell d ⟨p,r⟩ (u,j) ≤ wt p / d := by
  have hp := h.prime.pos
  simp only [cell,mul_ite,mul_zero,←sum_filter,sum_const,nsmul_eq_mul]
  have hc := cell_count h hd hd0 u j
  have h1 : ((↑(((range p).filter fun r => occurs p d u j r).card):ℝ) * d) ≤ p := by
    exact_mod_cast (Nat.mul_le_mul_right _ hc).trans
      ((Nat.div_mul_le_self _ _).trans (Nat.sub_le ..))
  rw [le_div_iff₀ (by positivity : 0 < (d:ℝ))]
  have hwt := wt_nn p
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right h1 hwt]

def choices (P : Finset ℕ) : Finset OptionN := P.sigma fun p => range p

lemma choices_unit (P : Finset ℕ) (hp : ∀ p ∈ P, 0 < p) (p : ℕ) (h : p ∈ P) :
    ∑ x ∈ choices P with x.1 = p, 1/(x.1:ℝ) = 1 := by
  rw [sum_filter,choices,sum_sigma,sum_eq_single_of_mem p h]
  · have := hp p h
    simp [sum_const,nsmul_eq_mul,this.ne']
  intro q _ hq
  simp [hq]

lemma pass_group (P : Finset ℕ) (d : ℕ) (hd : 0 < d) (L : ℝ) (hL : 0 < L)
    (hP : ∀ p ∈ P, Full p ∧ d ∣ p-1 ∧ 2*wt p ≤ L) :
    ∃ r : Residues, ∀ u < 2, ∀ k : ℕ,
      bill P r u k ≤ (∑ p ∈ P, wt p / d) + L := by
  let S := choices P
  let K := range 2 ×ˢ range d
  let v := fun x : OptionN => 1 / (x.1:ℝ)
  have hg : ∀ x ∈ S, x.1 ∈ P := fun x h => (mem_sigma.mp h).1
  have hp := fun p (h : p ∈ P) => (hP p h).1.prime.pos
  have ha : ∀ x ∈ S, ∑ y ∈ K, cell d x y ≤ L := by
    rintro ⟨p,r⟩ hx
    obtain ⟨h1,h2,h3⟩ := hP p (hg _ hx)
    exact (cell_cost h1 h2 r).trans h3
  obtain ⟨U,hU,h1,h2⟩ := sparse_round S P (fun x => x.1) K (cell d) L hL hg
    (fun _ _ _ _ => cell_nn ..) ha v (fun x hx =>
      one_div_pos.mpr (Nat.cast_pos.mpr (hp _ (hg x hx)))) (choices_unit P hp)
  have hsel : ∀ p ∈ P, ∃ r : ℕ, U.filter (fun x => x.1 = p) = {⟨p,r⟩} := by
    intro p h
    obtain ⟨⟨q,r⟩,he⟩ := card_eq_one.mp (h1 p h)
    have he' : q = p := (mem_filter.mp (he.symm ▸ mem_singleton_self _ :
      (⟨q,r⟩ : OptionN) ∈ U.filter (fun x => x.1=p))).2
    subst q
    exact ⟨r,he⟩
  choose! r hr using hsel
  refine ⟨fun p => (r p : ZMod p),?_⟩
  intro u hu k
  let y := (u,k%d)
  have hy : y ∈ K := mem_product.mpr ⟨mem_range.mpr hu,mem_range.mpr (Nat.mod_lt _ hd)⟩
  have hv : bill P (fun p => (r p:ZMod p)) u k ≤ ∑ x ∈ U, cell d x y := by
    rw [←sum_fiberwise_of_maps_to (g:=fun x : OptionN => x.1)
      (t:=P) (s:=U) (fun x h => hg x (hU h))]
    refine sum_le_sum fun p h => ?_
    rw [hr p h,sum_singleton]
    exact hit_cell p d _ u k
  apply (hv.trans (h2 y hy)).trans
  apply add_le_add_left
  unfold S choices
  rw [sum_sigma]
  exact sum_le_sum fun p h => cell_avg (hP p h).1 (hP p h).2.1 hd u _

end ChoosePart

/-! ## Divisor selection and the sparse case -/

section FactorPart

/-- A largest divisor below the square root gives a dichotomy without a
smooth-number estimate. If its cube is too small, the cofactor is prime. -/
lemma split_odd {m : ℕ} (hm : 0 < m) :
    ∃ s q : ℕ, 0 < s ∧ m = s*q ∧ s ≤ q ∧ (m ≤ s^3 ∨ q.Prime ∧ s^2 < q) := by
  let T := (Icc 1 m).filter (fun s => s ∣ m ∧ s^2 ≤ m)
  have ht : T.Nonempty := ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hm⟩,one_dvd _,
    by simpa using (show 1 ≤ m from hm)⟩⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image T id ht
  obtain ⟨hs,⟨q,hq⟩,hh⟩ := mem_filter.mp hs
  have hs0 : 0 < s := (mem_Icc.mp hs).1
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun e => by simp [e] at hq;omega
  have hsq : s ≤ q := by
    rw [hq,sq] at hh
    exact le_of_mul_le_mul_left hh hs0
  have hm' (a b : ℕ) (h : m = a*b) (hab : a ≤ b) : a ≤ s := by
    have hd : a ∣ m := ⟨b,h⟩
    have ha : 0 < a := Nat.pos_of_ne_zero fun e => by simp [e] at h;omega
    exact hmax a (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,Nat.le_of_dvd hm hd⟩,hd,
      by rw [h,sq]; exact Nat.mul_le_mul_left a hab⟩)
  refine ⟨s,q,hs0,hq,hsq,?_⟩
  rcases le_or_gt m (s^3) with h|h
  · exact Or.inl h
  have hq2 : s^2 < q := by
    rw [hq,pow_succ'] at h
    exact lt_of_mul_lt_mul_left h (by omega)
  refine Or.inr ⟨?_,hq2⟩
  by_contra hnp
  let a := q.minFac
  let b := q/a
  have ha : 1 < a := (Nat.minFac_prime (by nlinarith : q ≠ 1)).two_le
  have hab : a ≤ b := Nat.minFac_le_div hq0 hnp
  have he : a*b = q := Nat.mul_div_cancel' (Nat.minFac_dvd q)
  have hb : s < b := by
    by_contra! hbs
    exact hq2.not_ge (by rw [←he,sq]; exact Nat.mul_le_mul (hab.trans hbs) hbs)
  have e : m = s*a*b := by rw [mul_assoc,he,hq]
  rcases le_total (s*a) b with h'|h'
  · have := hm' _ _ e h'
    exact (lt_irrefl s) ((lt_mul_of_one_lt_right hs0 ha).trans_le this)
  exact hb.not_ge (hm' _ _ (e.trans (mul_comm _ _)) h')

def scarce (c s p : ℕ) := ∃ q : ℕ, p-1 = c*s*q ∧ q.Prime ∧ s^2 < q

structure Packet (c s p : ℕ) : Prop where
  tribe : Tribe c p
  large : 131072 < p
  odd : s%2 = 1
  divides : c*s ∣ p-1
  size : c*s^2 ≤ p-1
  split : 4*(p-1) ≤ (c*s)^3 ∨ scarce c s p

lemma Tribe.packet {c p : ℕ} (h : Tribe c p) (hc : c=2 ∨ c=4) (hp : 131072 < p) :
    ∃ s, Packet c s p := by
  let m := (p-1)/c
  have hr := h.res
  have he : p-1 = c*m ∧ 0 < m ∧ m%2=1 := by
    unfold m
    rcases hc with rfl|rfl <;> omega
  obtain ⟨s,q,hs,hm,hq,hsq⟩ := split_odd he.2.1
  have hso : s%2 = 1 := by
    have ho := he.2.2
    rw [hm,Nat.mul_mod] at ho
    by_contra hn
    rw [show s%2=0 by omega] at ho
    simp at ho
  have e : p-1=c*s*q := by rw [he.1,hm,mul_assoc]
  refine ⟨s,h,hp,hso,⟨q,e⟩,?_,?_⟩
  · rw [he.1,hm,sq]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq)
  rcases hsq with hsq|hsq
  · left
    rw [he.1,mul_pow,←mul_assoc]
    exact Nat.mul_le_mul (by rcases hc with rfl|rfl <;> decide) hsq
  exact Or.inr ⟨q,e,hsq⟩

def slot (c p : ℕ) : ℕ :=
  if h : ∃ s, Packet c s p then h.choose else 1

lemma in_slot {c p : ℕ} (h : Tribe c p) (hc : c=2 ∨ c=4) (hp : 131072 < p) :
    Packet c (slot c p) p := by
  have he := h.packet hc hp
  rw [slot,dif_pos he]
  exact he.choose_spec

lemma Packet.singleton {c p : ℕ} (h : Packet c 1 p) (hc : c=2 ∨ c=4) :
    scarce c 1 p := by
  rcases h.split with e|e
  · have := h.large
    rcases hc with rfl|rfl <;> norm_num at e <;> omega
  exact e

lemma packet_q {c s p q : ℕ} (hc : c=2 ∨ c=4)
    (h : Packet c s p) (he : p-1 = c*s*q) : q % (8/c) = indexN c s := by
  have h0 := h.large
  have hr := h.tribe.res
  have hs := h.odd
  rw [mul_assoc] at he
  unfold indexN
  rcases hc with rfl|rfl
  · have h1 : s*q%4 = 1 := by omega
    rw [Nat.mul_mod] at h1
    rcases (by omega : s%4=1 ∨ s%4=3) with e|e <;> rw [e] at h1 <;> norm_num <;> omega
  · have h1 : s*q%2=1 := by omega
    rw [Nat.mul_mod,hs] at h1
    norm_num at h1 ⊢
    exact h1

lemma packet_t {c s p : ℕ} (hc : c=2 ∨ c=4) (h : Packet c s p)
    (he : scarce c s p) :
    ∃ t : ℕ, p = sndN c s (8/c) (indexN c s) t ∧
      twin c s (8/c) (indexN c s) t ∧ s^2 < fstN (8/c) (indexN c s) t := by
  obtain ⟨q,he,hq,hq2⟩ := he
  have e : fstN (8/c) (indexN c s) (q/(8/c)) = q := by
    rw [fstN,←packet_q hc h he,Nat.div_add_mod]
  have he' : p = sndN c s (8/c) (indexN c s) (q/(8/c)) := by
    rw [sndN,e,←he,Nat.sub_add_cancel (by have := h.large;omega)]
  refine ⟨_,he',⟨by rw [e];exact hq,by rw [←he'];exact h.tribe.prime⟩,by rw [e];exact hq2⟩

lemma scarce_cost {c s : ℕ} (hc : c=2 ∨ c=4) (hs : s%2=1) (P : Finset ℕ)
    (h : ∀ p ∈ P, Packet c s p ∧ scarce c s p) :
    ∑ p ∈ P, wt p ≤ allowance s / (8*s) := by
  have hs0 : 0 < s := by omega
  obtain ⟨t,ht⟩ : ∃ t : ℕ → ℕ, ∀ p ∈ P, p = sndN c s (8/c) (indexN c s) (t p) ∧
      twin c s (8/c) (indexN c s) (t p) ∧ s^2 < fstN (8/c) (indexN c s) (t p) := by
    have hh := fun p (hp : p ∈ P) => packet_t hc (h p hp).1 (h p hp).2
    choose! t ht using hh
    exact ⟨t,ht⟩
  have hi : Set.InjOn t ↑P := by
    intro a ha b hb e
    rw [(ht a ha).1,(ht b hb).1,e]
  have hsum := twin_sum hc hs (P.image t) (by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact ⟨(ht p hp).2.1,by rw [←(ht p hp).1]; exact (h p hp).1.large,(ht p hp).2.2⟩)
  rw [sum_image hi] at hsum
  apply le_trans _ (div_le_div_of_nonneg_right hsum (by positivity))
  rw [sum_div]
  refine sum_le_sum fun p hp => ?_
  have h1 := (h p hp).1.large
  have h2 := (ht p hp).1
  have h3 := (ht p hp).2.2
  have ht0 : 0 < t p := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0] at h2 h3
    unfold sndN fstN indexN at h2
    unfold fstN indexN at h3
    rcases hc with rfl|rfl <;> norm_num at h2 h3
    · have := Nat.mod_lt s (by decide : 0 < 4)
      have h' : s ≤ 1 := by nlinarith
      rw [show s=1 by omega] at h2
      norm_num at h2
      omega
    nlinarith
  have hlo : t p * (8*s) ≤ p-1 := by
    conv_rhs => rw [h2]
    rw [sndN,Nat.add_sub_cancel,fstN,mul_add]
    rw [show c*s*(8/c*t p) = t p*(8*s) by
      rw [←mul_assoc,mul_right_comm c s (8/c),coef hc,mul_comm (8*s)]]
    exact Nat.le_add_right _ _
  rw [wt,div_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hlo)

end FactorPart

/-! ## Uniform bounds on the total cost for s greater than one -/

section BulkPart

def width (c p : ℕ) := c * slot c p
def rate (c p : ℕ) := wt p / width c p
def bulk (c p : ℕ) := Packet c (slot c p) p ∧ 3 ≤ slot c p
def loss (s : ℕ) : ℝ := min (1/65536) (1/(s:ℝ)^2)

lemma loss_pos {s : ℕ} (hs : 3 ≤ s) : 0 < loss s := by
  unfold loss;positivity

lemma loss_total (S : Finset ℕ) (hS : ∀ s ∈ S, 3 ≤ s ∧ s%2=1) :
    ∑ s ∈ S, loss s ≤ 0.004 := by
  apply (odd_prefix hS loss (fun s => by unfold loss;positivity) 127).trans
  rw [sum_range_add]
  have h1 : ∑ j ∈ range 127, loss (3+2*j) ≤ 127 * (1/(65536:ℝ)) := by
    apply (sum_le_sum (g:=fun _ => (1:ℝ)/65536) (fun _ _ => min_le_left ..)).trans
    simp
  have h2 (n : ℕ) : (∑ j ∈ range n, loss (3+2*(127+j))) ≤
      1/(2*255)-1/(2*(255+2*(n:ℝ))) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ]
      apply (add_le_add ih (min_le_right _ _)).trans
      push_cast
      rw [show (3:ℝ)+2*(127+n)=255+2*n+2 by ring,show (255:ℝ)+2*(n+1)=255+2*n+2 by ring]
      have hx : 0 < (255:ℝ)+2*n := by positivity
      have aux (x : ℝ) (h : 0 < x) :
          1/(x+2)^2 ≤ 1/(2*x)-1/(2*(x+2)) := by
        field_simp
        linarith
      linarith [aux _ hx]
  have h3 := (h2 (S.sup id)).trans (sub_le_self _ (by positivity))
  linarith

lemma sparse_rate {c : ℕ} (hc : c=2 ∨ c=4) (P : Finset ℕ)
    (hP : ∀ p ∈ P, bulk c p ∧ scarce c (slot c p) p) :
    ∑ p ∈ P, rate c p ≤ 0.722/(8*c) := by
  let S := P.image (slot c)
  have hs : ∀ s ∈ S, 3 ≤ s ∧ s%2=1 := by
    intro s h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact ⟨(hP p hp).1.2,(hP p hp).1.1.odd⟩
  rw [←sum_fiberwise_of_maps_to (g:=slot c) (t:=S)
    (fun p hp => mem_image_of_mem _ hp)]
  apply le_trans _ (div_le_div_of_nonneg_right (sum_allowance S hs) (by positivity : 0 ≤ 8*(c:ℝ)))
  rw [sum_div]
  refine sum_le_sum fun s h => ?_
  have hx : ∀ p ∈ P.filter (fun p => slot c p=s), Packet c s p ∧ scarce c s p := by
    intro p hp
    obtain ⟨hp',rfl⟩ := mem_filter.mp hp
    exact ⟨(hP p hp').1.1,(hP p hp').2⟩
  have he := scarce_cost hc (hs s h).2 _ hx
  calc
    _ = (∑ p ∈ P with slot c p=s, wt p) / ((c:ℝ)*s) := by
      rw [sum_div]
      refine sum_congr rfl fun p hp => ?_
      rw [rate,width,(mem_filter.mp hp).2,Nat.cast_mul]
    _ ≤ _ := (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (c:ℝ)*s)).trans (le_of_eq (by ring))

lemma packet_loss {c s p : ℕ} (hc : c=2 ∨ c=4) (h : Packet c s p) (hs : 3 ≤ s) :
    2*wt p ≤ loss s := by
  have h1 : (131072:ℝ) ≤ ((p-1:ℕ):ℝ) := by
    exact_mod_cast (show 131072 ≤ p-1 by have := h.large;omega)
  have h2 : 2*(s:ℝ)^2 ≤ ((p-1:ℕ):ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_right (s^2) (by omega : 2 ≤ c)).trans h.size
  have ht : 0 < ((p-1:ℕ):ℝ) := by linarith
  rw [loss,wt,←mul_div_assoc,mul_one,le_min_iff]
  constructor
  · rw [div_le_div_iff₀ ht (by norm_num)];linarith
  rw [div_le_div_iff₀ ht (by positivity)];linarith

lemma bulk_assign {c : ℕ} (hc : c=2 ∨ c=4) (P : Finset ℕ) (hP : ∀ p ∈ P, bulk c p) :
    ∃ r : Residues, ∀ u < 2, ∀ k : ℕ, bill P r u k ≤ (∑ p ∈ P, rate c p) + 0.004 := by
  let S := P.image (slot c)
  let A := fun s => P.filter (fun p => slot c p=s)
  have hs : ∀ s ∈ S, 3 ≤ s ∧ s%2=1 := by
    intro s h
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact ⟨(hP p hp).2,(hP p hp).1.odd⟩
  have ha : ∀ s ∈ S, ∃ r : Residues, ∀ u < 2, ∀ k : ℕ,
      bill (A s) r u k ≤ (∑ p ∈ A s, wt p / ((c*s:ℕ):ℝ)) + loss s := by
    intro s h
    have h1 := (hs s h).1
    have hc' : 0 < c := by omega
    apply pass_group _ _ (by positivity) _ (loss_pos h1)
    intro p hp
    obtain ⟨hp',e⟩ := mem_filter.mp hp
    have hh := (hP p hp').1
    rw [e] at hh
    exact ⟨hh.tribe.toFull,hh.divides,packet_loss hc hh h1⟩
  choose! R hR using ha
  refine ⟨fun p => R (slot c p) p,?_⟩
  intro u hu k
  apply le_trans _ (add_le_add (le_refl _) (loss_total S hs))
  have hm : ∀ p ∈ P, slot c p ∈ S := fun p hp => mem_image_of_mem _ hp
  unfold bill
  rw [←sum_fiberwise_of_maps_to hm,←sum_fiberwise_of_maps_to hm (rate c),←sum_add_distrib]
  refine sum_le_sum fun s h => ?_
  have e : (∑ p ∈ A s, rate c p) = ∑ p ∈ A s, wt p / ((c*s:ℕ):ℝ) :=
    sum_congr rfl (fun p hp => by rw [rate,width,(mem_filter.mp hp).2])
  change _ ≤ (∑ p ∈ A s, rate c p) + _
  rw [e]
  apply le_trans _ (hR s h u hu k)
  exact le_of_eq (sum_congr rfl (fun p hp => by simp only [(mem_filter.mp hp).2]))

def easy (c p : ℕ) := 4*(p-1) ≤ (width c p)^3

lemma bulk_rate {c : ℕ} (hc : c=2 ∨ c=4) (P : Finset ℕ) (hP : ∀ p ∈ P, bulk c p) :
    ∑ p ∈ P, rate c p ≤ (∑ p ∈ P with easy c p, rate c p) + 0.722/(8*c) := by
  rw [←sum_filter_add_sum_filter_not P (easy c)]
  apply add_le_add le_rfl
  apply sparse_rate hc
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact ⟨hP p hp,(hP p hp).1.split.resolve_left he⟩

lemma tribe_sep {p : ℕ} (h : Tribe 2 p) (h' : Tribe 4 p) : False := by
  have := h.res
  have := h'.res
  omega

lemma bulk_total (P Q : Finset ℕ) (hP : ∀ p ∈ P, bulk 2 p) (hQ : ∀ p ∈ Q, bulk 4 p) :
    (∑ p ∈ P, rate 2 p) + (∑ p ∈ Q, rate 4 p) ≤ 0.074 := by
  let A := P.filter (easy 2)
  let B := Q.filter (easy 4)
  have hd : Disjoint A B := by
    exact disjoint_left.mpr fun p h h' => tribe_sep (hP p (mem_filter.mp h).1).1.tribe
      (hQ p (mem_filter.mp h').1).1.tribe
  let d := fun p => if p ∈ A then width 2 p else width 4 p
  have hs := smooth_total (P:=A∪B) d (by
    intro p hp
    rcases mem_union.mp hp with h|h
    · have hh := (hP p (mem_filter.mp h).1).1
      rw [show d p=width 2 p by simp [d,h]]
      exact ⟨hh.tribe.prime,hh.large,(mem_filter.mp h).2⟩
    have hh := (hQ p (mem_filter.mp h).1).1
    have hn : p ∉ A := fun ha => disjoint_left.mp hd ha h
    rw [show d p=width 4 p by simp [d,hn]]
    exact ⟨hh.tribe.prime,hh.large,(mem_filter.mp h).2⟩)
  have e1 : (∑ p ∈ A, wt p / d p) = ∑ p ∈ A, rate 2 p :=
    sum_congr rfl (fun p hp => by simp [rate,d,hp])
  have e2 : (∑ p ∈ B, wt p / d p) = ∑ p ∈ B, rate 4 p := by
    refine sum_congr rfl fun p hp => ?_
    have hn : p ∉ A := fun ha => disjoint_left.mp hd ha hp
    simp [rate,d,hn]
  rw [sum_union hd,e1,e2] at hs
  have hp := bulk_rate (c:=2) (by decide) P hP
  have hq := bulk_rate (c:=4) (by decide) Q hQ
  norm_num at hp hq
  unfold A B at hs
  linarith

end BulkPart

/-! ## Combine residue assignments and their costs -/

section BookPart

/-- A separate upper bound for each of the two translates and each exponent. -/
abbrev Book := ℕ → ℕ → ℝ
abbrev Mask := ℕ → ℕ → Prop

def Pay (P : Finset ℕ) (b : Book) : Prop :=
  ∃ r : Residues, ∀ u < 2, ∀ k : ℕ, bill P r u k ≤ b u k

def Fits (p : ℕ) (X : Mask) : Prop :=
  ∃ r : ZMod p, ∀ u : ℕ, u < 2 → ∀ k : ℕ, r+(u:ZMod p) = 2^k → X u k

def lamp (X : Mask) (m : ℝ) : Book := fun u k => if X u k then m else 0

lemma pay_fits {P : Finset ℕ} {m : ℝ} {X : Mask}
    (h : ∑ p ∈ P, wt p ≤ m) (hf : ∀ p ∈ P, Fits p X) : Pay P (lamp X m) := by
  unfold Fits at hf
  choose! r hr using hf
  refine ⟨r,?_⟩
  intro u hu k
  unfold lamp
  split
  · apply le_trans _ h
    refine sum_le_sum fun p _ => ?_
    unfold hit
    split
    · exact le_rfl
    exact wt_nn p
  rename_i hn
  unfold bill
  apply sum_nonpos
  intro p hp
  rw [hit,if_neg (fun he => hn (hr p hp u hu k he))]

lemma Pay.join {P Q : Finset ℕ} {b c : Book} (hp : Pay P b) (hq : Pay Q c)
    (hd : Disjoint P Q) : Pay (P∪Q) (b+c) := by
  obtain ⟨r,hr⟩ := hp
  obtain ⟨s,hs⟩ := hq
  let t : Residues := fun p => if p ∈ P then r p else s p
  refine ⟨t,?_⟩
  intro u hu k
  have e1 : bill P t u k = bill P r u k := sum_congr rfl fun p h => by simp [t,h]
  have e2 : bill Q t u k = bill Q s u k := sum_congr rfl fun p h => by
    have hn : p ∉ P := fun h' => disjoint_left.mp hd h' h
    simp [t,hn]
  have e : bill (P∪Q) t u k = bill P t u k + bill Q t u k := sum_union hd
  rw [e,e1,e2]
  exact add_le_add (hr u hu k) (hs u hu k)

lemma pay_cut {P : Finset ℕ} {b c : Book} (f : ℕ → Prop) [DecidablePred f]
    (hp : Pay (P.filter f) b) (hq : Pay (P.filter (fun p => ¬f p)) c) : Pay P (b+c) := by
  have h := hp.join hq (disjoint_left.mpr fun p h h' => (mem_filter.mp h').2 (mem_filter.mp h).2)
  rwa [filter_union_filter_not_eq] at h

lemma pay_take {P Q : Finset ℕ} {b c : Book} (h : Q ⊆ P)
    (hp : Pay Q b) (hq : Pay (P \ Q) c) : Pay P (b+c) := by
  have he : Q ∪ (P \ Q) = P := by ext; simp;grind
  rw [←he]
  exact hp.join hq (disjoint_left.mpr fun p h h' => (mem_sdiff.mp h').2 h)

lemma pay_more {P : Finset ℕ} {b c : Book} (hp : Pay P b) (hle : ∀ u < 2, ∀ k, b u k ≤ c u k) :
    Pay P c := by
  obtain ⟨r,hr⟩ := hp
  exact ⟨r,fun u hu k => (hr u hu k).trans (hle u hu k)⟩

lemma budget_split {P : Finset ℕ} (hp : ∀ p ∈ P, 131072 < p)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∑ p ∈ P, wt p ≤ x+y-0.00001) :
    ∃ Q ⊆ P, (∑ p ∈ Q, wt p) ≤ x ∧ (∑ p ∈ P \ Q, wt p) ≤ y := by
  let T := P.powerset.filter fun Q => ∑ p ∈ Q, wt p ≤ x
  have ht : T.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa⟩⟩
  obtain ⟨Q,hq,hm⟩ := exists_max_image T Finset.card ht
  obtain ⟨hq,hx'⟩ := mem_filter.mp hq
  have hq' := mem_powerset.mp hq
  refine ⟨Q,hq',hx',?_⟩
  rcases (P \ Q).eq_empty_or_nonempty with he|⟨p,hp'⟩
  · rw [he,sum_empty];exact hy
  obtain ⟨hp',hn⟩ := mem_sdiff.mp hp'
  have h1 : wt p ≤ 0.00001 := by
    have hh : 131072 ≤ ((p-1:ℕ):ℝ) := by
      exact_mod_cast (show 131072 ≤ p-1 by have := hp p hp';omega)
    unfold wt
    apply (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<131072) hh).trans
    norm_num
  by_contra! hgt
  have h2 := sum_sdiff (f:=wt) hq'
  have h3 := hm (insert p Q) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp' hq'),by
    rw [sum_insert hn];linarith⟩)
  rw [card_insert_of_notMem hn] at h3
  omega

end BookPart

/-! ## Concentrate costs on classes with spare capacity -/

section SignsPart

def oddA : Mask := fun u k => u=0 ∧ k%2=1
def evenB : Mask := fun u k => u=1 ∧ k%2=0
def secondA : Mask := fun u k => u=0 ∧ k%4=2
def thirdA : Mask := fun u k => oddA u k ∧ 3 ∣ k
def fifthA : Mask := fun u k => secondA u k ∧ 5 ∣ k
def halfAB : Mask := fun u k =>
  (u=0 ∧ 0<k ∧ k%2=0) ∨ (u=1 ∧ k%2=1)
def fourAB : Mask := fun u k =>
  (u=0 ∧ 0<k ∧ k%4=0) ∨ (u=1 ∧ k%2=1)

lemma Full.nonzero {p : ℕ} (h : Full p) : (2:ZMod p) ≠ 0 :=
  two_ne (by have := h.gt;omega)

lemma Full.odd {p : ℕ} (h : Full p) : p%2 = 1 :=
  h.prime.mod_two_eq_one_iff_ne_two.mpr (by have := h.gt;omega)

lemma Full.minus {p : ℕ} (h : Full p) : (2:ZMod p)^((p-1)/2) = -1 := by
  have : Fact p.Prime := ⟨h.prime⟩
  have hp := h.gt
  have ho := h.odd
  have hh : ((2:ZMod p)^((p-1)/2))^2 = 1 := by
    rw [←pow_mul,show (p-1)/2*2=p-1 by omega,←h.ord,pow_orderOf_eq_one]
  rcases sq_eq_one_iff.mp hh with he|he
  · have hd := orderOf_dvd_iff_pow_eq_one.mpr he
    rw [h.ord] at hd
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd).elim
  exact he

lemma minus_fits {p : ℕ} (h : Full p) {X : Mask}
    (ht : ∀ k : ℕ, k ≡ (p-1)/2 [MOD p-1] → X 0 k) : Fits p X := by
  have : Fact p.Prime := ⟨h.prime⟩
  refine ⟨-1,?_⟩
  intro u hu k he
  rcases (by omega : u=0 ∨ u=1) with rfl|rfl
  · apply ht k
    rw [←h.modes,h.minus]
    simpa only [Nat.cast_zero,add_zero] using he.symm
  exact (pow_ne_zero k h.nonzero (by simpa using he.symm)).elim

lemma odd_fits {p : ℕ} (h : Tribe 2 p) : Fits p oddA := by
  apply minus_fits h.toFull
  intro k hk
  have hp := h.res
  have he := Nat.ModEq.of_dvd (by omega : 2 ∣ p-1) hk
  exact ⟨rfl,by unfold Nat.ModEq at he;omega⟩

lemma third_fits {p : ℕ} (h : Tribe 2 p) (hd : 3 ∣ p-1) : Fits p thirdA := by
  apply minus_fits h.toFull
  intro k hk
  have hp := h.res
  have he := Nat.ModEq.of_dvd (by omega : 2 ∣ p-1) hk
  have he' := Nat.ModEq.of_dvd hd hk
  unfold Nat.ModEq at he he'
  exact ⟨⟨rfl,by omega⟩,by omega⟩

lemma second_fits {p : ℕ} (h : Tribe 4 p) : Fits p secondA := by
  apply minus_fits h.toFull
  intro k hk
  have hp := h.res
  have he := Nat.ModEq.of_dvd (by omega : 4 ∣ p-1) hk
  exact ⟨rfl,by unfold Nat.ModEq at he;omega⟩

lemma fifth_fits {p : ℕ} (h : Tribe 4 p) (hd : 5 ∣ p-1) : Fits p fifthA := by
  apply minus_fits h.toFull
  intro k hk
  have hp := h.res
  have he := Nat.ModEq.of_dvd (by omega : 4 ∣ p-1) hk
  have he' := Nat.ModEq.of_dvd hd hk
  unfold Nat.ModEq at he he'
  exact ⟨⟨rfl,by omega⟩,by omega⟩

lemma zero_fits {p : ℕ} (h : Full p) : Fits p evenB := by
  have : Fact p.Prime := ⟨h.prime⟩
  refine ⟨0,?_⟩
  intro u hu k he
  rcases (by omega : u=0 ∨ u=1) with rfl|rfl
  · exact (pow_ne_zero k h.nonzero (by simpa using he.symm)).elim
  have hk : p-1 ∣ k := by
    rw [←h.ord,orderOf_dvd_iff_pow_eq_one]
    simpa using he.symm
  have ht := dvd_trans (by have := h.odd;omega : 2 ∣ p-1) hk
  exact ⟨rfl,by omega⟩

lemma large_cast {p a : ℕ} (h : a < p) (ha : 0 < a) : (a:ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt ha h)

lemma half_fits {p : ℕ} (h : Tribe 2 p) : Fits p halfAB := by
  have : Fact p.Prime := ⟨h.prime⟩
  have hp := h.gt
  have hr := h.res
  have hn := h.toFull.nonzero
  refine ⟨-1/2,?_⟩
  intro u hu k he
  have he' : (2:ZMod p)^(k+1) = -1+u*2 := by
    rw [pow_succ,←he,add_mul,div_mul_cancel₀ _ hn]
  rcases (by omega : u=0 ∨ u=1) with rfl|rfl
  · norm_num at he'
    have hm := h.toFull.modes.mp (he'.trans h.toFull.minus.symm)
    have he2 := Nat.ModEq.of_dvd (by omega : 2 ∣ p-1) hm
    unfold Nat.ModEq at he2
    have hk : 0 < k := by
      by_contra! h0
      have hd := large_cast (show 3 < p by omega) (by decide)
      rw [show k=0 by omega,pow_one] at he'
      apply hd
      push_cast
      linear_combination he'
    exact Or.inl ⟨rfl,hk,by omega⟩
  have hh : (2:ZMod p)^(k+1)=1 := by rw [he',Nat.cast_one];ring
  have hd := orderOf_dvd_iff_pow_eq_one.mpr hh
  rw [h.ord] at hd
  have h2 := dvd_trans (by omega : 2 ∣ p-1) hd
  exact Or.inr ⟨rfl,by omega⟩

lemma Packet.mod_three {p : ℕ} (h : Packet 4 1 p) : p%3 = 2 := by
  obtain ⟨q,he,hq,_⟩ := h.singleton (by decide)
  have hl := h.large
  have ht : ¬ 3 ∣ p := fun hd =>
    (by omega : 3 ≠ p) ((Nat.prime_dvd_prime_iff_eq (by decide) h.tribe.prime).mp hd)
  have hu : ¬ 3 ∣ q := fun hd =>
    (by omega : 3 ≠ q) ((Nat.prime_dvd_prime_iff_eq (by decide) hq).mp hd)
  omega

lemma nonsquare3 {p : ℕ} (h : Full p) (h3 : p%3 = 2) (y : ZMod p) : y^2 ≠ -3 := by
  have : Fact p.Prime := ⟨h.prime⟩
  have hn := h.nonzero
  intro hy
  let x := (y-1)/2
  have hx : x^2+x+1=0 := by
    unfold x
    field_simp
    linear_combination hy
  have hcube : x^3=1 := by linear_combination (x-1)*hx
  have h0 : x ≠ 0 := by intro he; simp [he] at hx
  have hp := ZMod.pow_card_sub_one_eq_one h0
  rw [show p-1=3*(p/3)+1 by omega,pow_succ,pow_mul,hcube,one_pow,one_mul] at hp
  rw [hp] at hx
  have hne := large_cast (by have := h.gt;omega : 3 < p) (by decide)
  apply hne
  push_cast
  linear_combination hx

lemma four_fits {p : ℕ} (h : Packet 4 1 p) : Fits p fourAB := by
  have : Fact p.Prime := ⟨h.tribe.prime⟩
  have hp := h.large
  have hr := h.tribe.res
  refine ⟨-4,?_⟩
  intro u hu k he
  rcases (by omega : u=0 ∨ u=1) with rfl|rfl
  · rw [Nat.cast_zero,add_zero] at he
    have hm : (2:ZMod p)^k = 2^((p-1)/2+2) := by
      rw [←he,pow_add,h.tribe.toFull.minus]
      ring
    have h4 := Nat.ModEq.of_dvd (by omega : 4 ∣ p-1) (h.tribe.toFull.modes.mp hm)
    unfold Nat.ModEq at h4
    have hk : 0 < k := by
      by_contra! h0
      rw [show k=0 by omega,pow_zero] at he
      have hn := large_cast (by omega : 5 < p) (by decide)
      apply hn
      push_cast
      linear_combination -he
    exact Or.inl ⟨rfl,hk,by omega⟩
  right
  refine ⟨rfl,?_⟩
  by_contra ho
  apply nonsquare3 h.tribe.toFull h.mod_three ((2:ZMod p)^(k/2))
  rw [←pow_mul,show k/2*2=k by omega,←he,Nat.cast_one]
  ring

end SignsPart

section SmallPart

def tiny2 : Book := lamp thirdA 0.117 + (lamp oddA 0.130 + lamp evenB 0.131)
def tiny4 : Book := lamp fifthA 0.0402 + lamp secondA 0.323
def lone2 : Book := lamp oddA 0.075 + (lamp evenB 0.074 + lamp halfAB 0.039)
def lone4 : Book := lamp secondA 0.025 + lamp fourAB 0.163

lemma small_two (P : Finset ℕ) (hP : ∀ p ∈ P, Tribe 2 p ∧ p ≤ 131072) :
    Pay P tiny2 := by
  apply pay_cut (fun p => band 2 p=0)
  · apply pay_fits
    · apply (small_charge (c:=2) (by decide) _ _ cap20).trans
      · norm_num [budget]
      intro p hp
      obtain ⟨hp,hb⟩ := mem_filter.mp hp
      exact ⟨(hP p hp).1,(hP p hp).2,hb⟩
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    exact third_fits (hP p hp).1 (by unfold band at hb;split_ifs at hb <;> omega)
  apply pay_cut (fun p => band 2 p=1)
  · apply pay_fits
    · apply (small_charge (c:=2) (by decide) _ _ cap21).trans
      · norm_num [budget]
      intro p hp
      obtain ⟨hp,hb⟩ := mem_filter.mp hp
      exact ⟨(hP p (mem_filter.mp hp).1).1,(hP p (mem_filter.mp hp).1).2,hb⟩
    intro p hp
    exact odd_fits (hP p (mem_filter.mp (mem_filter.mp hp).1).1).1
  apply pay_fits
  · apply (small_charge (c:=2) (by decide) _ _ cap22).trans
    · norm_num [budget]
    intro p hp
    obtain ⟨hp,h1⟩ := mem_filter.mp hp
    obtain ⟨hp,h0⟩ := mem_filter.mp hp
    refine ⟨(hP p hp).1,(hP p hp).2,?_⟩
    unfold band at *
    split_ifs <;> simp_all
  intro p hp
  exact zero_fits (hP p (mem_filter.mp (mem_filter.mp hp).1).1).1.toFull

lemma small_four (P : Finset ℕ) (hP : ∀ p ∈ P, Tribe 4 p ∧ p ≤ 131072) :
    Pay P tiny4 := by
  apply pay_cut (fun p => band 4 p=0)
  · apply pay_fits
    · apply (small_charge (c:=4) (by decide) _ _ cap40).trans
      · norm_num [budget]
      intro p hp
      obtain ⟨hp,hb⟩ := mem_filter.mp hp
      exact ⟨(hP p hp).1,(hP p hp).2,hb⟩
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    exact fifth_fits (hP p hp).1 (by unfold band at hb;split_ifs at hb <;> omega)
  apply pay_fits
  · apply (small_charge (c:=4) (by decide) _ _ cap42).trans
    · norm_num [budget]
    intro p hp
    obtain ⟨hp,h0⟩ := mem_filter.mp hp
    refine ⟨(hP p hp).1,(hP p hp).2,?_⟩
    unfold band at *
    split_ifs <;> simp_all
  intro p hp
  exact second_fits (hP p (mem_filter.mp hp).1).1

lemma lone_cost {c : ℕ} (hc : c=2 ∨ c=4) (P : Finset ℕ) (hP : ∀ p ∈ P, Packet c 1 p) :
    (∑ p ∈ P, wt p) ≤ 0.1875 := by
  apply (scarce_cost hc (s:=1) (by decide) P (fun p hp =>
    ⟨hP p hp,(hP p hp).singleton hc⟩)).trans
  norm_num [allowance]

lemma lone_two (P : Finset ℕ) (hP : ∀ p ∈ P, Packet 2 1 p) : Pay P lone2 := by
  have hh := lone_cost (by decide : 2=2 ∨ 2=4) P hP
  obtain ⟨Q,hq,h1,h2⟩ := budget_split (fun p hp => (hP p hp).large)
    (x:=0.075) (y:=0.1126) (by norm_num) (by norm_num) (by linarith)
  apply pay_take hq (pay_fits h1 (fun p hp => odd_fits (hP p (hq hp)).tribe))
  have hx : ∀ p ∈ P \ Q, Packet 2 1 p := fun p hp => hP p (mem_sdiff.mp hp).1
  obtain ⟨T,ht,h3,h4⟩ := budget_split (fun p hp => (hx p hp).large)
    (x:=0.074) (y:=0.039) (by norm_num) (by norm_num) (by linarith)
  exact pay_take ht (pay_fits h3 (fun p hp => zero_fits (hx p (ht hp)).tribe.toFull))
    (pay_fits h4 (fun p hp => half_fits (hx p (mem_sdiff.mp hp).1).tribe))

lemma lone_four (P : Finset ℕ) (hP : ∀ p ∈ P, Packet 4 1 p) : Pay P lone4 := by
  have hh := lone_cost (by decide : 4=2 ∨ 4=4) P hP
  obtain ⟨Q,hq,h1,h2⟩ := budget_split (fun p hp => (hP p hp).large)
    (x:=0.025) (y:=0.163) (by norm_num) (by norm_num) (by linarith)
  exact pay_take hq (pay_fits h1 (fun p hp => second_fits (hP p (hq hp)).tribe))
    (pay_fits h2 (fun p hp => four_fits (hP p (mem_sdiff.mp hp).1)))

end SmallPart

/-! ## A single choice for all primes, both translates and every exponent -/

section AssemblePart

lemma avoid_both {p : ℕ} (hp : p.Prime) (h5 : 5 < p) (h : ¬Full p) :
    ∃ r : ZMod p, ∀ u : ℕ, u < 2 → ∀ k : ℕ, r+u ≠ 2^k := by
  have : Fact p.Prime := ⟨hp⟩
  let b := orderOf (2:ZMod p)
  have hn := two_ne (show 2 < p by omega)
  have hb : b ∣ p-1 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hn)
  obtain ⟨m,hm⟩ := hb
  have h2 : 2 ≤ m := by
    have h1 : m ≠ 1 := fun he => h ⟨hp,h5,by rw [hm,he,mul_one]⟩
    have h0 : m ≠ 0 := fun he => by rw [he,mul_zero] at hm;omega
    omega
  have h3 : 2*b ≤ p-1 := by rw [hm,mul_comm b]; exact Nat.mul_le_mul_right _ h2
  let S := (range b).image (fun k : ℕ => (2:ZMod p)^k)
  have hs : ∀ k : ℕ, (2:ZMod p)^k ∈ S := by
    intro k
    have hb0 : 0 < b := Nat.pos_of_ne_zero fun e => by rw [e,zero_mul] at hm;omega
    exact mem_image.mpr ⟨k%b,mem_range.mpr (Nat.mod_lt _ hb0),pow_mod_orderOf _ _⟩
  let T := S.image (fun x => x-1)
  have hst : (S ∪ T).card < (univ : Finset (ZMod p)).card := by
    rw [card_univ,ZMod.card]
    have h1 : S.card ≤ b := card_image_le.trans_eq (card_range _)
    have h2 : T.card ≤ S.card := card_image_le
    have h4 := card_union_le S T
    omega
  obtain ⟨r,_,hr⟩ := exists_mem_notMem_of_card_lt_card hst
  refine ⟨r,?_⟩
  intro u hu k he
  apply hr
  rcases (by omega : u=0 ∨ u=1) with rfl|rfl
  · exact mem_union_left _ (by simpa [←he] using hs k)
  exact mem_union_right _ (mem_image.mpr ⟨_,hs k,by simp [←he]⟩)

lemma pay_avoid (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 5 < p ∧ ¬Full p) :
    Pay P 0 := by
  have h := fun p (hp : p ∈ P) => avoid_both (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2
  choose! r hr using h
  refine ⟨r,?_⟩
  intro u hu k
  change (∑ p ∈ P, hit p (r p) u k) ≤ 0
  exact sum_nonpos (fun p hp => by rw [hit,if_neg (hr p hp u hu k)])

lemma outside_one {c p : ℕ} (hc : c=2 ∨ c=4)
    (h : Tribe c p) (hp : 131072 < p) (hn : ¬bulk c p) : Packet c 1 p := by
  have hg := in_slot h hc hp
  have h1 : slot c p = 1 := by
    have := hg.odd
    by_contra hh
    exact hn ⟨hg,by omega⟩
  rwa [h1] at hg

lemma pay_main (P : Finset ℕ) (hP : ∀ p ∈ P, Full p ∧ ¬(bulk 2 p ∨ bulk 4 p)) :
    Pay P ((tiny2 + lone2) + (tiny4 + lone4)) := by
  apply pay_cut (Tribe 2)
  · apply pay_cut (· ≤ 131072)
    · apply small_two
      intro p h
      exact ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
    apply lone_two
    intro p h
    obtain ⟨h,hg⟩ := mem_filter.mp h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact outside_one (by decide) h2 (lt_of_not_ge hg) (fun hb => (hP p h1).2 (.inl hb))
  have h4 (p : ℕ) (h : p ∈ P) (ht : ¬Tribe 2 p) : Tribe 4 p :=
    (hP p h).1.to_tribe.resolve_left ht
  apply pay_cut (· ≤ 131072)
  · apply small_four
    intro p h
    obtain ⟨h,hg⟩ := mem_filter.mp h
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    exact ⟨h4 p h1 h2,hg⟩
  apply lone_four
  intro p h
  obtain ⟨h,hg⟩ := mem_filter.mp h
  obtain ⟨h1,h2⟩ := mem_filter.mp h
  exact outside_one (by decide) (h4 p h1 h2) (lt_of_not_ge hg)
    (fun hb => (hP p h1).2 (.inr hb))

lemma pay_bulk (P : Finset ℕ) (hP : ∀ p ∈ P, bulk 2 p ∨ bulk 4 p) :
    Pay P (fun _ _ => 0.082) := by
  let T := P.filter (bulk 2)
  let U := P.filter (fun p => ¬bulk 2 p)
  have ht : ∀ p ∈ T, bulk 2 p := fun p hp => (mem_filter.mp hp).2
  have hu : ∀ p ∈ U, bulk 4 p := fun p hp =>
    (hP p (mem_filter.mp hp).1).resolve_left (mem_filter.mp hp).2
  have h1 : Pay T (fun _ _ => (∑ p ∈ T, rate 2 p) + 0.004) :=
    bulk_assign (by decide) T ht
  have h2 : Pay U (fun _ _ => (∑ p ∈ U, rate 4 p) + 0.004) :=
    bulk_assign (by decide) U hu
  apply pay_more (pay_cut (bulk 2) h1 h2)
  intro u _ k
  simp only [Pi.add_apply]
  linarith [bulk_total T U ht hu]

def price : Book := (fun _ _ => (0.082:ℝ)) + ((tiny2+lone2)+(tiny4+lone4))

theorem all_pay (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 5 < p) : Pay P price := by
  have h0 := pay_avoid (P.filter fun p => ¬Full p) (by
    intro p hp
    obtain ⟨hp,hn⟩ := mem_filter.mp hp
    exact ⟨(hP p hp).1,(hP p hp).2,hn⟩)
  have h1 : Pay (P.filter Full) price := by
    apply pay_cut (fun p => bulk 2 p ∨ bulk 4 p)
    · exact pay_bulk _ (fun p hp => (mem_filter.mp hp).2)
    exact pay_main _ fun p hp => ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩
  simpa using pay_cut Full h1 h0

lemma price_zero : price 0 0 = 0.082 := by
  norm_num [price,tiny2,tiny4,lone2,lone4,lamp,thirdA,fifthA,oddA,evenB,secondA,halfAB,fourAB]

lemma price_B (k : ℕ) : price 1 k ≤ 0.287 := by
  rcases (by omega : k%2=0 ∨ k%2=1) with hk|hk <;>
    norm_num [price,tiny2,tiny4,lone2,lone4,lamp,thirdA,fifthA,oddA,evenB,secondA,halfAB,fourAB,hk]

lemma price_odd {k : ℕ} (hk : k%2=1) :
    price 0 k ≤ 0.287 + (if 3 ∣ k then 0.117 else 0) := by
  have h2 : k%4≠2 := by omega
  have h0 : k%4≠0 := by omega
  by_cases h3 : 3 ∣ k <;> norm_num [price,tiny2,tiny4,lone2,lone4,lamp,thirdA,fifthA,oddA,evenB,secondA,halfAB,fourAB,hk,h2,h0,h3]

lemma price_two {k : ℕ} (hk : k%4=2) :
    price 0 k ≤ 0.469 + (if 5 ∣ k then 0.0402 else 0) := by
  have h2 : k%2=0 := by omega
  have h0 : 0 < k := by omega
  by_cases h5 : 5 ∣ k <;> norm_num [price,tiny2,tiny4,lone2,lone4,lamp,thirdA,fifthA,oddA,evenB,secondA,halfAB,fourAB,hk,h2,h0,h5]

lemma price_four {k : ℕ} (hk : k%4=0) : price 0 k ≤ 0.284 := by
  have h2 : k%2=0 := by omega
  by_cases h0 : 0 < k <;> norm_num [price,tiny2,tiny4,lone2,lone4,lamp,thirdA,fifthA,oddA,evenB,secondA,halfAB,fourAB,hk,h2,h0]

end AssemblePart

/-! ## A bounded Chinese remainder construction -/

section CRTPart

def medium (Y : ℕ) := (Ioc 5 Y).filter Nat.Prime

lemma medium_prop {Y p : ℕ} (h : p ∈ medium Y) : p.Prime ∧ 5 < p ∧ p ≤ Y := by
  obtain ⟨h,hp⟩ := mem_filter.mp h
  exact ⟨hp,mem_Ioc.mp h⟩

lemma prime1800 {p : ℕ} (hp : p.Prime) (h : 5 < p) : p.Coprime 1800 := by
  have h2 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))
  have h3 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3 < p))
  have h5 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h)
  exact ((h2.pow_right 3).mul_right (h3.pow_right 2)).mul_right (h5.pow_right 2)

lemma prime_prod_bound (Y : ℕ) : ∏ p ∈ medium Y, p ≤ 4^Y := by
  apply le_trans _ (primorial_le_four_pow Y)
  apply Nat.le_of_dvd (primorial_pos Y)
  refine prod_dvd_prod_of_subset _ _ id ?_
  intro p hp
  obtain ⟨hp,_,hy⟩ := medium_prop hp
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hy),hp⟩

structure Frame (n Y : ℕ) (r : Residues) : Prop where
  high : n+1 ≤ 4^(2*Y)
  small : n%1800 = 29
  congr : ∀ p ∈ medium Y, (n : ZMod p) = r p

lemma not1800 : ¬ Nat.Prime 1800 :=
  (Nat.not_prime_iff_exists_dvd_lt (by decide)).mpr ⟨2,by decide,by decide,by decide⟩

lemma make_frame {B Y : ℕ} (hB : (B+3)*1800 ≤ Y) (r : Residues) :
    ∃ n : ℕ, B < n ∧ 2 ≤ n ∧ Frame n Y r := by
  let S := insert 1800 (medium Y)
  let f := fun p => if p = 1800 then 29 else (r p).val
  have h0 : ∀ p ∈ S, id p ≠ 0 := by
    intro p hp
    rcases mem_insert.mp hp with rfl|hp
    · decide
    exact (medium_prop hp).1.ne_zero
  have hc : (S : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hn
    rcases mem_insert.mp hp with rfl|hp <;> rcases mem_insert.mp hq with rfl|hq
    · contradiction
    · exact (prime1800 (medium_prop hq).1 (medium_prop hq).2.1).symm
    · exact prime1800 (medium_prop hp).1 (medium_prop hp).2.1
    exact (Nat.coprime_primes (medium_prop hp).1 (medium_prop hq).1).mpr hn
  let M := ∏ p ∈ S, id p
  let x := Nat.chineseRemainderOfFinset f id S h0 hc
  have hx : x.val < M := Nat.chineseRemainderOfFinset_lt_prod f id h0 hc
  have hm : 0 < M := prod_pos fun p hp => Nat.pos_of_ne_zero (h0 p hp)
  let n := x.val + (B+2)*M
  have hn : B+2 ≤ n := by
    have h := Nat.le_mul_of_pos_right (B+2) hm
    unfold n;omega
  have ha : ∀ p ∈ S, n ≡ f p [MOD p] := by
    intro p hp
    have hh : x.val ≡ n [MOD p] := by
      apply (Nat.modEq_iff_dvd' (show x.val ≤ n by unfold n;omega)).mpr
      rw [show n-x.val=(B+2)*M by unfold n;omega]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem id hp) _
    exact hh.symm.trans (x.property p hp)
  refine ⟨n,by omega,by omega,?_,?_,?_⟩
  · have hM : M ≤ 1800*4^Y := by
      have he : 1800 ∉ medium Y :=
        fun h => not1800 (medium_prop h).1
      unfold M S
      rw [prod_insert he]
      exact Nat.mul_le_mul_left _ (prime_prod_bound Y)
    have hpow : Y ≤ 4^Y := (Nat.lt_two_pow_self (n:=Y)).le.trans
      (Nat.pow_le_pow_left (by decide) _)
    calc
      _ ≤ (B+3)*M := by unfold n; nlinarith
      _ ≤ (B+3)*(1800*4^Y) := Nat.mul_le_mul_left _ hM
      _ = (B+3)*1800*4^Y := by ring
      _ ≤ 4^Y * 4^Y := Nat.mul_le_mul_right _ (hB.trans hpow)
      _ = _ := by rw [two_mul,pow_add]
  · have he := ha 1800 (mem_insert_self ..)
    exact he
  intro p hp
  have he : p ≠ 1800 := by
    intro e
    rw [e] at hp
    exact not1800 (medium_prop hp).1
  have : NeZero p := ⟨(medium_prop hp).1.ne_zero⟩
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha p (mem_insert_of_mem hp))
  simpa [f,he] using h

end CRTPart

/-! ## Prime factor estimates for the logarithm of the divisor sum ratio -/

section SigmaPart

/-- Logarithm of the local factor of σ(m)/m. -/
def pieceLog (p a : ℕ) : ℝ := log ((∑ i ∈ range (a+1), (p:ℝ)^i)/(p:ℝ)^a)
def loadP (m p : ℕ) := pieceLog p (m.factorization p)
def totalLog (m : ℕ) := log (((ArithmeticFunction.sigma 1 m : ℕ):ℝ)/m)

lemma geo_pos {p : ℕ} (hp : 0 < p) (a : ℕ) :
    0 < (∑ i ∈ range (a+1), (p:ℝ)^i)/(p:ℝ)^a := by
  apply div_pos _ (by positivity)
  exact sum_pos (fun i _ => by positivity) ⟨0,mem_range.mpr (by omega)⟩

lemma total_eq {m : ℕ} (hm : 0 < m) : totalLog m = ∑ p ∈ m.primeFactors, loadP m p := by
  unfold totalLog loadP pieceLog
  rw [←Real.log_prod (fun p hp => (geo_pos (Nat.prime_of_mem_primeFactors hp).pos _).ne'),
    prod_div_distrib,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hm.ne']
  have h : (m:ℝ) = ∏ p ∈ m.primeFactors, (p:ℝ)^(m.factorization p) := by
    simpa only [Nat.cast_prod,Nat.cast_pow] using
      congrArg (fun a : ℕ => (a:ℝ)) (Nat.prod_primeFactors_pow_factorization hm.ne')
  simp only [Nat.mul_one,Nat.cast_prod,Nat.cast_sum,Nat.cast_pow]
  rw [←h]

lemma piece_cap {p : ℕ} (hp : p.Prime) (a : ℕ) :
    pieceLog p a ≤ log ((p:ℝ)/(p-1)) := by
  have hl : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  apply Real.log_le_log (geo_pos hp.pos a)
  rw [div_le_div_iff₀ (by positivity) (by linarith),
    geom_sum_mul,pow_succ']
  linarith

lemma loadP_le (m : ℕ) {p : ℕ} (hp : p.Prime) : loadP m p ≤ wt p := by
  have hl : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (p:ℝ)) h1)
  apply (piece_cap hp (m.factorization p)).trans
  apply h.trans
  unfold wt
  rw [Nat.cast_sub hp.pos,Nat.cast_one]
  exact le_of_eq (by field_simp;ring)

lemma loadP_zero {m p : ℕ} (h : ¬p ∣ m) : loadP m p = 0 := by
  simp [loadP,pieceLog,Nat.factorization_eq_zero_of_not_dvd h]

lemma loadP_small {m p a : ℕ} (hm : 0 < m) (hp : p.Prime)
    (h : ¬p^(a+1) ∣ m) :
    loadP m p ≤ pieceLog p a := by
  have h' : m.factorization p ≤ a := by
    rw [hp.pow_dvd_iff_le_factorization hm.ne'] at h
    omega
  suffices Monotone (pieceLog p) from this h'
  apply monotone_nat_of_le_succ
  intro k
  apply Real.log_le_log (geo_pos hp.pos _)
  rw [div_le_div_iff₀ (by have := hp.pos;positivity) (by have := hp.pos;positivity)]
  have he : (∑ i ∈ range (k+1+1), (p:ℝ)^i) =
      (∑ i ∈ range (k+1), (p:ℝ)^i) * p + 1 := by
    rw [sum_range_succ',sum_mul]
    simp only [pow_succ,pow_zero]
  rw [he,pow_succ]
  nlinarith [show 0 ≤ (p:ℝ)^k by positivity]

lemma strict_sigma {m : ℕ} (hm : 0 < m) (h : totalLog m < log 2) :
    ArithmeticFunction.sigma 1 m < 2*m := by
  have hp := ArithmeticFunction.sigma_pos 1 m hm.ne'
  unfold totalLog at h
  rw [Real.log_lt_log_iff (by positivity) (by norm_num),div_lt_iff₀ (by positivity)] at h
  exact_mod_cast h

/- As in H1, control primes above the CRT cutoff by their product. -/
def rough (Y m : ℕ) := m.primeFactors.filter (fun p => Y < p)

lemma rough_sum {Y m : ℕ} (hY : 4^10000 ≤ Y) (hm : 0 < m) (hu : m ≤ 4^(2*Y)) :
    ∑ p ∈ rough Y m, loadP m p ≤ 0.0002 := by
  let S := rough Y m
  have h : Y^S.card ≤ m := by
    have h1 : (∏ p ∈ S, p) ∣ m :=
      (prod_dvd_prod_of_subset S m.primeFactors id (filter_subset ..)).trans
        (Nat.prod_primeFactors_dvd m)
    rw [←prod_const]
    exact (prod_le_prod (fun _ _ => Nat.zero_le _)
      (fun p hp => (mem_filter.mp hp).2.le)).trans (Nat.le_of_dvd hm h1)
  have h1 := (Nat.pow_le_pow_left hY S.card).trans (h.trans hu)
  rw [←pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < 4)] at h1
  have h2 : 10000*(S.card:ℝ) ≤ 2*Y := by exact_mod_cast h1
  have hpos : 0 < Y := lt_of_lt_of_le (Nat.pow_pos (by decide)) hY
  have hreal : 0 < (Y:ℝ) := by positivity
  have htail : ∀ p ∈ S, loadP m p ≤ (1:ℝ)/Y := by
    intro p hp
    obtain ⟨hp,hpY⟩ := mem_filter.mp hp
    apply (loadP_le m (Nat.prime_of_mem_primeFactors hp)).trans
    exact one_div_le_one_div_of_le hreal (by exact_mod_cast (show Y ≤ p-1 by omega))
  apply (sum_le_card_nsmul _ _ _ htail).trans
  rw [nsmul_eq_mul,←mul_div_assoc,mul_one,div_le_iff₀ hreal]
  linarith

lemma factor_split {Y m : ℕ} (hY : 5 ≤ Y) (hm : 0 < m) :
    totalLog m = loadP m 2 + loadP m 3 + loadP m 5 +
      (∑ p ∈ medium Y, loadP m p) + ∑ p ∈ rough Y m, loadP m p := by
  let F : Finset ℕ := {2,3,5}
  have hd : Disjoint F (medium Y) := by
    intro T ht hu p hp
    have h : p ∈ F := ht hp
    have := (medium_prop (hu hp)).2.1
    simp [F] at h
    omega
  have hd' : Disjoint (F ∪ medium Y) (rough Y m) := by
    refine disjoint_left.mpr fun p hp hp' => ?_
    have h : Y < p := (mem_filter.mp hp').2
    rcases mem_union.mp hp with hp|hp
    · simp [F] at hp;omega
    exact h.not_ge (medium_prop hp).2.2
  have hs : m.primeFactors ⊆ (F ∪ medium Y) ∪ rough Y m := by
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    rcases lt_or_ge Y p with hy|hy
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hy⟩)
    apply mem_union_left
    rcases lt_or_ge 5 p with h5|h5
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h5,hy⟩,h⟩)
    have h2 := h.two_le
    have h4 : p ≠ 4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) h
    apply mem_union_left
    simp [F]
    omega
  have hh : ∀ p ∈ (F ∪ medium Y) ∪ rough Y m, p.Prime := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · rcases mem_union.mp hp with hp|hp
      · simp [F] at hp
        rcases hp with rfl|rfl|rfl <;> decide
      exact (medium_prop hp).1
    exact Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  rw [total_eq hm,sum_subset hs (fun p hp h => loadP_zero
    (fun hd => h (Nat.mem_primeFactors.mpr ⟨hh p hp,hd,hm.ne'⟩))),sum_union hd',sum_union hd]
  norm_num [F,add_assoc]

lemma Frame.price_bound {n Y : ℕ} {r : Residues} (fr : Frame n Y r)
    (hY : 4^10000 ≤ Y) (h5 : 5 ≤ Y)
    (hr : ∀ u < 2, ∀ k, bill (medium Y) r u k ≤ price u k)
    {u k m : ℕ} (hu : u < 2) (hm : 0 < m) (he : m+2^k=n+u) :
    totalLog m ≤ loadP m 2 + loadP m 3 + loadP m 5 + price u k + 0.0002 := by
  have hb := fr.high
  have h : m ≤ 4^(2*Y) := (Nat.le_add_right m (2^k)).trans
    (he.le.trans ((Nat.add_le_add_left (Nat.le_of_lt_succ hu) n).trans hb))
  rw [factor_split h5 hm]
  apply add_le_add _ (rough_sum hY hm h)
  apply add_le_add le_rfl
  apply le_trans _ (hr u hu k)
  refine sum_le_sum fun p hp => ?_
  have he' : (m:ZMod p) + 2^k = r p + (u:ZMod p) := by
    rw [←fr.congr p hp]
    exact_mod_cast (congrArg (fun a : ℕ => (a:ZMod p)) he)
  unfold hit
  split
  · exact loadP_le _ (medium_prop hp).1
  rename_i hn
  have hd : ¬p ∣ m := by
    intro hd
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_add] at he'
    exact hn he'.symm
  rw [loadP_zero hd]

end SigmaPart

/-! ## Exact local conditions at 2, 3 and 5 -/

section LocalPart

lemma log3cap (m : ℕ) : loadP m 3 ≤ 0.40547 := by
  apply (piece_cap (by decide : Nat.Prime 3) _).trans
  norm_num
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [Real.log_three_lt_d9,Real.log_two_gt_d9]

lemma log5cap (m : ℕ) : loadP m 5 ≤ 0.22315 := by
  apply (piece_cap (by decide : Nat.Prime 5) _).trans
  norm_num
  rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast
  linarith [Real.log_five_lt_d9,Real.log_two_gt_d9]

lemma log2square {m : ℕ} (hm : 0 < m) (h : ¬ 8 ∣ m) : loadP m 2 ≤ 0.57 := by
  apply (loadP_small (a:=2) hm (by decide : Nat.Prime 2) h).trans
  norm_num [pieceLog,sum_range_succ]
  rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast
  linarith [log7up,Real.log_two_gt_d9]

lemma log2once {m : ℕ} (hm : 0 < m) (h : ¬4 ∣ m) : loadP m 2 ≤ 0.40547 := by
  apply (loadP_small (a:=1) hm (by decide : Nat.Prime 2) h).trans
  norm_num [pieceLog,sum_range_succ]
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [Real.log_three_lt_d9,Real.log_two_gt_d9]

lemma log3once {m : ℕ} (hm : 0 < m) (h : ¬9 ∣ m) : loadP m 3 ≤ 0.28769 := by
  apply (loadP_small (a:=1) hm (by decide : Nat.Prime 3) h).trans
  norm_num [pieceLog,sum_range_succ]
  rw [Real.log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9,Real.log_three_gt_d9]

lemma log5once {m : ℕ} (hm : 0 < m) (h : ¬25 ∣ m) : loadP m 5 ≤ 0.18233 := by
  apply (loadP_small (a:=1) hm (by decide : Nat.Prime 5) h).trans
  norm_num [pieceLog,sum_range_succ]
  rw [Real.log_div (by norm_num) (by norm_num),show (6:ℝ)=2*3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_gt_d9]

lemma cycle_mod {a n b : ℕ} (h : (2:ℕ)^a ≡ 1 [MOD n]) (l : ℕ) :
    2^(a*l+b) ≡ 2^b [MOD n] := by
  rw [pow_add,pow_mul]
  simpa using (h.pow l).mul_right ((2:ℕ)^b)

lemma even_mod3 {k : ℕ} (h : k%2=0) : 2^k%3=1 := by
  have he := cycle_mod (a:=2) (b:=0) (n:=3) (by decide) (k/2)
  rw [show 2*(k/2)+0=k by omega] at he
  exact he

lemma odd_mod5 {k : ℕ} (h : k%2=1) : 2^k%5≠4 := by
  rcases (by omega : k%4=1 ∨ k%4=3) with hk|hk
  · have he := cycle_mod (a:=4) (b:=1) (n:=5) (by decide) (k/4)
    rw [show 4*(k/4)+1=k by omega] at he
    exact fun e => absurd (Eq.trans (Eq.symm he) e) (by decide : ¬ 2^1%5=4)
  have he := cycle_mod (a:=4) (b:=3) (n:=5) (by decide) (k/4)
  rw [show 4*(k/4)+3=k by omega] at he
  exact fun e => absurd (Eq.trans (Eq.symm he) e) (by decide : ¬ 2^3%5=4)

lemma three_mod9 {k : ℕ} (hk : k%2=1) (hd : 3 ∣ k) : 2^k%9=8 := by
  have he := cycle_mod (a:=6) (b:=3) (n:=9) (by decide) (k/6)
  rw [show 6*(k/6)+3=k by omega] at he
  exact he

lemma five_mod25 {k : ℕ} (hk : k%4=2) (hd : 5 ∣ k) : 2^k%25=24 := by
  have he := cycle_mod (a:=20) (b:=10) (n:=25) (by decide) (k/20)
  rw [show 20*(k/20)+10=k by omega] at he
  exact he

lemma small_A {n m k : ℕ} (h : n%1800=29) (hm : 0 < m) (he : m+2^k=n) :
    loadP m 2+loadP m 3+loadP m 5+price 0 k+0.0002 < log 2 := by
  have hlog := Real.log_two_gt_d9
  by_cases h0 : k=0
  · subst k
    rw [pow_zero] at he
    rw [loadP_zero (by omega : ¬3 ∣ m),loadP_zero (by omega : ¬5 ∣ m),price_zero]
    linarith [log2square hm (by omega)]
  have h2 : 2 ∣ 2^k := dvd_pow_self _ h0
  rw [loadP_zero (by omega : ¬2 ∣ m)]
  rcases (by omega : k%2=1 ∨ k%2=0) with ho|heven
  · have h5 := odd_mod5 ho
    rw [loadP_zero (by omega : ¬5 ∣ m)]
    have hu := price_odd ho
    by_cases hd : 3 ∣ k
    · rw [if_pos hd] at hu
      have h9 := three_mod9 ho hd
      linarith [log3once hm (by omega)]
    rw [if_neg hd] at hu
    linarith [log3cap m]
  have h3 := even_mod3 heven
  rw [loadP_zero (by omega : ¬3 ∣ m)]
  rcases (by omega : k%4=0 ∨ k%4=2) with hf|hf
  · linarith [price_four hf,log5cap m]
  have hu := price_two hf
  by_cases hd : 5 ∣ k
  · rw [if_pos hd] at hu
    have h25 := five_mod25 hf hd
    linarith [log5once hm (by omega)]
  rw [if_neg hd] at hu
  linarith [log5cap m]

lemma small_B {n m k : ℕ} (h : n%1800=29) (hm : 0 < m)
    (he : m+2^k=n+1) (hk : k ≠ 1) :
    loadP m 2+loadP m 3+loadP m 5+price 1 k+0.0002 < log 2 := by
  have hd3 : ¬3 ∣ 2^k := fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have hd5 : ¬5 ∣ 2^k := fun h => (by decide : ¬5 ∣ 2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow h)
  have hn : ¬4 ∣ m := by
    by_cases h0 : k=0
    · subst k;rw [pow_zero] at he;omega
    have hh : 4 ∣ 2^k := pow_dvd_pow 2 (by omega : 2 ≤ k)
    omega
  rw [loadP_zero (by omega : ¬3 ∣ m),loadP_zero (by omega : ¬5 ∣ m)]
  linarith [Real.log_two_gt_d9,price_B k,log2once hm hn]

end LocalPart

/-! ## Consecutive deficient differences -/

section EndPart

/-- Arbitrarily large consecutive terms. The two occurrences of n−1
are handled together, using the bound at exponent zero on the first side. -/
theorem pairs (B : ℕ) : ∃ n : ℕ, B < n ∧ 2 ≤ n ∧
    (∀ k : ℕ, 2^k < n → ArithmeticFunction.sigma 1 (n-2^k) < 2*(n-2^k)) ∧
    ∀ k : ℕ, 2^k < n+1 → ArithmeticFunction.sigma 1 (n+1-2^k) < 2*(n+1-2^k) := by
  let Y := max (4^10000) ((B+3)*1800)
  have hBY : (B+3)*1800 ≤ Y := le_max_right _ _
  have hY : 4^10000 ≤ Y := le_max_left _ _
  have h5 : 5 ≤ Y := le_trans (by omega : 5 ≤ (B+3)*1800) hBY
  obtain ⟨r,hr⟩ := all_pay (medium Y) (fun _ hp =>
    ⟨(medium_prop hp).1,(medium_prop hp).2.1⟩)
  obtain ⟨n,hB,hn,fr⟩ := make_frame hBY r
  have hA : ∀ k : ℕ, 2^k < n → ArithmeticFunction.sigma 1 (n-2^k) < 2*(n-2^k) := by
    intro k hk
    have hm := Nat.sub_pos_of_lt hk
    have he := Nat.sub_add_cancel hk.le
    apply strict_sigma hm
    apply lt_of_le_of_lt (fr.price_bound hY h5 hr (u:=0) (k:=k) (by decide) hm he)
    exact small_A fr.small hm he
  refine ⟨n,hB,hn,hA,?_⟩
  intro k hk
  by_cases hk1 : k=1
  · subst k
    rw [pow_one,show n+1-2=n-1 by omega]
    simpa only [pow_zero] using hA 0 (by rw [pow_zero]; exact hn)
  have hm := Nat.sub_pos_of_lt hk
  have he := Nat.sub_add_cancel hk.le
  apply strict_sigma hm
  apply lt_of_le_of_lt (fr.price_bound hY h5 hr (u:=1) (k:=k) (by decide) hm he)
  exact small_B fr.small hm he hk1

end EndPart

end AD
end

theorem result : OMA.R_oeis_a108957_R1.H2 := by
  unfold OMA.R_oeis_a108957_R1.H2
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨n,hB,hn,hA,hC⟩ := AD.pairs B
  exact ⟨n,⟨⟨hn,hA⟩,⟨hn.trans (Nat.le_succ n),hC⟩⟩,hB⟩

end Child1

theorem OMA.solution : type_of% @OMA.S_oeis_a108957.main :=
by
  have h1 := Child0.result
  have h2 := Child1.result
  exact ⟨h1, h2⟩
