import FormalConjectures.ErdosProblems.«897»

/-!
# One-sided logarithmic rigidity for additive functions

Write F for an additive function on the positive integers. Suppose that
either F(p^k) = F(p) at every positive prime-power exponent, or
F(p^k) = k F(p) there. A bound F(n+1) − F(n) ≤ C log n for all large n
forces |F(p)| ≤ B log p for every prime p. The proof handles the two models
simultaneously, with the first exponent in both models equal to one.

## The averaging argument

Normalize on a large finite range by dividing by a bound for the absolute
prime slopes, adding the logarithm and halving. Write the resulting function
as a divisor sum of coefficients w(d) in [0, Λ(d)]. Put
M(V) = ∑_{d≤V} w(d)/d. The central estimate `Scale.gap_abs` shows that

  ∑_{p∈P} |F(p) + M(⌊U/p⌋) − M(U)| / p ≤ 35 ε log X

for any family of primes in [t,X], at all scales X^6 ≤ U ≤ X^12, provided
log X / log t is bounded, X is sufficiently large and the normalized
upward jumps are sufficiently small. For the reverse inequality we use
log − F and the opposite neighbor.

To prove it, sum over the neighbors of multiples of the selected primes
and expand F(dr). For intermediate complementary factors r, complete each
congruence dr ≡ ±1 mod p to a single class in d, including a zero class
when p divides r. Nonnegative coefficients permit this upper bound. The
centered classes have small weighted covariance for different primes by
the Chinese remainder theorem. At a common prime the extra term requires
r ≡ s mod p. Weighting the square by d makes the diagonal contribution
summable in r. Cauchy–Schwarz, elementary progression counts and the
Chebyshev bound on the Mangoldt sum give the estimate.

## From averages to individual values

On a geometric grid the same prime q gives small errors at every step.
Consequently the mean increments track a single slope a = F(q)/log q.
This bounds ∑ |w(d) − a Λ(d)|/d. To test a prime power u, choose r ≤ X
so r and ur ± 1 have small errors and the latter has no prime-power divisor
above X. Each such large divisor costs at least half log X in the difference
between log(ur ± 1) and the sum of log p over its distinct prime divisors
up to X. Counting divisibility along the progression bounds the average
cost. The common-prime correction for F(ur) has bounded mean as well.

Dyadic descent gives an initial quadratic bound in log n. An exceptionally
steep prime can therefore be chosen with bounded further growth up to its
400th power. Compare this prime with a nearby power of two after subtracting
the linear logarithmic trend on powers of two. The uniform approximation at
both points contradicts the choice of the prime.

## Context

The related unrestricted additive question has counterexamples of Wirsing,
as discussed in the source statement. Earlier work on the complete branch
includes LordMike's reduction using an estimate of Elliott and avivorly's
bound for downward jumps via a square identity. The proof here derives the
needed one-sided estimate directly. Recent conditional prime-sum criteria
include aiXiv 2612.02481, 2612.02485 and 2612.02491.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos897.erdos_897.variants.parts.i.R1.lean#L192-L273 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos897.erdos_897.variants.parts.i.R1.H2.lean#L56-L110 (via LTS Wiki)
-/

noncomputable section

open Finset Real
namespace PrimeSlope897

/- Counts of residue classes on positive initial intervals -/
def seg (N : ℕ) : Finset ℕ := Icc 1 N

@[simp] lemma in_seg {d N : ℕ} : d ∈ seg N ↔ 1 ≤ d ∧ d ≤ N := mem_Icc
@[simp] lemma size_seg (N : ℕ) : (seg N).card = N := by simp [seg]
@[simp] lemma sum_units (N : ℕ) (u : ℝ) : ∑ _ ∈ seg N, u = N * u := by simp

lemma floor_multiple {N p : ℕ} (hp : 0 < p) :
    |((N / p : ℕ) : ℝ) - N / (p : ℝ)| ≤ 1 := by
  have h : (0 : ℝ) < p := by positivity
  have h₁ : ((N / p : ℕ) : ℝ) * p ≤ N := by exact_mod_cast Nat.div_mul_le_self N p
  have h₂ : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast Nat.lt_div_mul_add hp
  rw [abs_le]
  constructor <;> field_simp <;> linarith

def cng (p a d : ℕ) : ℝ := if d ≡ a [MOD p] then 1 else 0

lemma ap_count {p : ℕ} (hp : 0 < p) (N a : ℕ) :
    |(∑ d ∈ seg N, cng p a d) - N / (p : ℝ)| ≤ 2 := by
  let s := (seg N).filter (fun d ↦ d ≡ a [MOD p])
  have up : s.card ≤ N / p + 1 := by
    rw [← card_range (N / p + 1)]
    apply card_le_card_of_injOn (fun d ↦ d / p)
    · intro d hd
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (in_seg.mp (mem_filter.mp hd).1).2))
    · intro x hx y hy h
      have h₁ := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      have h₂ : x % p = y % p := h₁
      change x / p = y / p at h
      rw [← Nat.div_add_mod x p, h, h₂, Nat.div_add_mod]
  have low : N / p ≤ s.card + 1 := by
    suffices (seg (N / p - 1)).card ≤ s.card by simp only [size_seg] at this; omega
    apply card_le_card_of_injOn (fun d ↦ d * p + a % p)
    · intro d hd
      obtain ⟨hd1, hd2⟩ := in_seg.mp hd
      have h₁ := Nat.mul_le_mul_right p (show d+1 ≤ N/p by omega)
      have h₂ := Nat.div_mul_le_self N p
      have h₃ := Nat.mod_lt a hp
      rw [Nat.add_mul, one_mul] at h₁
      have h₄ : 0 < d * p := Nat.mul_pos hd1 hp
      change d * p + a % p ∈ s
      refine mem_filter.mpr ⟨in_seg.mpr ⟨by omega, by omega⟩, ?_⟩
      simp [Nat.ModEq, Nat.add_mod]
    · intro x _ y _ h
      exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel h)
  have eq : (∑ d ∈ seg N, cng p a d) = (s.card : ℝ) := by
    simp [cng, s]
  rw [eq, abs_le]
  have a₁ : (s.card : ℝ) ≤ ((N / p : ℕ) : ℝ) + 1 := by exact_mod_cast up
  have a₂ : ((N / p : ℕ) : ℝ) ≤ s.card + 1 := by exact_mod_cast low
  obtain ⟨h, k⟩ := abs_le.mp (floor_multiple (N := N) hp)
  constructor <;> linarith

lemma seg_succ (N : ℕ) : seg (N+1) = insert (N+1) (seg N) := by
  ext d; simp; omega

lemma parts (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ seg N, (d : ℝ) * f d =
      N * (∑ d ∈ seg N, f d) - ∑ k ∈ range N, ∑ d ∈ seg k, f d := by
  induction N with
  | zero => simp [seg]
  | succ N ih =>
    rw [seg_succ, sum_insert (by simp), sum_insert (by simp), ih, sum_range_succ]
    push_cast; ring

lemma ap_weighted {p : ℕ} (hp : 0 < p) (N a : ℕ) :
    |(∑ d ∈ seg N, (d : ℝ) * cng p a d) - (∑ d ∈ seg N, (d : ℝ)) / p| ≤ 4 * N := by
  let f (d : ℕ) := cng p a d - 1 / (p : ℝ)
  have small (k : ℕ) : |∑ d ∈ seg k, f d| ≤ 2 := by
    simp only [f, sum_sub_distrib, sum_units, ← mul_div_assoc, mul_one]
    exact ap_count hp k a
  have h : (∑ d ∈ seg N, (d : ℝ) * f d) =
      (∑ d ∈ seg N, (d : ℝ) * cng p a d) - (∑ d ∈ seg N, (d : ℝ)) / p := by
    simp [f, mul_sub, sum_sub_distrib, div_eq_mul_inv, ← sum_mul]
  rw [← h, parts]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, Nat.abs_cast]
  refine (add_le_add (mul_le_mul_of_nonneg_left (small N) (by positivity))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ small k))).trans ?_
  simp; linarith

def mate (p c r : ℕ) : ℕ := ((c : ZMod p) * (r : ZMod p)⁻¹).val

lemma mate_hit {p c r d : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c)
    (h : d * r ≡ c [MOD p]) : d ≡ mate p c r [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hr : (r : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ hc ((h.dvd_iff (dvd_refl p)).mp (dvd_mul_of_dvd_right hd _))
  rw [← ZMod.natCast_eq_natCast_iff, mate, ZMod.natCast_zmod_val]
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul] at h
  rw [← h, mul_inv_cancel_right₀ hr]

lemma mate_inj {p c r s : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c)
    (h : mate p c r ≡ mate p c s [MOD p]) : r ≡ s [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (c : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  rw [← ZMod.natCast_eq_natCast_iff, mate, mate, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val] at h
  rw [← ZMod.natCast_eq_natCast_iff]
  exact inv_injective (mul_left_cancel₀ hn h)

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

/- Weighted covariance of two completed congruence classes -/
def dev (p a d : ℕ) : ℝ := cng p a d - 1 / (p : ℝ)

lemma cng_nonneg (p a d : ℕ) : 0 ≤ cng p a d := by unfold cng; split <;> norm_num

lemma mass_seg (N : ℕ) : (∑ d ∈ seg N, (d : ℝ)) ≤ (N : ℝ) ^ 2 := by
  rw [sq, ← sum_units N (N : ℝ)]
  exact sum_le_sum fun _ hd ↦ by exact_mod_cast (in_seg.mp hd).2

lemma joint_bound {p q c b : ℕ} (hp : p.Prime) (hq : q.Prime) (hc : ¬ p ∣ c)
    (hcb : p = q → c = b) (N r s : ℕ) :
    (∑ d ∈ seg N, (d : ℝ) * (cng p (mate p c r) d * cng q (mate q b s) d)) ≤
      4 * N + (∑ d ∈ seg N, (d : ℝ)) / (p * (q : ℝ)) +
        if p = q then ((N : ℝ)^2 / p) * cng p s r else 0 := by
  have ht : 0 ≤ ∑ d ∈ seg N, (d : ℝ) := by positivity
  by_cases h : p = q
  · subst q
    have he := hcb rfl
    subst b
    rw [if_pos rfl]
    by_cases hrs : r ≡ s [MOD p]
    · have h' := (abs_le.mp (ap_weighted hp.pos N (mate p c r))).2
      refine le_trans (b := ∑ d ∈ seg N, (d : ℝ) * cng p (mate p c r) d) ?_ ?_
      · apply sum_le_sum
        intro d _
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        unfold cng; split_ifs <;> norm_num
      · rw [show cng p s r = 1 from if_pos hrs, mul_one]
        have h₁ := div_le_div_of_nonneg_right (mass_seg N) (Nat.cast_nonneg p : (0:ℝ) ≤ p)
        have h₂ : 0 ≤ (∑ d ∈ seg N, (d : ℝ)) / (p * (p : ℝ)) := by positivity
        linarith
    · have hz (d : ℕ) : cng p (mate p c r) d * cng p (mate p c s) d = 0 := by
        unfold cng
        split_ifs with hd hd'
        · exact (hrs (mate_inj hp hc (hd.symm.trans hd'))).elim
        all_goals norm_num
      simp_rw [hz, mul_zero, sum_const_zero, show cng p s r = 0 from if_neg hrs]
      positivity
  · rw [if_neg h, add_zero]
    have hcop := (Nat.coprime_primes hp hq).2 h
    obtain ⟨a, ha, ha'⟩ := Nat.chineseRemainder hcop (mate p c r) (mate q b s)
    have he (d : ℕ) :
        cng p (mate p c r) d * cng q (mate q b s) d = cng (p*q) a d := by
      have hx : d ≡ a [MOD p*q] ↔ d ≡ mate p c r [MOD p] ∧ d ≡ mate q b s [MOD q] := by
        rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
        exact and_congr ⟨fun h₁ ↦ h₁.trans ha, fun h₁ ↦ h₁.trans ha.symm⟩
          ⟨fun h₁ ↦ h₁.trans ha', fun h₁ ↦ h₁.trans ha'.symm⟩
      simp only [cng, hx]
      split_ifs <;> simp_all
    simp_rw [he]
    have h' := (abs_le.mp (ap_weighted (Nat.mul_pos hp.pos hq.pos) N a)).2
    rw [Nat.cast_mul] at h'
    linarith

lemma weighted_down {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (N a : ℕ) :
    (∑ d ∈ seg N, (d : ℝ)) / (p * (q : ℝ)) - 4 * N ≤
    (∑ d ∈ seg N, (d : ℝ) * cng p a d) / q := by
  have hh := (abs_le.mp (ap_weighted hp N a)).1
  rw [show (∑ d ∈ seg N, (d : ℝ)) / (p * (q : ℝ)) =
     (∑ d ∈ seg N, (d : ℝ)) / p / q by ring]
  have h₁ := div_le_div_of_nonneg_right hh (Nat.cast_nonneg q : (0:ℝ) ≤ q)
  have h₂ : 4 * (N:ℝ) / q ≤ 4 * N := div_le_self (by positivity) (by exact_mod_cast hq)
  rw [sub_div, neg_div] at h₁
  linarith

lemma covariance {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (c : ℕ → ℕ) (hc : ¬ p ∣ c p)
    (N r s : ℕ) :
    (∑ d ∈ seg N, (d : ℝ) * (dev p (mate p (c p) r) d * dev q (mate q (c q) s) d)) ≤
      12 * N + if p = q then ((N : ℝ)^2 / p) * cng p s r else 0 := by
  have h := joint_bound (b := c q) hp hq hc (congrArg c) N r s
  let a := mate p (c p) r
  let b := mate q (c q) s
  have e (d : ℕ) : (d : ℝ) * (dev p a d * dev q b d) =
      d * (cng p a d * cng q b d) - d * cng p a d / q - d * cng q b d / p +
        d / (p * (q : ℝ)) := by
    unfold dev; ring
  change (∑ d ∈ seg N, (d : ℝ) * (dev p a d * dev q b d)) ≤ _
  simp only [e, sum_add_distrib, sum_sub_distrib, ← sum_div]
  have h₁ := weighted_down hp.pos hq.pos N a
  have h₂ := weighted_down hq.pos hp.pos N b
  rw [mul_comm (q : ℝ)] at h₂
  dsimp [a,b] at *
  linarith

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

/- Summation over prime moduli and ordered pairs of complementary factors -/
def dens (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / (p : ℝ)

lemma dens_nonneg (P : Finset ℕ) : 0 ≤ dens P := by unfold dens; positivity

structure APData (P : Finset ℕ) (c : ℕ → ℕ) (H : ℕ) : Prop where
  bound : ∀ p ∈ P, H ≤ p
  prime : ∀ p ∈ P, p.Prime
  cop : ∀ p ∈ P, ¬ p ∣ c p

def row (P : Finset ℕ) (c : ℕ → ℕ) (r d : ℕ) : ℝ :=
  ∑ p ∈ P, dev p (mate p (c p) r) d

lemma cov_sum {P : Finset ℕ} {c : ℕ → ℕ} {H : ℕ} (A : APData P c H) (N r s : ℕ) :
    (∑ d ∈ seg N, (d : ℝ) * (row P c r d * row P c s d)) ≤
      12 * N * P.card ^ 2 + ∑ p ∈ P, (N : ℝ)^2 / p * cng p s r := by
  simp only [row, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ p : ℕ,
    (∑ d ∈ seg N, ∑ q ∈ P, (d : ℝ) *
      (dev p (mate p (c p) r) d * dev q (mate q (c q) s) d)) =
    ∑ q ∈ P, ∑ d ∈ seg N, (d : ℝ) *
      (dev p (mate p (c p) r) d * dev q (mate q (c q) s) d) from fun _ ↦ sum_comm]
  refine (sum_le_sum (s := P) fun p hp ↦
    sum_le_sum (s := P) fun q hq ↦ covariance (A.prime p hp) (A.prime q hq) c
      (A.cop p hp) N r s).trans ?_
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
  have h (p : ℕ) (hp : p ∈ P) :
      (∑ q ∈ P, if p = q then (N : ℝ)^2 / p * cng p s r else 0) =
      (N : ℝ)^2 / p * cng p s r := by simp [hp]
  rw [sum_congr rfl h]
  exact le_of_eq (by ring)

lemma ap_count_sub (p r L : ℕ) (hp : 0 < p) :
    (∑ s ∈ Ioc L r, cng p s r) ≤ r / (p : ℝ) + 2 := by
  have h (s : ℕ) : cng p s r = cng p r s := by
    unfold cng
    by_cases h : r ≡ s [MOD p]
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun g ↦ h g.symm)]
  simp_rw [h]
  have h₁ := (abs_le.mp (ap_count hp r r)).2
  refine le_trans (b := ∑ s ∈ seg r, cng p r s)
    (sum_le_sum_of_subset_of_nonneg (by intro i hi; simp at hi ⊢; omega)
      (fun i _ _ ↦ cng_nonneg _ _ _)) ?_
  linarith

lemma cov_band {P : Finset ℕ} {c : ℕ → ℕ} {H : ℕ} (A : APData P c H)
    (hH : 0 < H) (N r L : ℕ) :
    (∑ s ∈ Ioc L r, ∑ d ∈ seg N, (d : ℝ) * (row P c r d * row P c s d)) ≤
      12 * r * N * P.card ^ 2 + (N : ℝ)^2 * (r / (H : ℝ) + 2) * dens P := by
  refine (sum_le_sum fun s _ ↦ cov_sum A N r s).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
  apply add_le_add
  · have h₁ : ((Ioc L r).card : ℝ) ≤ r := by exact_mod_cast (Nat.card_Ioc L r ▸ Nat.sub_le r L : (Ioc L r).card ≤ r)
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 12 * (N:ℝ) * P.card ^ 2)).trans ?_
    exact le_of_eq (by ring)
  · unfold dens
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    rw [← mul_sum]
    have h₁ := ap_count_sub p r L (A.prime p hp).pos
    have h₂ := div_le_div_of_nonneg_left (Nat.cast_nonneg r : (0:ℝ) ≤ r)
      (show (0:ℝ) < H by positivity) (show (H:ℝ) ≤ p by exact_mod_cast A.bound p hp)
    refine (mul_le_mul_of_nonneg_left (h₁.trans (add_le_add_left h₂ _)) (by positivity :
      0 ≤ (N:ℝ)^2 / p)).trans ?_
    exact le_of_eq (by ring)

lemma Ioc_step (L m : ℕ) (hm : L ≤ m) :
    Ioc L (m+1) = insert (m+1) (Ioc L m) := by
  ext; simp; omega

lemma triangular (L m : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ Ioc L m, f r)^2 ≤ 2 * ∑ r ∈ Ioc L m, ∑ s ∈ Ioc L r, f r * f s := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases h : L ≤ m
    · rw [Ioc_step _ _ h, sum_insert (by simp), sum_insert (by simp),
        Ioc_step _ _ h, sum_insert (by simp), ← mul_sum]
      nlinarith [sq_nonneg (f (m+1))]
    · rw [Ioc_eq_empty_of_le (by omega : m+1 ≤ L)]
      simp

lemma log_tail {L m : ℕ} (hL : 0 < L) (hm : L ≤ m) :
    ∑ r ∈ Ioc L m, 1 / (r : ℝ) ≤ log m - log L := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Ioc_step _ _ hm, sum_insert (by simp), Nat.cast_add, Nat.cast_one]
    have h : (0:ℝ) < m := Nat.cast_pos.mpr (hL.trans_le hm)
    have h₁ := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < m / ((m : ℝ) + 1))
    rw [Real.log_div (by positivity) (by positivity)] at h₁
    have h₂ : (m:ℝ) / (m + 1 : ℝ) + 1 / (m + 1 : ℝ) = 1 := by
      rw [← add_div, div_self (by positivity)]
    linarith

lemma sq_tail {L m : ℕ} (hL : 0 < L) (hm : L ≤ m) :
    ∑ r ∈ Ioc L m, 1 / (r : ℝ)^2 ≤ 1 / (L : ℝ) := by
  suffices (∑ r ∈ Ioc L m, 1 / (r : ℝ)^2) ≤ 1 / (L : ℝ) - 1 / m by
    exact this.trans (sub_le_self _ (by positivity))
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Ioc_step _ _ hm, sum_insert (by simp), Nat.cast_add, Nat.cast_one]
    have h : (0:ℝ) < m := Nat.cast_pos.mpr (hL.trans_le hm)
    have h₁ : 1 / ((m:ℝ) + 1)^2 ≤ 1 / (m:ℝ) - 1 / ((m:ℝ)+1) := by field_simp; linarith
    linarith

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

/- The weighted mean square over the middle range -/
def block (P : Finset ℕ) (c : ℕ → ℕ) (U r d : ℕ) : ℝ :=
  if d*r ≤ U then row P c r d else 0

def excess (P : Finset ℕ) (c : ℕ → ℕ) (U L M d : ℕ) : ℝ :=
  ∑ r ∈ Ioc L M, block P c U r d

lemma pair_block (P : Finset ℕ) (c : ℕ → ℕ) (U : ℕ) {r s : ℕ} (hr : 0 < r) (hs : s ≤ r) :
    (∑ d ∈ seg U, (d : ℝ) * (block P c U r d * block P c U s d)) =
    ∑ d ∈ seg (U/r), (d : ℝ) * (row P c r d * row P c s d) := by
  have h : seg (U/r) = (seg U).filter (fun d ↦ d*r ≤ U) := by
    ext d
    rw [mem_filter, in_seg, in_seg, ← Nat.le_div_iff_mul_le hr]
    have := Nat.div_le_self U r
    omega
  rw [h, sum_filter]
  apply sum_congr rfl
  intro d _
  unfold block
  split_ifs with hd hd'
  · rfl
  · exact (hd' ((Nat.mul_le_mul_left d hs).trans hd)).elim
  all_goals ring

lemma row_bound {P : Finset ℕ} {c : ℕ → ℕ} {H r : ℕ} (A : APData P c H)
    (hH : 0 < H) (U L : ℕ) (hr : 0 < r) :
    (∑ s ∈ Ioc L r, ∑ d ∈ seg U, (d : ℝ) * (block P c U r d * block P c U s d)) ≤
      12 * U * P.card ^ 2 +
      ((U : ℝ)^2 * dens P) * ((1 / H) * (1 / r) + 2 * (1 / (r:ℝ)^2)) := by
  have e : (∑ s ∈ Ioc L r, ∑ d ∈ seg U, (d : ℝ) * (block P c U r d * block P c U s d)) =
      ∑ s ∈ Ioc L r, ∑ d ∈ seg (U/r), (d : ℝ) * (row P c r d * row P c s d) :=
    sum_congr rfl fun s hs ↦ pair_block P c U hr (mem_Ioc.mp hs).2
  rw [e]
  refine (cov_band A hH (U/r) r L).trans ?_
  have h : ((U / r : ℕ) : ℝ) ≤ (U:ℝ) / r := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self U r
  have h₀ := dens_nonneg P
  refine le_trans (b := 12 * (r:ℝ) * ((U:ℝ) / r) * P.card ^ 2 +
      ((U:ℝ) / r)^2 * (r / (H:ℝ) + 2) * dens P) ?_ ?_
  · gcongr
  · exact le_of_eq (by field_simp)

lemma weighted_energy (P : Finset ℕ) (c : ℕ → ℕ) (U L M : ℕ) :
    (∑ d ∈ seg U, (d : ℝ) * excess P c U L M d ^ 2) ≤
    2 * ∑ r ∈ Ioc L M, ∑ s ∈ Ioc L r,
      ∑ d ∈ seg U, (d : ℝ) * (block P c U r d * block P c U s d) := by
  have step (d : ℕ) : (d:ℝ) * excess P c U L M d ^ 2 ≤
      2 * ∑ r ∈ Ioc L M, ∑ s ∈ Ioc L r,
        (d:ℝ) * (block P c U r d * block P c U s d) := by
    refine (mul_le_mul_of_nonneg_left (triangular L M (fun r ↦ block P c U r d))
      (Nat.cast_nonneg d : (0:ℝ) ≤ d)).trans ?_
    rw [mul_left_comm]
    simp only [mul_sum, le_refl]
  refine (sum_le_sum fun d (_ : d ∈ seg U) ↦ step d).trans ?_
  rw [← mul_sum, sum_comm]
  refine le_of_eq (congrArg (fun z : ℝ ↦ 2*z) ?_)
  exact sum_congr rfl fun r _ ↦ sum_comm

lemma variance {P : Finset ℕ} {c : ℕ → ℕ} {H L M : ℕ} (A : APData P c H)
    (hH : 0 < H) (hL : 0 < L) (hLM : L ≤ M) (U : ℕ) :
    (∑ d ∈ seg U, (d : ℝ) * excess P c U L M d ^ 2) ≤
      2 * (M * (12 * U * P.card ^ 2) +
        ((U : ℝ)^2 * dens P) * ((1 / H) * log M + 2 * (1 / (L:ℝ)))) := by
  refine (weighted_energy P c U L M).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (sum_le_sum (s := Ioc L M) fun r hr ↦
    row_bound A hH U L (hL.trans (mem_Ioc.mp hr).1)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_add_distrib,
    ← mul_sum, ← mul_sum]
  have ha : ((Ioc L M).card : ℝ) ≤ M := by exact_mod_cast (show (Ioc L M).card ≤ M by simp)
  have hb := dens_nonneg P
  have hc := (log_tail hL hLM).trans (sub_le_self _ (log_natCast_nonneg L))
  have hd := sq_tail hL hLM
  gcongr

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open ArithmeticFunction hiding log

/- Divisor expansions and their harmonic means -/
def total (W : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, W d

def mean (W : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ seg n, W d / d

def Controlled (W : ℕ → ℝ) (U : ℕ) : Prop :=
  ∀ d ∈ seg U, 0 ≤ W d ∧ W d ≤ Λ d

lemma seg_sub {n m : ℕ} (h : n ≤ m) : seg n ⊆ seg m :=
  fun _ hi ↦ in_seg.mpr ⟨(in_seg.mp hi).1, (in_seg.mp hi).2.trans h⟩

lemma Controlled.mono {W : ℕ → ℝ} {U T : ℕ} (h : Controlled W U) (hT : T ≤ U) :
    Controlled W T := fun d hd ↦ h d (seg_sub hT hd)

lemma tot_sub (W : ℕ → ℝ) {n N : ℕ} (hn : n ∈ seg N) :
    total W n = ∑ d ∈ seg N, if d ∣ n then W d else 0 := by
  obtain ⟨ha,hb⟩ := in_seg.mp hn
  have h : (seg N).filter (fun d ↦ d ∣ n) = n.divisors := by
    ext d
    simp only [mem_filter, in_seg, Nat.mem_divisors]
    have h' : 0 < n := ha
    exact ⟨fun h ↦ ⟨h.2, h'.ne'⟩, fun h ↦
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 h', (Nat.le_of_dvd h' h.1).trans hb⟩, h.1⟩⟩
  rw [← sum_filter, h, total]

lemma map_multiples (W : ℕ → ℝ) (N : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ n ∈ seg N, if d ∣ n then W n else 0) =
    ∑ r ∈ seg (N/d), W (d*r) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun r _ ↦ d*r) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨ha,hb⟩ := in_seg.mp hr
    exact mem_filter.mpr ⟨in_seg.mpr ⟨Nat.mul_pos hd ha, by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hb⟩, dvd_mul_right d r⟩
  · exact fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    obtain ⟨h₁,h₂⟩ := in_seg.mp hn
    refine ⟨n/d, in_seg.mpr ⟨Nat.div_pos (Nat.le_of_dvd h₁ he) hd,
      Nat.div_le_div_right h₂⟩, Nat.mul_div_cancel' he⟩
  · intros; rfl

lemma switch_div (W b : ℕ → ℝ) (U : ℕ) :
    (∑ n ∈ seg U, total W n * b n) =
    ∑ d ∈ seg U, W d * ∑ r ∈ seg (U/d), b (d*r) := by
  trans ∑ n ∈ seg U, ∑ d ∈ seg U, if d ∣ n then W d * b n else 0
  · apply sum_congr rfl
    intro n hn
    rw [tot_sub W hn, sum_mul]
    simp
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← map_multiples b U (in_seg.mp hd).1, mul_sum]
  simp

lemma psi_bound (U : ℕ) : ∑ d ∈ seg U, Λ d ≤ 7 * (U:ℝ) := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg U : (0:ℝ) ≤ U)
  simp only [Chebyshev.psi, Nat.floor_natCast] at h
  have h₁ : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  rw [show seg U = Ioc 0 U by ext d; simp; omega]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith : log 4 + 4 ≤ 7) (by positivity))

lemma mg_ctrl (U : ℕ) : Controlled (fun d ↦ Λ d) U :=
  fun _ _ ↦ ⟨vonMangoldt_nonneg, le_rfl⟩

lemma controlled_le {W : ℕ → ℝ} {U : ℕ} (h : Controlled W U) :
    ∑ d ∈ seg U, W d ≤ 7 * (U:ℝ) :=
  (sum_le_sum fun d hd ↦ (h d hd).2).trans (psi_bound U)

lemma mean_approx {W : ℕ → ℝ} {U : ℕ} (h : Controlled W U) :
    |(∑ n ∈ seg U, total W n) - U * mean W U| ≤ 7 * U := by
  have hs := switch_div W (fun _ ↦ 1) U
  simp only [mul_one, sum_units] at hs
  rw [hs, mean, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (controlled_le h))
  intro d hd
  have hn := (h d hd).1
  rw [show W d * ((U/d:ℕ):ℝ) - U * (W d / d) =
      W d * (((U/d:ℕ):ℝ) - U / (d : ℝ)) by ring, abs_mul, abs_of_nonneg hn]
  exact mul_le_of_le_one_right hn (floor_multiple (in_seg.mp hd).1)

lemma sumlog (N : ℕ) :
    |(∑ n ∈ seg N, log n) - N * log N| ≤ N := by
  have he : ∑ n ∈ seg N, log n ≤ N * log N := by
    rw [← sum_units]
    apply sum_le_sum
    intro n hn
    obtain ⟨h₁,h₂⟩ := in_seg.mp hn
    exact log_le_log (by positivity) (by exact_mod_cast h₂)
  refine abs_le.mpr ⟨?_, by linarith [Nat.cast_nonneg (α:=ℝ) N]⟩
  clear he
  induction N with
  | zero => simp [seg]
  | succ N ih =>
    rw [seg_succ, sum_insert (by simp), Nat.cast_add, Nat.cast_one]
    by_cases hN : N = 0
    · simp [hN, seg]
    have hh : 0 < (N:ℝ) := by positivity
    have h := log_le_sub_one_of_pos (by positivity : (0:ℝ) < ((N:ℝ) + 1) / N)
    rw [log_div (by positivity) (by positivity)] at h
    field_simp at h
    linarith

def mg (d : ℕ) : ℝ := Λ d

lemma mean_log (U : ℕ) : |mean mg U - log U| ≤ 8 := by
  by_cases h : U = 0
  · simp [h, mean, seg]
  have he : ∑ n ∈ seg U, total mg n = ∑ n ∈ seg U, log n :=
    sum_congr rfl fun n _ ↦ vonMangoldt_sum
  have hs := mean_approx (W:=mg) (mg_ctrl U)
  rw [he] at hs
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < U)
  rw [← abs_of_nonneg (Nat.cast_nonneg U : (0:ℝ) ≤ U), ← abs_mul,
    abs_of_nonneg (Nat.cast_nonneg U : (0:ℝ) ≤ U)]
  rcases abs_le.mp hs with ⟨ha,hb⟩
  rcases abs_le.mp (sumlog U) with ⟨hc,hd⟩
  rw [abs_le]; constructor <;> linarith

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open ArithmeticFunction hiding log

/- The short and long ranges in the divisor expansion -/
def hits (P : Finset ℕ) (c : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, cng p (c p) n

lemma hits_le {P : Finset ℕ} {c : ℕ → ℕ} {H : ℕ} (A : APData P c H) (d r : ℕ) :
    hits P c (d*r) - dens P ≤ row P c r d := by
  unfold hits dens row dev
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  apply sub_le_sub_right
  unfold cng
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (mate_hit (A.prime p hp) (A.cop p hp) h)).elim
  all_goals norm_num

lemma row_sum (P : Finset ℕ) (c : ℕ → ℕ) (A : ∀ p ∈ P, p.Prime) (r N : ℕ) :
    |∑ d ∈ seg N, row P c r d| ≤ 2 * P.card := by
  unfold row
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he : (2:ℝ) * P.card = ∑ _ ∈ P, (2:ℝ) := by simp [mul_comm]
  rw [he]
  apply sum_le_sum
  intro p hp
  simp only [dev, sum_sub_distrib, sum_units, ← mul_div_assoc, mul_one]
  exact ap_count (A p hp).pos N _

lemma join_seg {L N : ℕ} (h : L ≤ N) (f : ℕ → ℝ) :
    (∑ d ∈ seg N, f d) = (∑ d ∈ seg L, f d) + ∑ d ∈ Ioc L N, f d := by
  have he : seg N = seg L ∪ Ioc L N := by ext d; simp; omega
  rw [he, sum_union]
  rw [disjoint_left]
  intro d hd hd'
  simp at hd hd'; omega

lemma row_high {P : Finset ℕ} {c : ℕ → ℕ} {H : ℕ} (A : APData P c H)
    {M N : ℕ} (h : M ≤ N) (d : ℕ) :
    (∑ r ∈ Ioc M N, (hits P c (d*r) - dens P)) ≤ 4 * P.card := by
  have he (r : ℕ) : hits P c (d*r) - dens P ≤ row P c d r := by
    rw [mul_comm]; exact hits_le A _ _
  refine (sum_le_sum fun r _ ↦ he r).trans ?_
  have h₁ := (abs_le.mp (row_sum P c A.prime d N)).2
  have h₂ := (abs_le.mp (row_sum P c A.prime d M)).1
  rw [join_seg h] at h₁
  linarith

lemma point_bound {P : Finset ℕ} {c : ℕ → ℕ} {H L M U d : ℕ} {B : ℝ}
    (A : APData P c H) (hLM : L ≤ M) (hd : 0 < d) (hM : 0 < M)
    (hB : 0 ≤ B) (hb : ∀ r : ℕ, 0 < r → d*r ≤ U → hits P c (d*r) ≤ B) :
    (∑ r ∈ seg (U/d), hits P c (d*r)) ≤
      U / (d : ℝ) * dens P + L * B + excess P c U L M d +
        if d ≤ U/M then 4 * (P.card:ℝ) else 0 := by
  let f : ℕ → ℝ := fun r ↦ if d*r ≤ U then hits P c (d*r) - dens P else 0
  let K := max M (U/d)
  have hh : seg (U/d) = (seg K).filter (fun r ↦ d*r ≤ U) := by
    ext r
    rw [mem_filter, in_seg, in_seg, mul_comm d, ← Nat.le_div_iff_mul_le hd]
    unfold K; omega
  have ht : (∑ r ∈ seg (U/d), hits P c (d*r)) - ((U/d:ℕ):ℝ) * dens P =
      ∑ r ∈ seg K, f r := by
    rw [← sum_units, ← sum_sub_distrib, hh, sum_filter]
  rw [join_seg (show M ≤ K from le_max_left ..), join_seg hLM] at ht
  have low : ∑ r ∈ seg L, f r ≤ L * B := by
    rw [← sum_units]
    apply sum_le_sum
    intro r hr
    unfold f
    split
    · exact (sub_le_self _ (dens_nonneg P)).trans (hb _ (in_seg.mp hr).1 (by assumption))
    · exact hB
  have mid : (∑ r ∈ Ioc L M, f r) ≤ excess P c U L M d := by
    apply sum_le_sum
    intro r _
    unfold f block
    split
    · exact hits_le A d r
    · exact le_rfl
  have high : (∑ r ∈ Ioc M K, f r) ≤
      if d ≤ U/M then 4 * (P.card:ℝ) else 0 := by
    by_cases hr : M ≤ U/d
    · have hx : d ≤ U/M := by
        rw [Nat.le_div_iff_mul_le hM, mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hr
      rw [if_pos hx, show K = U/d from max_eq_right hr]
      refine le_trans (b := ∑ r ∈ Ioc M (U/d), (hits P c (d*r) - dens P)) ?_ (row_high A hr d)
      apply sum_le_sum
      intro r hrs
      have hh := (Nat.le_div_iff_mul_le hd).mp (mem_Ioc.mp hrs).2
      rw [show f r = _ from if_pos (show d*r ≤ U by rwa [mul_comm])]
    · rw [show K = M from max_eq_left (by omega), Ioc_self, sum_empty]
      split <;> positivity
  have h₁ : ((U/d:ℕ):ℝ) ≤ U / (d:ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self U d
  linarith [mul_le_mul_of_nonneg_right h₁ (dens_nonneg P)]

lemma long_sum {W : ℕ → ℝ} {U M : ℕ} (hw : Controlled W U) (hM : 0 < M)
    (P : Finset ℕ) :
    (∑ d ∈ seg U, W d * (if d ≤ U/M then 4 * (P.card:ℝ) else 0)) ≤
    28 * ((U:ℝ) / M) * P.card := by
  have h : (seg U).filter (fun d ↦ d ≤ U/M) = seg (U/M) := by
    ext d; simp; have := Nat.div_le_self U M; omega
  simp only [mul_ite, mul_zero, ← sum_filter, h, ← sum_mul]
  have h₁ : ((U/M:ℕ):ℝ) ≤ (U:ℝ) / M := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self U M
  have h₂ := (controlled_le (hw.mono (Nat.div_le_self U M))).trans
    (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 4*(P.card:ℝ))).trans ?_
  exact le_of_eq (by ring)

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open ArithmeticFunction hiding log

/- Testing the progression estimate against bounded divisor coefficients -/
lemma controlled_zero {W : ℕ → ℝ} {U : ℕ} (h : Controlled W U) (hU : 1 ≤ U) :
    W 1 = 0 := by
  have h1 := h 1 (by simp [hU])
  rw [vonMangoldt_apply_one] at h1
  exact le_antisymm h1.2 h1.1

lemma mean_sq {W : ℕ → ℝ} {U : ℕ} (h : Controlled W U) :
    (∑ d ∈ seg U, W d ^ 2 / d) ≤ (log U + 8)^2 := by
  have hU := log_natCast_nonneg U
  refine le_trans (b := log U * mean mg U) ?_ ?_
  · unfold mean
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have h₁ := (h d hd).1
    have h₂ := (h d hd).2
    have h₃ := (in_seg.mp hd).1
    have h₄ : W d ≤ log U := h₂.trans (vonMangoldt_le_log.trans
      (log_le_log (by positivity) (by exact_mod_cast (in_seg.mp hd).2)))
    rw [← mul_div_assoc, sq]
    exact div_le_div_of_nonneg_right (mul_le_mul h₄ h₂ h₁ hU) (by positivity)
  · have hm := (abs_le.mp (mean_log U)).2
    nlinarith [mul_le_mul_of_nonneg_left (show mean mg U ≤ log U + 8 by linarith) hU]

lemma cs_sum {W : ℕ → ℝ} {U : ℕ} {e : ℝ} (h : Controlled W U)
    (he : 0 ≤ e) (g : ℕ → ℝ) (hg : (∑ d ∈ seg U, (d:ℝ) * (g d)^2) ≤ (e * U)^2) :
    ∑ d ∈ seg U, W d * g d ≤ (log U + 8) * (e * U) := by
  have hU := log_natCast_nonneg U
  have t := sum_mul_sq_le_sq_mul_sq (seg U) (fun d ↦ W d / √(d:ℝ))
    (fun d ↦ √(d:ℝ) * g d)
  have hs : (∑ d ∈ seg U, W d / √(d:ℝ) * (√(d:ℝ) * g d)) = ∑ d ∈ seg U, W d * g d := by
    apply sum_congr rfl
    intro d hd
    have hd' := (in_seg.mp hd).1
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  rw [hs] at t
  simp only [div_pow, mul_pow, sq_sqrt (Nat.cast_nonneg _)] at t
  have hq := t.trans (mul_le_mul (mean_sq h) hg (by positivity) (by positivity))
  rw [← mul_pow] at hq
  exact le_of_sq_le_sq hq (by positivity)

lemma sieved_sum {P : Finset ℕ} {c : ℕ → ℕ} {H L M U : ℕ} {B e : ℝ}
    {W : ℕ → ℝ} (A : APData P c H) (hw : Controlled W U) (hLM : L ≤ M)
    (hM : 0 < M) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hb : ∀ n : ℕ, 1 < n → n ≤ U → hits P c n ≤ B)
    (hvar : (∑ d ∈ seg U, (d:ℝ) * excess P c U L M d ^ 2) ≤ (e * U)^2) :
    (∑ n ∈ seg U, total W n * hits P c n) ≤
      (U:ℝ) * mean W U * dens P + 7 * U * (L * B) +
        (log U + 8) * (e * U) + 28 * ((U:ℝ) / M) * P.card := by
  rw [switch_div]
  have key (d : ℕ) (hd : d ∈ seg U) :
      W d * ∑ r ∈ seg (U/d), hits P c (d*r) ≤
        U * (W d / d) * dens P + W d * (L * B) + W d * excess P c U L M d +
          W d * (if d ≤ U/M then 4 * (P.card:ℝ) else 0) := by
    have hd' := (in_seg.mp hd).1
    by_cases h : d = 1
    · subst d
      simp [controlled_zero hw (in_seg.mp hd).2]
    have h₁ (r : ℕ) (hr : 0 < r) (hn : d*r ≤ U) : hits P c (d*r) ≤ B :=
      hb _ (lt_of_lt_of_le (by omega : 1 < d) (Nat.le_mul_of_pos_right d hr)) hn
    refine (mul_le_mul_of_nonneg_left (point_bound A hLM hd' hM hB h₁) (hw d hd).1).trans ?_
    exact le_of_eq (by ring)
  refine (sum_le_sum key).trans ?_
  simp only [sum_add_distrib]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) (cs_sum hw he _ hvar)) (long_sum hw hM P)
  · rw [← sum_mul, ← mul_sum, mean]
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (controlled_le hw) (by positivity)

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open ArithmeticFunction hiding log

/- Choice of the three cutoffs -/
structure Scale (X H : ℕ) (K : ℝ) (L : ℕ) (e : ℝ) : Prop where
  hx : 2 ≤ X
  hh : 2 ≤ H
  hk : 1 ≤ K
  he : 0 < e
  hl : 1 ≤ L
  hlx : L ≤ X
  hlog : log X ≤ K * log H
  hbig : 8 ≤ log X
  tiny : (24 + 12 * K) / L ≤ e^2
  large : (1 / (H:ℝ)) * (2 * log X) ≤ 1 / (L:ℝ)
  huge : 1000 * K * ((L:ℝ) + 1) ≤ e * log X

structure Window (X U : ℕ) : Prop where
  left : X^6 ≤ U
  right : U ≤ X^12

structure Family (P : Finset ℕ) (H X : ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime
  lo : ∀ p ∈ P, H ≤ p
  hi : ∀ p ∈ P, p ≤ X

variable {P : Finset ℕ} {X H L U : ℕ} {K e : ℝ}

lemma Family.sub (A : Family P H X) {Q : Finset ℕ} (h : Q ⊆ P) :
    Family Q H X :=
  ⟨fun p hp ↦ A.prime p (h hp), fun p hp ↦ A.lo p (h hp), fun p hp ↦ A.hi p (h hp)⟩

lemma Family.in_seg' (A : Family P H X) : P ⊆ seg X :=
  fun p hp ↦ in_seg.mpr ⟨(A.prime p hp).pos, A.hi p hp⟩

lemma Family.size (A : Family P H X) : P.card ≤ X := by
  simpa using card_le_card A.in_seg'

lemma Family.mass (A : Family P H X) : log H * dens P ≤ log X + 8 := by
  have h : log H * dens P ≤ mean mg X := by
    unfold dens mean
    rw [mul_sum]
    refine le_trans (b := ∑ p ∈ P, mg p / p) ?_
      (sum_le_sum_of_subset_of_nonneg A.in_seg' (fun d _ _ ↦
        div_nonneg vonMangoldt_nonneg (by positivity)))
    apply sum_le_sum
    intro p hp
    have h₁ : log H ≤ log p := by
      by_cases hH : H = 0
      · rw [hH, Nat.cast_zero, log_zero]
        exact log_natCast_nonneg _
      exact log_le_log (by positivity) (by exact_mod_cast A.lo p hp)
    rw [← mul_div_assoc, mul_one, mg, vonMangoldt_apply_prime (A.prime p hp)]
    exact div_le_div_of_nonneg_right h₁ (by positivity)
  linarith [(abs_le.mp (mean_log X)).2]

lemma Scale.mass (S : Scale X H K L e) (A : Family P H X) : dens P ≤ 2 * K := by
  have hH := Real.log_pos (Nat.one_lt_cast.mpr (show 1 < H from S.hh) : (1:ℝ) < H)
  apply le_of_mul_le_mul_left _ hH
  linarith [A.mass, S.hlog, S.hbig]

lemma Window.lg (W : Window X U) : log U ≤ 12 * log X := by
  by_cases hx : X = 0
  · have hu := W.right
    simp [hx] at hu
    simp [hu,hx]
  have hp : 0 < U := lt_of_lt_of_le (by positivity : 0 < X^6) W.left
  have h := log_le_log (Nat.cast_pos.mpr hp : (0:ℝ) < U)
    (Nat.cast_le.mpr W.right : (U:ℝ) ≤ ((X^12:ℕ):ℝ))
  rw [Nat.cast_pow, Real.log_pow] at h
  norm_num at h
  exact h

lemma Window.extends (W : Window X U) : X ≤ U :=
  (Nat.le_self_pow (by decide) X).trans W.left

lemma Scale.expense (S : Scale X H K L e) (A : Family P H X) (W : Window X U)
    {c : ℕ → ℕ} (Ac : APData P c H) :
    (∑ d ∈ seg U, (d:ℝ) * excess P c U L (X^2) d ^ 2) ≤ (e * U)^2 := by
  have hL := S.hl
  have hX := S.hx
  have hH := S.hh
  have hK := S.hk
  have hM : L ≤ X^2 := S.hlx.trans (Nat.le_self_pow (by decide) _)
  refine (variance Ac (by omega) hL hM U).trans ?_
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  have h₁ : (X:ℝ)^2 * (12 * U * P.card ^ 2) ≤ 12 * (U:ℝ)^2 / L := by
    rw [le_div_iff₀ (by positivity)]
    have ht : (X:ℝ)^2 * P.card ^ 2 * L ≤ U := by
      have h₂ : X^2 * P.card ^ 2 * L ≤ X^2 * X^2 * X := by
        have ha := A.size
        have hl := S.hlx
        gcongr
      have he : X^2 * X^2 * X = X^5 := by ring
      rw [he] at h₂
      exact_mod_cast (h₂.trans ((Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 6)).trans W.left))
    nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg U : (0:ℝ) ≤ U)]
  have h₂ : ((U:ℝ)^2 * dens P) * (1 / (H:ℝ) * (2 * log X) + 2 * (1 / (L:ℝ))) ≤
      ((U:ℝ)^2 * (2*K)) * (1 / L + 2 * (1 / (L:ℝ))) := by
    have hd := dens_nonneg P
    have hz := log_natCast_nonneg X
    gcongr
    · exact S.mass A
    · exact S.large
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine (le_of_eq (b := ((24+12*K)/L)*(U:ℝ)^2) (by ring)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right S.tiny (sq_nonneg _)

lemma Scale.sieve (S : Scale X H K L e) (A : Family P H X) (W : Window X U)
    {c : ℕ → ℕ} (Ac : APData P c H) {w : ℕ → ℝ} (hw : Controlled w U)
    (hc : ∀ n, 1 < n → n ≤ U → hits P c n ≤ 13 * K) :
    (∑ n ∈ seg U, total w n * hits P c n) ≤
      (U:ℝ) * mean w U * dens P + 14 * (e * log X) * U := by
  have hx := S.hx
  have hk := S.hk
  have he := S.he
  have hm : L ≤ X^2 := S.hlx.trans (Nat.le_self_pow (by decide) _)
  refine (sieved_sum Ac hw hm (by positivity) (by positivity) he.le hc
    (S.expense A W Ac)).trans ?_
  have h₁ : 28 * ((U:ℝ) / (↑(X^2:ℕ) : ℝ)) * P.card ≤ 28 * U := by
    have hh : (P.card:ℝ) ≤ (↑(X^2:ℕ):ℝ) := by
      exact_mod_cast A.size.trans (Nat.le_self_pow (by decide) X)
    rw [mul_assoc, div_mul_eq_mul_div]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    gcongr
  have h₂ : 91 * K * L + 28 ≤ e * log X := by
    linarith [S.huge, mul_nonneg (show 0 ≤ K by linarith) (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
  have h₃ : log U + 8 ≤ 13 * log X := by linarith [W.lg, S.hbig]
  linarith [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg U : (0:ℝ) ≤ U),
    mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ e * U)]

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open ArithmeticFunction hiding log

/- Translating multiples into the neighboring residue classes -/
def shift (b : Bool) (n : ℕ) := if b then n-1 else n+1
def residue (b : Bool) (p : ℕ) := if b then p-1 else 1

lemma shift_pos (b : Bool) {n : ℕ} (hn : 1 < n) : 0 < shift b n := by
  unfold shift; split <;> omega

lemma shift_le (b : Bool) {n U : ℕ} (hn : n < U) : shift b n ≤ U := by
  unfold shift; split <;> omega

lemma shift_inj {b : Bool} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (h : shift b n = shift b m) : n = m := by
  unfold shift at h; split at h <;> omega

lemma res_mod {p : ℕ} (hp : 0 < p) (b : Bool) {n : ℕ} (hn : 0 < n) :
    n ≡ residue b p [MOD p] ↔ p ∣ shift (!b) n := by
  rw [← Nat.modEq_zero_iff_dvd]
  cases b
  · change n ≡ 1 [MOD p] ↔ n-1 ≡ 0 [MOD p]
    constructor
    · intro h
      exact Nat.ModEq.add_right_cancel' 1 (by rwa [Nat.sub_add_cancel hn, zero_add])
    · intro h
      simpa [Nat.sub_add_cancel hn] using h.add_right 1
  · change n ≡ p-1 [MOD p] ↔ n+1 ≡ 0 [MOD p]
    have h₀ : p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    constructor
    · intro h
      have h' := h.add_right 1
      rw [Nat.sub_add_cancel hp] at h'
      exact h'.trans h₀
    · intro h
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel hp]
      exact h.trans h₀.symm

lemma shift_mod (b : Bool) {n p : ℕ} (hp : 0 < p) (hn : 1 < n) (h : p ∣ n) :
    shift b n ≡ residue b p [MOD p] := by
  rw [res_mod hp b (shift_pos b hn)]
  cases b <;> simp [shift, Nat.sub_add_cancel (le_of_lt hn), h]

lemma res_cop (b : Bool) {p : ℕ} (hp : p.Prime) : ¬ p ∣ residue b p := by
  have ht := hp.two_le
  have ha : 0 < residue b p := by unfold residue; split <;> omega
  have hb : residue b p < p := by unfold residue; split <;> omega
  exact fun hd ↦ (Nat.le_of_dvd ha hd).not_gt hb

variable {X U H L : ℕ} {P : Finset ℕ} {K e : ℝ}

lemma hit_count (A : Family P H X) (b : Bool) {n : ℕ} (hn : 1 < n) :
    log H * hits P (residue b) n ≤ log (shift (!b) n) := by
  let s := P.filter fun p ↦ n ≡ residue b p [MOD p]
  have hs : s ⊆ (shift (!b) n).divisors := by
    intro p hp
    obtain ⟨ha,hc⟩ := mem_filter.mp hp
    exact Nat.mem_divisors.mpr ⟨(res_mod (A.prime p ha).pos b (by omega)).mp hc,
      (shift_pos _ hn).ne'⟩
  have he : hits P (residue b) n = ∑ _ ∈ s, (1 : ℝ) := by
    unfold s hits cng; rw [sum_filter]
  rw [he, mul_sum, ← vonMangoldt_sum (n := shift (!b) n)]
  refine le_trans (b := ∑ p ∈ s, Λ p) ?_
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ vonMangoldt_nonneg))
  apply sum_le_sum
  intro p hp
  have hp' := (mem_filter.mp hp).1
  rw [mul_one, vonMangoldt_apply_prime (A.prime p hp')]
  by_cases h : H = 0
  · rw [h, Nat.cast_zero, log_zero]
    exact log_natCast_nonneg p
  exact log_le_log (by positivity) (by exact_mod_cast A.lo p hp')

lemma Scale.hit_cap (S : Scale X H K L e) (A : Family P H X) (W : Window X U)
    (b : Bool) {n : ℕ} (hn : 1 < n) (hu : n ≤ U) :
    hits P (residue b) n ≤ 13 * K := by
  have ht : log (shift (!b) n) ≤ log (U:ℝ) + 1 := by
    have ha : shift (!b) n ≤ 2 * U := by unfold shift; split <;> omega
    have hb := log_le_log (Nat.cast_pos.mpr (shift_pos (!b) hn) : (0:ℝ) < shift (!b) n)
      (Nat.cast_le.mpr ha)
    have hp : 0 < U := by omega
    rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)] at hb
    linarith [log_two_lt_d9]
  apply le_of_mul_le_mul_left _ (Real.log_pos
    (Nat.one_lt_cast.mpr (show 1 < H from S.hh) : (1:ℝ) < H))
  linarith [hit_count A b hn, S.hlog, S.hbig, W.lg]

lemma ap_segment (F : ℕ → ℝ) (b : Bool) (p U : ℕ) (hp : 2 ≤ p)
    (hf : ∀ n ∈ seg U, 0 ≤ F n) :
    (∑ m ∈ seg (U/p) with p*m < U, F (shift b (p*m))) ≤
    ∑ n ∈ seg U, F n * cng p (residue b p) n := by
  let s := (seg (U/p)).filter (fun m ↦ p*m < U)
  let j := fun m ↦ shift b (p*m)
  have pos (m : ℕ) (hm : m ∈ s) : 1 < p*m :=
    lt_of_lt_of_le hp (Nat.le_mul_of_pos_right _ (in_seg.mp (mem_filter.mp hm).1).1)
  have hs : s.image j ⊆ seg U := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact in_seg.mpr ⟨shift_pos b (pos m hm), shift_le b (mem_filter.mp hm).2⟩
  have inj : Set.InjOn j (s : Set ℕ) := by
    intro m hm k hk h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (shift_inj
      (by have := pos m hm; omega) (by have := pos k hk; omega) h)
  refine le_trans (b := ∑ n ∈ s.image j, F n * cng p (residue b p) n) ?_
    (sum_le_sum_of_subset_of_nonneg hs (fun n hn _ ↦ mul_nonneg (hf n hn) (cng_nonneg ..)))
  rw [sum_image inj]
  apply sum_le_sum
  intro m hm
  have h₁ : j m ≡ residue b p [MOD p] :=
    shift_mod b (by omega) (pos m hm) (dvd_mul_right _ _)
  rw [cng, if_pos h₁, mul_one]

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open ArithmeticFunction hiding log

/- Prime-power coefficients and the cost of noncoprime products -/
def inc (F : ℕ → ℝ) (p : ℕ) := F (p^2) - F p

def CopAdd (F : ℕ → ℝ) : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → F (a*b) = F a + F b

structure LinearPowers (F : ℕ → ℝ) : Prop where
  cop : CopAdd F
  power : ∀ p : ℕ, p.Prime → ∀ k : ℕ, F (p^(k+1)) = F p + k * inc F p

def atom (F : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d.Prime then F d.minFac else inc F d.minFac

def wt (F : ℕ → ℝ) (d : ℕ) : ℝ := if IsPrimePow d then atom F d else 0

lemma LinearPowers.one {F : ℕ → ℝ} (h : LinearPowers F) : F 1 = 0 := by
  have hh := h.cop 1 1 (by decide) (by decide) (by decide)
  rw [one_mul] at hh
  linarith

lemma wt_prime (F : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : wt F p = F p := by
  rw [wt, if_pos hp.prime.isPrimePow,atom,if_pos hp,hp.minFac_eq]

lemma wt_pow (F : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    wt F (p^(k+2)) = inc F p := by
  rw [wt, if_pos ((isPrimePow_pow_iff (by omega : k+2 ≠ 0)).mpr hp.prime.isPrimePow),
    atom,if_neg (Nat.Prime.not_prime_pow (by omega : 2 ≤ k+2)), Nat.pow_minFac (by omega),hp.minFac_eq]

lemma LinearPowers.expand {F : ℕ → ℝ} (h : LinearPowers F) {n : ℕ} (hpos : 0 < n) :
    total (wt F) n = F n := by
  unfold total
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    have h₀ : wt F 1 = 0 := by simp [wt,not_isPrimePow_one]
    cases k with
    | zero => simp [h.one,h₀]
    | succ k =>
      rw [Nat.sum_divisors_prime_pow hp, sum_range_succ', Nat.pow_zero, h₀, add_zero,
        sum_range_succ', zero_add, pow_one, wt_prime F hp, h.power p hp k]
      change (∑ i ∈ range k, wt F (p^(i+2))) + F p = F p + k * inc F p
      simp only [wt_pow F hp,sum_const,card_range,nsmul_eq_mul]
      ring
  | coprime a b ha hb hab ia ib =>
    have aa := ia (by omega)
    have bb := ib (by omega)
    rw [h.cop a b (by omega) (by omega) hab]
    simp only [wt, ← sum_filter] at aa bb ⊢
    rw [Nat.mul_divisors_filter_prime_pow hab, filter_union,
      sum_union (Nat.disjoint_divisors_filter_isPrimePow hab), aa, bb]

lemma LinearPowers.formula {F : ℕ → ℝ} (h : LinearPowers F) {p : ℕ} (hp : p.Prime)
    (k : ℕ) {r : ℕ} (hr : 0 < r) :
    F (p^(k+1)*r) = F (p^(k+1)) + F r + (if p ∣ r then inc F p - F p else 0) := by
  have hp' := hp.pos
  by_cases hd : p ∣ r
  · obtain ⟨i,s,hs,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hr.ne' p hp.ne_one
    have hp₁ : 0 < s := Nat.pos_of_mul_pos_left hr
    have hc := hp.coprime_iff_not_dvd.mpr hs
    rw [if_pos hd]
    cases i with
    | zero => simp [hs] at hd
    | succ i =>
      rw [← mul_assoc, ← pow_add, h.cop _ _ (by positivity) hp₁ (hc.pow_left _),
        h.cop _ _ (by positivity) hp₁ (hc.pow_left _), Nat.add_succ, h.power p hp,
        h.power p hp, h.power p hp]
      push_cast; ring
  · rw [if_neg hd, add_zero, h.cop _ _ (by positivity) hr
      ((hp.coprime_iff_not_dvd.mpr hd).pow_left _)]

def dual (F : ℕ → ℝ) (n : ℕ) := log n - F n

lemma inc_dual (F : ℕ → ℝ) (p : ℕ) : inc (dual F) p = log p - inc F p := by
  unfold inc dual
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  ring

lemma LinearPowers.dualize {F : ℕ → ℝ} (h : LinearPowers F) : LinearPowers (dual F) := by
  constructor
  · intro x y hx hy hc
    unfold dual
    rw [h.cop x y hx hy hc,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    ring
  · intro p hp k
    rw [inc_dual,dual,dual,Nat.cast_pow,Real.log_pow,h.power p hp]
    push_cast; ring

structure Model (F : ℕ → ℝ) (U : ℕ) (D : ℝ) (b : Bool) : Prop where
  add : LinearPowers F
  prime : ∀ p : ℕ, p.Prime → p ≤ U → 0 ≤ F p ∧ F p ≤ log p
  step : ∀ p : ℕ, p.Prime → p ≤ U → 0 ≤ inc F p ∧ inc F p ≤ log p
  cost : 0 ≤ D
  jump : ∀ n : ℕ, 1 < n → n ≤ U → F n ≤ F (shift b n) + D

variable {F : ℕ → ℝ} {U T : ℕ} {D : ℝ} {b : Bool}

lemma Model.mono (A : Model F U D b) (h : T ≤ U) : Model F T D b :=
  ⟨A.add, fun p hp ha ↦ A.prime p hp (ha.trans h),fun p hp ha ↦ A.step p hp (ha.trans h),
    A.cost,fun n hn ha ↦ A.jump n hn (ha.trans h)⟩

lemma Model.ctrl (A : Model F U D b) : Controlled (wt F) U := by
  intro d hd
  obtain ⟨h₁,h₂⟩ := in_seg.mp hd
  rw [wt, vonMangoldt_apply]
  split
  next h =>
    have hh : d ≠ 1 := fun h' ↦ not_isPrimePow_one (h' ▸ h)
    have hp := Nat.minFac_prime hh
    have hb := (Nat.minFac_le h₁).trans h₂
    unfold atom
    split
    · exact A.prime _ hp hb
    · exact A.step _ hp hb
  · exact ⟨le_rfl, le_rfl⟩

lemma Model.bound (A : Model F U D b) {n : ℕ} (hn : n ∈ seg U) :
    0 ≤ F n ∧ F n ≤ log n := by
  rw [← A.add.expand (in_seg.mp hn).1, total, ← vonMangoldt_sum]
  have h (d : ℕ) (hd : d ∈ n.divisors) : d ∈ seg U := by
    have hd' := (Nat.mem_divisors.mp hd).1
    have hp := (in_seg.mp hn).1
    exact in_seg.mpr ⟨Nat.pos_of_dvd_of_pos hd' hp, (Nat.le_of_dvd hp hd').trans (in_seg.mp hn).2⟩
  exact ⟨sum_nonneg fun d hd ↦ (A.ctrl _ (h d hd)).1, sum_le_sum fun d hd ↦ (A.ctrl _ (h d hd)).2⟩

lemma Model.complement {U : ℕ} (A : Model F (U+1) D true) : Model (dual F) U D false := by
  refine ⟨A.add.dualize,?_,?_,A.cost,?_⟩
  · intro p hp hu
    obtain ⟨hl,hh⟩ := A.prime p hp (by omega)
    unfold PrimeSlope897.dual
    constructor <;> linarith
  · intro p hp hu
    rw [inc_dual]
    obtain ⟨hl,hh⟩ := A.step p hp (by omega)
    constructor <;> linarith
  · intro n hn hu
    have hf := A.jump (n+1) (by omega) (by omega)
    simp only [shift, if_true, Nat.add_sub_cancel] at hf
    have h₁ : log (n:ℝ) ≤ log ((n+1:ℕ):ℝ) := log_le_log (by positivity) (by simp)
    change log n - F n ≤ log ((n+1:ℕ):ℝ) - F (n+1) + D
    linarith

def overlap (p r : ℕ) : ℝ := if p ∣ r then log p else 0

lemma overlap_nonneg (p r : ℕ) : 0 ≤ overlap p r := by
  unfold overlap; split <;> simp [log_natCast_nonneg]

lemma overlap_sum {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ r ∈ seg N, overlap p r ≤ N := by
  have hp' := hp.pos
  unfold overlap
  rw [map_multiples (fun _ ↦ log p) N hp', sum_units]
  have hh : log p ≤ p := (log_le_sub_one_of_pos (by positivity :
    (0:ℝ) < p)).trans (sub_le_self _ zero_le_one)
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (by exact_mod_cast Nat.div_mul_le_self N p)

lemma Model.approx (A : Model F U D b) {p u r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hu : u ≤ U) (he : ∃ k : ℕ, u = p^(k+1)) :
    |F (u*r) - (F u + F r)| ≤ overlap p r := by
  obtain ⟨k,rfl⟩ := he
  have hpu := (Nat.le_self_pow (Nat.succ_ne_zero k) p).trans hu
  rw [A.add.formula hp k hr, add_sub_cancel_left,overlap]
  split
  · obtain ⟨h₁,h₂⟩ := A.prime p hp hpu
    obtain ⟨h₃,h₄⟩ := A.step p hp hpu
    rw [abs_le]; constructor <;> linarith
  · simp

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open ArithmeticFunction hiding log

/- A mean-value comparison for each prime and both directions -/
def gap (F : ℕ → ℝ) (U p : ℕ) : ℝ := F p + mean (wt F) (U/p) - mean (wt F) U

variable {F : ℕ → ℝ} {U p : ℕ} {D : ℝ} {b : Bool}

lemma Model.shift_sum (A : Model F U D b) (hp : p.Prime) (hpu : p ≤ U) :
    (∑ m ∈ seg (U/p), F (p*m)) ≤
      (∑ n ∈ seg U, F n * cng p (residue b p) n) + (U:ℝ) / p * D + log U := by
  have h₁ (m : ℕ) (hm : m ∈ seg (U/p)) : F (p*m) ≤
      (if p*m < U then F (shift b (p*m)) else 0) + D +
      if m = U/p then log U else 0 := by
    obtain ⟨ha,hb⟩ := in_seg.mp hm
    have ht : 1 < p*m := lt_of_lt_of_le hp.one_lt (Nat.le_mul_of_pos_right p ha)
    have hu : p*m ≤ U := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hb
    split
    · exact (A.jump _ ht hu).trans (le_add_of_nonneg_right (by split <;> simp [log_natCast_nonneg]))
    · have he : p*m = U := by omega
      have h₂ : U/p = m := by rw [← he, Nat.mul_div_cancel_left _ hp.pos]
      have hv := (A.bound (in_seg.mpr ⟨hp.pos.trans_le hpu, le_rfl⟩)).2
      rw [if_pos h₂.symm, he]
      linarith [A.cost]
  refine (sum_le_sum h₁).trans ?_
  have ht : U/p ∈ seg (U/p) := in_seg.mpr ⟨Nat.div_pos hpu hp.pos, le_rfl⟩
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, sum_units, sum_ite_eq', if_pos ht]
  have h₂ : ((U/p:ℕ):ℝ) ≤ (U:ℝ) / p := by
    rw [le_div_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)]
    exact_mod_cast Nat.div_mul_le_self U p
  exact add_le_add (add_le_add (ap_segment F b p U hp.two_le
    (fun _ hn ↦ (A.bound hn).1)) (mul_le_mul_of_nonneg_right h₂ A.cost)) le_rfl

lemma Model.mean_range (A : Model F U D b) :
    0 ≤ mean (wt F) U ∧ mean (wt F) U ≤ log U + 8 := by
  refine ⟨sum_nonneg fun d hd ↦ div_nonneg (A.ctrl d hd).1 (by positivity), ?_⟩
  have h : mean (wt F) U ≤ mean mg U :=
    sum_le_sum fun d hd ↦ div_le_div_of_nonneg_right (A.ctrl d hd).2 (by positivity)
  linarith [(abs_le.mp (mean_log U)).2]

lemma Model.multiple_sum (A : Model F U D b) (hp : p.Prime) (hpu : p ≤ U) :
    U * ((F p + mean (wt F) (U/p)) / p) ≤
      (∑ m ∈ seg (U/p), F (p*m)) + (U:ℝ) / p * 8 + 2 * log U + 8 := by
  have hpf := A.prime p hp hpu
  have hm := A.mono (Nat.div_le_self U p)
  have he : ((U/p:ℕ):ℝ) * F p + (∑ m ∈ seg (U/p), total (wt F) m) ≤
      (∑ m ∈ seg (U/p), F (p*m)) + ((U/p:ℕ):ℝ) := by
    refine le_trans (b := (∑ m ∈ seg (U/p), F (p*m)) + ∑ m ∈ seg (U/p), overlap p m)
      ?_ (add_le_add le_rfl (overlap_sum hp _))
    rw [← sum_units, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro m h
    rw [A.add.expand (in_seg.mp h).1]
    have hh := (abs_le.mp (A.approx hp (in_seg.mp h).1 hpu ⟨0,by simp⟩)).1
    linarith
  have ha := (abs_le.mp (mean_approx hm.ctrl)).1
  have h₁ : ((U/p:ℕ):ℝ) ≤ (U:ℝ) / p := by
    rw [le_div_iff₀ (by exact_mod_cast hp.pos : (0:ℝ) < p)]
    exact_mod_cast Nat.div_mul_le_self U p
  have h₂ := (abs_le.mp (floor_multiple (N:=U) hp.pos)).1
  have hp' := hp.pos
  have h₃ : log p ≤ log U := log_le_log (by positivity) (by exact_mod_cast hpu)
  have ht := Nat.div_pos hpu hp.pos
  have h₄ : log (↑(U/p:ℕ):ℝ) ≤ log U := log_le_log (by positivity)
    (by exact_mod_cast Nat.div_le_self U p)
  have hh := hm.mean_range
  have h₅ : (U:ℝ) / p * (F p + mean (wt F) (U/p)) ≤
      (((U/p:ℕ):ℝ) + 1) * (F p + mean (wt F) (U/p)) :=
    mul_le_mul_of_nonneg_right (by linarith) (add_nonneg hpf.1 hh.1)
  rw [show U * ((F p + mean (wt F) (U/p)) / p) =
    (U:ℝ) / p * (F p + mean (wt F) (U/p)) by ring]
  linarith [hpf.2,hh.2]

lemma Model.compare (A : Model F U D b) (hp : p.Prime) (hpu : p ≤ U) :
    U * (gap F U p / p) ≤
      (∑ n ∈ seg U, F n * cng p (residue b p) n) +
        (U * (D + 8 - mean (wt F) U)) * (1 / p) + (3 * log U + 8) := by
  have hm := A.multiple_sum hp hpu
  have hs := A.shift_sum hp hpu
  unfold gap
  simp only [div_eq_mul_inv] at hm hs ⊢
  linarith

lemma dual_mean (F : ℕ → ℝ) (U : ℕ) :
    mean (wt (dual F)) U = mean mg U - mean (wt F) U := by
  unfold mean
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  rw [← sub_div]
  unfold wt mg
  rw [vonMangoldt_apply]
  split
  · unfold atom
    split
    · rfl
    · rw [inc_dual]
  · ring

lemma dual_gap (F : ℕ → ℝ) (hp : p.Prime) (hpu : p ≤ U) :
    -(gap F U p) ≤ gap (dual F) U p + 17 := by
  have hpos := Nat.div_pos hpu hp.pos
  have hp' := hp.pos
  have h₀ : U ≤ 2 * (U/p) * p := by
    have ht := Nat.lt_mul_div_succ U hp.pos
    have hh : U / p + 1 ≤ 2 * (U/p) := by omega
    rw [mul_comm _ p]
    exact ht.le.trans (Nat.mul_le_mul_left p hh)
  have hu := hp'.trans_le hpu
  have hh := log_le_log (Nat.cast_pos.mpr hu : (0:ℝ) < U) (Nat.cast_le.mpr h₀)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at hh
  unfold gap
  rw [dual_mean, dual_mean, dual]
  linarith [(abs_le.mp (mean_log U)).2, (abs_le.mp (mean_log (U/p))).1, log_two_lt_d9]

variable {X H L U : ℕ} {K e D : ℝ} {P : Finset ℕ} {F : ℕ → ℝ} {b : Bool}

lemma Scale.allow (S : Scale X H K L e) : 1000 * K ≤ e * log X := by
  have hK := S.hk
  linarith [S.huge, mul_nonneg (by linarith : 0 ≤ K) (Nat.cast_nonneg L : (0:ℝ) ≤ L)]

lemma Scale.last (S : Scale X H K L e) (W : Window X U) (A : Family P H X) :
    (P.card:ℝ) * (3 * log U + 8) ≤ U := by
  have hx := S.hx
  have hxl : log X ≤ X := (Real.log_le_sub_one_of_pos (by positivity :
    (0:ℝ) < X)).trans (sub_le_self _ zero_le_one)
  have hx₁ : (P.card:ℝ) ≤ X := by exact_mod_cast A.size
  have hx₂ : 3 * log U + 8 ≤ 37 * X := by linarith [W.lg, S.hbig]
  have hx₃ : 3 ≤ X := by exact_mod_cast (by linarith [S.hbig] : (3:ℝ) ≤ X)
  refine (mul_le_mul hx₁ hx₂ (by have := log_natCast_nonneg U; positivity) (by positivity)).trans ?_
  have h : (X:ℝ)^6 ≤ U := by exact_mod_cast W.left
  have ht : (3:ℝ)^4 ≤ (X:ℝ)^4 := by gcongr; exact_mod_cast hx₃
  nlinarith [mul_le_mul_of_nonneg_right (show (37:ℝ) ≤ X^4 by linarith) (sq_nonneg (X:ℝ))]

lemma Scale.gap_sum (S : Scale X H K L e) (W : Window X U)
    (A : Family P H X) (T : Model F U D b) (hD : 2 * K * D ≤ e * log X) :
    (∑ p ∈ P, gap F U p / p) ≤ 17 * (e * log X) := by
  have hu : 0 < U := lt_of_lt_of_le (by have := S.hx; omega : 0 < X) W.extends
  have hc : APData P (residue b) H := ⟨A.lo,A.prime,fun p hp ↦ res_cop b (A.prime p hp)⟩
  have hs := S.sieve A W hc T.ctrl (fun _ hn hu ↦ S.hit_cap A W b hn hu)
  have hsum := sum_le_sum (s := P) fun p hp ↦ T.compare (A.prime p hp) ((A.hi p hp).trans W.extends)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_comm, ← mul_sum, sum_const,
    nsmul_eq_mul] at hsum
  have he : (∑ n ∈ seg U, ∑ p ∈ P, F n * cng p (residue b p) n) =
      ∑ n ∈ seg U, total (wt F) n * hits P (residue b) n := by
    apply sum_congr rfl
    intro n hn
    rw [T.add.expand (in_seg.mp hn).1, hits, mul_sum]
  rw [he, ← dens] at hsum
  have hd : (D + 8) * dens P ≤ 2 * (e * log X) := by
    have hd₁ := mul_le_mul_of_nonneg_left (S.mass A) T.cost
    linarith [S.mass A, S.allow, S.hk]
  have h1 : 1 ≤ e * log X := by linarith [S.hk, S.allow]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < U)
  linarith [S.last W A, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg U : (0:ℝ) ≤ U),
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg U : (0:ℝ) ≤ U)]

lemma Scale.gap_abs (S : Scale X H K L e) (W : Window X U)
    (A : Family P H X) (T : Model F (U+1) D true) (hD : 2 * K * D ≤ e * log X) :
    (∑ p ∈ P, |gap F U p| / p) ≤ 35 * (e * log X) := by
  let s := P.filter fun p ↦ 0 ≤ gap F U p
  let t := P.filter fun p ↦ ¬ 0 ≤ gap F U p
  have As : Family s H X := A.sub (filter_subset ..)
  have At : Family t H X := A.sub (filter_subset ..)
  have hs := S.gap_sum W As (T.mono (Nat.le_succ U)) hD
  have ht := S.gap_sum W At T.complement hD
  rw [← sum_filter_add_sum_filter_not P (fun p ↦ 0 ≤ gap F U p)]
  have h₁ : (∑ p ∈ s, |gap F U p| / p) = ∑ p ∈ s, gap F U p / p :=
    sum_congr rfl fun p hp ↦ by rw [abs_of_nonneg (mem_filter.mp hp).2]
  rw [h₁]
  have h₂ : (∑ p ∈ t, |gap F U p| / p) ≤ (∑ p ∈ t, gap (dual F) U p / p) + 17 * dens t := by
    unfold dens
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    rw [abs_of_neg (lt_of_not_ge (mem_filter.mp hp).2), ← mul_div_assoc, mul_one, ← add_div]
    exact div_le_div_of_nonneg_right (dual_gap F (At.prime p hp)
      ((At.hi p hp).trans W.extends)) (by positivity)
  change (∑ p ∈ s, gap F U p / p) + (∑ p ∈ t, |gap F U p| / p) ≤ _
  linarith [S.mass At,S.allow,S.hk]

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open ArithmeticFunction hiding log

/- The bounded contribution of higher prime powers -/
def reserve : ℝ := 4 * ∑' p : ℕ, 1 / (p : ℝ)^(3/2:ℝ)

lemma reserve_nonneg : 0 ≤ reserve := by unfold reserve; positivity

lemma geometric_head {p : ℕ} (hp : 2 ≤ p) (U : ℕ) :
    ∑ i ∈ range U, (1 / (p:ℝ))^i ≤ 2 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hh : 1 / (p:ℝ) ≤ 1/2 := by gcongr
  have h := geom_sum_mul (1 / (p:ℝ)) U
  have hs : 0 ≤ ∑ i ∈ range U, (1 / (p:ℝ)) ^ i := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hh hs, pow_nonneg
    (show 0 ≤ 1 / (p:ℝ) by positivity) U]

lemma prime_tail {p : ℕ} (hp : p.Prime) (U : ℕ) :
    (∑ i ∈ range U, mg (p^(i+2)) / (↑(p^(i+2):ℕ):ℝ)) ≤ 4 * (1 / (p:ℝ)^(3/2:ℝ)) := by
  have hpos := hp.pos
  have he (i : ℕ) : mg (p^(i+2)) / (↑(p^(i+2):ℕ):ℝ) =
      (log p / (p:ℝ)^2) * (1 / (p:ℝ))^i := by
    rw [mg, vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime hp,
      Nat.cast_pow, pow_add]
    ring
  simp_rw [he]
  rw [← mul_sum]
  have h₁ := log_natCast_nonneg p
  refine (mul_le_mul_of_nonneg_left (geometric_head hp.two_le U) (by positivity :
    0 ≤ log p / (p:ℝ)^2)).trans ?_
  have h₂ := Real.log_le_rpow_div (Nat.cast_nonneg p : (0:ℝ) ≤ p)
    (show (0:ℝ) < 1/2 by norm_num)
  have h₃ : (p:ℝ)^2 = (p:ℝ)^(1/2:ℝ) * (p:ℝ)^(3/2:ℝ) := by
    rw [← Real.rpow_add (by positivity)]
    norm_num
  rw [h₃]
  field_simp
  linarith

lemma composite_mass (U : ℕ) :
    (∑ d ∈ seg U with ¬ d.Prime, mg d / d) ≤ reserve := by
  let A := (seg U).filter Nat.Prime
  let s := ((seg U).filter (fun d ↦ ¬ d.Prime)).filter IsPrimePow
  let T := A ×ˢ range U
  let f := fun x : ℕ × ℕ ↦ x.1 ^ (x.2 + 2)
  have he : (∑ d ∈ seg U with ¬ d.Prime, mg d / d) = ∑ d ∈ s, mg d / d := by
    unfold s
    rw [sum_filter IsPrimePow]
    apply sum_congr rfl
    intro d _
    by_cases hd : IsPrimePow d
    · rw [if_pos hd]
    · rw [if_neg hd, mg, vonMangoldt_eq_zero_iff.mpr hd, zero_div]
  have hin : s ⊆ T.image f := by
    intro d hd
    obtain ⟨hs,hpp⟩ := mem_filter.mp hd
    obtain ⟨hd,hno⟩ := mem_filter.mp hs
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff d).mp hpp
    have ht := (in_seg.mp hd).2
    have h₂ : 2 ≤ k := by
      by_contra! h
      have : k = 1 := by omega
      simp [this,hp] at hno
    have hkU := (Nat.lt_pow_self (n:=k) hp.one_lt).trans_le ht
    have hpU := (Nat.le_self_pow hk.ne' p).trans ht
    refine mem_image.mpr ⟨(p,k-2),mem_product.mpr ⟨mem_filter.mpr
      ⟨in_seg.mpr ⟨hp.pos,hpU⟩, hp⟩, mem_range.mpr (by omega)⟩,?_⟩
    change p^(k-2+2) = p^k
    rw [Nat.sub_add_cancel h₂]
  have hi : Set.InjOn f (T : Set (ℕ × ℕ)) := by
    rintro ⟨p,i⟩ hx ⟨q,j⟩ hy h
    have hp : p.Prime := (mem_filter.mp (mem_product.mp hx).1).2
    have hq : q.Prime := (mem_filter.mp (mem_product.mp hy).1).2
    change p^(i+2) = q^(j+2) at h
    have hh := congrArg Nat.minFac h
    rw [Nat.pow_minFac (by omega : i+2 ≠ 0), Nat.pow_minFac (by omega : j+2 ≠ 0),
      hp.minFac_eq, hq.minFac_eq] at hh
    subst q
    have he' := (Nat.pow_right_inj hp.one_lt).mp h
    congr 1
    omega
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hin (fun d _ _ ↦
    div_nonneg (vonMangoldt_nonneg (n:=d)) (Nat.cast_nonneg d : (0:ℝ) ≤ d))).trans ?_
  rw [sum_image hi, show T = A ×ˢ range U from rfl, sum_product]
  refine (sum_le_sum (s:=A) fun p hp ↦ prime_tail (mem_filter.mp hp).2 U).trans ?_
  rw [← mul_sum, reserve]
  exact mul_le_mul_of_nonneg_left (Summable.sum_le_tsum A (fun _ _ ↦ by positivity)
    (Real.summable_one_div_nat_rpow.mpr (show (1:ℝ) < 3/2 by norm_num))) (by norm_num)

def band (A B : ℕ) := (Ioc A B).filter Nat.Prime

lemma in_band {p A B : ℕ} : p ∈ band A B ↔ A < p ∧ p ≤ B ∧ p.Prime := by
  simp [band, and_assoc]

lemma prime_mass (U : ℕ) :
    log U - 8 - reserve ≤ ∑ p ∈ band 0 U, log p / p := by
  have hh := (abs_le.mp (mean_log U)).1
  rw [mean, ← sum_filter_add_sum_filter_not (seg U) Nat.Prime] at hh
  have he : (∑ d ∈ seg U with d.Prime, mg d / d) =
      ∑ p ∈ band 0 U, log p / p := by
    have hs : (seg U).filter Nat.Prime = band 0 U := by
      ext p; rw [mem_filter, in_seg, in_band, and_assoc]; rfl
    rw [hs]
    exact sum_congr rfl fun p hp ↦ by rw [mg, vonMangoldt_apply_prime (in_band.mp hp).2.2]
  rw [he] at hh
  linarith [composite_mass U]

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open ArithmeticFunction hiding log

/- Geometric levels and prime mass in a short logarithmic interval -/
lemma band_family {a x h : ℕ} (ha : h ≤ a) : Family (band a x) h x :=
  ⟨fun _ hp ↦ (in_band.mp hp).2.2,
    fun _ hp ↦ ha.trans (in_band.mp hp).1.le, fun _ hp ↦ (in_band.mp hp).2.1⟩

lemma band_union {a b : ℕ} (h : a ≤ b) (f : ℕ → ℝ) :
    (∑ n ∈ band 0 b, f n) = (∑ n ∈ band 0 a, f n) + ∑ n ∈ band a b, f n := by
  have he : band 0 b = band 0 a ∪ band a b := by
    ext n
    simp only [mem_union, in_band]
    by_cases hn : n.Prime <;> simp [hn]; omega
  rw [he, sum_union]
  apply disjoint_left.mpr
  intro p hp hp'
  exact (in_band.mp hp').1.not_ge (in_band.mp hp).2.1

lemma prime_mass_upper (n : ℕ) :
    (∑ p ∈ band 0 n, log p / p) ≤ log n + 8 := by
  have hh := (abs_le.mp (mean_log n)).2
  refine le_trans (b := mean mg n) ?_ (by linarith)
  have A := band_family (a:=0) (x:=n) le_rfl
  refine le_trans (b := ∑ p ∈ band 0 n, mg p / p) ?_
    (sum_le_sum_of_subset_of_nonneg A.in_seg' (fun d _ _ ↦
      div_nonneg vonMangoldt_nonneg (by positivity)))
  exact le_of_eq (sum_congr rfl fun p hp ↦ by rw [mg,vonMangoldt_apply_prime (A.prime p hp)])

lemma log_nat_pow (x n : ℕ) : log (↑(x^n:ℕ):ℝ) = n * log x := by
  rw [Nat.cast_pow, log_pow]

structure Grid (X t b : ℕ) : Prop where
  large : 2 * (reserve + 100) ≤ log t
  base : 2 ≤ t
  wide : 2 ≤ b
  size : X = t^(b*b)

def level (X t b j : ℕ) : ℕ := X^6 * (t^b)^j

variable {X t b L : ℕ} {e D : ℝ} {F : ℕ → ℝ}

lemma Grid.xpos (G : Grid X t b) : 0 < X := by
  have h := G.base
  rw [G.size]
  positivity

lemma Grid.logx (G : Grid X t b) : log X = (b:ℝ)^2 * log t := by
  rw [G.size, log_nat_pow, Nat.cast_mul, sq]

lemma Grid.lt' (G : Grid X t b) : 100 ≤ log t := by linarith [G.large,reserve_nonneg]

lemma Grid.last (G : Grid X t b) : level X t b b = X^7 := by
  rw [level, ← pow_mul, ← G.size]
  ring

lemma Grid.win (G : Grid X t b) {j : ℕ} (hj : j ≤ b) :
    Window X (level X t b j) := by
  have hx := G.xpos
  have ht := G.base
  have htb : 0 < t^b := by positivity
  refine ⟨Nat.le_mul_of_pos_right _ (pow_pos htb _), ?_⟩
  refine le_trans (b := level X t b b) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right htb hj)) ?_
  rw [G.last]
  exact Nat.pow_le_pow_right hx (by decide)

lemma Grid.top (G : Grid X t b) : Window X (X^7) := by
  rw [← G.last]
  exact G.win le_rfl

lemma step_level (X t b j : ℕ) : level X t b (j+1) = level X t b j * t^b := by
  rw [level, level, pow_succ (t^b), mul_assoc]

lemma Grid.aux_family (G : Grid X t b) : Family (band (t^b) (t^(b+1))) t X := by
  have ht := G.base
  have hb := G.wide
  have A := band_family (x:=t^(b+1)) (Nat.le_self_pow (by omega : b ≠ 0) t)
  refine ⟨A.prime,A.lo,fun p hp ↦ (A.hi p hp).trans ?_⟩
  rw [G.size]
  exact Nat.pow_le_pow_right (by omega) (by nlinarith)

lemma Grid.mass (G : Grid X t b) :
    1 ≤ 4 * (b:ℝ) * dens (band (t^b) (t^(b+1))) := by
  have ht := G.base
  have hb := G.wide
  have h : t^b ≤ t^(b+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₁ := prime_mass (t^(b+1))
  rw [band_union h, log_nat_pow, Nat.cast_add, Nat.cast_one] at h₁
  have h₂ := prime_mass_upper (t^b)
  rw [log_nat_pow] at h₂
  have h₃ : (∑ p ∈ band (t^b) (t^(b+1)), log p / p) ≤
      (2 * b * log t) * dens (band (t^b) (t^(b+1))) := by
    rw [dens, mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨-, hpu, hpr⟩ := in_band.mp hp
    rw [← mul_div_assoc, mul_one]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hl := log_le_log (Nat.cast_pos.mpr hpr.pos : (0:ℝ) < p) (Nat.cast_le.mpr hpu)
    rw [log_nat_pow, Nat.cast_add, Nat.cast_one] at hl
    have hh : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    nlinarith [mul_le_mul_of_nonneg_right hh (log_natCast_nonneg t)]
  apply le_of_mul_le_mul_left _ (by linarith [G.lt'] : 0 < log t)
  linarith [G.large]

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open ArithmeticFunction hiding log

/- A common prime at all levels -/
structure Regime (F : ℕ → ℝ) (X t b L : ℕ) (e D : ℝ) : Prop where
  grid : Grid X t b
  scale : Scale X t ((b:ℝ)^2) L e
  model : Model F (X^12+1) D true
  fit : 2 * (b:ℝ)^2 * D ≤ e * log X
  tiny : 200 * (b:ℝ)^4 * e ≤ 1

structure Pivot (F : ℕ → ℝ) (X t b q : ℕ) : Prop where
  mem : q ∈ band (t^b) (t^(b+1))
  close : ∀ j : ℕ, j < b → |gap F (level X t b (j+1)) q| ≤ log t

variable {X t b L U : ℕ} {e D : ℝ} {F : ℕ → ℝ}

lemma Regime.abs_bound (R : Regime F X t b L e D) {P : Finset ℕ}
    (hp : Family P t X) (W : Window X U) :
    (∑ p ∈ P, |gap F U p| / p) ≤ 35 * (e * log X) :=
  R.scale.gap_abs W hp (R.model.mono (Nat.succ_le_succ W.right)) R.fit

lemma Regime.pivot (R : Regime F X t b L e D) : ∃ q, Pivot F X t b q := by
  let Q := band (t^b) (t^(b+1))
  let cost := fun q j ↦ |gap F (level X t b (j+1)) q|
  let G := R.grid
  have upper : (∑ q ∈ Q, (∑ j ∈ range b, cost q j) / q) ≤ b * (35 * (e * log X)) := by
    simp only [sum_div]
    rw [sum_comm]
    refine (sum_le_sum (s:=range b) fun j hj ↦
      R.abs_bound G.aux_family (G.win (mem_range.mp hj))).trans ?_
    simp
  by_contra! no
  have bad (q : ℕ) (hq : q ∈ Q) : log t ≤ ∑ j ∈ range b, cost q j := by
    have h : ¬ ∀ j : ℕ, j < b → cost q j ≤ log t := fun h ↦ no q ⟨hq,h⟩
    push Not at h
    obtain ⟨j,hj,ht⟩ := h
    exact ht.le.trans (single_le_sum (f:=cost q) (fun _ _ ↦ abs_nonneg _) (mem_range.mpr hj))
  have lower : log t * dens Q ≤ b * (35 * (e * log X)) := by
    rw [dens, mul_sum]
    refine le_trans ?_ upper
    apply sum_le_sum
    intro q hq
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (bad q hq) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left lower (by positivity : 0 ≤ 4 * (b:ℝ))
  have h₂ := mul_le_mul_of_nonneg_left G.mass (log_natCast_nonneg t)
  have h₃ := mul_le_mul_of_nonneg_right R.tiny (log_natCast_nonneg t)
  rw [G.logx] at h₁
  unfold Q at h₁
  linarith [G.lt']

lemma mean_mono {w : ℕ → ℝ} {a n : ℕ} (h : Controlled w n) (ha : a ≤ n) :
    mean w a ≤ mean w n :=
  sum_le_sum_of_subset_of_nonneg (seg_sub ha)
    (fun d hd _ ↦ div_nonneg (h d hd).1 (by positivity))

lemma mean_diff {w : ℕ → ℝ} {a n : ℕ} (h : Controlled w n) (ha : a ≤ n) :
    mean w n - mean w a ≤ log n - log a + 16 := by
  have h₁ : mean w n - mean w a ≤ mean mg n - mean mg a := by
    unfold mean
    rw [join_seg ha, join_seg ha (fun d ↦ mg d / d), add_sub_cancel_left, add_sub_cancel_left]
    apply sum_le_sum
    intro d hd
    obtain ⟨hl,hn⟩ := mem_Ioc.mp hd
    exact div_le_div_of_nonneg_right (h d (in_seg.mpr ⟨by omega, hn⟩)).2 (by positivity)
  linarith [(abs_le.mp (mean_log a)).1, (abs_le.mp (mean_log n)).2]

lemma Grid.near (G : Grid X t b) {j q : ℕ} (hj : j < b)
    (hq : q ∈ band (t^b) (t^(b+1))) :
    let v := level X t b j
    let n := level X t b (j+1) / q
    n ≤ v ∧ log v - log n ≤ log t + 1 := by
  let v := level X t b j
  let n := level X t b (j+1) / q
  change n ≤ v ∧ log v - log n ≤ log t + 1
  obtain ⟨hlo,hhi,hprime⟩ := in_band.mp hq
  have ht := G.base
  have hv := G.xpos.trans_le (G.win hj.le).extends
  have hu := G.aux_family.hi q hq
  have hpos : 0 < n := Nat.div_pos (hu.trans (G.win hj).extends) hprime.pos
  have h₀ : q*n ≤ v * t^b := by
    rw [show v * t^b = level X t b (j+1) from (step_level ..).symm]
    exact Nat.mul_div_le _ _
  have h₁ : v*t^b ≤ q * (2*n) := by
    rw [show v * t^b = level X t b (j+1) from (step_level ..).symm]
    exact (Nat.lt_mul_div_succ _ hprime.pos).le.trans
      (Nat.mul_le_mul_left q (show n + 1 ≤ 2*n by omega))
  constructor
  · refine le_of_mul_le_mul_left (a:=t^b) ?_ (by positivity)
    calc
      t^b*n ≤ q*n := Nat.mul_le_mul_right _ hlo.le
      _ ≤ t^b*v := by rw [mul_comm _ v]; exact h₀
  · have h₂ : v ≤ t * (2*n) := by
      refine le_of_mul_le_mul_right (a:=t^b) ?_ (by positivity)
      refine h₁.trans ((Nat.mul_le_mul_right _ hhi).trans ?_)
      rw [pow_succ]; exact le_of_eq (by ring)
    have hm := log_le_log (Nat.cast_pos.mpr hv : (0:ℝ) < v) (Nat.cast_le.mpr h₂)
    simp only [Nat.cast_mul,Nat.cast_ofNat] at hm
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hm
    linarith [log_two_lt_d9]

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

/- Interpolation of the mean increments -/
structure Regular (F : ℕ → ℝ) (X t b : ℕ) (a : ℝ) : Prop where
  lo : 0 ≤ a
  hi : a ≤ 1
  steps : ∀ j, j < b →
    |(mean (wt F) (level X t b (j+1)) - mean (wt F) (level X t b j)) -
      a * (b * log t)| ≤ 4 * log t

def remMean (F : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℝ :=
  mean (wt F) n - a * log n

variable {X t b L j : ℕ} {e D a : ℝ} {F : ℕ → ℝ}

lemma Regime.level_model (R : Regime F X t b L e D) (hj : j ≤ b) :
    Model F (level X t b j) D true :=
  R.model.mono ((R.grid.win hj).right.trans (Nat.le_succ _))

lemma Regime.slope (R : Regime F X t b L e D) : ∃ a : ℝ, Regular F X t b a := by
  obtain ⟨q,Q⟩ := R.pivot
  let G := R.grid
  obtain ⟨hlo,hhi,hq⟩ := in_band.mp Q.mem
  have hu := G.aux_family.hi q Q.mem
  have hqp := hq.pos
  have hq' := Real.log_pos (Nat.one_lt_cast.mpr hq.one_lt : (1:ℝ) < q)
  obtain ⟨hF,hF'⟩ := R.model.prime q hq
    (hu.trans (G.top.extends.trans (G.top.right.trans (Nat.le_succ _))))
  let a := F q / log q
  have ha : 0 ≤ a := div_nonneg hF hq'.le
  have ha' : a ≤ 1 := (div_le_one hq').mpr hF'
  have hdef : F q = a * log q := (div_mul_cancel₀ _ hq'.ne').symm
  have ht := G.base
  have hl := log_le_log (by positivity : (0:ℝ) < (↑(t^b:ℕ):ℝ)) (Nat.cast_le.mpr hlo.le)
  have hh := log_le_log (by positivity : (0:ℝ) < q) (Nat.cast_le.mpr hhi)
  rw [log_nat_pow] at hl
  rw [log_nat_pow, Nat.cast_add, Nat.cast_one] at hh
  have he₁ : a * (b * log t) ≤ F q := (mul_le_mul_of_nonneg_left hl ha).trans_eq hdef.symm
  have he₂ : F q ≤ a * (b * log t) + log t := by
    linarith [mul_le_mul_of_nonneg_left hh ha, mul_le_mul_of_nonneg_right ha' (log_natCast_nonneg t)]
  refine ⟨a,ha,ha',?_⟩
  intro k hk
  obtain ⟨h₁,h₂⟩ := G.near hk Q.mem
  have ctrl := (R.level_model hk.le).ctrl
  have m₁ := mean_mono ctrl h₁
  have m₂ := mean_diff ctrl h₁
  have hc := Q.close k hk
  unfold gap at hc
  obtain ⟨hl',hh'⟩ := abs_le.mp hc
  rw [abs_le]
  constructor <;> linarith [G.lt']

lemma log_level (G : Grid X t b) (j : ℕ) :
    log (level X t b (j+1)) = log (level X t b j) + b * log t := by
  have ht := G.base
  have hx := G.xpos
  have h' : 0 < level X t b j := by unfold level; positivity
  rw [step_level, Nat.cast_mul, log_mul (by positivity) (by positivity), log_nat_pow]

lemma Regime.walk (R : Regime F X t b L e D) (A : Regular F X t b a)
    (hj : j ≤ b) {n : ℕ} (hn : X^6 ≤ n) (hu : n ≤ level X t b j) :
    |remMean F a (level X t b j) - remMean F a n| ≤ (4 * (j : ℝ) + 2 * b) * log t := by
  have G := R.grid
  have ht := log_natCast_nonneg t
  have hb := G.wide
  have hx := G.xpos
  have hN := lt_of_lt_of_le (by positivity : 0 < X^6) hn
  induction j with
  | zero =>
    have h : n = level X t b 0 := le_antisymm hu (by simpa [level] using hn)
    rw [h, sub_self, abs_zero]
    positivity
  | succ k ih =>
    by_cases hn' : n ≤ level X t b k
    · have h₁ := ih (by omega) hn'
      have h₂ := A.steps k hj
      unfold remMean at h₁ ⊢
      rw [log_level G, Nat.cast_add, Nat.cast_one, abs_le]
      rcases abs_le.mp h₁ with ⟨h₁,h₁'⟩
      rcases abs_le.mp h₂ with ⟨h₂,h₂'⟩
      constructor <;> linarith
    · have hc := (R.level_model hj).ctrl
      have h₁ := mean_mono hc hu
      have h₂ := mean_diff hc hu
      have hk' := (G.win (j:=k) (by omega)).extends
      have h₃ := log_le_log (Nat.cast_pos.mpr (hx.trans_le hk') : (0:ℝ) < level X t b k)
        (Nat.cast_le.mpr (le_of_not_ge hn'))
      rw [log_level G] at h₂
      have h₄ := log_le_log (Nat.cast_pos.mpr hN : (0:ℝ) < n) (Nat.cast_le.mpr hu)
      rw [log_level G] at h₄
      have h₅ := mul_le_mul_of_nonneg_left h₄ A.lo
      have h₆ := mul_le_mul_of_nonneg_right A.hi (sub_nonneg.mpr h₄)
      have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
      unfold remMean
      rw [log_level G, abs_le]
      constructor <;> linarith [G.lt', mul_le_mul_of_nonneg_right hb' ht,
        mul_nonneg (Nat.cast_nonneg (k+1) : (0:ℝ) ≤ (↑(k+1:ℕ):ℝ)) ht]

lemma Regime.translate (R : Regime F X t b L e D) (A : Regular F X t b a)
    {p : ℕ} (hp : 0 < p) (hpX : p ≤ X) :
    |F p - a * log p| ≤ |gap F (X^7) p| + 7 * b * log t := by
  have G := R.grid
  have hx := G.xpos
  have hu : X^6 ≤ X^7 / p := by
    rw [Nat.le_div_iff_mul_le hp]
    exact (Nat.mul_le_mul_left _ hpX).trans (le_of_eq (by ring))
  have hk := lt_of_lt_of_le (by positivity : 0 < X^6) hu
  have h₁ := R.walk A (le_refl b) hu (by rw [G.last]; exact Nat.div_le_self _ _)
  unfold remMean at h₁
  rw [G.last] at h₁
  have hd : (X^7/p)*p ≤ X^7 := Nat.div_mul_le_self _ _
  have he : X^7 ≤ (X^7/p)*p*2 := by
    have ht := Nat.lt_div_mul_add (a:=X^7) hp
    have hm := Nat.le_mul_of_pos_left p hk
    omega
  have h₂ := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hk hp) :
    (0:ℝ) < (↑((X^7/p)*p:ℕ):ℝ)) (Nat.cast_le.mpr hd)
  have h₃ := log_le_log (Nat.cast_pos.mpr (pow_pos hx 7) : (0:ℝ) < (↑(X^7:ℕ):ℝ))
    (Nat.cast_le.mpr he)
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at h₂
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at h₃
  obtain ⟨h₄,h₅⟩ := abs_le.mp h₁
  obtain ⟨h₆,h₇⟩ := abs_le.mp (le_refl |gap F (X^7) p|)
  have ha := mul_le_mul_of_nonneg_left h₂ A.lo
  have ha' := mul_le_mul_of_nonneg_left h₃ A.lo
  have hh := mul_le_mul_of_nonneg_right A.hi (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  have hb : (2:ℝ) ≤ b := by exact_mod_cast G.wide
  unfold gap at *
  rw [abs_le]
  constructor <;> linarith [log_two_lt_d9, G.lt',
    mul_le_mul_of_nonneg_right hb (log_natCast_nonneg t)]

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open ArithmeticFunction hiding log

/- Mean absolute error of the prime-power coefficients -/
def residual (F : ℕ → ℝ) (a : ℝ) (d : ℕ) : ℝ := |wt F d - a * mg d|

lemma residual_ctrl {F : ℕ → ℝ} {X : ℕ} {a : ℝ}
    (h : Controlled (wt F) X) (hl : 0 ≤ a) (hu : a ≤ 1) :
    Controlled (residual F a) X := by
  intro d hd
  have h₁ := (h d hd).1
  have h₂ := (h d hd).2
  have hn := vonMangoldt_nonneg (n:=d)
  refine ⟨abs_nonneg _,abs_le.mpr ?_⟩
  unfold mg
  constructor <;> linarith [mul_nonneg hl hn,mul_le_mul_of_nonneg_right hu hn]

lemma ctrl_mean {w : ℕ → ℝ} {X : ℕ} (h : Controlled w X) : mean w X ≤ log X + 8 := by
  have hh : mean w X ≤ mean mg X :=
    sum_le_sum fun d hd ↦ div_le_div_of_nonneg_right (h d hd).2 (by positivity)
  linarith [(abs_le.mp (mean_log X)).2]

lemma prime_restrict {w : ℕ → ℝ} {X Y : ℕ} (h : Controlled w X) (hy : Y ≤ X) :
    mean w X ≤ log Y + 8 + reserve + ∑ p ∈ band Y X, w p / p := by
  have hb (n : ℕ) : (seg n).filter Nat.Prime = band 0 n := by
    ext p; rw [mem_filter, in_seg, in_band, and_assoc]; rfl
  unfold mean
  rw [← sum_filter_add_sum_filter_not (seg X) Nat.Prime, hb, band_union hy]
  have h₁ : (∑ p ∈ band 0 Y, w p / p) ≤ log Y + 8 := by
    rw [← hb]
    refine le_trans ?_ (ctrl_mean (h.mono hy))
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..)
      (fun d hd _ ↦ div_nonneg (h d (seg_sub hy hd)).1 (by positivity))
  have h₂ : (∑ d ∈ seg X with ¬d.Prime, w d / d) ≤ reserve := by
    refine le_trans ?_ (composite_mass X)
    exact sum_le_sum fun d hd ↦
      div_le_div_of_nonneg_right (h d (mem_filter.mp hd).1).2 (by positivity)
  linarith

variable {X t b L m : ℕ} {e D a : ℝ} {F : ℕ → ℝ}

lemma Regime.weighted (R : Regime F X t b L e D) (A : Regular F X t b a)
    {P : Finset ℕ} (hp : Family P t X) :
    (∑ p ∈ P, residual F a p / p) ≤ 35 * (e * log X) + (7 * b * log t) * dens P := by
  have h := R.abs_bound hp R.grid.top
  refine le_trans ?_ (add_le_add_left h _)
  rw [dens, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hP
  have hpr := hp.prime p hP
  rw [residual, wt_prime F hpr, mg, vonMangoldt_apply_prime hpr, ← mul_div_assoc, mul_one,
    ← add_div]
  exact div_le_div_of_nonneg_right (R.translate A hpr.pos (hp.hi p hP)) (by positivity)

lemma Regime.residual_mean (R : Regime F X t b L e D) (A : Regular F X t b a)
    (hb : b = m^2) :
    mean (residual F a) X ≤ 20 * (m:ℝ)^3 * log t := by
  have G := R.grid
  have h₀ := G.wide
  have ht := G.base
  have hm : 1 ≤ m := by
    by_contra! h
    have : m = 0 := by omega
    simp [hb,this] at h₀
  have hp : (0:ℝ) < m := by positivity
  have htl := G.lt'
  have hxl := G.logx
  let Y := t^(m^3)
  have hY : Y ≤ X := by
    rw [G.size, hb]
    unfold Y
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right hm (by decide))
  have hy : t ≤ Y := Nat.le_self_pow (by positivity : m^3 ≠ 0) t
  have hyl : log Y = (m:ℝ)^3 * log t := by unfold Y; rw [log_nat_pow, Nat.cast_pow]
  let P := band Y X
  have hP : Family P Y X := band_family le_rfl
  have hd : dens P ≤ 2 * m := by
    have h := hP.mass
    rw [hyl, hxl, hb, Nat.cast_pow] at h
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ)^3 * log t)
    have h₁ : (1:ℝ) ≤ (m:ℝ)^4 := one_le_pow₀ (by exact_mod_cast hm)
    nlinarith [mul_le_mul_of_nonneg_right h₁ (log_natCast_nonneg t)]
  have h₁ := R.weighted A (P:=P) (band_family hy)
  have h₂ := R.scale.he
  have h₃ : 35 * (e * log X) ≤ log t := by
    rw [hxl]
    have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    have hq : 35 * (b:ℝ)^2 * e ≤ 1 := by
      refine le_trans ?_ R.tiny
      have h₄ : (b:ℝ)^2 ≤ (b:ℝ)^4 := pow_le_pow_right₀ hb' (by decide)
      gcongr; norm_num
    linarith [mul_le_mul_of_nonneg_right hq (log_natCast_nonneg t)]
  have ctrl := (R.model.mono (show X ≤ X^12 + 1 by
    exact (Nat.le_self_pow (by decide) X).trans (Nat.le_succ _))).ctrl
  have h₄ := prime_restrict (residual_ctrl ctrl A.lo A.hi) hY
  have h₅ := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 7 * (b:ℝ) * log t)
  rw [hb, Nat.cast_pow] at h₅ h₁
  have hm₁ : (1:ℝ) ≤ (m:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hm)
  unfold P at *
  linarith [G.large, mul_le_mul_of_nonneg_right hm₁ (log_natCast_nonneg t)]

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open ArithmeticFunction hiding log

/- Testing divisibility along one shifted progression -/
lemma div_shift (b : Bool) {u d r : ℕ} (hu : 0 < u) (hd : 0 < d) (hr : 0 < r) :
    d ∣ shift b (u*r) ↔ u*r ≡ residue (!b) d [MOD d] := by
  simpa only [Bool.not_not] using (res_mod hd (!b) (Nat.mul_pos hu hr)).symm

lemma coprime_shift (b : Bool) {n : ℕ} (hn : 0 < n) : (shift b n).Coprime n := by
  unfold shift
  split
  · exact (Nat.coprime_self_sub_left hn).mpr (Nat.coprime_one_left _)
  · exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)

lemma inverse_residue {u d : ℕ} (hd : 0 < d) (hc : u.Coprime d) (a : ℕ) :
    ∃ s : ℕ, ∀ r : ℕ, (u*r ≡ a [MOD d]) ↔ (r ≡ s [MOD d]) := by
  let : NeZero d := ⟨hd.ne'⟩
  let j := ZMod.unitOfCoprime u hc
  let s := ((↑(j⁻¹) : ZMod d) * a).val
  have hs : u*s ≡ a [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
    unfold s
    rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime u hc, ← mul_assoc]
    change ((j : ZMod d) * ↑j⁻¹) * a = _
    simp
  exact ⟨s, fun r ↦ ⟨fun h ↦ Nat.ModEq.cancel_left_of_coprime hc.symm (h.trans hs.symm),
    fun h ↦ (h.mul_left u).trans hs⟩⟩

def occ (X : ℕ) (b : Bool) (u d : ℕ) : ℝ :=
  ∑ r ∈ seg X, if d ∣ shift b (u*r) then (1:ℝ) else 0

lemma occ_ap {u d : ℕ} (hu : 0 < u) (hd : 0 < d) (hc : u.Coprime d)
    (X : ℕ) (b : Bool) : |occ X b u d - X / (d:ℝ)| ≤ 2 := by
  obtain ⟨s,hs⟩ := inverse_residue hd hc (residue (!b) d)
  have h : occ X b u d = ∑ r ∈ seg X, cng d s r := by
    apply sum_congr rfl
    intro r hr
    have he := (div_shift b hu hd (in_seg.mp hr).1).trans (hs r)
    simp only [cng, he]
  rw [h]; exact ap_count hd X s

lemma occ_upper {u d X : ℕ} (hu : 0 < u) (hd : d ∈ seg X) (b : Bool) :
    occ X b u d ≤ 3 * ((X:ℝ) / d) := by
  obtain ⟨ha,hb⟩ := in_seg.mp hd
  by_cases hc : u.Coprime d
  · have h₁ := (abs_le.mp (occ_ap hu ha hc X b)).2
    have h₂ : (1:ℝ) ≤ X / (d:ℝ) := (one_le_div (by positivity)).mpr (by exact_mod_cast hb)
    linarith
  · have he : occ X b u d = 0 := by
      apply sum_eq_zero
      intro r hr
      apply if_neg
      intro hh
      exact hc ((Nat.Coprime.of_dvd_left hh
        (coprime_shift b (Nat.mul_pos hu (in_seg.mp hr).1))).coprime_mul_right_right.symm)
    rw [he]; positivity

def truncated (w : ℕ → ℝ) (X n : ℕ) : ℝ :=
  ∑ d ∈ seg X, if d ∣ n then w d else 0

lemma transposed (w : ℕ → ℝ) (X : ℕ) (b : Bool) (u : ℕ) :
    (∑ r ∈ seg X, truncated w X (shift b (u*r))) = ∑ d ∈ seg X, w d * occ X b u d := by
  unfold truncated occ
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  simp only [mul_sum, mul_ite, mul_one, mul_zero]

lemma trunc_upper {u X : ℕ} {w : ℕ → ℝ} (hu : 0 < u)
    (hw : ∀ d ∈ seg X, 0 ≤ w d) (b : Bool) :
    (∑ r ∈ seg X, truncated w X (shift b (u*r))) ≤ 3 * X * mean w X := by
  rw [transposed, mean, mul_sum]
  apply sum_le_sum
  intro d hd
  exact (mul_le_mul_of_nonneg_left (occ_upper hu hd b) (hw d hd)).trans_eq (by ring)

def baseWt (d : ℕ) : ℝ := if d.Prime then log d else 0

lemma base_le (d : ℕ) : baseWt d ≤ mg d := by
  unfold baseWt mg
  split
  next hp => rw [vonMangoldt_apply_prime hp]
  exact vonMangoldt_nonneg

lemma log_shorted (u X : ℕ) (hu : 0 < u) :
    (∑ d ∈ seg X, if d ∣ u then mg d else 0) ≤ log u := by
  rw [← sum_filter, ← vonMangoldt_sum]
  have h : (seg X).filter (fun d ↦ d ∣ u) ⊆ u.divisors :=
    fun d hd ↦ Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hu.ne'⟩
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ vonMangoldt_nonneg)

lemma base_mean (X : ℕ) : log X - 8 - reserve ≤ mean baseWt X := by
  have h : (seg X).filter Nat.Prime = band 0 X := by
    ext p; rw [mem_filter, in_seg, in_band, and_assoc]; rfl
  refine (prime_mass X).trans_eq ?_
  rw [← h,sum_filter]
  unfold mean baseWt
  simp [ite_div]

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open ArithmeticFunction hiding log

/- Detecting a prime power above the cutoff -/
def loss (X n : ℕ) : ℝ := log n - truncated baseWt X n

lemma base_nonneg (n : ℕ) : 0 ≤ baseWt n := by
  unfold baseWt; split
  · exact log_natCast_nonneg _
  · exact le_rfl

lemma sat_lower {u d : ℕ} (hu : 0 < u) (hd : 0 < d) (X : ℕ) (b : Bool) :
    X * (baseWt d / d) - 2 * baseWt d - X * (if d ∣ u then mg d else 0) ≤
      baseWt d * occ X b u d := by
  have h₀ := base_nonneg d
  have h₁ := base_le d
  have h₂ : 0 ≤ occ X b u d := sum_nonneg fun _ _ ↦ by split <;> norm_num
  by_cases hdu : d ∣ u
  · rw [if_pos hdu]
    have hh : baseWt d / d ≤ mg d :=
      (div_le_self h₀ (by exact_mod_cast hd)).trans h₁
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg X : (0:ℝ) ≤ X), mul_nonneg h₀ h₂]
  rw [if_neg hdu, mul_zero, sub_zero]
  by_cases hp : d.Prime
  · have h := (abs_le.mp (occ_ap hu hd ((hp.coprime_iff_not_dvd).mpr hdu).symm X b)).1
    rw [show X * (baseWt d / d) = baseWt d * (X/(d:ℝ)) by ring]
    linarith [mul_le_mul_of_nonneg_left h h₀]
  · simp [baseWt,hp]

lemma base_sum {u : ℕ} (hu : 0 < u) (X : ℕ) (b : Bool) :
    X * (log X - 22 - reserve - log u) ≤
    ∑ r ∈ seg X, truncated baseWt X (shift b (u*r)) := by
  rw [transposed]
  have h := sum_le_sum (s:=seg X) fun d hd ↦ sat_lower hu (in_seg.mp hd).1 X b
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mean] at h
  have h₁ := (sum_le_sum (s:=seg X) fun d _ ↦ base_le d).trans (psi_bound X)
  linarith [mul_le_mul_of_nonneg_left (base_mean X) (Nat.cast_nonneg X : (0:ℝ) ≤ X),
    mul_le_mul_of_nonneg_left (log_shorted u X hu) (Nat.cast_nonneg X : (0:ℝ) ≤ X)]

lemma shift_log {n : ℕ} (hn : 1 < n) (b : Bool) : |log (shift b n) - log n| ≤ 1 := by
  have hp := shift_pos b hn
  have hn' : 0 < n := by omega
  have h₁ : n ≤ 2 * shift b n := by unfold shift; split <;> omega
  have h₂ : shift b n ≤ 2 * n := by unfold shift; split <;> omega
  have ha := log_le_log (Nat.cast_pos.mpr hn' : (0:ℝ) < n) (Nat.cast_le.mpr h₁)
  have hb := log_le_log (Nat.cast_pos.mpr hp : (0:ℝ) < shift b n) (Nat.cast_le.mpr h₂)
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)] at ha hb
  rw [abs_le]; constructor <;> linarith [log_two_lt_d9]

lemma loss_bound {u X : ℕ} (hu : 1 < u) (hX : 8 * (reserve + 23) ≤ log X)
    (hx : 16 * log u ≤ log X) (b : Bool) :
    ∑ r ∈ seg X, loss X (shift b (u*r)) ≤ X * (log X / 4) := by
  have hp : 0 < u := by omega
  have h₁ : (∑ r ∈ seg X, log (shift b (u*r))) ≤ X * (log u + log X + 1) := by
    rw [← sum_units]
    apply sum_le_sum
    intro r hr
    obtain ⟨ha,hb⟩ := in_seg.mp hr
    have h := (abs_le.mp (shift_log (hu.trans_le (Nat.le_mul_of_pos_right _ ha)) b)).2
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at h
    linarith [log_le_log (Nat.cast_pos.mpr ha : (0:ℝ) < r) (Nat.cast_le.mpr hb)]
  unfold loss
  rw [sum_sub_distrib]
  have h₂ : log u + log X + 1 - (log X - 22 - reserve - log u) ≤ log X / 4 := by linarith
  linarith [base_sum hp X b, mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg X : (0:ℝ) ≤ X)]

def missing (X d : ℕ) := mg d - (if d ≤ X then baseWt d else 0)

lemma missing_nonneg (X d : ℕ) : 0 ≤ missing X d := by
  apply sub_nonneg.mpr
  split
  · exact base_le _
  · exact vonMangoldt_nonneg

lemma loss_total (X : ℕ) {n : ℕ} (hn : 0 < n) : loss X n = total (missing X) n := by
  unfold loss truncated total
  simp only [missing,sum_sub_distrib,mg,vonMangoldt_sum]
  rw [← sum_filter, ← sum_filter]
  congr 1
  have he : (seg X).filter (fun d ↦ d ∣ n) = n.divisors.filter (fun d ↦ d ≤ X) := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, in_seg]
    exact ⟨fun h ↦ ⟨⟨h.2,hn.ne'⟩,h.1.2⟩,fun h ↦
      ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hn,h.2⟩,h.1.1⟩⟩
  rw [he]

lemma loss_nonneg (X : ℕ) {n : ℕ} (hn : 0 < n) : 0 ≤ loss X n := by
  rw [loss_total X hn]
  exact sum_nonneg fun _ _ ↦ missing_nonneg _ _

lemma loss_mono {d n : ℕ} (hd : d ∣ n) (hn : 0 < n) (X : ℕ) : loss X d ≤ loss X n := by
  rw [loss_total X (Nat.pos_of_dvd_of_pos hd hn),loss_total X hn]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h ↦ Nat.mem_divisors.mpr
    ⟨(Nat.mem_divisors.mp h).1.trans hd, hn.ne'⟩) (fun _ _ _ ↦ missing_nonneg _ _)

lemma loss_prime_power {X d : ℕ} (hx : 0 < X) (hd : X < d) (hpow : IsPrimePow d) :
    log X / 2 ≤ loss X d := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff d).mp hpow
  have hlog := log_le_log (Nat.cast_pos.mpr hx : (0:ℝ) < X) (Nat.cast_le.mpr hd.le)
  rw [log_nat_pow] at hlog
  have hh : truncated baseWt X (p^k) ≤ if p ≤ X then log p else 0 := by
    have h : truncated baseWt X (p^k) ≤ ∑ d ∈ seg X, if d = p then log p else 0 := by
      apply sum_le_sum
      intro d _
      by_cases hp' : d.Prime
      · by_cases hdiv : d ∣ p^k
        · have hd' : d = p := (Nat.prime_dvd_prime_iff_eq hp' hp).mp (hp'.dvd_of_dvd_pow hdiv)
          subst d
          rw [if_pos hdiv, if_pos rfl, baseWt, if_pos hp]
        · rw [if_neg hdiv]
          split <;> simp [log_natCast_nonneg]
      · simp [baseWt,hp']
        split <;> simp [log_natCast_nonneg]
    simpa only [sum_ite_eq', in_seg, and_iff_right (show 1 ≤ p from hp.pos)] using h
  unfold loss
  rw [log_nat_pow]
  split at hh
  · have h₂ : 2 ≤ k := by
      by_contra! h'
      rw [show k = 1 by omega,pow_one] at hd
      omega
    have h₃ : (2:ℝ) ≤ k := by exact_mod_cast h₂
    linarith [mul_le_mul_of_nonneg_right h₃ (log_natCast_nonneg p)]
  · linarith [log_natCast_nonneg X]

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open ArithmeticFunction hiding log

variable {F : ℕ → ℝ} {a B : ℝ} {X u n p : ℕ}

/- Selecting a multiplier with small error -/
lemma abs_error (hf : LinearPowers F) (a : ℝ) (hn : 0 < n) :
    |F n - a * log n| ≤ total (residual F a) n := by
  rw [← hf.expand hn, ← vonMangoldt_sum, total, mul_sum, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

lemma full_truncated (F : ℕ → ℝ) (a : ℝ) (hX : 0 < X) (hn : 0 < n)
    (h : loss X n < log X / 2) :
    total (residual F a) n ≤ truncated (residual F a) X n := by
  unfold total truncated
  rw [← sum_filter]
  have he : (∑ d ∈ n.divisors, residual F a d) =
      ∑ d ∈ n.divisors with IsPrimePow d, residual F a d := by
    rw [sum_filter]
    apply sum_congr rfl
    intro d _
    by_cases hp : IsPrimePow d
    · rw [if_pos hp]
    · rw [if_neg hp]
      simp [residual,wt,mg,vonMangoldt_apply,hp]
  rw [he]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ abs_nonneg _)
  intro d hd
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
  have h₃ := (Nat.mem_divisors.mp h₁).1
  have hdX : d ≤ X := by
    by_contra! hh
    exact h.not_ge ((loss_prime_power hX hh h₂).trans (loss_mono h₃ hn X))
  exact mem_filter.mpr ⟨in_seg.mpr ⟨Nat.pos_of_dvd_of_pos h₃ hn, hdX⟩,h₃⟩

lemma small_witness {w : ℕ → ℝ} (hp : p.Prime) (hu : 1 < u) (hX : 8 * (reserve + 23) ≤ log X)
    (hx : 16 * log u ≤ log X) (b : Bool) (hw : Controlled w X)
    (hnn : ∀ d, 0 ≤ w d) (hB : 7 ≤ B) (hmean : mean w X ≤ B) :
    ∃ r ∈ seg X, loss X (shift b (u*r)) < log X / 2 ∧
      total w r + truncated w X (shift b (u*r)) + overlap p r ≤ 13 * B := by
  let Z := fun r ↦ total w r + truncated w X (shift b (u*r)) + overlap p r
  let Y := fun r ↦ log X * Z r + 28 * B * loss X (shift b (u*r))
  have ht := (abs_le.mp (mean_approx hw)).2
  have hh := trunc_upper (lt_trans zero_lt_one hu) (fun d (_ : d ∈ seg X) ↦ hnn d) b
  have hs : (∑ r ∈ seg X, Z r) ≤ 6 * X * B := by
    unfold Z
    rw [sum_add_distrib, sum_add_distrib]
    linarith [overlap_sum hp X,mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg X : (0:ℝ) ≤ X),
      mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
  have hL : 0 < log X := by linarith [reserve_nonneg]
  have he : (∑ r ∈ seg X, Y r) ≤ X * (13 * B * log X) := by
    unfold Y
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left hs hL.le
    have h₂ := mul_le_mul_of_nonneg_left (loss_bound hu hX hx b)
      (by positivity : 0 ≤ 28 * B)
    linarith
  have hpos : 0 < X := by
    by_contra! h
    rw [show X = 0 by omega, Nat.cast_zero, Real.log_zero] at hL
    exact lt_irrefl _ hL
  have hwit : ∃ r ∈ seg X, Y r ≤ 13 * B * log X := by
    by_contra! h
    have h' := sum_lt_sum_of_nonempty (s:=seg X)
      ⟨1, in_seg.mpr ⟨le_rfl,hpos⟩⟩ h
    rw [sum_units] at h'
    exact he.not_gt h'
  obtain ⟨r,hr,hy⟩ := hwit
  have nz : 0 ≤ Z r := by
    unfold Z total truncated
    refine add_nonneg (add_nonneg (sum_nonneg fun _ _ ↦ hnn _) (sum_nonneg ?_)) (overlap_nonneg _ _)
    intro d _
    split
    · exact hnn _
    · exact le_rfl
  have hnl := loss_nonneg X (shift_pos b (hu.trans_le
    (Nat.le_mul_of_pos_right u (in_seg.mp hr).1)))
  have h₁ := mul_nonneg hL.le nz
  have h₂ := mul_nonneg (by positivity : 0 ≤ 28 * B) hnl
  change log X * Z r + 28 * B * loss X (shift b (u*r)) ≤ _ at hy
  refine ⟨r,hr,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 28 * B)
    linarith [mul_pos (by linarith : 0 < B) hL]
  · change Z r ≤ _
    apply le_of_mul_le_mul_left _ hL
    linarith

lemma approximation_witness (hp : p.Prime) (hf : LinearPowers F) (hu : 1 < u) (hX : 8 * (reserve + 23) ≤ log X)
    (hx : 16 * log u ≤ log X) (b : Bool)
    (hw : Controlled (residual F a) X) (hB : 7 ≤ B)
    (hmean : mean (residual F a) X ≤ B) :
    ∃ r ∈ seg X, |F r - a * log r| +
      |F (shift b (u*r)) - a * log (shift b (u*r))| + overlap p r ≤ 13 * B := by
  obtain ⟨r,hr,h₁,h₂⟩ := small_witness hp hu hX hx b hw (fun _ ↦ abs_nonneg _) hB hmean
  have hr' := (in_seg.mp hr).1
  have hs := shift_pos b (hu.trans_le (Nat.le_mul_of_pos_right u hr'))
  refine ⟨r,hr,(add_le_add (add_le_add (abs_error hf a hr') ((abs_error hf a hs).trans
    (full_truncated F a (by have := (in_seg.mp hr).2; omega) hs h₁))) le_rfl).trans h₂⟩

variable {F : ℕ → ℝ} {a B e D : ℝ} {u X t b L m p : ℕ}

/- Returning to individual prime powers -/
lemma close_after_shift (hp₀ : p.Prime) (hf : LinearPowers F) (hu : 1 < u) (hX : 8 * (reserve + 23) ≤ log X)
    (hx : 16 * log u ≤ log X) (side : Bool)
    (hw : Controlled (residual F a) X) (hB : 7 ≤ B)
    (hmean : mean (residual F a) X ≤ B) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∃ r ∈ seg X,
      |F (shift side (u*r)) - F r - a * log u| + overlap p r ≤ 13 * B + 1 := by
  obtain ⟨r,hr,h⟩ := approximation_witness hp₀ hf hu hX hx side hw hB hmean
  have hp : 0 < u := by omega
  have hr' := (in_seg.mp hr).1
  have hs := shift_log (hu.trans_le (Nat.le_mul_of_pos_right _ hr')) side
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at hs
  let z := F (shift side (u*r)) - a * log (shift side (u*r))
  let w := F r - a * log r
  have h₁ := neg_abs_le z
  have h₂ := le_abs_self z
  have h₃ := neg_abs_le w
  have h₄ := le_abs_self w
  have h₅ := mul_le_mul_of_nonneg_left (abs_le.mp hs).1 ha
  have h₆ := mul_le_mul_of_nonneg_left (abs_le.mp hs).2 ha
  unfold z w at *
  refine ⟨r,hr,?_⟩
  rw [← le_sub_iff_add_le, abs_le]
  constructor <;> linarith

lemma pointwise (hp₀ : p.Prime) (hu₀ : ∃ k : ℕ, u = p^(k+1)) (M : Model F (X^12+1) D true) (hu : 1 < u)
    (hX : 8 * (reserve + 23) ≤ log X) (hx : 16 * log u ≤ log X)
    (hw : Controlled (residual F a) X) (hB : 7 ≤ B)
    (hmean : mean (residual F a) X ≤ B) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |F u - a * log u| ≤ 13 * B + 1 + D := by
  have hup : 0 < u := by omega
  have hpos : 0 < X := by
    by_contra! h
    rw [show X = 0 by omega, Nat.cast_zero, Real.log_zero] at hX
    linarith [reserve_nonneg]
  have hux : u ≤ X := by
    have h := (log_le_log_iff (Nat.cast_pos.mpr hup : (0:ℝ) < u)
      (Nat.cast_pos.mpr hpos : (0:ℝ) < X)).mp (by linarith [log_natCast_nonneg u])
    exact_mod_cast h
  have hmul (r : ℕ) (hr : r ∈ seg X) : u*r ≤ X^12 := by
    refine (Nat.mul_le_mul hux (in_seg.mp hr).2).trans ?_
    rw [← sq]
    exact Nat.pow_le_pow_right hpos (by decide)
  apply abs_le.mpr
  constructor
  · obtain ⟨r,hr,h⟩ := close_after_shift hp₀ M.add hu hX hx false hw hB hmean ha ha'
    have hr' := (in_seg.mp hr).1
    have ht := hu.trans_le (Nat.le_mul_of_pos_right _ hr')
    have hj := M.jump (u*r+1) (by omega) (Nat.succ_le_succ (hmul r hr))
    simp only [shift, if_true, Bool.false_eq_true, if_false, Nat.add_sub_cancel] at h hj
    have hh := M.approx hp₀ hr' (hux.trans ((Nat.le_self_pow (by decide : 12 ≠ 0) X).trans
      (Nat.le_succ _))) hu₀
    rw [← le_sub_iff_add_le] at h
    linarith [(abs_le.mp h).1, (abs_le.mp hh).2]
  · obtain ⟨r,hr,h⟩ := close_after_shift hp₀ M.add hu hX hx true hw hB hmean ha ha'
    have hr' := (in_seg.mp hr).1
    have ht := hu.trans_le (Nat.le_mul_of_pos_right _ hr')
    have hj := M.jump (u*r) ht ((hmul r hr).trans (Nat.le_succ _))
    have hh := M.approx hp₀ hr' (hux.trans ((Nat.le_self_pow (by decide : 12 ≠ 0) X).trans
      (Nat.le_succ _))) hu₀
    rw [← le_sub_iff_add_le] at h
    linarith [(abs_le.mp h).2, (abs_le.mp hh).1]

lemma Regime.cost (R : Regime F X t b L e D) : D ≤ log t := by
  have he := R.scale.he
  have ht := log_natCast_nonneg t
  have hb : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from le_trans (by decide) R.grid.wide)
  have hb₂ : (1:ℝ) ≤ (b:ℝ)^2 := one_le_pow₀ hb
  have h₀ : e ≤ 1 := by
    have hb₄ : (1:ℝ) ≤ (b:ℝ)^4 := one_le_pow₀ hb
    nlinarith [R.tiny]
  have hd := R.fit
  rw [R.grid.logx] at hd
  apply le_of_mul_le_mul_left _ (show 0 < (b:ℝ)^2 by linarith)
  linarith [mul_le_mul_of_nonneg_right h₀ (mul_nonneg (sq_nonneg (b:ℝ)) ht), R.model.cost,
    mul_nonneg (sq_nonneg (b:ℝ)) R.model.cost]

lemma Regime.uniform (R : Regime F X t b L e D) (A : Regular F X t b a)
    (hb : b = m^2) (hp₀ : p.Prime) (hu₀ : ∃ k : ℕ, u = p^(k+1)) (hu : 1 < u) (hx : 16 * log u ≤ log X) :
    |F u - a * log u| ≤ 300 * (m:ℝ)^3 * log t := by
  have ht := R.grid.large
  have hb' := R.grid.wide
  have hm : 1 ≤ m := by
    by_contra! h
    have : m = 0 := by omega
    simp [hb,this] at hb'
  have hz := R.grid.lt'
  have h₁ : (1:ℝ) ≤ (m:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hm)
  have h₂ : (4:ℝ) ≤ (b:ℝ)^2 := by
    have h : (2:ℝ) ≤ b := by exact_mod_cast hb'
    nlinarith
  have h₃ : 8 * (reserve + 23) ≤ log X := by
    rw [R.grid.logx]
    linarith [mul_le_mul_of_nonneg_right h₂ (log_natCast_nonneg t)]
  have ht' := mul_le_mul_of_nonneg_right h₁ (log_natCast_nonneg t)
  have ctrl := residual_ctrl (R.model.mono (show X ≤ X^12 + 1 from
    (Nat.le_self_pow (by decide) X).trans (Nat.le_succ _))).ctrl A.lo A.hi
  have h₄ : 7 ≤ 20 * (m:ℝ)^3 * log t := by linarith
  refine (pointwise hp₀ hu₀ R.model hu h₃ hx ctrl h₄ (R.residual_mean A hb) A.lo A.hi).trans ?_
  linarith [R.cost]

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open Filter

/- Fitting the parameters to a prescribed prime -/
lemma scale_eventually {b : ℕ} {e : ℝ} (hb : 2 ≤ b) (he : 0 < e) :
    ∃ L T : ℕ, 3 ≤ T ∧ ∀ t : ℕ, T ≤ t →
      Grid (t^(b*b)) t b ∧ Scale (t^(b*b)) t ((b:ℝ)^2) L e := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  let K := (b:ℝ)^2
  have hK : 1 ≤ K := by unfold K; nlinarith
  obtain ⟨L,hL⟩ := exists_nat_gt ((24 + 12 * K) / e^2)
  have hL' : 0 < (L:ℝ) := lt_trans (by positivity) hL
  have hL₁ : 1 ≤ L := Nat.cast_pos.mp hL'
  have small : (24 + 12 * K) / L ≤ e^2 := by
    rw [div_le_iff₀ hL']
    exact ((div_lt_iff₀ (by positivity)).mp hL).le.trans_eq (mul_comm _ _)
  have h₀ : 0 < 1 / ((L:ℝ) * (2*K)) := by positivity
  have h₁ := (Real.isLittleO_log_id_atTop.def h₀).filter_mono
    (show atTop ≤ (atTop : Filter ℝ) from le_rfl)
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlog := Real.tendsto_log_atTop.comp ht
  have h : ∀ᶠ t : ℕ in atTop, 3 ≤ t ∧ Grid (t^(b*b)) t b ∧
      Scale (t^(b*b)) t K L e := by
    filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop L,
      hlog.eventually_ge_atTop (2 * (reserve + 100)),
      hlog.eventually_ge_atTop (1000 * K * ((L:ℝ)+1) / e),
      ht.eventually h₁] with t h3 htl ht₁ ht₂ ht₃
    have G : Grid (t^(b*b)) t b := ⟨ht₁,by omega,hb,rfl⟩
    have hx : t ≤ t^(b*b) := Nat.le_self_pow (by positivity) t
    have lg : log (↑(t^(b*b):ℕ):ℝ) = K * log t := G.logx
    have h₄ : log t ≤ log (↑(t^(b*b):ℕ):ℝ) := log_le_log (by positivity) (by exact_mod_cast hx)
    refine ⟨h3,G,le_trans (by omega : 2 ≤ t) hx,by omega,hK,he,hL₁,htl.trans hx,lg.le,
      by linarith [G.lt'],small,?_,?_⟩
    · change ‖log (t:ℝ)‖ ≤ 1 / ((L:ℝ) * (2*K)) * ‖(t:ℝ)‖ at ht₃
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_natCast_nonneg _),
        abs_of_nonneg (Nat.cast_nonneg _)] at ht₃
      rw [lg]
      have ht' : (0:ℝ) < t := by positivity
      have hk' : (0:ℝ) < K := by linarith
      field_simp at ht₃ ⊢
      linarith
    · change 1000 * K * ((L:ℝ)+1) / e ≤ log t at ht₂
      rw [mul_comm e]
      exact (div_le_iff₀ he).mp (ht₂.trans h₄)
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  exact ⟨L,T,(hT T le_rfl).1,fun t ht ↦ (hT t ht).2⟩

lemma fit_window {T v k : ℕ} (hk : 1 ≤ k) (hT : 3 ≤ T) (hv : T^k ≤ v) :
    ∃ t : ℕ, T ≤ t ∧ v^16 ≤ t^k ∧ t^k ≤ v^32 := by
  have h : ∃ t : ℕ, v^16 ≤ t^k := ⟨_, Nat.le_self_pow (by omega : k ≠ 0) _⟩
  let t := Nat.find h
  have hl : v^16 ≤ t^k := Nat.find_spec h
  have ht : T ≤ t := (Nat.pow_le_pow_iff_left (by omega : k ≠ 0)).mp
    (hv.trans ((Nat.le_self_pow (by decide : 16 ≠ 0) _).trans hl))
  have hm : (t-1)^k < v^16 := lt_of_not_ge (Nat.find_min h (by change t-1 < t; omega))
  refine ⟨t, ht,hl,?_⟩
  have hh : t ≤ (t-1)^2 := by
    have ha : 2 ≤ t-1 := by omega
    nlinarith [Nat.sub_add_cancel (show 1 ≤ t by omega)]
  refine (Nat.pow_le_pow_left hh k).trans ?_
  rw [← pow_mul, Nat.mul_comm 2 k, pow_mul, show (32:ℕ) = 16*2 by decide, pow_mul]
  exact Nat.pow_le_pow_left hm.le _

lemma normal_params {m : ℕ} (hm : 2 ≤ m) :
    ∃ (e : ℝ) (L T : ℕ), 0 < e ∧ 200 * (↑(m^2:ℕ):ℝ)^4 * e ≤ 1 ∧ 3 ≤ T ∧
      ∀ v : ℕ, T^(m^2*m^2) ≤ v →
      ∃ t X : ℕ, Grid X t (m^2) ∧ Scale X t ((↑(m^2:ℕ):ℝ)^2) L e ∧
        v^16 ≤ X ∧ X ≤ v^32 := by
  let b := m^2
  have hb : 2 ≤ b := hm.trans (Nat.le_self_pow (by decide) _)
  let e := 1 / (200 * (b:ℝ)^4)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨L,T,hT,h⟩ := scale_eventually hb he
  refine ⟨e,L,T,he,?_,hT,?_⟩
  · change 200 * (b:ℝ)^4 * (1 / (200 * (b:ℝ)^4)) ≤ 1
    rw [← mul_div_assoc, mul_one, div_self (by positivity)]
  intro v hv
  obtain ⟨t,ht,hl,hu⟩ := fit_window (k:=b*b) (Nat.mul_pos (by omega) (by omega)) hT hv
  exact ⟨t,t^(b*b),(h t ht).1,(h t ht).2,hl,hu⟩

/- Binary descent and selection of a large prime slope -/
structure Rise (f : ℕ → ℝ) (C : ℝ) : Prop where
  add : LinearPowers f
  inc_le : ∀ p, Nat.Prime p → |inc f p| ≤ |f p|
  norm : inc f 2 = 0
  at_two : |f 2| ≤ C * log 2
  cost : 1 ≤ C
  rise : ∀ n : ℕ, 1 < n → f n ≤ f (n-1) + C * log n

variable {f : ℕ → ℝ} {C : ℝ}

lemma Rise.double (R : Rise f C) {r : ℕ} (hr : 0 < r) :
    |f (2*r) - f r| ≤ C * log 2 := by
  have hh := R.add.formula Nat.prime_two 0 hr
  rw [zero_add,pow_one,R.norm] at hh
  rw [hh]
  split
  · rw [show f 2 + f r + (0-f 2) - f r = 0 by ring,abs_zero]
    exact (abs_nonneg _).trans R.at_two
  · rw [add_zero, add_sub_cancel_right]
    exact R.at_two

lemma Rise.dyadic (R : Rise f C) (k n : ℕ) (hn : 0 < n) (hu : n ≤ 2^k) :
    |f n| ≤ 2 * C * log 2 * (k:ℝ)^2 := by
  have hc := R.cost
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  induction k generalizing n with
  | zero =>
    rw [show n = 1 by simp at hu; omega, R.add.one]
    simp
  | succ k ih =>
    rw [pow_succ] at hu
    have hle : 2 * C * log 2 * (k:ℝ)^2 + C * log 2 + C * ((↑(k+1:ℕ):ℝ) * log 2) ≤
        2 * C * log 2 * (↑(k+1:ℕ):ℝ)^2 := by
      push_cast
      linarith [mul_nonneg (mul_nonneg (show 0 ≤ C by linarith) hp.le)
        (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    by_cases h : n = 1
    · rw [h,R.add.one,abs_zero]
      positivity
    have logbd (m : ℕ) (hl : 0 < m) (hm : m ≤ 2^k * 2) :
        C * log m ≤ C * ((↑(k+1:ℕ):ℝ) * log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have he := log_le_log (Nat.cast_pos.mpr hl : (0:ℝ) < m)
        (Nat.cast_le.mpr (show m ≤ 2^(k+1) by rwa [pow_succ]))
      rw [log_nat_pow, Nat.cast_ofNat] at he
      exact he
    by_cases he : n = 2 * (n/2)
    · have hh := R.double (r:=n/2) (by omega)
      have hh' := abs_sub_le (f (2*(n/2))) (f (n/2)) 0
      rw [sub_zero,sub_zero,← show f n = f (2*(n/2)) from congrArg f he] at hh'
      rw [← show f n = f (2*(n/2)) from congrArg f he] at hh
      have hi := ih (n/2) (by omega) (by omega)
      linarith [mul_nonneg (show 0 ≤ C by linarith)
        (mul_nonneg (Nat.cast_nonneg (k+1) : (0:ℝ) ≤ (↑(k+1:ℕ):ℝ)) hp.le)]
    have low := R.rise n (by omega)
    have high := R.rise (n+1) (by omega)
    rw [show n-1 = 2 * (n/2) by omega] at low
    rw [Nat.add_sub_cancel, show n+1 = 2 * (n/2+1) by omega] at high
    have r₁ := (abs_le.mp (R.double (r:=n/2) (by omega))).2
    have r₂ := (abs_le.mp (R.double (r:=n/2+1) (by omega))).1
    have h₁ := (abs_le.mp (ih (n/2) (by omega) (by omega))).2
    have h₂ := (abs_le.mp (ih (n/2+1) (by omega) (by omega))).1
    rw [abs_le]
    constructor
    · linarith [logbd (2*(n/2+1)) (by omega) (by omega)]
    · linarith [logbd n hn hu]

lemma Rise.quadratic (R : Rise f C) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 < n → |f n| ≤ A * (log n)^2 := by
  have hc := R.cost
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨8 * C / log 2, by positivity, ?_⟩
  intro n hn
  let k := Nat.log 2 n
  have hn' : 0 < n := by omega
  have h₁ := log_le_log (by positivity : (0:ℝ) < (↑(2^k:ℕ):ℝ))
    (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hn'.ne'))
  rw [log_nat_pow, Nat.cast_ofNat] at h₁
  have h₂ : log 2 ≤ log n := log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ n from hn))
  have h₃ : ((↑(k+1:ℕ):ℝ) * log 2)^2 ≤ (2 * log n)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  refine (R.dyadic (k+1) n hn' (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ C)]

def incline (f : ℕ → ℝ) (n : ℕ) := |f n| / log n

lemma Rise.record (R : Rise f C) (large : ∀ B : ℝ, ∃ v : ℕ, v.Prime ∧ B < incline f v)
    {B : ℝ} (hB : 0 < B) (T : ℕ) :
    ∃ v : ℕ, v.Prime ∧ T ≤ v ∧ B < incline f v ∧
      ∀ w : ℕ, w.Prime → w ≤ v^400 → incline f w ≤ 1000 * incline f v := by
  obtain ⟨A,hA,ha⟩ := R.quadratic
  have crude (n : ℕ) (hn : 1 < n) : incline f n ≤ A * log n := by
    have hp := log_pos (Nat.one_lt_cast.mpr hn : (1:ℝ) < n)
    rw [incline, div_le_iff₀ hp, mul_assoc, ← sq]
    exact ha n hn
  let E := B + A * log T
  have he : B ≤ E := le_add_of_nonneg_right (mul_nonneg hA.le (log_natCast_nonneg T))
  let Q : ℕ → Prop := fun k ↦ ∃ v : ℕ, v.Prime ∧ E < incline f v ∧ 2 * A * log v ≤ k * incline f v
  have h : ∃ k, Q k := by
    obtain ⟨v,hv,h'⟩ := large E
    have hz : 0 < incline f v := by linarith
    obtain ⟨k,hk⟩ := exists_nat_gt (2 * A * log v / incline f v)
    exact ⟨k,v,hv,h',((div_lt_iff₀ hz).mp hk).le⟩
  classical
  let k := Nat.find h
  obtain ⟨v,hv,h₁,h₂⟩ := show Q k from Nat.find_spec h
  have hvo := hv.one_lt
  have htv : T ≤ v := by
    by_contra! h'
    have hz := log_le_log (Nat.cast_pos.mpr (show 0 < v by omega) : (0:ℝ) < v)
      (Nat.cast_le.mpr h'.le)
    unfold E at h₁
    linarith [crude v hvo, mul_le_mul_of_nonneg_left hz hA.le]
  have h₃ : 0 < incline f v := by linarith
  have hk : 2 ≤ k := by
    have h' : (2:ℝ) ≤ k := by
      apply le_of_mul_le_mul_right _ h₃
      linarith [crude v hvo]
    exact_mod_cast h'
  refine ⟨v,hv,htv,by linarith,?_⟩
  intro w hw hwu
  by_contra! h'
  have hm : ¬ Q (k-1) := Nat.find_min h (show k-1 < k by omega)
  apply hm
  refine ⟨w,hw,by linarith,?_⟩
  have hl := log_le_log (Nat.cast_pos.mpr hw.pos : (0:ℝ) < w)
    (Nat.cast_le.mpr hwu)
  rw [log_nat_pow, Nat.cast_ofNat] at hl
  have h₄ : (k:ℝ) ≤ 2 * (↑(k-1:ℕ):ℝ) := by exact_mod_cast (show k ≤ 2*(k-1) by omega)
  linarith [mul_le_mul_of_nonneg_left hl hA.le,
    mul_le_mul_of_nonneg_right h₄ h₃.le,
    mul_le_mul_of_nonneg_left h'.le (Nat.cast_nonneg (k-1) : (0:ℝ) ≤ (↑(k-1:ℕ):ℝ)),
    mul_nonneg (Nat.cast_nonneg (k-1) : (0:ℝ) ≤ (↑(k-1:ℕ):ℝ)) h₃.le]

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

/- Normalization on a polynomial range -/
def normalize (f : ℕ → ℝ) (M : ℝ) (n : ℕ) : ℝ := (log n + f n / M) / 2

variable {f : ℕ → ℝ} {C M e D : ℝ} {X t b L m v : ℕ}

lemma inc_normalize (f : ℕ → ℝ) (M : ℝ) (p : ℕ) :
    inc (normalize f M) p = (log p + inc f p / M) / 2 := by
  unfold inc normalize
  rw [log_nat_pow,Nat.cast_ofNat]
  ring

lemma normalize_powers (h : LinearPowers f) (M : ℝ) : LinearPowers (normalize f M) := by
  constructor
  · intro x y hx hy hc
    unfold normalize
    rw [h.cop x y hx hy hc,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    ring
  · intro p hp k
    rw [inc_normalize,normalize,normalize,log_nat_pow,h.power p hp]
    push_cast; ring

lemma Rise.model (R : Rise f C) (hM : 0 < M) (hX : 2 ≤ X)
    (h : ∀ p : ℕ, p.Prime → p ≤ X^12+1 → incline f p ≤ M) :
    Model (normalize f M) (X^12+1) (1 + 13*C/M * log X) true := by
  have hc := R.cost
  have hl := log_natCast_nonneg X
  constructor
  · exact normalize_powers R.add M
  · intro p hp hu
    have hpos := log_pos (Nat.one_lt_cast.mpr hp.one_lt : (1:ℝ) < p)
    have h₁ := (div_le_iff₀ hpos).mp (h p hp hu)
    obtain ⟨h₂,h₃⟩ := abs_le.mp h₁
    unfold normalize
    constructor <;> field_simp <;> linarith
  · intro p hp hu
    have hpos := log_pos (Nat.one_lt_cast.mpr hp.one_lt : (1:ℝ) < p)
    have h₁ := (div_le_iff₀ hpos).mp (h p hp hu)
    obtain ⟨h₂,h₃⟩ := abs_le.mp ((R.inc_le p hp).trans h₁)
    rw [inc_normalize]
    constructor <;> field_simp <;> linarith
  · positivity
  · intro n hn hu
    have h₁ := (abs_le.mp (shift_log hn true)).1
    have hx : X^12 + 1 ≤ X^13 := by
      have ha : 1 ≤ X^12 := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ]
      nlinarith
    have hl' := log_le_log (Nat.cast_pos.mpr (show 0 < n by omega) : (0:ℝ) < n)
      (Nat.cast_le.mpr (hu.trans hx))
    rw [log_nat_pow, Nat.cast_ofNat] at hl'
    have h₂ := (R.rise _ hn).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hl' (by linarith : 0 ≤ C)) _)
    have h₃ := div_le_div_of_nonneg_right h₂ hM.le
    change log (↑(n-1:ℕ):ℝ) - log n ≥ -1 at h₁
    unfold normalize
    change (log n + f n / M) / 2 ≤
      (log (↑(n-1:ℕ):ℝ) + f (n-1) / M) / 2 + (1 + 13*C/M * log X)
    have h₄ : 0 ≤ C * log X / M := by positivity
    simp only [div_eq_mul_inv] at h₃ h₄ ⊢
    linarith

lemma Rise.regime (R : Rise f C) (hM : 0 < M)
    (G : Grid X t b) (S : Scale X t ((b:ℝ)^2) L e) (he : 200 * (b:ℝ)^4 * e ≤ 1)
    (hMC : 52 * (b:ℝ)^2 * C ≤ e * M)
    (h : ∀ p : ℕ, p.Prime → p ≤ X^12+1 → incline f p ≤ M) :
    Regime (normalize f M) X t b L e (1 + 13*C/M * log X) := by
  refine ⟨G,S,R.model hM S.hx h,?_,he⟩
  have h₁ : 52 * (b:ℝ)^2 * C / M ≤ e := (div_le_iff₀ hM).mpr hMC
  have h₂ := mul_le_mul_of_nonneg_right h₁ (log_natCast_nonneg X)
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith [S.allow, sq_nonneg (b:ℝ)]

lemma pow_comparison (hv : 1 < v) :
    ∃ k : ℕ, 1 < 2^k ∧ 2^k ≤ v ∧ log v ≤ 2 * log (↑(2^k:ℕ):ℝ) := by
  let k := Nat.log 2 v
  have h : v < 2^k * 2 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) v
  have h₁ : 1 < 2^k := by omega
  refine ⟨k,h₁,Nat.pow_log_le_self 2 (by omega),?_⟩
  have h₂ : v ≤ (2^k)^2 := by nlinarith
  have h₃ := log_le_log (Nat.cast_pos.mpr (show 0 < v by omega) : (0:ℝ) < v) (Nat.cast_le.mpr h₂)
  rw [log_nat_pow, Nat.cast_ofNat] at h₃
  exact h₃

lemma norm_incline (hv : 1 < v) (hr : 0 < incline f v) :
    |normalize f (1000 * incline f v) v - log v / 2| = log v / 2000 := by
  have hl := log_pos (Nat.one_lt_cast.mpr hv : (1:ℝ) < v)
  unfold normalize
  rw [show (log v + f v / (1000 * incline f v)) / 2 - log v / 2 =
      f v / (2000 * incline f v) by ring, abs_div, abs_of_pos (by positivity :
        0 < 2000 * incline f v)]
  rw [div_eq_iff (by positivity)]
  unfold incline
  field_simp

lemma Regime.impossible (R : Regime (normalize f (1000 * incline f v)) X t b L e D)
    (h : Rise f C) (hv₀ : v.Prime) (hr : 0 < incline f v)
    (h₁ : v^16 ≤ X) (h₂ : X ≤ v^32)
    (hb : b = m^2) (hm : 100000000 ≤ m) : False := by
  have hv := hv₀.one_lt
  obtain ⟨a,A⟩ := R.slope
  obtain ⟨k,hk,hkv,hvk⟩ := pow_comparison hv
  have hpos := R.grid.xpos
  have hv' : 0 < v := by omega
  have h₃ := log_le_log (by positivity : (0:ℝ) < (↑(v^16:ℕ):ℝ)) (Nat.cast_le.mpr h₁)
  have h₄ := log_le_log (by positivity : (0:ℝ) < X) (Nat.cast_le.mpr h₂)
  rw [log_nat_pow, Nat.cast_ofNat] at h₃ h₄
  have h₅ := log_le_log (by positivity : (0:ℝ) < (↑(2^k:ℕ):ℝ)) (Nat.cast_le.mpr hkv)
  have h₆ := R.uniform A hb hv₀ ⟨0,by simp⟩ hv h₃
  have he : ∃ j : ℕ, (2:ℕ)^k = 2^(j+1) := by
    cases k with
    | zero => simp at hk
    | succ j => exact ⟨j,rfl⟩
  have h₇ := R.uniform A hb Nat.prime_two he hk (by linarith)
  have h₈ : |normalize f (1000 * incline f v) (2^k) - log (↑(2^k:ℕ):ℝ) / 2| ≤ 1 := by
    have hx := R.scale.hx
    have h2 : 2 ≤ X^12+1 := le_trans hx ((Nat.le_self_pow (by decide) _).trans (Nat.le_succ _))
    obtain ⟨ha,hc⟩ := R.model.prime 2 Nat.prime_two h2
    unfold normalize at *
    rw [Nat.cast_ofNat] at ha hc
    obtain ⟨j,hj⟩ := he
    rw [hj, h.add.power 2 Nat.prime_two j, h.norm, mul_zero, add_zero]
    rw [abs_le]
    constructor <;> linarith [log_two_lt_d9]
  have h₉ : |log (↑(2^k:ℕ):ℝ) / 2 - a * log (↑(2^k:ℕ):ℝ)| ≤
      300 * (m:ℝ)^3 * log t + 1 :=
    (abs_sub_le _ (normalize f (1000 * incline f v) (2^k)) _).trans
      (by rw [abs_sub_comm _ (normalize f (1000 * incline f v) (2^k)),add_comm]
          exact add_le_add h₇ h₈)
  rw [show log (↑(2^k:ℕ):ℝ) / 2 - a * log (↑(2^k:ℕ):ℝ) =
    (1/2 - a) * log (↑(2^k:ℕ):ℝ) by ring, abs_mul,
    abs_of_nonneg (log_natCast_nonneg _)] at h₉
  have h₁₀ : |a * log v - log v / 2| ≤ 600 * (m:ℝ)^3 * log t + 2 := by
    rw [show a * log v - log v / 2 = -(1/2-a)*log v by ring, abs_mul, abs_neg,
      abs_of_nonneg (log_natCast_nonneg _)]
    linarith [mul_le_mul_of_nonneg_left hvk (abs_nonneg ((1:ℝ)/2-a))]
  have hh := abs_sub_le (normalize f (1000 * incline f v) v) (a * log v) (log v / 2)
  rw [norm_incline hv hr] at hh
  have htop := R.grid.logx
  rw [hb, Nat.cast_pow] at htop
  have hz := R.grid.lt'
  have hm' : (100000000:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < (m:ℝ)^3 * log t := by positivity
  have hlb : 1 ≤ (m:ℝ)^3 := one_le_pow₀ (by linarith)
  linarith [mul_le_mul_of_nonneg_right hm' ht.le,
    mul_le_mul_of_nonneg_right hlb (log_natCast_nonneg t)]

lemma Rise.no_steep (R : Rise f C) (large : ∀ B : ℝ, ∃ v : ℕ, v.Prime ∧ B < incline f v)
    (m : ℕ) (hm : 100000000 ≤ m) : False := by
  obtain ⟨e,L,T,he,htiny,hT,h⟩ := normal_params (m:=m) (by omega)
  let b := m^2
  have hb : 2 ≤ b := le_trans (by omega : 2 ≤ m) (Nat.le_self_pow (by decide) _)
  have hC := R.cost
  have hB : 0 < 52 * (b:ℝ)^2 * C / e := by positivity
  obtain ⟨v,hv,hvT,hr,hr'⟩ := R.record large hB (T^(b*b))
  obtain ⟨t,X,G,S,h₁,h₂⟩ := h v hvT
  have hrpos := hB.trans hr
  have hmn : 0 < 1000 * incline f v := by positivity
  have hmc : 52 * (b:ℝ)^2 * C ≤ e * (1000 * incline f v) := by
    linarith [(div_lt_iff₀ he).mp hr,mul_pos he hrpos]
  have hux : X^12 + 1 ≤ v^400 := by
    have hx := Nat.pow_le_pow_left h₂ 12
    rw [← pow_mul] at hx
    have hp : 1 < v := hv.one_lt
    apply Nat.lt_of_le_of_lt hx
    apply Nat.pow_lt_pow_right hp
    decide
  have hbound : ∀ p : ℕ, p.Prime → p ≤ X^12+1 → incline f p ≤ 1000 * incline f v :=
    fun p hp hpu ↦ hr' p hp (hpu.trans hux)
  have r := R.regime hmn G S htiny hmc hbound
  exact r.impossible R hv hrpos h₁ h₂ rfl hm

lemma Rise.bounded (R : Rise f C) : ∃ B : ℝ, ∀ v : ℕ, v.Prime → incline f v ≤ B := by
  by_contra! h
  exact R.no_steep h 100000000 le_rfl

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open Filter

/-- The models are imposed only at positive powers. -/
def Powers (f : ℕ → ℝ) : Prop :=
    (∀ k p : ℕ, 0 < k → p.Prime → f (p^k) = f p) ∨
    (∀ k p : ℕ, 0 < k → p.Prime → f (p^k) = k * f p)

/- Removing the trend along powers of two -/
def subtractLog (f : ℕ → ℝ) (z : ℝ) (n : ℕ) : ℝ := f n - z * log n

lemma center_model {f : ℕ → ℝ} (hf : CopAdd f) (h : Powers f) :
    ∃ z : ℝ, let g := subtractLog f z
             LinearPowers g ∧ inc g 2 = 0 ∧ ∀ p, Nat.Prime p → |inc g p| ≤ |g p| := by
  rcases h with h|h
  · refine ⟨0,?_⟩
    have he : subtractLog f 0 = f := by ext n; simp [subtractLog]
    rw [he]
    have hi (p : ℕ) (hp : p.Prime) : inc f p = 0 := by
      rw [inc,h 2 p (by decide) hp,sub_self]
    refine ⟨⟨hf,?_⟩,hi 2 Nat.prime_two,fun p hp ↦ ?_⟩
    · intro p hp k
      rw [h _ _ (by omega) hp,hi p hp,mul_zero,add_zero]
    · rw [hi p hp,abs_zero]
      exact abs_nonneg _
  · let z := f 2 / log 2
    let g := subtractLog f z
    have pow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : g (p^k) = k * g p := by
      unfold g subtractLog
      rw [h k p hk hp,log_nat_pow]
      ring
    have hi (p : ℕ) (hp : p.Prime) : inc g p = g p := by
      rw [inc,pow p 2 hp (by decide),Nat.cast_ofNat]
      ring
    refine ⟨z,⟨?_,?_⟩,?_,?_⟩
    · intro x y hx hy hxy
      unfold subtractLog
      rw [hf x y hx hy hxy,Nat.cast_mul,log_mul (by positivity) (by positivity)]
      ring
    · intro p hp k
      change g (p^(k+1)) = g p + k * inc g p
      rw [pow p _ hp (by omega),hi p hp]
      push_cast; ring
    · change inc g 2 = 0
      rw [hi 2 Nat.prime_two]
      unfold g subtractLog z
      rw [Nat.cast_ofNat,div_mul_cancel₀ _ (log_pos (show (1:ℝ) < 2 by norm_num)).ne',sub_self]
    · intro p hp
      change |inc g p| ≤ |g p|
      rw [hi p hp]

theorem logarithmic {f : ℕ → ℝ} (hf : CopAdd f) (hpow : Powers f)
    (bd : ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, 1 < n → f n ≤ f (n-1) + B * log n) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℕ, Nat.Prime p → |f p| ≤ B * log p := by
  obtain ⟨C,hC,h⟩ := bd
  obtain ⟨z,hf',hn,hi⟩ := center_model hf hpow
  let g := subtractLog f z
  let D := C + |z| + |g 2| / log 2
  have h₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have hd : C + |z| ≤ D := le_add_of_nonneg_right (by positivity)
  have hd₁ : 1 ≤ D := by linarith [abs_nonneg z]
  have R : Rise g D := by
    refine ⟨hf',hi,hn,?_,hd₁,?_⟩
    · rw [← div_le_iff₀ h₂]
      exact le_add_of_nonneg_left (by positivity)
    · intro n hn'
      have hx : 0 < n-1 := by omega
      have hδ : 0 ≤ log n - log (↑(n-1:ℕ):ℝ) := sub_nonneg.mpr
        (log_le_log (by positivity) (by exact_mod_cast Nat.sub_le n 1))
      have h₁ := mul_le_mul_of_nonneg_right (neg_abs_le z) hδ
      have h₃ := mul_nonneg (abs_nonneg z) (log_natCast_nonneg (n-1))
      unfold g subtractLog
      linarith [h n hn',mul_le_mul_of_nonneg_right hd (log_natCast_nonneg n)]
  obtain ⟨B,hB⟩ := R.bounded
  refine ⟨|B| + |z|,by positivity,fun p hp ↦ ?_⟩
  have hpos := log_pos (Nat.one_lt_cast.mpr hp.one_lt : (1:ℝ) < p)
  have hh := (div_le_iff₀ hpos).mp (hB p hp)
  obtain ⟨ha,hb⟩ := abs_le.mp hh
  unfold g subtractLog at ha hb
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_right (neg_abs_le z) hpos.le,
    mul_le_mul_of_nonneg_right (le_abs_self z) hpos.le,
    mul_le_mul_of_nonneg_right (le_abs_self B) hpos.le]

lemma Powers.bound {f : ℕ → ℝ} (hpow : Powers f) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ p : ℕ, Nat.Prime p → |f p| ≤ B * log p) {p k : ℕ} (hp : Nat.Prime p)
    (hk : 0 < k) : f (p^k) / log (p^k : ℝ) ≤ B := by
  have hpos := log_pos (Nat.one_lt_cast.mpr hp.one_lt : (1:ℝ) < p)
  rw [Real.log_pow, div_le_iff₀ (by positivity)]
  have h₁ := (le_abs_self _).trans (h p hp)
  rcases hpow with hh|hh
  · rw [hh k p hk hp]
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k from hk)
    linarith [mul_le_mul_of_nonneg_right hk' (mul_nonneg hB hpos.le)]
  · rw [hh k p hk hp]
    linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

end PrimeSlope897

open Finset Real
namespace PrimeSlope897

open Filter

/- Passage to extended-real upper limits -/
lemma from_limsup (f : ℕ → ℝ)
    (hd : limsup (fun n : ℕ ↦ ((f (n+1) - f n) / log n : EReal)) atTop ≠ ⊤) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, 1 < n → f n ≤ f (n-1) + B * log n := by
  obtain ⟨a,ha,-⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hd)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt ha)
  let r : ℕ → ℝ := fun n ↦ (f n - f (n-1)) / log n
  obtain ⟨x,_,hx⟩ := exists_max_image (seg (N+2)) r ⟨1, by simp⟩
  let B := max 1 (max a (r x))
  have hB : 1 ≤ B := le_max_left _ _
  refine ⟨B,hB,?_⟩
  intro n hn
  have hpos := Real.log_pos (Nat.one_lt_cast.mpr hn : (1:ℝ) < n)
  by_cases h : n ≤ N+2
  · have hh : r n ≤ B := (hx _ (in_seg.mpr ⟨by omega,h⟩)).trans
      ((le_max_right a (r x)).trans (le_max_right _ _))
    have hv := (div_le_iff₀ hpos).mp hh
    linarith
  have hh := hN (n-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), ← EReal.coe_sub, ← EReal.coe_div,
    EReal.coe_lt_coe_iff] at hh
  have haB : a ≤ B := (le_max_left a (r x)).trans (le_max_right _ _)
  have hp := log_pos (Nat.one_lt_cast.mpr (show 1 < n-1 by omega) :
    (1:ℝ) < (↑(n-1:ℕ):ℝ))
  have ht := (div_lt_iff₀ hp).mp (hh.trans_le haB)
  have hl := log_le_log (Nat.cast_pos.mpr (show 0 < n-1 by omega) : (0:ℝ) < (↑(n-1:ℕ):ℝ))
    (Nat.cast_le.mpr (Nat.sub_le n 1))
  linarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ B by linarith)]

theorem growth (f : ℕ → ℝ) (hf : CopAdd f) (hpowers : Powers f)
    (hs : (atTop ⊓ principal {(p,_k) : ℕ × ℕ | p.Prime}).limsup
      (fun (p,k) ↦ (f (p^k) / log (p^k : ℝ) : EReal)) = ⊤) :
    limsup (fun n : ℕ ↦ ((f (n+1) - f n) / log n : EReal)) atTop = ⊤ := by
  by_contra hd
  obtain ⟨B,hpos,hB⟩ := logarithmic hf hpowers (from_limsup f hd)
  apply (EReal.coe_lt_top B).not_ge
  rw [← hs]
  refine limsup_le_of_le (h:=?_)
  rw [eventually_inf_principal]
  refine eventually_atTop.mpr ⟨(2,1),?_⟩
  rintro ⟨p,k⟩ hpk hp
  change p.Prime at hp
  have hk : 1 ≤ k := hpk.2
  change (↑(f (p^k)) : EReal) / ↑(log (p^k : ℝ)) ≤ ↑B
  rw [← EReal.coe_div, EReal.coe_le_coe_iff]
  exact hpowers.bound hpos hB hp hk

end PrimeSlope897

theorem OMA.solution : type_of% @Erdos897.erdos_897.variants.parts.i := by
  intro f hadd hlim hp
  have hf : PrimeSlope897.CopAdd f := fun a b ha hb ↦ hadd a ha b hb
  apply PrimeSlope897.growth f hf _ hlim
  rcases hp with hp|hp
  · exact Or.inl fun k p _ ↦ hp k p
  · exact Or.inr fun k p _ ↦ hp k p
