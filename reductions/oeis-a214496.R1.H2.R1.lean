import OMAReductions.R_oeis_a214496_R1

/-!
# A214496 via a complementary Möbius correlation

Credit: @Falcury

Take Q = 3^N with N fixed, X = D^4 and
S = {y ≤ X : y-2 prime, y = 1 mod Q}. Expand the upper von Mangoldt
weight exactly. The d ≤ D contribution separates into a scalar Möbius
sum (H1) and a signed progression error (H2). The complementary sum
(H3) has variables d > D, m ≤ X/d, md-2 prime. Only the lower member
is tested for primality in all three inputs. Proper prime powers are
removed using the unconditional Chebyshev bound in Mathlib.

H1 is motivated by the derivative at zero of the Euler product over
p ≥ 5 of (1 - 1/((p-1)p^s)). The predicted limit of the sum is
3 times the product of (1-1/(p-1)^2) over p ≥ 5. H2 is motivated by
prime distribution at level 1/4 with Q fixed. For d coprime to 6 the
lower prime is in one reduced class modulo Qd. The other d give no
contribution apart from a possible prime 2. H3 is the difficult parity
estimate. No cancellation of this strength is claimed here.

The power Q need only be chosen after the requested exponent n is
known. Taking N = 2n+1 makes the centre automatically larger than 3^(2n).
-/

namespace OMA.R_oeis_a214496_R1_H2_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction

private lemma convolution (S : Finset ℕ) (X : ℕ) (hS : S ⊆ Ioc 0 X) :
    (∑ y ∈ S, vonMangoldt y) =
      -∑ d ∈ Ioc 0 X, (moebius d : ℝ) * Real.log d * ((S.filter (d ∣ ·)).card : ℝ) := by
  let f (d : ℕ) := (moebius d : ℝ) * Real.log d
  have one (y : ℕ) (hy : y ∈ S) :
      vonMangoldt y = -∑ d ∈ Ioc 0 X, if d ∣ y then f d else 0 := by
    have h := mem_Ioc.mp (hS hy)
    have he : (Ioc 0 X).filter (· ∣ y) = y.divisors := by
      ext d
      simp only [mem_filter,mem_Ioc,Nat.mem_divisors]
      exact ⟨fun hd => ⟨hd.2,h.1.ne'⟩,fun hd =>
        ⟨⟨Nat.pos_of_dvd_of_pos hd.1 h.1,(Nat.le_of_dvd h.1 hd.1).trans h.2⟩,hd.1⟩⟩
    rw [← sum_filter, he]
    simpa [f,log_apply] using (neg_eq_iff_eq_neg.mpr (sum_moebius_mul_log_eq (n := y))).symm
  rw [sum_congr rfl one,sum_neg_distrib,sum_comm]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

private lemma count_blocks (S : Finset ℕ) (X d : ℕ) (hS : S ⊆ Ioc 0 X) (hd : 0 < d) :
    (S.filter (d ∣ ·)).card = ((Ioc 0 (X/d)).filter (fun m => d*m ∈ S)).card := by
  symm
  apply card_bij (fun m _ => d*m)
  · intro m hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).2,dvd_mul_right _ _⟩
  · intro m _ n _ he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro y hy
    obtain ⟨hy,⟨m,rfl⟩⟩ := mem_filter.mp hy
    have h := mem_Ioc.mp (hS hy)
    exact ⟨m,mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left h.1,
      (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact h.2)⟩,hy⟩,rfl⟩

private lemma extract (S : Finset ℕ) (X : ℕ) (hx : 1 ≤ X) (hS : S ⊆ Ioc 0 X)
    (h : 2 * Real.sqrt X * Real.log X < ∑ y ∈ S, vonMangoldt y) :
    ∃ y ∈ S, Nat.Prime y := by
  by_contra! hn
  have sub : S ⊆ (Ioc 0 ⌊(X : ℝ)⌋₊).filter (fun y => ¬ Nat.Prime y) := by
    intro y hy
    exact mem_filter.mpr ⟨by simpa using hS hy,hn y hy⟩
  apply h.not_ge
  refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
  rw [← Chebyshev.psi_sub_theta_eq_sum_not_prime]
  exact Chebyshev.psi_sub_theta_le (by exact_mod_cast hx)

private lemma descend (n y : ℕ) (hy : Nat.Prime y) (hp : Nat.Prime (y-2))
    (h : 3^(2*n+1) ∣ y-1) :
    ∃ k : ℕ, 0 < k ∧ Nat.Prime ((3^n+k)*3^n-1) ∧ Nat.Prime ((3^n+k)*3^n+1) := by
  have hy2 := hp.two_le
  obtain ⟨a,ha⟩ := h
  have ha0 : 0 < a := Nat.pos_of_mul_pos_left (ha ▸ (show 0 < y-1 by omega))
  have hg : 3^n < 3^n * (3*a) := by
    exact lt_mul_of_one_lt_right (by positivity) (by omega)
  refine ⟨3^n * (3*a) - 3^n,by omega,?_⟩
  have he : (3^n + (3^n * (3*a) - 3^n))*3^n = y-1 := by
    rw [Nat.add_sub_of_le hg.le,ha,pow_succ,two_mul,pow_add]
    ring
  rw [he,Nat.sub_sub,Nat.sub_add_cancel (by omega : 1 ≤ y)]
  exact ⟨hp,hy⟩

/-- Scalar main term. -/
def H1 : Prop := ∃ D₀ : ℕ, ∀ D ≥ D₀,
  1 ≤ ∑ d ∈ Ioc 0 D, -((moebius d : ℝ) * Real.log d) *
      (if d.Coprime 6 then (1:ℝ) / Nat.totient d else 0)

/-- At fixed modulus, count the base primes and control the signed error
in their progressions for d up to X^(1/4). -/
def H2 : Prop := ∀ N : ℕ, 0 < N → ∃ D₀ : ℕ, ∀ D ≥ D₀,
  let X := D^4
  let S := (Ioc 0 X).filter (fun y => Nat.Prime (y-2) ∧ 3^N ∣ y-1)
  8 * Real.sqrt X * Real.log X < (S.card : ℝ) ∧
  (∑ d ∈ Ioc 0 D, (moebius d : ℝ) * Real.log d *
    (((S.filter (d ∣ ·)).card : ℝ) - S.card *
      (if d.Coprime 6 then (1:ℝ) / Nat.totient d else 0))) ≤ (S.card : ℝ) / 4

/-- One-sided complementary correlation at arbitrarily large scales.
Neither the large variable nor the cofactor is required to be prime. -/
def H3 : Prop := ∀ N : ℕ, 0 < N → ∀ B : ℕ, ∃ D ≥ B,
  let X := D^4
  (∑ d ∈ Ioc D X, (moebius d : ℝ) * Real.log d *
    (((Ioc 0 (X/d)).filter (fun m => Nat.Prime (d*m-2) ∧ 3^N ∣ d*m-1)).card : ℝ)) ≤
    (((Ioc 0 X).filter (fun y => Nat.Prime (y-2) ∧ 3^N ∣ y-1)).card : ℝ) / 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a214496_R1.H2 := by
  intro h₁ h₂ h₃ n _ _
  let N := 2*n+1
  have hN : 0 < N := by unfold N; omega
  obtain ⟨A,hA⟩ := h₁
  obtain ⟨B,hB⟩ := h₂ N hN
  obtain ⟨D,hD,hC⟩ := h₃ N hN (max (max A B) 1)
  let X := D^4
  let S := (Ioc 0 X).filter (fun y => Nat.Prime (y-2) ∧ 3^N ∣ y-1)
  let L (d : ℕ) := (moebius d : ℝ) * Real.log d
  let R (d : ℕ) := if d.Coprime 6 then (1:ℝ) / Nat.totient d else 0
  let F (d : ℕ) := L d * ((S.filter (d ∣ ·)).card : ℝ)
  have hd : 1 ≤ D := by omega
  have hx : D ≤ X := Nat.le_self_pow (by decide : 4 ≠ 0) D
  have sub : S ⊆ Ioc 0 X := filter_subset _ _
  obtain ⟨hsize,herr⟩ := hB D (by omega)
  have upper : (∑ d ∈ Ioc D X, F d) ≤ (S.card : ℝ)/2 := by
    refine le_trans (le_of_eq ?_) hC
    refine sum_congr rfl fun d hd' => ?_
    have hd0 := lt_trans (show 0 < D by omega) (mem_Ioc.mp hd').1
    unfold F
    rw [count_blocks S X d sub hd0]
    congr 3
    ext m
    simp only [S,mem_filter]
    refine and_congr_right fun hm => ?_
    have hmx : d*m ∈ Ioc 0 X := mem_Ioc.mpr ⟨Nat.mul_pos hd0 (mem_Ioc.mp hm).1,
      by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd0).mp (mem_Ioc.mp hm).2⟩
    exact and_iff_right hmx
  have low : (∑ d ∈ Ioc 0 D, F d) ≤ (S.card : ℝ)/4 - S.card := by
    let W := ∑ d ∈ Ioc 0 D, -(L d) * R d
    have hW : 1 ≤ W := hA D (by omega)
    have hmul := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg (α := ℝ) S.card)
    have he : (∑ d ∈ Ioc 0 D, L d * (((S.filter (d ∣ ·)).card : ℝ) - S.card * R d)) =
        (∑ d ∈ Ioc 0 D, F d) + S.card * W := by
      unfold W
      rw [mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      unfold F
      ring
    have hle : (∑ d ∈ Ioc 0 D, F d) + S.card * W ≤ (S.card : ℝ)/4 := he ▸ herr
    linarith
  have gt : 2 * Real.sqrt X * Real.log X < ∑ y ∈ S, vonMangoldt y := by
    rw [convolution S X sub]
    change _ < -∑ d ∈ Ioc 0 X, F d
    rw [← sum_Ioc_consecutive F (Nat.zero_le D) hx]
    change 8 * Real.sqrt X * Real.log X < (S.card : ℝ) at hsize
    linarith
  obtain ⟨y,hy,hp⟩ := extract S X (hd.trans hx) sub gt
  exact descend n y hp (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2

end OMA.R_oeis_a214496_R1_H2_R1
