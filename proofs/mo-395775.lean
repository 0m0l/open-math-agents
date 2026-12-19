import OMAStatements.S_mo_395775
import Mathlib

-- Problem: mo-395775
-- Upstream: https://mathoverflow.net/questions/395775
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux395775

theorem even_weight {σ : Type} (w : σ → ℕ) (hw : ∀ s, Even (w s)) (m : σ →₀ ℕ) :
    Even (Finsupp.weight w m) := by
  rw [Finsupp.weight_apply, even_iff_two_dvd, Finsupp.sum]
  apply Finset.dvd_sum
  intro i _
  have := (even_iff_two_dvd).1 (hw i)
  simpa using Dvd.dvd.mul_left this (m i)

theorem dpow (p : ℕ) (A : Type) [Ring A] [Algebra (ZMod p) A]
    (𝒜 : ℕ → Submodule (ZMod p) A) [GradedAlgebra 𝒜]
    (d : A →ₗ[ZMod p] A)
    (hd : ∀ n, ∀ a ∈ 𝒜 n, d a ∈ 𝒜 (n + 1))
    (hL : ∀ i, ∀ a ∈ 𝒜 i, ∀ b, d (a * b) = d a * b + (-1) ^ i * (a * d b))
    (hc : ∀ i j, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, a * b = (-1) ^ (i * j) * (b * a))
    (n : ℕ) (hn : Even n) (a : A) (ha : a ∈ 𝒜 n) (k : ℕ) :
    d (a ^ (k + 1)) = ((k + 1 : ℕ) : A) * (a ^ k * d a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : a ^ (k + 1) ∈ 𝒜 ((k + 1) • n) := SetLike.pow_mem_graded (k + 1) ha
    have h1 : d a * a ^ (k + 1) = a ^ (k + 1) * d a := by
      rw [hc (n + 1) ((k + 1) • n) (d a) (hd n a ha) _ hpow]
      have : Even ((n + 1) * ((k + 1) • n)) := by
        rw [smul_eq_mul]
        exact (hn.mul_left (k + 1)).mul_left (n + 1)
      rw [this.neg_one_pow, one_mul]
    rw [pow_succ' a (k + 1), hL n a ha, ih, hn.neg_one_pow, one_mul, h1]
    have h2 : a * (((k + 1 : ℕ) : A) * (a ^ k * d a)) = ((k + 1 : ℕ) : A) * (a ^ (k + 1) * d a) := by
      rw [← mul_assoc, ← (Nat.cast_commute (k + 1) a).eq, mul_assoc, ← mul_assoc a, ← pow_succ']
    rw [h2, Nat.cast_succ (k + 1)]
    noncomm_ring

end OMA.Aux395775

theorem OMA.solution : type_of% @OMA.S_mo_395775.main := by
  intro p _ A _ _ 𝒜 _ d hd _ hL hc hac σ w hw f hf hfd n hn a ha
  have hp : p.Prime := Fact.out
  rcases Nat.even_or_odd n with he | ho
  · have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
    have hdp : d (a ^ p) = 0 := by
      have := OMA.Aux395775.dpow p A 𝒜 d hd hL hc n he a ha (p - 1)
      rw [hp1] at this
      rw [this]
      have hz : ((p : ℕ) : A) = 0 := by
        rw [← map_natCast (algebraMap (ZMod p) A) p, ZMod.natCast_self, map_zero]
      rw [hz, zero_mul]
    have hpow : a ^ p ∈ 𝒜 (p • n) := SetLike.pow_mem_graded p ha
    have hpos : 0 < p • n := by
      rw [smul_eq_mul]
      exact Nat.mul_pos hp.pos hn
    obtain ⟨b, _, hb⟩ := hac (p • n) hpos (a ^ p) hpow hdp
    have : f a ^ p = 0 := by
      rw [← map_pow, ← hb, hfd]
    exact (pow_eq_zero_iff hp.ne_zero).1 this
  · by_contra hne
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hne
    have h := hf n a ha hm
    have := OMA.Aux395775.even_weight w hw m
    rw [h] at this
    exact (Nat.not_even_iff_odd.2 ho) this
