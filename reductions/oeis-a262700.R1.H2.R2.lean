import OMAReductions.R_oeis_a262700_R1
import Mathlib.Data.Nat.Factorization.Root

-- Credit: @Falcury
-- B is the larger count. Nat.ceilRoot is for the divisibility order,
-- whereas Nat.sqrt below is the ordinary integer square root.
namespace OMA.R_oeis_a262700_R1_H2_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/37194b604ba4361ba083d190589400ab62690eba/reductions/oeis-a262700.R1.H2.R1.lean#L62-L72 (via LTS Wiki)
lemma eq_power_of_factorization {m d : ℕ} (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → d ∣ m.factorization p) : ∃ z : ℕ, m = z ^ d := by
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / d), ?_⟩
  rw [← Finset.prod_pow]
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (h p (Nat.prime_of_mem_primeFactors hp))]

lemma fourth_le {B z : ℕ} : z^4 ≤ B*B ↔ z ≤ B.sqrt := by
  rw [Nat.le_sqrt', show z^4 = (z^2)^2 by ring, ← sq B]
  exact pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide)

/-- Every partner up to B occurs at exactly one multiple of the least
root C for which B divides C^4. -/
lemma partners {A B : ℕ} (hb : 0 < B) :
    (0 < A ∧ A ≤ B ∧ ∃ z : ℕ, A*B = z^4) ↔
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ B.sqrt / Nat.ceilRoot 4 B ∧
        A = (Nat.ceilRoot 4 B ^ 4 / B) * j^4 := by
  let C := Nat.ceilRoot 4 B
  have hc : 0 < C := Nat.pos_of_ne_zero (Nat.ceilRoot_ne_zero.mpr ⟨by decide, hb.ne'⟩)
  have hc4 : B ∣ C^4 := Nat.dvd_ceilRoot_pow (by decide)
  have identity (j : ℕ) : (C^4 / B * j^4)*B = (C*j)^4 := by
    rw [mul_right_comm, Nat.div_mul_cancel hc4, mul_pow]
  constructor
  · rintro ⟨ha,le,z,hz⟩
    have hd : B ∣ z^4 := hz ▸ dvd_mul_left B A
    obtain ⟨j,rfl⟩ : C ∣ z := (Nat.dvd_pow_iff_ceilRoot_dvd (by decide)).mp hd
    refine ⟨j, ?_, ?_, Nat.eq_of_mul_eq_mul_right hb (hz.trans (identity j).symm)⟩
    · by_contra! h
      rw [show j=0 by omega, mul_zero, zero_pow (by decide : 4 ≠ 0)] at hz
      exact (Nat.mul_pos ha hb).ne' hz
    · apply (Nat.le_div_iff_mul_le hc).mpr
      rw [mul_comm]
      exact fourth_le.mp (hz ▸ Nat.mul_le_mul_right B le)
  · rintro ⟨j,hj,hbound,rfl⟩
    have hz : (C*j)^4 ≤ B*B := fourth_le.mpr (by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hc).mp hbound)
    refine ⟨?_, ?_, C*j, identity j⟩
    · have hp : 0 < (C*j)^4 := pow_pos (Nat.mul_pos hc hj) _
      rw [← identity] at hp
      exact Nat.pos_of_mul_pos_right hp
    · exact le_of_mul_le_mul_right ((identity j).le.trans hz) hb

/-- Count the entire candidate set, without needing any prime-count information. -/
lemma candidate_count (B : ℕ) (hb : 0 < B) :
    ((Finset.Icc 1 (B.sqrt / Nat.ceilRoot 4 B)).image
      (fun j => (Nat.ceilRoot 4 B ^ 4 / B) * j^4)).card = B.sqrt / Nat.ceilRoot 4 B := by
  have hc : 0 < Nat.ceilRoot 4 B :=
    Nat.pos_of_ne_zero (Nat.ceilRoot_ne_zero.mpr ⟨by decide, hb.ne'⟩)
  have hd : B ∣ Nat.ceilRoot 4 B ^ 4 := Nat.dvd_ceilRoot_pow (by decide)
  have hp := Nat.div_pos (Nat.le_of_dvd (pow_pos hc 4) hd) hb
  rw [Finset.card_image_of_injective]
  · simp [Nat.card_Icc]
  intro j k h
  have he : j^4 = k^4 := Nat.eq_of_mul_eq_mul_left hp h
  exact Nat.pow_left_injective (by decide : 4 ≠ 0) he

/-- Aggregate bound for all candidate pairs, allowing arbitrary integer counts.
No distribution hypothesis for prime counts is needed here. -/
lemma pair_bound (N : ℕ) (P : Finset (ℕ × ℕ))
    (h : ∀ p ∈ P, 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ N ∧ ∃ z : ℕ, p.1*p.2 = z^4) :
    P.card ≤ ∑ z ∈ Finset.Icc 1 N.sqrt, (z^4).divisors.card := by
  let F (z : ℕ) := (z^4).divisors.image (fun b => (z^4 / b, b))
  have sub : P ⊆ (Finset.Icc 1 N.sqrt).biUnion F := by
    intro p hp
    obtain ⟨ha,hab,hb,z,e⟩ := h p hp
    have pb := ha.trans_le hab
    have nz : z^4 ≠ 0 := e ▸ (Nat.mul_pos ha pb).ne'
    have hz : 1 ≤ z := Nat.pos_of_ne_zero (fun h0 => nz (by simp [h0]))
    have htop : z ≤ N.sqrt := fourth_le.mp (e ▸ Nat.mul_le_mul (hab.trans hb) hb)
    refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_Icc.mpr ⟨hz, htop⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨p.2, Nat.mem_divisors.mpr ⟨?_, nz⟩, ?_⟩
    · rw [← e]
      exact dvd_mul_left _ _
    · rw [← e, Nat.mul_div_cancel _ pb]
  exact (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))

/-- Exclude the least positive partner only when it does not exceed B. -/
def H1 : Prop :=
  ∀ y : ℕ, 2 ≤ y →
    let B := (y^4).primeCounting
    let C := Nat.ceilRoot 4 B
    C ≤ B.sqrt → ∀ x : ℕ, 2 ≤ x → (x^4).primeCounting ≠ C^4 / B

/-- Higher multiples can occur only at the stronger cutoff 2C ≤ √B. -/
def H2 : Prop :=
  ∀ y : ℕ, 2 ≤ y →
    let B := (y^4).primeCounting
    let C := Nat.ceilRoot 4 B
    2*C ≤ B.sqrt → ∀ j : ℕ, 2 ≤ j → j ≤ B.sqrt / C →
      ∀ x : ℕ, 2 ≤ x → (x^4).primeCounting ≠ (C^4 / B) * j^4

theorem main : H1 → H2 → OMA.R_oeis_a262700_R1.H2 := by
  intro h1 h2 x y hx hy
  have pos (a : ℕ) (ha : 2 ≤ a) : 0 < (a^4).primeCounting := by
    apply Nat.pos_of_ne_zero
    intro h
    exact (not_lt_of_ge (Nat.primeCounting_eq_zero_iff.mp h))
      (one_lt_pow₀ (by omega : 1 < a) (by decide))
  have no (u v : ℕ) (hu : 2 ≤ u) (hv : 2 ≤ v)
      (le : (u^4).primeCounting ≤ (v^4).primeCounting)
      (z : ℕ) (he : (u^4).primeCounting * (v^4).primeCounting = z^4) : False := by
    obtain ⟨j,hj,bound,eq⟩ := (partners (pos v hv)).mp ⟨pos u hu,le,z,he⟩
    have hc : 0 < Nat.ceilRoot 4 (v^4).primeCounting :=
      Nat.pos_of_ne_zero (Nat.ceilRoot_ne_zero.mpr ⟨by decide, (pos v hv).ne'⟩)
    have small := (Nat.le_div_iff_mul_le hc).mp bound
    by_cases h : j = 1
    · subst j
      simp only [one_mul] at small
      exact h1 v hv small u hu (by simpa using eq)
    · have htwo : 2 ≤ j := by omega
      exact h2 v hv ((Nat.mul_le_mul_right _ htwo).trans small) j htwo bound u hu eq
  by_contra bad
  obtain ⟨z,hz⟩ := eq_power_of_factorization (d := 4)
      (Nat.mul_ne_zero (pos x hx).ne' (pos y hy).ne') (by
        intro p hp
        rw [Nat.factorization_mul (pos x hx).ne' (pos y hy).ne', Finsupp.add_apply]
        exact by_contra fun h => bad ⟨p,hp,h⟩)
  rcases le_total (x^4).primeCounting (y^4).primeCounting with h | h
  · exact no x y hx hy h z hz
  · exact no y x hy hx h z ((Nat.mul_comm _ _).trans hz)

end OMA.R_oeis_a262700_R1_H2_R2
