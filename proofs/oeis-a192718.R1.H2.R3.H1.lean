import OMAReductions.R_oeis_a192718_R1_H2_R3
import Mathlib

/-!
A finite second-moment estimate for the number of prime factors from P.
The error from replacing floor counts in the linear term by X/p
is at most 2H |P|. The bound holds as soon as X ≥ 2 |P|.
-/
open Finset Filter
namespace PrimeVariance

private def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
private noncomputable def mu (p : ℕ) : ℝ := 1 / (p : ℝ)

-- Reindex multiples as in @drdedge's change_index in the reduction.
private theorem multiples (p X : ℕ) (hp : 0 < p) :
    (∑ n ∈ Icc 1 X, hit p n) = ((X/p : ℕ) : ℝ) := by
  unfold hit
  rw [← sum_filter]
  have eq : (Icc 1 (X/p)).card = ((Icc 1 X).filter (fun n => p ∣ n)).card := by
    apply card_bij (fun m _ => p*m)
    · intro m hm
      obtain ⟨hl,hu⟩ := mem_Icc.mp hm
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp hl,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hu⟩,dvd_mul_right _ _⟩
    · intro m _ n _ he
      exact Nat.eq_of_mul_eq_mul_left hp he
    · intro n hn
      obtain ⟨hn,⟨m,rfl⟩⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      exact ⟨m,mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left hl,
        (Nat.le_div_iff_mul_le hp).mpr (by rwa [mul_comm])⟩,rfl⟩
  rw [sum_const,← eq,Nat.card_Icc,Nat.add_sub_cancel]
  simp

private theorem upper (p X : ℕ) (hp : 0 < p) :
    (∑ n ∈ Icc 1 X, hit p n) ≤ X * mu p := by
  rw [multiples _ _ hp,mu,← mul_div_assoc,mul_one]
  apply (le_div_iff₀ (by positivity : (0:ℝ) < p)).mpr
  exact_mod_cast Nat.div_mul_le_self X p

private theorem lower (p X : ℕ) (hp : 0 < p) :
    X * mu p ≤ (∑ n ∈ Icc 1 X, hit p n) + 1 := by
  rw [multiples _ _ hp,mu,← mul_div_assoc,mul_one]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < p)).mpr
  have h : X ≤ (X / p + 1)*p := by
    rw [add_mul,one_mul,mul_comm (X/p)]
    have := Nat.mod_lt X hp
    have := Nat.mod_add_div X p
    omega
  exact_mod_cast h

private theorem pairBound (p q X : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∑ n ∈ Icc 1 X, hit p n * hit q n) ≤ X * mu p * mu q +
      (if p = q then X * mu p else 0) := by
  by_cases e : p = q
  · subst q
    have he (n : ℕ) : hit p n * hit p n = hit p n := by simp [hit]
    simp only [he,if_true]
    exact (upper _ _ hp.pos).trans (le_add_of_nonneg_left (by unfold mu; positivity))
  · have hcop := (Nat.coprime_primes hp hq).mpr e
    have he (n : ℕ) : hit p n * hit q n = hit (p*q) n := by
      by_cases h : p*q ∣ n
      · simp [hit,h,dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h]
      · by_cases a : p ∣ n
        · have b : ¬q ∣ n := fun b => h (hcop.mul_dvd_of_dvd_of_dvd a b)
          simp [hit,h,b]
        simp [hit,h,a]
    simp only [he,if_neg e,add_zero]
    apply (upper _ _ (Nat.mul_pos hp.pos hq.pos)).trans_eq
    simp [mu,mul_assoc,mul_comm,mul_left_comm]

private theorem moment (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (X : ℕ)
    (hx : 2 * P.card ≤ X) :
    (∑ n ∈ Icc 1 X, ((∑ p ∈ P, hit p n) - ∑ p ∈ P, mu p)^2) ≤
      2 * (X : ℝ) * ∑ p ∈ P, mu p := by
  let A := fun n => ∑ p ∈ P, hit p n
  let H := ∑ p ∈ P, mu p
  have pos : 0 ≤ H := sum_nonneg fun p _ => by unfold mu; positivity
  have lin : X * H ≤ (∑ n ∈ Icc 1 X, A n) + P.card := calc
    _ = ∑ p ∈ P, X * mu p := mul_sum _ _ _
    _ ≤ ∑ p ∈ P, ((∑ n ∈ Icc 1 X, hit p n) + 1) :=
      sum_le_sum fun p ph => lower _ _ (hp p ph).pos
    _ = _ := by rw [sum_add_distrib,sum_comm]; simp [A]
  have sqr : (∑ n ∈ Icc 1 X, (A n)^2) ≤ X * H * H + X * H := calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ Icc 1 X, hit p n * hit q n := by
      simp only [A,sq,sum_mul,mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun n _ => mul_comm _ _
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, (X * mu p * mu q + (if p = q then X * mu p else 0)) :=
      sum_le_sum fun p a => sum_le_sum fun q b => pairBound p q X (hp p a) (hp q b)
    _ = ∑ p ∈ P, (X * mu p * H + X * mu p) := by
      refine sum_congr rfl fun p ph => ?_
      rw [sum_add_distrib,← mul_sum]
      simp [H,ph]
    _ = _ := by rw [sum_add_distrib,← sum_mul,← mul_sum]
  change (∑ n ∈ Icc 1 X, (A n - H)^2) ≤ 2 * (X : ℝ) * H
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,
    Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  have size : 2 * (P.card : ℝ) ≤ X := by exact_mod_cast hx
  nlinarith only [sqr,mul_le_mul_of_nonneg_right lin pos,mul_le_mul_of_nonneg_right size pos]

private theorem large (L : ℝ) : ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ L < ∑ p ∈ P, mu p := by
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_le (c := L)
  · intro n
    simp only [Pi.zero_apply,Set.indicator]
    split <;> positivity
  · intro S
    have le := h (S.filter Nat.Prime) (fun p ph => (mem_filter.mp ph).2)
    simpa [Set.indicator,Finset.sum_filter,mu] using le

end PrimeVariance

theorem OMA.solution : OMA.R_oeis_a192718_R1_H2_R3.H1 := by
  intro L
  obtain ⟨P,hp,hl⟩ := PrimeVariance.large L
  exact ⟨P,hp,hl,Filter.eventually_atTop.2 ⟨2*P.card, PrimeVariance.moment P hp⟩⟩
