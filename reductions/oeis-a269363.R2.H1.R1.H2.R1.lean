import OMAReductions.R_oeis_a269363_R2_H1_R1
import Mathlib

/-!
# Descending on the largest prime divisor

It suffices to classify primes p for which no odd multiple p*a with all
prime divisors of a smaller than p has isolated binary ones. A small
multiplier a < p suffices but is not required in the unbounded step.
The product argument is adapted from classify in the parent reduction.
-/

namespace OMA.R_oeis_a269363_R2_H1_R1_H2_R1
open OMA.S_oeis_a269363

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 100000 →
    ∃ a : ℕ, a % 2 = 1 ∧ a < p ∧ IsFibbinary (p * a)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 < p →
    (∀ a : ℕ, a % 2 = 1 → (∀ q : ℕ, q.Prime → q ∣ a → q < p) →
      ¬ IsFibbinary (p * a)) →
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (p * L.prod = R.prod ∨ p * L.prod = 3 * R.prod)

lemma goodMul {p m : ℕ} (hp :
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (p * L.prod = R.prod ∨ p * L.prod = 3 * R.prod)) (hm :
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (m * L.prod = R.prod ∨ m * L.prod = 3 * R.prod)) :
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    ((p*m) * L.prod = R.prod ∨ (p*m) * L.prod = 3 * R.prod) := by
  obtain ⟨L, R, hL, hR, he⟩ := hp
  obtain ⟨A, B, hA, hB, hf⟩ := hm
  have hl : ∀ a ∈ L ++ A, a % 4 = 1 ∧ IsFibbinary a :=
    fun a ha => (List.mem_append.mp ha).elim (hL a) (hA a)
  have hr : ∀ a ∈ R ++ B, a % 4 = 1 ∧ IsFibbinary a :=
    fun a ha => (List.mem_append.mp ha).elim (hR a) (hB a)
  have eq : p*m*(L ++ A).prod = (p*L.prod)*(m*A.prod) := by rw [List.prod_append]; ring
  rcases he with e|e <;> rcases hf with f|f
  · exact ⟨L ++ A, R ++ B, hl, hr, .inl (by rw [eq, e, f, List.prod_append])⟩
  · exact ⟨L ++ A, R ++ B, hl, hr, .inr (by rw [eq, e, f, List.prod_append]; ring)⟩
  · exact ⟨L ++ A, R ++ B, hl, hr, .inr (by rw [eq, e, f, List.prod_append]; ring)⟩
  · refine ⟨L ++ A, 9 :: (R ++ B), hl, ?_, .inl ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨rfl, OMA.R_oeis_a269363_R2.first_compatible⟩
      · exact hr a ha
    · rw [eq, e, f, List.prod_cons, List.prod_append]
      ring

lemma goodCancel {p m : ℕ} (hp :
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    ((p*m) * L.prod = R.prod ∨ (p*m) * L.prod = 3 * R.prod)) (hm :
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (m * L.prod = R.prod ∨ m * L.prod = 3 * R.prod)) :
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (p * L.prod = R.prod ∨ p * L.prod = 3 * R.prod) := by
  obtain ⟨L, R, hL, hR, he⟩ := hp
  obtain ⟨A, B, hA, hB, hf⟩ := hm
  have hl : ∀ a ∈ L ++ B, a % 4 = 1 ∧ IsFibbinary a :=
    fun a ha => (List.mem_append.mp ha).elim (hL a) (hB a)
  have hr : ∀ a ∈ R ++ A, a % 4 = 1 ∧ IsFibbinary a :=
    fun a ha => (List.mem_append.mp ha).elim (hR a) (hA a)
  have eq : p*(L.prod*(m*A.prod)) = p*m*L.prod*A.prod := by ring
  rcases he with e|e <;> rcases hf with f|f
  · exact ⟨L ++ B, R ++ A, hl, hr, .inl (by rw [List.prod_append, ← f, eq, e, List.prod_append])⟩
  · refine ⟨9 :: (L ++ B), R ++ A, ?_, hr, .inr ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨rfl, OMA.R_oeis_a269363_R2.first_compatible⟩
      · exact hl a ha
    · rw [List.prod_cons, List.prod_append, List.prod_append]
      rw [e, f] at eq
      linear_combination 3 * eq
  · refine ⟨L ++ B, R ++ A, hl, hr, .inr ?_⟩
    rw [List.prod_append, ← f, eq, e, List.prod_append, mul_assoc]
  · refine ⟨L ++ B, R ++ A, hl, hr, .inl ?_⟩
    rw [List.prod_append, List.prod_append]
    rw [e, f] at eq
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    linear_combination eq

lemma goodFib {n : ℕ} (ho : n % 2 = 1) (hf : IsFibbinary n) :
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (n * L.prod = R.prod ∨ n * L.prod = 3 * R.prod) := by
  have h := OMA.R_oeis_a269363_R2.fib_oddPart hf (by omega)
  rw [OMA.R_oeis_a269363_R2.oddPart_of_odd (by omega : ¬ 2 ∣ n)] at h
  exact ⟨[], [n], by simp [h, hf]⟩

lemma goodSmooth (n : ℕ) (ho : n % 2 = 1)
    (h : ∀ q : ℕ, q.Prime → q ∣ n →
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (q * L.prod = R.prod ∨ q * L.prod = 3 * R.prod)) :
    ∃ L R : List ℕ,
    (∀ a ∈ L, a % 4 = 1 ∧ IsFibbinary a) ∧ (∀ a ∈ R, a % 4 = 1 ∧ IsFibbinary a) ∧
    (n * L.prod = R.prod ∨ n * L.prod = 3 * R.prod) := by
  induction n using induction_on_primes with
  | zero => omega
  | one => exact ⟨[], [], by simp⟩
  | prime_mul p m hp ih =>
    refine goodMul (h p hp (dvd_mul_right _ _)) (ih ?_ ?_)
    · rw [Nat.mul_mod] at ho
      by_contra e
      simp [show m % 2 = 0 by omega] at ho
    · exact fun q hq hd => h q hq (dvd_mul_of_dvd_right hd _)

theorem main : H1 → H2 → OMA.R_oeis_a269363_R2_H1_R1.H2 := by
  intro small big p hp h2
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
    by_cases h3 : p = 3
    · subst p
      exact ⟨[], [], by simp⟩
    by_cases bad : ∀ a : ℕ, a % 2 = 1 → (∀ q : ℕ, q.Prime → q ∣ a → q < p) →
        ¬ IsFibbinary (p * a)
    · by_cases large : 100000 < p
      · exact big p hp large bad
      have := hp.two_le
      obtain ⟨a, ha, lt, hf⟩ := small p hp (by omega) (by omega)
      exact (bad a ha (fun _ _ hd => lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd) lt) hf).elim
    · push Not at bad
      obtain ⟨a, ha, hs, hf⟩ := bad
      apply goodCancel (goodFib (by rw [Nat.mul_mod, ho, ha]) hf)
      apply goodSmooth a ha
      intro q hq hd
      exact ih q (hs q hq hd) hq (by rintro rfl; omega)

end OMA.R_oeis_a269363_R2_H1_R1_H2_R1
