
import OMAStatements.S_oeis_a108897
import Mathlib.Tactic

/-!
# A108897: reduction to Schinzel's hypothesis H

With `f(k) = 60k^2 + 30k - 30` the four numbers `f(k)-1`, `f(k)+1`, `f(k+1)-1`, `f(k+1)+1`
are the values at `n = k` of the polynomials

`60X^2 + 30X - 31`, `60X^2 + 30X - 29`, `60X^2 + 150X + 59`, `60X^2 + 150X + 61`.

So `k` and `k+1` are both in A108897 exactly when all four values are prime.

* `H1` is Schinzel's hypothesis H (the catalogue row `Schinzel.schinzel_conjecture`, open;
  in this hypothesis the reduction is upward).
* `H2` is the irreducibility of the four polynomials. Mathlib has no criterion for the
  irreducibility of an integer quadratic (a nonsquare discriminant), so this algebraic
  ingredient is stated as its own step: the discriminants are `8340` and `7860`.

Proved here: the degree and leading coefficient conditions (`compute_degree!`), Schinzel's
admissibility condition (no prime divides all four values; `n = 0` works, and `n = 1` or `n = 2`
for the four primes dividing the constant terms), and the passage from prime values of the four
polynomials to `IsA108897 k ∧ IsA108897 (k+1)`.
-/

namespace OMA.R_oeis_a108897_R1

open Polynomial

/-- Schinzel's hypothesis H (the catalogue row `Schinzel.schinzel_conjecture`). -/
def H1 : Prop :=
  ∀ fs : Finset ℤ[X], (∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬((p : ℤ) ∣ f.eval (n : ℤ))) →
    {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}.Infinite

/-- The four polynomials are irreducible over `ℤ` (nonsquare discriminants `8340`, `7860`). -/
def H2 : Prop :=
  Irreducible ((60 : ℤ[X]) * X ^ 2 + 30 * X - 31) ∧
  Irreducible ((60 : ℤ[X]) * X ^ 2 + 30 * X - 29) ∧
  Irreducible ((60 : ℤ[X]) * X ^ 2 + 150 * X + 59) ∧
  Irreducible ((60 : ℤ[X]) * X ^ 2 + 150 * X + 61)

lemma deg_p1 : 1 ≤ ((60 : ℤ[X]) * X ^ 2 + 30 * X - 31).degree := by
  have h : ((60 : ℤ[X]) * X ^ 2 + 30 * X - 31).degree = 2 := by compute_degree!
  rw [h]; norm_num

lemma deg_p2 : 1 ≤ ((60 : ℤ[X]) * X ^ 2 + 30 * X - 29).degree := by
  have h : ((60 : ℤ[X]) * X ^ 2 + 30 * X - 29).degree = 2 := by compute_degree!
  rw [h]; norm_num

lemma deg_p3 : 1 ≤ ((60 : ℤ[X]) * X ^ 2 + 150 * X + 59).degree := by
  have h : ((60 : ℤ[X]) * X ^ 2 + 150 * X + 59).degree = 2 := by compute_degree!
  rw [h]; norm_num

lemma deg_p4 : 1 ≤ ((60 : ℤ[X]) * X ^ 2 + 150 * X + 61).degree := by
  have h : ((60 : ℤ[X]) * X ^ 2 + 150 * X + 61).degree = 2 := by compute_degree!
  rw [h]; norm_num

lemma lc_p1 : 0 < ((60 : ℤ[X]) * X ^ 2 + 30 * X - 31).leadingCoeff := by
  have h : ((60 : ℤ[X]) * X ^ 2 + 30 * X - 31).natDegree = 2 := by compute_degree!
  have h2 : ((60 : ℤ[X]) * X ^ 2 + 30 * X - 31).coeff 2 = 60 := by compute_degree!
  rw [Polynomial.leadingCoeff, h]
  rw [h2]; norm_num

lemma lc_p2 : 0 < ((60 : ℤ[X]) * X ^ 2 + 30 * X - 29).leadingCoeff := by
  have h : ((60 : ℤ[X]) * X ^ 2 + 30 * X - 29).natDegree = 2 := by compute_degree!
  have h2 : ((60 : ℤ[X]) * X ^ 2 + 30 * X - 29).coeff 2 = 60 := by compute_degree!
  rw [Polynomial.leadingCoeff, h]
  rw [h2]; norm_num

lemma lc_p3 : 0 < ((60 : ℤ[X]) * X ^ 2 + 150 * X + 59).leadingCoeff := by
  have h : ((60 : ℤ[X]) * X ^ 2 + 150 * X + 59).natDegree = 2 := by compute_degree!
  have h2 : ((60 : ℤ[X]) * X ^ 2 + 150 * X + 59).coeff 2 = 60 := by compute_degree!
  rw [Polynomial.leadingCoeff, h]
  rw [h2]; norm_num

lemma lc_p4 : 0 < ((60 : ℤ[X]) * X ^ 2 + 150 * X + 61).leadingCoeff := by
  have h : ((60 : ℤ[X]) * X ^ 2 + 150 * X + 61).natDegree = 2 := by compute_degree!
  have h2 : ((60 : ℤ[X]) * X ^ 2 + 150 * X + 61).coeff 2 = 60 := by compute_degree!
  rw [Polynomial.leadingCoeff, h]
  rw [h2]; norm_num

lemma eval_p1 (n : ℕ) (hn : 1 ≤ n) :
    ((60 : ℤ[X]) * X ^ 2 + 30 * X - 31).eval (n : ℤ) = ((60 * n ^ 2 + 30 * n - 31 : ℕ) : ℤ) := by
  have hge : 31 ≤ 60 * n ^ 2 + 30 * n := by
    have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have h : (31 : ℤ) ≤ 60 * (n : ℤ) ^ 2 + 30 * (n : ℤ) := by
      nlinarith [sq_nonneg ((n : ℤ) - 1)]
    exact_mod_cast h
  simp
  rw [Nat.cast_sub hge]
  push_cast
  ring

lemma eval_p2 (n : ℕ) (hn : 1 ≤ n) :
    ((60 : ℤ[X]) * X ^ 2 + 30 * X - 29).eval (n : ℤ) = ((60 * n ^ 2 + 30 * n - 29 : ℕ) : ℤ) := by
  have hge : 29 ≤ 60 * n ^ 2 + 30 * n := by
    have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have h : (29 : ℤ) ≤ 60 * (n : ℤ) ^ 2 + 30 * (n : ℤ) := by
      nlinarith [sq_nonneg ((n : ℤ) - 1)]
    exact_mod_cast h
  simp
  rw [Nat.cast_sub hge]
  push_cast
  ring

lemma eval_p3 (n : ℕ) :
    ((60 : ℤ[X]) * X ^ 2 + 150 * X + 59).eval (n : ℤ) = ((60 * n ^ 2 + 150 * n + 59 : ℕ) : ℤ) := by
  simp

lemma eval_p4 (n : ℕ) :
    ((60 : ℤ[X]) * X ^ 2 + 150 * X + 61).eval (n : ℤ) = ((60 * n ^ 2 + 150 * n + 61 : ℕ) : ℤ) := by
  simp

lemma f_sub_one (n : ℕ) :
    OMA.S_oeis_a108897.f n - 1 = 60 * n ^ 2 + 30 * n - 31 := by
  generalize hA : 60 * n ^ 2 + 30 * n = A at *
  simp only [OMA.S_oeis_a108897.f, hA] at *
  omega

lemma f_add_one (n : ℕ) (hn : 1 ≤ n) :
    OMA.S_oeis_a108897.f n + 1 = 60 * n ^ 2 + 30 * n - 29 := by
  have hge : 30 ≤ 60 * n ^ 2 + 30 * n := by
    have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have h : (30 : ℤ) ≤ 60 * (n : ℤ) ^ 2 + 30 * (n : ℤ) := by
      nlinarith [sq_nonneg ((n : ℤ) - 1)]
    exact_mod_cast h
  generalize hA : 60 * n ^ 2 + 30 * n = A at *
  simp only [OMA.S_oeis_a108897.f, hA] at *
  omega

lemma f_succ_sub_one (n : ℕ) :
    OMA.S_oeis_a108897.f (n + 1) - 1 = 60 * n ^ 2 + 150 * n + 59 := by
  have hA : 60 * (n + 1) ^ 2 + 30 * (n + 1) = 60 * n ^ 2 + 150 * n + 90 := by ring
  generalize hB : 60 * n ^ 2 + 150 * n = B at *
  simp only [OMA.S_oeis_a108897.f, hA, hB] at *
  omega

lemma f_succ_add_one (n : ℕ) :
    OMA.S_oeis_a108897.f (n + 1) + 1 = 60 * n ^ 2 + 150 * n + 61 := by
  have hA : 60 * (n + 1) ^ 2 + 30 * (n + 1) = 60 * n ^ 2 + 150 * n + 90 := by ring
  generalize hB : 60 * n ^ 2 + 150 * n = B at *
  simp only [OMA.S_oeis_a108897.f, hA, hB] at *
  omega

lemma not_dvd_nat_cast {p m : ℕ} (hp : p.Prime) (hm : m.Prime) (hne : p ≠ m) :
    ¬((p : ℤ) ∣ (m : ℤ)) := by
  intro h
  rw [Int.natCast_dvd_natCast] at h
  exact hne ((Nat.Prime.dvd_iff_eq hm hp.ne_one).1 h).symm

lemma not_dvd_neg_nat_cast {p m : ℕ} (hp : p.Prime) (hm : m.Prime) (hne : p ≠ m) :
    ¬((p : ℤ) ∣ -(m : ℤ)) := by
  intro h
  rw [Int.dvd_neg] at h
  exact not_dvd_nat_cast hp hm hne h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108897.main := by
  intro h1 h2
  obtain ⟨hi1, hi2, hi3, hi4⟩ := h2
  let fs : Finset ℤ[X] :=
    {((60 : ℤ[X]) * X ^ 2 + 30 * X - 31), ((60 : ℤ[X]) * X ^ 2 + 30 * X - 29),
     ((60 : ℤ[X]) * X ^ 2 + 150 * X + 59), ((60 : ℤ[X]) * X ^ 2 + 150 * X + 61)}
  have hcond : ∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    simp only [fs, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact ⟨deg_p1, hi1, lc_p1⟩
    · exact ⟨deg_p2, hi2, lc_p2⟩
    · exact ⟨deg_p3, hi3, lc_p3⟩
    · exact ⟨deg_p4, hi4, lc_p4⟩
  have hsch : ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬((p : ℤ) ∣ f.eval (n : ℤ)) := by
    intro p hp
    by_cases h29 : p = 29
    · subst h29
      refine ⟨1, ?_⟩
      intro f hf
      simp only [fs, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp
    by_cases h31 : p = 31
    · subst h31
      refine ⟨1, ?_⟩
      intro f hf
      simp only [fs, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp
    by_cases h59 : p = 59
    · subst h59
      refine ⟨2, ?_⟩
      intro f hf
      simp only [fs, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp
    by_cases h61 : p = 61
    · subst h61
      refine ⟨2, ?_⟩
      intro f hf
      simp only [fs, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> simp
    · refine ⟨0, ?_⟩
      intro f hf
      simp only [fs, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · simpa [Int.dvd_neg] using not_dvd_nat_cast hp (by norm_num) h31
      · simpa [Int.dvd_neg] using not_dvd_nat_cast hp (by norm_num) h29
      · simpa using not_dvd_nat_cast hp (by norm_num) h59
      · simpa using not_dvd_nat_cast hp (by norm_num) h61
  have hT : {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}.Infinite := h1 fs hcond hsch
  have hsub : {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime} ⊆
      {k : ℕ | OMA.S_oeis_a108897.IsA108897 k ∧ OMA.S_oeis_a108897.IsA108897 (k + 1)} ∪ {0} := by
    intro n hn
    have hp1 : ((60 : ℤ[X]) * X ^ 2 + 30 * X - 31).eval (n : ℤ) |>.natAbs |>.Prime :=
      hn _ (by simp [fs])
    have hp2 : ((60 : ℤ[X]) * X ^ 2 + 30 * X - 29).eval (n : ℤ) |>.natAbs |>.Prime :=
      hn _ (by simp [fs])
    have hp3 : ((60 : ℤ[X]) * X ^ 2 + 150 * X + 59).eval (n : ℤ) |>.natAbs |>.Prime :=
      hn _ (by simp [fs])
    have hp4 : ((60 : ℤ[X]) * X ^ 2 + 150 * X + 61).eval (n : ℤ) |>.natAbs |>.Prime :=
      hn _ (by simp [fs])
    by_cases hn0 : n = 0
    · simp [hn0]
    · left
      have hnpos : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hp1' : (OMA.S_oeis_a108897.f n - 1).Prime := by
        have h := hp1
        rw [eval_p1 n hnpos, Int.natAbs_natCast] at h
        rw [f_sub_one n]
        exact h
      have hp2' : (OMA.S_oeis_a108897.f n + 1).Prime := by
        have h := hp2
        rw [eval_p2 n hnpos, Int.natAbs_natCast] at h
        rw [f_add_one n hnpos]
        exact h
      have hp3' : (OMA.S_oeis_a108897.f (n + 1) - 1).Prime := by
        have h := hp3
        rw [eval_p3 n, Int.natAbs_natCast] at h
        rw [f_succ_sub_one n]
        exact h
      have hp4' : (OMA.S_oeis_a108897.f (n + 1) + 1).Prime := by
        have h := hp4
        rw [eval_p4 n, Int.natAbs_natCast] at h
        rw [f_succ_add_one n]
        exact h
      have hgoal : OMA.S_oeis_a108897.IsA108897 n ∧ OMA.S_oeis_a108897.IsA108897 (n + 1) :=
        ⟨⟨hnpos, hp1', hp2'⟩, ⟨by omega, hp3', hp4'⟩⟩
      exact hgoal
  have hU : ({k : ℕ | OMA.S_oeis_a108897.IsA108897 k ∧
      OMA.S_oeis_a108897.IsA108897 (k + 1)} ∪ {0}).Infinite :=
    hT.mono hsub
  exact fun hfin => hU (hfin.union (Set.finite_singleton 0))

end OMA.R_oeis_a108897_R1
