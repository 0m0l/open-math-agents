import OMAStatements.S_oeis_a268483

/-!
A268483 asks whether the counts of primes with even and odd numbers of binary runs tie
infinitely often. The two remaining estimates concern the triangularly weighted signed
prime sum. If there are only finitely many prime ties, the ordinary discrepancy keeps
one strict sign eventually, forcing a linear bound on one side of the weighted sum.
-/

namespace OMA.R_oeis_a268483_R1

open OMA.S_oeis_a268483

/-- The triangularly weighted signed prime count falls arbitrarily far below the line of slope one. -/
def H1 : Prop := ∀ (B : ℕ) (M : ℤ), ∃ N ≥ B, M < (N : ℤ) -
  ∑ p ∈ Finset.range N, ((N : ℤ) - p) *
    (if p.Prime then if Even (runsOfOnes p) then (1 : ℤ) else -1 else 0)

/-- The same count rises arbitrarily far above the line of slope negative one. -/
def H2 : Prop := ∀ (B : ℕ) (M : ℤ), ∃ N ≥ B, M < (N : ℤ) +
  ∑ p ∈ Finset.range N, ((N : ℤ) - p) *
    (if p.Prime then if Even (runsOfOnes p) then (1 : ℤ) else -1 else 0)

private lemma race_count_step (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.range ((n+1)+1)).filter P).card =
      ((Finset.range (n+1)).filter P).card + if P (n+1) then 1 else 0 := by
  rw [@Finset.range_add_one (n+1), Finset.filter_insert]
  split <;> simp [*]

lemma eventual_race_sign (h : Set.Finite {p : ℕ | p.Prime ∧ evilCount p = odiousCount p}) :
    ∃ B : ℕ, (∀ n ≥ B, (1:ℤ) ≤ (evilCount n : ℤ) - odiousCount n) ∨
      (∀ n ≥ B, (evilCount n : ℤ) - odiousCount n ≤ -1) := by
  obtain ⟨b, hb⟩ := h.bddAbove
  have noTie (p : ℕ) (hp : b < p) (hprime : p.Prime) : evilCount p ≠ odiousCount p := by
    intro heq
    exact hp.not_ge (hb (show p ∈ {p : ℕ | p.Prime ∧ evilCount p = odiousCount p} from ⟨hprime, heq⟩))
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (b+1)
  have he (n : ℕ) : evilCount (n+1) = evilCount n +
      if (n+1).Prime ∧ Even (runsOfOnes (n+1)) then 1 else 0 :=
    race_count_step _ _
  have ho (n : ℕ) : odiousCount (n+1) = odiousCount n +
      if (n+1).Prime ∧ Odd (runsOfOnes (n+1)) then 1 else 0 :=
    race_count_step _ _
  have keep (n : ℕ) (hn : q ≤ n) :
      (evilCount n > odiousCount n → evilCount (n+1) > odiousCount (n+1)) ∧
      (evilCount n < odiousCount n → evilCount (n+1) < odiousCount (n+1)) := by
    by_cases hpr : (n+1).Prime
    · have hne := noTie (n+1) (by omega) hpr
      have h₁ := he n
      have h₂ := ho n
      split at h₁ <;> split at h₂ <;> omega
    · simp [he n, ho n, hpr]
  refine ⟨q, ?_⟩
  rcases lt_or_gt_of_ne (noTie q (by omega) hqp) with hneg | hpos
  · right
    intro n hn
    have H : evilCount n < odiousCount n := by
      induction n, hn using Nat.le_induction with
      | base => exact hneg
      | succ k hk ih => exact (keep k hk).2 ih
    omega
  · left
    intro n hn
    have H : evilCount n > odiousCount n := by
      induction n, hn using Nat.le_induction with
      | base => exact hpos
      | succ k hk ih => exact (keep k hk).1 ih
    omega

private lemma weighted_prefixes (f : ℕ → ℤ) (N : ℕ) :
    (∑ p ∈ Finset.range N, ((N : ℤ) - p) * f p) =
    ∑ n ∈ Finset.range N, ∑ p ∈ Finset.range (n + 1), f p := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun n => ∑ p ∈ Finset.range (n+1), f p)]
    have hw (p : ℕ) : ((N.succ : ℤ) - p) * f p = ((N : ℤ) - p) * f p + f p := by
      push_cast
      ring
    simp_rw [hw]
    rw [Finset.sum_add_distrib, ih, Finset.sum_range_succ f]
    ring

lemma weighted_moment (N : ℕ) :
    (∑ p ∈ Finset.range N, ((N : ℤ) - p) *
      (if p.Prime then if Even (runsOfOnes p) then (1:ℤ) else -1 else 0)) =
    ∑ n ∈ Finset.range N, ((evilCount n : ℤ) - odiousCount n) := by
  rw [weighted_prefixes]
  apply Finset.sum_congr rfl
  intro n _
  rw [evilCount, odiousCount, Finset.natCast_card_filter, Finset.natCast_card_filter,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.Prime <;> by_cases he : Even (runsOfOnes p) <;>
    simp [hp, he, ← Nat.not_even_iff_odd]

lemma sum_drift_bound (f : ℕ → ℤ) (B : ℕ) (h : ∀ n ≥ B, 1 ≤ f n) :
    ∀ n ≥ B, (n : ℤ) - ∑ i ∈ Finset.range n, f i ≤ (B : ℤ) - ∑ i ∈ Finset.range B, f i := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    linarith [h n hn]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268483.main := by
  intro hlow hhigh hfinite
  obtain ⟨B, hpos | hneg⟩ := eventual_race_sign hfinite
  · let d := fun k => (evilCount k : ℤ) - odiousCount k
    obtain ⟨N, hN, hw⟩ := hlow B ((B : ℤ) - ∑ i ∈ Finset.range B, d i)
    rw [weighted_moment] at hw
    exact (sum_drift_bound d B hpos N hN).not_gt hw
  · let d := fun k => (evilCount k : ℤ) - odiousCount k
    have h : ∀ k ≥ B, 1 ≤ -(d k) := by
      intro k hk
      dsimp [d]
      linarith [hneg k hk]
    obtain ⟨N, hN, hw⟩ := hhigh B ((B : ℤ) + ∑ i ∈ Finset.range B, d i)
    rw [weighted_moment] at hw
    have hb := sum_drift_bound (fun k => -(d k)) B h N hN
    simp only [Finset.sum_neg_distrib, sub_neg_eq_add] at hb
    exact hb.not_gt hw

end OMA.R_oeis_a268483_R1
