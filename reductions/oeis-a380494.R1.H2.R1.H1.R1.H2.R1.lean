import OMAReductions.R_oeis_a380494_R1_H2_R1_H1_R1

-- Reduction oeis-a380494.R1.H2.R1.H1.R1.H2.R1 of step oeis-a380494.R1.H2.R1.H1.R1.H2
-- Credit: @HrBDev

namespace OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a380494

/-- A single terminal digit sum suffices. -/
def H1 : Prop := ∃ i : ℕ, (Nat.digits 10 (a (i+1))).sum = 112

/-- Local descent from the first trigger for q to a trigger for its predecessor. -/
def H2 : Prop :=
  ∀ p q i : ℕ, 19 < p → p.Prime → q.Prime → p < q → q ≤ 113 →
    (∀ r, p < r → r < q → ¬ Nat.Prime r) →
    (Nat.digits 10 (a (i+1))).sum + 1 = q →
    (∀ j < i, (Nat.digits 10 (a (j+1))).sum + 1 ≠ q) →
    ∃ j < i, (Nat.digits 10 (a (j+1))).sum + 1 = p

/-- First triggers produce the prime itself, beyond the small table. -/
def H3 : Prop :=
  ∀ p i : ℕ, 19 < p → p ≤ 113 → p.Prime →
    (Nat.digits 10 (a (i+1))).sum + 1 = p →
    (∀ j < i, (Nat.digits 10 (a (j+1))).sum + 1 ≠ p) →
    66 ≤ i ∧ a (i+1+1) = p

theorem main : H1 → H2 → H3 → OMA.R_oeis_a380494_R1_H2_R1_H1_R1.H2 := by
  classical
  intro terminal step bridge
  let D := fun i : ℕ => (Nat.digits 10 (a (i+1))).sum + 1
  let hits := fun p : ℕ => ∃ i, D i = p
  let t := fun p => if h : hits p then Nat.find h else 0
  have first (p : ℕ) (h : hits p) : D (t p) = p ∧ ∀ j < t p, D j ≠ p := by
    simp only [t, dif_pos h]
    exact ⟨Nat.find_spec h, fun _ hj => Nat.find_min h hj⟩
  have chain (n : ℕ) (p q : ℕ) (hp : 19 < p) (pp : p.Prime) (pq : p < q)
      (qq : q.Prime) (hq : q ≤ 113) (hit : hits q) (gap : q - p ≤ n) : hits p ∧ t p < t q := by
    induction n generalizing p q with
    | zero => omega
    | succ n ih =>
      by_cases mid : ∃ r, p < r ∧ r < q ∧ Nat.Prime r
      · let r := Nat.find mid
        obtain ⟨pr, rq, rr⟩ : p < r ∧ r < q ∧ r.Prime := Nat.find_spec mid
        have earlier := ih r q (by omega) rr rq qq hq hit (by omega)
        have lower := ih p r hp pp pr rr (by omega) earlier.1 (by omega)
        exact ⟨lower.1, lt_trans lower.2 earlier.2⟩
      · obtain ⟨j, hj, dj⟩ := step p q (t q) hp pp qq pq hq
          (fun r hr hr' h => mid ⟨r, hr, hr', h⟩) (first q hit).1 (first q hit).2
        have h : hits p := ⟨j, dj⟩
        exact ⟨h, lt_of_le_of_lt (show t p ≤ j by
          simp only [t, dif_pos h]
          exact Nat.find_min' h dj) hj⟩
  have allHits (p : ℕ) (hp : 19 < p) (le : p ≤ 113) (pp : p.Prime) : hits p := by
    obtain ⟨i, hi⟩ := terminal
    have last : hits 113 := ⟨i, by simp [D, hi]⟩
    rcases le.eq_or_lt with e | l
    · exact e.symm ▸ last
    exact (chain 113 p 113 hp pp l (by decide) le_rfl last (by omega)).1
  have value (p : ℕ) (hp : 19 < p) (le : p ≤ 113) (pp : p.Prime) :=
    bridge p (t p) hp le pp (first p (allHits p hp le pp)).1 (first p (allHits p hp le pp)).2
  refine ⟨fun p => t p + 1, fun p hp le pp => (value p hp le pp).2, ?_, ?_⟩
  · intro p q pp qq pq hp le
    exact Nat.succ_lt_succ (chain 113 p q hp pp pq qq le (allHits q (by omega) le qq) (by omega)).2
  · intro p q _ qq _ _ hq le
    have := (value q hq le qq).1
    dsimp
    split_ifs <;> omega

end OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1
