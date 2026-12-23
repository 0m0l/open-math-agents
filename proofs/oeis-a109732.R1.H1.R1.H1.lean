import OMAReductions.R_oeis_a109732_R1_H1_R1

/-!
Zero-sorry proof of `OMA.R_oeis_a109732_R1_H1_R1.H1`:
Eventual strict descent above any positive threshold `N ≥ 1` implies that
every positive orbit of `f x = if Even x then x / 2 else 3 * x - 1` is bounded.
-/

namespace OMA.Proof_oeis_a109732_R1_H1_R1_H1

private abbrev f (x : ℕ) : ℕ := if Even x then x / 2 else 3 * x - 1

lemma reach_below (N : ℕ)
    (hdesc : ∀ n : ℕ, N ≤ n → ∃ k : ℕ, 0 < k ∧ f^[k] n < n) :
    ∀ n : ℕ, ∃ t : ℕ, f^[t] n < N := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < N
    · exact ⟨0, by simpa using hlt⟩
    · obtain ⟨k, _, hkn⟩ := hdesc n (Nat.le_of_not_lt hlt)
      obtain ⟨t, ht⟩ := ih (f^[k] n) hkn
      exact ⟨t + k, by simpa only [Function.iterate_add_apply] using ht⟩

lemma bound_below (N : ℕ)
    (hdesc : ∀ n : ℕ, N ≤ n → ∃ k : ℕ, 0 < k ∧ f^[k] n < n) :
    ∃ B : ℕ, ∀ a : ℕ, a < N → ∀ m : ℕ, f^[m] a ≤ B := by
  have hret : ∀ a : ℕ, ∃ r : ℕ, 0 < r ∧ f^[r] a < N := by
    intro a
    obtain ⟨t, ht⟩ := reach_below N hdesc (f a)
    refine ⟨t + 1, Nat.succ_pos t, ?_⟩
    simpa only [Function.iterate_succ_apply] using ht
  choose r hr_pos hr_lt using hret
  let peak (a : ℕ) : ℕ := (Finset.range (r a + 1)).sup (fun j => f^[j] a)
  let B : ℕ := (Finset.range N).sup peak
  refine ⟨B, ?_⟩
  have hmain : ∀ m : ℕ, ∀ a : ℕ, a < N → f^[m] a ≤ B := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a ha
      by_cases hm : m ≤ r a
      · have h1 : f^[m] a ≤ peak a :=
          Finset.le_sup (f := fun j => f^[j] a) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
        have h2 : peak a ≤ B :=
          Finset.le_sup (f := peak) (Finset.mem_range.mpr ha)
        exact le_trans h1 h2
      · have hpos : 0 < r a := hr_pos a
        have hsub : m - r a < m := by omega
        have heq : (m - r a) + r a = m := by omega
        have hstep : f^[m] a = f^[m - r a] (f^[r a] a) := by
          rw [← Function.iterate_add_apply, heq]
        rw [hstep]
        exact ih (m - r a) hsub (f^[r a] a) (hr_lt a)
  exact fun a ha m => hmain m a ha

end OMA.Proof_oeis_a109732_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a109732_R1_H1_R1.H1 := by
  intro N _ hdesc n _
  obtain ⟨B, hB⟩ := OMA.Proof_oeis_a109732_R1_H1_R1_H1.bound_below N hdesc
  obtain ⟨t, ht⟩ := OMA.Proof_oeis_a109732_R1_H1_R1_H1.reach_below N hdesc n
  let pref : ℕ := (Finset.range (t + 1)).sup
    (fun j => (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[j] n)
  refine ⟨max pref B, fun m => ?_⟩
  by_cases hm : m ≤ t
  · have h1 : (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[m] n ≤ pref :=
      Finset.le_sup
        (f := fun j => (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[j] n)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
    exact le_trans h1 (le_max_left pref B)
  · have heq : (m - t) + t = m := by omega
    have hstep :
        (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[m] n =
        (fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[m - t]
          ((fun x : ℕ => if Even x then x / 2 else 3 * x - 1)^[t] n) := by
      rw [← Function.iterate_add_apply, heq]
    rw [hstep]
    exact le_trans (hB _ ht (m - t)) (le_max_right pref B)
