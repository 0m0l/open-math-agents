import OMAStatements.S_oeis_a084759

open OMA.S_oeis_a084759 Finset Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a084759.main := by
  let gap (n : ℕ) := a (n + 1) - a n
  let cand (n : ℕ) : Set ℕ := {m | IsComposite m ∧ a n < m ∧ ∀ i < n, m - a n ≠ gap i}
  have neq (n : ℕ) : a (n + 1) = sInf (cand n) := by rw [a]
  have ch (n : ℕ) : a (n + 1) ∈ cand n := by
    rw [neq]; refine Nat.sInf_mem ⟨2 * (a n + (range n).sup gap + 2), ⟨by omega, fun hp => by
      have := hp.eq_one_or_self_of_dvd 2 ⟨_, rfl⟩; omega⟩, by omega, fun i hi => by
      have : gap i ≤ (range n).sup gap := le_sup (f := gap) (mem_range.2 hi); omega⟩
  have inc : StrictMono a := strictMono_nat_of_lt_succ fun n => (ch n).2.1
  have lrg (n : ℕ) : 4 ≤ a n := by have h := inc.monotone (Nat.zero_le n); rwa [show a 0 = 4 by rw [a]] at h
  have ugap : Function.Injective gap := fun i j h => by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim ((ch j).2.2 i hlt h.symm)
    · rfl
    · exact False.elim ((ch i).2.2 j hgt h)
  have mfp {r : ℕ} (hr : 0 < r) (miss : ∀ n, gap n ≠ r) : ∀ᶠ n in atTop, (a n + r).Prime := by
    filter_upwards [(tendsto_atTop.1 ugap.nat_tendsto_atTop) (r + 1)] with n hn
    by_contra hp
    have le := csInf_le (OrderBot.bddBelow _) (show a n + r ∈ cand n from
      ⟨⟨by have := lrg n; omega, hp⟩, by omega, fun i _ => by simpa using (miss i).symm⟩)
    rw [← neq] at le; dsimp [gap] at hn; omega
  intro r hr
  have ex : ∃ n, gap n = r := by
    by_contra! miss
    obtain ⟨N, after⟩ := eventually_atTop.1 (mfp hr miss)
    have par (n : ℕ) (hn : N ≤ n) : (a n + r) % 2 = 1 :=
      (after n hn).mod_two_eq_one_iff_ne_two.2 (by have := lrg n; omega)
    have gev (n : ℕ) (hn : N ≤ n) : gap n % 2 = 0 := by
      have := par n hn; have := par (n + 1) (by omega); have := inc (Nat.lt_succ_self n); dsimp [gap]; omega
    let B := (range N).sup gap
    have mo (s : ℕ) (hs : B < s) (ho : s % 2 = 1) (n : ℕ) : gap n ≠ s := by
      by_cases hn : n < N
      · have : gap n ≤ B := le_sup (f := gap) (mem_range.2 hn); omega
      · have := gev n (by omega); omega
    let d := 2 * B + 1
    obtain ⟨n, hn0, hn2, hn4⟩ := ((mfp (by omega) (mo d (by omega) (by omega))).and
      ((mfp (by omega) (mo (d + 2) (by omega) (by omega))).and
       (mfp (by omega) (mo (d + 4) (by omega) (by omega))))).exists
    have av {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : p % 3 ≠ 0 := fun h => by
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
    have := lrg n; have := av hn0 (by omega); have := av hn2 (by omega); have := av hn4 (by omega); omega
  obtain ⟨n, hn⟩ := ex
  exact ⟨n + 1, by omega, by simpa [gap] using hn⟩
