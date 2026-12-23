import OMAStatements.S_oeis_a350742

/-! The smallest value reached by repeatedly halving a positive number is its odd part.
If an odd value receives an even square, the sum is odd. If it receives an odd square
and its residue is 1, 3 or 5 modulo 8, the sum loses at most two factors of 2.
As the count of square additions tends to infinity, all these cases have minima
tending to infinity. Only the two classes of odd squares added at a value 7 modulo 8
remain. We index them by the count of squares added before the step. -/

namespace OMA.R_oeis_a350742_R1

open OMA.S_oeis_a350742 Filter


/-- Deep halving after adding the square of a number 1 modulo 4. -/
def H1 : Prop := ∀ B : ℕ, ∃ K : ℕ, ∀ t : ℕ, let s := step^[t] (1, 0)
    K ≤ s.2 →
    s.1 % 8 = 7 → s.2 % 4 = 0 →
    B ≤ ordCompl[2] (s.1 + (s.2 + 1) ^ 2)

/-- Deep halving after adding the square of a number 3 modulo 4. -/
def H2 : Prop := ∀ B : ℕ, ∃ K : ℕ, ∀ t : ℕ, let s := step^[t] (1, 0)
    K ≤ s.2 →
    s.1 % 8 = 7 → s.2 % 4 = 2 →
    B ≤ ordCompl[2] (s.1 + (s.2 + 1) ^ 2)

lemma halve (n : ℕ) (_hp : 0 < n) (he : n % 2 = 0) :
    ordCompl[2] n = ordCompl[2] (n / 2) :=
  (Nat.ordCompl_div_of_dvd Nat.prime_two (Nat.dvd_of_mod_eq_zero he)).symm

lemma stop (n : ℕ) (ho : n % 2 ≠ 0) : ordCompl[2] n = n := by
  have h : ¬ 2 ∣ n := by omega
  simp [Nat.factorization_eq_zero_of_not_dvd h]

lemma bottom_le (n : ℕ) : ordCompl[2] n ≤ n := Nat.ordCompl_le n 2

lemma shallow (n : ℕ) (hn : n % 8 ≠ 0) : n ≤ 4 * ordCompl[2] n := by
  by_cases h : n % 2 = 0
  · rw [halve n (by omega) h]
    by_cases h' : n / 2 % 2 = 0
    · rw [halve _ (by omega) h', stop _ (by omega)]
      omega
    · rw [stop _ h']; omega
  · rw [stop _ h]; omega

lemma state_succ (t : ℕ) : step^[t + 1] (1, 0) = step (step^[t] (1, 0)) :=
  Function.iterate_succ_apply' _ _ _

lemma pos (t : ℕ) : 0 < (step^[t] (1, 0)).1 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [state_succ, step]; split <;> simp only
    · omega
    · positivity

lemma count_mono : Monotone (fun t => (step^[t] (1, 0)).2) := by
  apply monotone_nat_of_le_succ
  intro t; rw [state_succ, step]; split <;> simp

lemma future_odd (t : ℕ) : ∃ u, t ≤ u ∧ (step^[u] (1, 0)).1 % 2 ≠ 0 := by
  generalize hv : (step^[t] (1, 0)).1 = v
  induction v using Nat.strong_induction_on generalizing t with
  | h v ih =>
    by_cases he : v % 2 = 0
    · have hp := pos t
      obtain ⟨u, hu, ho⟩ := ih (v / 2) (by omega) (t + 1) (by
        rw [state_succ, step, if_pos (by omega : (step^[t] (1, 0)).1 % 2 = 0)]
        exact congrArg (· / 2) hv)
      exact ⟨u, by omega, ho⟩
    · exact ⟨t, by omega, by simpa [hv] using he⟩

lemma large_count (K : ℕ) : ∃ t, K ≤ (step^[t] (1, 0)).2 := by
  induction K with
  | zero => exact ⟨0, by simp⟩
  | succ K ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu, ho⟩ := future_odd t
    have hm : (step^[t] (1,0)).2 ≤ (step^[u] (1,0)).2 := count_mono hu
    exact ⟨u + 1, by rw [state_succ, step, if_neg ho]; simp only; omega⟩

lemma sqmod (k : ℕ) : (k + 1) ^ 2 % 8 =
    ((k % 8 + 1) ^ 2) % 8 := by
  rw [Nat.pow_mod (k+1), Nat.add_mod k 1 8, ← Nat.pow_mod]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350742.main := by
  intro h1 h2
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨K, hK⟩ := h1 B
  obtain ⟨L, hL⟩ := h2 B
  obtain ⟨t, ht⟩ := large_count (max (max K L) (4 * B))
  have reset (v : ℕ) (hv : t ≤ v) (ho : (step^[v] (1, 0)).1 % 2 ≠ 0) :
      B ≤ ordCompl[2] (step^[v + 1] (1, 0)).1 := by
    have hm : (step^[t] (1,0)).2 ≤ (step^[v] (1,0)).2 := count_mono hv
    have hk : K ≤ (step^[v] (1, 0)).2 := by omega
    have hl : L ≤ (step^[v] (1, 0)).2 := by omega
    have hb : 4 * B ≤ (step^[v] (1, 0)).2 := by omega
    rw [state_succ, step, if_neg ho]
    simp only
    by_cases h : (step^[v] (1, 0)).1 % 8 = 7
    · by_cases hk0 : (step^[v] (1, 0)).2 % 4 = 0
      · exact hK v hk h hk0
      by_cases hk2 : (step^[v] (1, 0)).2 % 4 = 2
      · exact hL v hl h hk2
      have he : 2 ∣ (step^[v] (1, 0)).2 + 1 := by omega
      have hd := dvd_pow he (by decide : 2 ≠ 0)
      rw [stop _ (by omega)]
      nlinarith
    · have hs := sqmod (step^[v] (1, 0)).2
      have hr := Nat.mod_lt (step^[v] (1, 0)).2 (by decide : 0 < 8)
      have hn : ((step^[v] (1, 0)).1 + ((step^[v] (1, 0)).2 + 1) ^ 2) % 8 ≠ 0 := by
        generalize hh : (step^[v] (1, 0)).2 % 8 = r at hs hr
        interval_cases r <;> norm_num at hs <;> omega
      have hs' := shallow _ hn
      nlinarith
  obtain ⟨u, hu, ho⟩ := future_odd t
  have stable (v : ℕ) (hv : u + 1 ≤ v) : B ≤ ordCompl[2] (step^[v] (1, 0)).1 := by
    induction v, hv using Nat.le_induction with
    | base => exact reset u hu ho
    | succ v hv ih =>
      by_cases he : (step^[v] (1, 0)).1 % 2 = 0
      · rw [state_succ, step, if_pos he]
        exact (halve _ (pos v) he) ▸ ih
      · exact reset v (by omega) he
  refine ⟨u + 2, ?_⟩
  intro n hn
  exact (stable (n - 1) (by omega)).trans (bottom_le _)

end OMA.R_oeis_a350742_R1
