-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1

/-! Reduction from the two stated Collatz hypotheses. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2

open CollatzConjecture

lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < collatzStep n := by
  unfold collatzStep
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    omega
  · omega

lemma iterate_pos {n : ℕ} (hn : 0 < n) (m : ℕ) : 0 < collatzStep^[m] n := by
  induction m with
  | zero => simpa using hn
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact step_pos ih

lemma collatzStep_even {n : ℕ} (h : n % 2 = 0) : collatzStep n = n / 2 := by
  have he : Even n := ⟨n / 2, by omega⟩
  simp [collatzStep, he]

lemma collatzStep_odd {n : ℕ} (h : n % 2 = 1) : collatzStep n = 3 * n + 1 := by
  have hne : ¬ Even n := by
    rintro ⟨k, hk⟩
    omega
  simp [collatzStep, hne]

lemma step_not_dvd_three {n : ℕ} (h : ¬ 3 ∣ n) : ¬ 3 ∣ collatzStep n := by
  by_cases he : n % 2 = 0
  · rw [collatzStep_even he]
    intro hd
    apply h
    obtain ⟨k, hk⟩ := hd
    refine ⟨2 * k, ?_⟩
    have hn : n = 2 * (n / 2) := by omega
    omega
  · have ho : n % 2 = 1 := by omega
    rw [collatzStep_odd ho]
    intro hd
    obtain ⟨k, hk⟩ := hd
    have : 3 * n + 1 = 3 * k := hk
    omega

lemma iterate_not_dvd_three {n : ℕ} (h : ¬ 3 ∣ n) (m : ℕ) : ¬ 3 ∣ collatzStep^[m] n := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact step_not_dvd_three ih

lemma exists_odd_iterate (n : ℕ) (hn : 0 < n) : ∃ i : ℕ, collatzStep^[i] n % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases ho : n % 2 = 1
      · exact ⟨0, by simpa using ho⟩
      · have he : n % 2 = 0 := by omega
        have hn2 : 0 < n / 2 := by omega
        have hlt : n / 2 < n := by omega
        obtain ⟨i, hi⟩ := ih (n / 2) hlt hn2
        refine ⟨i + 1, ?_⟩
        rw [Function.iterate_succ_apply, collatzStep_even he]
        exact hi

lemma bounded_one : ∃ B : ℕ, ∀ m : ℕ, collatzStep^[m] 1 ≤ B := by
  have hone : collatzStep 1 = 4 := by norm_num [collatzStep]
  have hfour : collatzStep 4 = 2 := by norm_num [collatzStep]
  have htwo : collatzStep 2 = 1 := by norm_num [collatzStep]
  have hcycle : ∀ m : ℕ, collatzStep^[m] 1 = 1 ∨ collatzStep^[m] 1 = 4 ∨ collatzStep^[m] 1 = 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h | h
        · rw [h, hone]
          exact Or.inr (Or.inl rfl)
        · rw [h, hfour]
          exact Or.inr (Or.inr rfl)
        · rw [h, htwo]
          exact Or.inl rfl
  refine ⟨4, ?_⟩
  intro m
  rcases hcycle m with h | h | h <;> omega

lemma bounded_of_shift {n s : ℕ}
    (hb : ∃ B : ℕ, ∀ m : ℕ, collatzStep^[m] (collatzStep^[s] n) ≤ B) :
    ∃ B : ℕ, ∀ m : ℕ, collatzStep^[m] n ≤ B := by
  obtain ⟨B, hB⟩ := hb
  let C := ∑ r ∈ Finset.range s, collatzStep^[r] n
  refine ⟨max B C, ?_⟩
  intro m
  by_cases hms : s ≤ m
  · have heq : collatzStep^[m] n = collatzStep^[m - s] (collatzStep^[s] n) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hms]
    rw [heq]
    exact le_trans (hB (m - s)) (Nat.le_max_left _ _)
  · have hmem : m ∈ Finset.range s := Finset.mem_range.mpr (by omega)
    have hsum : collatzStep^[m] n ≤ C := by
      dsimp [C]
      exact Finset.single_le_sum (fun i hi => Nat.zero_le (collatzStep^[i] n)) hmem
    exact le_trans hsum (Nat.le_max_right _ _)

lemma unbounded_shift {n s : ℕ}
    (hu : ¬ ∃ B : ℕ, ∀ m : ℕ, collatzStep^[m] n ≤ B) :
    ¬ ∃ B : ℕ, ∀ m : ℕ, collatzStep^[m] (collatzStep^[s] n) ≤ B := by
  intro hb
  exact hu (bounded_of_shift hb)

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ 3 ∣ n →
    ¬ ((n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) ∧
       (n % 9 = 1 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 27 = 4)) →
    (∃ t : ℕ, t ≤ 8 ∧ collatzStep^[t] n < n) ∨
    (∃ x s : ℕ, 0 < x ∧ x < n ∧ ¬ 3 ∣ x ∧ s ≤ 5 ∧ collatzStep^[s] x = n)

def H2 : Prop :=
  ∀ n : ℕ, 7 ≤ n →
    (n % 32 = 7 ∨ n % 32 = 15 ∨ n % 32 = 27 ∨ n % 32 = 31) →
    (n % 9 = 1 ∨ n % 9 = 5 ∨ n % 9 = 7 ∨ n % 27 = 4) →
    (∀ t : ℕ, n ≤ collatzStep^[t] n) →
    (∀ x s : ℕ, 0 < x → x < n → ¬ 3 ∣ x → collatzStep^[s] x ≠ n) →
    ∃ B : ℕ, ∀ t : ℕ, collatzStep^[t] n ≤ B

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1.H1 := by
  classical
  intro h1 h2 n hn
  by_contra hbounded
  have hu : ¬ ∃ B : ℕ, ∀ m : ℕ, collatzStep^[m] n ≤ B := hbounded
  obtain ⟨i, hi⟩ := exists_odd_iterate n hn
  let w := collatzStep^[i + 1] n
  have hwi : w = 3 * collatzStep^[i] n + 1 := by
    change collatzStep^[i + 1] n = 3 * collatzStep^[i] n + 1
    rw [Function.iterate_succ_apply', collatzStep_odd hi]
  have hwpos : 0 < w := by rw [hwi]; omega
  have hw3 : ¬ 3 ∣ w := by
    rw [hwi]
    intro hd
    obtain ⟨k, hk⟩ := hd
    omega
  have huw : ¬ ∃ B : ℕ, ∀ m : ℕ, collatzStep^[m] w ≤ B := by
    simpa [w] using (unbounded_shift (n := n) (s := i + 1) hu)
  let P := fun y : ℕ => 0 < y ∧ ¬ 3 ∣ y ∧ ¬ ∃ B : ℕ, ∀ m : ℕ, collatzStep^[m] y ≤ B
  have hex : ∃ y, P y := ⟨w, hwpos, hw3, huw⟩
  let y := Nat.find hex
  have hy : P y := Nat.find_spec hex
  have hmin : ∀ z, z < y → ¬ P z := by
    intro z hzy hz
    have hyz : y ≤ z := Nat.find_min' hex hz
    omega
  have hyne1 : y ≠ 1 := by
    intro h
    subst y
    apply hy.2.2
    simpa [h] using bounded_one
  have hy2 : 2 ≤ y := by omega
  have hno3 : ¬ 3 ∣ y := hy.2.1
  have hdown : ∀ t : ℕ, y ≤ collatzStep^[t] y := by
    intro t
    by_contra hlt
    have hzpos := iterate_pos hy.1 t
    have hz3 := iterate_not_dvd_three hno3 t
    have hzbounded : ∃ B, ∀ m, collatzStep^[m] (collatzStep^[t] y) ≤ B := by
      by_contra hnB
      apply hmin (collatzStep^[t] y) (by omega)
      exact ⟨hzpos, hz3, by simpa using hnB⟩
    exact hy.2.2 (bounded_of_shift hzbounded)
  have hno_pred : ∀ x s, 0 < x → x < y → ¬ 3 ∣ x → collatzStep^[s] x ≠ y := by
    intro x s hx0 hxy hx3 heq
    have hxbounded : ∃ B, ∀ m, collatzStep^[m] x ≤ B := by
      by_contra hxb
      apply hmin x hxy
      exact ⟨hx0, hx3, by simpa using hxb⟩
    have hybounded : ∃ B, ∀ m, collatzStep^[m] y ≤ B := by
      obtain ⟨B, hB⟩ := hxbounded
      refine ⟨B, ?_⟩
      intro m
      have heq' : collatzStep^[m] y = collatzStep^[m + s] x := by
        rw [← heq, ← Function.iterate_add_apply, Nat.add_comm]
      rw [heq']
      exact hB (m + s)
    exact hy.2.2 hybounded
  have hgood : ((y % 32 = 7 ∨ y % 32 = 15 ∨ y % 32 = 27 ∨ y % 32 = 31) ∧
      (y % 9 = 1 ∨ y % 9 = 5 ∨ y % 9 = 7 ∨ y % 27 = 4)) := by
    by_contra hnot
    have h1y := h1 y hy2 hno3 hnot
    rcases h1y with ⟨t, _, hlt⟩ | ⟨x, s, hx0, hxy, hx3, _, heq⟩
    · exact (by omega : ¬ y ≤ collatzStep^[t] y) (hdown t)
    · exact hno_pred x s hx0 hxy hx3 heq
  have hmod := hgood
  have hy7 : 7 ≤ y := by
    rcases hmod.1 with h | h | h | h <;> omega
  obtain ⟨B, hB⟩ := h2 y hy7 hmod.1 hmod.2 hdown hno_pred
  exact hy.2.2 ⟨B, hB⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2
