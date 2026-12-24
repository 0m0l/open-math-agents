import OMAReductions.R_oeis_a288139_R1_H2_R1

namespace OMA.A288139Injective

open OMA.S_oeis_a288139 OMA.R_oeis_a288139_R1

lemma next_fresh (l : List ℕ) : next l ∉ l := by
  let S : Set ℕ := {m | 0 < m ∧ m ∉ l ∧ wt (l.headD 0 + m) ≤ 4}
  have hS : S.Nonempty := by
    by_contra h
    have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hp := next_pos l
    change 1 ≤ sInf S at hp
    simp [he] at hp
  exact (Nat.sInf_mem hS).2.1

lemma term_mem (k : ℕ) : a (k + 1) ∈ terms k := by
  have hi : k < (terms k).reverse.length := by simp [terms_length]
  simp only [a, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
  rw [List.getD_eq_getElem _ _ hi]
  exact List.mem_reverse.mp (List.getElem_mem hi)

lemma term_after (k : ℕ) : a (k + 2) = next (terms k) := by
  have hi : k + 1 < (terms (k + 1)).reverse.length := by simp [terms_length]
  simp only [a, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
  rw [List.getD_eq_getElem _ _ hi, List.getElem_reverse]
  simp [terms, terms_length]

lemma earlier_mem {i k : ℕ} (h : i ≤ k) : a (i + 1) ∈ terms k := by
  induction h with
  | refl => exact term_mem i
  | step _ ih => exact List.mem_cons_of_mem _ ih

lemma different {i j : ℕ} (hij : i < j) : a (i + 1) ≠ a (j + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro heq
  have hm := earlier_mem (show i ≤ k by omega)
  rw [heq, term_after k] at hm
  exact next_fresh _ hm

end OMA.A288139Injective

namespace OMA.A288139FreshBound

open OMA.S_oeis_a288139 OMA.R_oeis_a288139_R1 OMA.A288139Injective

lemma head_term (k : ℕ) : (terms k).headD 0 = a (k + 1) := by
  cases k with
  | zero => rfl
  | succ k => exact (term_after k).symm

lemma missing_prefix {m : ℕ} (hm : ∀ n : ℕ, 0 < n → a n ≠ m) (k : ℕ) :
    m ∉ terms k := by
  induction k with
  | zero =>
    intro hx
    have hm1 : m = 1 := by simpa [terms] using hx
    exact hm 1 (by decide) (show a 1 = m from hm1.symm)
  | succ k ih =>
    intro hx
    rcases List.mem_cons.mp hx with heq | hmem
    · exact hm (k + 2) (by omega) ((term_after k).trans heq.symm)
    · exact ih hmem

lemma fresh_bound : ∀ m : ℕ, 0 < m → (∀ n : ℕ, 0 < n → a n ≠ m) →
    ∃ B : ℕ, ∀ n : ℕ, 0 < n → wt (a n + m) ≤ 4 → a n ≤ B := by
  intro m hm hmiss
  have hinj : Function.Injective (fun k : ℕ => a (k + 2)) := by
    intro i j heq
    rcases lt_trichotomy i j with h | h | h
    · exact (different (i := i + 1) (j := j + 1) (by omega) heq).elim
    · exact h
    · exact (different (i := j + 1) (j := i + 1) (by omega) heq.symm).elim
  let S : Set ℕ := (fun k : ℕ => a (k + 2)) ⁻¹' Set.Iic m
  have hfinite : S.Finite := Set.Finite.preimage hinj.injOn (Set.finite_Iic m)
  obtain ⟨B, hB⟩ := (hfinite.image (fun k => a (k + 1))).bddAbove
  refine ⟨B, ?_⟩
  intro n hn hwt
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  apply hB
  refine ⟨k, ?_, rfl⟩
  change a (k + 2) ≤ m
  rw [term_after k]
  apply Nat.sInf_le
  exact ⟨hm, missing_prefix hmiss k, by rwa [head_term]⟩

/-- An omission in A288139 forces arbitrarily long intervals of omitted values. -/
lemma arbitrarily_long_omissions {m : ℕ} (hm : 0 < m)
    (hmiss : ∀ n : ℕ, 0 < n → a n ≠ m) (L : ℕ) :
    ∃ s : ℕ, 0 < s ∧ ∀ d ≤ L, ∀ n : ℕ, 0 < n → a n ≠ s + d :=
  OMA.R_oeis_a288139_R1_H2_R1.gaps_of_missing fresh_bound hm hmiss L

end OMA.A288139FreshBound

/-!
The remaining hypothesis asks for a uniform additive bound on gaps. The
following partial estimate gives a multiplicative bound. At the first
crossing of s, every positive integer at least s is still unused. Rounding
the preceding term plus s upward to a number with at most four binary
ones therefore supplies an admissible candidate.
-/
namespace OMA.A288139Multiplicative

open OMA.S_oeis_a288139 OMA.R_oeis_a288139_R1

lemma dyadic_scale (z : ℕ) : 15 ≤ z → ∃ k : ℕ, 15 * 2 ^ k ≤ z ∧ z < 30 * 2 ^ k := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro hz
    by_cases h : z < 30
    · exact ⟨0, by simpa using hz, by simpa using h⟩
    obtain ⟨k, hlo, hhi⟩ := ih (z / 2) (by omega) (by omega)
    refine ⟨k + 1, ?_, ?_⟩ <;> rw [pow_succ] <;> omega

lemma scaled_weight (c k : ℕ) : wt (c * 2 ^ k) = wt c := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Nat.mul_comm, wt, Nat.digits_base_pow_mul (by decide) (Nat.pos_of_ne_zero hc)]
    simp [wt]

lemma small_weight (c : ℕ) (hc : c ≤ 30) : wt c ≤ 4 := by
  interval_cases c <;> decide

lemma upper_sparse (z : ℕ) : ∃ p : ℕ, z ≤ p ∧ 15 * p ≤ 16 * z ∧ wt p ≤ 4 := by
  by_cases hz : 15 ≤ z
  · obtain ⟨k, hlo, hhi⟩ := dyadic_scale z hz
    let D : ℕ := 2 ^ k
    let c : ℕ := (z + D - 1) / D
    have hD : 0 < D := pow_pos (by decide) _
    change 15 * D ≤ z at hlo
    change z < 30 * D at hhi
    have hc : c < 31 := (Nat.div_lt_iff_lt_mul hD).mpr (by omega)
    have hu : c * D ≤ z + D - 1 := Nat.div_mul_le_self _ _
    have he := Nat.mod_add_div (z + D - 1) D
    rw [Nat.mul_comm D] at he
    change (z + D - 1) % D + c * D = _ at he
    have hr := Nat.mod_lt (z + D - 1) hD
    exact ⟨c * D, by omega, by omega, (scaled_weight c k).symm ▸ small_weight c (by omega)⟩
  · exact ⟨z, le_rfl, by omega, small_weight z (by omega)⟩

open OMA.A288139Injective OMA.A288139FreshBound

lemma prefix_lt (k s : ℕ) (h : ∀ i ≤ k, a (i + 1) < s) : ∀ x ∈ terms k, x < s := by
  induction k with
  | zero =>
    intro x hx
    obtain rfl : x = 1 := by simpa [terms] using hx
    exact h 0 (by omega)
  | succ k ih =>
    intro x hx
    rcases List.mem_cons.mp hx with hfirst | hlater
    · simpa only [hfirst, ← term_after k] using h (k+1) (by omega)
    · exact ih (fun i hi => h i (by omega)) _ hlater

lemma multiplicative_coverage (s : ℕ) (hs : 0 < s) :
    ∃ n : ℕ, 0 < n ∧ s ≤ a n ∧ 15 * a n ≤ 17 * s := by
  classical
  have hinj : Function.Injective (fun k : ℕ => a (k+1)) := by
    intro i j heq
    rcases lt_trichotomy i j with h | h | h
    · exact (different h heq).elim
    · exact h
    · exact (different h heq.symm).elim
  have ex : ∃ k : ℕ, s ≤ a (k+1) := by
    by_contra! h
    exact (Set.infinite_range_of_injective hinj).not_bddAbove
      ⟨s, by rintro _ ⟨k, rfl⟩; exact (h k).le⟩
  have meet := Nat.find_spec ex
  cases hfirst : Nat.find ex with
  | zero =>
    rw [hfirst] at meet
    refine ⟨1, by decide, meet, ?_⟩
    change 15 * 1 ≤ 17 * s
    omega
  | succ k =>
    rw [hfirst] at meet
    have hall (i : ℕ) (hi : i ≤ k) : a (i+1) < s :=
      Nat.lt_of_not_ge (Nat.find_min ex (by omega : i < Nat.find ex))
    have hlast := hall k (by omega)
    obtain ⟨p, hlo, hhi, hw⟩ := upper_sparse (a (k+1) + s)
    have hnext : next (terms k) ≤ p - a (k+1) := by
      apply Nat.sInf_le
      refine ⟨by omega, ?_, ?_⟩
      · intro hmem
        have := prefix_lt k s hall _ hmem
        omega
      · rw [head_term, Nat.add_sub_of_le (by omega : a (k+1) ≤ p)]
        exact hw
    rw [← term_after k] at hnext
    exact ⟨k+2, by omega, meet, by omega⟩

end OMA.A288139Multiplicative


theorem OMA.solution : OMA.R_oeis_a288139_R1_H2_R1.H1 :=
  OMA.A288139FreshBound.fresh_bound
