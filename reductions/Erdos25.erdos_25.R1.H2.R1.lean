import OMAReductions.R_Erdos25_erdos_25_R1

namespace OMA.R_Erdos25_erdos_25_R1_H2_R1

open scoped Classical

/-- Finite sieves are eventually periodic, so their logarithmic means stabilize. -/
def H1 : Prop :=
  let mass (P : ℕ → Prop) (m : ℕ) : ℝ :=
    ∑ k ∈ (Finset.Iic m).filter P, (k : ℝ)⁻¹ / Real.log m

  ∀ (q r : ℕ → ℕ), (∀ i, 0 < q i) → StrictMono q → (∀ i, r i < q i) →
    ∀ (J : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      |mass (fun x => ∀ i < J, x < q i ∨ x % q i ≠ r i) m -
        mass (fun x => ∀ i < J, x < q i ∨ x % q i ≠ r i) n| ≤ ε

/-- Tail estimate on the union of late hits after removing all early hits.
This stronger sufficient condition does not require summing individual hit bounds. -/
def H2 : Prop :=
  let mass (P : ℕ → Prop) (m : ℕ) : ℝ :=
    ∑ k ∈ (Finset.Iic m).filter P, (k : ℝ)⁻¹ / Real.log m

  ∀ (q r : ℕ → ℕ), (∀ i, 0 < q i) → StrictMono q → (∀ i, r i < q i) →
    ∀ ε : ℝ, 0 < ε → ∃ J N : ℕ, ∀ m : ℕ, N ≤ m →
      mass (fun x => (∀ i < J, x < q i ∨ x % q i ≠ r i) ∧
        ∃ i ≥ J, q i ≤ x ∧ x % q i = r i) m ≤ ε

theorem main : H1 → H2 → OMA.R_Erdos25_erdos_25_R1.H2 := by
  intro finiteSieve tailBound q r hq hm hr K hK
  let mass (P : ℕ → Prop) (m : ℕ) : ℝ :=
    ∑ k ∈ (Finset.Iic m).filter P, (k : ℝ)⁻¹ / Real.log m

  let survives (J x : ℕ) : Prop :=
    ∀ i < J, x < q i ∨ x % q i ≠ r i

  let lost (J x : ℕ) : Prop :=
    survives J x ∧ ∃ i ≥ J, q i ≤ x ∧ x % q i = r i
  let ε : ℝ := (1 / (K : ℝ)) / 2
  have hε : 0 < ε := by
    have : 0 < K := hK
    unfold ε
    positivity
  obtain ⟨J, A, ha⟩ := tailBound q r hq hm hr ε hε
  obtain ⟨B, hb⟩ := finiteSieve q r hq hm hr J ε hε
  let P : ℕ → Prop := fun x => ∀ i, x < q i ∨ x % q i ≠ r i
  change ∀ m : ℕ, A ≤ m → mass (lost J) m ≤ ε at ha
  change ∀ m n : ℕ, B ≤ m → B ≤ n → |mass (survives J) m - mass (survives J) n| ≤ ε at hb
  letI : DecidablePred (lost J) := fun x => Classical.propDecidable (lost J x)
  letI : DecidablePred (survives J) := fun x => Classical.propDecidable (survives J x)
  have splitMass (t : ℕ) :
      mass P t + mass (lost J) t = mass (survives J) t := by
    have leftPart : ((Finset.Iic t).filter (survives J)).filter P =
        (Finset.Iic t).filter P := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun i _ => h.2 i⟩, h.2⟩⟩
    have rightPart : ((Finset.Iic t).filter (survives J)).filter (fun x => ¬ P x) =
        (Finset.Iic t).filter (lost J) := by
      ext x
      simp only [Finset.mem_filter, lost, P]
      constructor
      · rintro ⟨⟨hx, hs⟩, hn⟩
        push Not at hn
        obtain ⟨i, hi, he⟩ := hn
        refine ⟨hx, hs, i, le_of_not_gt ?_, hi, he⟩
        intro hij
        exact (hs i hij).elim (not_lt_of_ge hi) (fun h => h he)
      · rintro ⟨hx, hs, i, _, hi, he⟩
        exact ⟨⟨hx, hs⟩, fun h => (h i).elim (not_lt_of_ge hi) (fun hn => hn he)⟩
    unfold mass
    rw [← leftPart, ← rightPart, Finset.sum_filter_add_sum_filter_not]
  have nonneg (t : ℕ) (ht : 1 ≤ t) : 0 ≤ mass (lost J) t := by
    have hl : 0 ≤ Real.log t := Real.log_nonneg (by exact_mod_cast ht)
    exact Finset.sum_nonneg fun k _ => div_nonneg (by positivity) hl
  refine ⟨max 1 (max A B), ?_⟩
  intro m n hm' hn'
  obtain ⟨hm1, hmA, hmB⟩ := (show 1 ≤ m ∧ A ≤ m ∧ B ≤ m by simpa using hm')
  obtain ⟨hn1, hnA, hnB⟩ := (show 1 ≤ n ∧ A ≤ n ∧ B ≤ n by simpa using hn')
  change |mass P m - mass P n| ≤ 1 / (K : ℝ)
  rw [show 1 / (K : ℝ) = ε + ε by unfold ε; ring]
  obtain ⟨lo, hi⟩ := abs_le.mp (hb m n hmB hnB)
  apply abs_le.mpr
  constructor
  · linarith only [lo, splitMass m, splitMass n, ha m hmA, nonneg n hn1]
  · linarith only [hi, splitMass m, splitMass n, ha n hnA, nonneg m hm1]

end OMA.R_Erdos25_erdos_25_R1_H2_R1
