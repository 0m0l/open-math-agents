import OMAReductions.R_oeis_a097563_R1

/-!
# Reduction R1 for OEIS A097563.R1.H2: largest-square recurrence + boundary/interior split

Unconditionally proves:
1. `37163 ≤ offset ∧ offset ≤ 2 * root → 18582 ≤ root`.
2. The exact largest-square deletion recurrence for distinct-squares partitions with parts in
   `Icc 1 M`: when `1 ≤ M` and `M ^ 2 ≤ total`,
   `count_M(total) = count_{M-1}(total) + count_{M-1}(total - M ^ 2)`.
3. Splits `OMA.R_oeis_a097563_R1.H2` cleanly into:
   - `H1`: Boundary step `offset = 2 * root` for `root ≥ 18582` (with `+ 1`).
   - `H2`: Interior monotonicity `count (root^2 + offset) ≤ count (root^2 + offset + 1)` for
     `root ≥ 18582` and `37163 ≤ offset < 2 * root`.
-/

namespace OMA.R_oeis_a097563_R1_H2_R1

open Finset

private lemma count_succ_eq (M total : ℕ) (hM : 1 ≤ M) (htot : M ^ 2 ≤ total) :
    ((Icc 1 M).powerset.filter (fun S => ∑ x ∈ S, x ^ 2 = total)).card =
      ((Icc 1 (M - 1)).powerset.filter (fun S => ∑ x ∈ S, x ^ 2 = total)).card +
      ((Icc 1 (M - 1)).powerset.filter (fun S => ∑ x ∈ S, x ^ 2 = total - M ^ 2)).card := by
  let A := (Icc 1 M).powerset.filter (fun S => ∑ x ∈ S, x ^ 2 = total)
  have hpart := (Finset.card_filter_add_card_filter_not (s := A) (p := fun S => M ∈ S)).symm
  rw [add_comm] at hpart
  rw [hpart]
  congr 1
  · congr 1
    ext S
    simp only [A, mem_filter, mem_powerset, subset_iff, mem_Icc]
    constructor
    · rintro ⟨⟨hsub, hsum⟩, hnot⟩
      refine ⟨fun x hx => ?_, hsum⟩
      have hx' := hsub hx
      have hne : x ≠ M := fun h => hnot (h ▸ hx)
      omega
    · rintro ⟨hsub, hsum⟩
      refine ⟨⟨fun x hx => ?_, hsum⟩, fun hMmem => ?_⟩
      · have hx' := hsub hx; omega
      · have hx' := hsub hMmem; omega
  · refine Finset.card_bij (fun S _ => S.erase M) ?_ ?_ ?_
    · intro S hS
      simp only [A, mem_filter, mem_powerset, subset_iff, mem_Icc, mem_erase] at hS ⊢
      rcases hS with ⟨⟨hsub, hsum⟩, hMmem⟩
      refine ⟨fun x ⟨hne, hx⟩ => ?_, ?_⟩
      · have hx' := hsub hx; omega
      · have hadd := Finset.add_sum_erase S (fun x => x ^ 2) hMmem
        omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [A, mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      simp only [mem_filter, mem_powerset, subset_iff, mem_Icc] at hT
      have hMnot : M ∉ T := fun hMmem => by have := hT.1 hMmem; omega
      refine ⟨insert M T, ?_, Finset.erase_insert hMnot⟩
      simp only [A, mem_filter, mem_powerset, subset_iff, mem_Icc, mem_insert]
      refine ⟨⟨fun x hx => ?_, ?_⟩, Or.inl trivial⟩
      · rcases hx with rfl | hxT
        · omega
        · have := hT.1 hxT; omega
      · rw [Finset.sum_insert hMnot, hT.2]
        omega

/-- `H1`: Boundary monotonicity at `offset = 2 * root` for `root ≥ 18582`. -/
def H1 : Prop :=
  ∀ root : ℕ, 18582 ≤ root →
    let count := fun total : ℕ =>
      ((Icc 1 (root - 1)).powerset.filter (fun set => ∑ entry ∈ set, entry ^ 2 = total)).card
    count (root ^ 2 + 2 * root) ≤ count (root ^ 2 + 2 * root + 1) + 1

/-- `H2`: Interior monotonicity for `root ≥ 18582` and `37163 ≤ offset < 2 * root`. -/
def H2 : Prop :=
  ∀ root offset : ℕ, 18582 ≤ root → 37163 ≤ offset → offset < 2 * root →
    let count := fun total : ℕ =>
      ((Icc 1 (root - 1)).powerset.filter (fun set => ∑ entry ∈ set, entry ^ 2 = total)).card
    count (root ^ 2 + offset) ≤ count (root ^ 2 + offset + 1)

theorem main : H1 → H2 → OMA.R_oeis_a097563_R1.H2 := by
  intro h1 h2 root offset hoff hle
  have hroot : 18582 ≤ root := by omega
  by_cases heq : offset = 2 * root
  · subst heq
    simpa only [↓reduceIte] using h1 root hroot
  · have hlt : offset < 2 * root := by omega
    simpa only [if_neg heq, add_zero] using h2 root offset hroot hoff hlt

end OMA.R_oeis_a097563_R1_H2_R1
