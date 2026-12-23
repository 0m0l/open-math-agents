import FormalConjectures.ErdosProblems.«774»
import Mathlib.Combinatorics.Compactness
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity

-- Credit: @TanmayPatil-1
-- SPDX-License-Identifier: Apache-2.0
/-
A reduction of the full dissociated partition question, Erdős 774.

The proposed proof by Tanmay Patil's project with OpenAI Codex is at
https://github.com/TanmayPatil-1/math-research-records/tree/a488150c89ad36b5dbf9fe7884024a8b701fe0d9/records/erdos-774-dissociated
This file separates the geometric selection problem from the counting
problem. It verifies the implication in Lean. The two hypotheses need
their own proofs. The account holder directed this AI-assisted research.

A level i provides the set S i of available vertices. At level h the
forbidden primary groups are E with R h S E. A list of groups is counted
only when many vertices occur exactly once, total membership is bounded
and the labels are nearly constant in each group. Slots in a list may
repeat. The last sum is the total Hamming cost, with multiplicity.

The final color combines a residue of the level and a bit string.
A hypothetical collision of subset sums supplies a signed relation.
After cancellation, choose h maximizing the number of terms at that
level divided by 2^h. This gives both the primary group and the bounds on
all other terms, including those at lower levels. Rado selection gives
a single coloring on the infinite set.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos774_erdos_774_R2

/-- A selection principle for arbitrary monotone families of primary groups.
It mentions neither subset sums nor dissociation. The proposed geometric
argument uses Sections 2 to 4 and 6 of the manuscript, with the sampling
part of Section 5 to pass to lists. -/
def H1 : Prop :=
  ∀ s : ℕ, 8 ≤ s →
  let b := s ^ 4
  ∀ F : Finset ℕ, F.Nonempty → ∃ k : ℕ,
  ∀ R : Fin (k + 1) → (Fin (k + 1) → Finset ℕ) → Finset ℕ → Prop,
  (∀ h S E, R h S E → E.Nonempty ∧ E ⊆ S h) →
  (∀ h S T E, (∀ i, S i ⊆ T i) → R h S E → R h T E) →
  (∀ (h : Fin (k + 1)) (S : Fin (k + 1) → Finset ℕ) (M : ℝ),
    0 < M → (∀ j, S j ⊆ F) →
    (∀ j, ((S j).card : ℝ) * 4 ^ j.val ≤ 16 * M * 4 ^ h.val) →
    ∃ bad : Finset (↥(S h) → Fin b → Bool),
      4 * bad.card ≤ Fintype.card (↥(S h) → Fin b → Bool) ∧
      ∀ (f : ℕ → Fin b → Bool) (m : ℕ) (B : Fin m → Finset ℕ)
        (c : Fin m → Fin b → Bool),
        (∀ a, R h S (B a)) →
        M ≤ 8 * (((S h).filter fun v =>
          (univ.filter fun a : Fin m => v ∈ B a).card = 1).card : ℝ) →
        (∑ a, ((B a).card : ℝ)) ≤ 128 * M →
        (∑ a, ∑ v ∈ B a,
          ((univ.filter fun l : Fin b => f v l ≠ c a l).card : ℝ))
          ≤ 524288 * (s : ℝ) ^ 3 * M →
        (fun v : ↥(S h) => f v.val) ∈ bad) →
  ∃ (u : ℕ → Fin (k + 1)) (f : ℕ → Fin b → Bool),
    ∀ h E, R h (fun j => F.filter (fun v => u v = j)) E →
    ∀ c : Fin b → Bool, ¬ (∀ v ∈ E, f v = c)

/-- A single-level counting estimate for signed relations, with all
availability sets fixed. The extraction hypothesis is only on the
primary set. The conclusion bounds a fraction of the labelings and
requires no partition or choice of levels. See Section 5. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ s : ℕ, 8 ≤ s ∧
  let b := s ^ 4
  ∀ k : ℕ,
  let R := fun (h : Fin (k + 1)) (S : Fin (k + 1) → Finset ℕ) (E : Finset ℕ) =>
    E.Nonempty ∧
    ∃ U W : Fin (k + 1) → Finset ℕ,
      E = U h ∪ W h ∧
      (∀ j, U j ⊆ S j ∧ W j ⊆ S j ∧ Disjoint (U j) (W j) ∧
        (U j ∪ W j).card * 2 ^ h.val ≤ E.card * 2 ^ j.val ∧
        ((U j ∪ W j).Nonempty → j.val % b = h.val % b)) ∧
      (∑ j, ∑ v ∈ U j, v) = ∑ j, ∑ v ∈ W j, v
  ∀ (h : Fin (k + 1)) (S : Fin (k + 1) → Finset ℕ) (M : ℝ),
    0 < M →
    (∀ j, ((S j).card : ℝ) * 4 ^ j.val ≤ 16 * M * 4 ^ h.val) →
    (∀ B ⊆ S h, ∃ D ⊆ B, δ * B.card ≤ (D.card : ℝ) ∧
      Set.IsDissociated (↑D : Set ℕ)) →
    ∃ bad : Finset (↥(S h) → Fin b → Bool),
      4 * bad.card ≤ Fintype.card (↥(S h) → Fin b → Bool) ∧
      ∀ (f : ℕ → Fin b → Bool) (m : ℕ) (B : Fin m → Finset ℕ)
        (c : Fin m → Fin b → Bool),
        (∀ a, R h S (B a)) →
        M ≤ 8 * (((S h).filter fun v =>
          (univ.filter fun a : Fin m => v ∈ B a).card = 1).card : ℝ) →
        (∑ a, ((B a).card : ℝ)) ≤ 128 * M →
        (∑ a, ∑ v ∈ B a,
          ((univ.filter fun l : Fin b => f v l ≠ c a l).card : ℝ))
          ≤ 524288 * (s : ℝ) ^ 3 * M →
        (fun v : ↥(S h) => f v.val) ∈ bad


/-- A finite palette can be fixed before applying Rado selection. -/
theorem pass_to_sets {ι : Type} [Finite ι] (A : Set ℕ)
    (hfinite : ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ A →
      ∃ f : ℕ → ι, ∀ i : ι, Set.IsDissociated {v | v ∈ F ∧ f v = i}) :
    ∃ T : Set (Set ℕ), (∀ S ∈ T, Set.IsDissociated S) ∧ T.Finite ∧ A = ⋃₀ T := by
  choose g hg using fun F : Finset ℕ =>
    hfinite (F.filter (· ∈ A)) (fun v hv => (mem_filter.mp hv).2)
  obtain ⟨f, hf⟩ := Finset.rado_selection (β := fun _ => ι) g
  refine ⟨Set.range fun i => {v | v ∈ A ∧ f v = i}, ?_, Set.finite_range _, ?_⟩
  · rintro S ⟨i, rfl⟩ X hX Y hY heq
    obtain ⟨T, hT, agree⟩ := hf (X ∪ Y)
    have sub : ∀ v ∈ X ∪ Y, v ∈ A ∧ f v = i := by
      intro v hv
      exact (mem_union.mp hv).elim (fun h => hX h) (fun h => hY h)
    have full : ∀ v ∈ X ∪ Y, v ∈ T.filter (· ∈ A) ∧ g T v = i := by
      intro v hv
      exact ⟨mem_filter.mpr ⟨hT hv, (sub v hv).1⟩,
        (agree v hv).symm.trans (sub v hv).2⟩
    exact hg T i (fun v hv => full v (mem_union_left _ hv))
      (fun v hv => full v (mem_union_right _ hv)) heq
  · ext v
    constructor
    · intro hv
      exact Set.mem_sUnion.mpr ⟨_, ⟨f v, rfl⟩, hv, rfl⟩
    · intro hv
      obtain ⟨S, ⟨i, rfl⟩, hs⟩ := Set.mem_sUnion.mp hv
      exact hs.1

/-- Cancellation leaves two disjoint sides, possibly with one side empty. -/
theorem cancel_collision (X Y : Finset ℕ) (hne : X ≠ Y)
    (heq : ∑ x ∈ X, x = ∑ y ∈ Y, y) :
    ∃ U W : Finset ℕ, U ⊆ X ∧ W ⊆ Y ∧ Disjoint U W ∧
        (U ∪ W).Nonempty ∧ (∑ u ∈ U, u) = ∑ w ∈ W, w := by
  refine ⟨X \ (X ∩ Y), Y \ (X ∩ Y), sdiff_subset, sdiff_subset,
    disjoint_left.mpr ?_, ?_, ?_⟩
  · intro x hu hw
    exact (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨(mem_sdiff.mp hu).1, (mem_sdiff.mp hw).1⟩)
  · by_contra h
    apply hne
    ext v
    constructor
    · intro hx
      by_contra hy
      exact h ⟨v, mem_union_left _ (mem_sdiff.mpr
        ⟨hx, fun hi => hy (mem_inter.mp hi).2⟩)⟩
    · intro hy
      by_contra hx
      exact h ⟨v, mem_union_right _ (mem_sdiff.mpr
        ⟨hy, fun hi => hx (mem_inter.mp hi).1⟩)⟩
  · exact Nat.add_right_cancel ((sum_sdiff (f := id) (inter_subset_left (s₁ := X)
      (s₂ := Y))).trans (heq.trans
        (sum_sdiff (f := id) (inter_subset_right (s₁ := X) (s₂ := Y))).symm))

/-- A dominant level with all comparisons stated over the naturals. -/
theorem dominant {k : ℕ} (E : Fin (k + 1) → Finset ℕ)
    (hne : ∃ j, (E j).Nonempty) :
    ∃ h, (E h).Nonempty ∧
      ∀ j, (E j).card * 2 ^ h.val ≤ (E h).card * 2 ^ j.val := by
  obtain ⟨h, _, hh⟩ := exists_max_image univ
    (fun j => ((E j).card : ℝ) / 2 ^ j.val) univ_nonempty
  have bound (j : Fin (k + 1)) :
      (E j).card * 2 ^ h.val ≤ (E h).card * 2 ^ j.val := by
    have hle := (div_le_div_iff₀ (by positivity : (0:ℝ) < 2 ^ j.val)
      (by positivity : (0:ℝ) < 2 ^ h.val)).mp (hh j (mem_univ _))
    exact_mod_cast hle
  refine ⟨h, card_pos.mp ?_, bound⟩
  obtain ⟨j, hj⟩ := hne
  have hpos := card_pos.mpr hj
  by_contra! hz
  have hb := bound j
  rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hb
  exact (not_le_of_gt (by positivity)) hb




theorem main : H1 → H2 → type_of% @Erdos774.erdos_774 := by
  intro select count A _ hA
  obtain ⟨δ, hδ, extA⟩ := hA
  obtain ⟨s, hs, bound⟩ := count δ hδ
  let b := s ^ 4
  have hb : 0 < b := Nat.pow_pos (by omega : 0 < s)
  apply pass_to_sets (ι := Fin b × (Fin b → Bool)) A
  intro F hF
  by_cases ne : F.Nonempty
  case neg =>
    refine ⟨fun _ => (⟨0, hb⟩, fun _ => false), ?_⟩
    intro i X hX Y hY _
    exact (eq_empty_of_forall_notMem (fun v hv => ne ⟨v, (hX hv).1⟩)).trans
      (eq_empty_of_forall_notMem (fun v hv => ne ⟨v, (hY hv).1⟩)).symm
  obtain ⟨k, chooseLayers⟩ := select s hs F ne
  let R := fun (h : Fin (k + 1)) (S : Fin (k + 1) → Finset ℕ) (E : Finset ℕ) =>
    E.Nonempty ∧
    ∃ U W : Fin (k + 1) → Finset ℕ,
      E = U h ∪ W h ∧
      (∀ j, U j ⊆ S j ∧ W j ⊆ S j ∧ Disjoint (U j) (W j) ∧
        (U j ∪ W j).card * 2 ^ h.val ≤ E.card * 2 ^ j.val ∧
        ((U j ∪ W j).Nonempty → j.val % b = h.val % b)) ∧
      (∑ j, ∑ v ∈ U j, v) = ∑ j, ∑ v ∈ W j, v
  have support : ∀ h S E, R h S E → E.Nonempty ∧ E ⊆ S h := by
    rintro h S E ⟨ha, U, W, e, incl, _⟩
    exact ⟨ha, e.symm ▸ union_subset (incl h).1 (incl h).2.1⟩
  have grow : ∀ h S T E, (∀ i, S i ⊆ T i) → R h S E → R h T E := by
    rintro h S T E sub ⟨ha, U, W, e, incl, eq⟩
    refine ⟨ha, U, W, e, ?_, eq⟩
    intro j
    exact ⟨(incl j).1.trans (sub j), (incl j).2.1.trans (sub j), (incl j).2.2⟩
  obtain ⟨u, f, good⟩ := chooseLayers R support grow (by
    intro h S M hM sub size
    apply bound k h S M hM size
    intro B hB
    exact extA B (fun _ hv => hF (sub h (hB hv))))
  let color (v : ℕ) : Fin b × (Fin b → Bool) :=
    (⟨(u v).val % b, Nat.mod_lt _ hb⟩, f v)
  refine ⟨color, ?_⟩
  intro i X hX Y hY heq
  by_contra hne
  obtain ⟨U, W, sU, sW, disj, nonempty, equal⟩ := cancel_collision X Y hne heq
  let P (j : Fin (k + 1)) := U.filter fun v => u v = j
  let N (j : Fin (k + 1)) := W.filter fun v => u v = j
  let E (j : Fin (k + 1)) := P j ∪ N j
  have info (j) (v : ℕ) (hv : v ∈ E j) : v ∈ F ∧ u v = j ∧ color v = i := by
    rcases mem_union.mp hv with h | h
    · obtain ⟨hv', lev⟩ := mem_filter.mp h
      exact ⟨(hX (sU hv')).1, lev, (hX (sU hv')).2⟩
    · obtain ⟨hv', lev⟩ := mem_filter.mp h
      exact ⟨(hY (sW hv')).1, lev, (hY (sW hv')).2⟩
  have live : ∃ j, (E j).Nonempty := by
    obtain ⟨v, hv⟩ := nonempty
    refine ⟨u v, v, ?_⟩
    rcases mem_union.mp hv with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨h, rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h, rfl⟩)
  obtain ⟨h, alive, dom⟩ := dominant E live
  have residue (j) (hj : (E j).Nonempty) : j.val % b = i.1.val := by
    obtain ⟨v, hv⟩ := hj
    obtain ⟨_, lev, col⟩ := info j v hv
    rw [← lev, ← col]
  apply good h (E h) _ i.2 (fun v hv => congrArg Prod.snd (info h v hv).2.2)
  refine ⟨alive, P, N, rfl, ?_, ?_⟩
  · intro j
    have incl : E j ⊆ F.filter (fun v => u v = j) :=
      fun v hv => mem_filter.mpr ⟨(info j v hv).1, (info j v hv).2.1⟩
    exact ⟨subset_union_left.trans incl, subset_union_right.trans incl,
      disj.mono (filter_subset _ _) (filter_subset _ _), dom j,
      fun hj => (residue j hj).trans (residue h alive).symm⟩
  · exact (sum_fiberwise U u id).trans (equal.trans (sum_fiberwise W u id).symm)

end OMA.R_Erdos774_erdos_774_R2
