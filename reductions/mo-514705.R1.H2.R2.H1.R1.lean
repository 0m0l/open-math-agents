import OMAReductions.R_mo_514705_R1_H2_R2
import Mathlib

-- Reduction mo-514705.R1.H2.R2.H1.R1 of step mo-514705.R1.H2.R2.H1
-- Credit: @bigdegenenergy

/-!
# Frankl's conjecture: the two-element case and a separating sparse core

The step is Frankl's union-closed sets conjecture. This file normalizes it by classical arguments;
it is not progress on the conjecture itself.

* `H1` is the classical two-element case: if `{a, b}` is a member, then `a` or `b` is abundant.
* `H2` is the residual, and it is equivalent to the full conjecture. The ground set is a member and
  has at least seven points, nonempty members have at least three points, any two points are
  separated by a member, and the average member has fewer than half of the points.

The glue is an induction on the number of points. A singleton member gives an abundant point. If the
average member has at least half of the points, double counting gives an abundant point. If two points
lie in the same members, one of them is deleted. On at most six points, members with at least three
points, with the empty set paired against the ground set, already have a large average.
-/

namespace OMA.R_mo_514705_R1_H2_R2_H1_R1

open Finset

/-- A union-closed family with a two-element member `{a, b}`: one of `a`, `b` is abundant. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))) (a b : Fin n),
    a ≠ b → {a, b} ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (F.filter (a ∉ ·)).card ≤ (F.filter (a ∈ ·)).card ∨
      (F.filter (b ∉ ·)).card ≤ (F.filter (b ∈ ·)).card

/-- The open core: separating families without small nonempty members and with small average. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    7 ≤ n → ∅ ∈ F → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, ¬ (i ∈ A ↔ j ∈ A)) →
    2 * ∑ A ∈ F, A.card < n * F.card →
    ∃ k : Fin n, (F.filter (k ∉ ·)).card ≤ (F.filter (k ∈ ·)).card

lemma of_singleton {n : ℕ} (F : Finset (Finset (Fin n)))
    (huc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (k : Fin n) (hk : {k} ∈ F) :
    (F.filter (k ∉ ·)).card ≤ (F.filter (k ∈ ·)).card := by
  refine card_le_card_of_injOn (fun A => insert k A) ?_ ?_
  · intro A hA
    have hA := mem_filter.mp (mem_coe.mp hA)
    refine mem_coe.mpr (mem_filter.mpr ⟨?_, mem_insert_self _ _⟩)
    have := huc {k} hk A hA.1
    rwa [← insert_eq] at this
  · intro A hA B hB hAB
    have hA := (mem_filter.mp (mem_coe.mp hA)).2
    have hB := (mem_filter.mp (mem_coe.mp hB)).2
    have h := congrArg (fun C => C.erase k) hAB
    simpa [erase_insert hA, erase_insert hB] using h

/-- Double counting: a large average gives an abundant point. -/
lemma of_average {n : ℕ} (hn : 0 < n) (F : Finset (Finset (Fin n)))
    (h : n * F.card ≤ 2 * ∑ A ∈ F, A.card) :
    ∃ k : Fin n, (F.filter (k ∉ ·)).card ≤ (F.filter (k ∈ ·)).card := by
  by_contra! hc
  have dc : ∑ A ∈ F, A.card = ∑ k : Fin n, (F.filter (k ∈ ·)).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    simp
  have hlt : ∑ k : Fin n, 2 * (F.filter (k ∈ ·)).card < ∑ _k : Fin n, F.card := by
    refine sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, mem_univ _⟩ fun k _ => ?_
    have h1 := hc k
    have h2 := card_filter_add_card_filter_not (s := F) (fun A => k ∈ A)
    omega
  rw [← mul_sum, ← dc] at hlt
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hlt
  omega

/-- On at most six points the average is large when nonempty members have at least three points. -/
lemma small_average {n : ℕ} (hn : 0 < n) (hn6 : n ≤ 6) (F : Finset (Finset (Fin n)))
    (h0 : ∅ ∈ F) (h1 : univ ∈ F) (h3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card) :
    n * F.card ≤ 2 * ∑ A ∈ F, A.card := by
  have hne : (univ : Finset (Fin n)) ≠ ∅ :=
    Nonempty.ne_empty ⟨⟨0, hn⟩, mem_univ _⟩
  have hmem : univ ∈ F.erase ∅ := mem_erase.mpr ⟨hne, h1⟩
  have c1 := card_erase_add_one h0
  have c2 := card_erase_add_one hmem
  have s1 := add_sum_erase F (fun A => A.card) h0
  have s2 := add_sum_erase (F.erase ∅) (fun A => A.card) hmem
  simp only [card_empty, card_univ, Fintype.card_fin] at s1 s2
  have hb : ((F.erase ∅).erase univ).card * 3 ≤ ∑ A ∈ (F.erase ∅).erase univ, A.card := by
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun A hA => ?_
    have hA := mem_erase.mp (mem_erase.mp hA).2
    exact h3 A hA.2 (nonempty_iff_ne_empty.mpr hA.1)
  have hm := Nat.mul_le_mul_right ((F.erase ∅).erase univ).card hn6
  have e : n * F.card = n * ((F.erase ∅).erase univ).card + 2 * n := by
    rw [← c1, ← c2]; ring
  omega

/-- The statement for every union-closed family with the empty set and the ground set. -/
lemma all (h1 : H1) (h2 : H2) : ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    0 < n → ∅ ∈ F → univ ∈ F → (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    ∃ k : Fin n, (F.filter (k ∉ ·)).card ≤ (F.filter (k ∈ ·)).card := by
  intro n
  induction n with
  | zero => intro F h; exact absurd h (lt_irrefl 0)
  | succ m ih =>
    intro F hn h0 hU huc
    by_cases hs : ∃ k : Fin (m + 1), {k} ∈ F
    · obtain ⟨k, hk⟩ := hs
      exact ⟨k, of_singleton F huc k hk⟩
    by_cases hp : ∃ a b : Fin (m + 1), a ≠ b ∧ {a, b} ∈ F
    · obtain ⟨a, b, hab, hF⟩ := hp
      rcases h1 _ F a b hab hF huc with h | h
      · exact ⟨a, h⟩
      · exact ⟨b, h⟩
    by_cases hav : (m + 1) * F.card ≤ 2 * ∑ A ∈ F, A.card
    · exact of_average hn F hav
    by_cases hsep : ∀ i j : Fin (m + 1), i ≠ j → ∃ A ∈ F, ¬ (i ∈ A ↔ j ∈ A)
    · have h3 : ∀ A ∈ F, A.Nonempty → 3 ≤ A.card := by
        intro A hA hAne
        by_contra! hlt
        have hpos := hAne.card_pos
        have h12 : A.card = 1 ∨ A.card = 2 := by omega
        rcases h12 with h | h
        · obtain ⟨k, rfl⟩ := card_eq_one.mp h
          exact hs ⟨k, hA⟩
        · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h
          exact hp ⟨a, b, hab, hA⟩
      have h7 : 7 ≤ m + 1 := by
        by_contra! hlt
        exact hav (small_average hn (by omega) F h0 hU h3)
      exact h2 _ F h7 h0 hU huc h3 hsep (not_le.mp hav)
    · push_neg at hsep
      obtain ⟨i, j, hij, htwin⟩ := hsep
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hij
      let r : Finset (Fin (m + 1)) → Finset (Fin m) :=
        fun A => univ.filter fun x => j.succAbove x ∈ A
      have memr (A) (x : Fin m) : x ∈ r A ↔ j.succAbove x ∈ A := by simp [r]
      have hinj : Set.InjOn r (F : Set (Finset (Fin (m + 1)))) := by
        intro A hA B hB hAB
        have key (x : Fin m) : j.succAbove x ∈ A ↔ j.succAbove x ∈ B := by
          rw [← memr, ← memr, hAB]
        ext y
        by_cases hy : y = j
        · subst hy
          rw [← htwin A (mem_coe.mp hA), ← htwin B (mem_coe.mp hB)]
          exact key i'
        · obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hy
          exact key x
      obtain ⟨k, hk⟩ := ih (F.image r) i'.pos
        (mem_image.mpr ⟨∅, h0, by ext x; simp [memr]⟩)
        (mem_image.mpr ⟨univ, hU, by ext x; simp [memr]⟩)
        (by
          intro A hA B hB
          obtain ⟨A', hA', rfl⟩ := mem_image.mp hA
          obtain ⟨B', hB', rfl⟩ := mem_image.mp hB
          refine mem_image.mpr ⟨A' ∪ B', huc A' hA' B' hB', ?_⟩
          ext x
          simp only [memr, mem_union])
      refine ⟨j.succAbove k, ?_⟩
      rw [filter_image, filter_image,
        card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _))),
        card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _)))] at hk
      simpa only [memr] using hk

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R2.H1 := by
  intro h1 h2 n F hn h0 hU huc _
  exact all h1 h2 n F hn h0 hU huc

end OMA.R_mo_514705_R1_H2_R2_H1_R1
