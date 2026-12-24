import OMAReductions.R_Green14_W_3_16_R3_H2_R1
import Mathlib

/-! Split by whether the first unequal reflection pair lies in the central eight positions. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1

open Set

private abbrev Point := Icc (1 : ℕ) 238

private def mirror (x : Point) : Point :=
  ⟨239 - x.val, by have := x.property; simp only [mem_Icc] at *; omega⟩

private def Mono (c : Point → Fin 2) (k : ℕ) (b : Fin 2) : Prop :=
  ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + (k - 1) * d ≤ 238 ∧
    ∀ x : Point, (∃ i < k, x.val = a + i * d) → c x = b

private def Avoids (c : Point → Fin 2) : Prop := ¬ Mono c 3 0 ∧ ¬ Mono c 16 1

private def Cover (c : Point → Fin 2) : Prop :=
  ∀ a d : ℕ, 1 ≤ a → 0 < d → a + 8 * d ≤ 238 →
    ∃ x : Point, (∃ i < 9, x.val = a + i * d) ∧ c x = 1 ∧ c (mirror x) = 1

private def First (c : Point → Fin 2) (x : Point) : Prop :=
  c x = 0 ∧ c (mirror x) = 1 ∧ ∀ y : Point, y.val < x.val → c (mirror y) = c y

private def cutoff : ℕ := 115

private def fold (i : ℕ) : ℕ := min i (239 - i)

/-- The common red set when there is exactly one unequal reflection pair. -/
private def SingleObstruction : Prop :=
  ∀ p : ℕ, 1 ≤ p → p ≤ cutoff → ∀ r : ℕ → Prop, ¬ r p →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      ∃ i < 3, ¬ r (fold (a + i * d))) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 15 * d ≤ 238 →
      (∃ i < 16, r (fold (a + i * d))) ∨
        ((∃ i < 16, a + i * d = p) ∧ (∃ i < 16, a + i * d = 239 - p))) →
    (∀ a d : ℕ, 1 ≤ a → 0 < d → a + 2 * d ≤ 238 →
      (∃ i < 3, a + i * d = p) →
      ∃ i < 3, a + i * d ≠ p ∧ ¬ r (fold (a + i * d))) →
    False

private theorem mirror_twice (x : Point) : mirror (mirror x) = x := by
  apply Subtype.ext
  change 239 - (239 - x.val) = x.val
  have := x.property.2
  omega

private theorem fold_left {x : Point} (hx : x.val ≤ 119) : fold x.val = x.val :=
  min_eq_left (by omega)

private theorem blue_of_not_red {b : Fin 2} (h : b ≠ 0) : b = 1 := by
  fin_cases b <;> simp_all

private theorem red_pair {c : Point → Fin 2} {y : Point} :
    (∃ z : Point, z.val = fold y.val ∧ c z = 0 ∧ c (mirror z) = 0) ↔
      c y = 0 ∧ c (mirror y) = 0 := by
  by_cases h : y.val ≤ 119
  · rw [fold_left h]
    exact ⟨fun ⟨z, hz, hcols⟩ => (Subtype.ext hz : z = y) ▸ hcols,
      fun hcols => ⟨y, rfl, hcols⟩⟩
  · have he : fold y.val = (mirror y).val := by
      change min y.val (239 - y.val) = 239 - y.val
      exact min_eq_right (by omega)
    rw [he]
    constructor
    · rintro ⟨z, hz, hcols⟩
      have heq : z = mirror y := Subtype.ext hz
      subst z
      simpa only [mirror_twice, and_comm] using hcols
    · rintro ⟨hy, hm⟩
      exact ⟨mirror y, rfl, hm, by simpa only [mirror_twice] using hy⟩

private theorem agreed_of_single {c : Point → Fin 2} {x : Point}
    (hs : ∀ z : Point, z.val ≤ 119 → z ≠ x → c (mirror z) = c z)
    {y : Point} (hy : y ≠ x) (hm : y ≠ mirror x) : c (mirror y) = c y := by
  by_cases h : y.val ≤ 119
  · exact hs y h hy
  · have hmy : (mirror y).val ≤ 119 := by
      change 239 - y.val ≤ 119
      omega
    have hneq : mirror y ≠ x := by
      intro he
      apply hm
      simpa only [mirror_twice] using congrArg mirror he
    simpa only [mirror_twice] using (hs (mirror y) hmy hneq).symm

private theorem single_case (hSingle : SingleObstruction) {c : Point → Fin 2} {x : Point}
    (hcut : x.val ≤ cutoff) (hx : x.val ≤ 119) (hr : c x = 0) (hb : c (mirror x) = 1)
    (hs : ∀ z : Point, z.val ≤ 119 → z ≠ x → c (mirror z) = c z) :
    ¬ Avoids c := by
  classical
  intro ha
  let r (u : ℕ) : Prop := ∃ z : Point, z.val = u ∧ c z = 0 ∧ c (mirror z) = 0
  have hpair (y : Point) : r (fold y.val) ↔ c y = 0 ∧ c (mirror y) = 0 := red_pair
  have hnot : ¬ r x.val := by
    rw [← fold_left hx, hpair]
    simp [hb]
  refine hSingle x.val x.property.1 hcut r hnot ?_ ?_ ?_
  · intro a d hap hd hend
    by_contra! h
    apply ha.1
    refine ⟨a, d, hap, hd, hend, ?_⟩
    rintro y ⟨i, hi, hy⟩
    apply ((hpair y).mp ?_).1
    rw [hy]
    exact h i hi
  · intro a d hap hd hend
    by_cases hsome : ∃ i < 16, r (fold (a + i * d))
    · exact Or.inl hsome
    · right
      push Not at hsome
      have redForward : ∃ y : Point, (∃ i < 16, y.val = a + i * d) ∧ c y = 0 := by
        by_contra! hh
        apply ha.2
        refine ⟨a, d, hap, hd, hend, ?_⟩
        intro y hy
        have hny := hh y hy
        exact blue_of_not_red hny
      let start := 239 - (a + 15 * d)
      have redBackward : ∃ y : Point, (∃ i < 16, y.val = a + i * d) ∧ c (mirror y) = 0 := by
        by_contra! hh
        apply ha.2
        refine ⟨start, d, by dsimp [start]; omega, hd, by dsimp [start]; omega, ?_⟩
        rintro y ⟨i, hi, hy⟩
        have hmul : (15 - i) * d + i * d = 15 * d := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : i ≤ 15)]
        have hindex : (mirror y).val = a + (15 - i) * d := by
          change 239 - y.val = _
          dsimp [start] at hy
          omega
        have hny := hh (mirror y) ⟨15 - i, by omega, hindex⟩
        rw [mirror_twice] at hny
        exact blue_of_not_red hny
      obtain ⟨y, ⟨i, hi, hy⟩, hyred⟩ := redForward
      obtain ⟨z, ⟨j, hj, hz⟩, hzred⟩ := redBackward
      have hyPair : ¬ r (fold y.val) := by rw [hy]; exact hsome i hi
      have hzPair : ¬ r (fold z.val) := by rw [hz]; exact hsome j hj
      have hyx : y = x := by
        by_contra hne
        have hnm : y ≠ mirror x := by rintro rfl; simp [hb] at hyred
        exact hyPair ((hpair y).mpr ⟨hyred, (agreed_of_single hs hne hnm).trans hyred⟩)
      have hzx : z = mirror x := by
        by_contra hnm
        have hne : z ≠ x := by rintro rfl; simp [hb] at hzred
        exact hzPair ((hpair z).mpr ⟨(agreed_of_single hs hne hnm).symm.trans hzred, hzred⟩)
      exact ⟨⟨i, hi, by simpa only [hyx] using hy.symm⟩,
        ⟨j, hj, by simpa only [hzx, mirror] using hz.symm⟩⟩
  · intro a d hap hd hend _
    by_contra! h
    apply ha.1
    refine ⟨a, d, hap, hd, hend, ?_⟩
    rintro y ⟨i, hi, hy⟩
    by_cases he : y.val = x.val
    · simpa [show y = x from Subtype.ext he] using hr
    · apply ((hpair y).mp ?_).1
      rw [hy]
      exact h i hi (by simpa only [hy] using he)

/-- Fold the pairs with left endpoints at most the cutoff. -/
def H1 : Prop :=
  ∀ c : Point → Fin 2,
    (∀ x : Point, x.val ≤ cutoff → c (mirror x) = c x) →
    (∃ x : Point, cutoff < x.val ∧ x.val ≤ 119 ∧ c x = 0 ∧ c (mirror x) = 1) →
    ¬ Avoids c

/-- A common red set cannot support exactly one unequal pair. -/
def H2 : Prop := SingleObstruction

/-- At least two unequal reflection pairs occur, with the first among the folded pairs. -/
def H3 : Prop :=
  ∀ c : Point → Fin 2,
    (∃ x y : Point, x.val ≤ cutoff ∧ First c x ∧ x.val < y.val ∧ y.val ≤ 119 ∧
      c (mirror y) ≠ c y) → Cover c → ¬ Avoids c

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_16_R3_H2_R1.H2 := by
  classical
  intro hLate hSingle hMany c ⟨x, hx, hr, hb, hFirst⟩ hCover
  by_cases hCut : x.val ≤ cutoff
  · by_cases hSecond : ∃ y : Point, x.val < y.val ∧ y.val ≤ 119 ∧ c (mirror y) ≠ c y
    · obtain ⟨y, hxy, hy, hdiff⟩ := hSecond
      exact hMany c ⟨x, y, hCut, ⟨hr, hb, hFirst⟩, hxy, hy, hdiff⟩ hCover
    · apply single_case hSingle hCut hx hr hb
      intro y hy hDiff
      by_cases h' : y.val < x.val
      · exact hFirst y h'
      · by_contra hne
        have hVal : y.val ≠ x.val := fun h => hDiff (Subtype.ext h)
        exact hSecond ⟨y, by omega, hy, hne⟩
  · exact hLate c (fun y hy => hFirst y (by omega)) ⟨x, by omega, hx, hr, hb⟩

end OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1
