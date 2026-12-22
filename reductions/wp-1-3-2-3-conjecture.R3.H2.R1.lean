import OMAReductions.R_wp_1_3_2_3_conjecture_R3
import Mathlib

/-!
Reduction of `wp-1-3-2-3-conjecture.R3.H2` (non-total finite partial orders on `Fin n` with
`5 ≤ n`) by proving unconditionally that every finite partial order on `Fin n` admits at least
one linear extension (`1 ≤ extensions.card`), then splitting the smallest open order `n = 5`
(`H1`) from `6 ≤ n` (`H2`).
-/

namespace OMA.R_wp_1_3_2_3_conjecture_R3_H2_R1

open scoped Classical

private lemma exists_linear_extension :
    ∀ (n : ℕ) (po : PartialOrder (Fin n)),
      ∃ rank : Fin n ≃ Fin n,
        ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨Equiv.refl (Fin 0), fun a => Fin.elim0 a⟩
  | succ m ih =>
    intro po
    have huniv : (Finset.univ : Finset (Fin (m + 1))).Nonempty :=
      ⟨⟨0, Nat.succ_pos m⟩, Finset.mem_univ _⟩
    have htrans : IsTrans (Fin (m + 1)) (fun a b => @LE.le (Fin (m + 1)) po.toLE b a) :=
      ⟨fun _ _ _ h1 h2 => po.le_trans _ _ _ h2 h1⟩
    obtain ⟨x₀, hmin⟩ := @Finset.exists_minimal (Fin (m + 1)) po.toLE htrans Finset.univ huniv
    let S := {y : Fin (m + 1) // y ≠ x₀}
    have hcardS : Fintype.card S = m := by
      have her : (Finset.univ.erase x₀).card = m := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_fin]
        omega
      have hEq : Fintype.card S = (Finset.univ.erase x₀).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext y
        simp
      rw [hEq, her]
    let eS : S ≃ Fin m := Fintype.equivFinOfCardEq hcardS
    let po' : PartialOrder (Fin m) := PartialOrder.lift (fun i => (eS.symm i).1)
      (fun a b h => eS.symm.injective (Subtype.ext h))
    obtain ⟨r', hr'⟩ := ih po'
    let toFun : Fin (m + 1) → Fin (m + 1) := fun y =>
      if hy : y = x₀ then 0 else (r' (eS ⟨y, hy⟩)).succ
    have hinj : Function.Injective toFun := by
      intro a b hEq
      by_cases ha : a = x₀ <;> by_cases hb : b = x₀
      · exact ha.trans hb.symm
      · simp only [toFun, dif_pos ha, dif_neg hb] at hEq
        exact absurd hEq.symm (Fin.succ_ne_zero _)
      · simp only [toFun, dif_neg ha, dif_pos hb] at hEq
        exact absurd hEq (Fin.succ_ne_zero _)
      · simp only [toFun, dif_neg ha, dif_neg hb] at hEq
        have h1 : r' (eS ⟨a, ha⟩) = r' (eS ⟨b, hb⟩) := Fin.succ_injective _ hEq
        exact congrArg Subtype.val (eS.injective (r'.injective h1))
    let rank : Fin (m + 1) ≃ Fin (m + 1) := Equiv.ofBijective toFun
      ((Finite.injective_iff_bijective).mp hinj)
    refine ⟨rank, ?_⟩
    intro a b hab
    change toFun a < toFun b
    by_cases ha : a = x₀
    · have hb : b ≠ x₀ := fun hEq => (@ne_of_lt _ po.toPreorder _ _ hab) (ha.trans hEq.symm)
      simp only [toFun, dif_pos ha, dif_neg hb]
      exact Fin.succ_pos _
    · by_cases hb : b = x₀
      · exfalso
        have hle : @LE.le (Fin (m + 1)) po.toLE a x₀ := hb ▸ (@le_of_lt _ po.toPreorder _ _ hab)
        have hge : @LE.le (Fin (m + 1)) po.toLE x₀ a := hmin.2 (Finset.mem_univ a) hle
        exact ha (@le_antisymm _ po _ _ hle hge)
      · simp only [toFun, dif_neg ha, dif_neg hb]
        have hlt' : @LT.lt (Fin m) po'.toLT (eS ⟨a, ha⟩) (eS ⟨b, hb⟩) := by
          rw [@lt_iff_le_not_ge _ po'.toPreorder]
          have hab' := (@lt_iff_le_not_ge _ po.toPreorder a b).mp hab
          refine ⟨?_, ?_⟩
          · change @LE.le (Fin (m + 1)) po.toLE (eS.symm (eS ⟨a, ha⟩)).1 (eS.symm (eS ⟨b, hb⟩)).1
            simpa using hab'.1
          · change ¬ @LE.le (Fin (m + 1)) po.toLE (eS.symm (eS ⟨b, hb⟩)).1 (eS.symm (eS ⟨a, ha⟩)).1
            simpa using hab'.2
        exact Fin.succ_lt_succ_iff.mpr (hr' _ _ hlt')

private lemma linear_extensions_card_pos {n : ℕ} (po : PartialOrder (Fin n)) :
    1 ≤ (Finset.univ.filter (fun rank : Fin n ≃ Fin n =>
      ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b)).card := by
  obtain ⟨rank, hrank⟩ := exists_linear_extension n po
  exact Finset.card_pos.mpr ⟨rank, Finset.mem_filter.mpr ⟨Finset.mem_univ rank, hrank⟩⟩

/-- Smallest remaining order `n = 5` for the `1/3–2/3` conjecture, equipped with positivity of
the linear-extension count. -/
def H1 : Prop :=
  ∀ (po : PartialOrder (Fin 5)),
    (¬ ∀ i j : Fin 5, @LE.le (Fin 5) po.toLE i j ∨ @LE.le (Fin 5) po.toLE j i) →
    let extensions : Finset (Fin 5 ≃ Fin 5) :=
      Finset.univ.filter
        (fun rank => ∀ a b : Fin 5, @LT.lt (Fin 5) po.toLT a b → rank a < rank b)
    1 ≤ extensions.card →
    ∃ i j : Fin 5, i ≠ j ∧
      let before := (extensions.filter (fun rank => rank i < rank j)).card
      let prob : ℚ := (before : ℚ) / (extensions.card : ℚ)
      1 / 3 ≤ prob ∧ prob ≤ 2 / 3

/-- Higher orders `6 ≤ n` for the `1/3–2/3` conjecture, equipped with positivity of the
linear-extension count. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ (po : PartialOrder (Fin n)),
    (¬ ∀ i j : Fin n, @LE.le (Fin n) po.toLE i j ∨ @LE.le (Fin n) po.toLE j i) →
    let extensions : Finset (Fin n ≃ Fin n) :=
      Finset.univ.filter
        (fun rank => ∀ a b : Fin n, @LT.lt (Fin n) po.toLT a b → rank a < rank b)
    1 ≤ extensions.card →
    ∃ i j : Fin n, i ≠ j ∧
      let before := (extensions.filter (fun rank => rank i < rank j)).card
      let prob : ℚ := (before : ℚ) / (extensions.card : ℚ)
      1 / 3 ≤ prob ∧ prob ≤ 2 / 3

theorem main : H1 → H2 → OMA.R_wp_1_3_2_3_conjecture_R3.H2 := by
  intro h1 h2 n hn4 po hnt
  have hpos := linear_extensions_card_pos po
  by_cases hn5 : n = 5
  · subst hn5
    exact h1 po hnt hpos
  · exact h2 n (by omega) po hnt hpos

end OMA.R_wp_1_3_2_3_conjecture_R3_H2_R1
