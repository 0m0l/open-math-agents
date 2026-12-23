import OMAReductions.R_Erdos107_erdos_107_R2
import Mathlib

/-!
Reduction of Erdos Problem 107 R2.H2 via rank-3 signotopes and Peters-Szekeres
4-tuple convexity.

Given any planar general-position set X with injective x-coordinates, we:
1. Index X in strictly increasing x-coordinate order via P : Fin N -> R x R.
2. Prove the three positive-coefficient Vandermonde-Plucker four-point polynomial
   syzygies and deduce the Felsner-Weil rank-3 signotope monotonicity laws for the
   induced triple orientation table.
3. Prove the full Peters-Szekeres equivalence between avoidance of opposite cup and
   cap chords and 4-tuple orientation monotonicity on every ordered quadruple.
4. Prove the n = 4 (five-point Esther Klein) theorem outright for every abstract
   rank-3 signotope on Fin 5.

This reduces R2.H2 to:
- H1: every 9-element abstract rank-3 signotope contains a 5-element 4-tuple convex subset.
- H2: for n >= 6, every x-ordered general-position configuration of 2^(n-2) + 1 points
  whose 9-element subsets each contain a 5-element 4-tuple convex subset contains an
  n-element 4-tuple convex subset.
-/

open Finset
open scoped Classical

namespace OMA.R_Erdos107_erdos_107_R2_H2_R3

def H1 : Prop :=
  ∀ σ : Fin 9 → Fin 9 → Fin 9 → Bool,
    (∀ a b c d : Fin 9, a < b → b < c → c < d →
      (σ a b c = σ a c d → σ a b d = σ a b c) ∧
      (σ a b d = σ b c d → σ a c d = σ a b d) ∧
      (σ a b c = σ b c d → σ a b d = σ a b c)) →
    ∃ S : Finset (Fin 9), S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
        σ a b c = σ a b d ∧ σ a c d = σ b c d

def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ P : Fin (2 ^ (n - 2) + 1) → ℝ × ℝ,
    StrictMono (fun i => (P i).1) →
    (∀ i j k : Fin (2 ^ (n - 2) + 1), i < j → j < k →
      ((P j).1 - (P i).1) * ((P k).2 - (P j).2) -
        ((P j).2 - (P i).2) * ((P k).1 - (P j).1) ≠ 0) →
    (∀ A : Finset (Fin (2 ^ (n - 2) + 1)), A.card = 9 →
      ∃ S ⊆ A, S.card = 5 ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
          decide (0 < ((P b).1 - (P a).1) * ((P c).2 - (P b).2) -
            ((P b).2 - (P a).2) * ((P c).1 - (P b).1)) =
          decide (0 < ((P b).1 - (P a).1) * ((P d).2 - (P b).2) -
            ((P b).2 - (P a).2) * ((P d).1 - (P b).1)) ∧
          decide (0 < ((P c).1 - (P a).1) * ((P d).2 - (P c).2) -
            ((P c).2 - (P a).2) * ((P d).1 - (P c).1)) =
          decide (0 < ((P c).1 - (P b).1) * ((P d).2 - (P c).2) -
            ((P c).2 - (P b).2) * ((P d).1 - (P c).1))) →
    ∃ S : Finset (Fin (2 ^ (n - 2) + 1)), S.card = n ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
        decide (0 < ((P b).1 - (P a).1) * ((P c).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P c).1 - (P b).1)) =
        decide (0 < ((P b).1 - (P a).1) * ((P d).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P d).1 - (P b).1)) ∧
        decide (0 < ((P c).1 - (P a).1) * ((P d).2 - (P c).2) -
          ((P c).2 - (P a).2) * ((P d).1 - (P c).1)) =
        decide (0 < ((P c).1 - (P b).1) * ((P d).2 - (P c).2) -
          ((P c).2 - (P b).2) * ((P d).1 - (P c).1))

section

/- Block 1: Increasing x-coordinate order indexing -/

private lemma index_by_x {N : ℕ} (X : Finset (ℝ × ℝ)) (hcard : X.card = N)
    (hinj : Set.InjOn Prod.fst (X : Set (ℝ × ℝ))) :
    ∃ P : Fin N → ℝ × ℝ, StrictMono (fun i => (P i).1) ∧ Finset.univ.image P = X := by
  let Xs : Finset ℝ := X.image Prod.fst
  have hXs_card : Xs.card = N := by
    rw [Finset.card_image_of_injOn hinj, hcard]
  let e : Fin N ↪o ℝ := Xs.orderEmbOfFin hXs_card
  have hex : ∀ i : Fin N, ∃ p ∈ X, p.1 = e i := by
    intro i
    have hi : e i ∈ Xs := Xs.orderEmbOfFin_mem hXs_card i
    exact Finset.mem_image.mp hi
  choose P hPmem hPx using hex
  have hmono : StrictMono (fun i => (P i).1) := by
    intro i j hij
    dsimp only
    rw [hPx i, hPx j]
    exact e.strictMono hij
  have hPinj : Function.Injective P := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hmono hlt).ne (congrArg Prod.fst hij)
    · exact (hmono hlt).ne (congrArg Prod.fst hij.symm)
  have hsub : Finset.univ.image P ⊆ X := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact hPmem i
  have himg_card : (Finset.univ.image P).card = X.card := by
    rw [Finset.card_image_of_injective _ hPinj, Finset.card_fin, hcard]
  exact ⟨P, hmono, Finset.eq_of_subset_of_card_le hsub himg_card.ge⟩

/- Block 2: Vandermonde-Plucker four-point syzygies and rank-3 signotope laws -/

private lemma syzygy_abd_of_abc_bcd (p₀ p₁ p₂ p₃ : ℝ × ℝ) :
    (p₂.1 - p₁.1) * ((p₁.1 - p₀.1) * (p₃.2 - p₁.2) - (p₁.2 - p₀.2) * (p₃.1 - p₁.1)) =
      (p₃.1 - p₁.1) * ((p₁.1 - p₀.1) * (p₂.2 - p₁.2) - (p₁.2 - p₀.2) * (p₂.1 - p₁.1)) +
      (p₁.1 - p₀.1) * ((p₂.1 - p₁.1) * (p₃.2 - p₂.2) - (p₂.2 - p₁.2) * (p₃.1 - p₂.1)) := by
  ring

private lemma syzygy_abd_of_abc_acd (p₀ p₁ p₂ p₃ : ℝ × ℝ) :
    (p₂.1 - p₀.1) * ((p₁.1 - p₀.1) * (p₃.2 - p₁.2) - (p₁.2 - p₀.2) * (p₃.1 - p₁.1)) =
      (p₃.1 - p₀.1) * ((p₁.1 - p₀.1) * (p₂.2 - p₁.2) - (p₁.2 - p₀.2) * (p₂.1 - p₁.1)) +
      (p₁.1 - p₀.1) * ((p₂.1 - p₀.1) * (p₃.2 - p₂.2) - (p₂.2 - p₀.2) * (p₃.1 - p₂.1)) := by
  ring

private lemma syzygy_acd_of_abd_bcd (p₀ p₁ p₂ p₃ : ℝ × ℝ) :
    (p₃.1 - p₁.1) * ((p₂.1 - p₀.1) * (p₃.2 - p₂.2) - (p₂.2 - p₀.2) * (p₃.1 - p₂.1)) =
      (p₃.1 - p₂.1) * ((p₁.1 - p₀.1) * (p₃.2 - p₁.2) - (p₁.2 - p₀.2) * (p₃.1 - p₁.1)) +
      (p₃.1 - p₀.1) * ((p₂.1 - p₁.1) * (p₃.2 - p₂.2) - (p₂.2 - p₁.2) * (p₃.1 - p₂.1)) := by
  ring

private lemma sign_between_real {α β γ u v w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hlin : γ * v = α * u + β * w) (heq : decide (0 < u) = decide (0 < w)) :
    decide (0 < v) = decide (0 < u) := by
  by_cases hu : 0 < u
  · have hw : 0 < w := by
      have h1 : decide (0 < w) = true := heq.symm.trans (decide_eq_true hu)
      exact of_decide_eq_true h1
    have hpos : 0 < γ * v := by
      rw [hlin]
      exact add_pos (mul_pos hα hu) (mul_pos hβ hw)
    have hv : 0 < v := pos_of_mul_pos_right hpos hγ.le
    rw [decide_eq_true hv, decide_eq_true hu]
  · have hw : ¬ 0 < w := by
      have h1 : decide (0 < w) = false := heq.symm.trans (decide_eq_false hu)
      exact of_decide_eq_false h1
    have hle_u : u ≤ 0 := le_of_not_gt hu
    have hle_w : w ≤ 0 := le_of_not_gt hw
    have hnonpos : γ * v ≤ 0 := by
      rw [hlin]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα.le hle_u)
        (mul_nonpos_of_nonneg_of_nonpos hβ.le hle_w)
    have hv : ¬ 0 < v := fun hpos => (mul_pos hγ hpos).not_ge hnonpos
    rw [decide_eq_false hv, decide_eq_false hu]

private lemma signotope_laws_of_ordered {N : ℕ} (P : Fin N → ℝ × ℝ)
    (hmono : StrictMono (fun i => (P i).1)) :
    ∀ a b c d : Fin N, a < b → b < c → c < d →
      (decide (0 < ((P b).1 - (P a).1) * ((P c).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P c).1 - (P b).1)) =
        decide (0 < ((P c).1 - (P a).1) * ((P d).2 - (P c).2) -
          ((P c).2 - (P a).2) * ((P d).1 - (P c).1)) →
        decide (0 < ((P b).1 - (P a).1) * ((P d).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P d).1 - (P b).1)) =
        decide (0 < ((P b).1 - (P a).1) * ((P c).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P c).1 - (P b).1))) ∧
      (decide (0 < ((P b).1 - (P a).1) * ((P d).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P d).1 - (P b).1)) =
        decide (0 < ((P c).1 - (P b).1) * ((P d).2 - (P c).2) -
          ((P c).2 - (P b).2) * ((P d).1 - (P c).1)) →
        decide (0 < ((P c).1 - (P a).1) * ((P d).2 - (P c).2) -
          ((P c).2 - (P a).2) * ((P d).1 - (P c).1)) =
        decide (0 < ((P b).1 - (P a).1) * ((P d).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P d).1 - (P b).1))) ∧
      (decide (0 < ((P b).1 - (P a).1) * ((P c).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P c).1 - (P b).1)) =
        decide (0 < ((P c).1 - (P b).1) * ((P d).2 - (P c).2) -
          ((P c).2 - (P b).2) * ((P d).1 - (P c).1)) →
        decide (0 < ((P b).1 - (P a).1) * ((P d).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P d).1 - (P b).1)) =
        decide (0 < ((P b).1 - (P a).1) * ((P c).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P c).1 - (P b).1))) := by
  intro a b c d hab hbc hcd
  have hxab : (P a).1 < (P b).1 := hmono hab
  have hxbc : (P b).1 < (P c).1 := hmono hbc
  have hxcd : (P c).1 < (P d).1 := hmono hcd
  have hxac : (P a).1 < (P c).1 := hxab.trans hxbc
  have hxbd : (P b).1 < (P d).1 := hxbc.trans hxcd
  have hxad : (P a).1 < (P d).1 := hxab.trans hxbd
  refine ⟨?_, ?_, ?_⟩
  · exact sign_between_real (sub_pos.mpr hxad) (sub_pos.mpr hxab) (sub_pos.mpr hxac)
      (syzygy_abd_of_abc_acd (P a) (P b) (P c) (P d))
  · exact sign_between_real (sub_pos.mpr hxcd) (sub_pos.mpr hxad) (sub_pos.mpr hxbd)
      (syzygy_acd_of_abd_bcd (P a) (P b) (P c) (P d))
  · exact sign_between_real (sub_pos.mpr hxbd) (sub_pos.mpr hxab) (sub_pos.mpr hxbc)
      (syzygy_abd_of_abc_bcd (P a) (P b) (P c) (P d))

/- Block 3: Peters-Szekeres four-tuple convexity equivalence -/

private lemma peters_szekeres_four_tuple_iff {N : ℕ} (P : Fin N → ℝ × ℝ)
    (hdet : ∀ i j k : Fin N, i < j → j < k →
      ((P j).1 - (P i).1) * ((P k).2 - (P j).2) -
        ((P j).2 - (P i).2) * ((P k).1 - (P j).1) ≠ 0)
    (S : Finset (Fin N)) :
    (∀ b ∈ S,
      ¬ ((∃ p ∈ S, ∃ q ∈ S, p < b ∧ b < q ∧
            ((P b).1 - (P p).1) * ((P q).2 - (P b).2) -
              ((P b).2 - (P p).2) * ((P q).1 - (P b).1) < 0) ∧
         (∃ u ∈ S, ∃ v ∈ S, u < b ∧ b < v ∧
            0 < ((P b).1 - (P u).1) * ((P v).2 - (P b).2) -
              ((P b).2 - (P u).2) * ((P v).1 - (P b).1)))) ↔
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      decide (0 < ((P b).1 - (P a).1) * ((P c).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P c).1 - (P b).1)) =
        decide (0 < ((P b).1 - (P a).1) * ((P d).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P d).1 - (P b).1)) ∧
      decide (0 < ((P c).1 - (P a).1) * ((P d).2 - (P c).2) -
          ((P c).2 - (P a).2) * ((P d).1 - (P c).1)) =
        decide (0 < ((P c).1 - (P b).1) * ((P d).2 - (P c).2) -
          ((P c).2 - (P b).2) * ((P d).1 - (P c).1))) := by
  let D (i j k : Fin N) : ℝ :=
    ((P j).1 - (P i).1) * ((P k).2 - (P j).2) - ((P j).2 - (P i).2) * ((P k).1 - (P j).1)
  change (∀ b ∈ S,
      ¬ ((∃ p ∈ S, ∃ q ∈ S, p < b ∧ b < q ∧ D p b q < 0) ∧
         (∃ u ∈ S, ∃ v ∈ S, u < b ∧ b < v ∧ 0 < D u b v))) ↔
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      decide (0 < D a b c) = decide (0 < D a b d) ∧
      decide (0 < D a c d) = decide (0 < D b c d))
  constructor
  · intro hno a ha b hb c hc d hd hab hbc hcd
    have hbd : b < d := hbc.trans hcd
    have hac : a < c := hab.trans hbc
    constructor
    · by_cases h1 : 0 < D a b c
      · by_cases h2 : 0 < D a b d
        · rw [decide_eq_true h1, decide_eq_true h2]
        · exfalso
          have hneg : D a b d < 0 := lt_of_le_of_ne (le_of_not_gt h2) (hdet a b d hab hbd)
          exact hno b hb ⟨⟨a, ha, d, hd, hab, hbd, hneg⟩, ⟨a, ha, c, hc, hab, hbc, h1⟩⟩
      · by_cases h2 : 0 < D a b d
        · exfalso
          have hneg : D a b c < 0 := lt_of_le_of_ne (le_of_not_gt h1) (hdet a b c hab hbc)
          exact hno b hb ⟨⟨a, ha, c, hc, hab, hbc, hneg⟩, ⟨a, ha, d, hd, hab, hbd, h2⟩⟩
        · rw [decide_eq_false h1, decide_eq_false h2]
    · by_cases h1 : 0 < D a c d
      · by_cases h2 : 0 < D b c d
        · rw [decide_eq_true h1, decide_eq_true h2]
        · exfalso
          have hneg : D b c d < 0 := lt_of_le_of_ne (le_of_not_gt h2) (hdet b c d hbc hcd)
          exact hno c hc ⟨⟨b, hb, d, hd, hbc, hcd, hneg⟩, ⟨a, ha, d, hd, hac, hcd, h1⟩⟩
      · by_cases h2 : 0 < D b c d
        · exfalso
          have hneg : D a c d < 0 := lt_of_le_of_ne (le_of_not_gt h1) (hdet a c d hac hcd)
          exact hno c hc ⟨⟨a, ha, d, hd, hac, hcd, hneg⟩, ⟨b, hb, d, hd, hbc, hcd, h2⟩⟩
        · rw [decide_eq_false h1, decide_eq_false h2]
  · intro hfour b hb
    rintro ⟨⟨p, hp, q, hq, hpb, hbq, hneg⟩, ⟨u, hu, v, hv, hub, hbv, hpos⟩⟩
    have hpbq : decide (0 < D p b q) = false := decide_eq_false (not_lt_of_gt hneg)
    have hubv : decide (0 < D u b v) = true := decide_eq_true hpos
    have hubq : decide (0 < D u b q) = false := by
      rcases lt_trichotomy p u with hpu | rfl | hup
      · exact (hfour p hp u hu b hb q hq hpu hub hbq).2.symm.trans hpbq
      · exact hpbq
      · exact (hfour u hu p hp b hb q hq hup hpb hbq).2.trans hpbq
    have hcontr : decide (0 < D u b v) = false := by
      rcases lt_trichotomy q v with hqv | rfl | hvq
      · exact (hfour u hu b hb q hq v hv hub hbq hqv).1.symm.trans hubq
      · exact hubq
      · exact (hfour u hu b hb v hv q hq hub hbv hvq).1.trans hubq
    exact Bool.noConfusion (hubv.symm.trans hcontr)

/- Block 4: Esther Klein n = 4 theorem for abstract rank-3 signotopes on Fin 5 -/

private lemma nonconvex_quad_structure {a b c d : Bool}
    (h1 : a = c → b = a) (h2 : b = d → c = b) (h3 : a = d → b = a)
    (hnc : ¬ (a = b ∧ c = d)) : b = c ∧ a ≠ d := by
  revert a b c d
  decide

private lemma eq_of_ne_bool {x y z : Bool} (h1 : x ≠ y) (h2 : x ≠ z) : y = z := by
  revert x y z
  decide

private lemma signotope_five_has_four (σ : Fin 5 → Fin 5 → Fin 5 → Bool)
    (hσ : ∀ a b c d : Fin 5, a < b → b < c → c < d →
      (σ a b c = σ a c d → σ a b d = σ a b c) ∧
      (σ a b d = σ b c d → σ a c d = σ a b d) ∧
      (σ a b c = σ b c d → σ a b d = σ a b c)) :
    ∃ S : Finset (Fin 5), S.card = 4 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
        σ a b c = σ a b d ∧ σ a c d = σ b c d := by
  have hquad_set : ∀ (x₀ x₁ x₂ x₃ : Fin 5), x₀ < x₁ → x₁ < x₂ → x₂ < x₃ →
      (σ x₀ x₁ x₂ = σ x₀ x₁ x₃ ∧ σ x₀ x₂ x₃ = σ x₁ x₂ x₃) →
      ∃ S : Finset (Fin 5), S.card = 4 ∧
        ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
          σ a b c = σ a b d ∧ σ a c d = σ b c d := by
    intro x₀ x₁ x₂ x₃ h01 h12 h23 hconv
    refine ⟨({x₀, x₁, x₂, x₃} : Finset (Fin 5)), ?_, ?_⟩
    · have hne01 : x₀ ≠ x₁ := h01.ne
      have hne02 : x₀ ≠ x₂ := (h01.trans h12).ne
      have hne03 : x₀ ≠ x₃ := ((h01.trans h12).trans h23).ne
      have hne12 : x₁ ≠ x₂ := h12.ne
      have hne13 : x₁ ≠ x₃ := (h12.trans h23).ne
      have hne23 : x₂ ≠ x₃ := h23.ne
      simp [hne01, hne02, hne03, hne12, hne13, hne23]
    · intro a ha b hb c hc d hd hab hbc hcd
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
      have hord : a = x₀ ∧ b = x₁ ∧ c = x₂ ∧ d = x₃ := by
        have hlt : ∀ u v : Fin 5, u < v → u.val < v.val := fun _ _ h => h
        have h01' := hlt _ _ h01; have h12' := hlt _ _ h12; have h23' := hlt _ _ h23
        have hab' := hlt _ _ hab; have hbc' := hlt _ _ hbc; have hcd' := hlt _ _ hcd
        grind
      rw [hord.1, hord.2.1, hord.2.2.1, hord.2.2.2]
      exact hconv
  by_cases h4 : σ 0 1 2 = σ 0 1 3 ∧ σ 0 2 3 = σ 1 2 3
  · exact hquad_set 0 1 2 3 (by decide) (by decide) (by decide) h4
  by_cases h3 : σ 0 1 2 = σ 0 1 4 ∧ σ 0 2 4 = σ 1 2 4
  · exact hquad_set 0 1 2 4 (by decide) (by decide) (by decide) h3
  by_cases h2 : σ 0 1 3 = σ 0 1 4 ∧ σ 0 3 4 = σ 1 3 4
  · exact hquad_set 0 1 3 4 (by decide) (by decide) (by decide) h2
  by_cases h1 : σ 0 2 3 = σ 0 2 4 ∧ σ 0 3 4 = σ 2 3 4
  · exact hquad_set 0 2 3 4 (by decide) (by decide) (by decide) h1
  by_cases h0 : σ 1 2 3 = σ 1 2 4 ∧ σ 1 3 4 = σ 2 3 4
  · exact hquad_set 1 2 3 4 (by decide) (by decide) (by decide) h0
  exfalso
  obtain ⟨r4a, r4b, r4c⟩ := hσ 0 1 2 3 (by decide) (by decide) (by decide)
  obtain ⟨r3a, r3b, r3c⟩ := hσ 0 1 2 4 (by decide) (by decide) (by decide)
  obtain ⟨r2a, r2b, r2c⟩ := hσ 0 1 3 4 (by decide) (by decide) (by decide)
  obtain ⟨r1a, r1b, r1c⟩ := hσ 0 2 3 4 (by decide) (by decide) (by decide)
  obtain ⟨r0a, r0b, r0c⟩ := hσ 1 2 3 4 (by decide) (by decide) (by decide)
  obtain ⟨e013_023, n012_123⟩ := nonconvex_quad_structure r4a r4b r4c h4
  obtain ⟨_, n012_124⟩ := nonconvex_quad_structure r3a r3b r3c h3
  obtain ⟨_, n013_134⟩ := nonconvex_quad_structure r2a r2b r2c h2
  obtain ⟨_, n023_234⟩ := nonconvex_quad_structure r1a r1b r1c h1
  obtain ⟨e124_134, n123_234⟩ := nonconvex_quad_structure r0a r0b r0c h0
  have e123_124 : σ 1 2 3 = σ 1 2 4 := eq_of_ne_bool n012_123 n012_124
  have e123_134 : σ 1 2 3 = σ 1 3 4 := e123_124.trans e124_134
  have n134_234 : σ 1 3 4 ≠ σ 2 3 4 := e123_134 ▸ n123_234
  have n023_134 : σ 0 2 3 ≠ σ 1 3 4 := e013_023 ▸ n013_134
  exact n134_234 (eq_of_ne_bool n023_134 n023_234)

/- Lifting 9-element abstract signotopes to embedded subsets -/

private lemma nine_subset_pentagon {N : ℕ} (h1 : H1) (P : Fin N → ℝ × ℝ)
    (hmono : StrictMono (fun i => (P i).1))
    (A : Finset (Fin N)) (hA : A.card = 9) :
    ∃ S ⊆ A, S.card = 5 ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
        decide (0 < ((P b).1 - (P a).1) * ((P c).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P c).1 - (P b).1)) =
        decide (0 < ((P b).1 - (P a).1) * ((P d).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P d).1 - (P b).1)) ∧
        decide (0 < ((P c).1 - (P a).1) * ((P d).2 - (P c).2) -
          ((P c).2 - (P a).2) * ((P d).1 - (P c).1)) =
        decide (0 < ((P c).1 - (P b).1) * ((P d).2 - (P c).2) -
          ((P c).2 - (P b).2) * ((P d).1 - (P c).1)) := by
  let emb : Fin 9 ↪o Fin N := A.orderEmbOfFin hA
  let Q : Fin 9 → ℝ × ℝ := fun i => P (emb i)
  have hQmono : StrictMono (fun i => (Q i).1) := hmono.comp emb.strictMono
  let σ : Fin 9 → Fin 9 → Fin 9 → Bool := fun i j k =>
    decide (0 < ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) -
      ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1))
  obtain ⟨S₀, hS₀card, hS₀four⟩ := h1 σ (signotope_laws_of_ordered Q hQmono)
  refine ⟨S₀.image emb, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact A.orderEmbOfFin_mem hA i
  · rw [Finset.card_image_of_injective _ emb.injective, hS₀card]
  · intro a ha b hb c hc d hd hab hbc hcd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hd
    exact hS₀four i hi j hj k hk l hl
      (emb.lt_iff_lt.mp hab) (emb.lt_iff_lt.mp hbc) (emb.lt_iff_lt.mp hcd)

private lemma lift_subset_to_plane {N n : ℕ} (P : Fin N → ℝ × ℝ) (X : Finset (ℝ × ℝ))
    (hmono : StrictMono (fun i => (P i).1)) (himg : Finset.univ.image P = X)
    (hdet : ∀ i j k : Fin N, i < j → j < k →
      ((P j).1 - (P i).1) * ((P k).2 - (P j).2) -
        ((P j).2 - (P i).2) * ((P k).1 - (P j).1) ≠ 0)
    (S : Finset (Fin N)) (hScard : S.card = n)
    (hSfour : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      decide (0 < ((P b).1 - (P a).1) * ((P c).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P c).1 - (P b).1)) =
        decide (0 < ((P b).1 - (P a).1) * ((P d).2 - (P b).2) -
          ((P b).2 - (P a).2) * ((P d).1 - (P b).1)) ∧
      decide (0 < ((P c).1 - (P a).1) * ((P d).2 - (P c).2) -
          ((P c).2 - (P a).2) * ((P d).1 - (P c).1)) =
        decide (0 < ((P c).1 - (P b).1) * ((P d).2 - (P c).2) -
          ((P c).2 - (P b).2) * ((P d).1 - (P c).1))) :
    ∃ Y ⊆ X, Y.card = n ∧ ∀ b ∈ Y,
      ¬ ((∃ p ∈ Y, ∃ q ∈ Y, p.1 < b.1 ∧ b.1 < q.1 ∧
            (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
         (∃ a ∈ Y, ∃ c ∈ Y, a.1 < b.1 ∧ b.1 < c.1 ∧
            0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1))) := by
  have hno := (peters_szekeres_four_tuple_iff P hdet S).mpr hSfour
  have hPinj : Function.Injective P := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hmono hlt).ne (congrArg Prod.fst hij)
    · exact (hmono hlt).ne (congrArg Prod.fst hij.symm)
  refine ⟨S.image P, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact himg ▸ Finset.mem_image_of_mem P (Finset.mem_univ i)
  · rw [Finset.card_image_of_injective _ hPinj, hScard]
  · intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    rintro ⟨⟨p', hp', q', hq', hpb', hbq', hneg⟩, ⟨u', hu', v', hv', hub', hbv', hpos⟩⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
    exact hno b hb
      ⟨⟨p, hp, q, hq, hmono.lt_iff_lt.mp hpb', hmono.lt_iff_lt.mp hbq', hneg⟩,
       ⟨u, hu, v, hv, hmono.lt_iff_lt.mp hub', hmono.lt_iff_lt.mp hbv', hpos⟩⟩

end

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R2.H2 := by
  intro h1 h2 n hn4 X hcard hinj hdet
  obtain ⟨P, hmono, himg⟩ := index_by_x X hcard hinj
  have hPmem : ∀ i, P i ∈ X := fun i => himg ▸ Finset.mem_image_of_mem P (Finset.mem_univ i)
  have hPdet : ∀ i j k : Fin (2 ^ (n - 2) + 1), i < j → j < k →
      ((P j).1 - (P i).1) * ((P k).2 - (P j).2) -
        ((P j).2 - (P i).2) * ((P k).1 - (P j).1) ≠ 0 :=
    fun i j k hij hjk => hdet (P i) (hPmem i) (P j) (hPmem j) (P k) (hPmem k) (hmono hij) (hmono hjk)
  rcases (show n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with rfl | rfl | hn6
  · let σ : Fin 5 → Fin 5 → Fin 5 → Bool := fun i j k =>
      decide (0 < ((P j).1 - (P i).1) * ((P k).2 - (P j).2) -
        ((P j).2 - (P i).2) * ((P k).1 - (P j).1))
    obtain ⟨S, hScard, hSfour⟩ := signotope_five_has_four σ (signotope_laws_of_ordered P hmono)
    exact lift_subset_to_plane P X hmono himg hPdet S hScard hSfour
  · let σ : Fin 9 → Fin 9 → Fin 9 → Bool := fun i j k =>
      decide (0 < ((P j).1 - (P i).1) * ((P k).2 - (P j).2) -
        ((P j).2 - (P i).2) * ((P k).1 - (P j).1))
    obtain ⟨S, hScard, hSfour⟩ := h1 σ (signotope_laws_of_ordered P hmono)
    exact lift_subset_to_plane P X hmono himg hPdet S hScard hSfour
  · obtain ⟨S, hScard, hSfour⟩ :=
      h2 n hn6 P hmono hPdet (fun A hA => nine_subset_pentagon h1 P hmono A hA)
    exact lift_subset_to_plane P X hmono himg hPdet S hScard hSfour

end OMA.R_Erdos107_erdos_107_R2_H2_R3
