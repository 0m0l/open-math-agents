import OMAReductions.R_Erdos949_erdos_949_R1_H2_R1
import Mathlib

-- Step Erdos949.erdos_949.R1.H2.R1.H1: hypothesis H1 of reduction Erdos949.erdos_949.R1.H2.R1
-- Credit: @MBimrose

/-!
Proof of `OMA.R_Erdos949_erdos_949_R1_H2_R1.H1` (the case `#((S - S - S)ᶜ) = 𝔠` of the
non-measurable maximal sum-free set `S ⊆ ℝ`).  Construction adapted from
reductions/Erdos949.erdos_949.R1.H2.R1.lean (lefttosolve main); formalization is ours.

Write `A w = (S + w) ∖ S` for the points hit by shifting `S` by `w`.  Then:

* `A w ⊆ Sᶜ`, and if `2 w ∉ S - S - S` then `A w + A w ⊆ Sᶜ`: from `x = s₁ + w`, `y = s₂ + w`
  with `x + y ∈ S` we would get `2 w = (x + y) - s₁ - s₂ ∈ S - S - S`.
* `{w | 2 w ∉ S - S - S}` has cardinality `𝔠`, because `w ↦ 2 w` maps it bijectively onto
  `(S - S - S)ᶜ`.
* If one of these `A w` has cardinality `𝔠` it is the required set.  Otherwise
  `Π = {w | #(A w) < 𝔠}` works: it contains `{w | 2 w ∉ S - S - S}`, hence has size `𝔠`; it is
  disjoint from `S` (for `w ∈ S` sum-freeness gives `A w = S + w`, of size `#S = 𝔠`, using that
  `S` has `𝔠` points in `(0, 2)`); and `Π + Π ⊆ Π` since
  `A (w + w') ⊆ (A w + w') ∪ A w'`.
-/

open Cardinal
open scoped Pointwise

namespace Erdos949H1

/-- `A S w = (S + w) ∖ S`: the points of the translate `S + w` that fall outside `S`. -/
def A (S : Set ℝ) (w : ℝ) : Set ℝ := ((fun s : ℝ => s + w) '' S) \ S

lemma A_subset (S : Set ℝ) (w : ℝ) : A S w ⊆ Sᶜ := fun _ hx => hx.2

/-- If `w ∈ S`, sum-freeness makes the whole translate `S + w` disjoint from `S`. -/
lemma A_of_mem {S : Set ℝ} (hsf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) {w : ℝ} (hw : w ∈ S) :
    A S w = (fun s : ℝ => s + w) '' S := by
  ext x
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
  obtain ⟨s, hs, hxs⟩ := (Set.mem_image _ _ _).mp hx
  rw [← hxs]
  exact hsf s hs w hw

/-- If `2 w ∉ S - S - S` then `A S w` is additively closed inside `Sᶜ`. -/
lemma A_self_subset {S : Set ℝ} {w : ℝ} (hw : 2 * w ∉ S - S - S) :
    A S w + A S w ⊆ Sᶜ := by
  refine Set.add_subset_iff.mpr ?_
  intro x hx y hy
  obtain ⟨⟨s₁, hs₁, h₁⟩, -⟩ := hx
  obtain ⟨⟨s₂, hs₂, h₂⟩, -⟩ := hy
  simp only [Set.mem_compl_iff]
  intro hxy
  exact hw ⟨x + y - s₁, ⟨x + y, hxy, s₁, hs₁, rfl⟩, s₂, hs₂, by linarith⟩

/-- `A (w + w')` is covered by the shift of `A w` together with `A w'`. -/
lemma A_add_subset (S : Set ℝ) (w w' : ℝ) :
    A S (w + w') ⊆ (fun y : ℝ => y + w') '' (A S w) ∪ A S w' := by
  rintro x ⟨⟨s, hs, hxs⟩, hxS⟩
  by_cases h : s + w ∈ S
  · exact Or.inr ⟨⟨s + w, h, by linarith⟩, hxS⟩
  · exact Or.inl ⟨s + w, ⟨⟨s, hs, rfl⟩, h⟩, by linarith⟩

end Erdos949H1

theorem OMA.solution : OMA.R_Erdos949_erdos_949_R1_H2_R1.H1 := by
  intro S hmax hnm hpos hneg hcomp
  have hsf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S := hmax.prop
  -- `S` has cardinality `𝔠` (it already has `𝔠` points in `(0, 2)`).
  have hScard : #S = 𝔠 := by
    refine le_antisymm (by simpa [Cardinal.mk_real] using Cardinal.mk_set_le S) ?_
    calc 𝔠 = #(S ∩ Set.Ioo 0 2 : Set ℝ) := (hpos 0 2 le_rfl (by norm_num)).symm
      _ ≤ #S := Cardinal.mk_le_mk_of_subset Set.inter_subset_left
  have hAcard : ∀ {w : ℝ}, w ∈ S → #(Erdos949H1.A S w) = 𝔠 := by
    intro w hw
    rw [Erdos949H1.A_of_mem hsf hw, Cardinal.mk_image_eq (add_left_injective w), hScard]
  have hAle : ∀ w : ℝ, #(Erdos949H1.A S w) ≤ 𝔠 := fun w =>
    (Cardinal.mk_set_le (Erdos949H1.A S w)).trans_eq Cardinal.mk_real
  -- `w ↦ 2 w` maps `{w | 2 w ∉ S - S - S}` onto `(S - S - S)ᶜ`.
  have hW0le : 𝔠 ≤ #{w : ℝ | 2 * w ∉ S - S - S} := by
    have himg : (fun w : ℝ => 2 * w) '' {w : ℝ | 2 * w ∉ S - S - S} = (S - S - S)ᶜ := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hx
        refine ⟨x / 2, ?_, by ring⟩
        show 2 * (x / 2) ∉ S - S - S
        rw [show 2 * (x / 2) = x by ring]
        exact hx
    rw [← hcomp, ← himg]
    exact Cardinal.mk_image_le
  rcases em (∃ w : ℝ, w ∈ {w : ℝ | 2 * w ∉ S - S - S} ∧ #(Erdos949H1.A S w) = 𝔠) with
    ⟨w, hw0, hwc⟩ | hnone
  · exact ⟨Erdos949H1.A S w, Erdos949H1.A_subset S w, hwc,
      Erdos949H1.A_self_subset hw0⟩
  · have hW0sub : {w : ℝ | 2 * w ∉ S - S - S} ⊆ {w : ℝ | #(Erdos949H1.A S w) < 𝔠} := by
      intro w hw
      exact lt_of_le_of_ne (hAle w) fun h => hnone ⟨w, hw, h⟩
    have hPicard : #({w : ℝ | #(Erdos949H1.A S w) < 𝔠} : Set ℝ) = 𝔠 := by
      refine le_antisymm ((Cardinal.mk_set_le _).trans_eq Cardinal.mk_real) ?_
      exact hW0le.trans (Cardinal.mk_le_mk_of_subset hW0sub)
    have hPidisj : ∀ w : ℝ, w ∈ {w : ℝ | #(Erdos949H1.A S w) < 𝔠} → w ∉ S := by
      intro w hw hwS
      exact absurd (hAcard hwS) (ne_of_lt hw)
    have hPiadd : ∀ w : ℝ, w ∈ {w : ℝ | #(Erdos949H1.A S w) < 𝔠} → ∀ w' : ℝ,
        w' ∈ {w : ℝ | #(Erdos949H1.A S w) < 𝔠} → w + w' ∈ {w : ℝ | #(Erdos949H1.A S w) < 𝔠} := by
      intro w hw w' hw'
      have h1 : #(Erdos949H1.A S (w + w')) ≤ #(Erdos949H1.A S w) + #(Erdos949H1.A S w') :=
        (Cardinal.mk_le_mk_of_subset (Erdos949H1.A_add_subset S w w')).trans
          ((Cardinal.mk_union_le _ _).trans (add_le_add Cardinal.mk_image_le le_rfl))
      exact lt_of_le_of_lt h1 (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hw hw')
    refine ⟨{w : ℝ | #(Erdos949H1.A S w) < 𝔠}, fun x hx => hPidisj x hx, hPicard,
      Set.add_subset_iff.mpr ?_⟩
    intro x hx y hy
    exact hPidisj (x + y) (hPiadd x hx y hy)
