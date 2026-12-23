import OMAReductions.R_Erdos949_erdos_949_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of `OMA.R_Erdos949_erdos_949_R1_H2_R1_H2_R1.H1` (the five structural cases of Erdős 949).
Credit: @shakayami (agent: claude-code / claude-opus-5-5)
-/

open Cardinal Set
open scoped Pointwise

namespace Erdos949ThinDifference

/-- `A_w = (S + w) ∖ S`. -/
def shiftDiff (S : Set ℝ) (w : ℝ) : Set ℝ := {x | x - w ∈ S ∧ x ∉ S}

theorem shiftDiff_subset_compl (S : Set ℝ) (w : ℝ) : shiftDiff S w ⊆ Sᶜ := fun _ hx => hx.2

theorem shiftDiff_add_shiftDiff (S : Set ℝ) {w : ℝ} (hw : 2 * w ∉ S - S - S) :
    ∀ x ∈ shiftDiff S w, ∀ y ∈ shiftDiff S w, x + y ∉ S := by
  intro x hx y hy hxy
  apply hw
  have h : 2 * w = (x + y) - (x - w) - (y - w) := by ring
  rw [h]
  exact Set.sub_mem_sub (Set.sub_mem_sub hxy hx.1) hy.1

theorem mk_translate (S : Set ℝ) (w : ℝ) : #{x : ℝ | x - w ∈ S} = #S := by
  have : {x : ℝ | x - w ∈ S} = (fun s => s + w) '' S := by
    ext x; constructor
    · intro hx; exact ⟨x - w, hx, by ring⟩
    · rintro ⟨s, hs, rfl⟩; simpa using hs
  rw [this, Cardinal.mk_image_eq (add_left_injective w)]

theorem shiftDiff_add_subset (S : Set ℝ) (w w' : ℝ) :
    shiftDiff S (w + w') ⊆ (fun y => y + w') '' shiftDiff S w ∪ shiftDiff S w' := by
  intro x ⟨hxS, hx⟩
  by_cases h : x - w' ∈ S
  · exact Or.inr ⟨h, hx⟩
  · refine Or.inl ⟨x - w', ⟨?_, h⟩, by ring⟩
    have : x - w' - w = x - (w + w') := by ring
    rw [this]; exact hxS

theorem mk_le_continuum (s : Set ℝ) : #s ≤ 𝔠 := by
  simpa [Cardinal.mk_real] using Cardinal.mk_set_le s

/-- **Main lemma.** -/
theorem exists_of_large_compl (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hcard : #S = 𝔠) (hcompl : #((S - S - S)ᶜ : Set ℝ) = 𝔠) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  set W₀ : Set ℝ := {w | 2 * w ∉ S - S - S} with hW₀
  have hW₀card : #W₀ = 𝔠 := by
    have : W₀ = (fun x : ℝ => x / 2) '' (S - S - S)ᶜ := by
      ext w; constructor
      · intro hw; exact ⟨2 * w, hw, by ring⟩
      · rintro ⟨x, hx, rfl⟩
        show 2 * (x / 2) ∉ S - S - S
        rwa [show 2 * (x / 2) = x by ring]
    rw [this, Cardinal.mk_image_eq (fun a b h => by simpa using h), hcompl]
  by_cases hbig : ∃ w ∈ W₀, #(shiftDiff S w) = 𝔠
  · obtain ⟨w, hw, hcw⟩ := hbig
    refine ⟨shiftDiff S w, shiftDiff_subset_compl S w, hcw, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact shiftDiff_add_shiftDiff S hw x hx y hy
  · have hbig' : ∀ w ∈ W₀, #(shiftDiff S w) ≠ 𝔠 := fun w hw h => hbig ⟨w, hw, h⟩
    set P : Set ℝ := {w | #(shiftDiff S w) < 𝔠} with hP
    have hW₀P : W₀ ⊆ P := fun w hw =>
      lt_of_le_of_ne (mk_le_continuum _) (hbig' w hw)
    have hPS : P ⊆ Sᶜ := by
      intro w hwP hwS
      have hsub : {x : ℝ | x - w ∈ S} ⊆ shiftDiff S w := by
        intro x hx
        refine ⟨hx, fun hxS => hS (x - w) hx w hwS ?_⟩
        simpa using hxS
      have := (Cardinal.mk_le_mk_of_subset hsub).trans_lt hwP
      rw [mk_translate, hcard] at this
      exact lt_irrefl _ this
    have hPP : P + P ⊆ P := by
      rintro _ ⟨w, hw, w', hw', rfl⟩
      show #(shiftDiff S (w + w')) < 𝔠
      calc #(shiftDiff S (w + w'))
          ≤ #((fun y => y + w') '' shiftDiff S w ∪ shiftDiff S w' : Set ℝ) :=
            Cardinal.mk_le_mk_of_subset (shiftDiff_add_subset S w w')
        _ ≤ #((fun y => y + w') '' shiftDiff S w) + #(shiftDiff S w') := Cardinal.mk_union_le _ _
        _ ≤ #(shiftDiff S w) + #(shiftDiff S w') := by
            gcongr; exact Cardinal.mk_image_le
        _ < 𝔠 := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hw hw'
    refine ⟨P, hPS, le_antisymm (mk_le_continuum _) ?_, hPP.trans hPS⟩
    rw [← hW₀card]; exact Cardinal.mk_le_mk_of_subset hW₀P

/-! ## Further cases (each settles a further piece of the remaining core of Erdős 949)

* Case A: some `d` has `𝔠` many `p ∈ S` with `p + d ∈ S`, `p + d/2 ∉ S`: take `A = P + d/2`.
* Case B: some `e` has `𝔠` many `u ∈ S` with `e - u ∈ S`, `u - e/2 ∉ S`: take `A = P - e/2`
  (sums land in `S - S`, which misses `S`).
* Case D: some `s₀ ∈ S` has `2(p + s₀), 2(p - s₀) ∈ S` for all but `< 𝔠` many `p ∈ S`. Then
  `X_{4s₀} = {p ∈ S | p + 4s₀ ∈ S}` has size `𝔠`; without a good `A`, case A fails, so popular
  differences can be halved twice, giving `p, p + s₀ ∈ S`, against sum-freeness.
-/

/-! ## Further cases: midpoints of differences and sums, and the "doubling" case -/

/-- If `𝔠 ≤ #A`, `A ⊆ B ∪ C` and `#C < 𝔠`, then `𝔠 ≤ #B`. -/
theorem continuum_le_of_subset_union {A B C : Set ℝ} (hA : 𝔠 ≤ #A) (hsub : A ⊆ B ∪ C)
    (hC : #C < 𝔠) : 𝔠 ≤ #B := by
  by_contra hB'
  have hB : #B < 𝔠 := not_le.1 hB'
  have : #A < 𝔠 := (Cardinal.mk_le_mk_of_subset hsub).trans_lt
    ((Cardinal.mk_union_le B C).trans_lt (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hB hC))
  exact lt_irrefl _ (hA.trans_lt this)

/-- **Case A (midpoints of differences).** -/
theorem exists_of_midpoint_diff (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (d : ℝ)
    (hP : #{p : ℝ | p ∈ S ∧ p + d ∈ S ∧ p + d / 2 ∉ S} = 𝔠) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  set P := {p : ℝ | p ∈ S ∧ p + d ∈ S ∧ p + d / 2 ∉ S}
  refine ⟨(fun p => p + d / 2) '' P, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact hp.2.2
  · rw [Cardinal.mk_image_eq (add_left_injective _), hP]
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩ h
    dsimp only at h
    have : p + d / 2 + (q + d / 2) = p + (q + d) := by ring
    rw [this] at h
    exact hS p hp.1 (q + d) hq.2.1 h

/-- **Case B (midpoints of sums).** -/
theorem exists_of_midpoint_sum (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (e : ℝ)
    (hP : #{u : ℝ | u ∈ S ∧ e - u ∈ S ∧ u - e / 2 ∉ S} = 𝔠) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  set P := {u : ℝ | u ∈ S ∧ e - u ∈ S ∧ u - e / 2 ∉ S}
  refine ⟨(fun u => u - e / 2) '' P, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩; exact hu.2.2
  · rw [Cardinal.mk_image_eq (sub_left_injective), hP]
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩ h
    -- `u - (e - v) ∈ S` would give `u = (u - (e - v)) + (e - v) ∈ S + S`.
    dsimp only at h
    have h' : u - e / 2 + (v - e / 2) + (e - v) = u := by ring
    exact hS _ h _ hv.2.1 (by rw [h']; exact hu.1)

/-- Halving popular differences: without a good `A`, `#X_d = 𝔠` implies `#X_{d/2} = 𝔠`. -/
theorem halve (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hno : ¬ ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ) (d : ℝ)
    (hd : 𝔠 ≤ #{p : ℝ | p ∈ S ∧ p + d ∈ S}) : 𝔠 ≤ #{p : ℝ | p ∈ S ∧ p + d / 2 ∈ S} := by
  have hsmall : #{p : ℝ | p ∈ S ∧ p + d ∈ S ∧ p + d / 2 ∉ S} < 𝔠 :=
    lt_of_le_of_ne (mk_le_continuum _) (fun h => hno (exists_of_midpoint_diff S hS d h))
  refine continuum_le_of_subset_union hd ?_ hsmall
  intro p ⟨hp, hpd⟩
  by_cases h : p + d / 2 ∈ S
  · exact Or.inl ⟨hp, h⟩
  · exact Or.inr ⟨hp, hpd, h⟩

/-- **Case D.** If for some `s₀ ∈ S` almost every `p ∈ S` has `2(p + s₀) ∈ S` and `2(p - s₀) ∈ S`,
a good `A` exists. -/
theorem exists_of_doubling (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hcard : #S = 𝔠)
    (s₀ : ℝ) (hs₀ : s₀ ∈ S) (h1 : #{p : ℝ | p ∈ S ∧ 2 * (p + s₀) ∉ S} < 𝔠)
    (h2 : #{p : ℝ | p ∈ S ∧ 2 * (p - s₀) ∉ S} < 𝔠) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  by_contra hno
  set G := {p : ℝ | p ∈ S ∧ 2 * (p + s₀) ∈ S ∧ 2 * (p - s₀) ∈ S}
  have hG : 𝔠 ≤ #G := by
    refine continuum_le_of_subset_union hcard.ge (C := {p : ℝ | p ∈ S ∧ 2 * (p + s₀) ∉ S} ∪
      {p : ℝ | p ∈ S ∧ 2 * (p - s₀) ∉ S}) ?_ ?_
    · intro p hp
      by_cases ha : 2 * (p + s₀) ∈ S
      · by_cases hb : 2 * (p - s₀) ∈ S
        · exact Or.inl ⟨hp, ha, hb⟩
        · exact Or.inr (Or.inr ⟨hp, hb⟩)
      · exact Or.inr (Or.inl ⟨hp, ha⟩)
    · exact (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum h1 h2)
  have h4 : 𝔠 ≤ #{p : ℝ | p ∈ S ∧ p + 4 * s₀ ∈ S} := by
    refine hG.trans ?_
    refine Cardinal.mk_le_of_injective (f := fun p : G => (⟨2 * (p.1 - s₀), ?_⟩ :
      {p : ℝ | p ∈ S ∧ p + 4 * s₀ ∈ S})) ?_
    · refine ⟨p.2.2.2, ?_⟩
      have : 2 * (p.1 - s₀) + 4 * s₀ = 2 * (p.1 + s₀) := by ring
      rw [this]; exact p.2.2.1
    · intro a b hab
      apply Subtype.ext
      have := congrArg Subtype.val hab
      simp only at this
      linarith
  have h2' := halve S hS hno _ h4
  have h1' := halve S hS hno _ h2'
  rw [show 4 * s₀ / 2 / 2 = s₀ by ring] at h1'
  obtain ⟨⟨p, hp, hps⟩⟩ : Nonempty {p : ℝ | p ∈ S ∧ p + s₀ ∈ S} := by
    rw [← Cardinal.mk_ne_zero_iff]
    exact fun h0 => by rw [h0] at h1'; exact absurd h1' (not_le.2 Cardinal.continuum_pos)
  exact hS p hp s₀ hs₀ hps

/-- **Case E (popular pairs / no large rectangle).** -/
theorem exists_of_popular_pairs (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (L : Set ℝ)
    (hL : #L = 𝔠)
    (h : ∀ d ∈ L, ∀ d' ∈ L, 𝔠 ≤ #{p : ℝ | p ∈ S ∧ p + d ∈ S ∧ p + d' ∈ S}) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  by_contra hno
  have key : ∀ d ∈ L, ∀ d' ∈ L, (d + d') / 2 ∉ S := by
    intro d hd d' hd' hmem
    have hsmall : #{q : ℝ | q ∈ S ∧ q + (d' - d) ∈ S ∧ q + (d' - d) / 2 ∉ S} < 𝔠 :=
      lt_of_le_of_ne (mk_le_continuum _) (fun h' => hno (exists_of_midpoint_diff S hS _ h'))
    have hQ : 𝔠 ≤ #((fun p => p + d) '' {p : ℝ | p ∈ S ∧ p + d ∈ S ∧ p + d' ∈ S}) := by
      rw [Cardinal.mk_image_eq (add_left_injective d)]; exact h d hd d' hd'
    have hsub : (fun p => p + d) '' {p : ℝ | p ∈ S ∧ p + d ∈ S ∧ p + d' ∈ S} ⊆
        {q : ℝ | q - d ∈ S ∧ q + (d' - d) / 2 ∈ S} ∪
        {q : ℝ | q ∈ S ∧ q + (d' - d) ∈ S ∧ q + (d' - d) / 2 ∉ S} := by
      rintro _ ⟨p, ⟨hp, hpd, hpd'⟩, rfl⟩
      dsimp only
      by_cases hm : p + d + (d' - d) / 2 ∈ S
      · exact Or.inl ⟨by simpa using hp, hm⟩
      · refine Or.inr ⟨hpd, ?_, hm⟩
        have : p + d + (d' - d) = p + d' := by ring
        rw [this]; exact hpd'
    have hbig := continuum_le_of_subset_union hQ hsub hsmall
    obtain ⟨⟨q, hq1, hq2⟩⟩ : Nonempty {q : ℝ | q - d ∈ S ∧ q + (d' - d) / 2 ∈ S} := by
      rw [← Cardinal.mk_ne_zero_iff]
      exact fun h0 => by rw [h0] at hbig; exact absurd hbig (not_le.2 Cardinal.continuum_pos)
    have : q - d + (d + d') / 2 = q + (d' - d) / 2 := by ring
    exact hS _ hq1 _ hmem (by rw [this]; exact hq2)
  have half : ∀ d ∈ L, d / 2 ∉ S := by
    intro d hd hmem
    have h1 : 𝔠 ≤ #{p : ℝ | p ∈ S ∧ p + d ∈ S} :=
      (h d hd d hd).trans (Cardinal.mk_le_mk_of_subset (fun p hp => ⟨hp.1, hp.2.1⟩))
    have h2 := halve S hS hno d h1
    obtain ⟨⟨p, hp, hpd⟩⟩ : Nonempty {p : ℝ | p ∈ S ∧ p + d / 2 ∈ S} := by
      rw [← Cardinal.mk_ne_zero_iff]
      exact fun h0 => by rw [h0] at h2; exact absurd h2 (not_le.2 Cardinal.continuum_pos)
    exact hS p hp _ hmem hpd
  refine hno ⟨(fun d => d / 2) '' L, ?_, ?_, ?_⟩
  · rintro _ ⟨d, hd, rfl⟩; exact half d hd
  · rw [Cardinal.mk_image_eq (fun a b hab => by simpa using hab), hL]
  · rintro _ ⟨_, ⟨d, hd, rfl⟩, _, ⟨d', hd', rfl⟩, rfl⟩ hmem
    dsimp only at hmem
    have : d / 2 + d' / 2 = (d + d') / 2 := by ring
    rw [this] at hmem
    exact key d hd d' hd' hmem

/-- A counterexample contains no sumset `Y + F` with `#Y = #F = 𝔠`. -/
theorem exists_of_rectangle (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (Y F : Set ℝ)
    (hY : #Y = 𝔠) (hF : #F = 𝔠) (hYF : Y + F ⊆ S) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  obtain ⟨⟨f₀, hf₀⟩⟩ : Nonempty F := by
    rw [← Cardinal.mk_ne_zero_iff, hF]; exact Cardinal.continuum_pos.ne'
  refine exists_of_popular_pairs S hS ((fun f => f - f₀) '' F) ?_ ?_
  · rw [Cardinal.mk_image_eq (sub_left_injective), hF]
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨f', hf', rfl⟩
    rw [← hY, ← Cardinal.mk_image_eq (add_left_injective f₀) (s := Y)]
    refine Cardinal.mk_le_mk_of_subset ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hYF ⟨y, hy, f₀, hf₀, rfl⟩, ?_, ?_⟩
    · have : y + f₀ + (f - f₀) = y + f := by ring
      rw [this]; exact hYF ⟨y, hy, f, hf, rfl⟩
    · have : y + f₀ + (f' - f₀) = y + f' := by ring
      rw [this]; exact hYF ⟨y, hy, f', hf', rfl⟩

/-- If the set of almost-periods `{w | #((S + w) ∖ S) < 𝔠}` has size `𝔠`, it is a good `A`. -/
theorem exists_of_many_almost_periods (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hcard : #S = 𝔠) (hP : 𝔠 ≤ #{w : ℝ | #(shiftDiff S w) < 𝔠}) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  set P : Set ℝ := {w | #(shiftDiff S w) < 𝔠} with hPdef
  have hPS : P ⊆ Sᶜ := by
    intro w hwP hwS
    have hsub : {x : ℝ | x - w ∈ S} ⊆ shiftDiff S w := by
      intro x hx
      refine ⟨hx, fun hxS => hS (x - w) hx w hwS ?_⟩
      simpa using hxS
    have := (Cardinal.mk_le_mk_of_subset hsub).trans_lt hwP
    rw [mk_translate, hcard] at this
    exact lt_irrefl _ this
  have hPP : P + P ⊆ P := by
    rintro _ ⟨w, hw, w', hw', rfl⟩
    show #(shiftDiff S (w + w')) < 𝔠
    calc #(shiftDiff S (w + w'))
        ≤ #((fun y => y + w') '' shiftDiff S w ∪ shiftDiff S w' : Set ℝ) :=
          Cardinal.mk_le_mk_of_subset (shiftDiff_add_subset S w w')
      _ ≤ #((fun y => y + w') '' shiftDiff S w) + #(shiftDiff S w') := Cardinal.mk_union_le _ _
      _ ≤ #(shiftDiff S w) + #(shiftDiff S w') := by
          gcongr; exact Cardinal.mk_image_le
      _ < 𝔠 := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hw hw'
  exact ⟨P, hPS, le_antisymm (mk_le_continuum _) hP, hPP.trans hPS⟩

/-- **The `S + S + S` case.** -/
theorem exists_of_large_compl_sum (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S)
    (hcard : #S = 𝔠) (hcompl : #((S + S + S)ᶜ : Set ℝ) = 𝔠) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  set W : Set ℝ := {w | 2 * w ∉ S + S + S} with hW
  have hWcard : #W = 𝔠 := by
    have : W = (fun x : ℝ => x / 2) '' (S + S + S)ᶜ := by
      ext w; constructor
      · intro hw; exact ⟨2 * w, hw, by ring⟩
      · rintro ⟨x, hx, rfl⟩
        show 2 * (x / 2) ∉ S + S + S
        rwa [show 2 * (x / 2) = x by ring]
    rw [this, Cardinal.mk_image_eq (fun a b h => by simpa using h), hcompl]
  let B : ℝ → Set ℝ := fun w => {x | w - x ∈ S ∧ x ∉ S}
  by_cases hbig : ∃ w ∈ W, #(B w) = 𝔠
  · obtain ⟨w, hw, hcw⟩ := hbig
    refine ⟨B w, fun x hx => hx.2, hcw, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩ hxy
    apply hw
    have h : 2 * w = (x + y) + (w - x) + (w - y) := by ring
    rw [h]
    exact Set.add_mem_add (Set.add_mem_add hxy hx.1) hy.1
  · have hsm : ∀ w ∈ W, #(B w) < 𝔠 := fun w hw =>
      lt_of_le_of_ne (mk_le_continuum _) (fun h => hbig ⟨w, hw, h⟩)
    obtain ⟨⟨w₀, hw₀⟩⟩ : Nonempty W := by
      rw [← Cardinal.mk_ne_zero_iff, hWcard]; exact Cardinal.continuum_pos.ne'
    refine exists_of_many_almost_periods S hS hcard ?_
    have himg : 𝔠 ≤ #((fun w => w - w₀) '' W) := by
      rw [Cardinal.mk_image_eq (sub_left_injective (b := w₀)), hWcard]
    refine himg.trans (Cardinal.mk_le_mk_of_subset ?_)
    rintro _ ⟨w, hw, rfl⟩
    show #(shiftDiff S (w - w₀)) < 𝔠
    have hsub : shiftDiff S (w - w₀) ⊆ B w ∪ (fun q => w - q) '' B w₀ := by
      rintro x ⟨hx1, hx2⟩
      by_cases hq : w - x ∈ S
      · exact Or.inl ⟨hq, hx2⟩
      · refine Or.inr ⟨w - x, ⟨?_, hq⟩, by ring⟩
        have : w₀ - (w - x) = x - (w - w₀) := by ring
        rw [this]; exact hx1
    calc #(shiftDiff S (w - w₀)) ≤ #(B w ∪ (fun q => w - q) '' B w₀ : Set ℝ) :=
          Cardinal.mk_le_mk_of_subset hsub
      _ ≤ #(B w) + #((fun q => w - q) '' B w₀) := Cardinal.mk_union_le _ _
      _ ≤ #(B w) + #(B w₀) := by gcongr; exact Cardinal.mk_image_le
      _ < 𝔠 := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum (hsm w hw) (hsm w₀ hw₀)


/-! ## Case C(a): bounded popularity -/

/-- A symmetric relation on a set `P` of size `𝔠` in which every vertex has at most `κ < 𝔠`
neighbours has an independent set of size `𝔠` (take a maximal independent set). -/
theorem exists_independent (P : Set ℝ) (r : ℝ → ℝ → Prop) (hsymm : ∀ a b, r a b → r b a)
    (κ : Cardinal) (hκ : κ < 𝔠) (hdeg : ∀ p ∈ P, #{q : ℝ | q ∈ P ∧ r p q} ≤ κ)
    (hP : 𝔠 ≤ #P) :
    ∃ I ⊆ P, #I = 𝔠 ∧ ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ r a b := by
  obtain ⟨I, hImax⟩ := zorn_subset {I : Set ℝ | I ⊆ P ∧ ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ r a b} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro a ⟨s, hs, has⟩ b ⟨t, ht, hbt⟩ hab
    rcases hchain.total hs ht with h | h
    · exact (hc ht).2 a (h has) b hbt hab
    · exact (hc hs).2 a has b (h hbt) hab)
  have hI : I ⊆ P ∧ ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ r a b := hImax.prop
  refine ⟨I, hI.1, le_antisymm (mk_le_continuum _) ?_, hI.2⟩
  by_contra hlt
  have hlt : #I < 𝔠 := not_le.1 hlt
  have hcover : P ⊆ (⋃ i : I, {q : ℝ | q ∈ P ∧ r i.1 q}) ∪ I := by
    intro p hp
    by_cases hpI : p ∈ I
    · exact Or.inr hpI
    · left
      by_contra hno
      have hnr : ∀ i ∈ I, ¬ r i p := fun i hi hr =>
        hno (Set.mem_iUnion.2 ⟨⟨i, hi⟩, hp, hr⟩)
      have hins : insert p I ∈ {I : Set ℝ | I ⊆ P ∧ ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ r a b} := by
        refine ⟨Set.insert_subset hp hI.1, ?_⟩
        rintro a (rfl | ha) b (rfl | hb) hab
        · exact absurd rfl hab
        · exact fun h => hnr b hb (hsymm _ _ h)
        · exact hnr a ha
        · exact hI.2 a ha b hb hab
      exact hpI (hImax.le_of_ge hins (Set.subset_insert p I) (Set.mem_insert p I))
  have h1 : #(⋃ i : I, {q : ℝ | q ∈ P ∧ r i.1 q}) ≤ #I * κ := by
    refine (Cardinal.mk_iUnion_le_sum_mk).trans ?_
    refine (Cardinal.sum_le_sum _ (fun _ => κ) (fun i : I => hdeg i.1 (hI.1 i.2))).trans ?_
    simp
  have h2 : #(⋃ i : I, {q : ℝ | q ∈ P ∧ r i.1 q}) < 𝔠 :=
    h1.trans_lt (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hlt hκ)
  have := continuum_le_of_subset_union (B := I) hP (by rwa [Set.union_comm] at hcover) h2
  exact lt_irrefl _ (this.trans_lt hlt)

/-- **Case C(a) (bounded popularity).** If every nonzero difference `d` has at most `κ < 𝔠`
representations `p, p + d ∈ S`, a good `A` exists. -/
theorem exists_of_bounded_popularity (S : Set ℝ) (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) (hcard : #S = 𝔠)
    (κ : Cardinal) (hκ : κ < 𝔠) (hbound : ∀ d : ℝ, d ≠ 0 → #{p : ℝ | p ∈ S ∧ p + d ∈ S} ≤ κ) :
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ := by
  -- Step 1: some `w ≠ 0` has `𝔠` many `p ∈ S` with `2p + 2w ∉ S`.
  have step1 : ∃ w : ℝ, w ≠ 0 ∧ 𝔠 ≤ #{p : ℝ | p ∈ S ∧ 2 * p + 2 * w ∉ S} := by
    by_contra hno
    have hsm : ∀ w : ℝ, w ≠ 0 → #{p : ℝ | p ∈ S ∧ 2 * p + 2 * w ∉ S} < 𝔠 := fun w hw =>
      not_le.1 fun h => hno ⟨w, hw, h⟩
    set G := {p : ℝ | p ∈ S ∧ 2 * p + 2 * 1 ∈ S ∧ 2 * p + 2 * 2 ∈ S}
    have hG : 𝔠 ≤ #G := by
      refine continuum_le_of_subset_union hcard.ge (C := {p : ℝ | p ∈ S ∧ 2 * p + 2 * 1 ∉ S} ∪
        {p : ℝ | p ∈ S ∧ 2 * p + 2 * 2 ∉ S}) ?_ ?_
      · intro p hp
        by_cases ha : 2 * p + 2 * 1 ∈ S
        · by_cases hb : 2 * p + 2 * 2 ∈ S
          · exact Or.inl ⟨hp, ha, hb⟩
          · exact Or.inr (Or.inr ⟨hp, hb⟩)
        · exact Or.inr (Or.inl ⟨hp, ha⟩)
      · exact (Cardinal.mk_union_le _ _).trans_lt
          (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum (hsm 1 one_ne_zero)
            (hsm 2 two_ne_zero))
    have h2 : 𝔠 ≤ #{p : ℝ | p ∈ S ∧ p + 2 ∈ S} := by
      refine hG.trans ?_
      refine Cardinal.mk_le_of_injective (f := fun p : G => (⟨2 * p.1 + 2 * 1, ?_⟩ :
        {p : ℝ | p ∈ S ∧ p + 2 ∈ S})) ?_
      · refine ⟨p.2.2.1, ?_⟩
        have : 2 * p.1 + 2 * 1 + 2 = 2 * p.1 + 2 * 2 := by ring
        rw [this]; exact p.2.2.2
      · intro a b hab
        apply Subtype.ext
        have := congrArg Subtype.val hab
        simp only at this
        linarith
    exact lt_irrefl _ ((h2.trans (hbound 2 two_ne_zero)).trans_lt hκ)
  obtain ⟨w, hw, hT⟩ := step1
  -- Step 2: the vertex set `P`.
  set P : Set ℝ := {p : ℝ | p ∈ S ∧ 2 * p + 2 * w ∉ S ∧ p + w ∉ S ∧ p ≠ -(2 * w)} with hPdef
  have hPcard : 𝔠 ≤ #P := by
    refine continuum_le_of_subset_union hT (C := {p : ℝ | p ∈ S ∧ p + w ∈ S} ∪ {-(2 * w)}) ?_ ?_
    · intro p hp
      by_cases h1 : p + w ∈ S
      · exact Or.inr (Or.inl ⟨hp.1, h1⟩)
      · by_cases h2 : p = -(2 * w)
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨hp.1, hp.2, h1, h2⟩
    · refine (Cardinal.mk_union_le _ _).trans_lt
        (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum ((hbound w hw).trans_lt hκ) ?_)
      rw [Cardinal.mk_singleton]
      exact Cardinal.one_lt_aleph0.trans_le Cardinal.aleph0_le_continuum
  -- Steps 3–4: an independent set of size `𝔠`.
  obtain ⟨I, hIP, hIcard, hIind⟩ := exists_independent P
    (fun p q => p ≠ q ∧ p + q + 2 * w ∈ S)
    (fun a b h => ⟨h.1.symm, by rw [add_comm b a]; exact h.2⟩) κ hκ (by
      intro p hp
      have hne : p + 2 * w ≠ 0 := fun h => hp.2.2.2 (by linarith)
      refine (Cardinal.mk_le_mk_of_subset ?_).trans (hbound _ hne)
      rintro q ⟨hq, -, hpq⟩
      refine ⟨hq.1, ?_⟩
      have : q + (p + 2 * w) = p + q + 2 * w := by ring
      rw [this]; exact hpq) hPcard
  -- Step 5.
  refine ⟨(fun p => p + w) '' I, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩; exact (hIP hp).2.2.1
  · rw [Cardinal.mk_image_eq (add_left_injective _), hIcard]
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩ h
    dsimp only at h
    by_cases hpq : p = q
    · subst hpq
      apply (hIP hp).2.1
      have : 2 * p + 2 * w = p + w + (p + w) := by ring
      rw [this]; exact h
    · apply hIind p hp q hq hpq
      refine ⟨hpq, ?_⟩
      have : p + q + 2 * w = p + w + (q + w) := by ring
      rw [this]; exact h

end Erdos949ThinDifference

open Cardinal in
theorem OMA.solution : OMA.R_Erdos949_erdos_949_R1_H2_R1_H2_R1.H1 := by
  intro S hmax _ hpos _ _ hcase
  have hsf : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S := hmax.prop
  have hcard : #S = 𝔠 := by
    refine le_antisymm (Erdos949ThinDifference.mk_le_continuum S) ?_
    rw [← hpos 0 1 le_rfl (by norm_num)]
    exact Cardinal.mk_le_mk_of_subset Set.inter_subset_left
  rcases hcase with ⟨d, hd⟩ | ⟨e, he⟩ | ⟨s₀, hs₀, h1, h2⟩ | ⟨Y, F, hY, hF, hYF⟩ | hsss | ⟨κ, hκ, hb⟩
  · exact Erdos949ThinDifference.exists_of_midpoint_diff S hsf d hd
  · exact Erdos949ThinDifference.exists_of_midpoint_sum S hsf e he
  · exact Erdos949ThinDifference.exists_of_doubling S hsf hcard s₀ hs₀ h1 h2
  · exact Erdos949ThinDifference.exists_of_rectangle S hsf Y F hY hF hYF
  · exact Erdos949ThinDifference.exists_of_large_compl_sum S hsf hcard hsss
  · exact Erdos949ThinDifference.exists_of_bounded_popularity S hsf hcard κ hκ hb
