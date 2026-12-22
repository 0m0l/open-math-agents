import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2_H2_R1

/-!
# 1/3–2/3 Conjecture for Finite Posets of Width ≤ 2 (Linial 1984)

Proves `OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2_H2_R1.H1` by strong induction on
the cardinality of `Q` and chain-climbing on the two minimal elements.
-/

-- Credit: @scipher888

namespace OMA.P_Conjecture_1_3_to_2_3_R2_H2_R1_H1

open Finset
open scoped Classical

private lemma ext_mem_Icc {α : Type*} [PartialOrder α] {σ : α →o ℕ}
    (hσ : Set.range σ = Set.Icc 1 (Nat.card α)) (a : α) :
    1 ≤ σ a ∧ σ a ≤ Nat.card α := by
  have h : σ a ∈ Set.Icc 1 (Nat.card α) := hσ ▸ ⟨a, rfl⟩
  exact h

private lemma ext_injective {α : Type*} [Finite α] [PartialOrder α] {σ : α →o ℕ}
    (hσ : Set.range σ = Set.Icc 1 (Nat.card α)) : Function.Injective σ := by
  have : Fintype α := Fintype.ofFinite α
  have himg : (Finset.univ.image σ : Finset ℕ) = Finset.Icc 1 (Fintype.card α) := by
    ext k
    have := Set.ext_iff.mp hσ k
    simpa [Nat.card_eq_fintype_card] using this
  have hcard : (Finset.univ.image σ : Finset ℕ).card = (Finset.univ : Finset α).card := by
    rw [himg]; simp
  simpa using Finset.card_image_iff.mp hcard

private lemma ext_finite {α : Type*} [Finite α] [PartialOrder α] :
    ({ξ : α →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card α)}).Finite := by
  apply Set.Finite.of_finite_image (f := fun σ : α →o ℕ => (σ : α → ℕ))
  · apply Set.Finite.subset (Set.Finite.pi (fun _ : α => Set.finite_Icc 1 (Nat.card α)))
    rintro _ ⟨σ, hσ, rfl⟩ x _
    exact ext_mem_Icc hσ x
  · intro a _ b _ h
    exact DFunLike.coe_injective h

private lemma ext_nonempty (α : Type*) [Finite α] [PartialOrder α] :
    ({ξ : α →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card α)}).Nonempty := by
  have : Finite (LinearExtension α) := inferInstanceAs (Finite α)
  have : Fintype (LinearExtension α) := Fintype.ofFinite (LinearExtension α)
  let e : LinearExtension α ≃o Fin (Fintype.card (LinearExtension α)) :=
    (Fintype.orderIsoFinOfCardEq (LinearExtension α) rfl).symm
  have hc : Nat.card α = Fintype.card (LinearExtension α) := by
    rw [← Nat.card_eq_fintype_card]; rfl
  refine ⟨⟨fun x => (e (toLinearExtension x) : ℕ) + 1, ?_⟩, ?_⟩
  · intro a b hab
    exact Nat.add_le_add_right (Fin.val_fin_le.mpr (e.monotone (toLinearExtension.monotone hab))) 1
  · show Set.range _ = _
    ext k
    simp only [Set.mem_range, Set.mem_Icc, hc]
    constructor
    · rintro ⟨a, rfl⟩
      have := (e (toLinearExtension a)).isLt
      change 1 ≤ (e (toLinearExtension a) : ℕ) + 1 ∧
        (e (toLinearExtension a) : ℕ) + 1 ≤ Fintype.card (LinearExtension α)
      omega
    · rintro ⟨hk1, hk2⟩
      have hlt : k - 1 < Fintype.card (LinearExtension α) := by omega
      refine ⟨(e.symm ⟨k - 1, hlt⟩ : LinearExtension α), ?_⟩
      change (e (e.symm ⟨k - 1, hlt⟩) : ℕ) + 1 = k
      rw [OrderIso.apply_symm_apply]
      dsimp only
      omega

private noncomputable def linExt (α : Type*) [Finite α] [PartialOrder α] : Finset (α →o ℕ) :=
  ext_finite.toFinset

private lemma mem_linExt {α : Type*} [Finite α] [PartialOrder α] {σ : α →o ℕ} :
    σ ∈ linExt α ↔ Set.range σ = Set.Icc 1 (Nat.card α) := by
  simp [linExt]

private lemma linExt_card_pos (α : Type*) [Finite α] [PartialOrder α] :
    0 < (linExt α).card := by
  rcases ext_nonempty α with ⟨σ, hσ⟩
  exact Finset.card_pos.mpr ⟨σ, mem_linExt.mpr hσ⟩

/-- Number of linear extensions of `α` with `σ x < σ y`. -/
private noncomputable def cnt {α : Type*} [Finite α] [PartialOrder α] (x y : α) : ℕ :=
  ((linExt α).filter fun σ => σ x < σ y).card

private lemma cnt_add_comm {α : Type*} [Finite α] [PartialOrder α] {x y : α} (hne : x ≠ y) :
    cnt x y + cnt y x = (linExt α).card := by
  dsimp only [cnt]
  have hdisj : Disjoint ((linExt α).filter fun σ => σ x < σ y)
      ((linExt α).filter fun σ => σ y < σ x) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext σ
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    have hσne : σ x ≠ σ y := fun heq => hne (ext_injective (mem_linExt.mp h) heq)
    rcases lt_or_gt_of_ne hσne with h1 | h2
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨h, h2⟩

/-- Minimal elements of a nonempty finite subset `S` exist below any element of `S`. -/
private lemma exists_minimal_le {α : Type*} [PartialOrder α] (S : Finset α) {x : α} (hx : x ∈ S) :
    ∃ m ∈ S, m ≤ x ∧ ∀ y ∈ S, y ≤ m → y = m := by
  induction hn : S.card using Nat.strong_induction_on generalizing S x with
  | h n ih =>
    by_cases hmin : ∀ y ∈ S, y ≤ x → y = x
    · exact ⟨x, hx, le_rfl, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨y, hyS, hyx, hyne⟩
      have hcard : (S.erase x).card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem hx
      have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hyne, hyS⟩
      obtain ⟨m, hm', hmy, hmmin⟩ := ih (S.erase x).card hcard (S.erase x) hy' rfl
      have hmS : m ∈ S := Finset.mem_of_mem_erase hm'
      refine ⟨m, hmS, le_trans hmy hyx, ?_⟩
      intro z hzS hzm
      by_cases hzx : z = x
      · subst hzx
        exact absurd (le_antisymm hyx (le_trans hzm hmy)) hyne
      · exact hmmin z (Finset.mem_erase.mpr ⟨hzx, hzS⟩) hzm

/-- For a finite chain `D : Finset Q`, rank of `x ∈ D` in `1..D.card`. -/
private noncomputable def chainRank {Q : Type*} [PartialOrder Q] (D : Finset Q) (x : Q) : ℕ :=
  (D.filter fun y => y ≤ x).card

private lemma chainRank_strictMono {Q : Type*} [PartialOrder Q] {D : Finset Q}
    {x y : Q} (hy : y ∈ D)
    (hlt : x < y) : chainRank D x < chainRank D y := by
  dsimp only [chainRank]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, le_trans hz.2 hlt.le⟩
  · intro heq
    have : y ∈ D.filter fun z => z ≤ y := Finset.mem_filter.mpr ⟨hy, le_rfl⟩
    rw [← heq] at this
    exact not_le_of_gt hlt (Finset.mem_filter.mp this).2

private lemma chainRank_mono {Q : Type*} [PartialOrder Q] {D : Finset Q}
    {x y : Q} (hy : y ∈ D)
    (hle : x ≤ y) : chainRank D x ≤ chainRank D y := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (chainRank_strictMono hy hlt).le

private lemma chainRank_pos {Q : Type*} [PartialOrder Q] {D : Finset Q} {x : Q} (hx : x ∈ D) :
    1 ≤ chainRank D x :=
  Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl⟩⟩

private lemma chainRank_le_card {Q : Type*} [PartialOrder Q] {D : Finset Q} {x : Q} :
    chainRank D x ≤ D.card :=
  Finset.card_filter_le _ _

private lemma chainRank_image {Q : Type*} [PartialOrder Q] {D : Finset Q}
    (hchain : ∀ x ∈ D, ∀ y ∈ D, x ≤ y ∨ y ≤ x) :
    D.image (chainRank D) = Finset.Icc 1 D.card := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro k hk
    rcases Finset.mem_image.mp hk with ⟨x, hx, rfl⟩
    exact Finset.mem_Icc.mpr ⟨chainRank_pos hx, chainRank_le_card⟩
  · rw [Nat.card_Icc, Nat.add_sub_cancel, Finset.card_image_of_injOn]
    intro x hx y hy hxy
    by_contra hne
    rcases hchain x hx y hy with hle | hle
    · have := chainRank_strictMono hy (lt_of_le_of_ne hle hne); omega
    · have := chainRank_strictMono hx (lt_of_le_of_ne hle (Ne.symm hne)); omega

private lemma linExt_eq_chainRank_of_prefix {Q : Type*} [Finite Q] [PartialOrder Q]
    {D : Finset Q} (hchain : ∀ x ∈ D, ∀ y ∈ D, x ≤ y ∨ y ≤ x)
    {σ : Q →o ℕ} (hσ : σ ∈ linExt Q)
    (hpref : ∀ x ∈ D, ∀ y ∉ D, σ x < σ y) :
    ∀ x ∈ D, σ x = chainRank D x := by
  have : Fintype Q := Fintype.ofFinite Q
  have hinj := ext_injective (mem_linExt.mp hσ)
  have hrange := mem_linExt.mp hσ
  have hDimg : D.image σ = Finset.Icc 1 D.card := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro k hk
      rcases Finset.mem_image.mp hk with ⟨x, hxD, rfl⟩
      refine Finset.mem_Icc.mpr ⟨(ext_mem_Icc hrange x).1, ?_⟩
      -- Every m ∈ [1, σ x] is σ z for some z, and z must lie in D
      have hsub : Finset.Icc 1 (σ x) ⊆ D.image σ := by
        intro m hm
        have hm' : m ∈ Set.Icc 1 (Nat.card Q) :=
          ⟨(Finset.mem_Icc.mp hm).1, le_trans (Finset.mem_Icc.mp hm).2 (ext_mem_Icc hrange x).2⟩
        rw [← hrange] at hm'
        rcases hm' with ⟨z, rfl⟩
        refine Finset.mem_image_of_mem σ ?_
        by_contra hzD
        have := hpref x hxD z hzD
        have := (Finset.mem_Icc.mp hm).2
        omega
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel, Finset.card_image_of_injective D hinj] at hle
      exact hle
    · rw [Nat.card_Icc, Nat.add_sub_cancel, Finset.card_image_of_injective D hinj]
  intro x hxD
  have hlt_eq : (D.filter fun y => y ≤ x).image σ = Finset.Icc 1 (σ x) := by
    ext m
    constructor
    · intro hm
      rcases Finset.mem_image.mp hm with ⟨y, hy, rfl⟩
      exact Finset.mem_Icc.mpr ⟨(ext_mem_Icc hrange y).1, σ.monotone (Finset.mem_filter.mp hy).2⟩
    · intro hm
      have hm_le : m ≤ D.card := by
        have hximg : σ x ∈ Finset.Icc 1 D.card := hDimg ▸ Finset.mem_image_of_mem σ hxD
        exact le_trans (Finset.mem_Icc.mp hm).2 (Finset.mem_Icc.mp hximg).2
      have hmD : m ∈ D.image σ := hDimg.symm ▸ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, hm_le⟩
      rcases Finset.mem_image.mp hmD with ⟨y, hyD, rfl⟩
      refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyD, ?_⟩, rfl⟩
      rcases hchain y hyD x hxD with hle | hle
      · exact hle
      · have h1 := σ.monotone hle
        have h2 := (Finset.mem_Icc.mp hm).2
        exact (hinj (le_antisymm h2 h1)) ▸ le_rfl
  have hcard := congrArg Finset.card hlt_eq
  rw [Finset.card_image_of_injective _ hinj, Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact hcard.symm

/-- Bijection between linear extensions of `Q` putting a downset-chain `D` first and `linExt {x // x ∉ D}`. -/
private lemma card_prefix_eq_linExt_compl {Q : Type*} [Fintype Q] [PartialOrder Q]
    (D : Finset Q) (hdown : ∀ x y, y ∈ D → x ≤ y → x ∈ D)
    (hchain : ∀ x ∈ D, ∀ y ∈ D, x ≤ y ∨ y ≤ x) :
    ((linExt Q).filter fun σ => ∀ x ∈ D, ∀ y ∉ D, σ x < σ y).card =
      (linExt {x : Q // x ∉ D}).card := by
  have hcard_compl : D.card + Nat.card {x : Q // x ∉ D} = Nat.card Q := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_coe]
    have hle : D.card ≤ Fintype.card Q := Finset.card_le_univ D
    omega
  refine Finset.card_bij
    (fun σ hσ =>
      ⟨fun z => σ z.1 - D.card, fun z₁ z₂ hle => Nat.sub_le_sub_right (σ.monotone hle) D.card⟩)
    ?_ ?_ ?_
  · intro σ hσ
    rcases Finset.mem_filter.mp hσ with ⟨hσE, hpref⟩
    have hrange := mem_linExt.mp hσE
    have hinj := ext_injective hrange
    have hσD := linExt_eq_chainRank_of_prefix hchain hσE hpref
    have hD_lt : ∀ z : {x : Q // x ∉ D}, D.card < σ z.1 := by
      intro z
      by_cases hDe : D = ∅
      · subst hDe; simp only [Finset.card_empty]; exact (ext_mem_Icc hrange z.1).1
      · obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hDe
        -- Every rank 1..D.card is taken by some element of D
        by_contra hle
        push Not at hle
        have hpos := (ext_mem_Icc hrange z.1).1
        have hmem : σ z.1 ∈ D.image (chainRank D) :=
          (chainRank_image hchain).symm ▸ Finset.mem_Icc.mpr ⟨hpos, hle⟩
        rcases Finset.mem_image.mp hmem with ⟨x, hxD, hxrk⟩
        have heq : σ x = σ z.1 := by rw [hσD x hxD, hxrk]
        exact z.2 (hinj heq ▸ hxD)
    rw [mem_linExt]
    ext k
    simp only [Set.mem_range, Set.mem_Icc]
    constructor
    · rintro ⟨z, rfl⟩
      have hz1 := hD_lt z
      have hz2 := (ext_mem_Icc hrange z.1).2
      change 1 ≤ σ z.1 - D.card ∧ σ z.1 - D.card ≤ Nat.card {x : Q // x ∉ D}
      omega
    · rintro ⟨hk1, hk2⟩
      have hm : D.card + k ∈ Set.Icc 1 (Nat.card Q) := by constructor <;> omega
      rw [← hrange] at hm
      rcases hm with ⟨x, hx⟩
      have hxD : x ∉ D := by
        intro hmem
        have := hσD x hmem
        have := chainRank_le_card (D := D) (x := x)
        omega
      refine ⟨⟨x, hxD⟩, ?_⟩
      change σ x - D.card = k
      omega
  · intro σ₁ h₁ σ₂ h₂ heq
    rcases Finset.mem_filter.mp h₁ with ⟨h₁E, hpref₁⟩
    rcases Finset.mem_filter.mp h₂ with ⟨h₂E, hpref₂⟩
    have hσ₁D := linExt_eq_chainRank_of_prefix hchain h₁E hpref₁
    have hσ₂D := linExt_eq_chainRank_of_prefix hchain h₂E hpref₂
    ext x
    by_cases hxD : x ∈ D
    · rw [hσ₁D x hxD, hσ₂D x hxD]
    · have hsub : σ₁ x - D.card = σ₂ x - D.card := DFunLike.congr_fun heq ⟨x, hxD⟩
      have hgt : ∀ (σ : Q →o ℕ), σ ∈ linExt Q → (∀ a ∈ D, ∀ y ∉ D, σ a < σ y) → D.card < σ x := by
        intro σ hσE hpref
        have hrange := mem_linExt.mp hσE
        have hinj := ext_injective hrange
        have hσD := linExt_eq_chainRank_of_prefix hchain hσE hpref
        by_contra hle; push Not at hle
        have hmem : σ x ∈ D.image (chainRank D) :=
          (chainRank_image hchain).symm ▸ Finset.mem_Icc.mpr ⟨(ext_mem_Icc hrange x).1, hle⟩
        rcases Finset.mem_image.mp hmem with ⟨d, hdD, hdrk⟩
        have hσeq : σ d = σ x := by rw [hσD d hdD, hdrk]
        exact hxD (hinj hσeq ▸ hdD)
      have h1 := hgt σ₁ h₁E hpref₁
      have h2 := hgt σ₂ h₂E hpref₂
      omega
  · intro τ hτ
    have hτr := mem_linExt.mp hτ
    let f : Q → ℕ := fun x => if hx : x ∈ D then chainRank D x else D.card + τ ⟨x, hx⟩
    have hf_mono : Monotone f := by
      intro x y hxy
      by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
      · simp only [f, hx, hy, ↓reduceDIte]; exact chainRank_mono hy hxy
      · simp only [f, hx, hy, ↓reduceDIte]
        have := chainRank_le_card (D := D) (x := x)
        have := (ext_mem_Icc hτr ⟨y, hy⟩).1
        omega
      · exact absurd (hdown x y hy hxy) hx
      · simp only [f, hx, hy, ↓reduceDIte]
        exact Nat.add_le_add_left (τ.monotone hxy) D.card
    let σ : Q →o ℕ := ⟨f, hf_mono⟩
    refine ⟨σ, Finset.mem_filter.mpr ⟨mem_linExt.mpr ?_, ?_⟩, ?_⟩
    · ext k
      simp only [Set.mem_range, Set.mem_Icc]
      constructor
      · rintro ⟨x, rfl⟩
        change 1 ≤ f x ∧ f x ≤ Nat.card Q
        by_cases hx : x ∈ D
        · simp only [f, hx, ↓reduceDIte]
          exact ⟨chainRank_pos hx, le_trans chainRank_le_card (by omega)⟩
        · simp only [f, hx, ↓reduceDIte]
          have := ext_mem_Icc hτr ⟨x, hx⟩
          omega
      · rintro ⟨hk1, hk2⟩
        by_cases hkle : k ≤ D.card
        · have hmem : k ∈ D.image (chainRank D) :=
            (chainRank_image hchain).symm ▸ Finset.mem_Icc.mpr ⟨hk1, hkle⟩
          rcases Finset.mem_image.mp hmem with ⟨x, hxD, hxrk⟩
          refine ⟨x, ?_⟩
          change f x = k; simp [f, hxD, hxrk]
        · have hm : k - D.card ∈ Set.Icc 1 (Nat.card {x : Q // x ∉ D}) := by constructor <;> omega
          rw [← hτr] at hm
          rcases hm with ⟨z, hz⟩
          refine ⟨z.1, ?_⟩
          change f z.1 = k; simp only [f, z.2, ↓reduceDIte]; rw [hz]; omega
    · intro x hxD y hyD
      change f x < f y
      simp only [f, hxD, hyD, ↓reduceDIte]
      have := chainRank_le_card (D := D) (x := x)
      have := (ext_mem_Icc hτr ⟨y, hyD⟩).1
      omega
    · ext z
      change f z.1 - D.card = τ z
      simp [f, z.2]

/-- Linial's 1984 Theorem: every finite non-total poset of width ≤ 2 has a 1/3–2/3 balanced pair. -/
private lemma width_le_two_balanced :
    ∀ n : ℕ, ∀ (Q : Type) [Fintype Q] [PartialOrder Q],
      Fintype.card Q = n →
      ¬ Std.Total (α := Q) (· ≤ ·) →
      (∀ a b c : Q, a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b) →
      ∃ x y : Q, (linExt Q).card ≤ 3 * cnt x y ∧ 3 * cnt x y ≤ 2 * (linExt Q).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Q _ _ hcard hnot_total hwidth
    have hEpos : 0 < (linExt Q).card := linExt_card_pos Q
    -- Since Q is not total, Q is nonempty and has a minimal element m₁
    have hne : (Finset.univ : Finset Q).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hnot_total
      exact ⟨fun a _ => absurd (Finset.mem_univ a) (hempty ▸ Finset.notMem_empty a)⟩
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨m₁, _, _, hm₁_min⟩ := exists_minimal_le Finset.univ hx₀
    by_cases hall : ∀ x : Q, m₁ ≤ x
    · -- Case 1: m₁ is the unique minimal element of Q; reduce to Q \ {m₁}
      let Q' := {x : Q // x ≠ m₁}
      have hcard' : Fintype.card Q' < n := by
        rw [← hcard, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
        have : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨m₁⟩
        omega
      have hnot_total' : ¬ Std.Total (α := Q') (· ≤ ·) := by
        intro htot
        apply hnot_total
        refine ⟨fun a b => ?_⟩
        by_cases ha : a = m₁
        · exact Or.inl (ha ▸ hall b)
        · by_cases hb : b = m₁
          · exact Or.inr (hb ▸ hall a)
          · exact htot.total ⟨a, ha⟩ ⟨b, hb⟩
      have hwidth' : ∀ a b c : Q', a ≤ b ∨ b ≤ a ∨ a ≤ c ∨ c ≤ a ∨ b ≤ c ∨ c ≤ b :=
        fun a b c => hwidth a.1 b.1 c.1
      obtain ⟨x', y', hlo', hhi'⟩ := ih (Fintype.card Q') hcard' Q' rfl hnot_total' hwidth'
      -- Bijection between linExt Q and linExt Q' preserving `<`
      have : Nonempty Q := ⟨m₁⟩
      have hD_card : ((linExt Q).filter fun σ => ∀ a ∈ ({m₁} : Finset Q), ∀ y ∉ ({m₁} : Finset Q), σ a < σ y) =
          linExt Q := by
        refine Finset.filter_true_of_mem fun σ hσ a ha y hy => ?_
        have ham : a = m₁ := Finset.mem_singleton.mp ha
        rw [ham]
        have hne_y : y ≠ m₁ := Finset.mem_singleton.not.mp hy
        exact lt_of_le_of_ne (σ.monotone (hall y))
          (fun h => hne_y (ext_injective (mem_linExt.mp hσ) h).symm)
      have hQ_eq : (linExt Q).card = (linExt Q').card := by
        have h := card_prefix_eq_linExt_compl ({m₁} : Finset Q)
          (fun x y hy hxy => Finset.mem_singleton.mpr (hm₁_min x (Finset.mem_univ _) (Finset.mem_singleton.mp hy ▸ hxy)))
          (fun x hx y hy => by rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact Or.inl le_rfl)
        rw [hD_card] at h
        have heq : (linExt {x : Q // x ∉ ({m₁} : Finset Q)}).card = (linExt Q').card := by
          refine Finset.card_bij
            (fun σ _ => ⟨fun z => σ ⟨z.1, Finset.mem_singleton.not.mpr z.2⟩,
              fun _ _ hle => σ.monotone hle⟩)
            ?_ ?_ ?_
          · intro σ hσ
            rw [mem_linExt] at hσ ⊢
            have hnc : Nat.card {x : Q // x ∉ ({m₁} : Finset Q)} = Nat.card Q' := by
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
              exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_singleton.not)
            rw [← hnc, ← hσ]
            ext k; simp only [Set.mem_range]
            exact ⟨fun ⟨z, hz⟩ => ⟨⟨z.1, Finset.mem_singleton.not.mpr z.2⟩, hz⟩,
              fun ⟨z, hz⟩ => ⟨⟨z.1, Finset.mem_singleton.not.mp z.2⟩, hz⟩⟩
          · intro σ₁ _ σ₂ _ h
            ext z; exact DFunLike.congr_fun h ⟨z.1, Finset.mem_singleton.not.mp z.2⟩
          · intro τ hτ
            refine ⟨⟨fun z => τ ⟨z.1, Finset.mem_singleton.not.mp z.2⟩, fun _ _ hle => τ.monotone hle⟩,
              ?_, by ext z; rfl⟩
            rw [mem_linExt] at hτ ⊢
            have hnc : Nat.card {x : Q // x ∉ ({m₁} : Finset Q)} = Nat.card Q' := by
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
              exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_singleton.not)
            rw [hnc, ← hτ]
            ext k; simp only [Set.mem_range]
            exact ⟨fun ⟨z, hz⟩ => ⟨⟨z.1, Finset.mem_singleton.not.mp z.2⟩, hz⟩,
              fun ⟨z, hz⟩ => ⟨⟨z.1, Finset.mem_singleton.not.mpr z.2⟩, hz⟩⟩
        exact h.trans heq
      have hcnt_eq : cnt x'.1 y'.1 = cnt x' y' := by
        dsimp only [cnt]
        refine Finset.card_bij
          (fun σ _ => ⟨fun z => σ z.1 - 1, fun _ _ hle => Nat.sub_le_sub_right (σ.monotone hle) 1⟩)
          ?_ ?_ ?_
        · intro σ hσ
          rcases Finset.mem_filter.mp hσ with ⟨hσE, hlt⟩
          have hσr := mem_linExt.mp hσE
          have hinj := ext_injective hσr
          have hσm : σ m₁ = 1 := by
            have h1 := (ext_mem_Icc hσr m₁).1
            have hmem : 1 ∈ Set.range σ := by
              rw [hσr]; exact ⟨le_rfl, Nat.card_pos⟩
            rcases hmem with ⟨z, hz⟩
            have := σ.monotone (hall z)
            omega
          have hgt1 : ∀ z : Q', 1 < σ z.1 := fun z =>
            lt_of_le_of_ne (hσm ▸ σ.monotone (hall z.1)) (fun h => z.2 (hinj (hσm ▸ h.symm)))
          refine Finset.mem_filter.mpr ⟨mem_linExt.mpr ?_, ?_⟩
          · ext k; simp only [Set.mem_range, Set.mem_Icc]
            have hnc : 1 + Nat.card Q' = Nat.card Q := by
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
                Fintype.card_subtype_compl, Fintype.card_subtype_eq]
              have : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨m₁⟩
              omega
            constructor
            · rintro ⟨z, rfl⟩
              have := hgt1 z; have := (ext_mem_Icc hσr z.1).2
              change 1 ≤ σ z.1 - 1 ∧ σ z.1 - 1 ≤ Nat.card Q'; omega
            · rintro ⟨hk1, hk2⟩
              have hm : k + 1 ∈ Set.Icc 1 (Nat.card Q) := by constructor <;> omega
              rw [← hσr] at hm
              rcases hm with ⟨z, hz⟩
              have hzne : z ≠ m₁ := fun h => by rw [h, hσm] at hz; omega
              refine ⟨⟨z, hzne⟩, ?_⟩
              change σ z - 1 = k; omega
          · change σ x'.1 - 1 < σ y'.1 - 1
            have := hgt1 x'; have := hgt1 y'; omega
        · intro σ₁ h₁ σ₂ h₂ heq
          have h₁E := (Finset.mem_filter.mp h₁).1
          have h₂E := (Finset.mem_filter.mp h₂).1
          have hm1 : ∀ σ ∈ linExt Q, σ m₁ = 1 := fun σ hσ => by
            have hσr := mem_linExt.mp hσ
            have hmem : 1 ∈ Set.range σ := hσr.symm ▸ ⟨le_rfl, Nat.card_pos⟩
            rcases hmem with ⟨z, hz⟩
            have := (ext_mem_Icc hσr m₁).1; have := σ.monotone (hall z); omega
          ext z
          by_cases hz : z = m₁
          · rw [hz, hm1 σ₁ h₁E, hm1 σ₂ h₂E]
          · have hsub : σ₁ z - 1 = σ₂ z - 1 := DFunLike.congr_fun heq ⟨z, hz⟩
            have h1 := (ext_mem_Icc (mem_linExt.mp h₁E) z).1
            have h2 := (ext_mem_Icc (mem_linExt.mp h₂E) z).1
            omega
        · intro τ hτ
          rcases Finset.mem_filter.mp hτ with ⟨hτE, hlt⟩
          have hτr := mem_linExt.mp hτE
          let f : Q → ℕ := fun z => if hz : z = m₁ then 1 else τ ⟨z, hz⟩ + 1
          have hf_mono : Monotone f := by
            intro a b hab
            by_cases ha : a = m₁ <;> by_cases hb : b = m₁
            · simp [f, ha, hb]
            · simp only [f, ha, hb, ↓reduceDIte]; omega
            · exact absurd (hm₁_min a (Finset.mem_univ _) (hb ▸ hab)) ha
            · simp only [f, ha, hb, ↓reduceDIte]; exact Nat.add_le_add_right (τ.monotone hab) 1
          refine ⟨⟨f, hf_mono⟩, Finset.mem_filter.mpr ⟨mem_linExt.mpr ?_, ?_⟩, ?_⟩
          · ext k; simp only [Set.mem_range, Set.mem_Icc]
            have hnc : 1 + Nat.card Q' = Nat.card Q := by
              rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
                Fintype.card_subtype_compl, Fintype.card_subtype_eq]
              have : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨m₁⟩
              omega
            constructor
            · rintro ⟨z, rfl⟩
              by_cases hz : z = m₁
              · change 1 ≤ f z ∧ f z ≤ Nat.card Q; simp only [f, hz, ↓reduceDIte]; omega
              · change 1 ≤ f z ∧ f z ≤ Nat.card Q; simp only [f, hz, ↓reduceDIte]
                have := ext_mem_Icc hτr ⟨z, hz⟩; omega
            · rintro ⟨hk1, hk2⟩
              by_cases hk : k = 1
              · refine ⟨m₁, ?_⟩; change f m₁ = k; simp [f, hk]
              · have hm : k - 1 ∈ Set.Icc 1 (Nat.card Q') := by constructor <;> omega
                rw [← hτr] at hm
                rcases hm with ⟨z, hz⟩
                refine ⟨z.1, ?_⟩; change f z.1 = k; simp only [f, z.2, ↓reduceDIte]; rw [hz]; omega
          · change f x'.1 < f y'.1; simp only [f, x'.2, y'.2, ↓reduceDIte]
            exact Nat.add_lt_add_right hlt 1
          · ext z; change f z.1 - 1 = τ z; simp [f, z.2]
      exact ⟨x'.1, y'.1, by rw [hQ_eq, hcnt_eq]; exact hlo', by rw [hQ_eq, hcnt_eq]; exact hhi'⟩
    · -- Case 2: Q has two distinct minimal elements m₁, m₂
      push Not at hall
      rcases hall with ⟨w, hw⟩
      obtain ⟨m₂, _, hm₂w, hm₂_min⟩ := exists_minimal_le Finset.univ (Finset.mem_univ w)
      have hmne : m₁ ≠ m₂ := fun h => hw (h ▸ hm₂w)
      -- Check if (m₁, m₂) is already balanced
      by_cases hbal : (linExt Q).card ≤ 3 * cnt m₁ m₂ ∧ 3 * cnt m₁ m₂ ≤ 2 * (linExt Q).card
      · exact ⟨m₁, m₂, hbal⟩
      · -- Otherwise, WLOG 2 * |E| < 3 * cnt a₀ b (swapping m₁, m₂ if needed)
        have hsum := cnt_add_comm hmne
        have hstart : ∃ a₀ b : Q, a₀ ≠ b ∧
            (∀ y : Q, y ≤ a₀ → y = a₀) ∧ (∀ y : Q, y ≤ b → y = b) ∧
            2 * (linExt Q).card < 3 * cnt a₀ b := by
          by_cases hhi : 2 * (linExt Q).card < 3 * cnt m₁ m₂
          · exact ⟨m₁, m₂, hmne, fun y hy => hm₁_min y (Finset.mem_univ _) hy,
              fun y hy => hm₂_min y (Finset.mem_univ _) hy, hhi⟩
          · have hlo : 3 * cnt m₁ m₂ < (linExt Q).card := by omega
            exact ⟨m₂, m₁, hmne.symm, fun y hy => hm₂_min y (Finset.mem_univ _) hy,
              fun y hy => hm₁_min y (Finset.mem_univ _) hy, by omega⟩
        rcases hstart with ⟨a₀, b, hab_ne, ha₀_min, hb_min, hab_hi⟩
        -- Chain-climbing induction on `Fintype.card Q - D.card`
        have hclimb : ∀ r : ℕ, ∀ (D : Finset Q) (a : Q),
            Fintype.card Q - D.card = r →
            b ∉ D → a ∈ D →
            (∀ x y, y ∈ D → x ≤ y → x ∈ D) →
            (∀ x ∈ D, ∀ y ∈ D, x ≤ y ∨ y ≤ x) →
            (∀ x ∈ D, x ≤ a) →
            (∀ x, x ∉ D → a ≤ x ∨ b ≤ x) →
            2 * (linExt Q).card < 3 * cnt a b →
            ∃ x y : Q, (linExt Q).card ≤ 3 * cnt x y ∧ 3 * cnt x y ≤ 2 * (linExt Q).card := by
          intro r
          induction r using Nat.strong_induction_on with
          | h r ihr =>
            intro D a hr hbD haD hdown hchain hmax hcov hhi
            have hab : a ≠ b := fun h => hbD (h ▸ haD)
            have hcnt_ab : cnt a b = (linExt {x : Q // x ∉ D}).card := by
              rw [← card_prefix_eq_linExt_compl D hdown hchain]
              dsimp only [cnt]
              congr 1; ext σ
              simp only [Finset.mem_filter]
              refine and_congr_right fun hσE => ?_
              constructor
              · intro hlt x hxD y hyD
                have hxa : σ x ≤ σ a := σ.monotone (hmax x hxD)
                rcases hcov y hyD with hay | hby
                · have hne_ay : a ≠ y := fun h => hyD (h ▸ haD)
                  have hlt_ay : σ a < σ y := lt_of_le_of_ne (σ.monotone hay)
                    (fun h => hne_ay (ext_injective (mem_linExt.mp hσE) h))
                  exact lt_of_le_of_lt hxa hlt_ay
                · exact lt_of_le_of_lt hxa (lt_of_lt_of_le hlt (σ.monotone hby))
              · intro hpref
                exact hpref a haD b hbD
            -- Bound `linExt (Q \ (insert b D)) ≤ cnt b a` by putting `b` first, then `D`, then the rest
            have hle_ba : (linExt {x : Q // x ∉ insert b D}).card ≤ cnt b a := by
              -- Direct injection from linExt {x : Q // x ∉ insert b D} into (linExt Q).filter (σ b < σ a)
              dsimp only [cnt]
              have hcard_ins : (insert b D).card = D.card + 1 := Finset.card_insert_of_notMem hbD
              have hcard_compl : D.card + 1 + Nat.card {x : Q // x ∉ insert b D} = Nat.card Q := by
                rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
                  Fintype.card_coe, hcard_ins]
                have hle : D.card + 1 ≤ Fintype.card Q := hcard_ins ▸ Finset.card_le_univ (insert b D)
                omega
              let emb : ({x : Q // x ∉ insert b D} →o ℕ) → (Q →o ℕ) := fun τ =>
                if hτ : τ ∈ linExt {x : Q // x ∉ insert b D} then
                  ⟨fun x =>
                    if hx : x = b then 1
                    else if hxD : x ∈ D then chainRank D x + 1
                    else D.card + 1 + τ ⟨x, fun h => (Finset.mem_insert.mp h).elim hx hxD⟩,
                   by
                    have hτr := mem_linExt.mp hτ
                    intro x y hxy
                    by_cases hxb : x = b <;> by_cases hyb : y = b
                    · simp [hxb, hyb]
                    · simp only [hxb, hyb, ↓reduceDIte]
                      split_ifs
                      · have := chainRank_pos (D := D) (x := y); omega
                      · omega
                    · exact absurd (hb_min x (hyb ▸ hxy)) hxb
                    · simp only [hxb, hyb, ↓reduceDIte]
                      by_cases hxD : x ∈ D <;> by_cases hyD : y ∈ D
                      · simp only [hxD, hyD, ↓reduceDIte]
                        exact Nat.add_le_add_right (chainRank_mono hyD hxy) 1
                      · simp only [hxD, hyD, ↓reduceDIte]
                        have := chainRank_le_card (D := D) (x := x)
                        have := (ext_mem_Icc hτr ⟨y, fun h => (Finset.mem_insert.mp h).elim hyb hyD⟩).1
                        omega
                      · exact absurd (hdown x y hyD hxy) hxD
                      · simp only [hxD, hyD, ↓reduceDIte]
                        exact Nat.add_le_add_left (τ.monotone hxy) (D.card + 1)⟩
                else ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
              refine Finset.card_le_card_of_injOn emb ?_ ?_
              · intro τ hτ'
                have hτ : τ ∈ linExt {x : Q // x ∉ insert b D} := Finset.mem_coe.mp hτ'
                have hτr := mem_linExt.mp hτ
                have hemb : ∀ x : Q, emb τ x =
                    if hx : x = b then 1
                    else if hxD : x ∈ D then chainRank D x + 1
                    else D.card + 1 + τ ⟨x, fun h => (Finset.mem_insert.mp h).elim hx hxD⟩ := fun x => by
                  dsimp only [emb]; rw [dif_pos hτ]; rfl
                rw [Finset.mem_coe, Finset.mem_filter]
                refine ⟨mem_linExt.mpr ?_, ?_⟩
                · ext k; simp only [Set.mem_range, Set.mem_Icc]
                  constructor
                  · rintro ⟨x, rfl⟩
                    rw [hemb x]
                    by_cases hxb : x = b
                    · rw [dif_pos hxb]; omega
                    · rw [dif_neg hxb]
                      by_cases hxD : x ∈ D
                      · rw [dif_pos hxD]
                        have := chainRank_pos hxD; have := chainRank_le_card (D := D) (x := x); omega
                      · rw [dif_neg hxD]
                        have := ext_mem_Icc hτr ⟨x, fun h => (Finset.mem_insert.mp h).elim hxb hxD⟩; omega
                  · rintro ⟨hk1, hk2⟩
                    by_cases hk : k = 1
                    · refine ⟨b, ?_⟩; rw [hemb b, dif_pos rfl, hk]
                    · by_cases hkle : k ≤ D.card + 1
                      · have hmem : k - 1 ∈ D.image (chainRank D) :=
                          (chainRank_image hchain).symm ▸ Finset.mem_Icc.mpr (by constructor <;> omega)
                        rcases Finset.mem_image.mp hmem with ⟨x, hxD, hxrk⟩
                        have hxb : x ≠ b := fun h => hbD (h ▸ hxD)
                        refine ⟨x, ?_⟩; rw [hemb x, dif_neg hxb, dif_pos hxD]; omega
                      · have hm : k - (D.card + 1) ∈ Set.Icc 1 (Nat.card {x : Q // x ∉ insert b D}) := by
                          constructor <;> omega
                        rw [← hτr] at hm
                        rcases hm with ⟨z, hz⟩
                        have hzb : z.1 ≠ b := fun h => z.2 (Finset.mem_insert.mpr (Or.inl h))
                        have hzD : z.1 ∉ D := fun h => z.2 (Finset.mem_insert.mpr (Or.inr h))
                        refine ⟨z.1, ?_⟩; rw [hemb z.1, dif_neg hzb, dif_neg hzD]
                        have hz' : τ ⟨z.1, fun h => (Finset.mem_insert.mp h).elim hzb hzD⟩ = k - (D.card + 1) := hz
                        omega
                · rw [hemb b, dif_pos rfl, hemb a, dif_neg hab, dif_pos haD]
                  have := chainRank_pos haD; omega
              · intro τ₁ h₁' τ₂ h₂' heq
                have h₁ : τ₁ ∈ linExt {x : Q // x ∉ insert b D} := Finset.mem_coe.mp h₁'
                have h₂ : τ₂ ∈ linExt {x : Q // x ∉ insert b D} := Finset.mem_coe.mp h₂'
                ext z
                have hzb : z.1 ≠ b := fun h => z.2 (Finset.mem_insert.mpr (Or.inl h))
                have hzD : z.1 ∉ D := fun h => z.2 (Finset.mem_insert.mpr (Or.inr h))
                have hfun := DFunLike.congr_fun heq z.1
                dsimp only [emb] at hfun
                rw [dif_pos h₁, dif_pos h₂] at hfun
                change (if _ : z.1 = b then _ else _) = (if _ : z.1 = b then _ else _) at hfun
                simp only [hzb, hzD, ↓reduceDIte] at hfun
                change D.card + 1 + τ₁ z = D.card + 1 + τ₂ z at hfun
                omega
            -- Now check if b is the unique minimal element of Q \ D
            have hba_lo : 3 * cnt b a < (linExt Q).card := by
              have := cnt_add_comm hab; omega
            have hex_other : ∃ y : Q, y ∉ insert b D := by
              by_contra hnone
              push Not at hnone
              -- Then every element of Q \ D is b, so |linExt (Q \ D)| = 1 = |linExt (Q \ insert b D)|
              have hcard1 : (linExt {x : Q // x ∉ D}).card = (linExt {x : Q // x ∉ insert b D}).card := by
                have hsub1 : ∀ z : {x : Q // x ∉ D}, z = ⟨b, hbD⟩ := fun z => Subtype.ext (by
                  by_contra hzb
                  exact (Finset.mem_insert.mp (hnone z.1)).elim hzb z.2)
                let _ : Unique {x : Q // x ∉ D} := ⟨⟨⟨b, hbD⟩⟩, hsub1⟩
                let _ : IsEmpty {x : Q // x ∉ insert b D} := ⟨fun z => z.2 (hnone z.1)⟩
                have h1 : (linExt {x : Q // x ∉ D}).card = 1 := by
                  have hpos := linExt_card_pos {x : Q // x ∉ D}
                  refine le_antisymm ?_ hpos
                  rw [Finset.card_le_one]
                  intro σ₁ h₁ σ₂ h₂
                  ext z
                  have hz := hsub1 z; subst hz
                  have h1m := ext_mem_Icc (mem_linExt.mp h₁) ⟨b, hbD⟩
                  have h2m := ext_mem_Icc (mem_linExt.mp h₂) ⟨b, hbD⟩
                  rw [Nat.card_eq_fintype_card, Fintype.card_unique] at h1m h2m
                  omega
                have h2 : (linExt {x : Q // x ∉ insert b D}).card = 1 := by
                  have hpos := linExt_card_pos {x : Q // x ∉ insert b D}
                  refine le_antisymm ?_ hpos
                  rw [Finset.card_le_one]
                  intro σ₁ _ σ₂ _; ext z; exact isEmptyElim z
                rw [h1, h2]
              rw [hcnt_ab, hcard1] at hhi
              omega
            -- Check if every element of Q \ D is ≥ b
            by_cases hb_all : ∀ x : Q, x ∉ D → b ≤ x
            · -- Then every linear extension of Q \ D puts b at 1, so |linExt (Q \ D)| = |linExt (Q \ insert b D)|
              have hcard_eq : (linExt {x : Q // x ∉ D}).card = (linExt {x : Q // x ∉ insert b D}).card := by
                have hpref_all : ((linExt {x : Q // x ∉ D}).filter fun σ =>
                    ∀ x ∈ ({⟨b, hbD⟩} : Finset {x : Q // x ∉ D}),
                    ∀ y ∉ ({⟨b, hbD⟩} : Finset {x : Q // x ∉ D}), σ x < σ y) =
                    linExt {x : Q // x ∉ D} := by
                  refine Finset.filter_true_of_mem fun σ hσ x hx y hy => ?_
                  have hxb : x = ⟨b, hbD⟩ := Finset.mem_singleton.mp hx
                  subst hxb
                  have hne_y : y ≠ ⟨b, hbD⟩ := Finset.mem_singleton.not.mp hy
                  exact lt_of_le_of_ne (σ.monotone (hb_all y.1 y.2))
                    (fun h => hne_y (ext_injective (mem_linExt.mp hσ) h).symm)
                have h := card_prefix_eq_linExt_compl ({⟨b, hbD⟩} : Finset {x : Q // x ∉ D})
                  (fun x y hy hxy => Finset.mem_singleton.mpr (Subtype.ext (by
                    have hyb : y.1 = b := congrArg Subtype.val (Finset.mem_singleton.mp hy)
                    exact hb_min x.1 (hyb ▸ hxy))))
                  (fun x hx y hy => by rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact Or.inl le_rfl)
                have h' : (linExt {x : Q // x ∉ D}).card =
                    (linExt {z : {x : Q // x ∉ D} // z ∉ ({⟨b, hbD⟩} : Finset {x : Q // x ∉ D})}).card := by
                  rw [← h]; congr 1; convert hpref_all.symm
                -- Equiv between {z : {x // x ∉ D} // z ∉ {⟨b, hbD⟩}} and {x : Q // x ∉ insert b D}
                let e : {z : {x : Q // x ∉ D} // z ∉ ({⟨b, hbD⟩} : Finset {x : Q // x ∉ D})} ≃o
                    {x : Q // x ∉ insert b D} :=
                  { toFun := fun z => ⟨z.1.1, fun h => (Finset.mem_insert.mp h).elim
                      (fun heq => z.2 (Finset.mem_singleton.mpr (Subtype.ext heq))) z.1.2⟩
                    invFun := fun x => ⟨⟨x.1, fun h => x.2 (Finset.mem_insert.mpr (Or.inr h))⟩,
                      Finset.mem_singleton.not.mpr fun h =>
                        x.2 (Finset.mem_insert.mpr (Or.inl (congrArg Subtype.val h)))⟩
                    left_inv := fun _ => rfl
                    right_inv := fun _ => rfl
                    map_rel_iff' := Iff.rfl }
                have heq : (linExt {z : {x : Q // x ∉ D} // z ∉ ({⟨b, hbD⟩} : Finset {x : Q // x ∉ D})}).card =
                    (linExt {x : Q // x ∉ insert b D}).card := by
                  refine Finset.card_bij (fun σ _ => σ.comp (e.symm : _ →o _)) ?_ ?_ ?_
                  · intro σ hσ
                    rw [mem_linExt] at hσ ⊢
                    have hnc : Nat.card {z : {x : Q // x ∉ D} // z ∉ ({⟨b, hbD⟩} : Finset {x : Q // x ∉ D})} =
                        Nat.card {x : Q // x ∉ insert b D} := Nat.card_congr e.toEquiv
                    rw [← hnc, ← hσ]
                    change Set.range (σ ∘ e.symm) = Set.range σ
                    rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
                  · intro σ₁ _ σ₂ _ h
                    ext z; have := DFunLike.congr_fun h (e z); simpa using this
                  · intro τ hτ
                    refine ⟨τ.comp (e : _ →o _), ?_, by ext x; simp⟩
                    rw [mem_linExt] at hτ ⊢
                    have hnc : Nat.card {z : {x : Q // x ∉ D} // z ∉ ({⟨b, hbD⟩} : Finset {x : Q // x ∉ D})} =
                        Nat.card {x : Q // x ∉ insert b D} := Nat.card_congr e.toEquiv
                    rw [hnc, ← hτ]
                    change Set.range (τ ∘ e) = Set.range τ
                    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ]
                exact h'.trans heq
              rw [hcnt_ab, hcard_eq] at hhi
              omega
            · -- There is a second minimal element a' of Q \ D distinct from b!
              push Not at hb_all
              rcases hb_all with ⟨w', hw'D, hnot_bw'⟩
              let S := Finset.univ.filter fun x : Q => x ∉ D
              have hw'S : w' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'D⟩
              obtain ⟨a', ha'S, ha'w', ha'_min⟩ := exists_minimal_le S hw'S
              have ha'D : a' ∉ D := (Finset.mem_filter.mp ha'S).2
              have ha'b : a' ≠ b := fun h => hnot_bw' (h ▸ ha'w')
              -- Prove a < a'
              have ha_le_a' : a ≤ a' := by
                rcases hcov a' ha'D with h1 | h2
                · exact h1
                · exact absurd (ha'_min b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbD⟩) h2) ha'b.symm
              -- Prove every x ∉ insert a' D satisfies a' ≤ x ∨ b ≤ x
              have hcov' : ∀ x : Q, x ∉ insert a' D → a' ≤ x ∨ b ≤ x := by
                intro x hx'
                have hxD : x ∉ D := fun h => hx' (Finset.mem_insert.mpr (Or.inr h))
                obtain ⟨m, hmS, hmx, hm_min⟩ := exists_minimal_le S
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxD⟩)
                by_cases hma' : m = a'
                · exact Or.inl (hma' ▸ hmx)
                · by_cases hmb : m = b
                  · exact Or.inr (hmb ▸ hmx)
                  · exfalso
                    have hmD : m ∉ D := (Finset.mem_filter.mp hmS).2
                    rcases hwidth m a' b with h1 | h2 | h3 | h4 | h5 | h6
                    · exact hma' (ha'_min m hmS h1)
                    · exact Ne.symm hma' (hm_min a' ha'S h2)
                    · exact hmb (hb_min m h3)
                    · exact Ne.symm hmb (hm_min b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbD⟩) h4)
                    · exact ha'b (hb_min a' h5)
                    · exact ha'b.symm (ha'_min b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbD⟩) h6)
              -- Key identity: cnt b a' = cnt b a + |linExt (Q \ insert b D)|
              have hcnt_ba' : cnt b a' = cnt b a + (linExt {x : Q // x ∉ insert b D}).card := by
                have hsub : ((linExt Q).filter fun σ => σ b < σ a) ⊆
                    ((linExt Q).filter fun σ => σ b < σ a') := by
                  intro σ hσ
                  rcases Finset.mem_filter.mp hσ with ⟨hσE, hlt⟩
                  exact Finset.mem_filter.mpr ⟨hσE, lt_of_lt_of_le hlt (σ.monotone ha_le_a')⟩
                have hdiff : ((linExt Q).filter fun σ => σ b < σ a') \
                    ((linExt Q).filter fun σ => σ b < σ a) =
                    (linExt Q).filter fun σ => σ a < σ b ∧ σ b < σ a' := by
                  ext σ; simp only [Finset.mem_sdiff, Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨hσE, h1⟩, h2⟩
                    refine ⟨hσE, ?_, h1⟩
                    have hne : σ a ≠ σ b := fun h => hab (ext_injective (mem_linExt.mp hσE) h)
                    have hge : σ a ≤ σ b := not_lt.mp fun h => h2 ⟨hσE, h⟩
                    exact lt_of_le_of_ne hge hne
                  · rintro ⟨hσE, h1, h2⟩
                    exact ⟨⟨hσE, h2⟩, fun h => lt_asymm h1 h.2⟩
                have hpart := Finset.card_sdiff_add_card_eq_card hsub
                rw [hdiff] at hpart
                dsimp only [cnt]
                rw [← hpart, add_comm]
                congr 1
                -- Bijection between {σ ∈ linExt Q | σ a < σ b ∧ σ b < σ a'} and linExt (Q \ insert b D)
                have hcard_ins : (insert b D).card = D.card + 1 := Finset.card_insert_of_notMem hbD
                have hcard_compl : D.card + 1 + Nat.card {x : Q // x ∉ insert b D} = Nat.card Q := by
                  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
                    Fintype.card_coe, hcard_ins]
                  have hle : D.card + 1 ≤ Fintype.card Q := hcard_ins ▸ Finset.card_le_univ (insert b D)
                  omega
                have hchar : ∀ σ ∈ linExt Q, σ a < σ b → σ b < σ a' →
                    (∀ x ∈ D, σ x = chainRank D x) ∧ σ b = D.card + 1 ∧
                    ∀ z : {x : Q // x ∉ insert b D}, D.card + 1 < σ z.1 := by
                  intro σ hσE h1 h2
                  have hinj := ext_injective (mem_linExt.mp hσE)
                  have hprefD : ∀ x ∈ D, ∀ y ∉ D, σ x < σ y := by
                    intro x hxD y hyD
                    have hxa := σ.monotone (hmax x hxD)
                    rcases hcov y hyD with hay | hby
                    · exact lt_of_le_of_lt hxa (lt_of_le_of_ne (σ.monotone hay)
                        (fun h => hyD (ext_injective (mem_linExt.mp hσE) h ▸ haD)))
                    · exact lt_of_le_of_lt hxa (lt_of_lt_of_le h1 (σ.monotone hby))
                  have hσD := linExt_eq_chainRank_of_prefix hchain hσE hprefD
                  have hb_lt_rest : ∀ z : {x : Q // x ∉ insert b D}, σ b < σ z.1 := by
                    intro z
                    have hzb : z.1 ≠ b := fun h => z.2 (Finset.mem_insert.mpr (Or.inl h))
                    have hzD : z.1 ∉ D := fun h => z.2 (Finset.mem_insert.mpr (Or.inr h))
                    by_cases hza' : z.1 = a'
                    · exact hza' ▸ h2
                    · rcases hcov' z.1 (fun h => (Finset.mem_insert.mp h).elim hza' hzD) with ha'z | hbz
                      · exact lt_of_lt_of_le h2 (σ.monotone ha'z)
                      · exact lt_of_le_of_ne (σ.monotone hbz) (fun h => hzb (hinj h).symm)
                  have hσb : σ b = D.card + 1 := by
                    have hrange := mem_linExt.mp hσE
                    have hb_gt : D.card < σ b := by
                      by_contra hle; push Not at hle
                      have hmem : σ b ∈ D.image (chainRank D) :=
                        (chainRank_image hchain).symm ▸ Finset.mem_Icc.mpr ⟨(ext_mem_Icc hrange b).1, hle⟩
                      rcases Finset.mem_image.mp hmem with ⟨x, hxD, hxrk⟩
                      have hσeq : σ x = σ b := by rw [hσD x hxD, hxrk]
                      exact hbD (hinj hσeq ▸ hxD)
                    by_contra hne
                    have hlt : D.card + 1 < σ b := by omega
                    have hm : D.card + 1 ∈ Set.Icc 1 (Nat.card Q) := by
                      have := (ext_mem_Icc hrange b).2; constructor <;> omega
                    rw [← hrange] at hm
                    rcases hm with ⟨z, hz⟩
                    by_cases hzb : z = b
                    · rw [hzb] at hz; omega
                    · by_cases hzD : z ∈ D
                      · have := hσD z hzD; have := chainRank_le_card (D := D) (x := z); omega
                      · have := hb_lt_rest ⟨z, fun h => (Finset.mem_insert.mp h).elim hzb hzD⟩
                        dsimp only at this; omega
                  exact ⟨hσD, hσb, fun z => hσb ▸ hb_lt_rest z⟩
                refine Finset.card_bij
                  (fun σ _ => ⟨fun z => σ z.1 - (D.card + 1),
                    fun _ _ hle => Nat.sub_le_sub_right (σ.monotone hle) (D.card + 1)⟩)
                  ?_ ?_ ?_
                · intro σ hσ
                  rcases Finset.mem_filter.mp hσ with ⟨hσE, h1, h2⟩
                  obtain ⟨hσD, hσb, hgt⟩ := hchar σ hσE h1 h2
                  have hrange := mem_linExt.mp hσE
                  rw [mem_linExt]
                  ext k; simp only [Set.mem_range, Set.mem_Icc]
                  constructor
                  · rintro ⟨z, rfl⟩
                    have := hgt z; have := (ext_mem_Icc hrange z.1).2
                    change 1 ≤ σ z.1 - (D.card + 1) ∧ σ z.1 - (D.card + 1) ≤ Nat.card {x : Q // x ∉ insert b D}
                    omega
                  · rintro ⟨hk1, hk2⟩
                    have hm : D.card + 1 + k ∈ Set.Icc 1 (Nat.card Q) := by constructor <;> omega
                    rw [← hrange] at hm
                    rcases hm with ⟨x, hx⟩
                    have hxb : x ≠ b := fun h => by rw [h, hσb] at hx; omega
                    have hxD : x ∉ D := fun h => by
                      have := hσD x h; have := chainRank_le_card (D := D) (x := x); omega
                    refine ⟨⟨x, fun h => (Finset.mem_insert.mp h).elim hxb hxD⟩, ?_⟩
                    change σ x - (D.card + 1) = k; omega
                · intro σ₁ h₁ σ₂ h₂ heq
                  rcases Finset.mem_filter.mp h₁ with ⟨h₁E, h1a, h1b⟩
                  rcases Finset.mem_filter.mp h₂ with ⟨h₂E, h2a, h2b⟩
                  obtain ⟨hσ₁D, hσ₁b, hgt₁⟩ := hchar σ₁ h₁E h1a h1b
                  obtain ⟨hσ₂D, hσ₂b, hgt₂⟩ := hchar σ₂ h₂E h2a h2b
                  ext x
                  by_cases hxb : x = b
                  · rw [hxb, hσ₁b, hσ₂b]
                  · by_cases hxD : x ∈ D
                    · rw [hσ₁D x hxD, hσ₂D x hxD]
                    · have hsub : σ₁ x - (D.card + 1) = σ₂ x - (D.card + 1) :=
                        DFunLike.congr_fun heq ⟨x, fun h => (Finset.mem_insert.mp h).elim hxb hxD⟩
                      have g1 := hgt₁ ⟨x, fun h => (Finset.mem_insert.mp h).elim hxb hxD⟩
                      have g2 := hgt₂ ⟨x, fun h => (Finset.mem_insert.mp h).elim hxb hxD⟩
                      dsimp only at g1 g2
                      omega
                · intro τ hτ
                  have hτr := mem_linExt.mp hτ
                  let f : Q → ℕ := fun x =>
                    if hxD : x ∈ D then chainRank D x
                    else if hxb : x = b then D.card + 1
                    else D.card + 1 + τ ⟨x, fun h => (Finset.mem_insert.mp h).elim hxb hxD⟩
                  have hf_mono : Monotone f := by
                    intro x y hxy
                    by_cases hxD : x ∈ D <;> by_cases hyD : y ∈ D
                    · simp only [f, hxD, hyD, ↓reduceDIte]; exact chainRank_mono hyD hxy
                    · simp only [f, hxD, hyD, ↓reduceDIte]
                      have := chainRank_le_card (D := D) (x := x)
                      by_cases hyb : y = b
                      · rw [dif_pos hyb]; omega
                      · rw [dif_neg hyb]
                        have := (ext_mem_Icc hτr ⟨y, fun h => (Finset.mem_insert.mp h).elim hyb hyD⟩).1; omega
                    · exact absurd (hdown x y hyD hxy) hxD
                    · simp only [f, hxD, hyD, ↓reduceDIte]
                      by_cases hxb : x = b <;> by_cases hyb : y = b
                      · simp [hxb, hyb]
                      · simp only [hxb, hyb, ↓reduceDIte]
                        have := (ext_mem_Icc hτr ⟨y, fun h => (Finset.mem_insert.mp h).elim hyb hyD⟩).1; omega
                      · exact absurd (hb_min x (hyb ▸ hxy)) hxb
                      · simp only [hxb, hyb, ↓reduceDIte]
                        exact Nat.add_le_add_left (τ.monotone hxy) (D.card + 1)
                  refine ⟨⟨f, hf_mono⟩, Finset.mem_filter.mpr ⟨mem_linExt.mpr ?_, ?_, ?_⟩, ?_⟩
                  · ext k; simp only [Set.mem_range, Set.mem_Icc]
                    constructor
                    · rintro ⟨x, rfl⟩
                      change 1 ≤ f x ∧ f x ≤ Nat.card Q
                      by_cases hxD : x ∈ D
                      · simp only [f, hxD, ↓reduceDIte]
                        have := chainRank_pos hxD; have := chainRank_le_card (D := D) (x := x); omega
                      · by_cases hxb : x = b
                        · simp only [f, dif_neg hxD, dif_pos hxb]; omega
                        · simp only [f, dif_neg hxD, dif_neg hxb]
                          have := ext_mem_Icc hτr ⟨x, fun h => (Finset.mem_insert.mp h).elim hxb hxD⟩; omega
                    · rintro ⟨hk1, hk2⟩
                      by_cases hkle : k ≤ D.card
                      · have hmem : k ∈ D.image (chainRank D) :=
                          (chainRank_image hchain).symm ▸ Finset.mem_Icc.mpr ⟨hk1, hkle⟩
                        rcases Finset.mem_image.mp hmem with ⟨x, hxD, hxrk⟩
                        refine ⟨x, ?_⟩; change f x = k; simp [f, hxD, hxrk]
                      · by_cases hk : k = D.card + 1
                        · refine ⟨b, ?_⟩; change f b = k; simp [f, hbD, hk]
                        · have hm : k - (D.card + 1) ∈ Set.Icc 1 (Nat.card {x : Q // x ∉ insert b D}) := by
                            constructor <;> omega
                          rw [← hτr] at hm
                          rcases hm with ⟨z, hz⟩
                          have hzb : z.1 ≠ b := fun h => z.2 (Finset.mem_insert.mpr (Or.inl h))
                          have hzD : z.1 ∉ D := fun h => z.2 (Finset.mem_insert.mpr (Or.inr h))
                          refine ⟨z.1, ?_⟩; change f z.1 = k; simp only [f, hzD, hzb, ↓reduceDIte]; rw [hz]; omega
                  · change f a < f b
                    simp only [f, haD, hbD, ↓reduceDIte]
                    have := chainRank_le_card (D := D) (x := a); omega
                  · change f b < f a'
                    simp only [f, hbD, ha'D, ha'b, ↓reduceDIte]
                    have := (ext_mem_Icc hτr ⟨a', fun h => (Finset.mem_insert.mp h).elim ha'b ha'D⟩).1; omega
                  · ext z
                    have hzb : z.1 ≠ b := fun h => z.2 (Finset.mem_insert.mpr (Or.inl h))
                    have hzD : z.1 ∉ D := fun h => z.2 (Finset.mem_insert.mpr (Or.inr h))
                    change f z.1 - (D.card + 1) = τ z
                    simp [f, hzD, hzb]
              -- Now check if (a', b) is balanced!
              have hsum' := cnt_add_comm ha'b
              have hlo_a' : (linExt Q).card ≤ 3 * cnt a' b := by omega
              by_cases hhi_a' : 3 * cnt a' b ≤ 2 * (linExt Q).card
              · exact ⟨a', b, hlo_a', hhi_a'⟩
              · -- Otherwise 2 * |E| < 3 * cnt a' b: recurse with insert a' D!
                have hr' : Fintype.card Q - (insert a' D).card < r := by
                  rw [← hr, Finset.card_insert_of_notMem ha'D]
                  have hle : D.card < Fintype.card Q :=
                    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                      ⟨Finset.subset_univ _, fun h => ha'D (h ▸ Finset.mem_univ a')⟩)
                  omega
                exact ihr _ hr' (insert a' D) a' rfl
                  (fun h => (Finset.mem_insert.mp h).elim ha'b.symm hbD)
                  (Finset.mem_insert_self a' D)
                  (fun x y hy hxy => by
                    rcases Finset.mem_insert.mp hy with hy' | hyD
                    · rw [hy'] at hxy
                      by_cases hxD : x ∈ D
                      · exact Finset.mem_insert_of_mem hxD
                      · have := ha'_min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxD⟩) hxy
                        exact this ▸ Finset.mem_insert_self a' D
                    · exact Finset.mem_insert_of_mem (hdown x y hyD hxy))
                  (fun x hx y hy => by
                    rcases Finset.mem_insert.mp hx with rfl | hxD <;>
                    rcases Finset.mem_insert.mp hy with rfl | hyD
                    · exact Or.inl le_rfl
                    · exact Or.inr (le_trans (hmax y hyD) ha_le_a')
                    · exact Or.inl (le_trans (hmax x hxD) ha_le_a')
                    · exact hchain x hxD y hyD)
                  (fun x hx => by
                    rcases Finset.mem_insert.mp hx with rfl | hxD
                    · exact le_rfl
                    · exact le_trans (hmax x hxD) ha_le_a')
                  hcov' (by omega)
        -- Launch hclimb at D = {a₀}, a = a₀
        refine hclimb (Fintype.card Q - ({a₀} : Finset Q).card) {a₀} a₀ rfl
          (Finset.mem_singleton.not.mpr hab_ne.symm)
          (Finset.mem_singleton_self a₀)
          (fun x y hy hxy => Finset.mem_singleton.mpr (ha₀_min x (Finset.mem_singleton.mp hy ▸ hxy)))
          (fun x hx y hy => by rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]; exact Or.inl le_rfl)
          (fun x hx => by rw [Finset.mem_singleton.mp hx])
          (fun x hx => by
            obtain ⟨m, _, hmx, hm_min⟩ := exists_minimal_le Finset.univ (Finset.mem_univ x)
            by_cases hma : m = a₀
            · exact Or.inl (hma ▸ hmx)
            · by_cases hmb : m = b
              · exact Or.inr (hmb ▸ hmx)
              · exfalso
                rcases hwidth m a₀ b with h1 | h2 | h3 | h4 | h5 | h6
                · exact hma (ha₀_min m h1)
                · exact Ne.symm hma (hm_min a₀ (Finset.mem_univ _) h2)
                · exact hmb (hb_min m h3)
                · exact Ne.symm hmb (hm_min b (Finset.mem_univ _) h4)
                · exact hab_ne (hb_min a₀ h5)
                · exact hab_ne.symm (ha₀_min b h6))
          hab_hi

end OMA.P_Conjecture_1_3_to_2_3_R2_H2_R1_H1

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R2_H2_R1.H1 := by
  intro P _ _ hnot_total _ _ hwidth total_ext htotal_ext_def
  have : Fintype P := Fintype.ofFinite P
  obtain ⟨x, y, hlo, hhi⟩ := OMA.P_Conjecture_1_3_to_2_3_R2_H2_R1_H1.width_le_two_balanced
    (Fintype.card P) P rfl hnot_total hwidth
  refine ⟨x, y, ?_⟩
  have hEeq : total_ext = {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} :=
    Set.ext htotal_ext_def
  rw [hEeq]
  have hEcard : ({ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)}).ncard =
      (OMA.P_Conjecture_1_3_to_2_3_R2_H2_R1_H1.linExt P).card :=
    Set.ncard_eq_toFinset_card _ OMA.P_Conjecture_1_3_to_2_3_R2_H2_R1_H1.ext_finite
  have hAcard : ({σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y}).ncard =
      OMA.P_Conjecture_1_3_to_2_3_R2_H2_R1_H1.cnt x y := by
    have hsub : {σ ∈ {ξ : P →o ℕ | Set.range ξ = Set.Icc 1 (Nat.card P)} | σ x < σ y} =
        (((OMA.P_Conjecture_1_3_to_2_3_R2_H2_R1_H1.linExt P).filter fun σ => σ x < σ y) : Set (P →o ℕ)) := by
      ext σ; simp [OMA.P_Conjecture_1_3_to_2_3_R2_H2_R1_H1.linExt]
    rw [hsub, Set.ncard_coe_finset]; rfl
  rw [hEcard, hAcard]
  have hEpos : (0 : ℚ) < ((OMA.P_Conjecture_1_3_to_2_3_R2_H2_R1_H1.linExt P).card : ℚ) := by
    exact_mod_cast OMA.P_Conjecture_1_3_to_2_3_R2_H2_R1_H1.linExt_card_pos P
  constructor
  · rw [le_div_iff₀ hEpos]
    have : ((OMA.P_Conjecture_1_3_to_2_3_R2_H2_R1_H1.linExt P).card : ℚ) ≤
        3 * (OMA.P_Conjecture_1_3_to_2_3_R2_H2_R1_H1.cnt x y : ℚ) := by exact_mod_cast hlo
    linarith
  · rw [div_le_iff₀ hEpos]
    have : 3 * (OMA.P_Conjecture_1_3_to_2_3_R2_H2_R1_H1.cnt x y : ℚ) ≤
        2 * ((OMA.P_Conjecture_1_3_to_2_3_R2_H2_R1_H1.linExt P).card : ℚ) := by exact_mod_cast hhi
    linarith
