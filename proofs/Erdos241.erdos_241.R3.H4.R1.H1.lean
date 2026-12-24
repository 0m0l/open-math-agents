-- Credit: @longvvy
import OMAReductions.R_Erdos241_erdos_241_R3_H4_R1
import Mathlib

/-!
# Proof of `Erdos241.erdos_241.R3.H4.R1.H1`

Establishes the 3-stratum 4-tuple representation bounds for any `B_3` set `B : Finset ℕ`:
1. `f_B(0) = 2 * |B|^2 - |B|` (diagonal + two-fold off-diagonal pairs since `B` is `B_2`).
2. For `t ≠ 0`, `f_B(t) ≤ 4 * |B| - 4` if `t ∈ B - B` (all solutions share an element across
   sides by `B_3` cancellation), and `f_B(t) ≤ 2 * |B| - 2` if `t ∉ B - B` (via fiber counting
   over left/right projections and summing `a + b - c - d = t` over the solution set).
-/

namespace OMA.P_Erdos241_erdos_241_R3_H4_R1_H1

open Finset

private abbrev Quad := ℕ × ℕ × ℕ × ℕ

private def isB3 (B : Finset ℕ) : Prop :=
  ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℕ,
    a₁ ∈ B → b₁ ∈ B → c₁ ∈ B → a₂ ∈ B → b₂ ∈ B → c₂ ∈ B →
    a₁ ≤ b₁ → b₁ ≤ c₁ → a₂ ≤ b₂ → b₂ ≤ c₂ →
    a₁ + b₁ + c₁ = a₂ + b₂ + c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂

private def quadFilter (B : Finset ℕ) (t : ℤ) : Finset Quad :=
  (B ×ˢ B ×ˢ B ×ˢ B).filter (fun q => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)

def diffSet (B : Finset ℕ) : Finset ℤ :=
  (B.image Nat.cast ×ˢ B.image Nat.cast).image (fun p => p.1 - p.2)

private lemma mem_diffSet {B : Finset ℕ} {t : ℤ} :
    t ∈ diffSet B ↔ ∃ y ∈ B, ∃ w ∈ B, (y : ℤ) - w = t := by
  simp only [diffSet, mem_image, mem_product]
  constructor
  · rintro ⟨⟨y', w'⟩, ⟨⟨y, hy, rfl⟩, ⟨w, hw, rfl⟩⟩, rfl⟩
    exact ⟨y, hy, w, hw, rfl⟩
  · rintro ⟨y, hy, w, hw, rfl⟩
    exact ⟨(y, w), ⟨⟨y, hy, rfl⟩, ⟨w, hw, rfl⟩⟩, rfl⟩

private lemma sort3 (a b c : ℕ) :
    ∃ x y z : ℕ, x ≤ y ∧ y ≤ z ∧ ({a, b, c} : Multiset ℕ) = {x, y, z} ∧ a + b + c = x + y + z := by
  have hms : ∀ x y z : ℕ,
      (∀ n : ℕ, ({a, b, c} : Multiset ℕ).count n = ({x, y, z} : Multiset ℕ).count n) →
      ({a, b, c} : Multiset ℕ) = {x, y, z} := fun x y z h => Multiset.ext.mpr h
  by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c <;> by_cases hac : a ≤ c
  · exact ⟨a, b, c, hab, hbc, rfl, rfl⟩
  · omega
  · refine ⟨a, c, b, hac, by omega, hms a c b fun n => ?_, by omega⟩
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
  · refine ⟨c, a, b, by omega, hab, hms c a b fun n => ?_, by omega⟩
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
  · refine ⟨b, a, c, by omega, hac, hms b a c fun n => ?_, by omega⟩
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
  · refine ⟨b, c, a, hbc, by omega, hms b c a fun n => ?_, by omega⟩
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega
  · omega
  · refine ⟨c, b, a, by omega, by omega, hms c b a fun n => ?_, by omega⟩
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega

private lemma b3_multiset {B : Finset ℕ} (hB3 : isB3 B)
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (ha₁ : a₁ ∈ B) (hb₁ : b₁ ∈ B) (hc₁ : c₁ ∈ B)
    (ha₂ : a₂ ∈ B) (hb₂ : b₂ ∈ B) (hc₂ : c₂ ∈ B)
    (hsum : a₁ + b₁ + c₁ = a₂ + b₂ + c₂) :
    ({a₁, b₁, c₁} : Multiset ℕ) = {a₂, b₂, c₂} := by
  obtain ⟨x₁, y₁, z₁, hxy₁, hyz₁, hm₁, hs₁⟩ := sort3 a₁ b₁ c₁
  obtain ⟨x₂, y₂, z₂, hxy₂, hyz₂, hm₂, hs₂⟩ := sort3 a₂ b₂ c₂
  have mem1 : ∀ u ∈ ({x₁, y₁, z₁} : Multiset ℕ), u ∈ B := by
    rw [← hm₁]
    intro u hu
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have mem2 : ∀ u ∈ ({x₂, y₂, z₂} : Multiset ℕ), u ∈ B := by
    rw [← hm₂]
    intro u hu
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  obtain ⟨rfl, rfl, rfl⟩ := hB3 x₁ y₁ z₁ x₂ y₂ z₂
    (mem1 x₁ (by simp)) (mem1 y₁ (by simp)) (mem1 z₁ (by simp))
    (mem2 x₂ (by simp)) (mem2 y₂ (by simp)) (mem2 z₂ (by simp))
    hxy₁ hyz₁ hxy₂ hyz₂ (by omega)
  exact hm₁.trans hm₂.symm

private lemma multiset2_eq_iff {a b c d : ℕ}
    (h : ({a, b} : Multiset ℕ) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hc : ∀ n : ℕ, ({a, b} : Multiset ℕ).count n = ({c, d} : Multiset ℕ).count n :=
    fun n => congrArg (fun m : Multiset ℕ => m.count n) h
  have ha := hc a
  have hb := hc b
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at ha hb
  split_ifs at ha hb <;> omega

private lemma multiset3_cancel_last {a b c d x : ℕ}
    (h : ({a, b, x} : Multiset ℕ) = {c, d, x}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  apply multiset2_eq_iff
  refine Multiset.ext.mpr fun n => ?_
  have hn := congrArg (fun m : Multiset ℕ => m.count n) h
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hn ⊢
  split_ifs at hn ⊢ <;> omega

private lemma multiset3_cancel_eq_first {a b c d x : ℕ}
    (h : ({x, a, b} : Multiset ℕ) = {x, c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  apply multiset2_eq_iff
  refine Multiset.ext.mpr fun n => ?_
  have hn := congrArg (fun m : Multiset ℕ => m.count n) h
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hn ⊢
  split_ifs at hn ⊢ <;> omega

private lemma multiset3_cancel_neq {a b c d x y : ℕ}
    (hxy : x ≠ y) (h : ({a, b, y} : Multiset ℕ) = {c, d, x}) :
    (a = x ∧ ((b = c ∧ y = d) ∨ (b = d ∧ y = c))) ∨
    (b = x ∧ ((a = c ∧ y = d) ∨ (a = d ∧ y = c))) := by
  have hx : x ∈ ({a, b, y} : Multiset ℕ) := by rw [h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with hxa | hxb | hxy'
  · left
    refine ⟨hxa.symm, multiset2_eq_iff (Multiset.ext.mpr fun n => ?_)⟩
    have hn := congrArg (fun m : Multiset ℕ => m.count n) h
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hn ⊢
    split_ifs at hn ⊢ <;> omega
  · right
    refine ⟨hxb.symm, multiset2_eq_iff (Multiset.ext.mpr fun n => ?_)⟩
    have hn := congrArg (fun m : Multiset ℕ => m.count n) h
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hn ⊢
    split_ifs at hn ⊢ <;> omega
  · exact absurd hxy' hxy

lemma card_quadFilter_zero {B : Finset ℕ} (hB3 : isB3 B) :
    (quadFilter B 0).card = 2 * B.card ^ 2 - B.card := by
  let S₁ : Finset Quad := (B ×ˢ B).image (fun p => (p.1, p.2, p.1, p.2))
  let S₂ : Finset Quad := (B ×ˢ B).image (fun p => (p.1, p.2, p.2, p.1))
  have hS₁ : S₁.card = B.card ^ 2 := by
    rw [card_image_of_injective _ (by rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [Prod.mk.injEq] at h; cases h.1; cases h.2.1; rfl),
        card_product, sq]
  have hS₂ : S₂.card = B.card ^ 2 := by
    rw [card_image_of_injective _ (by rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [Prod.mk.injEq] at h; cases h.1; cases h.2.1; rfl),
        card_product, sq]
  have hinter : S₁ ∩ S₂ = B.image (fun x => (x, x, x, x)) := by
    ext ⟨a, b, c, d⟩
    simp only [S₁, S₂, mem_inter, mem_image, mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨a₁, b₁⟩, ⟨ha₁, hb₁⟩, h₁⟩, ⟨⟨a₂, b₂⟩, ⟨_, _⟩, h₂⟩⟩
      rcases h₁ with ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨_, h₂₂, h₂₃, _⟩ := h₂
      have heq12 : (a₁, b₁).1 = (a₁, b₁).2 := (h₂₂.symm.trans h₂₃).symm
      refine ⟨_, ha₁, rfl, heq12, rfl, heq12⟩
    · rintro ⟨x, hx, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨(x, x), ⟨hx, hx⟩, rfl, rfl, rfl, rfl⟩, ⟨(x, x), ⟨hx, hx⟩, rfl, rfl, rfl, rfl⟩⟩
  have hcard_inter : (S₁ ∩ S₂).card = B.card := by
    rw [hinter, card_image_of_injective _ (by intro x y h; simp only [Prod.mk.injEq] at h; exact h.1)]
  have heq : quadFilter B 0 = S₁ ∪ S₂ := by
    ext ⟨a, b, c, d⟩
    simp only [quadFilter, S₁, S₂, mem_filter, mem_union, mem_image, mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb, hc, hd⟩, hzero⟩
      have hsum : a + b + a = c + d + a := by omega
      rcases multiset3_cancel_last (b3_multiset hB3 ha hb ha hc hd ha hsum) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨(a, b), ⟨ha, hb⟩, rfl, rfl, rfl, rfl⟩
      · right; exact ⟨(a, b), ⟨ha, hb⟩, rfl, rfl, rfl, rfl⟩
    · rintro (⟨⟨x, y⟩, ⟨hx, hy⟩, rfl, rfl, rfl, rfl⟩ | ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl, rfl, rfl, rfl⟩)
      · exact ⟨⟨hx, hy, hx, hy⟩, by omega⟩
      · exact ⟨⟨hx, hy, hy, hx⟩, by omega⟩
  have hsum_card := card_union_add_card_inter S₁ S₂
  rw [← heq, hS₁, hS₂, hcard_inter] at hsum_card
  omega

lemma card_quadFilter_mem_diffSet {B : Finset ℕ} (hB3 : isB3 B)
    {t : ℤ} (ht0 : t ≠ 0) (ht : t ∈ diffSet B) :
    (quadFilter B t).card ≤ 4 * B.card - 4 := by
  obtain ⟨y₀, hy₀, w₀, hw₀, hywt⟩ := mem_diffSet.mp ht
  have hyw : y₀ ≠ w₀ := by intro h; subst h; exact ht0 (by omega)
  have hcard2 : 2 ≤ B.card := one_lt_card.mpr ⟨y₀, hy₀, w₀, hw₀, hyw⟩
  let U₁ : Finset Quad := B.image (fun x => (y₀, x, x, w₀))
  let U₂ : Finset Quad := (B.erase w₀).image (fun x => (y₀, x, w₀, x))
  let U₃ : Finset Quad := (B.erase y₀).image (fun x => (x, y₀, x, w₀))
  let U₄ : Finset Quad := ((B.erase y₀).erase w₀).image (fun x => (x, y₀, w₀, x))
  have hsub : quadFilter B t ⊆ U₁ ∪ U₂ ∪ U₃ ∪ U₄ := by
    intro ⟨a, b, c, d⟩ hq
    simp only [quadFilter, mem_filter, mem_product] at hq
    obtain ⟨⟨ha, hb, hc, hd⟩, heq⟩ := hq
    have hsum : a + b + w₀ = c + d + y₀ := by omega
    rcases multiset3_cancel_neq hyw (b3_multiset hB3 ha hb hw₀ hc hd hy₀ hsum) with
      ⟨hay, (⟨hbc, hwd⟩ | ⟨hbd, hwc⟩)⟩ | ⟨hby, (⟨hac, hwd⟩ | ⟨had, hwc⟩)⟩
    · subst a; subst c; subst d
      simp only [mem_union, U₁, mem_image]
      left; left; left; exact ⟨b, hb, rfl⟩
    · subst a; subst d; subst c
      by_cases hbw : b = w₀
      · subst b
        simp only [mem_union, U₁, mem_image]
        left; left; left; exact ⟨w₀, hw₀, rfl⟩
      · simp only [mem_union, U₂, mem_image, mem_erase]
        left; left; right; exact ⟨b, ⟨hbw, hb⟩, rfl⟩
    · subst b; subst c; subst d
      by_cases hay : a = y₀
      · subst a
        simp only [mem_union, U₁, mem_image]
        left; left; left; exact ⟨y₀, hy₀, rfl⟩
      · simp only [mem_union, U₃, mem_image, mem_erase]
        left; right; exact ⟨a, ⟨hay, ha⟩, rfl⟩
    · subst b; subst d; subst c
      by_cases hay : a = y₀
      · subst a
        simp only [mem_union, U₂, mem_image, mem_erase]
        left; left; right; exact ⟨y₀, ⟨hyw, hy₀⟩, rfl⟩
      · by_cases haw : a = w₀
        · subst a
          simp only [mem_union, U₃, mem_image, mem_erase]
          left; right; exact ⟨w₀, ⟨hyw.symm, hw₀⟩, rfl⟩
        · simp only [mem_union, U₄, mem_image, mem_erase]
          right; exact ⟨a, ⟨haw, hay, ha⟩, rfl⟩
  have hU₁ : U₁.card ≤ B.card := card_image_le
  have hU₂ : U₂.card ≤ B.card - 1 := card_image_le.trans (by rw [card_erase_of_mem hw₀])
  have hU₃ : U₃.card ≤ B.card - 1 := card_image_le.trans (by rw [card_erase_of_mem hy₀])
  have hU₄ : U₄.card ≤ B.card - 2 := by
    refine card_image_le.trans ?_
    rw [card_erase_of_mem (mem_erase.mpr ⟨hyw.symm, hw₀⟩), card_erase_of_mem hy₀]
    omega
  calc
    (quadFilter B t).card ≤ (U₁ ∪ U₂ ∪ U₃ ∪ U₄).card := card_le_card hsub
    _ ≤ (U₁ ∪ U₂ ∪ U₃).card + U₄.card := card_union_le _ _
    _ ≤ (U₁ ∪ U₂).card + U₃.card + U₄.card := by gcongr; exact card_union_le _ _
    _ ≤ U₁.card + U₂.card + U₃.card + U₄.card := by gcongr; exact card_union_le _ _
    _ ≤ B.card + (B.card - 1) + (B.card - 1) + (B.card - 2) := by omega
    _ = 4 * B.card - 4 := by omega

private lemma fiber_left_eq {B : Finset ℕ} (hB3 : isB3 B) {t : ℤ} (ht : t ∉ diffSet B)
    {x : ℕ} (hx : x ∈ (quadFilter B t).image (fun q => q.1)) :
    let T := quadFilter B t
    let T_diagR := T.filter (fun q => q.2.2.1 = q.2.2.2)
    let Fx := T.filter (fun q => q.1 = x)
    let DRx := T_diagR.filter (fun q => q.1 = x)
    Fx.card + DRx.card = 2 ∧
      (∑ q ∈ Fx, (q.1 : ℤ)) + (∑ q ∈ DRx, (q.1 : ℤ)) = 2 * (x : ℤ) := by
  intro T T_diagR Fx DRx
  obtain ⟨⟨a₀, b₀, c₀, d₀⟩, hq₀, ha₀⟩ := mem_image.mp hx
  dsimp only at ha₀
  subst a₀
  have hq₀' := hq₀
  simp only [quadFilter, mem_filter, mem_product] at hq₀'
  obtain ⟨⟨hxB, hb₀, hc₀, hd₀⟩, heq₀⟩ := hq₀'
  have hnot : ∀ {b c d : ℕ}, b ∈ B → c ∈ B → d ∈ B → (x : ℤ) + b - c - d = t →
      b ≠ c ∧ b ≠ d := by
    intro b c d hb hc hd heq
    refine ⟨?_, ?_⟩
    · intro hbc; subst hbc
      exact ht (mem_diffSet.mpr ⟨x, hxB, d, hd, by omega⟩)
    · intro hbd; subst hbd
      exact ht (mem_diffSet.mpr ⟨x, hxB, c, hc, by omega⟩)
  have hFx : Fx = {(x, b₀, c₀, d₀), (x, b₀, d₀, c₀)} := by
    ext ⟨a, b, c, d⟩
    simp only [Fx, T, quadFilter, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, hb, hc, hd⟩, heq⟩, rfl⟩
      have hsum : b + c₀ + d₀ = b₀ + c + d := by omega
      have hms := b3_multiset hB3 hb hc₀ hd₀ hb₀ hc hd hsum
      have hb_eq : b = b₀ := by
        have hmem : b ∈ ({b₀, c, d} : Multiset ℕ) := by rw [← hms]; simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
        have hnot1 := hnot hb hc hd heq
        rcases hmem with rfl | rfl | rfl
        · rfl
        · exact absurd rfl hnot1.1
        · exact absurd rfl hnot1.2
      subst hb_eq
      rcases multiset3_cancel_eq_first hms with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl, rfl, rfl⟩
      · right; exact ⟨rfl, rfl, rfl, rfl⟩
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
      · exact ⟨⟨⟨hxB, hb₀, hc₀, hd₀⟩, heq₀⟩, rfl⟩
      · exact ⟨⟨⟨hxB, hb₀, hd₀, hc₀⟩, by omega⟩, rfl⟩
  by_cases hcd : c₀ = d₀
  · subst hcd
    have hFx1 : Fx = {(x, b₀, c₀, c₀)} := by rw [hFx]; simp
    have hDRx1 : DRx = {(x, b₀, c₀, c₀)} := by
      ext q
      simp only [DRx, T_diagR, mem_filter, mem_singleton]
      constructor
      · intro hq
        have hmem : q ∈ Fx := mem_filter.mpr ⟨hq.1.1, hq.2⟩
        rwa [hFx1, mem_singleton] at hmem
      · rintro rfl
        have hmem : (x, b₀, c₀, c₀) ∈ Fx := by rw [hFx1]; simp
        exact ⟨⟨(mem_filter.mp hmem).1, rfl⟩, rfl⟩
    rw [hFx1, hDRx1]
    simp only [card_singleton, sum_singleton]
    exact ⟨trivial, by ring⟩
  · have hne : (x, b₀, c₀, d₀) ≠ (x, b₀, d₀, c₀) := by intro h; cases h; exact hcd rfl
    have hDRx0 : DRx = ∅ := by
      ext q
      simp only [DRx, T_diagR, mem_filter, notMem_empty, iff_false]
      rintro ⟨⟨hq, heq⟩, hqx⟩
      have hmem : q ∈ Fx := mem_filter.mpr ⟨hq, hqx⟩
      rw [hFx] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hcd (by simpa using heq)
      · exact hcd (by simpa using heq.symm)
    rw [hFx, hDRx0, card_pair hne, card_empty]
    simp only [sum_pair hne, sum_empty]
    exact ⟨trivial, by ring⟩

private lemma fiber_right_eq {B : Finset ℕ} (hB3 : isB3 B) {t : ℤ} (ht : t ∉ diffSet B)
    {z : ℕ} (hz : z ∈ (quadFilter B t).image (fun q => q.2.2.1)) :
    let T := quadFilter B t
    let T_diagL := T.filter (fun q => q.1 = q.2.1)
    let Fz := T.filter (fun q => q.2.2.1 = z)
    let DLz := T_diagL.filter (fun q => q.2.2.1 = z)
    Fz.card + DLz.card = 2 ∧
      (∑ q ∈ Fz, (q.2.2.1 : ℤ)) + (∑ q ∈ DLz, (q.2.2.1 : ℤ)) = 2 * (z : ℤ) := by
  intro T T_diagL Fz DLz
  obtain ⟨⟨a₀, b₀, c₀, d₀⟩, hq₀, hc₀⟩ := mem_image.mp hz
  dsimp only at hc₀
  subst c₀
  have hq₀' := hq₀
  simp only [quadFilter, mem_filter, mem_product] at hq₀'
  obtain ⟨⟨ha₀, hb₀, hzB, hd₀⟩, heq₀⟩ := hq₀'
  have hnot : ∀ {a b d : ℕ}, a ∈ B → b ∈ B → d ∈ B → (a : ℤ) + b - z - d = t →
      d ≠ a ∧ d ≠ b := by
    intro a b d ha hb hd heq
    refine ⟨?_, ?_⟩
    · intro hda; subst hda
      exact ht (mem_diffSet.mpr ⟨b, hb, z, hzB, by omega⟩)
    · intro hdb; subst hdb
      exact ht (mem_diffSet.mpr ⟨a, ha, z, hzB, by omega⟩)
  have hFz : Fz = {(a₀, b₀, z, d₀), (b₀, a₀, z, d₀)} := by
    ext ⟨a, b, c, d⟩
    simp only [Fz, T, quadFilter, mem_filter, mem_product, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha, hb, hc, hd⟩, heq⟩, rfl⟩
      have hsum : a₀ + b₀ + d = a + b + d₀ := by omega
      have hms := b3_multiset hB3 ha₀ hb₀ hd ha hb hd₀ hsum
      have hd_eq : d = d₀ := by
        have hmem : d ∈ ({a, b, d₀} : Multiset ℕ) := by rw [← hms]; simp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
        have hnot1 := hnot ha hb hd heq
        rcases hmem with rfl | rfl | rfl
        · exact absurd rfl hnot1.1
        · exact absurd rfl hnot1.2
        · rfl
      subst hd_eq
      rcases multiset3_cancel_last hms with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl, rfl, rfl⟩
      · right; exact ⟨rfl, rfl, rfl, rfl⟩
    · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
      · exact ⟨⟨⟨ha₀, hb₀, hzB, hd₀⟩, heq₀⟩, rfl⟩
      · exact ⟨⟨⟨hb₀, ha₀, hzB, hd₀⟩, by omega⟩, rfl⟩
  by_cases hab : a₀ = b₀
  · subst hab
    have hFz1 : Fz = {(a₀, a₀, z, d₀)} := by rw [hFz]; simp
    have hDLz1 : DLz = {(a₀, a₀, z, d₀)} := by
      ext q
      simp only [DLz, T_diagL, mem_filter, mem_singleton]
      constructor
      · intro hq
        have hmem : q ∈ Fz := mem_filter.mpr ⟨hq.1.1, hq.2⟩
        rwa [hFz1, mem_singleton] at hmem
      · rintro rfl
        have hmem : (a₀, a₀, z, d₀) ∈ Fz := by rw [hFz1]; simp
        exact ⟨⟨(mem_filter.mp hmem).1, rfl⟩, rfl⟩
    rw [hFz1, hDLz1]
    simp only [card_singleton, sum_singleton]
    exact ⟨trivial, by ring⟩
  · have hne : (a₀, b₀, z, d₀) ≠ (b₀, a₀, z, d₀) := by intro h; cases h; exact hab rfl
    have hDLz0 : DLz = ∅ := by
      ext q
      simp only [DLz, T_diagL, mem_filter, notMem_empty, iff_false]
      rintro ⟨⟨hq, heq⟩, hqz⟩
      have hmem : q ∈ Fz := mem_filter.mpr ⟨hq, hqz⟩
      rw [hFz] at hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact hab (by simpa using heq)
      · exact hab (by simpa using heq.symm)
    rw [hFz, hDLz0, card_pair hne, card_empty]
    simp only [sum_pair hne, sum_empty]
    exact ⟨trivial, by ring⟩

lemma card_quadFilter_not_mem_diffSet {B : Finset ℕ} (hB3 : isB3 B)
    {t : ℤ} (ht0 : t ≠ 0) (ht : t ∉ diffSet B) :
    (quadFilter B t).card ≤ 2 * B.card - 2 := by
  let T := quadFilter B t
  by_cases hne : T = ∅
  · change T.card ≤ _
    rw [hne, card_empty]
    exact Nat.zero_le _
  obtain ⟨q₀, hq₀⟩ := nonempty_iff_ne_empty.mpr hne
  have hB2 : 2 ≤ B.card := by
    have hq₀' := hq₀
    simp only [T, quadFilter, mem_filter, mem_product] at hq₀'
    obtain ⟨⟨hq1, hq2, hq3, hq4⟩, heq⟩ := hq₀'
    have h13 : q₀.1 ≠ q₀.2.2.1 := by
      intro h
      exact ht (mem_diffSet.mpr ⟨q₀.2.1, hq2, q₀.2.2.2, hq4, by omega⟩)
    exact one_lt_card.mpr ⟨q₀.1, hq1, q₀.2.2.1, hq3, h13⟩
  by_contra! hgt
  have hge : 2 * B.card - 1 ≤ T.card := by
    change 2 * B.card - 2 < T.card at hgt
    omega
  let L := T.image (fun q => q.1)
  let R := T.image (fun q => q.2.2.1)
  let T_diagL := T.filter (fun q => q.1 = q.2.1)
  let T_diagR := T.filter (fun q => q.2.2.1 = q.2.2.2)
  have hLsub : L ⊆ B := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    simp only [T, quadFilter, mem_filter, mem_product] at hq
    exact hq.1.1
  have hRsub : R ⊆ B := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
    simp only [T, quadFilter, mem_filter, mem_product] at hq
    exact hq.1.2.2.1
  have hcardL : T.card + T_diagR.card = 2 * L.card := by
    rw [card_eq_sum_card_fiberwise (f := fun q => q.1) (t := L) (fun q hq => mem_image_of_mem _ hq),
        card_eq_sum_card_fiberwise (f := fun q => q.1) (t := L)
          (fun q hq => mem_image_of_mem _ (mem_filter.mp hq).1)]
    rw [← sum_add_distrib]
    calc
      ∑ x ∈ L, ((T.filter (fun q => q.1 = x)).card + (T_diagR.filter (fun q => q.1 = x)).card)
          = ∑ _x ∈ L, 2 := sum_congr rfl fun x hx => (fiber_left_eq hB3 ht hx).1
      _ = 2 * L.card := by simp [mul_comm]
  have hcardR : T.card + T_diagL.card = 2 * R.card := by
    rw [card_eq_sum_card_fiberwise (f := fun q => q.2.2.1) (t := R) (fun q hq => mem_image_of_mem _ hq),
        card_eq_sum_card_fiberwise (f := fun q => q.2.2.1) (t := R)
          (fun q hq => mem_image_of_mem _ (mem_filter.mp hq).1)]
    rw [← sum_add_distrib]
    calc
      ∑ z ∈ R, ((T.filter (fun q => q.2.2.1 = z)).card +
            (T_diagL.filter (fun q => q.2.2.1 = z)).card)
          = ∑ _z ∈ R, 2 := sum_congr rfl fun z hz => (fiber_right_eq hB3 ht hz).1
      _ = 2 * R.card := by simp [mul_comm]
  have hLcard : L.card = B.card := by
    have := card_le_card hLsub
    omega
  have hRcard : R.card = B.card := by
    have := card_le_card hRsub
    omega
  have hLeq : L = B := eq_of_subset_of_card_le hLsub hLcard.ge
  have hReq : R = B := eq_of_subset_of_card_le hRsub hRcard.ge
  have hsumL : (∑ q ∈ T, (q.1 : ℤ)) + (∑ q ∈ T_diagR, (q.1 : ℤ)) = 2 * ∑ x ∈ B, (x : ℤ) := by
    rw [← sum_fiberwise_of_maps_to (s := T) (t := L) (g := fun q => q.1)
          (fun q hq => mem_image_of_mem _ hq) (fun q => (q.1 : ℤ)),
        ← sum_fiberwise_of_maps_to (s := T_diagR) (t := L) (g := fun q => q.1)
          (fun q hq => mem_image_of_mem _ (mem_filter.mp hq).1) (fun q => (q.1 : ℤ)),
        ← sum_add_distrib]
    calc
      ∑ x ∈ L, ((∑ q ∈ T.filter (fun q => q.1 = x), (q.1 : ℤ)) +
            ∑ q ∈ T_diagR.filter (fun q => q.1 = x), (q.1 : ℤ))
          = ∑ x ∈ L, 2 * (x : ℤ) := sum_congr rfl fun x hx => (fiber_left_eq hB3 ht hx).2
      _ = 2 * ∑ x ∈ B, (x : ℤ) := by rw [hLeq, mul_sum]
  have hsumR : (∑ q ∈ T, (q.2.2.1 : ℤ)) + (∑ q ∈ T_diagL, (q.2.2.1 : ℤ)) = 2 * ∑ z ∈ B, (z : ℤ) := by
    rw [← sum_fiberwise_of_maps_to (s := T) (t := R) (g := fun q => q.2.2.1)
          (fun q hq => mem_image_of_mem _ hq) (fun q => (q.2.2.1 : ℤ)),
        ← sum_fiberwise_of_maps_to (s := T_diagL) (t := R) (g := fun q => q.2.2.1)
          (fun q hq => mem_image_of_mem _ (mem_filter.mp hq).1) (fun q => (q.2.2.1 : ℤ)),
        ← sum_add_distrib]
    calc
      ∑ z ∈ R, ((∑ q ∈ T.filter (fun q => q.2.2.1 = z), (q.2.2.1 : ℤ)) +
            ∑ q ∈ T_diagL.filter (fun q => q.2.2.1 = z), (q.2.2.1 : ℤ))
          = ∑ z ∈ R, 2 * (z : ℤ) := sum_congr rfl fun z hz => (fiber_right_eq hB3 ht hz).2
      _ = 2 * ∑ z ∈ B, (z : ℤ) := by rw [hReq, mul_sum]
  have hswapL : ∑ q ∈ T, (q.2.1 : ℤ) = ∑ q ∈ T, (q.1 : ℤ) := by
    refine sum_bij (fun q _ => (q.2.1, q.1, q.2.2.1, q.2.2.2)) ?_ ?_ ?_ ?_
    · intro ⟨a, b, c, d⟩ hq
      simp only [T, quadFilter, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2.1, hq.1.2.2.2⟩, by omega⟩
    · rintro ⟨a₁, b₁, c₁, d₁⟩ _ ⟨a₂, b₂, c₂, d₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
    · intro ⟨a, b, c, d⟩ hq
      refine ⟨(b, a, c, d), ?_, rfl⟩
      simp only [T, quadFilter, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨hq.1.2.1, hq.1.1, hq.1.2.2.1, hq.1.2.2.2⟩, by omega⟩
    · intro q _; rfl
  have hswapR : ∑ q ∈ T, (q.2.2.2 : ℤ) = ∑ q ∈ T, (q.2.2.1 : ℤ) := by
    refine sum_bij (fun q _ => (q.1, q.2.1, q.2.2.2, q.2.2.1)) ?_ ?_ ?_ ?_
    · intro ⟨a, b, c, d⟩ hq
      simp only [T, quadFilter, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨hq.1.1, hq.1.2.1, hq.1.2.2.2, hq.1.2.2.1⟩, by omega⟩
    · rintro ⟨a₁, b₁, c₁, d₁⟩ _ ⟨a₂, b₂, c₂, d₂⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
    · intro ⟨a, b, c, d⟩ hq
      refine ⟨(a, b, d, c), ?_, rfl⟩
      simp only [T, quadFilter, mem_filter, mem_product] at hq ⊢
      exact ⟨⟨hq.1.1, hq.1.2.1, hq.1.2.2.2, hq.1.2.2.1⟩, by omega⟩
    · intro q _; rfl
  have htotal : (T.card : ℤ) * t =
      2 * (∑ q ∈ T_diagL, (q.2.2.1 : ℤ)) - 2 * (∑ q ∈ T_diagR, (q.1 : ℤ)) := by
    have ht_sum : (T.card : ℤ) * t =
        (∑ q ∈ T, (q.1 : ℤ)) + (∑ q ∈ T, (q.2.1 : ℤ)) -
        (∑ q ∈ T, (q.2.2.1 : ℤ)) - (∑ q ∈ T, (q.2.2.2 : ℤ)) := by
      calc
        (T.card : ℤ) * t = ∑ _q ∈ T, t := by simp [mul_comm]
        _ = ∑ q ∈ T, ((q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2) := by
          refine sum_congr rfl fun q hq => ?_
          exact (mem_filter.mp hq).2.symm
        _ = (∑ q ∈ T, (q.1 : ℤ)) + (∑ q ∈ T, (q.2.1 : ℤ)) -
            (∑ q ∈ T, (q.2.2.1 : ℤ)) - (∑ q ∈ T, (q.2.2.2 : ℤ)) := by
          simp only [sum_sub_distrib, sum_add_distrib]
    rw [ht_sum, hswapL, hswapR]
    linarith
  have hDR_le : T_diagR.card ≤ 1 := by omega
  have hDL_eq : T_diagL.card = T_diagR.card := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hDR_le with h0 | h1
  · have hDR0 : T_diagR = ∅ := card_eq_zero.mp h0
    have hDL0 : T_diagL = ∅ := card_eq_zero.mp (hDL_eq.trans h0)
    rw [hDR0, hDL0] at htotal
    simp only [sum_empty, mul_zero, sub_self] at htotal
    rcases mul_eq_zero.mp htotal with hTc | ht0'
    · omega
    · exact ht0 ht0'
  · obtain ⟨⟨a₀, b₀, c₀, d₀⟩, hDL1⟩ := card_eq_one.mp (hDL_eq.trans h1)
    have hqL : (a₀, b₀, c₀, d₀) ∈ T_diagL := by rw [hDL1]; exact mem_singleton_self _
    have hmemT : (a₀, b₀, c₀, d₀) ∈ T := (mem_filter.mp hqL).1
    have hab : a₀ = b₀ := (mem_filter.mp hqL).2
    subst hab
    have hswap_in : (a₀, a₀, d₀, c₀) ∈ T_diagL := by
      simp only [T_diagL, T, quadFilter, mem_filter, mem_product] at hmemT ⊢
      exact ⟨⟨⟨hmemT.1.1, hmemT.1.2.1, hmemT.1.2.2.2, hmemT.1.2.2.1⟩, by omega⟩, trivial⟩
    have hcd : c₀ = d₀ := by
      rw [hDL1, mem_singleton] at hswap_in
      cases hswap_in
      rfl
    subst hcd
    have hqR : (a₀, a₀, c₀, c₀) ∈ T_diagR := mem_filter.mpr ⟨hmemT, rfl⟩
    have hDR1 : T_diagR = {(a₀, a₀, c₀, c₀)} := by
      obtain ⟨r₀, hr₀⟩ := card_eq_one.mp h1
      rw [hr₀] at hqR
      rw [hr₀, (mem_singleton.mp hqR).symm]
    rw [hDL1, hDR1] at htotal
    simp only [sum_singleton] at htotal
    have heq_t : (a₀ : ℤ) + a₀ - c₀ - c₀ = t := (mem_filter.mp hmemT).2
    have hmul : ((T.card : ℤ) + 1) * t = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hT1 | ht0'
    · omega
    · exact ht0 ht0'

end OMA.P_Erdos241_erdos_241_R3_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R3_H4_R1.H1 := by
  intro B hB3
  refine ⟨OMA.P_Erdos241_erdos_241_R3_H4_R1_H1.card_quadFilter_zero hB3, ?_⟩
  intro S h0
  let D := OMA.P_Erdos241_erdos_241_R3_H4_R1_H1.diffSet B
  have hsplit : S = (S ∩ D) ∪ (S \ D) := by
    ext t; by_cases ht : t ∈ D <;> simp [ht]
  have hdisj : Disjoint (S ∩ D) (S \ D) :=
    Finset.disjoint_left.mpr fun t h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  calc
    ∑ t ∈ S, ((B ×ˢ B ×ˢ B ×ˢ B).filter
        (fun q => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).card
        = ∑ t ∈ (S ∩ D) ∪ (S \ D), ((B ×ˢ B ×ˢ B ×ˢ B).filter
            (fun q => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).card := by rw [← hsplit]
    _ = (∑ t ∈ S ∩ D, ((B ×ˢ B ×ˢ B ×ˢ B).filter
            (fun q => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).card) +
          (∑ t ∈ S \ D, ((B ×ˢ B ×ˢ B ×ˢ B).filter
            (fun q => (q.1 : ℤ) + q.2.1 - q.2.2.1 - q.2.2.2 = t)).card) := Finset.sum_union hdisj
    _ ≤ (∑ _t ∈ S ∩ D, (4 * B.card - 4)) + (∑ _t ∈ S \ D, (2 * B.card - 2)) := by
      refine Nat.add_le_add (Finset.sum_le_sum fun t ht => ?_) (Finset.sum_le_sum fun t ht => ?_)
      · rw [Finset.mem_inter] at ht
        exact OMA.P_Erdos241_erdos_241_R3_H4_R1_H1.card_quadFilter_mem_diffSet hB3
          (fun h => h0 (h ▸ ht.1)) ht.2
      · rw [Finset.mem_sdiff] at ht
        exact OMA.P_Erdos241_erdos_241_R3_H4_R1_H1.card_quadFilter_not_mem_diffSet hB3
          (fun h => h0 (h ▸ ht.1)) ht.2
    _ = (4 * B.card - 4) * (S ∩ D).card + (2 * B.card - 2) * (S \ D).card := by
      simp [D, OMA.P_Erdos241_erdos_241_R3_H4_R1_H1.diffSet, mul_comm]
