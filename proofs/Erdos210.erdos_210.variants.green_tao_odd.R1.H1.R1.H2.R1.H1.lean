import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H1_R1_H2_R1

/-!
# Proof of Erdos210 green_tao_odd R1.H1.R1.H2.R1.H1

Every sufficiently large finite point set in the real plane with at most K points
outside an irreducible real cubic has more than s.card - C ordinary lines.
-/

open Finset EuclideanGeometry MvPolynomial
open scoped Classical

namespace Erdos210H1Proof

/- ## Section 1: Additive Combinatorics and Ordinary Lines Core -/

lemma additive_bad_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G)
    (h2 : ∀ c : G, (A.filter (fun y => y + y = c)).card ≤ 4) :
    let E := (A ×ˢ A).filter (fun p => -(p.1 + p.2) ∉ A)
    let Y := A.filter (fun y => -(y + y) ∉ A)
    Y.card * A.card ^ 2 ≤ 6 * A.card * E.card + 2 * Y.card * E.card := by
  intro E Y
  let degE : G → ℕ := fun y => (A.filter (fun x => (x, y) ∈ E)).card
  let C : G → Finset G := fun y => A.filter (fun c => (y + y) - c ∈ A)
  have hper : ∀ y ∈ Y, A.card ^ 2 ≤ 2 * A.card * degE y + 2 * E.card + A.card * (C y).card := by
    intro y hy
    have hyA : y ∈ A := (mem_filter.mp hy).1
    let B₁ := (A.filter (fun x => (x, y) ∈ E)) ×ˢ A
    let B₂ := A ×ˢ (A.filter (fun z => (z, y) ∈ E))
    let B₄ := (A ×ˢ A).filter (fun p => (-(p.1 + y), -(p.2 + y)) ∈ E)
    let B₅ := (A ×ˢ A).filter (fun p => -(p.1 + p.2) ∈ C y)
    have hcov : A ×ˢ A ⊆ B₁ ∪ B₂ ∪ E ∪ B₄ ∪ B₅ := by
      intro p hp
      rcases p with ⟨x, z⟩
      obtain ⟨hx, hz⟩ := mem_product.mp hp
      by_cases h1 : (x, y) ∈ E
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_product.mpr ⟨mem_filter.mpr ⟨hx, h1⟩, hz⟩))))
      by_cases h2' : (z, y) ∈ E
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_product.mpr ⟨hx, mem_filter.mpr ⟨hz, h2'⟩⟩))))
      by_cases h3' : (x, z) ∈ E
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h3'))
      by_cases h4' : (-(x + y), -(z + y)) ∈ E
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, h4'⟩))
      refine mem_union_right _ (mem_filter.mpr ⟨hp, ?_⟩)
      have ha : -(x + y) ∈ A := by
        by_contra hna
        exact h1 (mem_filter.mpr ⟨mem_product.mpr ⟨hx, hyA⟩, hna⟩)
      have hb : -(z + y) ∈ A := by
        by_contra hnb
        exact h2' (mem_filter.mpr ⟨mem_product.mpr ⟨hz, hyA⟩, hnb⟩)
      have hc : -(x + z) ∈ A := by
        by_contra hnc
        exact h3' (mem_filter.mpr ⟨mem_product.mpr ⟨hx, hz⟩, hnc⟩)
      have hd : -(-(x + y) + -(z + y)) ∈ A := by
        by_contra hnd
        exact h4' (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hnd⟩)
      refine mem_filter.mpr ⟨hc, ?_⟩
      have heq : (y + y) - -(x + z) = -(-(x + y) + -(z + y)) := by abel
      rw [heq]
      exact hd
    have hB₁ : B₁.card = degE y * A.card := card_product _ _
    have hB₂ : B₂.card = A.card * degE y := card_product _ _
    have hB₄ : B₄.card ≤ E.card := by
      refine card_le_card_of_injOn (fun p => (-(p.1 + y), -(p.2 + y))) ?_ ?_
      · intro p hp
        exact (mem_filter.mp hp).2
      · rintro ⟨x₁, z₁⟩ _ ⟨x₂, z₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        have hx : x₁ = x₂ := add_right_cancel (neg_inj.mp heq.1)
        have hz : z₁ = z₂ := add_right_cancel (neg_inj.mp heq.2)
        exact Prod.ext hx hz
    have hB₅ : B₅.card ≤ A.card * (C y).card := by
      rw [← card_product]
      refine card_le_card_of_injOn (fun p => (p.1, -(p.1 + p.2))) ?_ ?_
      · intro p hp
        obtain ⟨hpA, hpc⟩ := mem_filter.mp hp
        exact mem_product.mpr ⟨(mem_product.mp hpA).1, hpc⟩
      · rintro ⟨x₁, z₁⟩ _ ⟨x₂, z₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, hz⟩
        have hz' : z₁ = z₂ := add_left_cancel (neg_inj.mp hz)
        exact Prod.ext rfl hz'
    have hcard : A.card ^ 2 ≤ B₁.card + B₂.card + E.card + B₄.card + B₅.card := by
      calc A.card ^ 2 = (A ×ˢ A).card := by rw [card_product, sq]
        _ ≤ (B₁ ∪ B₂ ∪ E ∪ B₄ ∪ B₅).card := card_le_card hcov
        _ ≤ (B₁ ∪ B₂ ∪ E ∪ B₄).card + B₅.card := card_union_le _ _
        _ ≤ (B₁ ∪ B₂ ∪ E).card + B₄.card + B₅.card := by linarith [card_union_le (B₁ ∪ B₂ ∪ E) B₄]
        _ ≤ (B₁ ∪ B₂).card + E.card + B₄.card + B₅.card := by linarith [card_union_le (B₁ ∪ B₂) E]
        _ ≤ B₁.card + B₂.card + E.card + B₄.card + B₅.card := by linarith [card_union_le B₁ B₂]
    linarith [hcard, hB₁, hB₂, hB₄, hB₅]
  have hsum_deg : ∑ y ∈ Y, degE y ≤ E.card := by
    calc ∑ y ∈ Y, degE y ≤ ∑ y ∈ A, degE y := sum_le_sum_of_subset (filter_subset _ _)
      _ = ∑ y ∈ A, (E.filter (fun p => p.2 = y)).card := by
        refine sum_congr rfl fun y hy => ?_
        refine card_bij (fun x _ => (x, y)) ?_ ?_ ?_
        · intro x hx
          exact mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩
        · intro x₁ _ x₂ _ h
          exact (Prod.mk.inj h).1
        · rintro ⟨x, y'⟩ h
          obtain ⟨hE, rfl⟩ := mem_filter.mp h
          exact ⟨x, mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hE).1).1, hE⟩, rfl⟩
      _ = E.card := by
        symm
        exact card_eq_sum_card_fiberwise fun p hp => (mem_product.mp (mem_filter.mp hp).1).2
  have hsum_C : ∑ y ∈ Y, (C y).card ≤ 4 * E.card := by
    let T := (Y ×ˢ A).filter (fun p => (p.1 + p.1) - p.2 ∈ A)
    have hT_eq : T.card = ∑ y ∈ Y, (C y).card := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Y) (fun p hp =>
        (mem_product.mp (mem_filter.mp hp).1).1)]
      refine sum_congr rfl fun y hy => ?_
      refine card_bij (fun p _ => p.2) ?_ ?_ ?_
      · rintro ⟨y', c⟩ h
        obtain ⟨hT, rfl⟩ := mem_filter.mp h
        obtain ⟨hYA, hmem⟩ := mem_filter.mp hT
        exact mem_filter.mpr ⟨(mem_product.mp hYA).2, hmem⟩
      · rintro ⟨y₁, c₁⟩ h₁ ⟨y₂, c₂⟩ h₂ heq
        have hy₁ : y₁ = y := (mem_filter.mp h₁).2
        have hy₂ : y₂ = y := (mem_filter.mp h₂).2
        exact Prod.ext (hy₁.trans hy₂.symm) heq
      · intro c hc
        obtain ⟨hcA, hmem⟩ := mem_filter.mp hc
        exact ⟨(y, c), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy, hcA⟩, hmem⟩, rfl⟩, rfl⟩
    let f : G × G → G × G := fun p => (p.2, (p.1 + p.1) - p.2)
    have hf_maps : ∀ p ∈ T, f p ∈ E := by
      rintro ⟨y, c⟩ hp
      obtain ⟨hYA, hsub⟩ := mem_filter.mp hp
      obtain ⟨hyY, hcA⟩ := mem_product.mp hYA
      have hnot : -(y + y) ∉ A := (mem_filter.mp hyY).2
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hcA, hsub⟩, ?_⟩
      have heq : -(c + ((y + y) - c)) = -(y + y) := by abel
      rw [heq]
      exact hnot
    rw [← hT_eq, card_eq_sum_card_fiberwise hf_maps]
    calc ∑ e ∈ E, (T.filter (fun p => f p = e)).card
        ≤ ∑ e ∈ E, 4 := by
          refine sum_le_sum fun e _ => ?_
          rcases e with ⟨e₁, e₂⟩
          calc (T.filter (fun p => f p = (e₁, e₂))).card
              ≤ (A.filter (fun y => y + y = e₁ + e₂)).card := by
                refine card_le_card_of_injOn Prod.fst ?_ ?_
                · rintro ⟨y, c⟩ hp
                  obtain ⟨hpT, hfe⟩ := mem_filter.mp hp
                  have hyA : y ∈ A := (mem_filter.mp (mem_product.mp (mem_filter.mp hpT).1).1).1
                  simp only [f, Prod.mk.injEq] at hfe
                  refine mem_filter.mpr ⟨hyA, ?_⟩
                  have hadd : y + y = c + ((y + y) - c) := by abel
                  rw [hadd, hfe.2, hfe.1]
                · rintro ⟨y₁, c₁⟩ h₁ ⟨y₂, c₂⟩ h₂ hy_eq
                  have hf₁ : f (y₁, c₁) = (e₁, e₂) := (mem_filter.mp h₁).2
                  have hf₂ : f (y₂, c₂) = (e₁, e₂) := (mem_filter.mp h₂).2
                  simp only [f, Prod.mk.injEq] at hf₁ hf₂
                  exact Prod.ext hy_eq (hf₁.1.trans hf₂.1.symm)
            _ ≤ 4 := h2 (e₁ + e₂)
      _ = 4 * E.card := by simp [mul_comm]
  have htot := sum_le_sum hper
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at htot
  nlinarith [htot, hsum_deg, hsum_C]

private lemma arith_combine {K s_card m e y i p1 s2 ord : ℕ}
    (hs_le : s_card ≤ m + K + 1)
    (hm_ge : 4 * K + 29 ≤ m)
    (hbad : y * m ^ 2 ≤ 6 * m * e + 2 * y * e)
    (hE_eq : e = 2 * p1 + y)
    (hP1_bound : p1 ≤ ord + K * (m / 2))
    (hS2_part : s2 + i + y = m)
    (hS2_bound : s2 ≤ ord + 45 * K)
    (hI_le : i ≤ 9) :
    s_card < ord + (94 * K + 107) := by
  have hdiv : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
  have hY_le : y ≤ m := by omega
  by_cases hbig : m ^ 2 ≤ 4 * e
  · have h8p1 : m ^ 2 ≤ 8 * p1 + 4 * m := by nlinarith
    have hmul : 8 * (K * (m / 2)) ≤ 4 * K * m := by nlinarith
    nlinarith
  · push Not at hbig
    have hUm : y * m ≤ 12 * e := by
      have h1 : 2 * y * m ^ 2 ≤ 12 * m * e + 4 * y * e := by nlinarith
      have h2 : 4 * y * e ≤ y * m ^ 2 := by nlinarith
      have h3 : y * m ^ 2 ≤ 12 * m * e := by linarith
      nlinarith
    have hU24 : y * (m - 12) ≤ 24 * p1 := by
      have h1 : y * m ≤ 24 * p1 + 12 * y := by linarith
      have h2 : y * (m - 12) + 12 * y = y * m := by
        have hm12 : m - 12 + 12 = m := by omega
        nlinarith
      omega
    by_cases hp1_big : (K + 2) * m ≤ p1
    · nlinarith
    · push Not at hp1_big
      have hY_small : y ≤ 48 * (K + 2) := by
        have h1 : y * (m - 12) ≤ 24 * ((K + 2) * m) := by nlinarith
        have h2 : m ≤ 2 * (m - 12) := by omega
        have h3 : y * (m - 12) ≤ 48 * (K + 2) * (m - 12) := by nlinarith
        exact Nat.le_of_mul_le_mul_right h3 (by omega)
      omega

lemma ordinaryLines_lower_of_group_law
    {K : ℕ} {s S₀ O_out O_sing : Finset ℝ²}
    (hS₀_sub : S₀ ⊆ s)
    (hpart : s ⊆ S₀ ∪ O_out ∪ O_sing)
    (hO_disj : Disjoint S₀ O_out)
    (hO_card : O_out.card ≤ K)
    (hSing_card : O_sing.card ≤ 1)
    (hSing_no_secant : ∀ q ∈ O_sing, ∀ x ∈ S₀, ∀ y ∈ S₀, x ≠ y → q ∉ line[ℝ, x, y])
    {G : Type*} [AddCommGroup G] [DecidableEq G]
    (φ : ℝ² → G)
    (hφ_inj : Set.InjOn φ (S₀ : Set ℝ²))
    (h2 : ∀ c : G, ((S₀.image φ).filter (fun y => y + y = c)).card ≤ 4)
    (h3 : ((S₀.image φ).filter (fun y => y + y + y = 0)).card ≤ 9)
    (hcol : ∀ x ∈ S₀, ∀ y ∈ S₀, ∀ z ∈ S₀, x ≠ y → z ≠ x → z ≠ y →
      z ∈ line[ℝ, x, y] → φ x + φ y + φ z = 0)
    (htang : ∀ o ∈ O_out,
      (S₀.filter (fun x => ∃ y ∈ S₀, y ≠ x ∧ φ x + φ x + φ y = 0 ∧ o ∈ line[ℝ, x, y])).card ≤ 45)
    (hN : 5 * K + 30 ≤ s.card) :
    s.card < (ordinaryLines s).card + (94 * K + 107) := by
  let A := S₀.image φ
  have hA_card : A.card = S₀.card := card_image_of_injOn hφ_inj
  have hs_le : s.card ≤ S₀.card + K + 1 := by
    have h1 : s.card ≤ (S₀ ∪ O_out ∪ O_sing).card := card_le_card hpart
    have h2' : (S₀ ∪ O_out ∪ O_sing).card ≤ (S₀ ∪ O_out).card + O_sing.card := card_union_le _ _
    have h3' : (S₀ ∪ O_out).card ≤ S₀.card + O_out.card := card_union_le _ _
    omega
  have hm_ge : 4 * K + 29 ≤ S₀.card := by omega
  let E := (A ×ˢ A).filter (fun p => -(p.1 + p.2) ∉ A)
  let Y := A.filter (fun y => -(y + y) ∉ A)
  let I := A.filter (fun y => y + y + y = 0)
  have hbad : Y.card * S₀.card ^ 2 ≤ 6 * S₀.card * E.card + 2 * Y.card * E.card := by
    have hb := additive_bad_bound A h2
    dsimp only at hb
    rwa [hA_card] at hb
  let condP1 : Finset ℝ² → Prop := fun u => ∀ x ∈ u, ∀ y ∈ u, x ≠ y → -(φ x + φ y) ∉ A
  let P₁ := (S₀.powersetCard 2).filter condP1
  have hE_eq : E.card = 2 * P₁.card + Y.card := by
    let E_off := E.filter (fun p => p.1 ≠ p.2)
    let E_diag := E.filter (fun p => p.1 = p.2)
    have hsplit : E_off.card + E_diag.card = E.card := by
      simpa [E_off, E_diag] using
        card_filter_add_card_filter_not (s := E) (p := fun p : G × G => p.1 ≠ p.2)
    have hdiag : E_diag.card = Y.card := by
      refine card_bij (fun p _ => p.1) ?_ ?_ ?_
      · rintro ⟨a, b⟩ h
        obtain ⟨hE, hab⟩ := mem_filter.mp h
        obtain ⟨hAA, hnot⟩ := mem_filter.mp hE
        rw [hab] at hnot ⊢
        exact mem_filter.mpr ⟨(mem_product.mp hAA).2, hnot⟩
      · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ ha
        have hb₁ : a₁ = b₁ := (mem_filter.mp h₁).2
        have hb₂ : a₂ = b₂ := (mem_filter.mp h₂).2
        exact Prod.ext ha (hb₁.symm.trans (ha.trans hb₂))
      · intro y hy
        obtain ⟨hyA, hnot⟩ := mem_filter.mp hy
        exact ⟨(y, y), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hyA, hyA⟩, hnot⟩, rfl⟩, rfl⟩
    let S_off := (S₀ ×ˢ S₀).filter (fun p => p.1 ≠ p.2 ∧ -(φ p.1 + φ p.2) ∉ A)
    have hSoff_eq : S_off.card = E_off.card := by
      refine card_bij (fun p _ => (φ p.1, φ p.2)) ?_ ?_ ?_
      · rintro ⟨x, y⟩ h
        obtain ⟨hSS, hxy, hnot⟩ := mem_filter.mp h
        obtain ⟨hx, hy⟩ := mem_product.mp hSS
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_image_of_mem φ hx, mem_image_of_mem φ hy⟩, hnot⟩, ?_⟩
        intro heq
        exact hxy (hφ_inj hx hy heq)
      · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
        obtain ⟨hx₁, hy₁⟩ := mem_product.mp (mem_filter.mp h₁).1
        obtain ⟨hx₂, hy₂⟩ := mem_product.mp (mem_filter.mp h₂).1
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (hφ_inj hx₁ hx₂ heq.1) (hφ_inj hy₁ hy₂ heq.2)
      · rintro ⟨a, b⟩ h
        obtain ⟨hE, hab⟩ := mem_filter.mp h
        obtain ⟨hAA, hnot⟩ := mem_filter.mp hE
        obtain ⟨haA, hbA⟩ := mem_product.mp hAA
        obtain ⟨x, hx, rfl⟩ := mem_image.mp haA
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hbA
        refine ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, ?_, hnot⟩, rfl⟩
        intro hxy; exact hab (congrArg φ hxy)
    have hSoff_P₁ : S_off.card = 2 * P₁.card := by
      have hmaps : ∀ p ∈ S_off, ({p.1, p.2} : Finset ℝ²) ∈ P₁ := by
        rintro ⟨x, y⟩ hp
        obtain ⟨hSS, hxy, hnot⟩ := mem_filter.mp hp
        obtain ⟨hx, hy⟩ := mem_product.mp hSS
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, card_pair hxy⟩, ?_⟩
        · intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact hx
          · rw [mem_singleton.mp hz]; exact hy
        · intro a ha b hb hab
          rcases mem_insert.mp ha with hax | hay
          · subst hax
            rcases mem_insert.mp hb with hbx | hby
            · exact (hab hbx.symm).elim
            · rw [mem_singleton.mp hby]; exact hnot
          · have hax := mem_singleton.mp hay
            subst hax
            rcases mem_insert.mp hb with hbx | hby
            · subst hbx; rw [add_comm]; exact hnot
            · exact (hab (mem_singleton.mp hby).symm).elim
      rw [card_eq_sum_card_fiberwise hmaps]
      calc ∑ u ∈ P₁, (S_off.filter (fun p => ({p.1, p.2} : Finset ℝ²) = u)).card
          = ∑ _u ∈ P₁, 2 := by
            refine sum_congr rfl fun u hu => ?_
            obtain ⟨hpow, hcond⟩ := mem_filter.mp hu
            obtain ⟨huS, hucard⟩ := mem_powersetCard.mp hpow
            obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hucard
            have hx : x ∈ S₀ := huS (mem_insert_self x {y})
            have hy : y ∈ S₀ := huS (mem_insert_of_mem (mem_singleton_self y))
            have hnot : -(φ x + φ y) ∉ A :=
              hcond x (mem_insert_self x {y}) y (mem_insert_of_mem (mem_singleton_self y)) hxy
            have hfib : S_off.filter (fun p => ({p.1, p.2} : Finset ℝ²) = {x, y}) = {(x, y), (y, x)} := by
              ext ⟨a, b⟩
              simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq, S_off, mem_product]
              constructor
              · rintro ⟨⟨⟨_, _⟩, hab, _⟩, heq⟩
                have ha : a ∈ ({x, y} : Finset ℝ²) := heq ▸ mem_insert_self a {b}
                have hb : b ∈ ({x, y} : Finset ℝ²) := heq ▸ mem_insert_of_mem (mem_singleton_self b)
                rcases mem_insert.mp ha with hax | hay
                · rcases mem_insert.mp hb with hbx | hby
                  · exact (hab (hax.trans hbx.symm)).elim
                  · exact Or.inl ⟨hax, mem_singleton.mp hby⟩
                · have hay' := mem_singleton.mp hay
                  rcases mem_insert.mp hb with hbx | hby
                  · exact Or.inr ⟨hay', hbx⟩
                  · exact (hab (hay'.trans (mem_singleton.mp hby).symm)).elim
              · rintro (⟨hax, hby⟩ | ⟨hay, hbx⟩)
                · rw [hax, hby]; exact ⟨⟨⟨hx, hy⟩, hxy, hnot⟩, rfl⟩
                · rw [hay, hbx]; exact ⟨⟨⟨hy, hx⟩, hxy.symm, by rwa [add_comm]⟩, pair_comm y x⟩
            rw [hfib, card_pair]
            intro heq
            exact hxy (Prod.mk.inj heq).1
        _ = 2 * P₁.card := by simp [mul_comm]
    omega
  have hP₁_bound : P₁.card ≤ (ordinaryLines s).card + K * (S₀.card / 2) := by
    let L : Finset ℝ² → AffineSubspace ℝ ℝ² := fun u => affineSpan ℝ (u : Set ℝ²)
    have hL_inter : ∀ u ∈ P₁, S₀.filter (· ∈ L u) = u := by
      intro u hu
      obtain ⟨hpow, hcond⟩ := mem_filter.mp hu
      obtain ⟨huS, hucard⟩ := mem_powersetCard.mp hpow
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hucard
      have hx : x ∈ S₀ := huS (mem_insert_self x {y})
      have hy : y ∈ S₀ := huS (mem_insert_of_mem (mem_singleton_self y))
      have hL_eq : L {x, y} = line[ℝ, x, y] := by
        simp [L, Finset.coe_insert, Finset.coe_singleton]
      ext z
      simp only [mem_filter, hL_eq, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hzS, hzL⟩
        by_contra hne
        push Not at hne
        have hsum := hcol x hx y hy z hzS hxy hne.1 hne.2 hzL
        have hneg : -(φ x + φ y) = φ z := (eq_neg_of_add_eq_zero_right hsum).symm
        have hnot := hcond x (mem_insert_self x {y}) y (mem_insert_of_mem (mem_singleton_self y)) hxy
        exact hnot (hneg ▸ mem_image_of_mem φ hzS)
      · rintro (hzx | hzy)
        · rw [hzx]; exact ⟨hx, left_mem_affineSpan_pair ℝ x y⟩
        · rw [hzy]; exact ⟨hy, right_mem_affineSpan_pair ℝ x y⟩
    have hL_inj : Set.InjOn L (P₁ : Set (Finset ℝ²)) := by
      intro u₁ hu₁ u₂ hu₂ heq
      rw [← hL_inter u₁ hu₁, ← hL_inter u₂ hu₂, heq]
    let P₁_good := P₁.filter (fun u => ∀ o ∈ O_out, o ∉ L u)
    have hgood_ord : P₁_good.card ≤ (ordinaryLines s).card := by
      refine card_le_card_of_injOn L ?_ (hL_inj.mono (filter_subset _ _))
      intro u hu
      obtain ⟨huP, hnoO⟩ := mem_filter.mp hu
      obtain ⟨hpow, _⟩ := mem_filter.mp huP
      obtain ⟨huS, hucard⟩ := mem_powersetCard.mp hpow
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hucard
      have hx : x ∈ S₀ := huS (mem_insert_self x {y})
      have hy : y ∈ S₀ := huS (mem_insert_of_mem (mem_singleton_self y))
      have hL_eq : L {x, y} = line[ℝ, x, y] := by
        simp [L, Finset.coe_insert, Finset.coe_singleton]
      apply mem_ordinaryLines.mpr
      refine ⟨⟨x, hS₀_sub hx, y, hS₀_sub hy, hxy, hL_eq.symm⟩, ?_⟩
      have hs_eq : s.filter (· ∈ L {x, y}) = {x, y} := by
        ext z
        constructor
        · intro hz
          obtain ⟨hzs, hzL⟩ := mem_filter.mp hz
          have hzU := hpart hzs
          rcases mem_union.mp hzU with hzSO | hzSing
          · rcases mem_union.mp hzSO with hzS₀ | hzO
            · exact (hL_inter {x, y} huP) ▸ mem_filter.mpr ⟨hzS₀, hzL⟩
            · exact (hnoO z hzO hzL).elim
          · rw [hL_eq] at hzL
            exact (hSing_no_secant z hzSing x hx y hy hxy hzL).elim
        · intro hz
          have hzS₀ : z ∈ S₀ := huS hz
          have hzL : z ∈ L {x, y} := (mem_filter.mp ((hL_inter {x, y} huP).symm ▸ hz)).2
          exact mem_filter.mpr ⟨hS₀_sub hzS₀, hzL⟩
      rw [hs_eq, card_pair hxy]
    have hbad_le : (P₁ \ P₁_good).card ≤ K * (S₀.card / 2) := by
      have hsub : P₁ \ P₁_good ⊆ O_out.biUnion (fun o => P₁.filter (fun u => o ∈ L u)) := by
        intro u hu
        obtain ⟨huP, hnotg⟩ := mem_sdiff.mp hu
        simp only [P₁_good, mem_filter, not_and, not_forall, not_not] at hnotg
        obtain ⟨o, ho, hoL⟩ := hnotg huP
        exact mem_biUnion.mpr ⟨o, ho, mem_filter.mpr ⟨huP, hoL⟩⟩
      calc (P₁ \ P₁_good).card
          ≤ (O_out.biUnion (fun o => P₁.filter (fun u => o ∈ L u))).card := card_le_card hsub
        _ ≤ ∑ o ∈ O_out, (P₁.filter (fun u => o ∈ L u)).card := card_biUnion_le
        _ ≤ ∑ _o ∈ O_out, (S₀.card / 2) := by
          refine sum_le_sum fun o ho => ?_
          let B := P₁.filter (fun u => o ∈ L u)
          have hdisj : (B : Set (Finset ℝ²)).PairwiseDisjoint id := by
            intro u₁ hu₁ u₂ hu₂ hne
            change Disjoint u₁ u₂
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            obtain ⟨hu₁P, ho₁⟩ := mem_filter.mp hu₁
            obtain ⟨hu₂P, ho₂⟩ := mem_filter.mp hu₂
            have hxS : x ∈ S₀ := (mem_powersetCard.mp (mem_filter.mp hu₁P).1).1 hx₁
            have hox : o ≠ x := fun h => disjoint_left.mp hO_disj hxS (h ▸ ho)
            have hL1 : L u₁ = line[ℝ, o, x] := by
              obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp hu₁P).1).2
              have hLe : L {a, b} = line[ℝ, a, b] := by simp [L, Finset.coe_insert, Finset.coe_singleton]
              rw [hLe] at ho₁ ⊢
              have hxL : x ∈ line[ℝ, a, b] := by
                rcases mem_insert.mp hx₁ with hxa | hxb
                · rw [hxa]; exact left_mem_affineSpan_pair ℝ a b
                · rw [mem_singleton.mp hxb]; exact right_mem_affineSpan_pair ℝ a b
              exact (affineSpan_pair_eq_of_mem_of_mem_of_ne ho₁ hxL hox).symm
            have hL2 : L u₂ = line[ℝ, o, x] := by
              obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp hu₂P).1).2
              have hLe : L {a, b} = line[ℝ, a, b] := by simp [L, Finset.coe_insert, Finset.coe_singleton]
              rw [hLe] at ho₂ ⊢
              have hxL : x ∈ line[ℝ, a, b] := by
                rcases mem_insert.mp hx₂ with hxa | hxb
                · rw [hxa]; exact left_mem_affineSpan_pair ℝ a b
                · rw [mem_singleton.mp hxb]; exact right_mem_affineSpan_pair ℝ a b
              exact (affineSpan_pair_eq_of_mem_of_mem_of_ne ho₂ hxL hox).symm
            exact hne (hL_inj hu₁P hu₂P (hL1.trans hL2.symm))
          have h2B : 2 * B.card ≤ S₀.card := by
            calc 2 * B.card = ∑ _u ∈ B, 2 := by simp [mul_comm]
              _ = ∑ u ∈ B, u.card := by
                refine sum_congr rfl fun u hu => ?_
                exact (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hu).1).1).2.symm
              _ = (B.biUnion id).card := (card_biUnion hdisj).symm
              _ ≤ S₀.card := card_le_card fun x hx => by
                obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx
                exact (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hu).1).1).1 hxu
          change B.card ≤ S₀.card / 2
          omega
        _ = O_out.card * (S₀.card / 2) := by simp
        _ ≤ K * (S₀.card / 2) := Nat.mul_le_mul_right _ hO_card
    have hP₁_split : P₁.card = P₁_good.card + (P₁ \ P₁_good).card := by
      rw [add_comm, card_sdiff_add_card_eq_card (filter_subset _ _)]
    omega
  let S₂ := S₀.filter (fun x => φ x + φ x + φ x ≠ 0 ∧ -(φ x + φ x) ∈ A)
  have hS₂_part : S₂.card + I.card + Y.card = S₀.card := by
    let A₂ := A.filter (fun a => a + a + a ≠ 0 ∧ -(a + a) ∈ A)
    have hA₂_eq : A₂.card = S₂.card := by
      symm
      refine card_bij (fun x _ => φ x) ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxS, h3x, h2x⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨mem_image_of_mem φ hxS, h3x, h2x⟩
      · intro x₁ h₁ x₂ h₂ heq
        exact hφ_inj (mem_filter.mp h₁).1 (mem_filter.mp h₂).1 heq
      · intro a ha
        obtain ⟨haA, h3a, h2a⟩ := mem_filter.mp ha
        obtain ⟨x, hxS, rfl⟩ := mem_image.mp haA
        exact ⟨x, mem_filter.mpr ⟨hxS, h3a, h2a⟩, rfl⟩
    have hIY_disj : Disjoint I Y := by
      rw [disjoint_left]
      intro a haI haY
      obtain ⟨haA, h3a⟩ := mem_filter.mp haI
      have hneg : -(a + a) = a := by
        have : a + (a + a) = 0 := by rw [← add_assoc]; exact h3a
        exact (eq_neg_of_add_eq_zero_left this).symm
      exact (mem_filter.mp haY).2 (hneg.symm ▸ haA)
    have hA₂_disj : Disjoint A₂ (I ∪ Y) := by
      rw [disjoint_left]
      intro a ha₂ haIY
      obtain ⟨_, h3a, h2a⟩ := mem_filter.mp ha₂
      rcases mem_union.mp haIY with haI | haY
      · exact h3a (mem_filter.mp haI).2
      · exact (mem_filter.mp haY).2 h2a
    have hA_eq : A₂ ∪ (I ∪ Y) = A := by
      ext a
      simp only [mem_union, A₂, I, Y, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro ha
        by_cases h3a : a + a + a = 0
        · exact Or.inr (Or.inl ⟨ha, h3a⟩)
        · by_cases h2a : -(a + a) ∈ A
          · exact Or.inl ⟨ha, h3a, h2a⟩
          · exact Or.inr (Or.inr ⟨ha, h2a⟩)
    rw [← hA₂_eq, ← hA_card, ← hA_eq, card_union_of_disjoint hA₂_disj,
      card_union_of_disjoint hIY_disj, add_assoc]
  have hS₂_bound : S₂.card ≤ (ordinaryLines s).card + 45 * K := by
    let partner : ℝ² → ℝ² := fun x =>
      if h : ∃ y ∈ S₀, φ y = -(φ x + φ x) then Classical.choose h else x
    have hpartner : ∀ x ∈ S₂, partner x ∈ S₀ ∧ φ (partner x) = -(φ x + φ x) ∧ partner x ≠ x := by
      intro x hx
      obtain ⟨_, h3x, h2x⟩ := mem_filter.mp hx
      have hex : ∃ y ∈ S₀, φ y = -(φ x + φ x) := by
        obtain ⟨y, hy, hφy⟩ := mem_image.mp h2x
        exact ⟨y, hy, hφy⟩
      have hspec := Classical.choose_spec hex
      have hpeq : partner x = Classical.choose hex := dif_pos hex
      have hφp : φ (partner x) = -(φ x + φ x) := by rw [hpeq]; exact hspec.2
      refine ⟨by rw [hpeq]; exact hspec.1, hφp, ?_⟩
      intro heq
      rw [heq] at hφp
      apply h3x
      have : φ x + φ x + φ x = (φ x + φ x) + -(φ x + φ x) := by rw [← hφp]
      rw [this, add_neg_cancel]
    let L₂ : ℝ² → AffineSubspace ℝ ℝ² := fun x => line[ℝ, x, partner x]
    have hL₂_inter : ∀ x ∈ S₂, S₀.filter (· ∈ L₂ x) = {x, partner x} := by
      intro x hx
      have hxS : x ∈ S₀ := (mem_filter.mp hx).1
      obtain ⟨hpS, hφp, hpx⟩ := hpartner x hx
      ext z
      simp only [mem_filter, mem_insert, mem_singleton, L₂]
      constructor
      · rintro ⟨hzS, hzL⟩
        by_contra hne
        push Not at hne
        have hsum := hcol x hxS (partner x) hpS z hzS hpx.symm hne.1 hne.2 hzL
        have hφz : φ z = φ x := by
          rw [hφp] at hsum
          have : φ x + -(φ x + φ x) + φ z = -φ x + φ z := by abel
          rw [this] at hsum
          simpa using eq_neg_of_add_eq_zero_right hsum
        exact hne.1 (hφ_inj hzS hxS hφz)
      · rintro (hzx | hzp)
        · rw [hzx]; exact ⟨hxS, left_mem_affineSpan_pair ℝ x (partner x)⟩
        · rw [hzp]; exact ⟨hpS, right_mem_affineSpan_pair ℝ x (partner x)⟩
    have hL₂_inj : Set.InjOn L₂ (S₂ : Set ℝ²) := by
      intro x₁ hx₁ x₂ hx₂ heq
      have hset : ({x₁, partner x₁} : Finset ℝ²) = {x₂, partner x₂} := by
        rw [← hL₂_inter x₁ hx₁, ← hL₂_inter x₂ hx₂, heq]
      have hx₁_in : x₁ ∈ ({x₂, partner x₂} : Finset ℝ²) := hset ▸ mem_insert_self x₁ _
      rcases mem_insert.mp hx₁_in with rfl | hx₁p
      · rfl
      · have hx₁_eq : x₁ = partner x₂ := mem_singleton.mp hx₁p
        have hx₂_in : x₂ ∈ ({x₁, partner x₁} : Finset ℝ²) := hset.symm ▸ mem_insert_self x₂ _
        rcases mem_insert.mp hx₂_in with h21 | hx₂p
        · exact h21.symm
        · have hx₂_eq : x₂ = partner x₁ := mem_singleton.mp hx₂p
          have hφ1 := (hpartner x₁ hx₁).2.1
          have hφ2 := (hpartner x₂ hx₂).2.1
          rw [← hx₂_eq] at hφ1
          rw [← hx₁_eq] at hφ2
          rw [hφ2] at hφ1
          exfalso
          apply (mem_filter.mp hx₂).2.1
          have h3' : φ x₂ + φ x₂ + φ x₂ = 0 := by
            have hsub := congrArg (fun g => g - φ x₂) hφ1
            have hsub' : (0 : G) = φ x₂ + φ x₂ + φ x₂ := by
              have hl : φ x₂ - φ x₂ = 0 := sub_self _
              have hr : -(-(φ x₂ + φ x₂) + -(φ x₂ + φ x₂)) - φ x₂ = φ x₂ + φ x₂ + φ x₂ := by abel
              rwa [hl, hr] at hsub
            exact hsub'.symm
          exact h3'
    let S₂_good := S₂.filter (fun x => ∀ o ∈ O_out, o ∉ L₂ x)
    have hgood_ord : S₂_good.card ≤ (ordinaryLines s).card := by
      refine card_le_card_of_injOn L₂ ?_ (hL₂_inj.mono (filter_subset _ _))
      intro x hx
      obtain ⟨hx₂, hnoO⟩ := mem_filter.mp hx
      have hxS : x ∈ S₀ := (mem_filter.mp hx₂).1
      obtain ⟨hpS, _, hpx⟩ := hpartner x hx₂
      apply mem_ordinaryLines.mpr
      refine ⟨⟨x, hS₀_sub hxS, partner x, hS₀_sub hpS, hpx.symm, rfl⟩, ?_⟩
      have hs_eq : s.filter (· ∈ L₂ x) = {x, partner x} := by
        ext z
        constructor
        · intro hz
          obtain ⟨hzs, hzL⟩ := mem_filter.mp hz
          rcases mem_union.mp (hpart hzs) with hzSO | hzSing
          · rcases mem_union.mp hzSO with hzS₀ | hzO
            · exact (hL₂_inter x hx₂) ▸ mem_filter.mpr ⟨hzS₀, hzL⟩
            · exact (hnoO z hzO hzL).elim
          · exact (hSing_no_secant z hzSing x hxS (partner x) hpS hpx.symm hzL).elim
        · intro hz
          have hzS₀ : z ∈ S₀ := by
            rcases mem_insert.mp hz with hzx | hzp
            · rw [hzx]; exact hxS
            · rw [mem_singleton.mp hzp]; exact hpS
          have hzL : z ∈ L₂ x := (mem_filter.mp ((hL₂_inter x hx₂).symm ▸ hz)).2
          exact mem_filter.mpr ⟨hS₀_sub hzS₀, hzL⟩
      rw [hs_eq, card_pair hpx.symm]
    have hbad_le : (S₂ \ S₂_good).card ≤ 45 * K := by
      have hsub : S₂ \ S₂_good ⊆ O_out.biUnion (fun o => S₂.filter (fun x => o ∈ L₂ x)) := by
        intro x hx
        obtain ⟨hx₂, hnotg⟩ := mem_sdiff.mp hx
        simp only [S₂_good, mem_filter, not_and, not_forall, not_not] at hnotg
        obtain ⟨o, ho, hoL⟩ := hnotg hx₂
        exact mem_biUnion.mpr ⟨o, ho, mem_filter.mpr ⟨hx₂, hoL⟩⟩
      calc (S₂ \ S₂_good).card
          ≤ (O_out.biUnion (fun o => S₂.filter (fun x => o ∈ L₂ x))).card := card_le_card hsub
        _ ≤ ∑ o ∈ O_out, (S₂.filter (fun x => o ∈ L₂ x)).card := card_biUnion_le
        _ ≤ ∑ _o ∈ O_out, 45 := by
          refine sum_le_sum fun o ho => ?_
          refine (card_le_card fun x hx => ?_).trans (htang o ho)
          obtain ⟨hx₂, hoL⟩ := mem_filter.mp hx
          obtain ⟨hpS, hφp, hpx⟩ := hpartner x hx₂
          refine mem_filter.mpr ⟨(mem_filter.mp hx₂).1, partner x, hpS, hpx, ?_, hoL⟩
          rw [hφp, add_neg_cancel]
        _ = O_out.card * 45 := by simp
        _ ≤ 45 * K := by linarith
    have hS₂_split : S₂.card = S₂_good.card + (S₂ \ S₂_good).card := by
      rw [add_comm, card_sdiff_add_card_eq_card (filter_subset _ _)]
    omega
  exact arith_combine hs_le hm_ge hbad hE_eq hP₁_bound hS₂_part hS₂_bound h3

/- ## Section 2: Lines, Singular Points, Polar Polynomial, and Bezout Bound -/

lemma eval_aeval_mv {R σ τ : Type*} [CommSemiring R]
    (f : σ → MvPolynomial τ R) (v : τ → R) (P : MvPolynomial σ R) :
    MvPolynomial.eval v (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval v (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp only [aeval_C, MvPolynomial.algebraMap_eq, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, eval_X, hp]

lemma monomial_fin2_eq {R : Type*} [CommSemiring R] (d : Fin 2 →₀ ℕ) (r : R) :
    monomial d r = C r * X (0 : Fin 2) ^ d 0 * X (1 : Fin 2) ^ d 1 := by
  rw [monomial_eq, mul_assoc]
  congr 1
  change ∏ i ∈ d.support, (X i : MvPolynomial (Fin 2) R) ^ d i = _
  have hfin : ∏ i : Fin 2, (X i : MvPolynomial (Fin 2) R) ^ d i =
      ∏ i ∈ d.support, (X i : MvPolynomial (Fin 2) R) ^ d i := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp [Finsupp.notMem_support_iff.mp hi]
  rw [← hfin, Fin.prod_univ_two]

lemma monomial_fin3_eq {R : Type*} [CommSemiring R] (d : Fin 3 →₀ ℕ) (r : R) :
    monomial d r = C r * X (0 : Fin 3) ^ d 0 * X (1 : Fin 3) ^ d 1 * X (2 : Fin 3) ^ d 2 := by
  rw [monomial_eq, mul_assoc, mul_assoc]
  congr 1
  change ∏ i ∈ d.support, (X i : MvPolynomial (Fin 3) R) ^ d i = _
  have hfin : ∏ i : Fin 3, (X i : MvPolynomial (Fin 3) R) ^ d i =
      ∏ i ∈ d.support, (X i : MvPolynomial (Fin 3) R) ^ d i := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    simp [Finsupp.notMem_support_iff.mp hi]
  rw [← hfin, Fin.prod_univ_three, mul_assoc]

noncomputable def linePoly (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) : Polynomial ℝ :=
  MvPolynomial.aeval (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P

lemma eval_linePoly (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) (t : ℝ) :
    Polynomial.eval t (linePoly P a v) = MvPolynomial.eval (fun i => a i + t * v i) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [linePoly]
  | add p q hp hq =>
    simp only [linePoly, map_add, Polynomial.eval_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    simp only [linePoly, map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X]
    change Polynomial.eval t (linePoly p a v) * _ = _
    rw [hp]; ring

lemma natDegree_linePoly_le (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) :
    (linePoly P a v).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, linePoly, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  dsimp only [Function.comp_apply]
  rw [monomial_fin2_eq, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one]
  have hlin : ∀ i : Fin 2, (Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X).natDegree ≤ 1 := by
    intro i
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have h0 : ((Polynomial.C (a 0) + Polynomial.C (v 0) * Polynomial.X) ^ d 0).natDegree ≤ d 0 :=
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (hlin 0)).trans_eq (mul_one _))
  have h1 : ((Polynomial.C (a 1) + Polynomial.C (v 1) * Polynomial.X) ^ d 1).natDegree ≤ d 1 :=
    Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (hlin 1)).trans_eq (mul_one _))
  have hm : (Polynomial.C (P.coeff d) * (Polynomial.C (a 0) + Polynomial.C (v 0) * Polynomial.X) ^ d 0 *
      (Polynomial.C (a 1) + Polynomial.C (v 1) * Polynomial.X) ^ d 1).natDegree ≤ d 0 + d 1 := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have hm1 := Polynomial.natDegree_C_mul_le (P.coeff d) ((Polynomial.C (a 0) + Polynomial.C (v 0) * Polynomial.X) ^ d 0)
    omega
  have htd := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_two] at htd
  omega

lemma derivative_linePoly_eval (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) (t : ℝ) :
    Polynomial.eval t (Polynomial.derivative (linePoly P a v)) =
      v 0 * MvPolynomial.eval (fun i => a i + t * v i) (pderiv 0 P) +
      v 1 * MvPolynomial.eval (fun i => a i + t * v i) (pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [linePoly]
  | add p q hp hq =>
    simp only [linePoly, map_add, Polynomial.eval_add]
    change Polynomial.eval t (Polynomial.derivative (linePoly p a v)) +
      Polynomial.eval t (Polynomial.derivative (linePoly q a v)) = _
    rw [hp, hq]; ring
  | mul_X p i hp =>
    have hmul : linePoly (p * X i) a v =
        linePoly p a v * (Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) := by
      simp [linePoly]
    rw [hmul, Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_C,
      zero_add, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      hp, eval_linePoly, pderiv_mul, map_add, map_mul, eval_X]
    fin_cases i <;> simp <;> ring

lemma linePoly_ne_zero_of_irreducible {P : MvPolynomial (Fin 2) ℝ}
    (hP_irr : Irreducible P) (hP_deg : P.totalDegree = 3)
    (a v : ℝ²) (hv : v ≠ 0) : linePoly P a v ≠ 0 := by
  intro hzero
  have hv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv; ext i; fin_cases i <;> simp [h.1, h.2]
    rcases hne with h0 | h1 <;> positivity
  set n2 : ℝ := v 0 ^ 2 + v 1 ^ 2
  have hn2 : n2 ≠ 0 := ne_of_gt hv_pos
  let f : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i =>
    if i = 0 then C (a 0) + C (v 0) * X 0 - C (v 1) * X 1
    else C (a 1) + C (v 1) * X 0 + C (v 0) * X 1
  let g : Fin 2 → MvPolynomial (Fin 2) ℝ := fun i =>
    if i = 0 then C (v 0 / n2) * (X 0 - C (a 0)) + C (v 1 / n2) * (X 1 - C (a 1))
    else C (-v 1 / n2) * (X 0 - C (a 0)) + C (v 0 / n2) * (X 1 - C (a 1))
  have hfg : ∀ i : Fin 2, MvPolynomial.aeval f (g i) = X i := by
    intro i
    fin_cases i
    · change MvPolynomial.aeval f (g 0) = X 0
      simp only [g, ↓reduceIte]
      simp only [map_add, map_sub, map_mul, aeval_X, aeval_C, MvPolynomial.algebraMap_eq,
        f, ↓reduceIte, one_ne_zero]
      have h1 : C (v 0 / n2) * C (v 0) + C (v 1 / n2) * C (v 1) = (1 : MvPolynomial (Fin 2) ℝ) := by
        rw [← map_mul, ← map_mul, ← map_add]
        have : v 0 / n2 * v 0 + v 1 / n2 * v 1 = 1 := by field_simp [hn2]; simp [n2]
        rw [this, map_one]
      have h2 : C (v 1 / n2) * C (v 0) - C (v 0 / n2) * C (v 1) = (0 : MvPolynomial (Fin 2) ℝ) := by
        rw [← map_mul, ← map_mul, ← map_sub]
        have : v 1 / n2 * v 0 - v 0 / n2 * v 1 = 0 := by field_simp [hn2]; ring
        rw [this, map_zero]
      linear_combination X 0 * h1 + X 1 * h2
    · change MvPolynomial.aeval f (g 1) = X 1
      simp only [g, one_ne_zero, ↓reduceIte]
      simp only [map_add, map_sub, map_mul, aeval_X, aeval_C, MvPolynomial.algebraMap_eq,
        f, ↓reduceIte, one_ne_zero]
      have h1 : C (v 0 / n2) * C (v 0) - C (-v 1 / n2) * C (v 1) = (1 : MvPolynomial (Fin 2) ℝ) := by
        rw [← map_mul, ← map_mul, ← map_sub]
        have : v 0 / n2 * v 0 - (-v 1 / n2) * v 1 = 1 := by field_simp [hn2]; simp [n2]
        rw [this, map_one]
      have h2 : C (-v 1 / n2) * C (v 0) + C (v 0 / n2) * C (v 1) = (0 : MvPolynomial (Fin 2) ℝ) := by
        rw [← map_mul, ← map_mul, ← map_add]
        have : (-v 1 / n2) * v 0 + v 0 / n2 * v 1 = 0 := by field_simp [hn2]; ring
        rw [this, map_zero]
      linear_combination X 1 * h1 + X 0 * h2
  have hgf : ∀ i : Fin 2, MvPolynomial.aeval g (f i) = X i := by
    intro i
    fin_cases i
    · change MvPolynomial.aeval g (f 0) = X 0
      simp only [f, ↓reduceIte]
      simp only [map_add, map_sub, map_mul, aeval_X, aeval_C, MvPolynomial.algebraMap_eq,
        g, ↓reduceIte, one_ne_zero]
      have h1 : C (v 0) * C (v 0 / n2) - C (v 1) * C (-v 1 / n2) = (1 : MvPolynomial (Fin 2) ℝ) := by
        rw [← map_mul, ← map_mul, ← map_sub]
        have : v 0 * (v 0 / n2) - v 1 * (-v 1 / n2) = 1 := by field_simp [hn2]; simp [n2]
        rw [this, map_one]
      have h2 : C (v 0) * C (v 1 / n2) - C (v 1) * C (v 0 / n2) = (0 : MvPolynomial (Fin 2) ℝ) := by
        rw [← map_mul, ← map_mul, ← map_sub]
        have : v 0 * (v 1 / n2) - v 1 * (v 0 / n2) = 0 := by field_simp [hn2]; ring
        rw [this, map_zero]
      linear_combination (X 0 - C (a 0)) * h1 + (X 1 - C (a 1)) * h2
    · change MvPolynomial.aeval g (f 1) = X 1
      simp only [f, one_ne_zero, ↓reduceIte]
      simp only [map_add, map_mul, aeval_X, aeval_C, MvPolynomial.algebraMap_eq,
        g, ↓reduceIte, one_ne_zero]
      have h1 : C (v 1) * C (v 1 / n2) + C (v 0) * C (v 0 / n2) = (1 : MvPolynomial (Fin 2) ℝ) := by
        rw [← map_mul, ← map_mul, ← map_add]
        have : v 1 * (v 1 / n2) + v 0 * (v 0 / n2) = 1 := by field_simp [hn2]; simp [n2]; ring
        rw [this, map_one]
      have h2 : C (v 1) * C (v 0 / n2) + C (v 0) * C (-v 1 / n2) = (0 : MvPolynomial (Fin 2) ℝ) := by
        rw [← map_mul, ← map_mul, ← map_add]
        have : v 1 * (v 0 / n2) + v 0 * (-v 1 / n2) = 0 := by field_simp [hn2]; ring
        rw [this, map_zero]
      linear_combination (X 1 - C (a 1)) * h1 + (X 0 - C (a 0)) * h2
  let Φ : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    AlgEquiv.ofAlgHom (MvPolynomial.aeval f) (MvPolynomial.aeval g)
      (by apply MvPolynomial.algHom_ext; intro i; simpa using hfg i)
      (by apply MvPolynomial.algHom_ext; intro i; simpa using hgf i)
  let Q : MvPolynomial (Fin 2) ℝ := Φ P
  let evalX0 : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else 0)
  have hevalX0 : ∀ R : MvPolynomial (Fin 2) ℝ, ∀ t : ℝ,
      Polynomial.eval t (evalX0 R) = MvPolynomial.eval ![t, 0] R := by
    intro R t
    induction R using MvPolynomial.induction_on with
    | C r => simp [evalX0]
    | add p₁ p₂ hp₁ hp₂ => simp [evalX0, hp₁, hp₂]
    | mul_X p₁ i hp₁ =>
      fin_cases i <;> simp [evalX0, hp₁]
  have hq₀_eval : ∀ t : ℝ, Polynomial.eval t (evalX0 Q) = 0 := by
    intro t
    rw [hevalX0 Q t]
    have h2 : MvPolynomial.eval ![t, 0] Q = MvPolynomial.eval (fun i => a i + t * v i) P := by
      change MvPolynomial.eval ![t, 0] (MvPolynomial.aeval f P) = _
      rw [eval_aeval_mv]
      have hfun : (fun i : Fin 2 => MvPolynomial.eval ![t, 0] (f i)) = (fun i => a i + t * v i) := by
        funext i
        fin_cases i <;> simp [f] <;> ring
      rw [hfun]
    rw [h2, ← eval_linePoly P a v t, hzero, Polynomial.eval_zero]
  have hq₀_zero : evalX0 Q = 0 := by
    by_contra hne
    have hfin : (Set.univ : Set ℝ).Finite := by
      refine ((evalX0 Q).roots.toFinset.finite_toSet).subset fun t _ => ?_
      simp [Polynomial.mem_roots hne, Polynomial.IsRoot, hq₀_eval t]
    exact Set.infinite_univ hfin
  have hQ_coeff : ∀ d : Fin 2 →₀ ℕ, d 1 = 0 → Q.coeff d = 0 := by
    intro d hd1
    have hcd : (evalX0 Q).coeff (d 0) = Q.coeff d := by
      rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ e ∈ Q.support,
          (evalX0 (monomial e (Q.coeff e))).coeff (d 0) = if e = d then Q.coeff d else 0 := by
        intro e _
        rw [monomial_fin2_eq, map_mul, map_mul, map_pow, map_pow]
        simp only [evalX0, aeval_C, aeval_X, ↓reduceIte, one_ne_zero, Algebra.algebraMap_eq_smul_one,
          Polynomial.smul_eq_C_mul, mul_one]
        by_cases h1 : e 1 = 0
        · simp only [h1, pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow]
          by_cases h0 : d 0 = e 0
          · have hed : e = d := by ext i; fin_cases i <;> simp [h0, h1, hd1]
            simp [h0, hed]
          · have hed : e ≠ d := fun h => h0 (by rw [h])
            simp [h0, hed]
        · have hed : e ≠ d := fun h => h1 (h ▸ hd1)
          simp [zero_pow h1, hed]
      rw [Finset.sum_congr rfl hterm]
      by_cases hd : d ∈ Q.support
      · simp [hd]
      · simp [MvPolynomial.notMem_support_iff.mp hd]
    rw [← hcd, hq₀_zero, Polynomial.coeff_zero]
  have hXdvd : X (1 : Fin 2) ∣ Q := by
    let R : MvPolynomial (Fin 2) ℝ := ∑ d ∈ Q.support, monomial (d - Finsupp.single 1 1) (Q.coeff d)
    refine ⟨R, ?_⟩
    rw [Q.as_sum, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d 1 := by
      by_contra h
      have h0 : d 1 = 0 := by omega
      exact (MvPolynomial.mem_support_iff.mp hd) (hQ_coeff d h0)
    have hle : Finsupp.single (1 : Fin 2) 1 ≤ d := by
      intro i; fin_cases i
      · simp
      · simp [hd1]
    rw [X, monomial_mul, one_mul, add_comm, tsub_add_cancel_of_le hle]
  rcases hXdvd with ⟨R, hQR⟩
  have hPfac : P = Φ.symm (X 1) * Φ.symm R := by
    have := congrArg Φ.symm hQR
    simpa [Q] using this
  have hL_not_unit : ¬ IsUnit (Φ.symm (X 1)) := by
    intro hu
    have hc : Φ.symm (X 1) = C (MvPolynomial.coeff 0 (Φ.symm (X 1))) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have hval1 : MvPolynomial.eval (fun i => a i) (Φ.symm (X 1)) = 0 := by
      change MvPolynomial.eval (fun i => a i) (MvPolynomial.aeval g (X 1)) = 0
      simp [g]
    have hval2 : MvPolynomial.eval ![a 0 - v 1, a 1 + v 0] (Φ.symm (X 1)) = 1 := by
      change MvPolynomial.eval ![a 0 - v 1, a 1 + v 0] (MvPolynomial.aeval g (X 1)) = 1
      simp only [aeval_X, g, one_ne_zero, ↓reduceIte, map_add, map_mul, map_sub, eval_C, eval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hn2]
      simp [n2]; ring
    have hc1 := congrArg (MvPolynomial.eval (fun i => a i)) hc
    have hc2 := congrArg (MvPolynomial.eval ![a 0 - v 1, a 1 + v 0]) hc
    simp only [eval_C] at hc1 hc2
    linarith
  have hR_not_unit : ¬ IsUnit (Φ.symm R) := by
    intro hu
    have hRdeg : (Φ.symm R).totalDegree = 0 :=
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have hLdeg : (Φ.symm (X 1)).totalDegree ≤ 1 := by
      change (MvPolynomial.aeval g (X 1)).totalDegree ≤ 1
      simp only [aeval_X, g, one_ne_zero, ↓reduceIte]
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        have h1 : (C (-v 1 / n2) : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := totalDegree_C _
        have h2 : (X (0 : Fin 2) - C (a 0) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
        omega
      · refine (totalDegree_mul _ _).trans ?_
        have h1 : (C (v 0 / n2) : MvPolynomial (Fin 2) ℝ).totalDegree = 0 := totalDegree_C _
        have h2 : (X (1 : Fin 2) - C (a 1) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le (by simp) (by simp))
        omega
    have hPdeg' : P.totalDegree ≤ 1 := by
      rw [hPfac]
      exact (totalDegree_mul _ _).trans (by omega)
    omega
  rcases hP_irr.isUnit_or_isUnit hPfac with hu | hu
  · exact hL_not_unit hu
  · exact hR_not_unit hu

def isSingular (P : MvPolynomial (Fin 2) ℝ) (q : ℝ²) : Prop :=
  MvPolynomial.eval (fun i => q i) P = 0 ∧
  MvPolynomial.eval (fun i => q i) (pderiv 0 P) = 0 ∧
  MvPolynomial.eval (fun i => q i) (pderiv 1 P) = 0

lemma rootMultiplicity_ge_two {f : Polynomial ℝ} (hf : f ≠ 0) {r : ℝ}
    (h0 : f.eval r = 0) (h1 : f.derivative.eval r = 0) : 2 ≤ f.rootMultiplicity r := by
  rw [Polynomial.le_rootMultiplicity_iff hf]
  obtain ⟨g, hg⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  have hd : f.derivative = g + (Polynomial.X - Polynomial.C r) * g.derivative := by
    rw [hg, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
  have hg0 : g.eval r = 0 := by
    have := congrArg (Polynomial.eval r) hd
    simp [h1] at this
    exact this.symm
  obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hg0
  exact ⟨h, by rw [hg, hh]; ring⟩

lemma not_mem_line_of_singular {P : MvPolynomial (Fin 2) ℝ}
    (hP_irr : Irreducible P) (hP_deg : P.totalDegree = 3)
    {q x y : ℝ²} (hq : isSingular P q)
    (hx : MvPolynomial.eval (fun i => x i) P = 0)
    (hy : MvPolynomial.eval (fun i => y i) P = 0)
    (hxy : x ≠ y) (hqx : q ≠ x) (hqy : q ≠ y) :
    q ∉ line[ℝ, x, y] := by
  intro hmem
  have hy_line : y ∈ line[ℝ, q, x] := by
    have heq : line[ℝ, q, x] = line[ℝ, x, y] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hmem (left_mem_affineSpan_pair ℝ x y) hqx
    rw [heq]
    exact right_mem_affineSpan_pair ℝ x y
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy_line
  have hyt : ∀ i : Fin 2, q i + t * (x - q) i = y i := by
    intro i
    have := congrArg (fun p : ℝ² => p i) ht
    simp only [AffineMap.lineMap_apply, PiLp.sub_apply] at this ⊢
    change t * (x i - q i) + q i = y i at this
    linarith
  have ht0 : t ≠ 0 := by
    intro h0; apply hqy; rw [← ht, h0, AffineMap.lineMap_apply_zero]
  have ht1 : t ≠ 1 := by
    intro h1; apply hxy; rw [← ht, h1, AffineMap.lineMap_apply_one]
  let f := linePoly P q (x - q)
  have hf_ne : f ≠ 0 := linePoly_ne_zero_of_irreducible hP_irr hP_deg q (x - q) (sub_ne_zero.mpr hqx.symm)
  have hf_deg : f.natDegree ≤ 3 := (natDegree_linePoly_le P q (x - q)).trans (by omega)
  have h0 : f.eval 0 = 0 := by simpa [f, eval_linePoly] using hq.1
  have hd0 : f.derivative.eval 0 = 0 := by
    simp [f, derivative_linePoly_eval, hq.2.1, hq.2.2]
  have h1 : f.eval 1 = 0 := by
    have : (fun i : Fin 2 => q i + 1 * (x - q) i) = (fun i => x i) := by ext i; simp
    simpa [f, eval_linePoly, this] using hx
  have ht_eval : f.eval t = 0 := by
    rw [show f = linePoly P q (x - q) from rfl, eval_linePoly]
    have hfun : (fun i : Fin 2 => q i + t * (x - q) i) = (fun i => y i) := funext hyt
    rw [hfun]; exact hy
  have hm0 : 2 ≤ f.rootMultiplicity 0 := rootMultiplicity_ge_two hf_ne h0 hd0
  have hm1 : 1 ≤ f.rootMultiplicity 1 := (Polynomial.rootMultiplicity_pos hf_ne).mpr h1
  have hmt : 1 ≤ f.rootMultiplicity t := (Polynomial.rootMultiplicity_pos hf_ne).mpr ht_eval
  have hsub : (0 ::ₘ 0 ::ₘ 1 ::ₘ t ::ₘ (0 : Multiset ℝ)) ≤ f.roots := by
    rw [Multiset.le_iff_count]
    intro r
    simp only [Polynomial.count_roots]
    by_cases hr0 : r = 0
    · subst hr0; simp [ht0.symm]; omega
    by_cases hr1 : r = 1
    · subst hr1; simp [hr0, ht1.symm]; omega
    by_cases hrt : r = t
    · subst hrt; simp [hr0, hr1]; omega
    simp [hr0, hr1, hrt]
  have hcard : 4 ≤ f.roots.card := by
    have := Multiset.card_le_card hsub
    simpa using this
  have hle := Polynomial.card_roots' f
  omega

lemma card_singular_le_one {P : MvPolynomial (Fin 2) ℝ}
    (hP_irr : Irreducible P) (hP_deg : P.totalDegree = 3)
    (s : Finset ℝ²) (hs : ∀ q ∈ s, isSingular P q) : s.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
  by_contra hne
  let f := linePoly P q₁ (q₂ - q₁)
  have hf_ne : f ≠ 0 :=
    linePoly_ne_zero_of_irreducible hP_irr hP_deg q₁ (q₂ - q₁) (sub_ne_zero.mpr (Ne.symm hne))
  have hf_deg : f.natDegree ≤ 3 := (natDegree_linePoly_le P q₁ (q₂ - q₁)).trans (by omega)
  have hq₁s := hs q₁ hq₁
  have hq₂s := hs q₂ hq₂
  have h0 : f.eval 0 = 0 := by simpa [f, eval_linePoly] using hq₁s.1
  have hd0 : f.derivative.eval 0 = 0 := by
    simp [f, derivative_linePoly_eval, hq₁s.2.1, hq₁s.2.2]
  have h1_fun : (fun i : Fin 2 => q₁ i + 1 * (q₂ - q₁) i) = (fun i => q₂ i) := by ext i; simp
  have h1 : f.eval 1 = 0 := by simpa [f, eval_linePoly, h1_fun] using hq₂s.1
  have hd1 : f.derivative.eval 1 = 0 := by
    rw [show f = linePoly P q₁ (q₂ - q₁) from rfl, derivative_linePoly_eval, h1_fun]
    simp [hq₂s.2.1, hq₂s.2.2]
  have hm0 : 2 ≤ f.rootMultiplicity 0 := rootMultiplicity_ge_two hf_ne h0 hd0
  have hm1 : 2 ≤ f.rootMultiplicity 1 := rootMultiplicity_ge_two hf_ne h1 hd1
  have hsub : (0 ::ₘ 0 ::ₘ 1 ::ₘ 1 ::ₘ (0 : Multiset ℝ)) ≤ f.roots := by
    rw [Multiset.le_iff_count]
    intro r
    simp only [Polynomial.count_roots]
    by_cases hr0 : r = 0
    · subst hr0; simp; omega
    by_cases hr1 : r = 1
    · subst hr1; simp [hr0]; omega
    simp [hr0, hr1]
  have hcard : 4 ≤ f.roots.card := by
    have := Multiset.card_le_card hsub
    simpa using this
  have hle := Polynomial.card_roots' f
  omega

/-- Bivariate conversion `ℝ[X₀, X₁] ≃ₐ[ℝ] ℝ[X₁][X₀]`. -/
noncomputable def toBiv : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] Polynomial (Polynomial ℝ) :=
  (MvPolynomial.finSuccEquiv ℝ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)))

lemma toBiv_X_zero : toBiv (X (0 : Fin 2)) = Polynomial.X := by
  simp [toBiv, MvPolynomial.finSuccEquiv_X_zero]

lemma toBiv_X_one : toBiv (X (1 : Fin 2)) = Polynomial.C Polynomial.X := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom
    ((MvPolynomial.finSuccEquiv ℝ 1) (X (0 : Fin 1).succ)) = Polynomial.C Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  congr 1
  simp [MvPolynomial.uniqueAlgEquiv]

lemma toBiv_C (r : ℝ) : toBiv (C r) = Polynomial.C (Polynomial.C r) := by
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)).toRingHom
    ((MvPolynomial.finSuccEquiv ℝ 1) (C r)) = Polynomial.C (Polynomial.C r)
  simp [MvPolynomial.finSuccEquiv_apply, MvPolynomial.uniqueAlgEquiv]

lemma toBiv_eval (F : MvPolynomial (Fin 2) ℝ) (u v : ℝ) :
    Polynomial.eval u ((toBiv F).map (Polynomial.evalRingHom v)) = MvPolynomial.eval ![u, v] F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [toBiv_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp [toBiv_X_zero, hp]
    · simp [toBiv_X_one, hp]

lemma toBiv_monomial (d : Fin 2 →₀ ℕ) (r : ℝ) :
    toBiv (monomial d r) = Polynomial.C (Polynomial.C r * Polynomial.X ^ d 1) * Polynomial.X ^ d 0 := by
  rw [monomial_fin2_eq, map_mul, map_mul, map_pow, map_pow, toBiv_C, toBiv_X_zero, toBiv_X_one]
  simp only [map_mul, map_pow]
  ring

lemma toBiv_coeff_natDegree_le (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    ((toBiv F).coeff k).natDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  dsimp only [Function.comp_apply]
  rw [toBiv_monomial, Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_X_pow_le _).trans ?_
    have htd := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_two] at htd
    omega
  · simp

lemma toBiv_natDegree_le (F : MvPolynomial (Fin 2) ℝ) :
    (toBiv F).natDegree ≤ F.totalDegree := by
  conv_lhs => rw [F.as_sum, map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  dsimp only [Function.comp_apply]
  rw [toBiv_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_X_pow_le _).trans ?_
  have htd := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_two] at htd
  omega

lemma card_common_zeros_le_45 {P Q : MvPolynomial (Fin 2) ℝ}
    (hP_irr : Irreducible P) (hP_deg : P.totalDegree = 3)
    (hQ_ne : Q ≠ 0) (hQ_deg : Q.totalDegree ≤ 2)
    (S : Finset ℝ²)
    (hS : ∀ x ∈ S, MvPolynomial.eval (fun i => x i) P = 0 ∧ MvPolynomial.eval (fun i => x i) Q = 0) :
    S.card ≤ 45 := by
  let h : Polynomial ℝ :=
    ∑ d ∈ P.support.filter (fun d => d 0 + d 1 = 3), Polynomial.C (P.coeff d) * Polynomial.X ^ d 1
  have hh_ne : h ≠ 0 := by
    obtain ⟨d₀, hd₀, hd₀_sum⟩ : ∃ d₀ ∈ P.support, d₀ 0 + d₀ 1 = 3 := by
      have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP_irr.ne_zero
      obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun d : Fin 2 →₀ ℕ => d.sum fun _ e => e)
      refine ⟨d₀, hd₀, ?_⟩
      have htd : P.totalDegree = P.support.sup' hne (fun d : Fin 2 →₀ ℕ => d.sum fun _ e => e) := by
        rw [MvPolynomial.totalDegree, Finset.sup'_eq_sup]
      have hsum : d₀.sum (fun _ e => e) = d₀ 0 + d₀ 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    intro hh0
    have hcoeff : h.coeff (d₀ 1) = P.coeff d₀ := by
      rw [Polynomial.finsetSum_coeff]
      have hterm : ∀ d ∈ P.support.filter (fun d => d 0 + d 1 = 3),
          (Polynomial.C (P.coeff d) * Polynomial.X ^ d 1).coeff (d₀ 1) =
          if d = d₀ then P.coeff d₀ else 0 := by
        intro d hd
        have hd_sum : d 0 + d 1 = 3 := (mem_filter.mp hd).2
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases h1 : d₀ 1 = d 1
        · have heq : d = d₀ := by ext i; match i with | 0 => omega | 1 => omega
          simp [h1, heq]
        · have hne : d ≠ d₀ := fun he => h1 (by rw [he])
          simp [h1, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem : d₀ ∈ P.support.filter (fun d => d 0 + d 1 = 3) := mem_filter.mpr ⟨hd₀, hd₀_sum⟩
      simp [hmem]
    rw [hh0, Polynomial.coeff_zero] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hd₀) hcoeff.symm
  obtain ⟨c, hc⟩ : ∃ c : ℝ, h.eval c ≠ 0 := by
    by_contra hall
    push Not at hall
    have hfin : (Set.univ : Set ℝ).Finite := by
      refine (h.roots.toFinset.finite_toSet).subset fun t _ => ?_
      simp [Polynomial.mem_roots hh_ne, Polynomial.IsRoot, hall t]
    exact Set.infinite_univ hfin
  set a : ℝ := h.eval c
  have ha : a ≠ 0 := hc
  let Sc : MvPolynomial (Fin 2) ℝ ≃ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval ![X (0 : Fin 2), X (1 : Fin 2) + C c * X (0 : Fin 2)])
      (MvPolynomial.aeval ![X (0 : Fin 2), X (1 : Fin 2) - C c * X (0 : Fin 2)])
      (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
      (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp)
  have hSc_deg : ∀ F : MvPolynomial (Fin 2) ℝ, (Sc F).totalDegree ≤ F.totalDegree := by
    intro F
    conv_lhs => rw [F.as_sum, map_sum]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    refine Finset.sup_le fun d hd => ?_
    rw [monomial_fin2_eq, map_mul, map_mul, map_pow, map_pow]
    have hc0 : (Sc (C (F.coeff d))).totalDegree = 0 := by simp [Sc]
    have hX0 : (Sc (X (0 : Fin 2))).totalDegree ≤ 1 := by simp [Sc]
    have hX1 : (Sc (X (1 : Fin 2))).totalDegree ≤ 1 := by
      simp only [Sc, AlgEquiv.ofAlgHom_apply, aeval_X, Matrix.cons_val_one]
      refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (totalDegree_mul _ _).trans (by simp)
    have hp0 : (Sc (X (0 : Fin 2)) ^ d 0).totalDegree ≤ d 0 :=
      (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hX0).trans_eq (mul_one _))
    have hp1 : (Sc (X (1 : Fin 2)) ^ d 1).totalDegree ≤ d 1 :=
      (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hX1).trans_eq (mul_one _))
    have hm1 := totalDegree_mul (Sc (C (F.coeff d)) * Sc (X (0 : Fin 2)) ^ d 0) (Sc (X (1 : Fin 2)) ^ d 1)
    have hm2 := totalDegree_mul (Sc (C (F.coeff d))) (Sc (X (0 : Fin 2)) ^ d 0)
    have htd := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_two] at htd
    omega
  let P' : MvPolynomial (Fin 2) ℝ := C a⁻¹ * Sc P
  let Q' : MvPolynomial (Fin 2) ℝ := Sc Q
  have hP'_irr : Irreducible P' := by
    have hScP : Irreducible (Sc P) := (MulEquiv.irreducible_iff Sc.toMulEquiv).mpr hP_irr
    have hu : IsUnit (C a⁻¹ : MvPolynomial (Fin 2) ℝ) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero ha)).map MvPolynomial.C
    have hassoc : Associated (Sc P) P' := ⟨hu.unit, by simp [P', mul_comm]⟩
    exact hassoc.irreducible hScP
  have hP'_deg : P'.totalDegree ≤ 3 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hSc_deg P).trans (by omega)
  have hQ'_ne : Q' ≠ 0 := by intro h0; exact hQ_ne (Sc.injective (by simpa [Q'] using h0))
  have hQ'_deg : Q'.totalDegree ≤ 2 := (hSc_deg Q).trans hQ_deg
  let p : Polynomial (Polynomial ℝ) := toBiv P'
  let q : Polynomial (Polynomial ℝ) := toBiv Q'
  have hp_coeff3 : p.coeff 3 = 1 := by
    have hcoeff_Sc : (toBiv (Sc P)).coeff 3 = Polynomial.C a := by
      rw [P.as_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ d ∈ P.support,
          (toBiv (Sc (monomial d (P.coeff d)))).coeff 3 =
            if d 0 + d 1 = 3 then Polynomial.C (P.coeff d * c ^ d 1) else 0 := by
        intro d hd
        have hd_le : d 0 + d 1 ≤ 3 := by
          have := MvPolynomial.le_totalDegree hd
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
          omega
        have hmon : toBiv (Sc (monomial d (P.coeff d))) =
            Polynomial.C (Polynomial.C (P.coeff d)) * Polynomial.X ^ d 0 *
              (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X) ^ d 1 := by
          rw [monomial_fin2_eq, map_mul, map_mul, map_pow, map_pow, map_mul, map_mul,
            map_pow, map_pow]
          have h0 : toBiv (Sc (X (0 : Fin 2))) = Polynomial.X := by simp [Sc, toBiv_X_zero]
          have h1 : toBiv (Sc (X (1 : Fin 2))) =
              Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X := by
            simp [Sc, toBiv_X_zero, toBiv_X_one, toBiv_C]
          have hC : toBiv (Sc (C (P.coeff d))) = Polynomial.C (Polynomial.C (P.coeff d)) := by
            simp [Sc, toBiv_C]
          rw [h0, h1, hC]
        rw [hmon]
        by_cases hsum : d 0 + d 1 = 3
        · rw [if_pos hsum]
          rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
          have hsub : 3 - d 0 = d 1 := by omega
          have hle : d 0 ≤ 3 := by omega
          rw [if_pos hle, hsub]
          have hpow : ((Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X) ^ d 1).coeff (d 1) =
              (Polynomial.C c) ^ d 1 := by
            rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
            have hbt : ∀ k ∈ Finset.range (d 1 + 1),
                ((Polynomial.C (Polynomial.C c) * Polynomial.X) ^ k *
                  (Polynomial.C Polynomial.X) ^ (d 1 - k) * (((d 1).choose k : ℕ) : Polynomial (Polynomial ℝ))).coeff (d 1) =
                if k = d 1 then Polynomial.C c ^ d 1 else 0 := by
              intro k hk
              have hc1 : Polynomial.C (Polynomial.C c) ^ k = Polynomial.C (Polynomial.C c ^ k) :=
                (Polynomial.C_pow).symm
              have hc2 : (Polynomial.C Polynomial.X : Polynomial (Polynomial ℝ)) ^ (d 1 - k) =
                  Polynomial.C (Polynomial.X ^ (d 1 - k)) := (Polynomial.C_pow).symm
              rw [mul_pow, hc1, hc2]
              have hcast : (((d 1).choose k : ℕ) : Polynomial (Polynomial ℝ)) =
                  Polynomial.C (((d 1).choose k : ℕ) : Polynomial ℝ) := by simp
              rw [hcast]
              have hr : Polynomial.C (Polynomial.C c ^ k) * Polynomial.X ^ k *
                  Polynomial.C (Polynomial.X ^ (d 1 - k)) * Polynomial.C (((d 1).choose k : ℕ) : Polynomial ℝ) =
                  Polynomial.C (Polynomial.C c ^ k * Polynomial.X ^ (d 1 - k) * (((d 1).choose k : ℕ) : Polynomial ℝ)) *
                    Polynomial.X ^ k := by
                simp only [map_mul]; ring
              rw [hr, Polynomial.coeff_C_mul_X_pow]
              by_cases hkd : d 1 = k
              · subst hkd; simp
              · have hne : k ≠ d 1 := Ne.symm hkd
                simp [hkd, hne]
            rw [Finset.sum_congr rfl hbt]
            simp
          rw [hpow, ← map_pow, ← map_mul]
        · rw [if_neg hsum]
          have hlt : (Polynomial.C (Polynomial.C (P.coeff d)) * Polynomial.X ^ d 0 *
              (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X) ^ d 1).natDegree < 3 := by
            refine (Polynomial.natDegree_mul_le).trans_lt ?_
            have h1 : (Polynomial.C (Polynomial.C (P.coeff d)) * Polynomial.X ^ d 0).natDegree ≤ d 0 :=
              (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)
            have h2 : ((Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X) ^ d 1).natDegree ≤ d 1 := by
              refine (Polynomial.natDegree_pow_le).trans ?_
              have hlin : (Polynomial.C Polynomial.X + Polynomial.C (Polynomial.C c) * Polynomial.X).natDegree ≤ 1 := by
                refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
                exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
              exact (Nat.mul_le_mul_left (d 1) hlin).trans_eq (mul_one _)
            omega
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← map_sum]
      congr 1
      simp only [a, h, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
    have hp_eq : p = Polynomial.C (Polynomial.C a⁻¹) * toBiv (Sc P) := by
      simp [p, P', toBiv_C]
    rw [hp_eq, Polynomial.coeff_C_mul, hcoeff_Sc, ← map_mul, inv_mul_cancel₀ ha, map_one]
  have hp_deg : p.natDegree = 3 := by
    have hle : p.natDegree ≤ 3 := (toBiv_natDegree_le P').trans hP'_deg
    have hge : 3 ≤ p.natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hp_coeff3]; exact one_ne_zero)
    omega
  have hp_monic : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_deg, hp_coeff3]
  have hp_irr : Irreducible p := (MulEquiv.irreducible_iff toBiv.toMulEquiv).mpr hP'_irr
  have hq_ne : q ≠ 0 := by intro h0; exact hQ'_ne (toBiv.injective (by simpa [q] using h0))
  have hq_deg : q.natDegree ≤ 2 := (toBiv_natDegree_le Q').trans hQ'_deg
  let shift : ℝ² → ℝ × ℝ := fun x => (x 0, x 1 - c * x 0)
  have hshift_inj : Set.InjOn shift (S : Set ℝ²) := by
    intro x _ y _ hxy
    simp only [shift, Prod.mk.injEq] at hxy
    have h1 : x 1 = y 1 := by
      have h2 := hxy.2
      rw [hxy.1] at h2
      linarith
    ext i; fin_cases i
    · exact hxy.1
    · exact h1
  have hshift_root : ∀ x ∈ S,
      Polynomial.eval (shift x).1 (p.map (Polynomial.evalRingHom (shift x).2)) = 0 ∧
      Polynomial.eval (shift x).1 (q.map (Polynomial.evalRingHom (shift x).2)) = 0 := by
    intro x hx
    have hPQ := hS x hx
    have hSc_eval : ∀ F : MvPolynomial (Fin 2) ℝ,
        MvPolynomial.eval ![(shift x).1, (shift x).2] (Sc F) = MvPolynomial.eval (fun i => x i) F := by
      intro F
      change MvPolynomial.eval ![(shift x).1, (shift x).2] (MvPolynomial.aeval _ F) = _
      rw [eval_aeval_mv]
      have hfun : (fun i : Fin 2 => MvPolynomial.eval ![(shift x).1, (shift x).2]
          (![X (0 : Fin 2), X (1 : Fin 2) + C c * X (0 : Fin 2)] i)) = (fun i => x i) := by
        funext i; fin_cases i
        · simp [shift]
        · simp [shift]
      rw [hfun]
    constructor
    · rw [toBiv_eval P' (shift x).1 (shift x).2]
      simp only [P', map_mul, eval_C, hSc_eval P, hPQ.1, mul_zero]
    · rw [toBiv_eval Q' (shift x).1 (shift x).2, hSc_eval Q, hPQ.2]
  have hbound_of_r : ∀ r : Polynomial ℝ, r ≠ 0 → r.natDegree ≤ 15 →
      (∀ x ∈ S, r.eval (shift x).2 = 0) → S.card ≤ 45 := by
    intro r hr_ne hr_deg hr_van
    have hmaps : ∀ x ∈ S, (shift x).2 ∈ r.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hr_ne]
      exact hr_van x hx
    rw [card_eq_sum_card_fiberwise hmaps]
    calc ∑ v ∈ r.roots.toFinset, (S.filter (fun x => (shift x).2 = v)).card
        ≤ ∑ _v ∈ r.roots.toFinset, 3 := by
          refine sum_le_sum fun v _ => ?_
          let pv : Polynomial ℝ := p.map (Polynomial.evalRingHom v)
          have hpv_monic : pv.Monic := hp_monic.map (Polynomial.evalRingHom v)
          have hpv_ne : pv ≠ 0 := hpv_monic.ne_zero
          have hpv_deg : pv.natDegree = 3 := by
            rw [hp_monic.natDegree_map, hp_deg]
          calc (S.filter (fun x => (shift x).2 = v)).card
              ≤ pv.roots.toFinset.card := by
                refine card_le_card_of_injOn (fun x => (shift x).1) ?_ ?_
                · intro x hx
                  obtain ⟨hxS, hxv⟩ := mem_filter.mp hx
                  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpv_ne,
                    Polynomial.IsRoot]
                  simpa [pv, hxv] using (hshift_root x hxS).1
                · intro x₁ hx₁ x₂ hx₂ hu
                  have hv₁ : (shift x₁).2 = v := (mem_filter.mp hx₁).2
                  have hv₂ : (shift x₂).2 = v := (mem_filter.mp hx₂).2
                  exact hshift_inj (mem_filter.mp hx₁).1 (mem_filter.mp hx₂).1
                    (Prod.ext hu (hv₁.trans hv₂.symm))
            _ ≤ pv.roots.card := Multiset.toFinset_card_le _
            _ ≤ pv.natDegree := Polynomial.card_roots' _
            _ = 3 := hpv_deg
      _ = r.roots.toFinset.card * 3 := by simp
      _ ≤ r.roots.card * 3 := Nat.mul_le_mul_right 3 (Multiset.toFinset_card_le _)
      _ ≤ r.natDegree * 3 := Nat.mul_le_mul_right 3 (Polynomial.card_roots' _)
      _ ≤ 15 * 3 := Nat.mul_le_mul_right 3 hr_deg
  by_cases hq0 : q.natDegree = 0
  · obtain ⟨r, hr⟩ := Polynomial.natDegree_eq_zero.mp hq0
    have hr_ne : r ≠ 0 := by intro h0; apply hq_ne; rw [← hr, h0, map_zero]
    have hr_deg : r.natDegree ≤ 15 := by
      have h0 : r = q.coeff 0 := by rw [← hr]; simp
      rw [h0]
      exact (toBiv_coeff_natDegree_le Q' 0).trans (by omega)
    refine hbound_of_r r hr_ne hr_deg fun x hx => ?_
    have hqev := (hshift_root x hx).2
    rw [← hr, Polynomial.map_C, Polynomial.eval_C] at hqev
    exact hqev
  · let r : Polynomial ℝ := p.resultant q 3 q.natDegree
    have hr_ne : r ≠ 0 := by
      let K := FractionRing (Polynomial ℝ)
      let ι : Polynomial ℝ →+* K := algebraMap (Polynomial ℝ) K
      have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℝ) K
      have hpK_irr : Irreducible (p.map ι) :=
        (hp_monic.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hp_irr
      have hpK_deg : (p.map ι).natDegree = 3 := by
        rw [hp_monic.natDegree_map, hp_deg]
      have hqK_ne : q.map ι ≠ 0 := by
        intro h0
        exact hq_ne (Polynomial.map_injective ι hι_inj (by simpa using h0))
      have hqK_deg : (q.map ι).natDegree = q.natDegree :=
        Polynomial.natDegree_map_eq_of_injective hι_inj q
      have hnot_dvd : ¬ (p.map ι ∣ q.map ι) := by
        intro hdvd
        have hle := Polynomial.natDegree_le_of_dvd hdvd hqK_ne
        omega
      have hcop : IsCoprime (p.map ι) (q.map ι) :=
        (hpK_irr.coprime_iff_not_dvd).mpr hnot_dvd
      have hresK : (p.map ι).resultant (q.map ι) ≠ 0 :=
        Polynomial.resultant_ne_zero (p.map ι) (q.map ι) hcop
      have hmap : ι r = (p.map ι).resultant (q.map ι) := by
        show ι (p.resultant q 3 q.natDegree) =
          (p.map ι).resultant (q.map ι) (p.map ι).natDegree (q.map ι).natDegree
        rw [hpK_deg, hqK_deg]
        exact (Polynomial.resultant_map_map p q 3 q.natDegree ι).symm
      intro hr0
      rw [hr0, map_zero] at hmap
      exact hresK hmap.symm
    have hr_deg : r.natDegree ≤ 15 := by
      change (p.sylvester q 3 q.natDegree).det.natDegree ≤ 15
      rw [Matrix.det_apply]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun σ _ => ?_
      dsimp only [Function.comp_apply]
      rw [Units.smul_def, zsmul_eq_mul]
      refine (Polynomial.natDegree_mul_le).trans ?_
      have hsign : ((Equiv.Perm.sign σ : ℤ) : Polynomial ℝ).natDegree = 0 := by
        rw [← Polynomial.C_eq_intCast]; exact Polynomial.natDegree_C _
      rw [hsign, zero_add]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc ∑ i : Fin (3 + q.natDegree), (p.sylvester q 3 q.natDegree (σ i) i).natDegree
          ≤ ∑ _i : Fin (3 + q.natDegree), 3 := by
            refine sum_le_sum fun i _ => ?_
            simp only [Polynomial.sylvester, Matrix.of_apply]
            induction i using Fin.addCases with
            | left j₁ =>
              simp only [Fin.addCases_left]
              split_ifs
              · exact (toBiv_coeff_natDegree_le Q' _).trans (by omega)
              · simp
            | right j₁ =>
              simp only [Fin.addCases_right]
              split_ifs
              · exact (toBiv_coeff_natDegree_le P' _).trans hP'_deg
              · simp
        _ = (3 + q.natDegree) * 3 := by simp
        _ ≤ 15 := by omega
    have hr_van : ∀ x ∈ S, r.eval (shift x).2 = 0 := by
      obtain ⟨A, B, _, _, hAB⟩ :=
        Polynomial.exists_mul_add_mul_eq_C_resultant (m := 3) (n := q.natDegree) p q
          (le_of_eq hp_deg) le_rfl (Or.inl three_ne_zero)
      intro x hx
      have hmap := congrArg (Polynomial.map (Polynomial.evalRingHom (shift x).2)) hAB
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hmap
      have hev := congrArg (Polynomial.eval (shift x).1) hmap
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        (hshift_root x hx).1, (hshift_root x hx).2, zero_mul, add_zero] at hev
      exact hev.symm
    exact hbound_of_r r hr_ne hr_deg hr_van

noncomputable def polarPoly (P : MvPolynomial (Fin 2) ℝ) (o : ℝ²) : MvPolynomial (Fin 2) ℝ :=
  C (o 0) * pderiv 0 P + C (o 1) * pderiv 1 P + (C 3 * P - X 0 * pderiv 0 P - X 1 * pderiv 1 P)

lemma eval_polarPoly_self (P : MvPolynomial (Fin 2) ℝ) (o : ℝ²) :
    MvPolynomial.eval (fun i => o i) (polarPoly P o) = 3 * MvPolynomial.eval (fun i => o i) P := by
  simp only [polarPoly, map_add, map_sub, map_mul, eval_C, eval_X]
  ring

lemma polarPoly_ne_zero {P : MvPolynomial (Fin 2) ℝ} {o : ℝ²}
    (ho : MvPolynomial.eval (fun i => o i) P ≠ 0) : polarPoly P o ≠ 0 := by
  intro h0
  have := eval_polarPoly_self P o
  rw [h0, map_zero] at this
  exact ho (by linarith)

lemma pderiv_totalDegree_le (P : MvPolynomial (Fin 2) ℝ) (i : Fin 2) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  rw [pderiv_monomial]
  by_cases hdi : d i = 0
  · simp [hdi]
  · refine (totalDegree_monomial_le _ _).trans ?_
    let d' : Fin 2 →₀ ℕ := d - Finsupp.single i 1
    have hsum1 : d'.sum (fun _ e => e) = d' 0 + d' 1 := by
      rw [Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_two]
    have hsum2 : d.sum (fun _ e => e) = d 0 + d 1 := by
      rw [Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_two]
    have hle := MvPolynomial.le_totalDegree hd
    change d'.sum (fun _ e => e) ≤ P.totalDegree - 1
    rw [hsum1]
    rw [hsum2] at hle
    dsimp only [d']
    simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    fin_cases i <;> simp at hdi ⊢ <;> omega

lemma polarPoly_totalDegree_le_two {P : MvPolynomial (Fin 2) ℝ} (hP : P.totalDegree ≤ 3) (o : ℝ²) :
    (polarPoly P o).totalDegree ≤ 2 := by
  rw [polarPoly]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; have := pderiv_totalDegree_le P 0; omega)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; have := pderiv_totalDegree_le P 1; omega)
  · rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun d hd => ?_
    have hcoeff : ∀ F : MvPolynomial (Fin 2) ℝ,
        (C 3 * F - X 0 * pderiv 0 F - X 1 * pderiv 1 F).coeff d =
          (3 - (d 0 : ℝ) - (d 1 : ℝ)) * F.coeff d := by
      intro F
      rw [F.as_sum]
      simp only [mul_sum, map_sum, ← Finset.sum_sub_distrib, MvPolynomial.coeff_sum]
      have hterm : ∀ e ∈ F.support,
          (C 3 * monomial e (F.coeff e) - X 0 * pderiv 0 (monomial e (F.coeff e)) -
            X 1 * pderiv 1 (monomial e (F.coeff e))).coeff d =
            if e = d then (3 - (d 0 : ℝ) - (d 1 : ℝ)) * F.coeff d else 0 := by
        intro e _
        have hX0 : X (0 : Fin 2) * pderiv 0 (monomial e (F.coeff e)) =
            monomial e ((e 0 : ℝ) * F.coeff e) := by
          rw [pderiv_monomial]
          by_cases h0 : e 0 = 0
          · simp [h0]
          · rw [X, monomial_mul, one_mul, add_comm, tsub_add_cancel_of_le (by
              intro i; fin_cases i <;> simp; omega)]
            rw [mul_comm]
        have hX1 : X (1 : Fin 2) * pderiv 1 (monomial e (F.coeff e)) =
            monomial e ((e 1 : ℝ) * F.coeff e) := by
          rw [pderiv_monomial]
          by_cases h1 : e 1 = 0
          · simp [h1]
          · rw [X, monomial_mul, one_mul, add_comm, tsub_add_cancel_of_le (by
              intro i; fin_cases i <;> simp; omega)]
            rw [mul_comm]
        have hC3 : C (3 : ℝ) * monomial e (F.coeff e) = monomial e (3 * F.coeff e) := by
          rw [C_mul_monomial]
        rw [hC3, hX0, hX1, ← map_sub, ← map_sub, coeff_monomial]
        split_ifs with he
        · subst he; ring
        · rfl
      rw [Finset.sum_congr rfl hterm]
      by_cases hds : d ∈ F.support
      · simp [hds]
      · simp [hds, MvPolynomial.notMem_support_iff.mp hds]
    have hne : (3 - (d 0 : ℝ) - (d 1 : ℝ)) * P.coeff d ≠ 0 := by
      rw [← hcoeff P]
      exact MvPolynomial.mem_support_iff.mp hd
    have hdP : d ∈ P.support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)
    have h3 : (3 - (d 0 : ℝ) - (d 1 : ℝ)) ≠ 0 := left_ne_zero_of_mul hne
    have hsum_le : d.sum (fun _ e => e) ≤ 3 := (MvPolynomial.le_totalDegree hdP).trans hP
    have hsum_eq : d.sum (fun _ e => e) = d 0 + d 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    have hne3 : d 0 + d 1 ≠ 3 := by
      intro heq
      apply h3
      have : (d 0 : ℝ) + (d 1 : ℝ) = 3 := by exact_mod_cast heq
      linarith
    omega

/- ## Section 3: Homogenization, Linear Change of Variables, Euler, and Hessian -/

noncomputable def homog3 (P : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 3) ℂ :=
  ∑ d ∈ P.support, C ((MvPolynomial.coeff d P : ℝ) : ℂ) *
    X (0 : Fin 3) ^ d 0 * X (1 : Fin 3) ^ d 1 * X (2 : Fin 3) ^ (3 - d 0 - d 1)

lemma homog3_isHomogeneous {P : MvPolynomial (Fin 2) ℝ} (hP : P.totalDegree ≤ 3) :
    (homog3 P).IsHomogeneous 3 := by
  rw [homog3]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hd_le : d 0 + d 1 ≤ 3 := by
    have := MvPolynomial.le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_two] at this
    omega
  have h0 : (C ((MvPolynomial.coeff d P : ℝ) : ℂ) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 0 :=
    isHomogeneous_C _ _
  have h1 : (X (0 : Fin 3) ^ d 0 : MvPolynomial (Fin 3) ℂ).IsHomogeneous (d 0) := by
    simpa using (isHomogeneous_X ℂ (0 : Fin 3)).pow (d 0)
  have h2 : (X (1 : Fin 3) ^ d 1 : MvPolynomial (Fin 3) ℂ).IsHomogeneous (d 1) := by
    simpa using (isHomogeneous_X ℂ (1 : Fin 3)).pow (d 1)
  have h3 : (X (2 : Fin 3) ^ (3 - d 0 - d 1) : MvPolynomial (Fin 3) ℂ).IsHomogeneous (3 - d 0 - d 1) := by
    simpa using (isHomogeneous_X ℂ (2 : Fin 3)).pow (3 - d 0 - d 1)
  have hprod := ((h0.mul h1).mul h2).mul h3
  have hdeg : 0 + d 0 + d 1 + (3 - d 0 - d 1) = 3 := by omega
  rwa [hdeg] at hprod

lemma eval_homog3_one (P : MvPolynomial (Fin 2) ℝ) (x : ℝ²) :
    MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (homog3 P) =
      (MvPolynomial.eval (fun i => x i) P : ℂ) := by
  rw [homog3, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [monomial_fin2_eq]
  simp

lemma eval_homog3_pderiv0 (P : MvPolynomial (Fin 2) ℝ) (x : ℝ²) :
    MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv 0 (homog3 P)) =
      (MvPolynomial.eval (fun i => x i) (pderiv 0 P) : ℂ) := by
  rw [homog3, map_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, map_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [monomial_fin2_eq]
  simp only [pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
    pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    zero_mul, mul_zero, add_zero, zero_add, mul_one, map_mul, map_pow, eval_C, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    one_pow, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, map_natCast]

lemma eval_homog3_pderiv1 (P : MvPolynomial (Fin 2) ℝ) (x : ℝ²) :
    MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv 1 (homog3 P)) =
      (MvPolynomial.eval (fun i => x i) (pderiv 1 P) : ℂ) := by
  rw [homog3, map_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum, map_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [monomial_fin2_eq]
  simp only [pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
    pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
    zero_mul, mul_zero, add_zero, zero_add, mul_one, map_mul, map_pow, eval_C, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    one_pow, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, map_natCast]

lemma eval_homog3_conj (P : MvPolynomial (Fin 2) ℝ) (v : Fin 3 → ℂ) :
    MvPolynomial.eval (fun i => star (v i)) (homog3 P) = star (MvPolynomial.eval v (homog3 P)) := by
  simp only [homog3, map_sum, map_mul, map_pow, eval_C, eval_X, Complex.star_def, Complex.conj_ofReal]

lemma eval_pderiv_homog3_conj (P : MvPolynomial (Fin 2) ℝ) (k : Fin 3) (v : Fin 3 → ℂ) :
    MvPolynomial.eval (fun i => star (v i)) (pderiv k (homog3 P)) =
      star (MvPolynomial.eval v (pderiv k (homog3 P))) := by
  rw [homog3]
  simp only [map_sum, star_sum]
  refine sum_congr rfl fun d _ => ?_
  fin_cases k <;>
    simp

lemma euler_identity {F : MvPolynomial (Fin 3) ℂ} {n : ℕ} (hF : F.IsHomogeneous n) :
    ∑ i : Fin 3, X i * pderiv i F = C (n : ℂ) * F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum, mul_sum]
  simp only [map_sum, mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hdeg : d 0 + d 1 + d 2 = n := by
    have hsum := hF (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_three] at hsum
    simpa [add_assoc] using hsum
  have hterm : ∀ i : Fin 3, X i * pderiv i (monomial d (F.coeff d)) =
      monomial d ((d i : ℂ) * F.coeff d) := by
    intro i
    rw [pderiv_monomial]
    by_cases hi : d i = 0
    · simp [hi]
    · rw [X, monomial_mul, one_mul, add_comm, tsub_add_cancel_of_le (by
        intro j; by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj])]
      rw [mul_comm]
  rw [Fin.sum_univ_three, hterm 0, hterm 1, hterm 2, ← map_add, ← map_add, C_mul_monomial]
  congr 1
  have hcast : (d 0 : ℂ) + (d 1 : ℂ) + (d 2 : ℂ) = (n : ℂ) := by exact_mod_cast hdeg
  rw [← hcast]; ring

lemma eval_homog3_pderiv2 {P : MvPolynomial (Fin 2) ℝ} (hP : P.totalDegree ≤ 3) (x : ℝ²) :
    MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv 2 (homog3 P)) =
      ((3 * MvPolynomial.eval (fun i => x i) P - x 0 * MvPolynomial.eval (fun i => x i) (pderiv 0 P) -
        x 1 * MvPolynomial.eval (fun i => x i) (pderiv 1 P) : ℝ) : ℂ) := by
  have he := congrArg (MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1]) (euler_identity (homog3_isHomogeneous hP))
  rw [Fin.sum_univ_three] at he
  simp only [map_add, map_mul, eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul, eval_homog3_one,
    eval_homog3_pderiv0, eval_homog3_pderiv1] at he
  push_cast
  linear_combination he

lemma eval_homog3_grad_polar {P : MvPolynomial (Fin 2) ℝ} (hP : P.totalDegree ≤ 3) (x o : ℝ²) :
    ∑ i : Fin 3, MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv i (homog3 P)) *
        ![(o 0 : ℂ), (o 1 : ℂ), 1] i =
      (MvPolynomial.eval (fun i => x i) (polarPoly P o) : ℂ) := by
  rw [Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, mul_one, eval_homog3_pderiv0, eval_homog3_pderiv1, eval_homog3_pderiv2 hP,
    polarPoly, map_add, map_sub, map_mul, eval_C, eval_X]
  push_cast
  ring

lemma homog3_smooth_iff {P : MvPolynomial (Fin 2) ℝ} (hP : P.totalDegree ≤ 3)
    {x : ℝ²} (hx : MvPolynomial.eval (fun i => x i) P = 0) :
    (¬ isSingular P x) ↔ ∃ i : Fin 3, MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv i (homog3 P)) ≠ 0 := by
  constructor
  · intro hns
    by_contra hall
    push Not at hall
    apply hns
    refine ⟨hx, ?_, ?_⟩
    · have h0 := hall 0
      rw [eval_homog3_pderiv0] at h0
      exact Complex.ofReal_eq_zero.mp h0
    · have h1 := hall 1
      rw [eval_homog3_pderiv1] at h1
      exact Complex.ofReal_eq_zero.mp h1
  · rintro ⟨i, hi⟩ hsing
    apply hi
    fin_cases i
    · change MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv 0 (homog3 P)) = 0
      rw [eval_homog3_pderiv0, hsing.2.1, Complex.ofReal_zero]
    · change MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv 1 (homog3 P)) = 0
      rw [eval_homog3_pderiv1, hsing.2.2, Complex.ofReal_zero]
    · change MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv 2 (homog3 P)) = 0
      rw [eval_homog3_pderiv2 hP, hsing.1, hsing.2.1, hsing.2.2]; simp

noncomputable def substMat (M : Matrix (Fin 3) (Fin 3) ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.aeval (fun i : Fin 3 => ∑ j : Fin 3, C (M i j) * X j) F

lemma substMat_X (M : Matrix (Fin 3) (Fin 3) ℂ) (i : Fin 3) :
    substMat M (X i) = C (M i 0) * X 0 + C (M i 1) * X 1 + C (M i 2) * X 2 := by
  simp only [substMat, aeval_X, Fin.sum_univ_three]

lemma substMat_C (M : Matrix (Fin 3) (Fin 3) ℂ) (r : ℂ) :
    substMat M (C r) = C r := by
  simp [substMat]

lemma substMat_add (M : Matrix (Fin 3) (Fin 3) ℂ) (F G : MvPolynomial (Fin 3) ℂ) :
    substMat M (F + G) = substMat M F + substMat M G := map_add _ F G

lemma substMat_sub (M : Matrix (Fin 3) (Fin 3) ℂ) (F G : MvPolynomial (Fin 3) ℂ) :
    substMat M (F - G) = substMat M F - substMat M G := map_sub _ F G

lemma substMat_mul_poly (M : Matrix (Fin 3) (Fin 3) ℂ) (F G : MvPolynomial (Fin 3) ℂ) :
    substMat M (F * G) = substMat M F * substMat M G := map_mul _ F G

lemma substMat_pow (M : Matrix (Fin 3) (Fin 3) ℂ) (F : MvPolynomial (Fin 3) ℂ) (n : ℕ) :
    substMat M (F ^ n) = substMat M F ^ n := map_pow _ F n

lemma eval_substMat (M : Matrix (Fin 3) (Fin 3) ℂ) (F : MvPolynomial (Fin 3) ℂ) (v : Fin 3 → ℂ) :
    MvPolynomial.eval v (substMat M F) = MvPolynomial.eval (M.mulVec v) F := by
  rw [substMat, eval_aeval_mv]
  have hfun : (fun i : Fin 3 => MvPolynomial.eval v (∑ j : Fin 3, C (M i j) * X j)) = M.mulVec v := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  rw [hfun]

lemma substMat_mul (M N : Matrix (Fin 3) (Fin 3) ℂ) (F : MvPolynomial (Fin 3) ℂ) :
    substMat N (substMat M F) = substMat (M * N) F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [substMat]
  | add p q hp hq => simp only [substMat, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [substMat, map_mul, aeval_X, map_sum, aeval_C, MvPolynomial.algebraMap_eq] at hp ⊢
    rw [hp]
    congr 1
    simp only [mul_sum, Matrix.mul_apply, map_sum, sum_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => ?_
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring

lemma substMat_one (F : MvPolynomial (Fin 3) ℂ) : substMat 1 F = F := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [substMat]
  | add p q hp hq => simp only [substMat, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [substMat, map_mul, aeval_X, Matrix.one_apply] at hp ⊢
    rw [hp]
    congr 1
    simp

lemma substMat_isHomogeneous (M : Matrix (Fin 3) (Fin 3) ℂ) {F : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hF : F.IsHomogeneous n) : (substMat M F).IsHomogeneous n := by
  rw [F.as_sum, substMat, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hdeg : d 0 + d 1 + d 2 = n := by
    have hsum := hF (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_three] at hsum
    simpa [add_assoc] using hsum
  have hlin : ∀ i : Fin 3, (∑ j : Fin 3, C (M i j) * X j : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 := by
    intro i
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    simpa using (isHomogeneous_C _ (M i j)).mul (isHomogeneous_X ℂ j)
  rw [monomial_fin3_eq, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, aeval_C,
    aeval_X, aeval_X, aeval_X, MvPolynomial.algebraMap_eq]
  have hprod := (((isHomogeneous_C _ (F.coeff d)).mul ((hlin 0).pow (d 0))).mul
    ((hlin 1).pow (d 1))).mul ((hlin 2).pow (d 2))
  simpa [hdeg] using hprod

lemma pderiv_substMat (M : Matrix (Fin 3) (Fin 3) ℂ) (F : MvPolynomial (Fin 3) ℂ) (j : Fin 3) :
    pderiv j (substMat M F) = ∑ i : Fin 3, C (M i j) * substMat M (pderiv i F) := by
  induction F using MvPolynomial.induction_on with
  | C r => simp [substMat]
  | add p q hp hq =>
    simp only [substMat, map_add, mul_add, Finset.sum_add_distrib] at hp hq ⊢
    rw [hp, hq]
  | mul_X p k hp =>
    have hX : pderiv j (∑ l : Fin 3, C (M k l) * X l) = C (M k j) := by
      rw [map_sum]
      have hterm : ∀ l : Fin 3, pderiv j (C (M k l) * X l) = if l = j then C (M k j) else 0 := by
        intro l
        rw [pderiv_mul, pderiv_C, zero_mul, zero_add]
        by_cases hlj : l = j
        · subst hlj; simp
        · simp [hlj, pderiv_X_of_ne hlj]
      rw [Finset.sum_congr rfl (fun l _ => hterm l)]
      simp
    have hterm2 : ∀ i : Fin 3,
        C (M i j) * (substMat M p * substMat M (pderiv i (X k))) =
        if i = k then substMat M p * C (M k j) else 0 := by
      intro i
      by_cases hik : i = k
      · subst hik; simp [substMat, mul_comm]
      · simp [hik, pderiv_X_of_ne (Ne.symm hik), substMat]
    have hSM : substMat M (p * X k) = substMat M p * (∑ l : Fin 3, C (M k l) * X l) := by
      simp [substMat]
    rw [hSM, pderiv_mul, hp, hX]
    have hSp : ∀ i : Fin 3,
        substMat M (pderiv i (p * X k)) =
          substMat M (pderiv i p) * (∑ l : Fin 3, C (M k l) * X l) +
          substMat M p * substMat M (pderiv i (X k)) := by
      intro i
      rw [pderiv_mul, substMat_add, substMat_mul_poly, substMat_mul_poly]
      simp [substMat]
    simp only [hSp, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun i _ => hterm2 i)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_mul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    ring

lemma grad_dot_substMat (M : Matrix (Fin 3) (Fin 3) ℂ) (F : MvPolynomial (Fin 3) ℂ)
    (v w : Fin 3 → ℂ) :
    ∑ j : Fin 3, MvPolynomial.eval v (pderiv j (substMat M F)) * w j =
      ∑ i : Fin 3, MvPolynomial.eval (M.mulVec v) (pderiv i F) * (M.mulVec w) i := by
  simp only [pderiv_substMat, map_sum, map_mul, eval_C, eval_substMat, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

lemma isHomogeneous_pderiv {F : MvPolynomial (Fin 3) ℂ} {n : ℕ}
    (hF : F.IsHomogeneous (n + 1)) (i : Fin 3) : (pderiv i F).IsHomogeneous n := by
  rw [F.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [pderiv_monomial]
  by_cases hi : d i = 0
  · simp [hi, isHomogeneous_zero]
  · let d' : Fin 3 →₀ ℕ := d - Finsupp.single i 1
    change (monomial d' (F.coeff d * (d i : ℂ))).IsHomogeneous n
    rw [monomial_fin3_eq]
    have hdeg : d 0 + d 1 + d 2 = n + 1 := by
      have hsum := hF (MvPolynomial.mem_support_iff.mp hd)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_three] at hsum
      simpa [add_assoc] using hsum
    have hd'_sum : d' 0 + d' 1 + d' 2 = n := by
      dsimp only [d']
      simp only [Finsupp.tsub_apply, Finsupp.single_apply]
      fin_cases i <;> simp at hi ⊢ <;> omega
    have h0 : (C (F.coeff d * (d i : ℂ)) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 0 := isHomogeneous_C _ _
    have h1 : (X (0 : Fin 3) ^ d' 0 : MvPolynomial (Fin 3) ℂ).IsHomogeneous (d' 0) := by
      simpa using (isHomogeneous_X ℂ (0 : Fin 3)).pow (d' 0)
    have h2 : (X (1 : Fin 3) ^ d' 1 : MvPolynomial (Fin 3) ℂ).IsHomogeneous (d' 1) := by
      simpa using (isHomogeneous_X ℂ (1 : Fin 3)).pow (d' 1)
    have h3 : (X (2 : Fin 3) ^ d' 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous (d' 2) := by
      simpa using (isHomogeneous_X ℂ (2 : Fin 3)).pow (d' 2)
    have hprod := ((h0.mul h1).mul h2).mul h3
    simpa [hd'_sum] using hprod

noncomputable def hessianMatrix (F : MvPolynomial (Fin 3) ℂ) :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) ℂ) :=
  Matrix.of fun i j => pderiv i (pderiv j F)

noncomputable def hessianPoly (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 3) ℂ :=
  (hessianMatrix F).det

lemma hessianPoly_isHomogeneous {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous 3) :
    (hessianPoly F).IsHomogeneous 3 := by
  rw [hessianPoly, Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  have hsign : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 3) ℂ).IsHomogeneous 0 := by
    rw [← map_intCast (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ)]
    exact isHomogeneous_C _ _
  have hent : ∀ i : Fin 3, (hessianMatrix F (σ i) i).IsHomogeneous 1 := fun i =>
    isHomogeneous_pderiv (isHomogeneous_pderiv hF i) (σ i)
  have hprod : (∏ i : Fin 3, hessianMatrix F (σ i) i).IsHomogeneous 3 := by
    rw [Fin.prod_univ_three]
    exact ((hent 0).mul (hent 1)).mul (hent 2)
  simpa using hsign.mul hprod

lemma eval_hessianPoly_substMat (M : Matrix (Fin 3) (Fin 3) ℂ) (F : MvPolynomial (Fin 3) ℂ)
    (v : Fin 3 → ℂ) :
    MvPolynomial.eval v (hessianPoly (substMat M F)) =
      M.det ^ 2 * MvPolynomial.eval (M.mulVec v) (hessianPoly F) := by
  have hmat : (MvPolynomial.eval v).mapMatrix (hessianMatrix (substMat M F)) =
      M.transpose * ((MvPolynomial.eval (M.mulVec v)).mapMatrix (hessianMatrix F)) * M := by
    ext j k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, hessianMatrix, Matrix.of_apply,
      pderiv_substMat, map_sum, pderiv_mul, pderiv_C, zero_mul, zero_add, map_mul, eval_C,
      eval_substMat, Matrix.mul_apply, Matrix.transpose_apply, mul_sum, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    refine sum_congr rfl fun a _ => ?_
    ring
  have hd1 : MvPolynomial.eval v (hessianPoly (substMat M F)) =
      ((MvPolynomial.eval v).mapMatrix (hessianMatrix (substMat M F))).det := by
    rw [hessianPoly, RingHom.map_det]
  have hd2 : MvPolynomial.eval (M.mulVec v) (hessianPoly F) =
      ((MvPolynomial.eval (M.mulVec v)).mapMatrix (hessianMatrix F)).det := by
    rw [hessianPoly, RingHom.map_det]
  rw [hd1, hd2, hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

lemma homog3_not_vanish_on_real_plane {P : MvPolynomial (Fin 2) ℝ}
    (hP_irr : Irreducible P) (hP_deg : P.totalDegree = 3)
    (u v : Fin 3 → ℝ) (hli : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0) :
    ¬ (∀ a b : ℝ, MvPolynomial.eval (fun i => ((a * u i + b * v i : ℝ) : ℂ)) (homog3 P) = 0) := by
  intro hvan
  by_cases h2 : u 2 = 0 ∧ v 2 = 0
  · -- Both u, v lie on Z = 0, so homog3 P vanishes on all (x, y, 0), contradicting totalDegree P = 3.
    have hdet : u 0 * v 1 - u 1 * v 0 ≠ 0 := by
      intro hd0
      by_cases hu0 : u 0 = 0
      · by_cases hu1 : u 1 = 0
        · have hu_zero : u = 0 := by ext i; fin_cases i <;> simp [hu0, hu1, h2.1]
          have := hli 1 0 (by simp [hu_zero])
          exact one_ne_zero this.1
        · have hv0 : v 0 = 0 := by
            have : u 1 * v 0 = 0 := by rw [hu0, zero_mul, zero_sub, neg_eq_zero] at hd0; exact hd0
            exact (mul_eq_zero.mp this).resolve_left hu1
          have hdep : (v 1) • u + (-u 1) • v = 0 := by
            ext i; fin_cases i
            · simp [hu0, hv0]
            · simp; ring
            · simp [h2.1, h2.2]
          have := hli (v 1) (-u 1) hdep
          exact hu1 (by linarith)
      · have hdep : (v 0) • u + (-u 0) • v = 0 := by
          ext i; fin_cases i
          · simp; ring
          · simp; linarith
          · simp [h2.1, h2.2]
        have := hli (v 0) (-u 0) hdep
        exact hu0 (by linarith)
    have hvan_xy : ∀ x y : ℝ, MvPolynomial.eval ![(x : ℂ), (y : ℂ), 0] (homog3 P) = 0 := by
      intro x y
      set d := u 0 * v 1 - u 1 * v 0
      let a := (x * v 1 - y * v 0) / d
      let b := (u 0 * y - u 1 * x) / d
      have hv_eq : (fun i : Fin 3 => ((a * u i + b * v i : ℝ) : ℂ)) = ![(x : ℂ), (y : ℂ), 0] := by
        ext i; fin_cases i
        · dsimp [a, b]; norm_cast; field_simp [hdet]; simp [d]; ring
        · dsimp [a, b]; norm_cast; field_simp [hdet]; simp [d]; ring
        · dsimp; simp [h2.1, h2.2]
      rw [← hv_eq]
      exact hvan a b
    -- Express homog3 P at (1, y, 0) as a univariate polynomial in y
    let h : Polynomial ℝ :=
      ∑ d ∈ P.support.filter (fun d => d 0 + d 1 = 3), Polynomial.C (P.coeff d) * Polynomial.X ^ d 1
    have hh_eval : ∀ y : ℝ, h.eval y = 0 := by
      intro y
      have hv0 := hvan_xy 1 y
      rw [Complex.ofReal_one, homog3, map_sum] at hv0
      have hterm : ∀ d ∈ P.support,
          MvPolynomial.eval ![(1 : ℂ), (y : ℂ), 0]
            (C ((MvPolynomial.coeff d P : ℝ) : ℂ) * X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ (3 - d 0 - d 1)) =
          if d 0 + d 1 = 3 then ((MvPolynomial.coeff d P * y ^ d 1 : ℝ) : ℂ) else 0 := by
        intro d hd
        have hd_le : d 0 + d 1 ≤ 3 := by
          have := MvPolynomial.le_totalDegree hd
          rw [Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_two] at this
          omega
        simp only [map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, one_pow, mul_one]
        by_cases hsum : d 0 + d 1 = 3
        · have hz : 3 - d 0 - d 1 = 0 := by omega
          simp [hsum, hz]
        · have hz : 3 - d 0 - d 1 ≠ 0 := by omega
          simp [hsum, zero_pow hz]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Complex.ofReal_sum] at hv0
      have hr : ∑ d ∈ P.support.filter (fun d => d 0 + d 1 = 3), P.coeff d * y ^ d 1 = 0 :=
        Complex.ofReal_eq_zero.mp hv0
      simpa [h, Polynomial.eval_finsetSum] using hr
    have hh_zero : h = 0 := by
      by_contra hne
      have hfin : (Set.univ : Set ℝ).Finite := by
        refine (h.roots.toFinset.finite_toSet).subset fun y _ => ?_
        simp [Polynomial.mem_roots hne, Polynomial.IsRoot, hh_eval y]
      exact Set.infinite_univ hfin
    obtain ⟨d₀, hd₀, hd₀_sum⟩ : ∃ d₀ ∈ P.support, d₀ 0 + d₀ 1 = 3 := by
      have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP_irr.ne_zero
      obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun d : Fin 2 →₀ ℕ => d.sum fun _ e => e)
      refine ⟨d₀, hd₀, ?_⟩
      have htd : P.totalDegree = P.support.sup' hne (fun d : Fin 2 →₀ ℕ => d.sum fun _ e => e) := by
        rw [MvPolynomial.totalDegree, Finset.sup'_eq_sup]
      have hsum : d₀.sum (fun _ e => e) = d₀ 0 + d₀ 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    have hcoeff : h.coeff (d₀ 1) = P.coeff d₀ := by
      rw [Polynomial.finsetSum_coeff]
      have hterm : ∀ d ∈ P.support.filter (fun d => d 0 + d 1 = 3),
          (Polynomial.C (P.coeff d) * Polynomial.X ^ d 1).coeff (d₀ 1) =
          if d = d₀ then P.coeff d₀ else 0 := by
        intro d hd
        have hd_sum : d 0 + d 1 = 3 := (mem_filter.mp hd).2
        rw [Polynomial.coeff_C_mul_X_pow]
        by_cases h1 : d₀ 1 = d 1
        · have heq : d = d₀ := by ext i; match i with | 0 => omega | 1 => omega
          simp [h1, heq]
        · have hne : d ≠ d₀ := fun he => h1 (by rw [he])
          simp [h1, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hmem : d₀ ∈ P.support.filter (fun d => d 0 + d 1 = 3) := mem_filter.mpr ⟨hd₀, hd₀_sum⟩
      simp [hmem]
    rw [hh_zero, Polynomial.coeff_zero] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hd₀) hcoeff.symm
  · -- At least one of u 2, v 2 is nonzero: reduce to an affine line in ℝ²
    have hcase : ∀ u' v' : Fin 3 → ℝ,
        (∀ a b : ℝ, a • u' + b • v' = 0 → a = 0 ∧ b = 0) →
        (∀ a b : ℝ, MvPolynomial.eval (fun i => ((a * u' i + b * v' i : ℝ) : ℂ)) (homog3 P) = 0) →
        u' 2 ≠ 0 → False := by
      intro u' v' hli' hvan' hu2
      let a₀ : ℝ² := !₂[u' 0 / u' 2, u' 1 / u' 2]
      let w : ℝ² := !₂[v' 0 - v' 2 * (u' 0 / u' 2), v' 1 - v' 2 * (u' 1 / u' 2)]
      have hw_ne : w ≠ 0 := by
        intro hw0
        have h0 := congrArg (fun p : ℝ² => p 0) hw0
        have h1 := congrArg (fun p : ℝ² => p 1) hw0
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h0 h1
        have hdep : (-v' 2 / u' 2) • u' + (1 : ℝ) • v' = 0 := by
          ext i; fin_cases i
          · dsimp; field_simp [hu2] at h0 ⊢; linarith
          · dsimp; field_simp [hu2] at h1 ⊢; linarith
          · dsimp; field_simp [hu2]; ring
        have := hli' (-v' 2 / u' 2) 1 hdep
        exact one_ne_zero this.2
      have hlp_eval : ∀ t : ℝ, Polynomial.eval t (linePoly P a₀ w) = 0 := by
        intro t
        rw [eval_linePoly]
        have hcomb := hvan' ((1 - t * v' 2) / u' 2) t
        have hvec : (fun i : Fin 3 => ((((1 - t * v' 2) / u' 2 * u' i + t * v' i : ℝ)) : ℂ)) =
            ![((a₀ + t • w) 0 : ℂ), ((a₀ + t • w) 1 : ℂ), 1] := by
          ext i; fin_cases i
          · dsimp [a₀, w]; norm_cast; field_simp [hu2]; ring
          · dsimp [a₀, w]; norm_cast; field_simp [hu2]; ring
          · dsimp; norm_cast; field_simp [hu2]; ring
        rw [hvec, eval_homog3_one] at hcomb
        have hr : MvPolynomial.eval (fun i => (a₀ + t • w) i) P = 0 :=
          Complex.ofReal_eq_zero.mp hcomb
        simpa using hr
      have hlp_zero : linePoly P a₀ w = 0 := by
        by_contra hne
        have hfin : (Set.univ : Set ℝ).Finite := by
          refine ((linePoly P a₀ w).roots.toFinset.finite_toSet).subset fun t _ => ?_
          simp [Polynomial.mem_roots hne, Polynomial.IsRoot, hlp_eval t]
        exact Set.infinite_univ hfin
      exact linePoly_ne_zero_of_irreducible hP_irr hP_deg a₀ w hw_ne hlp_zero
    by_cases hu2 : u 2 ≠ 0
    · exact hcase u v hli hvan hu2
    · push Not at hu2
      have hv2 : v 2 ≠ 0 := fun hv0 => h2 ⟨hu2, hv0⟩
      exact hcase v u (fun a b h => (hli b a (by rwa [add_comm])).symm)
        (fun a b => by simpa [add_comm] using hvan b a) hv2

/- ## Section 4: Singular Cubic Case (Cusp and Node) -/

lemma eval_homog_smul {F : MvPolynomial (Fin 3) ℂ} {n : ℕ} (hF : F.IsHomogeneous n)
    (t : ℂ) (v : Fin 3 → ℂ) :
    MvPolynomial.eval (t • v) F = t ^ n * MvPolynomial.eval v F := by
  rw [F.as_sum, map_sum, map_sum, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hdeg : d 0 + d 1 + d 2 = n := by
    have hsum := hF (MvPolynomial.mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_three] at hsum
    simpa [add_assoc] using hsum
  rw [monomial_fin3_eq]
  simp only [map_mul, map_pow, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← hdeg, pow_add, pow_add]
  ring

lemma det_collinear_fin3 {x y z : ℝ²} (_hxy : x ≠ y) (hz : z ∈ line[ℝ, x, y]) :
    Matrix.det (Matrix.of ![ ![(x 0 : ℂ), (x 1 : ℂ), 1], ![(y 0 : ℂ), (y 1 : ℂ), 1],
      ![(z 0 : ℂ), (z 1 : ℂ), 1] ]) = 0 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have h0 : z 0 = (1 - t) * x 0 + t * y 0 := by
    have := congrArg (fun p : ℝ² => p 0) ht
    simp only [AffineMap.lineMap_apply] at this
    change t * (y 0 - x 0) + x 0 = z 0 at this
    linarith
  have h1 : z 1 = (1 - t) * x 1 + t * y 1 := by
    have := congrArg (fun p : ℝ² => p 1) ht
    simp only [AffineMap.lineMap_apply] at this
    change t * (y 1 - x 1) + x 1 = z 1 at this
    linarith
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, h0, h1]
  push_cast
  ring

lemma det_mulVec_fin3 (M : Matrix (Fin 3) (Fin 3) ℂ) (v₁ v₂ v₃ : Fin 3 → ℂ) :
    Matrix.det (Matrix.of ![M.mulVec v₁, M.mulVec v₂, M.mulVec v₃]) =
      M.det * Matrix.det (Matrix.of ![v₁, v₂, v₃]) := by
  have hmat : Matrix.of ![M.mulVec v₁, M.mulVec v₂, M.mulVec v₃] =
      Matrix.of ![v₁, v₂, v₃] * M.transpose := by
    ext i j
    fin_cases i <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, mul_comm]

lemma tangency_card_le_45 {P : MvPolynomial (Fin 2) ℝ}
    (hP_irr : Irreducible P) (hP_deg : P.totalDegree = 3)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : M.det ≠ 0)
    (Q : MvPolynomial (Fin 3) ℂ) (c_scale : ℂ) (hc_ne : c_scale ≠ 0)
    (hQ : Q = C c_scale * substMat M (homog3 P))
    (S₀ : Finset ℝ²) (hS₀_zero : ∀ x ∈ S₀, MvPolynomial.eval (fun i => x i) P = 0)
    (o : ℝ²) (ho : MvPolynomial.eval (fun i => o i) P ≠ 0)
    (T : Finset ℝ²) (hT_sub : T ⊆ S₀)
    (hT_grad : ∀ x ∈ T, ∃ y ∈ S₀, y ≠ x ∧ o ∈ line[ℝ, x, y] ∧
      ∑ j : Fin 3, MvPolynomial.eval (M⁻¹.mulVec ![(x 0 : ℂ), (x 1 : ℂ), 1]) (pderiv j Q) *
        (M⁻¹.mulVec ![(y 0 : ℂ), (y 1 : ℂ), 1]) j = 0) :
    T.card ≤ 45 := by
  set Mi : Matrix (Fin 3) (Fin 3) ℂ := M⁻¹
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMM : M * Mi = 1 := Matrix.mul_nonsing_inv M hMu
  refine card_common_zeros_le_45 hP_irr hP_deg (polarPoly_ne_zero ho)
    (polarPoly_totalDegree_le_two (le_of_eq hP_deg) o) T fun x hx => ?_
  refine ⟨hS₀_zero x (hT_sub hx), ?_⟩
  obtain ⟨y, _, _, ho_line, hgrad⟩ := hT_grad x hx
  have hMx : M.mulVec (Mi.mulVec ![(x 0 : ℂ), (x 1 : ℂ), 1]) = ![(x 0 : ℂ), (x 1 : ℂ), 1] := by
    rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  have hMy : M.mulVec (Mi.mulVec ![(y 0 : ℂ), (y 1 : ℂ), 1]) = ![(y 0 : ℂ), (y 1 : ℂ), 1] := by
    rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
  have hgrad_P : ∑ i : Fin 3,
      MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv i (homog3 P)) *
        ![(y 0 : ℂ), (y 1 : ℂ), 1] i = 0 := by
    have hq' : ∑ j : Fin 3, MvPolynomial.eval (Mi.mulVec ![(x 0 : ℂ), (x 1 : ℂ), 1]) (pderiv j Q) *
        (Mi.mulVec ![(y 0 : ℂ), (y 1 : ℂ), 1]) j =
        c_scale * ∑ i : Fin 3, MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv i (homog3 P)) *
          ![(y 0 : ℂ), (y 1 : ℂ), 1] i := by
      rw [hQ]
      have hstep : ∀ j : Fin 3,
          MvPolynomial.eval (Mi.mulVec ![(x 0 : ℂ), (x 1 : ℂ), 1])
            (pderiv j (C c_scale * substMat M (homog3 P))) *
            (Mi.mulVec ![(y 0 : ℂ), (y 1 : ℂ), 1]) j =
          c_scale * (MvPolynomial.eval (Mi.mulVec ![(x 0 : ℂ), (x 1 : ℂ), 1])
            (pderiv j (substMat M (homog3 P))) *
            (Mi.mulVec ![(y 0 : ℂ), (y 1 : ℂ), 1]) j) := by
        intro j
        rw [pderiv_mul, pderiv_C, zero_mul, zero_add, map_mul, eval_C, mul_assoc]
      rw [Finset.sum_congr rfl (fun j _ => hstep j), ← mul_sum, grad_dot_substMat, hMx, hMy]
    rw [hq'] at hgrad
    exact (mul_eq_zero.mp hgrad).resolve_left hc_ne
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ho_line
  have ho_vec : ![(o 0 : ℂ), (o 1 : ℂ), 1] =
      ((1 - t : ℝ) : ℂ) • ![(x 0 : ℂ), (x 1 : ℂ), 1] + (t : ℂ) • ![(y 0 : ℂ), (y 1 : ℂ), 1] := by
    have h0 : o 0 = (1 - t) * x 0 + t * y 0 := by
      have := congrArg (fun p : ℝ² => p 0) ht
      simp only [AffineMap.lineMap_apply] at this
      change t * (y 0 - x 0) + x 0 = o 0 at this
      linarith
    have h1 : o 1 = (1 - t) * x 1 + t * y 1 := by
      have := congrArg (fun p : ℝ² => p 1) ht
      simp only [AffineMap.lineMap_apply] at this
      change t * (y 1 - x 1) + x 1 = o 1 at this
      linarith
    ext i; fin_cases i
    · simp [h0]
    · simp [h1]
    · simp
  have heuler : ∑ i : Fin 3, MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv i (homog3 P)) *
      ![(x 0 : ℂ), (x 1 : ℂ), 1] i = 0 := by
    have he := congrArg (MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1])
      (euler_identity (homog3_isHomogeneous (le_of_eq hP_deg)))
    simp only [map_sum, map_mul, eval_X, eval_C, eval_homog3_one, hS₀_zero x (hT_sub hx),
      Complex.ofReal_zero, mul_zero] at he
    simpa [mul_comm] using he
  have hpol : (MvPolynomial.eval (fun i => x i) (polarPoly P o) : ℂ) = 0 := by
    rw [← eval_homog3_grad_polar (le_of_eq hP_deg), ho_vec]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    have hs1 : ∑ i : Fin 3, MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv i (homog3 P)) *
        (((1 - t : ℝ) : ℂ) * ![(x 0 : ℂ), (x 1 : ℂ), 1] i) =
        ((1 - t : ℝ) : ℂ) * ∑ i : Fin 3, MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv i (homog3 P)) *
          ![(x 0 : ℂ), (x 1 : ℂ), 1] i := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    have hs2 : ∑ i : Fin 3, MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv i (homog3 P)) *
        ((t : ℂ) * ![(y 0 : ℂ), (y 1 : ℂ), 1] i) =
        (t : ℂ) * ∑ i : Fin 3, MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv i (homog3 P)) *
          ![(y 0 : ℂ), (y 1 : ℂ), 1] i := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => by ring
    rw [hs1, hs2, heuler, hgrad_P, mul_zero, mul_zero, add_zero]
  exact Complex.ofReal_eq_zero.mp hpol

lemma homog3_expand {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous 3) :
    ∃ c300 c210 c120 c030 c201 c111 c021 c102 c012 c003 : ℂ,
      F = C c300 * X 0 ^ 3 + C c210 * X 0 ^ 2 * X 1 + C c120 * X 0 * X 1 ^ 2 + C c030 * X 1 ^ 3 +
          C c201 * X 0 ^ 2 * X 2 + C c111 * X 0 * X 1 * X 2 + C c021 * X 1 ^ 2 * X 2 +
          C c102 * X 0 * X 2 ^ 2 + C c012 * X 1 * X 2 ^ 2 + C c003 * X 2 ^ 3 := by
  let m : ℕ → ℕ → ℕ → (Fin 3 →₀ ℕ) := fun a b c =>
    Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
  refine ⟨F.coeff (m 3 0 0), F.coeff (m 2 1 0), F.coeff (m 1 2 0), F.coeff (m 0 3 0),
    F.coeff (m 2 0 1), F.coeff (m 1 1 1), F.coeff (m 0 2 1), F.coeff (m 1 0 2),
    F.coeff (m 0 1 2), F.coeff (m 0 0 3), ?_⟩
  have hmon : ∀ a b c (r : ℂ),
      C r * (X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) ^ a * X 1 ^ b * X 2 ^ c = monomial (m a b c) r := by
    intro a b c r
    rw [monomial_fin3_eq]; simp [m]
  have hterm : ∀ (a b c : ℕ) (r : ℂ) (d : Fin 3 →₀ ℕ),
      MvPolynomial.coeff d (monomial (m a b c) r) =
        if d 0 = a ∧ d 1 = b ∧ d 2 = c then r else 0 := by
    intro a b c r d
    rw [coeff_monomial]
    have hiff : m a b c = d ↔ d 0 = a ∧ d 1 = b ∧ d 2 = c := by
      constructor
      · intro h; subst h; simp [m]
      · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> simp [m, h0, h1, h2]
    simp [hiff]
  have hrhs : C (F.coeff (m 3 0 0)) * X 0 ^ 3 + C (F.coeff (m 2 1 0)) * X 0 ^ 2 * X 1 +
      C (F.coeff (m 1 2 0)) * X 0 * X 1 ^ 2 + C (F.coeff (m 0 3 0)) * X 1 ^ 3 +
      C (F.coeff (m 2 0 1)) * X 0 ^ 2 * X 2 + C (F.coeff (m 1 1 1)) * X 0 * X 1 * X 2 +
      C (F.coeff (m 0 2 1)) * X 1 ^ 2 * X 2 + C (F.coeff (m 1 0 2)) * X 0 * X 2 ^ 2 +
      C (F.coeff (m 0 1 2)) * X 1 * X 2 ^ 2 + C (F.coeff (m 0 0 3)) * X 2 ^ 3 =
      monomial (m 3 0 0) (F.coeff (m 3 0 0)) + monomial (m 2 1 0) (F.coeff (m 2 1 0)) +
      monomial (m 1 2 0) (F.coeff (m 1 2 0)) + monomial (m 0 3 0) (F.coeff (m 0 3 0)) +
      monomial (m 2 0 1) (F.coeff (m 2 0 1)) + monomial (m 1 1 1) (F.coeff (m 1 1 1)) +
      monomial (m 0 2 1) (F.coeff (m 0 2 1)) + monomial (m 1 0 2) (F.coeff (m 1 0 2)) +
      monomial (m 0 1 2) (F.coeff (m 0 1 2)) + monomial (m 0 0 3) (F.coeff (m 0 0 3)) := by
    simp only [← hmon, pow_zero, pow_one, mul_one]
  rw [hrhs]
  ext d
  simp only [coeff_add, hterm]
  by_cases hdeg : d 0 + d 1 + d 2 = 3
  · have hmk : d = m (d 0) (d 1) (d 2) := by ext i; fin_cases i <;> simp [m]
    have h0 : d 0 ≤ 3 := by omega
    have h1 : d 1 ≤ 3 := by omega
    have h2 : d 2 ≤ 3 := by omega
    interval_cases hd0 : d 0 <;> interval_cases hd1 : d 1 <;> interval_cases hd2 : d 2 <;>
      first | omega | (rw [hmk]; simp)
  · have hzero : F.coeff d = 0 := by
      by_contra hne
      have hsum := hF hne
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_three] at hsum
      exact hdeg (by simpa [add_assoc] using hsum)
    have hif : ∀ a b c (r : ℂ), a + b + c = 3 →
        (if d 0 = a ∧ d 1 = b ∧ d 2 = c then r else 0) = 0 := by
      intro a b c r habc
      rw [if_neg]; rintro ⟨h0, h1, h2⟩; omega
    rw [hzero, hif 3 0 0 _ rfl, hif 2 1 0 _ rfl, hif 1 2 0 _ rfl, hif 0 3 0 _ rfl,
      hif 2 0 1 _ rfl, hif 1 1 1 _ rfl, hif 0 2 1 _ rfl, hif 1 0 2 _ rfl,
      hif 0 1 2 _ rfl, hif 0 0 3 _ rfl]
    simp

lemma homog3_expand_real {F : MvPolynomial (Fin 3) ℂ} (hF : F.IsHomogeneous 3)
    (hconj : ∀ v : Fin 3 → ℂ, MvPolynomial.eval (fun i => star (v i)) F = star (MvPolynomial.eval v F)) :
    ∃ c300 c210 c120 c030 c201 c111 c021 c102 c012 c003 : ℝ,
      F = C (c300 : ℂ) * X 0 ^ 3 + C (c210 : ℂ) * X 0 ^ 2 * X 1 + C (c120 : ℂ) * X 0 * X 1 ^ 2 +
          C (c030 : ℂ) * X 1 ^ 3 + C (c201 : ℂ) * X 0 ^ 2 * X 2 + C (c111 : ℂ) * X 0 * X 1 * X 2 +
          C (c021 : ℂ) * X 1 ^ 2 * X 2 + C (c102 : ℂ) * X 0 * X 2 ^ 2 +
          C (c012 : ℂ) * X 1 * X 2 ^ 2 + C (c003 : ℂ) * X 2 ^ 3 := by
  obtain ⟨c300, c210, c120, c030, c201, c111, c021, c102, c012, c003, hEq⟩ := homog3_expand hF
  have hreal : ∀ a b c : ℝ, (MvPolynomial.eval ![(a : ℂ), (b : ℂ), (c : ℂ)] F).im = 0 := by
    intro a b c
    have hc := hconj ![(a : ℂ), (b : ℂ), (c : ℂ)]
    have hvec : (fun i : Fin 3 => star (![(a : ℂ), (b : ℂ), (c : ℂ)] i)) = ![(a : ℂ), (b : ℂ), (c : ℂ)] := by
      ext i; fin_cases i <;> simp
    rw [hvec] at hc
    have him := congrArg Complex.im hc
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hev : ∀ a b c : ℝ,
      c300.im * a ^ 3 + c210.im * a ^ 2 * b + c120.im * a * b ^ 2 + c030.im * b ^ 3 +
      c201.im * a ^ 2 * c + c111.im * a * b * c + c021.im * b ^ 2 * c +
      c102.im * a * c ^ 2 + c012.im * b * c ^ 2 + c003.im * c ^ 3 = 0 := by
    intro a b c
    have h := hreal a b c
    rw [hEq] at h
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow, mul_zero,
      zero_add] at h
    linarith
  have h300 : c300.im = 0 := by have := hev 1 0 0; linarith
  have h030 : c030.im = 0 := by have := hev 0 1 0; linarith
  have h003 : c003.im = 0 := by have := hev 0 0 1; linarith
  have h210 : c210.im = 0 := by
    have h1 := hev 1 1 0; have h2 := hev 1 (-1) 0; linarith
  have h120 : c120.im = 0 := by
    have h1 := hev 1 1 0; have h2 := hev 1 (-1) 0; linarith
  have h201 : c201.im = 0 := by
    have h1 := hev 1 0 1; have h2 := hev 1 0 (-1); linarith
  have h102 : c102.im = 0 := by
    have h1 := hev 1 0 1; have h2 := hev 1 0 (-1); linarith
  have h021 : c021.im = 0 := by
    have h1 := hev 0 1 1; have h2 := hev 0 1 (-1); linarith
  have h012 : c012.im = 0 := by
    have h1 := hev 0 1 1; have h2 := hev 0 1 (-1); linarith
  have h111 : c111.im = 0 := by
    have := hev 1 1 1; linarith
  have hmk : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z hz => Complex.ext rfl (by simp [hz])
  refine ⟨c300.re, c210.re, c120.re, c030.re, c201.re, c111.re, c021.re, c102.re, c012.re, c003.re, ?_⟩
  rw [hEq, ← hmk c300 h300, ← hmk c210 h210, ← hmk c120 h120, ← hmk c030 h030, ← hmk c201 h201,
    ← hmk c111 h111, ← hmk c021 h021, ← hmk c102 h102, ← hmk c012 h012, ← hmk c003 h003]

lemma exists_real_root_cubic (a b c d : ℝ) (ha : a ≠ 0) :
    ∃ t : ℝ, a * t ^ 3 + b * t ^ 2 + c * t + d = 0 := by
  suffices hpos : ∀ a' b' c' d' : ℝ, 0 < a' → ∃ t : ℝ, a' * t ^ 3 + b' * t ^ 2 + c' * t + d' = 0 by
    rcases lt_or_gt_of_ne ha with hlt | hgt
    · obtain ⟨t, ht⟩ := hpos (-a) (-b) (-c) (-d) (by linarith)
      exact ⟨t, by linarith⟩
    · exact hpos a b c d hgt
  intro a' b' c' d' ha'
  let f : ℝ → ℝ := fun t => a' * t ^ 3 + b' * t ^ 2 + c' * t + d'
  have hcont : Continuous f := by fun_prop
  let B : ℝ := 1 + (|b'| + |c'| + |d'|) / a'
  have hB1 : 1 ≤ B := by
    have : 0 ≤ (|b'| + |c'| + |d'|) / a' := div_nonneg (by positivity) (le_of_lt ha')
    linarith
  have hB_le_sq : B ≤ B ^ 2 := by nlinarith
  have hM : a' * B = a' + |b'| + |c'| + |d'| := by
    dsimp [B]; field_simp [ne_of_gt ha']; ring
  have hbound : |b'| * B ^ 2 + |c'| * B + |d'| ≤ a' * B ^ 3 := by
    have h1 : a' * B ^ 3 = (a' * B) * B ^ 2 := by ring
    rw [h1, hM]
    have h2 : |c'| * B ≤ |c'| * B ^ 2 := mul_le_mul_of_nonneg_left hB_le_sq (abs_nonneg _)
    have h3 : |d'| ≤ |d'| * B ^ 2 := le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
    have h4 : 0 ≤ a' * B ^ 2 := by positivity
    nlinarith
  have hfB : 0 ≤ f B := by
    dsimp [f]
    have hb : -(|b'| * B ^ 2) ≤ b' * B ^ 2 := by
      have := neg_abs_le b'; nlinarith
    have hc : -(|c'| * B) ≤ c' * B := by
      have := neg_abs_le c'; nlinarith
    have hd : -|d'| ≤ d' := neg_abs_le d'
    linarith
  have hfnegB : f (-B) ≤ 0 := by
    dsimp [f]
    have hb : b' * (-B) ^ 2 ≤ |b'| * B ^ 2 := by
      have := le_abs_self b'; nlinarith
    have hc : c' * (-B) ≤ |c'| * B := by
      have := neg_le_abs c'; nlinarith
    have hd : d' ≤ |d'| := le_abs_self d'
    have hcube : a' * (-B) ^ 3 = -(a' * B ^ 3) := by ring
    linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (f (-B)) (f B) := ⟨hfnegB, hfB⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -B ≤ B) hcont.continuousOn h0
  exact ⟨t, ht⟩

lemma exists_gl3_last_col_real (r : Fin 3 → ℝ) (hr : r ≠ 0) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℝ, M.det ≠ 0 ∧ M.mulVec ![0, 0, 1] = r := by
  by_cases h2 : r 2 ≠ 0
  · refine ⟨Matrix.of ![![1, 0, r 0], ![0, 1, r 1], ![0, 0, r 2]], ?_, ?_⟩
    · rw [Matrix.det_fin_three]; simpa using h2
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · by_cases h1 : r 1 ≠ 0
    · refine ⟨Matrix.of ![![1, 0, r 0], ![0, 0, r 1], ![0, 1, r 2]], ?_, ?_⟩
      · rw [Matrix.det_fin_three]; simp [h1]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · have h0 : r 0 ≠ 0 := by
        intro h0'; apply hr; ext i; fin_cases i <;> simp [h0', not_not.mp h1, not_not.mp h2]
      refine ⟨Matrix.of ![![0, 0, r 0], ![1, 0, r 1], ![0, 1, r 2]], ?_, ?_⟩
      · rw [Matrix.det_fin_three]; simp [h0]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma exists_real_singular_of_singular {P : MvPolynomial (Fin 2) ℝ}
    (hP_irr : Irreducible P) (hP_deg : P.totalDegree = 3)
    {q : Fin 3 → ℂ} (hq_ne : q ≠ 0)
    (hq_zero : MvPolynomial.eval q (homog3 P) = 0)
    (hq_grad : ∀ i : Fin 3, MvPolynomial.eval q (pderiv i (homog3 P)) = 0) :
    ∃ r : Fin 3 → ℝ, r ≠ 0 ∧
      MvPolynomial.eval (fun i => (r i : ℂ)) (homog3 P) = 0 ∧
      ∀ i : Fin 3, MvPolynomial.eval (fun i => (r i : ℂ)) (pderiv i (homog3 P)) = 0 := by
  let u : Fin 3 → ℝ := fun i => (q i).re
  let v : Fin 3 → ℝ := fun i => (q i).im
  have hF_hom : (homog3 P).IsHomogeneous 3 := homog3_isHomogeneous (le_of_eq hP_deg)
  by_cases hdep : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • v = 0
  · obtain ⟨a, b, hab, hlin⟩ := hdep
    by_cases hb : b ≠ 0
    · let c : ℂ := 1 - Complex.I * ((a / b : ℝ) : ℂ)
      have hc : c ≠ 0 := by
        intro hc0
        have hre := congrArg Complex.re hc0
        simp [c] at hre
      have hq_eq : q = c • (fun i => (u i : ℂ)) := by
        ext i
        have hi := congrArg (fun f : Fin 3 → ℝ => f i) hlin
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        have hvi : v i = -(a / b) * u i := by
          field_simp [hb]; linarith
        apply Complex.ext
        · simp [c, u]
        · simp [c, u, ← hvi, v]
      have hu_ne : u ≠ 0 := by
        intro hu0; apply hq_ne; rw [hq_eq]
        ext i; simp [hu0]
      refine ⟨u, hu_ne, ?_, ?_⟩
      · rw [hq_eq, eval_homog_smul hF_hom] at hq_zero
        exact (mul_eq_zero.mp hq_zero).resolve_left (pow_ne_zero 3 hc)
      · intro i
        have hgi := hq_grad i
        rw [hq_eq, eval_homog_smul (isHomogeneous_pderiv hF_hom i)] at hgi
        exact (mul_eq_zero.mp hgi).resolve_left (pow_ne_zero 2 hc)
    · push Not at hb
      have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
      have hu0 : u = 0 := by
        ext i
        have hi := congrArg (fun f : Fin 3 → ℝ => f i) hlin
        simp only [hb, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        exact (mul_eq_zero.mp hi).resolve_left ha
      have hq_eq : q = Complex.I • (fun i => (v i : ℂ)) := by
        ext i
        have hui : (q i).re = 0 := congrArg (fun f : Fin 3 → ℝ => f i) hu0
        apply Complex.ext <;> simp [hui, v]
      have hv_ne : v ≠ 0 := by
        intro hv0; apply hq_ne; rw [hq_eq]; ext i; simp [hv0]
      refine ⟨v, hv_ne, ?_, ?_⟩
      · rw [hq_eq, eval_homog_smul hF_hom] at hq_zero
        exact (mul_eq_zero.mp hq_zero).resolve_left (pow_ne_zero 3 Complex.I_ne_zero)
      · intro i
        have hgi := hq_grad i
        rw [hq_eq, eval_homog_smul (isHomogeneous_pderiv hF_hom i)] at hgi
        exact (mul_eq_zero.mp hgi).resolve_left (pow_ne_zero 2 Complex.I_ne_zero)
  · -- u and v are ℝ-linearly independent; derive contradiction via homog3_not_vanish_on_real_plane
    exfalso
    have hli : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      by_contra h
      push Not at h
      exact hdep ⟨a, b, by by_cases ha : a = 0; exact Or.inr (h ha); exact Or.inl ha, hab⟩
    let qbar : Fin 3 → ℂ := fun i => star (q i)
    have hqb_zero : MvPolynomial.eval qbar (homog3 P) = 0 := by
      rw [eval_homog3_conj, hq_zero, star_zero]
    have hqb_grad : ∀ i : Fin 3, MvPolynomial.eval qbar (pderiv i (homog3 P)) = 0 := by
      intro i; rw [eval_pderiv_homog3_conj, hq_grad i, star_zero]
    -- Show homog3 P vanishes on the entire ℂ-span of {q, qbar}
    let f : Polynomial ℂ :=
      MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (q i) + Polynomial.C (qbar i) * Polynomial.X) (homog3 P)
    let g : Polynomial ℂ :=
      MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (q i) * Polynomial.X + Polynomial.C (qbar i)) (homog3 P)
    have hf_eval : ∀ t : ℂ, f.eval t = MvPolynomial.eval (q + t • qbar) (homog3 P) := by
      intro t
      have hgen : ∀ R : MvPolynomial (Fin 3) ℂ,
          (MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (q i) + Polynomial.C (qbar i) * Polynomial.X) R).eval t =
            MvPolynomial.eval (q + t • qbar) R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C r => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
        | mul_X p₁ i hp₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
            Polynomial.eval_X, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp₁]
          ring
      exact hgen (homog3 P)
    have hg_eval : ∀ s : ℂ, g.eval s = MvPolynomial.eval (s • q + qbar) (homog3 P) := by
      intro s
      have hgen : ∀ R : MvPolynomial (Fin 3) ℂ,
          (MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (q i) * Polynomial.X + Polynomial.C (qbar i)) R).eval s =
            MvPolynomial.eval (s • q + qbar) R := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C r => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
        | mul_X p₁ i hp₁ =>
          simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
            Polynomial.eval_X, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp₁]
          ring
      exact hgen (homog3 P)
    have hf_deriv0 : f.derivative.eval 0 = 0 := by
      have hgen : ∀ R : MvPolynomial (Fin 3) ℂ,
          (MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (q i) + Polynomial.C (qbar i) * Polynomial.X) R).derivative.eval 0 =
            ∑ i : Fin 3, qbar i * MvPolynomial.eval q (pderiv i R) := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C r => simp
        | add p₁ p₂ hp₁ hp₂ =>
          simp only [map_add, Polynomial.eval_add, hp₁, hp₂,
            mul_add, Finset.sum_add_distrib]
        | mul_X p₁ j hp₁ =>
          have hev0 : (MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (q i) + Polynomial.C (qbar i) * Polynomial.X) p₁).eval 0 =
              MvPolynomial.eval q p₁ := by
            clear hp₁
            induction p₁ using MvPolynomial.induction_on with
            | C r => simp
            | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
            | mul_X a k ha => simp [ha]
          simp only [map_mul, map_add, aeval_X, Polynomial.derivative_mul,
            Polynomial.derivative_C, zero_add, Polynomial.derivative_X, mul_one, zero_mul,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            mul_zero, add_zero, hp₁, hev0, pderiv_mul, eval_X, mul_add, Finset.sum_add_distrib]
          have hs1 : (∑ i : Fin 3, qbar i * MvPolynomial.eval q (pderiv i p₁)) * q j =
              ∑ i : Fin 3, qbar i * (MvPolynomial.eval q (pderiv i p₁) * q j) := by
            rw [sum_mul]; refine sum_congr rfl fun i _ => by ring
          have hs2 : ∑ i : Fin 3, qbar i * (MvPolynomial.eval q p₁ * MvPolynomial.eval q (pderiv i (X j))) =
              MvPolynomial.eval q p₁ * qbar j := by
            have ht : ∀ i : Fin 3,
                qbar i * (MvPolynomial.eval q p₁ * MvPolynomial.eval q (pderiv i (X j))) =
                if i = j then MvPolynomial.eval q p₁ * qbar j else 0 := by
              intro i; by_cases hij : i = j
              · subst hij; simp [mul_comm]
              · simp [hij, pderiv_X_of_ne (Ne.symm hij)]
            rw [Finset.sum_congr rfl (fun i _ => ht i)]
            simp
          rw [hs1, hs2]
      rw [hgen (homog3 P)]
      simp [hq_grad]
    have hg_deriv0 : g.derivative.eval 0 = 0 := by
      have hgen : ∀ R : MvPolynomial (Fin 3) ℂ,
          (MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (q i) * Polynomial.X + Polynomial.C (qbar i)) R).derivative.eval 0 =
            ∑ i : Fin 3, q i * MvPolynomial.eval qbar (pderiv i R) := by
        intro R
        induction R using MvPolynomial.induction_on with
        | C r => simp
        | add p₁ p₂ hp₁ hp₂ =>
          simp only [map_add, Polynomial.eval_add, hp₁, hp₂, mul_add, Finset.sum_add_distrib]
        | mul_X p₁ j hp₁ =>
          have hev0 : (MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (q i) * Polynomial.X + Polynomial.C (qbar i)) p₁).eval 0 =
              MvPolynomial.eval qbar p₁ := by
            clear hp₁
            induction p₁ using MvPolynomial.induction_on with
            | C r => simp
            | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
            | mul_X a k ha => simp [ha]
          simp only [map_mul, map_add, aeval_X, Polynomial.derivative_mul,
            Polynomial.derivative_C, add_zero, Polynomial.derivative_X, mul_one, zero_mul,
            zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            mul_zero, hp₁, hev0, pderiv_mul, eval_X, mul_add, Finset.sum_add_distrib]
          have hs1 : (∑ i : Fin 3, q i * MvPolynomial.eval qbar (pderiv i p₁)) * qbar j =
              ∑ i : Fin 3, q i * (MvPolynomial.eval qbar (pderiv i p₁) * qbar j) := by
            rw [sum_mul]; refine sum_congr rfl fun i _ => by ring
          have hs2 : ∑ i : Fin 3, q i * (MvPolynomial.eval qbar p₁ * MvPolynomial.eval qbar (pderiv i (X j))) =
              MvPolynomial.eval qbar p₁ * q j := by
            have ht : ∀ i : Fin 3,
                q i * (MvPolynomial.eval qbar p₁ * MvPolynomial.eval qbar (pderiv i (X j))) =
                if i = j then MvPolynomial.eval qbar p₁ * q j else 0 := by
              intro i; by_cases hij : i = j
              · subst hij; simp [mul_comm]
              · simp [hij, pderiv_X_of_ne (Ne.symm hij)]
            rw [Finset.sum_congr rfl (fun i _ => ht i)]
            simp
          rw [hs1, hs2, add_comm]
      rw [hgen (homog3 P)]
      simp [hqb_grad]
    have hdeg_aeval : ∀ (u : Fin 3 → Polynomial ℂ),
        (∀ i : Fin 3, (u i).natDegree ≤ 1) →
        (MvPolynomial.aeval u (homog3 P)).natDegree ≤ 3 := by
      intro u hu
      rw [(homog3 P).as_sum, map_sum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
      have hdeg : d 0 + d 1 + d 2 = 3 := by
        have hsum := hF_hom (MvPolynomial.mem_support_iff.mp hd)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by intro; rfl), Fin.sum_univ_three] at hsum
        simpa [add_assoc] using hsum
      rw [monomial_fin3_eq, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, aeval_C,
        aeval_X, aeval_X, aeval_X, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul, mul_one]
      have h0 := Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left (d 0) (hu 0)).trans_eq (mul_one _))
      have h1 := Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left (d 1) (hu 1)).trans_eq (mul_one _))
      have h2 := Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left (d 2) (hu 2)).trans_eq (mul_one _))
      have m1 := Polynomial.natDegree_C_mul_le ((homog3 P).coeff d) ((u 0) ^ (d 0))
      have m2 := Polynomial.natDegree_mul_le (p := Polynomial.C ((homog3 P).coeff d) * (u 0) ^ (d 0)) (q := (u 1) ^ (d 1))
      have m3 := Polynomial.natDegree_mul_le (p := Polynomial.C ((homog3 P).coeff d) * (u 0) ^ (d 0) * (u 1) ^ (d 1)) (q := (u 2) ^ (d 2))
      omega
    have hdeg_f : f.natDegree ≤ 3 := by
      refine hdeg_aeval _ fun i => ?_
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hdeg_g : g.natDegree ≤ 3 := by
      refine hdeg_aeval _ fun i => ?_
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hf0 : f.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hf_eval 0]; simpa using hq_zero
    have hf1 : f.coeff 1 = 0 := by
      have hd := Polynomial.coeff_zero_eq_eval_zero f.derivative
      rw [Polynomial.coeff_derivative] at hd
      simp [hf_deriv0] at hd
      exact hd
    have hg0 : g.coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, hg_eval 0]; simpa using hqb_zero
    have hg1 : g.coeff 1 = 0 := by
      have hd := Polynomial.coeff_zero_eq_eval_zero g.derivative
      rw [Polynomial.coeff_derivative] at hd
      simp [hg_deriv0] at hd
      exact hd
    have hf_form : ∀ t : ℂ, f.eval t = f.coeff 2 * t ^ 2 + f.coeff 3 * t ^ 3 := by
      intro t
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_f), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        hf0, hf1]
      ring
    have hg_form : ∀ s : ℂ, g.eval s = g.coeff 2 * s ^ 2 + g.coeff 3 * s ^ 3 := by
      intro s
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_g), Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
        hg0, hg1]
      ring
    have hrel : ∀ s : ℂ, s ≠ 0 → g.coeff 2 * s ^ 2 + g.coeff 3 * s ^ 3 = f.coeff 2 * s + f.coeff 3 := by
      intro s hs
      have h1 : g.eval s = s ^ 3 * f.eval s⁻¹ := by
        have hvec : s • q + qbar = s • (q + s⁻¹ • qbar) := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hs]
        rw [hg_eval s, hf_eval s⁻¹, ← eval_homog_smul hF_hom s, ← hvec]
      rw [hg_form s, hf_form s⁻¹] at h1
      rw [h1]; field_simp [hs]
    have hf_zero : ∀ t : ℂ, f.eval t = 0 := by
      let D : Polynomial ℂ := Polynomial.C (g.coeff 3) * Polynomial.X ^ 3 +
        Polynomial.C (g.coeff 2) * Polynomial.X ^ 2 -
        Polynomial.C (f.coeff 2) * Polynomial.X - Polynomial.C (f.coeff 3)
      have hD_eval : ∀ s : ℂ, s ≠ 0 → D.eval s = 0 := by
        intro s hs
        simp only [D, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        have := hrel s hs; linear_combination this
      have hD_zero : D = 0 := by
        by_contra hne
        have hfin : ({s : ℂ | s ≠ 0}).Finite := by
          refine (D.roots.toFinset.finite_toSet).subset fun s hs => ?_
          simp [Polynomial.mem_roots hne, Polynomial.IsRoot, hD_eval s hs]
        exact Set.infinite_univ (hfin.union (Set.finite_singleton 0) |>.subset fun s _ => by
          by_cases hs : s = 0; exact Or.inr hs; exact Or.inl hs)
      have hc2 : f.coeff 2 = 0 := by
        have := congrArg (fun p : Polynomial ℂ => p.coeff 1) hD_zero
        simp [D] at this; exact this
      have hc3 : f.coeff 3 = 0 := by
        have := congrArg (fun p : Polynomial ℂ => p.coeff 0) hD_zero
        simp [D] at this; exact this
      intro t; rw [hf_form t, hc2, hc3]; ring
    have hspan : ∀ s t : ℂ, MvPolynomial.eval (s • q + t • qbar) (homog3 P) = 0 := by
      intro s t
      by_cases hs : s = 0
      · subst hs; simp only [zero_smul, zero_add, eval_homog_smul hF_hom, hqb_zero, mul_zero]
      · have hvec : s • q + t • qbar = s • (q + (t / s) • qbar) := by
          ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hs]
        rw [hvec, eval_homog_smul hF_hom, ← hf_eval (t / s), hf_zero (t / s), mul_zero]
    refine homog3_not_vanish_on_real_plane hP_irr hP_deg u v hli fun a b => ?_
    have hvec : (fun i : Fin 3 => ((a * u i + b * v i : ℝ) : ℂ)) =
        (((a : ℂ) - (b : ℂ) * Complex.I) / 2) • q + (((a : ℂ) + (b : ℂ) * Complex.I) / 2) • qbar := by
      ext i
      have hqi : q i = (u i : ℂ) + (v i : ℂ) * Complex.I := (Complex.re_add_im (q i)).symm
      have hqbi : qbar i = (u i : ℂ) - (v i : ℂ) * Complex.I := by
        dsimp [qbar]; rw [hqi]; simp [sub_eq_add_neg]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hqi, hqbi, Complex.ofReal_add,
        Complex.ofReal_mul]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (b : ℂ) * (v i : ℂ) * hI2
    rw [hvec]
    exact hspan _ _

lemma cusp_normal_form_lower {K : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP_irr : Irreducible P) (hP_deg : P.totalDegree = 3)
    {s S₀ O_out O_sing : Finset ℝ²}
    (hS₀_sub : S₀ ⊆ s) (hpart : s ⊆ S₀ ∪ O_out ∪ O_sing)
    (hO_disj : Disjoint S₀ O_out) (hO_card : O_out.card ≤ K) (hSing_card : O_sing.card ≤ 1)
    (hSing_no_secant : ∀ q ∈ O_sing, ∀ x ∈ S₀, ∀ y ∈ S₀, x ≠ y → q ∉ line[ℝ, x, y])
    (hS₀_zero : ∀ x ∈ S₀, MvPolynomial.eval (fun i => x i) P = 0)
    (hS₀_smooth : ∀ x ∈ S₀, ¬ isSingular P x)
    (hO_ne : ∀ o ∈ O_out, MvPolynomial.eval (fun i => o i) P ≠ 0)
    (hN : 5 * K + 30 ≤ s.card)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : M.det ≠ 0)
    (a b c d : ℂ) (ha : a ≠ 0)
    (hQ : substMat M (homog3 P) =
      C a * X 0 ^ 3 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 + C d * X 1 ^ 3 + X 1 ^ 2 * X 2) :
    s.card < (ordinaryLines s).card + (94 * K + 107) := by
  let Q := substMat M (homog3 P)
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMu
  have hMinv_det : M⁻¹.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hMM
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  let wOf : ℝ² → Fin 3 → ℂ := fun x => M⁻¹.mulVec ![(x 0 : ℂ), (x 1 : ℂ), 1]
  have hw_zero : ∀ x ∈ S₀, MvPolynomial.eval (wOf x) Q = 0 := by
    intro x hx
    rw [eval_substMat, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec, eval_homog3_one,
      hS₀_zero x hx, Complex.ofReal_zero]
  have hw_y_ne : ∀ x ∈ S₀, wOf x 1 ≠ 0 := by
    intro x hx hy0
    have hq0 := hw_zero x hx
    rw [show Q = substMat M (homog3 P) from rfl, hQ] at hq0
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, hy0, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul, add_zero] at hq0
    have hx0 : wOf x 0 = 0 := by
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hq0).resolve_left ha)
    -- Then wOf x = (wOf x 2) • ![0, 0, 1], so Q is singular at wOf x, contradicting smoothness at x!
    have hgrad_zero : ∀ j : Fin 3, MvPolynomial.eval (wOf x) (pderiv j Q) = 0 := by
      intro j
      rw [show Q = substMat M (homog3 P) from rfl, hQ]
      fin_cases j <;>
        simp [hx0, hy0]
    obtain ⟨i, hi⟩ := (homog3_smooth_iff (le_of_eq hP_deg) (hS₀_zero x hx)).mp (hS₀_smooth x hx)
    apply hi
    have hdot := grad_dot_substMat M (homog3 P) (wOf x) (M⁻¹.mulVec (Pi.single i 1))
    have hMx : M.mulVec (wOf x) = ![(x 0 : ℂ), (x 1 : ℂ), 1] := by
      rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    have hMe : M.mulVec (M⁻¹.mulVec (Pi.single i 1)) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    rw [hMx, hMe] at hdot
    change ∑ j : Fin 3, MvPolynomial.eval (wOf x) (pderiv j Q) *
        (M⁻¹.mulVec (Pi.single i 1)) j = _ at hdot
    simp only [hgrad_zero, zero_mul, Finset.sum_const_zero] at hdot
    have hrhs : ∑ k : Fin 3, MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv k (homog3 P)) *
        (Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ) k) =
        MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv i (homog3 P)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hi'; exact (hi' (Finset.mem_univ i)).elim
    rw [hrhs] at hdot
    exact hdot.symm
  have hw_z : ∀ x ∈ S₀,
      wOf x 2 / wOf x 1 = -(a * (wOf x 0 / wOf x 1) ^ 3 + b * (wOf x 0 / wOf x 1) ^ 2 +
        c * (wOf x 0 / wOf x 1) + d) := by
    intro x hx
    have hy := hw_y_ne x hx
    have hq0 := hw_zero x hx
    rw [show Q = substMat M (homog3 P) from rfl, hQ] at hq0
    simp only [map_add, map_mul, map_pow, eval_C, eval_X] at hq0
    field_simp [hy]
    linear_combination hq0
  let uOf : ℝ² → ℂ := fun x => wOf x 0 / wOf x 1
  let φ : ℝ² → ℂ := fun x => uOf x + b / (3 * a)
  refine ordinaryLines_lower_of_group_law hS₀_sub hpart hO_disj hO_card hSing_card hSing_no_secant
    φ ?_ ?_ ?_ ?_ ?_ hN
  · -- Injectivity of φ on S₀
    intro x₁ hx₁ x₂ hx₂ hφ
    have hu : uOf x₁ = uOf x₂ := by dsimp [φ] at hφ; linear_combination hφ
    have hy₁ := hw_y_ne x₁ hx₁
    have hy₂ := hw_y_ne x₂ hx₂
    have hprop : wOf x₁ = (wOf x₁ 1 / wOf x₂ 1) • wOf x₂ := by
      ext i; fin_cases i
      · change wOf x₁ 0 = (wOf x₁ 1 / wOf x₂ 1) * wOf x₂ 0
        have : wOf x₁ 0 / wOf x₁ 1 = wOf x₂ 0 / wOf x₂ 1 := hu
        field_simp [hy₁, hy₂] at this ⊢; linear_combination this
      · change wOf x₁ 1 = (wOf x₁ 1 / wOf x₂ 1) * wOf x₂ 1
        rw [div_mul_cancel₀ _ hy₂]
      · change wOf x₁ 2 = (wOf x₁ 1 / wOf x₂ 1) * wOf x₂ 2
        have hz₁ := hw_z x₁ hx₁; have hz₂ := hw_z x₂ hx₂
        have hu' : wOf x₁ 0 / wOf x₁ 1 = wOf x₂ 0 / wOf x₂ 1 := hu
        have hz : wOf x₁ 2 / wOf x₁ 1 = wOf x₂ 2 / wOf x₂ 1 := by rw [hz₁, hz₂, hu']
        field_simp [hy₁, hy₂] at hz ⊢; linear_combination hz
    have hM_eq : ![(x₁ 0 : ℂ), (x₁ 1 : ℂ), 1] = (wOf x₁ 1 / wOf x₂ 1) • ![(x₂ 0 : ℂ), (x₂ 1 : ℂ), 1] := by
      have := congrArg M.mulVec hprop
      rw [Matrix.mulVec_smul] at this
      simpa [wOf, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec] using this
    have hlam : wOf x₁ 1 / wOf x₂ 1 = 1 := by
      have := congrArg (fun f : Fin 3 → ℂ => f 2) hM_eq
      simpa using this.symm
    rw [hlam, one_smul] at hM_eq
    ext i; fin_cases i
    · have := congrArg (fun f : Fin 3 → ℂ => f 0) hM_eq; exact Complex.ofReal_injective (by simpa using this)
    · have := congrArg (fun f : Fin 3 → ℂ => f 1) hM_eq; exact Complex.ofReal_injective (by simpa using this)
  · -- |G[2]| ≤ 4 (in fact ≤ 1 in ℂ)
    intro c₀
    refine (Finset.card_le_one.mpr fun y₁ h₁ y₂ h₂ => ?_).trans (by decide : 1 ≤ 4)
    have hy₁ := (mem_filter.mp h₁).2
    have hy₂ := (mem_filter.mp h₂).2
    have h2 : (2 : ℂ) * (y₁ - y₂) = 0 := by linear_combination hy₁ - hy₂
    have hsub := (mul_eq_zero.mp h2).resolve_left (by norm_num)
    exact sub_eq_zero.mp hsub
  · -- |G[3]| ≤ 9 (in fact ≤ 1 in ℂ)
    refine (Finset.card_le_one.mpr fun y₁ h₁ y₂ h₂ => ?_).trans (by decide : 1 ≤ 9)
    have hy₁ := (mem_filter.mp h₁).2
    have hy₂ := (mem_filter.mp h₂).2
    have h3 : (3 : ℂ) * (y₁ - y₂) = 0 := by linear_combination hy₁ - hy₂
    have hsub := (mul_eq_zero.mp h3).resolve_left (by norm_num)
    exact sub_eq_zero.mp hsub
  · -- Forward collinearity
    intro x hx y hy z hz hxy hzx hzy hzL
    have hdet0 := det_collinear_fin3 hxy hzL
    have hdet_w : Matrix.det (Matrix.of ![wOf x, wOf y, wOf z]) = 0 := by
      rw [show Matrix.of ![wOf x, wOf y, wOf z] = Matrix.of ![M⁻¹.mulVec _, M⁻¹.mulVec _, M⁻¹.mulVec _] from rfl,
        det_mulVec_fin3, hdet0, mul_zero]
    have hwx : wOf x = (wOf x 1) • ![uOf x, 1, -(a * uOf x ^ 3 + b * uOf x ^ 2 + c * uOf x + d)] := by
      ext i; fin_cases i
      · simp [uOf, mul_div_cancel₀ _ (hw_y_ne x hx)]
      · simp
      · simp only [Pi.smul_apply, smul_eq_mul]
        have := hw_z x hx; rw [← this]; exact (mul_div_cancel₀ _ (hw_y_ne x hx)).symm
    have hwy : wOf y = (wOf y 1) • ![uOf y, 1, -(a * uOf y ^ 3 + b * uOf y ^ 2 + c * uOf y + d)] := by
      ext i; fin_cases i
      · simp [uOf, mul_div_cancel₀ _ (hw_y_ne y hy)]
      · simp
      · simp only [Pi.smul_apply, smul_eq_mul]
        have := hw_z y hy; rw [← this]; exact (mul_div_cancel₀ _ (hw_y_ne y hy)).symm
    have hwz : wOf z = (wOf z 1) • ![uOf z, 1, -(a * uOf z ^ 3 + b * uOf z ^ 2 + c * uOf z + d)] := by
      ext i; fin_cases i
      · simp [uOf, mul_div_cancel₀ _ (hw_y_ne z hz)]
      · simp
      · simp only [Pi.smul_apply, smul_eq_mul]
        have := hw_z z hz; rw [← this]; exact (mul_div_cancel₀ _ (hw_y_ne z hz)).symm
    rw [hwx, hwy, hwz, Matrix.det_fin_three] at hdet_w
    simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hdet_w
    have hfac : wOf x 1 * wOf y 1 * wOf z 1 *
        ((uOf x - uOf y) * (uOf y - uOf z) * (uOf z - uOf x) *
          (a * (uOf x + uOf y + uOf z) + b)) = 0 := by
      linear_combination hdet_w
    have hne1 : wOf x 1 * wOf y 1 * wOf z 1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hw_y_ne x hx) (hw_y_ne y hy)) (hw_y_ne z hz)
    have hfac2 := (mul_eq_zero.mp hfac).resolve_left hne1
    have hu_inj : ∀ p ∈ S₀, ∀ q ∈ S₀, uOf p = uOf q → p = q := by
      intro p hp q hq hu
      have hp_y := hw_y_ne p hp; have hq_y := hw_y_ne q hq
      have hprop : wOf p = (wOf p 1 / wOf q 1) • wOf q := by
        ext i; fin_cases i
        · change wOf p 0 = (wOf p 1 / wOf q 1) * wOf q 0
          dsimp [uOf] at hu; field_simp [hp_y, hq_y] at hu ⊢; linear_combination hu
        · change wOf p 1 = (wOf p 1 / wOf q 1) * wOf q 1
          rw [div_mul_cancel₀ _ hq_y]
        · change wOf p 2 = (wOf p 1 / wOf q 1) * wOf q 2
          have hzp := hw_z p hp; have hzq := hw_z q hq
          have hu' : wOf p 0 / wOf p 1 = wOf q 0 / wOf q 1 := hu
          have hz' : wOf p 2 / wOf p 1 = wOf q 2 / wOf q 1 := by rw [hzp, hzq, hu']
          field_simp [hp_y, hq_y] at hz' ⊢; linear_combination hz'
      have hMeq : ![(p 0 : ℂ), (p 1 : ℂ), 1] = (wOf p 1 / wOf q 1) • ![(q 0 : ℂ), (q 1 : ℂ), 1] := by
        have := congrArg M.mulVec hprop
        rw [Matrix.mulVec_smul] at this
        simpa [wOf, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec] using this
      have hlam : wOf p 1 / wOf q 1 = 1 := by
        have := congrArg (fun f : Fin 3 → ℂ => f 2) hMeq; simpa using this.symm
      rw [hlam, one_smul] at hMeq
      ext i; fin_cases i
      · exact Complex.ofReal_injective (by simpa using congrArg (fun f : Fin 3 → ℂ => f 0) hMeq)
      · exact Complex.ofReal_injective (by simpa using congrArg (fun f : Fin 3 → ℂ => f 1) hMeq)
    have huxy : uOf x - uOf y ≠ 0 := sub_ne_zero.mpr fun h => hxy (hu_inj x hx y hy h)
    have huyz : uOf y - uOf z ≠ 0 := sub_ne_zero.mpr fun h => hzy.symm (hu_inj y hy z hz h)
    have huzx : uOf z - uOf x ≠ 0 := sub_ne_zero.mpr fun h => hzx (hu_inj z hz x hx h)
    have hlin : a * (uOf x + uOf y + uOf z) + b = 0 :=
      (mul_eq_zero.mp hfac2).resolve_left (mul_ne_zero (mul_ne_zero huxy huyz) huzx)
    dsimp [φ]
    field_simp [ha]
    linear_combination 3 * hlin
  · -- Tangency bound ≤ 45
    intro o ho
    refine tangency_card_le_45 hP_irr hP_deg M hM Q 1 one_ne_zero (by simp [Q])
      S₀ hS₀_zero o (hO_ne o ho) _ (filter_subset _ _) fun x hx => ?_
    obtain ⟨hxS, y, hyS, hyx, h2xy, hoL⟩ := mem_filter.mp hx
    refine ⟨y, hyS, hyx, hoL, ?_⟩
    have hlin : a * (2 * uOf x + uOf y) + b = 0 := by
      dsimp [φ] at h2xy
      field_simp [ha] at h2xy
      linear_combination h2xy / 3
    have hwx : wOf x = (wOf x 1) • ![uOf x, 1, -(a * uOf x ^ 3 + b * uOf x ^ 2 + c * uOf x + d)] := by
      ext i; fin_cases i
      · simp [uOf, mul_div_cancel₀ _ (hw_y_ne x hxS)]
      · simp
      · simp only [Pi.smul_apply, smul_eq_mul]
        have := hw_z x hxS; rw [← this]; exact (mul_div_cancel₀ _ (hw_y_ne x hxS)).symm
    have hwy : wOf y = (wOf y 1) • ![uOf y, 1, -(a * uOf y ^ 3 + b * uOf y ^ 2 + c * uOf y + d)] := by
      ext i; fin_cases i
      · simp [uOf, mul_div_cancel₀ _ (hw_y_ne y hyS)]
      · simp
      · simp only [Pi.smul_apply, smul_eq_mul]
        have := hw_z y hyS; rw [← this]; exact (mul_div_cancel₀ _ (hw_y_ne y hyS)).symm
    rw [Fin.sum_univ_three]
    change MvPolynomial.eval (wOf x) (pderiv 0 Q) * wOf y 0 +
      MvPolynomial.eval (wOf x) (pderiv 1 Q) * wOf y 1 +
      MvPolynomial.eval (wOf x) (pderiv 2 Q) * wOf y 2 = 0
    rw [show Q = substMat M (homog3 P) from rfl, hQ, hwx, hwy]
    simp only [pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
      map_add, map_mul, map_pow, map_natCast, zero_mul, mul_zero,
      add_zero, zero_add, mul_one, eval_C, eval_X, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    linear_combination -(wOf x 1 ^ 2 * wOf y 1 * (uOf y - uOf x) ^ 2) * hlin

lemma node_normal_form_lower {K : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP_irr : Irreducible P) (hP_deg : P.totalDegree = 3)
    {s S₀ O_out O_sing : Finset ℝ²}
    (hS₀_sub : S₀ ⊆ s) (hpart : s ⊆ S₀ ∪ O_out ∪ O_sing)
    (hO_disj : Disjoint S₀ O_out) (hO_card : O_out.card ≤ K) (hSing_card : O_sing.card ≤ 1)
    (hSing_no_secant : ∀ q ∈ O_sing, ∀ x ∈ S₀, ∀ y ∈ S₀, x ≠ y → q ∉ line[ℝ, x, y])
    (hS₀_zero : ∀ x ∈ S₀, MvPolynomial.eval (fun i => x i) P = 0)
    (hS₀_smooth : ∀ x ∈ S₀, ¬ isSingular P x)
    (hO_ne : ∀ o ∈ O_out, MvPolynomial.eval (fun i => o i) P ≠ 0)
    (hN : 5 * K + 30 ≤ s.card)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : M.det ≠ 0)
    (a b c d : ℂ) (ha : a ≠ 0) (hd : d ≠ 0)
    (hQ : substMat M (homog3 P) =
      C a * X 0 ^ 3 + C b * X 0 ^ 2 * X 1 + C c * X 0 * X 1 ^ 2 + C d * X 1 ^ 3 + X 0 * X 1 * X 2) :
    s.card < (ordinaryLines s).card + (94 * K + 107) := by
  let Q := substMat M (homog3 P)
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMu
  let wOf : ℝ² → Fin 3 → ℂ := fun x => M⁻¹.mulVec ![(x 0 : ℂ), (x 1 : ℂ), 1]
  have hw_zero : ∀ x ∈ S₀, MvPolynomial.eval (wOf x) Q = 0 := by
    intro x hx
    rw [eval_substMat, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec, eval_homog3_one,
      hS₀_zero x hx, Complex.ofReal_zero]
  have hw_not_001 : ∀ x ∈ S₀, ¬ (wOf x 0 = 0 ∧ wOf x 1 = 0) := by
    intro x hx ⟨hx0, hy0⟩
    have hgrad_zero : ∀ j : Fin 3, MvPolynomial.eval (wOf x) (pderiv j Q) = 0 := by
      intro j
      rw [show Q = substMat M (homog3 P) from rfl, hQ]
      fin_cases j <;>
        simp [hx0, hy0]
    obtain ⟨i, hi⟩ := (homog3_smooth_iff (le_of_eq hP_deg) (hS₀_zero x hx)).mp (hS₀_smooth x hx)
    apply hi
    have hdot := grad_dot_substMat M (homog3 P) (wOf x) (M⁻¹.mulVec (Pi.single i 1))
    have hMx : M.mulVec (wOf x) = ![(x 0 : ℂ), (x 1 : ℂ), 1] := by
      rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    have hMe : M.mulVec (M⁻¹.mulVec (Pi.single i 1)) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    rw [hMx, hMe] at hdot
    change ∑ j : Fin 3, MvPolynomial.eval (wOf x) (pderiv j Q) *
        (M⁻¹.mulVec (Pi.single i 1)) j = _ at hdot
    simp only [hgrad_zero, zero_mul, Finset.sum_const_zero] at hdot
    have hrhs : ∑ k : Fin 3, MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv k (homog3 P)) *
        (Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ) k) =
        MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv i (homog3 P)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hi'; exact (hi' (Finset.mem_univ i)).elim
    rw [hrhs] at hdot
    exact hdot.symm
  have hw_xy_ne : ∀ x ∈ S₀, wOf x 0 ≠ 0 ∧ wOf x 1 ≠ 0 := by
    intro x hx
    have hq0 := hw_zero x hx
    rw [show Q = substMat M (homog3 P) from rfl, hQ] at hq0
    simp only [map_add, map_mul, map_pow, eval_C, eval_X] at hq0
    constructor
    · intro hx0
      rw [hx0] at hq0
      simp only [zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), mul_zero,
        zero_mul, zero_add, add_zero] at hq0
      have hy0 : wOf x 1 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hq0).resolve_left hd)
      exact hw_not_001 x hx ⟨hx0, hy0⟩
    · intro hy0
      rw [hy0] at hq0
      simp only [zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 2 ≠ 0), mul_zero,
        zero_mul, add_zero] at hq0
      have hx0 : wOf x 0 = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hq0).resolve_left ha)
      exact hw_not_001 x hx ⟨hx0, hy0⟩
  -- Pick a cube root α of a / (-d) so α^3 = -a / d (i.e. d * α^3 + a = 0)
  obtain ⟨α, hα_root⟩ : ∃ α : ℂ, α ^ 3 = -(a / d) := by
    let p3 : Polynomial ℂ := Polynomial.X ^ 3 + Polynomial.C (a / d)
    have hp3_deg : p3.degree ≠ 0 := by
      have hdeg : p3.natDegree = 3 := by
        have h1 : (Polynomial.X ^ 3 : Polynomial ℂ).natDegree = 3 := Polynomial.natDegree_X_pow 3
        have h2 : (Polynomial.C (a / d) : Polynomial ℂ).natDegree < (Polynomial.X ^ 3 : Polynomial ℂ).natDegree := by
          simp [h1]
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2, h1]
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root p3 hp3_deg
    refine ⟨α, ?_⟩
    simp only [p3, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hα
    linear_combination hα
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hα_root
    exact div_ne_zero ha hd (neg_eq_zero.mp hα_root.symm)
  let uOf : ℝ² → ℂ := fun x => wOf x 0 / wOf x 1
  have hu_ne : ∀ x ∈ S₀, uOf x ≠ 0 := fun x hx => div_ne_zero (hw_xy_ne x hx).1 (hw_xy_ne x hx).2
  have hw_z : ∀ x ∈ S₀,
      wOf x 2 / wOf x 1 = -(a * uOf x ^ 3 + b * uOf x ^ 2 + c * uOf x + d) / uOf x := by
    intro x hx
    have hx0 := (hw_xy_ne x hx).1
    have hy0 := (hw_xy_ne x hx).2
    have hq0 := hw_zero x hx
    rw [show Q = substMat M (homog3 P) from rfl, hQ] at hq0
    simp only [map_add, map_mul, map_pow, eval_C, eval_X] at hq0
    dsimp only [uOf]
    field_simp [hx0, hy0]
    linear_combination hq0
  let φ : ℝ² → Additive ℂˣ := fun x =>
    if hx : α * uOf x ≠ 0 then Additive.ofMul (Units.mk0 (α * uOf x) hx) else 0
  have hφ_val : ∀ x ∈ S₀, (Additive.toMul (φ x)).val = α * uOf x := by
    intro x hx
    have hne : α * uOf x ≠ 0 := mul_ne_zero hα_ne (hu_ne x hx)
    dsimp only [φ]
    rw [dif_pos hne]
    simp
  have hu_inj : ∀ p ∈ S₀, ∀ q ∈ S₀, uOf p = uOf q → p = q := by
    intro p hp q hq hu
    have hp_y := (hw_xy_ne p hp).2; have hq_y := (hw_xy_ne q hq).2
    have hprop : wOf p = (wOf p 1 / wOf q 1) • wOf q := by
      ext i; fin_cases i
      · change wOf p 0 = (wOf p 1 / wOf q 1) * wOf q 0
        dsimp [uOf] at hu; field_simp [hp_y, hq_y] at hu ⊢; linear_combination hu
      · change wOf p 1 = (wOf p 1 / wOf q 1) * wOf q 1
        rw [div_mul_cancel₀ _ hq_y]
      · change wOf p 2 = (wOf p 1 / wOf q 1) * wOf q 2
        have hzp := hw_z p hp; have hzq := hw_z q hq
        have hz' : wOf p 2 / wOf p 1 = wOf q 2 / wOf q 1 := by rw [hzp, hzq, hu]
        field_simp [hp_y, hq_y] at hz' ⊢; linear_combination hz'
    have hMeq : ![(p 0 : ℂ), (p 1 : ℂ), 1] = (wOf p 1 / wOf q 1) • ![(q 0 : ℂ), (q 1 : ℂ), 1] := by
      have := congrArg M.mulVec hprop
      rw [Matrix.mulVec_smul] at this
      simpa [wOf, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec] using this
    have hlam : wOf p 1 / wOf q 1 = 1 := by
      have := congrArg (fun f : Fin 3 → ℂ => f 2) hMeq; simpa using this.symm
    rw [hlam, one_smul] at hMeq
    ext i; fin_cases i
    · exact Complex.ofReal_injective (by simpa using congrArg (fun f : Fin 3 → ℂ => f 0) hMeq)
    · exact Complex.ofReal_injective (by simpa using congrArg (fun f : Fin 3 → ℂ => f 1) hMeq)
  refine ordinaryLines_lower_of_group_law hS₀_sub hpart hO_disj hO_card hSing_card hSing_no_secant
    φ ?_ ?_ ?_ ?_ ?_ hN
  · -- Injectivity of φ on S₀
    intro x₁ hx₁ x₂ hx₂ hφ
    have heq : (Additive.toMul (φ x₁)).val = (Additive.toMul (φ x₂)).val := by rw [hφ]
    rw [hφ_val x₁ hx₁, hφ_val x₂ hx₂] at heq
    exact hu_inj x₁ hx₁ x₂ hx₂ (mul_left_cancel₀ hα_ne heq)
  · -- |G[2]| ≤ 4 (in fact ≤ 2 in ℂˣ)
    intro c₀
    let p2 : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C (Additive.toMul c₀).val
    have hp2_ne : p2 ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial ℂ => p.coeff 2) h0
      simp [p2] at this
    have hp2_deg : p2.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    calc _ ≤ p2.roots.toFinset.card := by
          refine card_le_card_of_injOn (fun y : Additive ℂˣ => (Additive.toMul y).val) ?_ ?_
          · intro y hy
            have hy2 : y + y = c₀ := (mem_filter.mp hy).2
            simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp2_ne,
              Polynomial.IsRoot, p2, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_C]
            have hmul : (Additive.toMul y).val * (Additive.toMul y).val = (Additive.toMul c₀).val := by
              have := congrArg (fun g : Additive ℂˣ => (Additive.toMul g).val) hy2
              simpa [toMul_add, Units.val_mul] using this
            rw [sq, hmul, sub_self]
          · intro y₁ _ y₂ _ heq
            exact Additive.toMul.injective (Units.ext heq)
      _ ≤ p2.roots.card := Multiset.toFinset_card_le _
      _ ≤ p2.natDegree := Polynomial.card_roots' _
      _ ≤ 4 := hp2_deg.trans (by decide)
  · -- |G[3]| ≤ 9 (in fact ≤ 3 in ℂˣ)
    let p3 : Polynomial ℂ := Polynomial.X ^ 3 - 1
    have hp3_ne : p3 ≠ 0 := by
      intro h0
      have := congrArg (fun p : Polynomial ℂ => p.coeff 3) h0
      simp [p3, Polynomial.coeff_one] at this
    have hp3_deg : p3.natDegree ≤ 3 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    calc _ ≤ p3.roots.toFinset.card := by
          refine card_le_card_of_injOn (fun y : Additive ℂˣ => (Additive.toMul y).val) ?_ ?_
          · intro y hy
            have hy3 : y + y + y = 0 := (mem_filter.mp hy).2
            simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp3_ne,
              Polynomial.IsRoot, p3, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_one]
            have hmul : (Additive.toMul y).val ^ 3 = 1 := by
              have := congrArg (fun g : Additive ℂˣ => (Additive.toMul g).val) hy3
              simp only [toMul_add, toMul_zero, Units.val_mul, Units.val_one] at this
              linear_combination this
            rw [hmul, sub_self]
          · intro y₁ _ y₂ _ heq
            exact Additive.toMul.injective (Units.ext heq)
      _ ≤ p3.roots.card := Multiset.toFinset_card_le _
      _ ≤ p3.natDegree := Polynomial.card_roots' _
      _ ≤ 9 := hp3_deg.trans (by decide)
  · -- Forward collinearity
    intro x hx y hy z hz hxy hzx hzy hzL
    have hdet0 := det_collinear_fin3 hxy hzL
    have hdet_w : Matrix.det (Matrix.of ![wOf x, wOf y, wOf z]) = 0 := by
      rw [show Matrix.of ![wOf x, wOf y, wOf z] = Matrix.of ![M⁻¹.mulVec _, M⁻¹.mulVec _, M⁻¹.mulVec _] from rfl,
        det_mulVec_fin3, hdet0, mul_zero]
    have hmkw : ∀ p ∈ S₀,
        wOf p = (wOf p 1 / uOf p) • ![uOf p ^ 2, uOf p, -(a * uOf p ^ 3 + b * uOf p ^ 2 + c * uOf p + d)] := by
      intro p hp
      have hpy := (hw_xy_ne p hp).2
      have hpu := hu_ne p hp
      ext i; fin_cases i
      · change wOf p 0 = (wOf p 1 / uOf p) * uOf p ^ 2
        dsimp [uOf]; field_simp [hpy, (hw_xy_ne p hp).1]
      · change wOf p 1 = (wOf p 1 / uOf p) * uOf p
        rw [div_mul_cancel₀ _ hpu]
      · change wOf p 2 = (wOf p 1 / uOf p) * -(a * uOf p ^ 3 + b * uOf p ^ 2 + c * uOf p + d)
        have := hw_z p hp; field_simp [hpy, hpu] at this ⊢; linear_combination this
    rw [hmkw x hx, hmkw y hy, hmkw z hz, Matrix.det_fin_three] at hdet_w
    simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hdet_w
    have hfac : (wOf x 1 / uOf x) * (wOf y 1 / uOf y) * (wOf z 1 / uOf z) *
        ((uOf y - uOf x) * (uOf z - uOf x) * (uOf z - uOf y) *
          (a * uOf x * uOf y * uOf z + d)) = 0 := by
      linear_combination hdet_w
    have hne1 : (wOf x 1 / uOf x) * (wOf y 1 / uOf y) * (wOf z 1 / uOf z) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (div_ne_zero (hw_xy_ne x hx).2 (hu_ne x hx))
        (div_ne_zero (hw_xy_ne y hy).2 (hu_ne y hy)))
        (div_ne_zero (hw_xy_ne z hz).2 (hu_ne z hz))
    have huxy : uOf y - uOf x ≠ 0 := sub_ne_zero.mpr fun h => hxy.symm (hu_inj y hy x hx h)
    have huzx : uOf z - uOf x ≠ 0 := sub_ne_zero.mpr fun h => hzx (hu_inj z hz x hx h)
    have huzy : uOf z - uOf y ≠ 0 := sub_ne_zero.mpr fun h => hzy (hu_inj z hz y hy h)
    have hprod0 : a * uOf x * uOf y * uOf z + d = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne1)).resolve_left
        (mul_ne_zero (mul_ne_zero huxy huzx) huzy)
    apply Additive.toMul.injective
    apply Units.ext
    simp only [toMul_add, toMul_zero, Units.val_mul, Units.val_one, hφ_val x hx, hφ_val y hy,
      hφ_val z hz]
    have hmul : α * uOf x * (α * uOf y) * (α * uOf z) = α ^ 3 * (uOf x * uOf y * uOf z) := by ring
    rw [hmul, hα_root]
    field_simp [hd]
    linear_combination -hprod0
  · -- Tangency bound ≤ 45
    intro o ho
    refine tangency_card_le_45 hP_irr hP_deg M hM Q 1 one_ne_zero (by simp [Q])
      S₀ hS₀_zero o (hO_ne o ho) _ (filter_subset _ _) fun x hx => ?_
    obtain ⟨hxS, y, hyS, hyx, h2xy, hoL⟩ := mem_filter.mp hx
    refine ⟨y, hyS, hyx, hoL, ?_⟩
    have hprod0 : a * uOf x ^ 2 * uOf y + d = 0 := by
      have hm := congrArg (fun g : Additive ℂˣ => (Additive.toMul g).val) h2xy
      simp only [toMul_add, toMul_zero, Units.val_mul, Units.val_one, hφ_val x hxS, hφ_val y hyS] at hm
      have hmul : α * uOf x * (α * uOf x) * (α * uOf y) = α ^ 3 * (uOf x ^ 2 * uOf y) := by ring
      rw [hmul, hα_root] at hm
      field_simp [hd] at hm
      linear_combination -hm
    have hmkw : ∀ p ∈ S₀,
        wOf p = (wOf p 1 / uOf p) • ![uOf p ^ 2, uOf p, -(a * uOf p ^ 3 + b * uOf p ^ 2 + c * uOf p + d)] := by
      intro p hp
      have hpy := (hw_xy_ne p hp).2
      have hpu := hu_ne p hp
      ext i; fin_cases i
      · change wOf p 0 = (wOf p 1 / uOf p) * uOf p ^ 2
        dsimp [uOf]; field_simp [hpy, (hw_xy_ne p hp).1]
      · change wOf p 1 = (wOf p 1 / uOf p) * uOf p
        rw [div_mul_cancel₀ _ hpu]
      · change wOf p 2 = (wOf p 1 / uOf p) * -(a * uOf p ^ 3 + b * uOf p ^ 2 + c * uOf p + d)
        have := hw_z p hp; field_simp [hpy, hpu] at this ⊢; linear_combination this
    rw [Fin.sum_univ_three]
    change MvPolynomial.eval (wOf x) (pderiv 0 Q) * wOf y 0 +
      MvPolynomial.eval (wOf x) (pderiv 1 Q) * wOf y 1 +
      MvPolynomial.eval (wOf x) (pderiv 2 Q) * wOf y 2 = 0
    rw [show Q = substMat M (homog3 P) from rfl, hQ, hmkw x hxS, hmkw y hyS]
    simp only [pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
      map_add, map_mul, map_pow, map_natCast, zero_mul, mul_zero,
      add_zero, zero_add, mul_one, one_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    linear_combination -((wOf x 1 / uOf x) ^ 2 * (wOf y 1 / uOf y) * uOf x * (uOf y - uOf x) ^ 2) * hprod0

lemma singular_cubic_lower {K : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP_irr : Irreducible P) (hP_deg : P.totalDegree = 3)
    {s S₀ O_out O_sing : Finset ℝ²}
    (hS₀_sub : S₀ ⊆ s) (hpart : s ⊆ S₀ ∪ O_out ∪ O_sing)
    (hO_disj : Disjoint S₀ O_out) (hO_card : O_out.card ≤ K) (hSing_card : O_sing.card ≤ 1)
    (hSing_no_secant : ∀ q ∈ O_sing, ∀ x ∈ S₀, ∀ y ∈ S₀, x ≠ y → q ∉ line[ℝ, x, y])
    (hS₀_zero : ∀ x ∈ S₀, MvPolynomial.eval (fun i => x i) P = 0)
    (hS₀_smooth : ∀ x ∈ S₀, ¬ isSingular P x)
    (hO_ne : ∀ o ∈ O_out, MvPolynomial.eval (fun i => o i) P ≠ 0)
    (hN : 5 * K + 30 ≤ s.card)
    {q : Fin 3 → ℂ} (hq_ne : q ≠ 0)
    (hq_zero : MvPolynomial.eval q (homog3 P) = 0)
    (hq_grad : ∀ i : Fin 3, MvPolynomial.eval q (pderiv i (homog3 P)) = 0) :
    s.card < (ordinaryLines s).card + (94 * K + 107) := by
  obtain ⟨r, hr_ne, hr_zero, hr_grad⟩ := exists_real_singular_of_singular hP_irr hP_deg hq_ne hq_zero hq_grad
  obtain ⟨M₀, hM₀_det, hM₀_col⟩ := exists_gl3_last_col_real r hr_ne
  let M₀C : Matrix (Fin 3) (Fin 3) ℂ := M₀.map Complex.ofReal
  have hM₀C_det : M₀C.det ≠ 0 := by
    have : M₀C.det = (M₀.det : ℂ) := by
      change (Complex.ofRealHom.mapMatrix M₀).det = Complex.ofRealHom M₀.det
      exact (RingHom.map_det Complex.ofRealHom M₀).symm
    rw [this]; exact Complex.ofReal_ne_zero.mpr hM₀_det
  let Q := substMat M₀C (homog3 P)
  have hQ_hom : Q.IsHomogeneous 3 := substMat_isHomogeneous M₀C (homog3_isHomogeneous (le_of_eq hP_deg))
  have hQ_conj : ∀ v : Fin 3 → ℂ, MvPolynomial.eval (fun i => star (v i)) Q = star (MvPolynomial.eval v Q) := by
    intro v
    rw [eval_substMat, eval_substMat]
    have hmv : M₀C.mulVec (fun i => star (v i)) = fun i => star (M₀C.mulVec v i) := by
      ext i
      simp [Matrix.mulVec, dotProduct, M₀C]
    rw [hmv, eval_homog3_conj]
  obtain ⟨a, b, c, d, p, q', r', c102, c012, c003, hQ_exp⟩ := homog3_expand_real hQ_hom hQ_conj
  have hM₀C_e2 : M₀C.mulVec ![0, 0, 1] = fun i => (r i : ℂ) := by
    ext i
    have := congrArg (fun f : Fin 3 → ℝ => f i) hM₀_col
    simpa [M₀C, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrArg Complex.ofReal this
  have hQ_001 : MvPolynomial.eval ![0, 0, 1] Q = 0 := by
    rw [eval_substMat, hM₀C_e2, hr_zero]
  have hQ_grad001 : ∀ j : Fin 3, MvPolynomial.eval ![0, 0, 1] (pderiv j Q) = 0 := by
    intro j
    rw [pderiv_substMat, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_mul, eval_substMat, hM₀C_e2, hr_grad i, mul_zero]
  have hc003 : c003 = 0 := by
    rw [hQ_exp] at hQ_001
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hQ_001
    have : (c003 : ℂ) = 0 := by linear_combination hQ_001
    exact Complex.ofReal_eq_zero.mp this
  have hc102 : c102 = 0 := by
    have h0 := hQ_grad001 0
    rw [hQ_exp] at h0
    simp only [pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      map_add, map_mul, map_pow, map_natCast, zero_mul, mul_zero,
      add_zero, zero_add, mul_one, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0
    have : (c102 : ℂ) = 0 := by linear_combination h0
    exact Complex.ofReal_eq_zero.mp this
  have hc012 : c012 = 0 := by
    have h1 := hQ_grad001 1
    rw [hQ_exp] at h1
    simp only [pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
      map_add, map_mul, map_pow, map_natCast, zero_mul, mul_zero,
      add_zero, zero_add, mul_one, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1
    have : (c012 : ℂ) = 0 := by linear_combination h1
    exact Complex.ofReal_eq_zero.mp this
  have hQ_eq : Q = C (a : ℂ) * X 0 ^ 3 + C (b : ℂ) * X 0 ^ 2 * X 1 + C (c : ℂ) * X 0 * X 1 ^ 2 +
      C (d : ℂ) * X 1 ^ 3 + (C (p : ℂ) * X 0 ^ 2 + C (q' : ℂ) * X 0 * X 1 + C (r' : ℂ) * X 1 ^ 2) * X 2 := by
    rw [hQ_exp, hc003, hc102, hc012]
    simp only [Complex.ofReal_zero, map_zero, zero_mul, add_zero]
    ring
  -- Helper: Q cannot vanish on any real plane
  have hQ_not_real_plane : ∀ u v : Fin 3 → ℝ,
      (∀ α β : ℝ, α • u + β • v = 0 → α = 0 ∧ β = 0) →
      ¬ (∀ α β : ℝ, MvPolynomial.eval (fun i => ((α * u i + β * v i : ℝ) : ℂ)) Q = 0) := by
    intro u v hli hvan
    refine homog3_not_vanish_on_real_plane hP_irr hP_deg (M₀.mulVec u) (M₀.mulVec v) ?_ ?_
    · intro α β hdep
      have hM₀u : IsUnit M₀.det := isUnit_iff_ne_zero.mpr hM₀_det
      have h0 : M₀.mulVec (α • u + β • v) = 0 := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; exact hdep
      have h1 := congrArg M₀⁻¹.mulVec h0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M₀ hM₀u, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact hli α β h1
    · intro α β
      have h := hvan α β
      rw [eval_substMat] at h
      have hvec : M₀C.mulVec (fun i => ((α * u i + β * v i : ℝ) : ℂ)) =
          fun i => ((α * M₀.mulVec u i + β * M₀.mulVec v i : ℝ) : ℂ) := by
        ext i
        simp only [M₀C, Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three]
        push_cast; ring
      rwa [hvec] at h
  -- F₂ cannot be identically zero
  have hF2_ne : p ≠ 0 ∨ q' ≠ 0 ∨ r' ≠ 0 := by
    by_contra h0
    push Not at h0
    obtain ⟨hp0, hq0, hr0⟩ := h0
    obtain ⟨x₀, y₀, hxy_ne, hroot⟩ : ∃ x₀ y₀ : ℝ, (x₀ ≠ 0 ∨ y₀ ≠ 0) ∧
        a * x₀ ^ 3 + b * x₀ ^ 2 * y₀ + c * x₀ * y₀ ^ 2 + d * y₀ ^ 3 = 0 := by
      by_cases ha0 : a = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha0]⟩
      · obtain ⟨t, ht⟩ := exists_real_root_cubic a b c d ha0
        exact ⟨t, 1, Or.inr one_ne_zero, by simpa using ht⟩
    refine hQ_not_real_plane ![x₀, y₀, 0] ![0, 0, 1] ?_ ?_
    · intro α β hdep
      have h2 := congrArg (fun f : Fin 3 → ℝ => f 2) hdep
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, zero_add, mul_one, Pi.zero_apply] at h2
      have h0' := congrArg (fun f : Fin 3 → ℝ => f 0) hdep
      have h1' := congrArg (fun f : Fin 3 → ℝ => f 1) hdep
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero, Pi.zero_apply] at h0' h1'
      rcases hxy_ne with hx | hy
      · exact ⟨(mul_eq_zero.mp h0').resolve_right hx, h2⟩
      · exact ⟨(mul_eq_zero.mp h1').resolve_right hy, h2⟩
    · intro α β
      rw [hQ_eq, hp0, hq0, hr0]
      simp only [Complex.ofReal_zero, map_zero, zero_mul, add_zero, map_add, map_mul, map_pow,
        eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero]
      have : ((α ^ 3 * (a * x₀ ^ 3 + b * x₀ ^ 2 * y₀ + c * x₀ * y₀ ^ 2 + d * y₀ ^ 3) : ℝ) : ℂ) = 0 := by
        rw [hroot, mul_zero, Complex.ofReal_zero]
      push_cast at this ⊢
      linear_combination this
  -- Helper: check Q' = substMat M₁ Q matches a linear substitution on (X, Y, Z)
  -- Split on discriminant Δ = q'^2 - 4 * p * r'
  set Δ : ℝ := q' ^ 2 - 4 * p * r'
  by_cases hΔ : Δ = 0
  · -- Cusp case: F₂ = s * L^2 over ℝ
    by_cases hp : p ≠ 0
    · let M₁R : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of ![![-q' / (2 * p), 1, 0], ![1, 0, 0], ![0, 0, p⁻¹]]
      have hM₁R_det : M₁R.det ≠ 0 := by
        rw [Matrix.det_fin_three]
        simp [M₁R, hp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
      let M₁ : Matrix (Fin 3) (Fin 3) ℂ := M₁R.map Complex.ofReal
      have hM₁_det : M₁.det ≠ 0 := by
        have : M₁.det = (M₁R.det : ℂ) := by
          change (Complex.ofRealHom.mapMatrix M₁R).det = Complex.ofRealHom M₁R.det
          exact (RingHom.map_det Complex.ofRealHom M₁R).symm
        rw [this]; exact Complex.ofReal_ne_zero.mpr hM₁R_det
      have hM_det : (M₀C * M₁).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hM₀C_det hM₁_det
      -- Compute substMat M₁ Q explicitly
      let t : ℝ := -q' / (2 * p)
      let a' : ℝ := a * t ^ 3 + b * t ^ 2 + c * t + d
      let b' : ℝ := 3 * a * t ^ 2 + 2 * b * t + c
      let c' : ℝ := 3 * a * t + b
      let d' : ℝ := a
      have hQ' : substMat (M₀C * M₁) (homog3 P) =
          C (a' : ℂ) * X 0 ^ 3 + C (b' : ℂ) * X 0 ^ 2 * X 1 + C (c' : ℂ) * X 0 * X 1 ^ 2 +
          C (d' : ℂ) * X 1 ^ 3 + X 1 ^ 2 * X 2 := by
        rw [← substMat_mul]
        change substMat M₁ Q = _
        rw [hQ_eq]
        have hX0 : substMat M₁ (X (0 : Fin 3)) = C (t : ℂ) * X 0 + X 1 := by
          rw [substMat_X]
          simp [M₁, M₁R, t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
        have hX1 : substMat M₁ (X (1 : Fin 3)) = X 0 := by
          rw [substMat_X]
          simp [M₁, M₁R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
        have hX2 : substMat M₁ (X (2 : Fin 3)) = C ((p⁻¹ : ℝ) : ℂ) * X 2 := by
          rw [substMat_X]
          simp [M₁, M₁R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
        simp only [substMat_add, substMat_mul_poly, substMat_pow, substMat_C, hX0, hX1, hX2]
        have hr'_eq : r' = q' ^ 2 / (4 * p) := by
          have : q' ^ 2 - 4 * p * r' = 0 := hΔ
          field_simp [hp]; linarith
        have hquad : (C (p : ℂ) * (C (t : ℂ) * X 0 + X 1) ^ 2 + C (q' : ℂ) * (C (t : ℂ) * X 0 + X 1) * X 0 +
            C (r' : ℂ) * X 0 ^ 2) * (C ((p⁻¹ : ℝ) : ℂ) * X 2) =
            (X (1 : Fin 3) ^ 2 * X 2 : MvPolynomial (Fin 3) ℂ) := by
          have hc1 : C (p : ℂ) * C (t : ℂ) ^ 2 + C (q' : ℂ) * C (t : ℂ) + C (r' : ℂ) = (0 : MvPolynomial (Fin 3) ℂ) := by
            rw [← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_add]
            have : (p : ℂ) * (t : ℂ) ^ 2 + (q' : ℂ) * (t : ℂ) + (r' : ℂ) = 0 := by
              rw [hr'_eq]; dsimp [t]; push_cast; field_simp [hp]; ring
            rw [this, map_zero]
          have hc2 : 2 * C (p : ℂ) * C (t : ℂ) + C (q' : ℂ) = (0 : MvPolynomial (Fin 3) ℂ) := by
            have : 2 * (p : ℂ) * (t : ℂ) + (q' : ℂ) = 0 := by dsimp [t]; push_cast; field_simp [hp]; ring
            have h := congrArg (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ) this
            simpa [map_ofNat] using h
          have hc3 : C (p : ℂ) * C ((p⁻¹ : ℝ) : ℂ) = (1 : MvPolynomial (Fin 3) ℂ) := by
            rw [← map_mul]; norm_cast; rw [mul_inv_cancel₀ hp, Complex.ofReal_one, map_one]
          linear_combination ((X (0 : Fin 3) ^ 2 * C ((p⁻¹ : ℝ) : ℂ) * X (2 : Fin 3)) : MvPolynomial (Fin 3) ℂ) * hc1 +
            ((X (0 : Fin 3) * X (1 : Fin 3) * C ((p⁻¹ : ℝ) : ℂ) * X (2 : Fin 3)) : MvPolynomial (Fin 3) ℂ) * hc2 +
            ((X (1 : Fin 3) ^ 2 * X (2 : Fin 3)) : MvPolynomial (Fin 3) ℂ) * hc3
        rw [hquad]
        have ha'_eq : (C (a' : ℂ) : MvPolynomial (Fin 3) ℂ) = C (a : ℂ) * C (t : ℂ) ^ 3 + C (b : ℂ) * C (t : ℂ) ^ 2 +
            C (c : ℂ) * C (t : ℂ) + C (d : ℂ) := by simp [a']
        have hb'_eq : (C (b' : ℂ) : MvPolynomial (Fin 3) ℂ) = 3 * C (a : ℂ) * C (t : ℂ) ^ 2 + 2 * C (b : ℂ) * C (t : ℂ) + C (c : ℂ) := by
          simp [b', map_ofNat]
        have hc'_eq : (C (c' : ℂ) : MvPolynomial (Fin 3) ℂ) = 3 * C (a : ℂ) * C (t : ℂ) + C (b : ℂ) := by simp [c', map_ofNat]
        rw [ha'_eq, hb'_eq, hc'_eq]; dsimp [d']; ring
      have ha'_ne : (a' : ℂ) ≠ 0 := by
        intro ha'0
        refine hQ_not_real_plane ![t, 1, 0] ![0, 0, 1] ?_ ?_
        · intro α β hdep
          have h1 := congrArg (fun f : Fin 3 → ℝ => f 1) hdep
          have h2 := congrArg (fun f : Fin 3 → ℝ => f 2) hdep
          simp at h1 h2; exact ⟨h1, h2⟩
        · intro α β
          have hev := congrArg (MvPolynomial.eval ![(α : ℂ), 0, (p * β : ℂ)]) hQ'
          rw [ha'0, map_zero] at hev
          simp only [zero_mul, map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), mul_zero,
            add_zero] at hev
          rw [← substMat_mul, eval_substMat] at hev
          have hmv : M₁.mulVec ![(α : ℂ), 0, (p * β : ℂ)] =
              fun i => ((α * ![t, 1, 0] i + β * ![0, 0, 1] i : ℝ) : ℂ) := by
            ext i; fin_cases i
            · simp [M₁, M₁R, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, t]
              ring
            · simp [M₁, M₁R, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            · simp [M₁, M₁R, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
              have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
              field_simp [hpC]
          rw [hmv] at hev
          exact hev
      exact cusp_normal_form_lower hP_irr hP_deg hS₀_sub hpart hO_disj hO_card hSing_card
        hSing_no_secant hS₀_zero hS₀_smooth hO_ne hN (M₀C * M₁) hM_det (a' : ℂ) (b' : ℂ)
        (c' : ℂ) (d' : ℂ) ha'_ne hQ'
    · push Not at hp
      have hq'0 : q' = 0 := by
        have : q' ^ 2 = 0 := by simpa [Δ, hp] using hΔ
        exact eq_zero_of_pow_eq_zero this
      have hr' : r' ≠ 0 := by
        rcases hF2_ne with h | h | h
        · exact (h hp).elim
        · exact (h hq'0).elim
        · exact h
      let M₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, ((r'⁻¹ : ℝ) : ℂ)]
      have hM₁_det : M₁.det ≠ 0 := by
        rw [Matrix.det_diagonal, Fin.prod_univ_three]; simp [hr']
      have hM_det : (M₀C * M₁).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hM₀C_det hM₁_det
      have hQ' : substMat (M₀C * M₁) (homog3 P) =
          C (a : ℂ) * X 0 ^ 3 + C (b : ℂ) * X 0 ^ 2 * X 1 + C (c : ℂ) * X 0 * X 1 ^ 2 +
          C (d : ℂ) * X 1 ^ 3 + X 1 ^ 2 * X 2 := by
        rw [← substMat_mul]
        change substMat M₁ Q = _
        rw [hQ_eq, hp, hq'0]
        have hX0 : substMat M₁ (X (0 : Fin 3)) = X 0 := by rw [substMat_X]; simp [M₁]
        have hX1 : substMat M₁ (X (1 : Fin 3)) = X 1 := by rw [substMat_X]; simp [M₁]
        have hX2 : substMat M₁ (X (2 : Fin 3)) = C ((r'⁻¹ : ℝ) : ℂ) * X 2 := by
          rw [substMat_X]; simp [M₁]
        simp only [Complex.ofReal_zero, map_zero, zero_mul, zero_add, substMat_add,
          substMat_mul_poly, substMat_pow, substMat_C, hX0, hX1, hX2]
        have hc3 : C (r' : ℂ) * C ((r'⁻¹ : ℝ) : ℂ) = (1 : MvPolynomial (Fin 3) ℂ) := by
          rw [← map_mul]; norm_cast; rw [mul_inv_cancel₀ hr', Complex.ofReal_one, map_one]
        linear_combination (X (1 : Fin 3) : MvPolynomial (Fin 3) ℂ) ^ 2 * X 2 * hc3
      have ha_ne : (a : ℂ) ≠ 0 := by
        intro ha0
        refine hQ_not_real_plane ![1, 0, 0] ![0, 0, 1] ?_ ?_
        · intro α β hdep
          have h0 := congrArg (fun f : Fin 3 → ℝ => f 0) hdep
          have h2 := congrArg (fun f : Fin 3 → ℝ => f 2) hdep
          simp at h0 h2; exact ⟨h0, h2⟩
        · intro α β
          rw [hQ_eq, Complex.ofReal_eq_zero.mp ha0, hp, hq'0]
          simp
      exact cusp_normal_form_lower hP_irr hP_deg hS₀_sub hpart hO_disj hO_card hSing_card
        hSing_no_secant hS₀_zero hS₀_smooth hO_ne hN (M₀C * M₁) hM_det (a : ℂ) (b : ℂ)
        (c : ℂ) (d : ℂ) ha_ne hQ'
  · -- Node case: Δ ≠ 0
    by_cases hp : p = 0
    · have hq'_ne : q' ≠ 0 := by intro h0; apply hΔ; simp [Δ, hp, h0]
      let M₁R : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of ![![q'⁻¹, -r' / q', 0], ![0, 1, 0], ![0, 0, 1]]
      have hM₁R_det : M₁R.det ≠ 0 := by
        rw [Matrix.det_fin_three]
        simp [M₁R, hq'_ne, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons]
      let M₁ : Matrix (Fin 3) (Fin 3) ℂ := M₁R.map Complex.ofReal
      have hM₁_det : M₁.det ≠ 0 := by
        have : M₁.det = (M₁R.det : ℂ) := by
          change (Complex.ofRealHom.mapMatrix M₁R).det = Complex.ofRealHom M₁R.det
          exact (RingHom.map_det Complex.ofRealHom M₁R).symm
        rw [this]; exact Complex.ofReal_ne_zero.mpr hM₁R_det
      have hM_det : (M₀C * M₁).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hM₀C_det hM₁_det
      let u0 : ℝ := q'⁻¹
      let v0 : ℝ := -r' / q'
      let a' : ℝ := a * u0 ^ 3
      let b' : ℝ := 3 * a * u0 ^ 2 * v0 + b * u0 ^ 2
      let c' : ℝ := 3 * a * u0 * v0 ^ 2 + 2 * b * u0 * v0 + c * u0
      let d' : ℝ := a * v0 ^ 3 + b * v0 ^ 2 + c * v0 + d
      have hQ' : substMat (M₀C * M₁) (homog3 P) =
          C (a' : ℂ) * X 0 ^ 3 + C (b' : ℂ) * X 0 ^ 2 * X 1 + C (c' : ℂ) * X 0 * X 1 ^ 2 +
          C (d' : ℂ) * X 1 ^ 3 + X 0 * X 1 * X 2 := by
        rw [← substMat_mul]
        change substMat M₁ Q = _
        rw [hQ_eq, hp]
        have hX0 : substMat M₁ (X (0 : Fin 3)) = C (u0 : ℂ) * X 0 + C (v0 : ℂ) * X 1 := by
          rw [substMat_X]
          simp [M₁, M₁R, u0, v0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
        have hX1 : substMat M₁ (X (1 : Fin 3)) = X 1 := by
          rw [substMat_X]
          simp [M₁, M₁R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
        have hX2 : substMat M₁ (X (2 : Fin 3)) = X 2 := by
          rw [substMat_X]
          simp [M₁, M₁R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
        simp only [Complex.ofReal_zero, map_zero, zero_mul, zero_add, substMat_add,
          substMat_mul_poly, substMat_pow, substMat_C, hX0, hX1, hX2]
        have hc1 : C (q' : ℂ) * C (u0 : ℂ) = (1 : MvPolynomial (Fin 3) ℂ) := by
          rw [← map_mul]; norm_cast; dsimp [u0]; rw [mul_inv_cancel₀ hq'_ne, Complex.ofReal_one, map_one]
        have hc2 : C (q' : ℂ) * C (v0 : ℂ) + C (r' : ℂ) = (0 : MvPolynomial (Fin 3) ℂ) := by
          have hv0 : q' * v0 + r' = 0 := by dsimp [v0]; field_simp [hq'_ne]; ring
          rw [← map_mul, ← map_add, ← Complex.ofReal_mul, ← Complex.ofReal_add, hv0,
            Complex.ofReal_zero, map_zero]
        have ha'_eq : (C (a' : ℂ) : MvPolynomial (Fin 3) ℂ) = C (a : ℂ) * C (u0 : ℂ) ^ 3 := by simp [a']
        have hb'_eq : (C (b' : ℂ) : MvPolynomial (Fin 3) ℂ) = 3 * C (a : ℂ) * C (u0 : ℂ) ^ 2 * C (v0 : ℂ) + C (b : ℂ) * C (u0 : ℂ) ^ 2 := by
          simp [b', map_ofNat]
        have hc'_eq : (C (c' : ℂ) : MvPolynomial (Fin 3) ℂ) = 3 * C (a : ℂ) * C (u0 : ℂ) * C (v0 : ℂ) ^ 2 +
            2 * C (b : ℂ) * C (u0 : ℂ) * C (v0 : ℂ) + C (c : ℂ) * C (u0 : ℂ) := by simp [c', map_ofNat]
        have hd'_eq : (C (d' : ℂ) : MvPolynomial (Fin 3) ℂ) = C (a : ℂ) * C (v0 : ℂ) ^ 3 + C (b : ℂ) * C (v0 : ℂ) ^ 2 +
            C (c : ℂ) * C (v0 : ℂ) + C (d : ℂ) := by simp [d']
        rw [ha'_eq, hb'_eq, hc'_eq, hd'_eq]
        linear_combination (X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) * X 1 * X 2 * hc1 +
          X (1 : Fin 3) ^ 2 * X 2 * hc2
      have ha'_ne : (a' : ℂ) ≠ 0 := by
        intro ha0
        refine hQ_not_real_plane ![u0, 0, 0] ![0, 0, 1] ?_ ?_
        · intro α β hdep
          have h0 := congrArg (fun f : Fin 3 → ℝ => f 0) hdep
          have h2 := congrArg (fun f : Fin 3 → ℝ => f 2) hdep
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, zero_add, mul_one, Pi.zero_apply] at h0 h2
          exact ⟨(mul_eq_zero.mp h0).resolve_right (inv_ne_zero hq'_ne), h2⟩
        · intro α β
          have hev := congrArg (MvPolynomial.eval ![(α : ℂ), 0, (β : ℂ)]) hQ'
          rw [ha0, map_zero] at hev
          simp only [zero_mul, map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), mul_zero,
            add_zero] at hev
          rw [← substMat_mul, eval_substMat] at hev
          have hmv : M₁.mulVec ![(α : ℂ), 0, (β : ℂ)] =
              fun i => ((α * ![u0, 0, 0] i + β * ![0, 0, 1] i : ℝ) : ℂ) := by
            ext i; fin_cases i <;>
              simp [M₁, M₁R, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, u0,
                mul_comm]
          rwa [hmv] at hev
      have hd'_ne : (d' : ℂ) ≠ 0 := by
        intro hd0
        refine hQ_not_real_plane ![v0, 1, 0] ![0, 0, 1] ?_ ?_
        · intro α β hdep
          have h1 := congrArg (fun f : Fin 3 → ℝ => f 1) hdep
          have h2 := congrArg (fun f : Fin 3 → ℝ => f 2) hdep
          simp at h1 h2; exact ⟨h1, h2⟩
        · intro α β
          have hev := congrArg (MvPolynomial.eval ![0, (α : ℂ), (β : ℂ)]) hQ'
          rw [hd0, map_zero] at hev
          simp only [zero_mul, map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
            zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), mul_zero,
            add_zero] at hev
          rw [← substMat_mul, eval_substMat] at hev
          have hmv : M₁.mulVec ![0, (α : ℂ), (β : ℂ)] =
              fun i => ((α * ![v0, 1, 0] i + β * ![0, 0, 1] i : ℝ) : ℂ) := by
            ext i; fin_cases i <;>
              simp [M₁, M₁R, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, v0,
                mul_comm]
          rwa [hmv] at hev
      exact node_normal_form_lower hP_irr hP_deg hS₀_sub hpart hO_disj hO_card hSing_card
        hSing_no_secant hS₀_zero hS₀_smooth hO_ne hN (M₀C * M₁) hM_det (a' : ℂ) (b' : ℂ)
        (c' : ℂ) (d' : ℂ) ha'_ne hd'_ne hQ'
    · -- p ≠ 0 and Δ ≠ 0: factor p X^2 + q' X Y + r' Y^2 = p (X - lam1 Y)(X - lam2 Y) over ℂ
      obtain ⟨sΔ, hsΔ⟩ : ∃ sΔ : ℂ, sΔ ^ 2 = (Δ : ℂ) := by
        rcases lt_or_gt_of_ne hΔ with hlt | hgt
        · refine ⟨(Real.sqrt (-Δ) : ℂ) * Complex.I, ?_⟩
          rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
          push_cast; ring
        · refine ⟨(Real.sqrt Δ : ℂ), ?_⟩
          rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hgt)]
      have hsΔ_ne : sΔ ≠ 0 := by
        intro h0; rw [h0, zero_pow (by norm_num)] at hsΔ
        exact hΔ (Complex.ofReal_eq_zero.mp hsΔ.symm)
      let lam1 : ℂ := (-(q' : ℂ) + sΔ) / (2 * (p : ℂ))
      let lam2 : ℂ := (-(q' : ℂ) - sΔ) / (2 * (p : ℂ))
      have hlam_ne : lam1 ≠ lam2 := by
        intro heq
        have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
        have hsub : lam1 - lam2 = sΔ / (p : ℂ) := by dsimp [lam1, lam2]; field_simp [hpC]; ring
        rw [heq, sub_self] at hsub
        exact hsΔ_ne (div_eq_zero_iff.mp hsub.symm |>.resolve_right hpC)
      have hscale_ne : (p : ℂ) * (lam2 - lam1) * (lam1 - lam2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp) (sub_ne_zero.mpr hlam_ne.symm))
          (sub_ne_zero.mpr hlam_ne)
      let sc : ℂ := ((p : ℂ) * (lam2 - lam1) * (lam1 - lam2))⁻¹
      let M₁ : Matrix (Fin 3) (Fin 3) ℂ :=
        Matrix.of ![![lam2, lam1, 0], ![1, 1, 0], ![0, 0, sc]]
      have hM₁_det : M₁.det ≠ 0 := by
        rw [Matrix.det_fin_three]
        simp only [M₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_mul,
          sub_zero, add_zero]
        have : lam2 * 1 * sc - lam1 * 1 * sc = (lam2 - lam1) * sc := by ring
        rw [this]
        exact mul_ne_zero (sub_ne_zero.mpr hlam_ne.symm) (inv_ne_zero hscale_ne)
      have hM_det : (M₀C * M₁).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hM₀C_det hM₁_det
      let a' : ℂ := (a : ℂ) * lam2 ^ 3 + (b : ℂ) * lam2 ^ 2 + (c : ℂ) * lam2 + (d : ℂ)
      let b' : ℂ := 3 * (a : ℂ) * lam2 ^ 2 * lam1 + (b : ℂ) * (lam2 ^ 2 + 2 * lam2 * lam1) +
        (c : ℂ) * (2 * lam2 + lam1) + 3 * (d : ℂ)
      let c' : ℂ := 3 * (a : ℂ) * lam2 * lam1 ^ 2 + (b : ℂ) * (lam1 ^ 2 + 2 * lam2 * lam1) +
        (c : ℂ) * (lam2 + 2 * lam1) + 3 * (d : ℂ)
      let d' : ℂ := (a : ℂ) * lam1 ^ 3 + (b : ℂ) * lam1 ^ 2 + (c : ℂ) * lam1 + (d : ℂ)
      have hQ' : substMat (M₀C * M₁) (homog3 P) =
          C a' * X 0 ^ 3 + C b' * X 0 ^ 2 * X 1 + C c' * X 0 * X 1 ^ 2 +
          C d' * X 1 ^ 3 + X 0 * X 1 * X 2 := by
        rw [← substMat_mul]
        change substMat M₁ Q = _
        rw [hQ_eq]
        have hX0 : substMat M₁ (X (0 : Fin 3)) = C lam2 * X 0 + C lam1 * X 1 := by
          rw [substMat_X]
          simp [M₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
        have hX1 : substMat M₁ (X (1 : Fin 3)) = X 0 + X 1 := by
          rw [substMat_X]
          simp [M₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
        have hX2 : substMat M₁ (X (2 : Fin 3)) = C sc * X 2 := by
          rw [substMat_X]
          simp [M₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.tail_cons, Matrix.head_cons]
        simp only [substMat_add, substMat_mul_poly, substMat_pow, substMat_C, hX0, hX1, hX2]
        have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
        have hroot1 : (p : ℂ) * lam1 ^ 2 + (q' : ℂ) * lam1 + (r' : ℂ) = 0 := by
          dsimp [lam1]; field_simp [hpC]
          have hΔC : sΔ ^ 2 = (q' : ℂ) ^ 2 - 4 * (p : ℂ) * (r' : ℂ) := by rw [hsΔ]; dsimp [Δ]; push_cast; ring
          linear_combination hΔC
        have hroot2 : (p : ℂ) * lam2 ^ 2 + (q' : ℂ) * lam2 + (r' : ℂ) = 0 := by
          dsimp [lam2]; field_simp [hpC]
          have hΔC : sΔ ^ 2 = (q' : ℂ) ^ 2 - 4 * (p : ℂ) * (r' : ℂ) := by rw [hsΔ]; dsimp [Δ]; push_cast; ring
          linear_combination hΔC
        have hcross : (2 * (p : ℂ) * lam2 * lam1 + (q' : ℂ) * (lam2 + lam1) + 2 * (r' : ℂ)) * sc = 1 := by
          have hval : 2 * (p : ℂ) * lam2 * lam1 + (q' : ℂ) * (lam2 + lam1) + 2 * (r' : ℂ) =
              (p : ℂ) * (lam2 - lam1) * (lam1 - lam2) := by
            linear_combination hroot1 + hroot2
          rw [hval]; exact mul_inv_cancel₀ hscale_ne
        have hqC1 : C (p : ℂ) * C lam2 ^ 2 + C (q' : ℂ) * C lam2 + C (r' : ℂ) = (0 : MvPolynomial (Fin 3) ℂ) := by
          have := congrArg (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ) hroot2; simpa using this
        have hqC2 : C (p : ℂ) * C lam1 ^ 2 + C (q' : ℂ) * C lam1 + C (r' : ℂ) = (0 : MvPolynomial (Fin 3) ℂ) := by
          have := congrArg (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ) hroot1; simpa using this
        have hqC3 : (2 * C (p : ℂ) * C lam2 * C lam1 + C (q' : ℂ) * (C lam2 + C lam1) + 2 * C (r' : ℂ)) * C sc =
            (1 : MvPolynomial (Fin 3) ℂ) := by
          have := congrArg (MvPolynomial.C : ℂ →+* MvPolynomial (Fin 3) ℂ) hcross
          simpa [map_ofNat] using this
        have hquad : (C (p : ℂ) * (C lam2 * X 0 + C lam1 * X 1) ^ 2 +
            C (q' : ℂ) * (C lam2 * X 0 + C lam1 * X 1) * (X 0 + X 1) +
            C (r' : ℂ) * (X 0 + X 1) ^ 2) * (C sc * X 2) =
            (X (0 : Fin 3) * X 1 * X 2 : MvPolynomial (Fin 3) ℂ) := by
          linear_combination ((X (0 : Fin 3) ^ 2 * C sc * X (2 : Fin 3)) : MvPolynomial (Fin 3) ℂ) * hqC1 +
            ((X (1 : Fin 3) ^ 2 * C sc * X (2 : Fin 3)) : MvPolynomial (Fin 3) ℂ) * hqC2 +
            ((X (0 : Fin 3) * X (1 : Fin 3) * X (2 : Fin 3)) : MvPolynomial (Fin 3) ℂ) * hqC3
        rw [hquad]
        have ha'_eq : (C a' : MvPolynomial (Fin 3) ℂ) = C (a : ℂ) * C lam2 ^ 3 + C (b : ℂ) * C lam2 ^ 2 + C (c : ℂ) * C lam2 + C (d : ℂ) := by
          simp [a']
        have hb'_eq : (C b' : MvPolynomial (Fin 3) ℂ) = 3 * C (a : ℂ) * C lam2 ^ 2 * C lam1 + C (b : ℂ) * (C lam2 ^ 2 + 2 * C lam2 * C lam1) +
            C (c : ℂ) * (2 * C lam2 + C lam1) + 3 * C (d : ℂ) := by simp [b', map_ofNat]
        have hc'_eq : (C c' : MvPolynomial (Fin 3) ℂ) = 3 * C (a : ℂ) * C lam2 * C lam1 ^ 2 + C (b : ℂ) * (C lam1 ^ 2 + 2 * C lam2 * C lam1) +
            C (c : ℂ) * (C lam2 + 2 * C lam1) + 3 * C (d : ℂ) := by simp [c', map_ofNat]
        have hd'_eq : (C d' : MvPolynomial (Fin 3) ℂ) = C (a : ℂ) * C lam1 ^ 3 + C (b : ℂ) * C lam1 ^ 2 + C (c : ℂ) * C lam1 + C (d : ℂ) := by
          simp [d']
        rw [ha'_eq, hb'_eq, hc'_eq, hd'_eq]; ring
      -- Prove a' ≠ 0 and d' ≠ 0!
      have hroot_nonvan : ∀ lam : ℂ, (p : ℂ) * lam ^ 2 + (q' : ℂ) * lam + (r' : ℂ) = 0 →
          (a : ℂ) * lam ^ 3 + (b : ℂ) * lam ^ 2 + (c : ℂ) * lam + (d : ℂ) ≠ 0 := by
        intro lam hqlam hclam
        by_cases him : lam.im = 0
        · -- lam is real: Q vanishes on the real plane span {![lam.re, 1, 0], ![0, 0, 1]}!
          have hlamr : lam = (lam.re : ℂ) := Complex.ext rfl (by simp [him])
          refine hQ_not_real_plane ![lam.re, 1, 0] ![0, 0, 1] ?_ ?_
          · intro α β hdep
            have h1 := congrArg (fun f : Fin 3 → ℝ => f 1) hdep
            have h2 := congrArg (fun f : Fin 3 → ℝ => f 2) hdep
            simp at h1 h2; exact ⟨h1, h2⟩
          · intro α β
            rw [hQ_eq]
            simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
              mul_zero, add_zero, zero_add, mul_one]
            rw [hlamr] at hqlam hclam
            push_cast
            linear_combination (α : ℂ) ^ 3 * hclam + (α : ℂ) ^ 2 * (β : ℂ) * hqlam
        · -- lam is non-real: dividing F₃(T, 1) by F₂(T, 1) gives zero remainder, so Q factors over ℝ!
          let α₀ : ℝ := a / p
          let β₀ : ℝ := (b - a * q' / p) / p
          let rem1 : ℝ := c - α₀ * r' - β₀ * q'
          let rem0 : ℝ := d - β₀ * r'
          have hdiv_poly : ∀ t : ℂ,
              (a : ℂ) * t ^ 3 + (b : ℂ) * t ^ 2 + (c : ℂ) * t + (d : ℂ) =
              ((α₀ : ℂ) * t + (β₀ : ℂ)) * ((p : ℂ) * t ^ 2 + (q' : ℂ) * t + (r' : ℂ)) +
              ((rem1 : ℂ) * t + (rem0 : ℂ)) := by
            intro t
            dsimp [α₀, β₀, rem1, rem0]
            have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
            push_cast; field_simp [hpC]; ring
          have hrem_zero : (rem1 : ℂ) * lam + (rem0 : ℂ) = 0 := by
            have := hdiv_poly lam; rw [hclam, hqlam, mul_zero, zero_add] at this; exact this.symm
          have hrem1 : rem1 = 0 := by
            have := congrArg Complex.im hrem_zero
            simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, add_zero, Complex.zero_im] at this
            exact (mul_eq_zero.mp this).resolve_right him
          have hrem0 : rem0 = 0 := by
            rw [hrem1, Complex.ofReal_zero, zero_mul, zero_add] at hrem_zero
            exact Complex.ofReal_eq_zero.mp hrem_zero
          -- Now Q vanishes on the real plane α₀ X + β₀ Y + Z = 0, spanned by ![1, 0, -α₀] and ![0, 1, -β₀]!
          refine hQ_not_real_plane ![1, 0, -α₀] ![0, 1, -β₀] ?_ ?_
          · intro u₁ u₂ hdep
            have h0 := congrArg (fun f : Fin 3 → ℝ => f 0) hdep
            have h1 := congrArg (fun f : Fin 3 → ℝ => f 1) hdep
            simp at h0 h1; exact ⟨h0, h1⟩
          · intro u₁ u₂
            rw [hQ_eq]
            simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
              mul_zero, add_zero, zero_add, mul_one]
            have hrem1C : (c : ℂ) = (α₀ : ℂ) * (r' : ℂ) + (β₀ : ℂ) * (q' : ℂ) := by
              have : c = α₀ * r' + β₀ * q' := by dsimp [rem1] at hrem1; linarith
              exact_mod_cast this
            have hrem0C : (d : ℂ) = (β₀ : ℂ) * (r' : ℂ) := by
              have : d = β₀ * r' := by dsimp [rem0] at hrem0; linarith
              exact_mod_cast this
            have haC : (a : ℂ) = (α₀ : ℂ) * (p : ℂ) := by
              have : a = α₀ * p := by dsimp [α₀]; field_simp [hp]
              exact_mod_cast this
            have hbC : (b : ℂ) = (α₀ : ℂ) * (q' : ℂ) + (β₀ : ℂ) * (p : ℂ) := by
              have : b = α₀ * q' + β₀ * p := by dsimp [α₀, β₀]; field_simp [hp]; ring
              exact_mod_cast this
            rw [haC, hbC, hrem1C, hrem0C]
            push_cast; ring
      have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp
      have hroot1 : (p : ℂ) * lam1 ^ 2 + (q' : ℂ) * lam1 + (r' : ℂ) = 0 := by
        dsimp [lam1]; field_simp [hpC]
        have hΔC : sΔ ^ 2 = (q' : ℂ) ^ 2 - 4 * (p : ℂ) * (r' : ℂ) := by rw [hsΔ]; dsimp [Δ]; push_cast; ring
        linear_combination hΔC
      have hroot2 : (p : ℂ) * lam2 ^ 2 + (q' : ℂ) * lam2 + (r' : ℂ) = 0 := by
        dsimp [lam2]; field_simp [hpC]
        have hΔC : sΔ ^ 2 = (q' : ℂ) ^ 2 - 4 * (p : ℂ) * (r' : ℂ) := by rw [hsΔ]; dsimp [Δ]; push_cast; ring
        linear_combination hΔC
      exact node_normal_form_lower hP_irr hP_deg hS₀_sub hpart hO_disj hO_card hSing_card
        hSing_no_secant hS₀_zero hS₀_smooth hO_ne hN (M₀C * M₁) hM_det a' b' c' d'
        (hroot_nonvan lam2 hroot2) (hroot_nonvan lam1 hroot1) hQ'

/- ## Section 5: Smooth Cubic Case (Inflection Point, Weierstrass Form, and Group Law) -/

lemma exists_gl3_last_col_complex (r : Fin 3 → ℂ) (hr : r ≠ 0) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ, M.det ≠ 0 ∧ M.mulVec ![0, 0, 1] = r := by
  by_cases h2 : r 2 ≠ 0
  · refine ⟨Matrix.of ![![1, 0, r 0], ![0, 1, r 1], ![0, 0, r 2]], ?_, ?_⟩
    · rw [Matrix.det_fin_three]; simpa using h2
    · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · by_cases h1 : r 1 ≠ 0
    · refine ⟨Matrix.of ![![1, 0, r 0], ![0, 0, r 1], ![0, 1, r 2]], ?_, ?_⟩
      · rw [Matrix.det_fin_three]; simp [h1]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · have h0 : r 0 ≠ 0 := by
        intro h0'; apply hr; ext i; fin_cases i <;> simp [h0', not_not.mp h1, not_not.mp h2]
      refine ⟨Matrix.of ![![0, 0, r 0], ![1, 0, r 1], ![0, 1, r 2]], ?_, ?_⟩
      · rw [Matrix.det_fin_three]; simp [h0]
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma exists_eval_ne_zero_homog3 {F : MvPolynomial (Fin 3) ℂ}
    (hF : F.IsHomogeneous 3) (hF0 : F ≠ 0) :
    ∃ v : Fin 3 → ℂ, MvPolynomial.eval v F ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨c300, c210, c120, c030, c201, c111, c021, c102, c012, c003, hEq⟩ := homog3_expand hF
  have hev : ∀ a b c : ℂ,
      c300 * a ^ 3 + c210 * a ^ 2 * b + c120 * a * b ^ 2 + c030 * b ^ 3 +
      c201 * a ^ 2 * c + c111 * a * b * c + c021 * b ^ 2 * c +
      c102 * a * c ^ 2 + c012 * b * c ^ 2 + c003 * c ^ 3 = 0 := by
    intro a b c
    have h := hall ![a, b, c]
    rw [hEq] at h
    simpa only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] using h
  have h300 : c300 = 0 := by have := hev 1 0 0; linear_combination this
  have h030 : c030 = 0 := by have := hev 0 1 0; linear_combination this
  have h003 : c003 = 0 := by have := hev 0 0 1; linear_combination this
  have h210 : c210 = 0 := by
    have h1 := hev 1 1 0; have h2 := hev 1 (-1) 0
    have : (2 : ℂ) * c210 = 0 := by linear_combination h1 - h2 - 2 * h030
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have h120 : c120 = 0 := by
    have h1 := hev 1 1 0; have h2 := hev 1 (-1) 0
    have : (2 : ℂ) * c120 = 0 := by linear_combination h1 + h2 - 2 * h300
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have h201 : c201 = 0 := by
    have h1 := hev 1 0 1; have h2 := hev 1 0 (-1)
    have : (2 : ℂ) * c201 = 0 := by linear_combination h1 - h2 - 2 * h003
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have h102 : c102 = 0 := by
    have h1 := hev 1 0 1; have h2 := hev 1 0 (-1)
    have : (2 : ℂ) * c102 = 0 := by linear_combination h1 + h2 - 2 * h300
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have h021 : c021 = 0 := by
    have h1 := hev 0 1 1; have h2 := hev 0 1 (-1)
    have : (2 : ℂ) * c021 = 0 := by linear_combination h1 - h2 - 2 * h003
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have h012 : c012 = 0 := by
    have h1 := hev 0 1 1; have h2 := hev 0 1 (-1)
    have : (2 : ℂ) * c012 = 0 := by linear_combination h1 + h2 - 2 * h030
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have h111 : c111 = 0 := by
    have h := hev 1 1 1
    linear_combination h - h300 - h210 - h120 - h030 - h201 - h021 - h102 - h012 - h003
  apply hF0
  rw [hEq, h300, h210, h120, h030, h201, h111, h021, h102, h012, h003]
  simp

lemma exists_common_zero_homog3 {F G : MvPolynomial (Fin 3) ℂ}
    (hF : F.IsHomogeneous 3) (hG : G.IsHomogeneous 3)
    (hF0 : F ≠ 0) (hG0 : G ≠ 0) :
    ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ MvPolynomial.eval v F = 0 ∧ MvPolynomial.eval v G = 0 := by
  -- Step 1: find v₀ where both F(v₀) ≠ 0 and G(v₀) ≠ 0
  obtain ⟨v₁, hv₁⟩ := exists_eval_ne_zero_homog3 hF hF0
  obtain ⟨v₂, hv₂⟩ := exists_eval_ne_zero_homog3 hG hG0
  let p₁ : Polynomial ℂ :=
    MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (v₁ i) + Polynomial.C (v₂ i) * Polynomial.X) F
  let p₂ : Polynomial ℂ :=
    MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (v₁ i) + Polynomial.C (v₂ i) * Polynomial.X) G
  let q₂ : Polynomial ℂ :=
    MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (v₁ i) * Polynomial.X + Polynomial.C (v₂ i)) G
  have haev_line : ∀ (R : MvPolynomial (Fin 3) ℂ) (a b : Fin 3 → ℂ) (t : ℂ),
      (MvPolynomial.aeval (fun i : Fin 3 => Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X) R).eval t =
        MvPolynomial.eval (a + t • b) R := by
    intro R a b t
    induction R using MvPolynomial.induction_on with
    | C r => simp
    | add r₁ r₂ h₁ h₂ => simp only [map_add, Polynomial.eval_add, h₁, h₂]
    | mul_X r₁ i h₁ =>
      simp only [map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h₁]
      ring
  have hp₁_eval : ∀ t : ℂ, p₁.eval t = MvPolynomial.eval (v₁ + t • v₂) F := haev_line F v₁ v₂
  have hp₂_eval : ∀ t : ℂ, p₂.eval t = MvPolynomial.eval (v₁ + t • v₂) G := haev_line G v₁ v₂
  have hq₂_eval : ∀ s : ℂ, q₂.eval s = MvPolynomial.eval (s • v₁ + v₂) G := by
    intro s
    have h := haev_line G v₂ v₁ s
    have harg : (fun i : Fin 3 => Polynomial.C (v₁ i) * Polynomial.X + Polynomial.C (v₂ i)) =
        (fun i : Fin 3 => Polynomial.C (v₂ i) + Polynomial.C (v₁ i) * Polynomial.X) := by
      funext i; ring
    have hvec : v₂ + s • v₁ = s • v₁ + v₂ := add_comm _ _
    simpa [q₂, harg, hvec] using h
  have hp₁_ne : p₁ ≠ 0 := by
    intro h0; apply hv₁
    have := hp₁_eval 0; rw [h0, Polynomial.eval_zero, zero_smul, add_zero] at this
    exact this.symm
  have hq₂_ne : q₂ ≠ 0 := by
    intro h0; apply hv₂
    have := hq₂_eval 0; rw [h0, Polynomial.eval_zero, zero_smul, zero_add] at this
    exact this.symm
  have hp₂_ne : p₂ ≠ 0 := by
    intro h0
    have hvan : ∀ s : ℂ, s ≠ 0 → q₂.eval s = 0 := by
      intro s hs
      have hvec : s • v₁ + v₂ = s • (v₁ + s⁻¹ • v₂) := by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hs]
      rw [hq₂_eval s, hvec, eval_homog_smul hG s, ← hp₂_eval s⁻¹, h0, Polynomial.eval_zero, mul_zero]
    have hfin : ({s : ℂ | s ≠ 0}).Finite := by
      refine (q₂.roots.toFinset.finite_toSet).subset fun s hs => ?_
      simp [Polynomial.mem_roots hq₂_ne, Polynomial.IsRoot, hvan s hs]
    exact Set.infinite_univ (hfin.union (Set.finite_singleton 0) |>.subset fun s _ => by
      by_cases hs : s = 0; exact Or.inr hs; exact Or.inl hs)
  have hprod_ne : p₁ * p₂ ≠ 0 := mul_ne_zero hp₁_ne hp₂_ne
  obtain ⟨t₀, _, ht₀⟩ := Set.Infinite.exists_notMem_finset (Set.infinite_univ (α := ℂ))
    (p₁ * p₂).roots.toFinset
  have ht₀_eval : (p₁ * p₂).eval t₀ ≠ 0 := by
    intro h0
    exact ht₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hprod_ne).mpr h0))
  rw [Polynomial.eval_mul, hp₁_eval t₀, hp₂_eval t₀] at ht₀_eval
  let v₀ : Fin 3 → ℂ := v₁ + t₀ • v₂
  have hv₀F : MvPolynomial.eval v₀ F ≠ 0 := fun h => ht₀_eval (by simp [v₀, h])
  have hv₀G : MvPolynomial.eval v₀ G ≠ 0 := fun h => ht₀_eval (by simp [v₀, h])
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0; apply hv₀F
    have := eval_homog_smul hF 0 v₀
    simpa [h0] using this
  -- Step 2: move v₀ to ![0, 0, 1] via M ∈ GL₃(ℂ)
  obtain ⟨M, hM_det, hM_col⟩ := exists_gl3_last_col_complex v₀ hv₀_ne
  let F' := substMat M F
  let G' := substMat M G
  have hF'_hom : F'.IsHomogeneous 3 := substMat_isHomogeneous M hF
  have hG'_hom : G'.IsHomogeneous 3 := substMat_isHomogeneous M hG
  obtain ⟨f300, f210, f120, f030, f201, f111, f021, f102, f012, f003, hF'_exp⟩ := homog3_expand hF'_hom
  obtain ⟨g300, g210, g120, g030, g201, g111, g021, g102, g012, g003, hG'_exp⟩ := homog3_expand hG'_hom
  have hf003 : f003 ≠ 0 := by
    have h := eval_substMat M F ![0, 0, 1]
    rw [hM_col] at h
    change MvPolynomial.eval ![0, 0, 1] F' = MvPolynomial.eval v₀ F at h
    rw [hF'_exp] at h
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    have hf : f003 = MvPolynomial.eval v₀ F := by linear_combination h
    rw [hf]; exact hv₀F
  have hg003 : g003 ≠ 0 := by
    have h := eval_substMat M G ![0, 0, 1]
    rw [hM_col] at h
    change MvPolynomial.eval ![0, 0, 1] G' = MvPolynomial.eval v₀ G at h
    rw [hG'_exp] at h
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    have hg : g003 = MvPolynomial.eval v₀ G := by linear_combination h
    rw [hg]; exact hv₀G
  -- Step 3: view F'(x, y, Z) and G'(x, y, Z) as degree-3 polynomials in Z
  let fZ : ℂ → ℂ → Polynomial ℂ := fun x y =>
    Polynomial.C f003 * Polynomial.X ^ 3 +
    Polynomial.C (f102 * x + f012 * y) * Polynomial.X ^ 2 +
    Polynomial.C (f201 * x ^ 2 + f111 * x * y + f021 * y ^ 2) * Polynomial.X +
    Polynomial.C (f300 * x ^ 3 + f210 * x ^ 2 * y + f120 * x * y ^ 2 + f030 * y ^ 3)
  let gZ : ℂ → ℂ → Polynomial ℂ := fun x y =>
    Polynomial.C g003 * Polynomial.X ^ 3 +
    Polynomial.C (g102 * x + g012 * y) * Polynomial.X ^ 2 +
    Polynomial.C (g201 * x ^ 2 + g111 * x * y + g021 * y ^ 2) * Polynomial.X +
    Polynomial.C (g300 * x ^ 3 + g210 * x ^ 2 * y + g120 * x * y ^ 2 + g030 * y ^ 3)
  have hfZ_eval : ∀ x y z : ℂ, (fZ x y).eval z = MvPolynomial.eval ![x, y, z] F' := by
    intro x y z
    rw [hF'_exp]
    simp only [fZ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hgZ_eval : ∀ x y z : ℂ, (gZ x y).eval z = MvPolynomial.eval ![x, y, z] G' := by
    intro x y z
    rw [hG'_exp]
    simp only [gZ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hcubic_deg : ∀ c3 c2 c1 c0 : ℂ, c3 ≠ 0 →
      (Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
       Polynomial.C c1 * Polynomial.X + Polynomial.C c0).natDegree = 3 := by
    intro c3 c2 c1 c0 hc3
    have hle : (Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c1 * Polynomial.X + Polynomial.C c0).natDegree ≤ 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hge : 3 ≤ (Polynomial.C c3 * Polynomial.X ^ 3 + Polynomial.C c2 * Polynomial.X ^ 2 +
        Polynomial.C c1 * Polynomial.X + Polynomial.C c0).natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      simp [hc3]
    omega
  have hfZ_deg : ∀ x y : ℂ, (fZ x y).natDegree = 3 := fun x y => hcubic_deg _ _ _ _ hf003
  have hgZ_deg : ∀ x y : ℂ, (gZ x y).natDegree = 3 := fun x y => hcubic_deg _ _ _ _ hg003
  have hfZ_scale : ∀ t x y : ℂ, fZ (t * x) (t * y) = (fZ x y).scaleRoots t := by
    intro t x y
    ext k
    rw [Polynomial.coeff_scaleRoots, hfZ_deg x y]
    match k with
    | 0 =>
      simp only [fZ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp; ring
    | 1 =>
      simp only [fZ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp; ring
    | 2 =>
      simp only [fZ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp; ring
    | 3 =>
      simp only [fZ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp
    | k + 4 =>
      have hk1 : (fZ (t * x) (t * y)).coeff (k + 4) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hfZ_deg]; omega)
      have hk2 : (fZ x y).coeff (k + 4) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hfZ_deg]; omega)
      rw [hk1, hk2, zero_mul]
  have hgZ_scale : ∀ t x y : ℂ, gZ (t * x) (t * y) = (gZ x y).scaleRoots t := by
    intro t x y
    ext k
    rw [Polynomial.coeff_scaleRoots, hgZ_deg x y]
    match k with
    | 0 =>
      simp only [gZ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp; ring
    | 1 =>
      simp only [gZ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp; ring
    | 2 =>
      simp only [gZ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp; ring
    | 3 =>
      simp only [gZ, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      simp
    | k + 4 =>
      have hk1 : (gZ (t * x) (t * y)).coeff (k + 4) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hgZ_deg]; omega)
      have hk2 : (gZ x y).coeff (k + 4) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hgZ_deg]; omega)
      rw [hk1, hk2, zero_mul]
  -- Helper: from resultant (fZ x y) (gZ x y) = 0 with (x, y) ≠ (0, 0), extract a common zero
  have hextract : ∀ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) →
      Polynomial.resultant (fZ x y) (gZ x y) = 0 →
      ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ MvPolynomial.eval v F = 0 ∧ MvPolynomial.eval v G = 0 := by
    intro x y hxy hres0
    have hnotcop : ¬ IsCoprime (fZ x y) (gZ x y) := (Polynomial.resultant_eq_zero_iff.mp hres0).2
    let d : Polynomial ℂ := EuclideanDomain.gcd (fZ x y) (gZ x y)
    have hfZ_ne : fZ x y ≠ 0 := by
      intro h0; have := hfZ_deg x y; rw [h0, Polynomial.natDegree_zero] at this; omega
    have hd_ne : d ≠ 0 := by
      intro h0
      have hdvd : d ∣ fZ x y := EuclideanDomain.gcd_dvd_left _ _
      rw [h0, zero_dvd_iff] at hdvd
      exact hfZ_ne hdvd
    have hd_deg : d.degree ≠ 0 := by
      intro hd0
      have hC : d = Polynomial.C (d.coeff 0) := Polynomial.eq_C_of_degree_le_zero (le_of_eq hd0)
      have hc0 : d.coeff 0 ≠ 0 := by
        intro hc; apply hd_ne; rw [hC, hc, map_zero]
      have hunit : IsUnit d := by
        rw [hC]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
      obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hunit
      apply hnotcop
      refine ⟨EuclideanDomain.gcdA (fZ x y) (gZ x y) * u,
        EuclideanDomain.gcdB (fZ x y) (gZ x y) * u, ?_⟩
      have hgab := EuclideanDomain.gcd_eq_gcd_ab (fZ x y) (gZ x y)
      change d = fZ x y * EuclideanDomain.gcdA (fZ x y) (gZ x y) +
        gZ x y * EuclideanDomain.gcdB (fZ x y) (gZ x y) at hgab
      linear_combination hu - u * hgab
    obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root d hd_deg
    have hf0 : (fZ x y).eval z₀ = 0 := by
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left (fZ x y) (gZ x y)
      rw [hq, Polynomial.eval_mul, hz₀, zero_mul]
    have hg0 : (gZ x y).eval z₀ = 0 := by
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right (fZ x y) (gZ x y)
      rw [hq, Polynomial.eval_mul, hz₀, zero_mul]
    have hw_ne : (![x, y, z₀] : Fin 3 → ℂ) ≠ 0 := by
      intro h0
      rcases hxy with hx | hy
      · exact hx (by simpa using congrArg (fun f : Fin 3 → ℂ => f 0) h0)
      · exact hy (by simpa using congrArg (fun f : Fin 3 → ℂ => f 1) h0)
    have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
    refine ⟨M.mulVec ![x, y, z₀], ?_, ?_, ?_⟩
    · intro h0
      apply hw_ne
      have := congrArg M⁻¹.mulVec h0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMu, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    · rw [← eval_substMat, ← hfZ_eval]; exact hf0
    · rw [← eval_substMat, ← hgZ_eval]; exact hg0
  -- Step 4: check (1, 0), else get a root of the resultant polynomial rX(X) = Res_Z(F'(X, 1, Z), G'(X, 1, Z))
  by_cases h10 : Polynomial.resultant (fZ 1 0) (gZ 1 0) = 0
  · exact hextract 1 0 (Or.inl one_ne_zero) h10
  · let fPolyX : Polynomial (Polynomial ℂ) :=
      Polynomial.C (Polynomial.C f003) * Polynomial.X ^ 3 +
      Polynomial.C (Polynomial.C f102 * Polynomial.X + Polynomial.C f012) * Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C f201 * Polynomial.X ^ 2 + Polynomial.C f111 * Polynomial.X + Polynomial.C f021) * Polynomial.X +
      Polynomial.C (Polynomial.C f300 * Polynomial.X ^ 3 + Polynomial.C f210 * Polynomial.X ^ 2 + Polynomial.C f120 * Polynomial.X + Polynomial.C f030)
    let gPolyX : Polynomial (Polynomial ℂ) :=
      Polynomial.C (Polynomial.C g003) * Polynomial.X ^ 3 +
      Polynomial.C (Polynomial.C g102 * Polynomial.X + Polynomial.C g012) * Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C g201 * Polynomial.X ^ 2 + Polynomial.C g111 * Polynomial.X + Polynomial.C g021) * Polynomial.X +
      Polynomial.C (Polynomial.C g300 * Polynomial.X ^ 3 + Polynomial.C g210 * Polynomial.X ^ 2 + Polynomial.C g120 * Polynomial.X + Polynomial.C g030)
    let fPolyY : Polynomial (Polynomial ℂ) :=
      Polynomial.C (Polynomial.C f003) * Polynomial.X ^ 3 +
      Polynomial.C (Polynomial.C f102 + Polynomial.C f012 * Polynomial.X) * Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C f201 + Polynomial.C f111 * Polynomial.X + Polynomial.C f021 * Polynomial.X ^ 2) * Polynomial.X +
      Polynomial.C (Polynomial.C f300 + Polynomial.C f210 * Polynomial.X + Polynomial.C f120 * Polynomial.X ^ 2 + Polynomial.C f030 * Polynomial.X ^ 3)
    let gPolyY : Polynomial (Polynomial ℂ) :=
      Polynomial.C (Polynomial.C g003) * Polynomial.X ^ 3 +
      Polynomial.C (Polynomial.C g102 + Polynomial.C g012 * Polynomial.X) * Polynomial.X ^ 2 +
      Polynomial.C (Polynomial.C g201 + Polynomial.C g111 * Polynomial.X + Polynomial.C g021 * Polynomial.X ^ 2) * Polynomial.X +
      Polynomial.C (Polynomial.C g300 + Polynomial.C g210 * Polynomial.X + Polynomial.C g120 * Polynomial.X ^ 2 + Polynomial.C g030 * Polynomial.X ^ 3)
    let rX : Polynomial ℂ := Polynomial.resultant fPolyX gPolyX 3 3
    let rY : Polynomial ℂ := Polynomial.resultant fPolyY gPolyY 3 3
    have hrX_eval : ∀ x : ℂ, rX.eval x = Polynomial.resultant (fZ x 1) (gZ x 1) := by
      intro x
      have hmapF : fPolyX.map (Polynomial.evalRingHom x) = fZ x 1 := by
        simp [fPolyX, fZ]
      have hmapG : gPolyX.map (Polynomial.evalRingHom x) = gZ x 1 := by
        simp [gPolyX, gZ]
      have h := Polynomial.resultant_map_map fPolyX gPolyX 3 3 (Polynomial.evalRingHom x)
      rw [hmapF, hmapG] at h
      change Polynomial.resultant (fZ x 1) (gZ x 1) 3 3 = rX.eval x at h
      change rX.eval x = Polynomial.resultant (fZ x 1) (gZ x 1) (fZ x 1).natDegree (gZ x 1).natDegree
      rw [hfZ_deg x 1, hgZ_deg x 1]
      exact h.symm
    have hrY_eval : ∀ y : ℂ, rY.eval y = Polynomial.resultant (fZ 1 y) (gZ 1 y) := by
      intro y
      have hmapF : fPolyY.map (Polynomial.evalRingHom y) = fZ 1 y := by
        simp [fPolyY, fZ]
      have hmapG : gPolyY.map (Polynomial.evalRingHom y) = gZ 1 y := by
        simp [gPolyY, gZ]
      have h := Polynomial.resultant_map_map fPolyY gPolyY 3 3 (Polynomial.evalRingHom y)
      rw [hmapF, hmapG] at h
      change Polynomial.resultant (fZ 1 y) (gZ 1 y) 3 3 = rY.eval y at h
      change rY.eval y = Polynomial.resultant (fZ 1 y) (gZ 1 y) (fZ 1 y).natDegree (gZ 1 y).natDegree
      rw [hfZ_deg 1 y, hgZ_deg 1 y]
      exact h.symm
    have hrX_deg : rX.degree ≠ 0 := by
      intro hr0
      have hrC : rX = Polynomial.C (rX.coeff 0) := Polynomial.eq_C_of_degree_le_zero (le_of_eq hr0)
      set c₀ : ℂ := rX.coeff 0
      have hrel : ∀ y : ℂ, y ≠ 0 → rY.eval y = c₀ * y ^ 9 := by
        intro y hy
        have hx := hrX_eval y⁻¹
        rw [hrC, Polynomial.eval_C] at hx
        have hsc := Polynomial.resultant_scaleRoots (fZ 1 y) (gZ 1 y) y⁻¹
        rw [← hfZ_scale y⁻¹ 1 y, ← hgZ_scale y⁻¹ 1 y, mul_one, inv_mul_cancel₀ hy,
          ← hrY_eval y, ← hx, hfZ_deg 1 y, hgZ_deg 1 y] at hsc
        have hy9 : y ^ 9 ≠ 0 := pow_ne_zero 9 hy
        have : c₀ = (y⁻¹) ^ 9 * rY.eval y := by simpa using hsc
        rw [this, inv_pow]; field_simp [hy9]
      let D : Polynomial ℂ := rY - Polynomial.C c₀ * Polynomial.X ^ 9
      have hD0 : D = 0 := by
        by_contra hDne
        have hfin : ({y : ℂ | y ≠ 0}).Finite := by
          refine (D.roots.toFinset.finite_toSet).subset fun y hy => ?_
          simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hDne,
            Polynomial.IsRoot, D, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, hrel y hy, sub_self]
        exact Set.infinite_univ (hfin.union (Set.finite_singleton 0) |>.subset fun y _ => by
          by_cases hy : y = 0; exact Or.inr hy; exact Or.inl hy)
      have hrY0 : rY.eval 0 = 0 := by
        have h := congrArg (Polynomial.eval 0) hD0
        simp [D] at h
        exact h
      rw [hrY_eval 0] at hrY0
      exact h10 hrY0
    obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root rX hrX_deg
    have hres0 : Polynomial.resultant (fZ x₀ 1) (gZ x₀ 1) = 0 := by
      rw [← hrX_eval x₀]; exact hx₀
    exact hextract x₀ 1 (Or.inr one_ne_zero) hres0

lemma smooth_to_weierstrass {F : MvPolynomial (Fin 3) ℂ}
    (hF_hom : F.IsHomogeneous 3)
    (hF_smooth : ∀ q : Fin 3 → ℂ, q ≠ 0 → MvPolynomial.eval q F = 0 →
      ∃ k : Fin 3, MvPolynomial.eval q (pderiv k F) ≠ 0)
    {O : Fin 3 → ℂ} (hO_ne : O ≠ 0) (hO_zero : MvPolynomial.eval O F = 0)
    (hO_hess : MvPolynomial.eval O (hessianPoly F) = 0) :
    ∃ (W : WeierstrassCurve.Projective ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) (c_scale : ℂ),
      M.det ≠ 0 ∧ c_scale ≠ 0 ∧ W.polynomial = C c_scale * substMat M F := by
  let g : Fin 3 → ℂ := fun i => MvPolynomial.eval O (pderiv i F)
  obtain ⟨k, hgk⟩ := hF_smooth O hO_ne hO_zero
  change g k ≠ 0 at hgk
  have heuler : ∑ i : Fin 3, O i * g i = 0 := by
    have he := congrArg (MvPolynomial.eval O) (euler_identity hF_hom)
    simp only [map_sum, map_mul, eval_X, eval_C, hO_zero, mul_zero] at he
    exact he
  obtain ⟨a, hak, hOa⟩ : ∃ a : Fin 3, a ≠ k ∧ O a ≠ 0 := by
    by_contra hall
    push Not at hall
    have hOk : O k = 0 := by
      have hsum : ∑ i : Fin 3, O i * g i = O k * g k := by
        rw [Finset.sum_eq_single k]
        · intro i _ hik; rw [hall i hik, zero_mul]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [hsum] at heuler
      exact (mul_eq_zero.mp heuler).resolve_right hgk
    apply hO_ne; ext i
    by_cases hik : i = k
    · subst hik; exact hOk
    · exact hall i hik
  obtain ⟨b, hbk, hba⟩ : ∃ b : Fin 3, b ≠ k ∧ b ≠ a := by
    fin_cases k <;> fin_cases a <;> first
      | exact (hak rfl).elim
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
  let v₀ : Fin 3 → ℂ := fun i =>
    g k * Pi.single (M := fun _ : Fin 3 => ℂ) b (1 : ℂ) i -
    g b * Pi.single (M := fun _ : Fin 3 => ℂ) k (1 : ℂ) i
  have hgv₀ : ∑ i : Fin 3, g i * v₀ i = 0 := by
    rw [Fin.sum_univ_three]
    fin_cases k <;> fin_cases b <;> first
      | exact (hbk rfl).elim
      | (simp [v₀, Pi.single_apply]; ring)
  let M₁ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j =>
    if j = 0 then v₀ i else if j = 1 then O i else Pi.single (M := fun _ : Fin 3 => ℂ) k (1 : ℂ) i
  have hM₁_det : M₁.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    intro h0
    apply mul_ne_zero hgk hOa
    fin_cases k <;> fin_cases a <;> fin_cases b <;> first
      | exact (hak rfl).elim
      | exact (hbk rfl).elim
      | exact (hba rfl).elim
      | (simp [M₁, v₀, Pi.single_apply] at h0; rcases h0 with h | h <;> simp [h])
  have hM₁_e0 : M₁.mulVec ![1, 0, 0] = v₀ := by
    ext i; simp [M₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hM₁_e1 : M₁.mulVec ![0, 1, 0] = O := by
    ext i; simp [M₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hM₁_e2 : M₁.mulVec ![0, 0, 1] = Pi.single (M := fun _ : Fin 3 => ℂ) k (1 : ℂ) := by
    ext i; simp [M₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  let Q := substMat M₁ F
  have hQ_hom : Q.IsHomogeneous 3 := substMat_isHomogeneous M₁ hF_hom
  obtain ⟨c300, c210, c120, c030, c201, c111, c021, c102, c012, c003, hQ_exp⟩ := homog3_expand hQ_hom
  have hc030 : c030 = 0 := by
    have h := eval_substMat M₁ F ![0, 1, 0]
    rw [hM₁_e1, hO_zero] at h
    change MvPolynomial.eval ![0, 1, 0] Q = 0 at h
    rw [hQ_exp] at h
    simp only [map_add, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h
    linear_combination h
  have hc120 : c120 = 0 := by
    have hdot := grad_dot_substMat M₁ F ![0, 1, 0] ![1, 0, 0]
    rw [hM₁_e1, hM₁_e0] at hdot
    have hlhs : ∑ j : Fin 3, MvPolynomial.eval ![0, 1, 0] (pderiv j Q) * (![1, 0, 0] : Fin 3 → ℂ) j =
        MvPolynomial.eval ![0, 1, 0] (pderiv 0 Q) := by
      rw [Fin.sum_univ_three]; simp
    have hval : MvPolynomial.eval ![0, 1, 0] (pderiv 0 Q) = 0 := by
      rw [← hlhs]; exact hdot.trans hgv₀
    rw [hQ_exp] at hval
    simp only [pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
      map_add, map_mul, map_pow, map_natCast, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, zero_mul, mul_zero, add_zero, zero_add, mul_one] at hval
    linear_combination hval
  have hc021_eq : c021 = g k := by
    have hdot := grad_dot_substMat M₁ F ![0, 1, 0] ![0, 0, 1]
    rw [hM₁_e1, hM₁_e2] at hdot
    have hlhs : ∑ j : Fin 3, MvPolynomial.eval ![0, 1, 0] (pderiv j Q) * (![0, 0, 1] : Fin 3 → ℂ) j =
        MvPolynomial.eval ![0, 1, 0] (pderiv 2 Q) := by
      rw [Fin.sum_univ_three]; simp
    have hrhs : ∑ i : Fin 3, g i * Pi.single (M := fun _ : Fin 3 => ℂ) k (1 : ℂ) i = g k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [Pi.single_eq_of_ne hik]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    have hval : MvPolynomial.eval ![0, 1, 0] (pderiv 2 Q) = g k := by
      rw [← hlhs]; exact hdot.trans hrhs
    rw [hQ_exp] at hval
    simp only [pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
      pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
      map_add, map_mul, map_pow, map_natCast, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, zero_mul, mul_zero, add_zero, zero_add, mul_one] at hval
    linear_combination hval
  have hc021 : c021 ≠ 0 := by rw [hc021_eq]; exact hgk
  have hQ_exp1 : Q = C c300 * X 0 ^ 3 + C c210 * X 0 ^ 2 * X 1 +
      C c201 * X 0 ^ 2 * X 2 + C c111 * X 0 * X 1 * X 2 + C c021 * X 1 ^ 2 * X 2 +
      C c102 * X 0 * X 2 ^ 2 + C c012 * X 1 * X 2 ^ 2 + C c003 * X 2 ^ 3 := by
    rw [hQ_exp, hc030, hc120]; simp only [map_zero, zero_mul, add_zero]
  -- Compute Hessian of Q at ![0, 1, 0]: det = -8 * c210 * c021^2 = 0, so c210 = 0
  have hc210 : c210 = 0 := by
    have hH0 : MvPolynomial.eval ![0, 1, 0] (hessianPoly Q) = 0 := by
      rw [show Q = substMat M₁ F from rfl, eval_hessianPoly_substMat, hM₁_e1, hO_hess, mul_zero]
    have hHdet : ((hessianMatrix Q).map (MvPolynomial.eval ![0, 1, 0])).det = 0 := by
      have h := RingHom.map_det (MvPolynomial.eval ![0, 1, 0]) (hessianMatrix Q)
      change MvPolynomial.eval ![0, 1, 0] (hessianPoly Q) =
        ((hessianMatrix Q).map (MvPolynomial.eval ![0, 1, 0])).det at h
      rw [← h, hH0]
    let e010 : Fin 3 → ℂ := ![0, 1, 0]
    have hpQ0 : pderiv 0 Q =
        C 3 * C c300 * X 0 ^ 2 + C 2 * C c210 * X 0 * X 1 + C 2 * C c201 * X 0 * X 2 +
        C c111 * X 1 * X 2 + C c102 * X 2 ^ 2 := by
      rw [hQ_exp1]
      simp only [map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
        map_ofNat, Nat.cast_ofNat, Nat.reduceSub, pow_one,
        zero_mul, mul_zero, add_zero, zero_add, mul_one]
      ring
    have hpQ1 : pderiv 1 Q =
        C c210 * X 0 ^ 2 + C c111 * X 0 * X 2 + C 2 * C c021 * X 1 * X 2 + C c012 * X 2 ^ 2 := by
      rw [hQ_exp1]
      simp only [map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
        map_ofNat, Nat.cast_ofNat, Nat.reduceSub, pow_one,
        zero_mul, mul_zero, add_zero, zero_add, mul_one]
      ring
    have hpQ2 : pderiv 2 Q =
        C c201 * X 0 ^ 2 + C c111 * X 0 * X 1 + C c021 * X 1 ^ 2 +
        C 2 * C c102 * X 0 * X 2 + C 2 * C c012 * X 1 * X 2 + C 3 * C c003 * X 2 ^ 2 := by
      rw [hQ_exp1]
      simp only [map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
        map_ofNat, Nat.cast_ofNat, Nat.reduceSub, pow_one,
        zero_mul, mul_zero, add_zero, zero_add, mul_one]
      ring
    have h00 : MvPolynomial.eval e010 (pderiv 0 (pderiv 0 Q)) = 2 * c210 := by
      rw [hpQ0]
      simp only [map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
        map_mul, map_pow, map_natCast, eval_C, eval_X, e010,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, zero_mul, mul_zero, add_zero, zero_add, mul_one]
      ring
    have h01 : MvPolynomial.eval e010 (pderiv 0 (pderiv 1 Q)) = 0 := by
      rw [hpQ1]
      simp only [map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0),
        map_mul, map_pow, map_natCast, eval_C, eval_X, e010,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, zero_mul, mul_zero, add_zero, zero_add, mul_one]
      ring
    have h10 : MvPolynomial.eval e010 (pderiv 1 (pderiv 0 Q)) = 0 := by
      rw [hpQ0]
      simp only [map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
        map_mul, eval_C, eval_X, e010,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, zero_mul, mul_zero, add_zero, zero_add, mul_one]
    have h11 : MvPolynomial.eval e010 (pderiv 1 (pderiv 1 Q)) = 0 := by
      rw [hpQ1]
      simp only [map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
        map_mul, eval_C, eval_X, e010,
        Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, zero_mul, mul_zero, add_zero, zero_add, mul_one]
    have h12 : MvPolynomial.eval e010 (pderiv 1 (pderiv 2 Q)) = 2 * c021 := by
      rw [hpQ2]
      simp only [map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1), pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1),
        map_mul, map_pow, map_natCast, eval_C, eval_X, e010,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, zero_mul, mul_zero, add_zero, zero_add, mul_one]
      ring
    have h21 : MvPolynomial.eval e010 (pderiv 2 (pderiv 1 Q)) = 2 * c021 := by
      rw [hpQ1]
      simp only [map_add, pderiv_mul, pderiv_C, pderiv_pow, pderiv_X_self,
        pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2), pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2),
        map_mul, map_pow, map_natCast, eval_C, eval_X, e010,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, zero_mul, mul_zero, add_zero, zero_add, mul_one]
      ring
    rw [Matrix.det_fin_three] at hHdet
    simp only [Matrix.map_apply, hessianMatrix, Matrix.of_apply] at hHdet
    dsimp only [e010] at h00 h01 h10 h11 h12 h21
    rw [h00, h01, h10, h11, h12, h21] at hHdet
    have hprod : (-8 : ℂ) * c021 ^ 2 * c210 = 0 := by linear_combination hHdet
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc021))
  have hQ_exp2 : Q = C c300 * X 0 ^ 3 +
      C c201 * X 0 ^ 2 * X 2 + C c111 * X 0 * X 1 * X 2 + C c021 * X 1 ^ 2 * X 2 +
      C c102 * X 0 * X 2 ^ 2 + C c012 * X 1 * X 2 ^ 2 + C c003 * X 2 ^ 3 := by
    rw [hQ_exp1, hc210]; simp only [map_zero, zero_mul, add_zero]
  -- Smoothness implies c300 ≠ 0 (else X 2 divides Q and Q has a singular point on X 2 = 0)
  have hc300 : c300 ≠ 0 := by
    intro hc0
    let p2 : Polynomial ℂ := Polynomial.C c021 * Polynomial.X ^ 2 + Polynomial.C c111 * Polynomial.X + Polynomial.C c201
    have hp2_deg : p2.degree ≠ 0 := by
      have hle : p2.natDegree ≤ 2 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        exact (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
          ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      have hge : 2 ≤ p2.natDegree := Polynomial.le_natDegree_of_ne_zero (by simp [p2, hc021])
      intro h0
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
      omega
    obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_root p2 hp2_deg
    simp only [p2, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at ht₀
    let w : Fin 3 → ℂ := ![1, t₀, 0]
    have hw_ne : w ≠ 0 := by
      intro h0; have := congrArg (fun f : Fin 3 → ℂ => f 0) h0; simp [w] at this
    let R : MvPolynomial (Fin 3) ℂ :=
      C c201 * X 0 ^ 2 + C c111 * X 0 * X 1 + C c021 * X 1 ^ 2 +
      C c102 * X 0 * X 2 + C c012 * X 1 * X 2 + C c003 * X 2 ^ 2
    have hQ_fac : Q = X 2 * R := by
      rw [hQ_exp2, hc0]; simp only [map_zero, zero_mul, zero_add, R]; ring
    have hQw : MvPolynomial.eval w Q = 0 := by
      rw [hQ_fac, map_mul, eval_X]; simp [w]
    have hQgrad : ∀ j : Fin 3, MvPolynomial.eval w (pderiv j Q) = 0 := by
      intro j
      rw [hQ_fac, pderiv_mul, map_add, map_mul, map_mul, eval_X]
      have hw2 : w 2 = 0 := rfl
      rw [hw2, zero_mul, add_zero]
      fin_cases j
      · change MvPolynomial.eval w (pderiv 0 (X 2)) * MvPolynomial.eval w R = 0
        rw [pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0), map_zero, zero_mul]
      · change MvPolynomial.eval w (pderiv 1 (X 2)) * MvPolynomial.eval w R = 0
        rw [pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1), map_zero, zero_mul]
      · change MvPolynomial.eval w (pderiv 2 (X 2)) * MvPolynomial.eval w R = 0
        rw [pderiv_X_self, map_one, one_mul]
        simp only [R, map_add, map_mul, map_pow, eval_C, eval_X, w, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        linear_combination ht₀
    have hM₁u : IsUnit M₁.det := isUnit_iff_ne_zero.mpr hM₁_det
    have hq_ne : M₁.mulVec w ≠ 0 := by
      intro h0; apply hw_ne
      have := congrArg M₁⁻¹.mulVec h0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M₁ hM₁u, Matrix.one_mulVec,
        Matrix.mulVec_zero] at this
    have hq_zero : MvPolynomial.eval (M₁.mulVec w) F = 0 := by rw [← eval_substMat]; exact hQw
    obtain ⟨i, hi⟩ := hF_smooth (M₁.mulVec w) hq_ne hq_zero
    apply hi
    have hdot := grad_dot_substMat M₁ F w (M₁⁻¹.mulVec (Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ)))
    have hMM : M₁ * M₁⁻¹ = 1 := Matrix.mul_nonsing_inv M₁ hM₁u
    have hMe : M₁.mulVec (M₁⁻¹.mulVec (Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ))) =
        Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ) := by
      rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    rw [hMe] at hdot
    simp only [show substMat M₁ F = Q from rfl, hQgrad, zero_mul, Finset.sum_const_zero] at hdot
    have hrhs : ∑ j : Fin 3, MvPolynomial.eval (M₁.mulVec w) (pderiv j F) *
        Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ) j =
        MvPolynomial.eval (M₁.mulVec w) (pderiv i F) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi'; exact (hi' (Finset.mem_univ i)).elim
    rw [hrhs] at hdot
    exact hdot.symm
  -- Step 3: diagonal rescaling to exact Weierstrass normal form
  let lam : ℂ := -c300 / c021
  have hlam : lam ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc300) hc021
  let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, lam, lam⁻¹]
  have hD_det : D.det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp [hlam]
  let c_scale : ℂ := (-c300)⁻¹
  have hc_scale : c_scale ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hc300)
  let W : WeierstrassCurve.Projective ℂ :=
    { a₁ := -c111 / c300
      a₂ := c201 / (c300 * lam)
      a₃ := -c012 / (c300 * lam)
      a₄ := c102 / (c300 * lam ^ 2)
      a₆ := c003 / (c300 * lam ^ 3) }
  refine ⟨W, M₁ * D, c_scale, by rw [Matrix.det_mul]; exact mul_ne_zero hM₁_det hD_det, hc_scale, ?_⟩
  rw [← substMat_mul]
  change W.polynomial = C c_scale * substMat D Q
  rw [WeierstrassCurve.Projective.polynomial, hQ_exp2]
  have hX0 : substMat D (X (0 : Fin 3)) = X 0 := by rw [substMat_X]; simp [D]
  have hX1 : substMat D (X (1 : Fin 3)) = C lam * X 1 := by rw [substMat_X]; simp [D]
  have hX2 : substMat D (X (2 : Fin 3)) = C lam⁻¹ * X 2 := by rw [substMat_X]; simp [D]
  simp only [substMat_add, substMat_mul_poly, substMat_pow, substMat_C, hX0, hX1, hX2]
  have h1 : C c_scale * C c300 = (-1 : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_mul]; dsimp [c_scale]; field_simp [hc300]; simp
  have h2 : C c_scale * C c021 * C lam ^ 2 * C lam⁻¹ = (1 : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_pow, ← map_mul, ← map_mul, ← map_mul]
    have : c_scale * c021 * lam ^ 2 * lam⁻¹ = 1 := by
      dsimp [c_scale, lam]; field_simp [hc300, hc021]
    rw [this, map_one]
  have h3 : C c_scale * C c111 * C lam * C lam⁻¹ = (C W.a₁ : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1
    dsimp [W, c_scale]; field_simp [hc300, hlam]
  have h4 : C c_scale * C c201 * C lam⁻¹ = -(C W.a₂ : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_mul, ← map_mul, ← map_neg]; congr 1
    dsimp [W, c_scale]; field_simp [hc300, hlam]
  have h5 : C c_scale * C c012 * C lam * C lam⁻¹ ^ 2 = (C W.a₃ : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_pow, ← map_mul, ← map_mul, ← map_mul]; congr 1
    dsimp [W, c_scale]; field_simp [hc300, hlam]
  have h6 : C c_scale * C c102 * C lam⁻¹ ^ 2 = -(C W.a₄ : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_pow, ← map_mul, ← map_mul, ← map_neg]; congr 1
    dsimp [W, c_scale]; field_simp [hc300, hlam]
  have h7 : C c_scale * C c003 * C lam⁻¹ ^ 3 = -(C W.a₆ : MvPolynomial (Fin 3) ℂ) := by
    rw [← map_pow, ← map_mul, ← map_mul, ← map_neg]; congr 1
    dsimp [W, c_scale]; field_simp [hc300, hlam]
  linear_combination -(X (0 : Fin 3) : MvPolynomial (Fin 3) ℂ) ^ 3 * h1 -
    X (1 : Fin 3) ^ 2 * X 2 * h2 - X (0 : Fin 3) * X 1 * X 2 * h3 -
    X (0 : Fin 3) ^ 2 * X 2 * h4 - X (1 : Fin 3) * X 2 ^ 2 * h5 -
    X (0 : Fin 3) * X 2 ^ 2 * h6 - X (2 : Fin 3) ^ 3 * h7

lemma weierstrass_two_torsion_le_4 (W : WeierstrassCurve.Projective ℂ)
    (A : Finset W.toAffine.Point) (c₀ : W.toAffine.Point) :
    (A.filter (fun y => y + y = c₀)).card ≤ 4 := by
  let S := A.filter (fun y => y + y = c₀)
  by_cases hS : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hS
    have hy₀2 : y₀ + y₀ = c₀ := (mem_filter.mp hy₀).2
    let T : Finset W.toAffine.Point := S.image (fun y => y - y₀)
    have hST : S.card = T.card := by
      refine (card_image_of_injective S fun a b hab => ?_).symm
      exact sub_left_injective hab
    have hT2 : ∀ z ∈ T, z + z = 0 := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
      have hy2 : y + y = c₀ := (mem_filter.mp hy).2
      calc (y - y₀) + (y - y₀) = (y + y) - (y₀ + y₀) := by abel
        _ = c₀ - c₀ := by rw [hy2, hy₀2]
        _ = 0 := sub_self c₀
    let Wa := W.toAffine
    let p2 : Polynomial ℂ :=
      Polynomial.X ^ 3 + Polynomial.C (Wa.a₂ + Wa.a₁ ^ 2 / 4) * Polynomial.X ^ 2 +
      Polynomial.C (Wa.a₄ + Wa.a₁ * Wa.a₃ / 2) * Polynomial.X +
      Polynomial.C (Wa.a₆ + Wa.a₃ ^ 2 / 4)
    have hp2_ne : p2 ≠ 0 := by
      intro h0
      have h3 : p2.coeff 3 = 1 := by
        simp only [p2, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
          Polynomial.coeff_X, Polynomial.coeff_C]
        simp
      rw [h0, Polynomial.coeff_zero] at h3
      exact zero_ne_one h3
    have hp2_deg : p2.natDegree ≤ 3 := by
      refine (Polynomial.natDegree_add_le _ _).trans
        (max_le ?_ (by simp only [Polynomial.natDegree_C, Nat.zero_le]))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    let Tnz : Finset Wa.Point := T.erase 0
    have hT_le : T.card ≤ Tnz.card + 1 := by
      dsimp only [Tnz]
      by_cases h0 : (0 : Wa.Point) ∈ T
      · rw [Finset.card_erase_of_mem h0]; omega
      · rw [Finset.erase_eq_of_notMem h0]; omega
    let xOf : Wa.Point → ℂ := fun p => match p with
      | .zero => 0
      | .some x _ _ => x
    have hTnz_le : Tnz.card ≤ p2.roots.toFinset.card := by
      refine card_le_card_of_injOn xOf ?_ ?_
      · intro z hz
        have hz0 : z ≠ 0 := (mem_erase.mp hz).1
        have hz2 : z + z = 0 := hT2 z (mem_erase.mp hz).2
        cases z with
        | zero => exact (hz0 rfl).elim
        | some x y hns =>
          have hneg : WeierstrassCurve.Affine.Point.some x y hns =
              -WeierstrassCurve.Affine.Point.some x y hns := eq_neg_of_add_eq_zero_left hz2
          rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hneg
          have hy_eq : 2 * y + Wa.a₁ * x + Wa.a₃ = 0 := by
            have := hneg.2
            simp only [WeierstrassCurve.Affine.negY] at this
            linear_combination this
          have heq : y ^ 2 + Wa.a₁ * x * y + Wa.a₃ * y =
              x ^ 3 + Wa.a₂ * x ^ 2 + Wa.a₄ * x + Wa.a₆ :=
            (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
          simp only [xOf, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp2_ne,
            Polynomial.IsRoot, p2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          linear_combination -heq + (1 / 4 : ℂ) * (2 * y + Wa.a₁ * x + Wa.a₃) * hy_eq
      · intro z₁ hz₁ z₂ hz₂ hx
        have h1ne : z₁ ≠ 0 := (mem_erase.mp hz₁).1
        have h2ne : z₂ ≠ 0 := (mem_erase.mp hz₂).1
        have h1t : z₁ + z₁ = 0 := hT2 z₁ (mem_erase.mp hz₁).2
        have h2t : z₂ + z₂ = 0 := hT2 z₂ (mem_erase.mp hz₂).2
        cases z₁ with
        | zero => exact (h1ne rfl).elim
        | some x₁ y₁ h₁ =>
          cases z₂ with
          | zero => exact (h2ne rfl).elim
          | some x₂ y₂ h₂ =>
            dsimp [xOf] at hx
            have hn1 := eq_neg_of_add_eq_zero_left h1t
            have hn2 := eq_neg_of_add_eq_zero_left h2t
            rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hn1 hn2
            have hy12 : y₁ = y₂ := by
              have e1 := hn1.2; have e2 := hn2.2
              simp only [WeierstrassCurve.Affine.negY] at e1 e2
              subst hx
              have : (2 : ℂ) * (y₁ - y₂) = 0 := by linear_combination e1 - e2
              exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by norm_num))
            simp [hx, hy12]
    have hroots : p2.roots.toFinset.card ≤ 3 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hp2_deg)
    change S.card ≤ 4
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    change S.card ≤ 4
    rw [hS, card_empty]; exact Nat.zero_le _

lemma weierstrass_three_torsion_le_9 (W : WeierstrassCurve.Projective ℂ)
    (A : Finset W.toAffine.Point) :
    (A.filter (fun y => y + y + y = 0)).card ≤ 9 := by
  let Wa := W.toAffine
  let T : Finset Wa.Point := A.filter (fun y => y + y + y = 0)
  let Tnz : Finset Wa.Point := T.erase 0
  have hT_le : T.card ≤ Tnz.card + 1 := by
    dsimp only [Tnz]
    by_cases h0 : (0 : Wa.Point) ∈ T
    · rw [Finset.card_erase_of_mem h0]; omega
    · rw [Finset.erase_eq_of_notMem h0]; omega
  let B₁ : Polynomial ℂ :=
    Polynomial.C 6 * Polynomial.X ^ 2 +
    Polynomial.C (4 * Wa.a₂ + Wa.a₁ ^ 2) * Polynomial.X +
    Polynomial.C (2 * Wa.a₄ + Wa.a₁ * Wa.a₃)
  let D₁ : Polynomial ℂ :=
    Polynomial.C 4 * (Polynomial.X ^ 3 + Polynomial.C Wa.a₂ * Polynomial.X ^ 2 +
      Polynomial.C Wa.a₄ * Polynomial.X + Polynomial.C Wa.a₆) +
    (Polynomial.C Wa.a₁ * Polynomial.X + Polynomial.C Wa.a₃) ^ 2
  let p3 : Polynomial ℂ :=
    B₁ ^ 2 - (Polynomial.C 12 * Polynomial.X + Polynomial.C (Wa.a₁ ^ 2 + 4 * Wa.a₂)) * D₁
  have hlin2 : (Polynomial.C Wa.a₁ * Polynomial.X + Polynomial.C Wa.a₃).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans
      (max_le ?_ (by simp only [Polynomial.natDegree_C, Nat.zero_le]))
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hD1 : D₁.natDegree ≤ 3 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_add_le _ _).trans
        (max_le ?_ (by simp only [Polynomial.natDegree_C, Nat.zero_le]))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
      exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    · refine Polynomial.natDegree_pow_le.trans ?_
      omega
  have hp3_deg : p3.natDegree ≤ 4 := by
    have hB1 : B₁.natDegree ≤ 2 := by
      refine (Polynomial.natDegree_add_le _ _).trans
        (max_le ?_ (by simp only [Polynomial.natDegree_C, Nat.zero_le]))
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hB2 : (B₁ ^ 2).natDegree ≤ 4 :=
      Polynomial.natDegree_pow_le.trans (by omega)
    have hlin : (Polynomial.C 12 * Polynomial.X + Polynomial.C (Wa.a₁ ^ 2 + 4 * Wa.a₂)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans
        (max_le ?_ (by simp only [Polynomial.natDegree_C, Nat.zero_le]))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have hmul : ((Polynomial.C 12 * Polynomial.X + Polynomial.C (Wa.a₁ ^ 2 + 4 * Wa.a₂)) * D₁).natDegree ≤ 4 :=
      Polynomial.natDegree_mul_le.trans (by omega)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le hB2 hmul)
  have hp3_ne : p3 ≠ 0 := by
    intro h0
    have hc4 := congrArg (fun p : Polynomial ℂ => p.coeff 4) h0
    have hB1_sq : (B₁ ^ 2).coeff 4 = 36 := by
      rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      have hB1_3 : B₁.coeff 3 = 0 := by
        simp only [B₁, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]; simp
      have hB1_4 : B₁.coeff 4 = 0 := by
        simp only [B₁, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]; simp
      have hB1_2 : B₁.coeff 2 = 6 := by
        simp only [B₁, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C]; simp
      rw [hB1_3, hB1_4, hB1_2]; norm_num
    have hlin_D1 : ((Polynomial.C 12 * Polynomial.X + Polynomial.C (Wa.a₁ ^ 2 + 4 * Wa.a₂)) * D₁).coeff 4 = 48 := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      have hL1 : (Polynomial.C 12 * Polynomial.X + Polynomial.C (Wa.a₁ ^ 2 + 4 * Wa.a₂)).coeff 1 = 12 := by
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]; simp
      have hL2 : (Polynomial.C 12 * Polynomial.X + Polynomial.C (Wa.a₁ ^ 2 + 4 * Wa.a₂)).coeff 2 = 0 := by
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]; simp
      have hL3 : (Polynomial.C 12 * Polynomial.X + Polynomial.C (Wa.a₁ ^ 2 + 4 * Wa.a₂)).coeff 3 = 0 := by
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]; simp
      have hL4 : (Polynomial.C 12 * Polynomial.X + Polynomial.C (Wa.a₁ ^ 2 + 4 * Wa.a₂)).coeff 4 = 0 := by
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]; simp
      have hD3 : D₁.coeff 3 = 4 := by
        have hsq3 : ((Polynomial.C Wa.a₁ * Polynomial.X + Polynomial.C Wa.a₃) ^ 2).coeff 3 = 0 := by
          refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
          have := Polynomial.natDegree_pow_le (p := Polynomial.C Wa.a₁ * Polynomial.X + Polynomial.C Wa.a₃) (n := 2)
          omega
        simp only [D₁, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C, hsq3]
        simp
      have hD4 : D₁.coeff 4 = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hL1, hL2, hL3, hL4, hD3, hD4]; norm_num
    simp only [p3, Polynomial.coeff_sub, Polynomial.coeff_zero, hB1_sq, hlin_D1] at hc4
    norm_num at hc4
  let xOf : Wa.Point → ℂ := fun p => match p with
    | .zero => 0
    | .some x _ _ => x
  have hmap : Tnz.image xOf ⊆ p3.roots.toFinset := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
    have hz0 : z ≠ 0 := (mem_erase.mp hz).1
    have hz3 : z + z + z = 0 := (mem_filter.mp (mem_erase.mp hz).2).2
    cases z with
    | zero => exact (hz0 rfl).elim
    | some x y hns =>
      have hy_ne : y ≠ Wa.negY x y := by
        intro hy_eq
        have h20 : WeierstrassCurve.Affine.Point.some x y hns +
            WeierstrassCurve.Affine.Point.some x y hns = 0 :=
          WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy_eq
        rw [h20, zero_add] at hz3
        exact hz0 hz3
      have h2eq : WeierstrassCurve.Affine.Point.some x y hns +
          WeierstrassCurve.Affine.Point.some x y hns = -WeierstrassCurve.Affine.Point.some x y hns :=
        eq_neg_of_add_eq_zero_left hz3
      rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne' hy_ne, neg_inj,
        WeierstrassCurve.Affine.Point.some.injEq] at h2eq
      have haddX : Wa.addX x x (Wa.slope x x y y) = x := h2eq.1
      rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne] at haddX
      set d : ℂ := 2 * y + Wa.a₁ * x + Wa.a₃
      set n : ℂ := 3 * x ^ 2 + 2 * Wa.a₂ * x + Wa.a₄ - Wa.a₁ * y
      have hd_eq : y - Wa.negY x y = d := by simp [WeierstrassCurve.Affine.negY, d]; ring
      have hd_ne : d ≠ 0 := by rw [← hd_eq]; exact sub_ne_zero.mpr hy_ne
      rw [hd_eq] at haddX
      change (n / d) ^ 2 + Wa.a₁ * (n / d) - Wa.a₂ - x - x = x at haddX
      have hnd : n ^ 2 + Wa.a₁ * n * d - (Wa.a₂ + 3 * x) * d ^ 2 = 0 := by
        field_simp [hd_ne] at haddX
        linear_combination haddX
      have heq : y ^ 2 + Wa.a₁ * x * y + Wa.a₃ * y =
          x ^ 3 + Wa.a₂ * x ^ 2 + Wa.a₄ * x + Wa.a₆ :=
        (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
      have h2n : 2 * n + Wa.a₁ * d =
          6 * x ^ 2 + (4 * Wa.a₂ + Wa.a₁ ^ 2) * x + (2 * Wa.a₄ + Wa.a₁ * Wa.a₃) := by
        dsimp [n, d]; ring
      have hd2 : d ^ 2 = 4 * (x ^ 3 + Wa.a₂ * x ^ 2 + Wa.a₄ * x + Wa.a₆) +
          (Wa.a₁ * x + Wa.a₃) ^ 2 := by
        dsimp [d]; linear_combination 4 * heq
      simp only [xOf, Multiset.mem_toFinset, Polynomial.mem_roots hp3_ne, Polynomial.IsRoot, p3, B₁, D₁,
        Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [← h2n, ← hd2]
      linear_combination 4 * hnd
  have hfib : ∀ r ∈ Tnz.image xOf, (Tnz.filter (fun z => xOf z = r)).card ≤ 2 := by
    intro r _
    by_cases hne : (Tnz.filter (fun z => xOf z = r)).Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      have hsub : Tnz.filter (fun z => xOf z = r) ⊆ ({z₀, -z₀} : Finset Wa.Point) := by
        intro z hz
        have h1ne : z ≠ 0 := (mem_erase.mp (mem_filter.mp hz).1).1
        have h0ne : z₀ ≠ 0 := (mem_erase.mp (mem_filter.mp hz₀).1).1
        have hx : xOf z = xOf z₀ := (mem_filter.mp hz).2.trans (mem_filter.mp hz₀).2.symm
        cases z with
        | zero => exact (h1ne rfl).elim
        | some x₁ y₁ h₁ =>
          cases z₀ with
          | zero => exact (h0ne rfl).elim
          | some x₂ y₂ h₂ =>
            dsimp [xOf] at hx
            rcases (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h₁) (h₂ := h₂)).mp hx with heq | hneg
            · simp [heq]
            · simp [hneg]
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, card_empty]; omega
  have hTnz_le : Tnz.card ≤ 2 * (Tnz.image xOf).card := by
    have hsum : Tnz.card = ∑ r ∈ Tnz.image xOf, (Tnz.filter (fun z => xOf z = r)).card := by
      rw [Finset.card_eq_sum_card_fiberwise fun z hz => mem_image_of_mem xOf hz]
    rw [hsum]
    calc ∑ r ∈ Tnz.image xOf, (Tnz.filter (fun z => xOf z = r)).card
        ≤ ∑ _r ∈ Tnz.image xOf, 2 := sum_le_sum hfib
      _ = 2 * (Tnz.image xOf).card := by simp [mul_comm]
  have himg_le : (Tnz.image xOf).card ≤ 4 :=
    (card_le_card hmap).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hp3_deg))
  change T.card ≤ 9
  omega

lemma weierstrass_collinear_of_Z_eq_zero {W : WeierstrassCurve.Projective ℂ}
    {v₁ v₂ v₃ : Fin 3 → ℂ}
    (h₁ : W.Nonsingular v₁) (h₂ : W.Nonsingular v₂) (h₃ : W.Nonsingular v₃)
    (h12 : WeierstrassCurve.Projective.Point.toAffine W v₁ ≠ WeierstrassCurve.Projective.Point.toAffine W v₂)
    (h13 : WeierstrassCurve.Projective.Point.toAffine W v₁ ≠ WeierstrassCurve.Projective.Point.toAffine W v₃)
    (h23 : WeierstrassCurve.Projective.Point.toAffine W v₂ ≠ WeierstrassCurve.Projective.Point.toAffine W v₃)
    (hv₃z : v₃ 2 = 0)
    (hdet : Matrix.det (Matrix.of ![v₁, v₂, v₃]) = 0) :
    WeierstrassCurve.Projective.Point.toAffine W v₁ +
      WeierstrassCurve.Projective.Point.toAffine W v₂ +
      WeierstrassCurve.Projective.Point.toAffine W v₃ = 0 := by
  have h3_zero : WeierstrassCurve.Projective.Point.toAffine W v₃ = 0 :=
    WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero hv₃z
  have hv₁z : v₁ 2 ≠ 0 := by
    intro h0; apply h13; rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero h0, h3_zero]
  have hv₂z : v₂ 2 ≠ 0 := by
    intro h0; apply h23; rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero h0, h3_zero]
  have hv₃x : v₃ 0 = 0 := W.X_eq_zero_of_Z_eq_zero h₃.1 hv₃z
  have hv₃y : v₃ 1 ≠ 0 := W.Y_ne_zero_of_Z_eq_zero h₃ hv₃z
  rw [Matrix.det_fin_three] at hdet
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, hv₃x, hv₃z, mul_zero, sub_zero, add_zero,
    zero_sub] at hdet
  have hprod : v₃ 1 * (v₂ 0 * v₁ 2 - v₁ 0 * v₂ 2) = 0 := by linear_combination hdet
  have hx_mul : v₁ 0 * v₂ 2 = v₂ 0 * v₁ 2 := by
    have := (mul_eq_zero.mp hprod).resolve_left hv₃y
    linear_combination -this
  have hx_eq : v₁ 0 / v₁ 2 = v₂ 0 / v₂ 2 := (div_eq_div_iff hv₁z hv₂z).mpr hx_mul
  rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero h₁ hv₁z,
    WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero h₂ hv₂z, h3_zero, add_zero]
  have heq₁ : W.toAffine.Equation (v₁ 0 / v₁ 2) (v₁ 1 / v₁ 2) := (W.equation_of_Z_ne_zero hv₁z).mp h₁.1
  have heq₂ : W.toAffine.Equation (v₂ 0 / v₂ 2) (v₂ 1 / v₂ 2) := (W.equation_of_Z_ne_zero hv₂z).mp h₂.1
  rcases WeierstrassCurve.Affine.Y_eq_of_X_eq heq₁ heq₂ hx_eq with hy_eq | hy_neg
  · exfalso; apply h12
    rw [WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero h₁ hv₁z,
      WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero h₂ hv₂z,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx_eq, hy_eq⟩
  · exact WeierstrassCurve.Affine.Point.add_of_Y_eq hx_eq hy_neg

lemma weierstrass_collinear_add_eq_zero {W : WeierstrassCurve.Projective ℂ}
    {v₁ v₂ v₃ : Fin 3 → ℂ}
    (h₁ : W.Nonsingular v₁) (h₂ : W.Nonsingular v₂) (h₃ : W.Nonsingular v₃)
    (h12 : WeierstrassCurve.Projective.Point.toAffine W v₁ ≠ WeierstrassCurve.Projective.Point.toAffine W v₂)
    (h13 : WeierstrassCurve.Projective.Point.toAffine W v₁ ≠ WeierstrassCurve.Projective.Point.toAffine W v₃)
    (h23 : WeierstrassCurve.Projective.Point.toAffine W v₂ ≠ WeierstrassCurve.Projective.Point.toAffine W v₃)
    (hdet : Matrix.det (Matrix.of ![v₁, v₂, v₃]) = 0) :
    WeierstrassCurve.Projective.Point.toAffine W v₁ +
      WeierstrassCurve.Projective.Point.toAffine W v₂ +
      WeierstrassCurve.Projective.Point.toAffine W v₃ = 0 := by
  by_cases hv₃z : v₃ 2 = 0
  · exact weierstrass_collinear_of_Z_eq_zero h₁ h₂ h₃ h12 h13 h23 hv₃z hdet
  by_cases hv₂z : v₂ 2 = 0
  · have hdet' : Matrix.det (Matrix.of ![v₁, v₃, v₂]) = 0 := by
      rw [Matrix.det_fin_three] at hdet ⊢
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at hdet ⊢
      linear_combination -hdet
    have h := weierstrass_collinear_of_Z_eq_zero h₁ h₃ h₂ h13 h12 h23.symm hv₂z hdet'
    convert h using 1; abel
  by_cases hv₁z : v₁ 2 = 0
  · have hdet' : Matrix.det (Matrix.of ![v₂, v₃, v₁]) = 0 := by
      rw [Matrix.det_fin_three] at hdet ⊢
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at hdet ⊢
      linear_combination hdet
    have h := weierstrass_collinear_of_Z_eq_zero h₂ h₃ h₁ h23 h12.symm h13.symm hv₁z hdet'
    convert h using 1; abel
  -- All three points are affine (vᵢ 2 ≠ 0)
  set x₁ : ℂ := v₁ 0 / v₁ 2
  set y₁ : ℂ := v₁ 1 / v₁ 2
  set x₂ : ℂ := v₂ 0 / v₂ 2
  set y₂ : ℂ := v₂ 1 / v₂ 2
  set x₃ : ℂ := v₃ 0 / v₃ 2
  set y₃ : ℂ := v₃ 1 / v₃ 2
  have h1a : WeierstrassCurve.Projective.Point.toAffine W v₁ =
      .some x₁ y₁ ((W.nonsingular_of_Z_ne_zero hv₁z).mp h₁) :=
    WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero h₁ hv₁z
  have h2a : WeierstrassCurve.Projective.Point.toAffine W v₂ =
      .some x₂ y₂ ((W.nonsingular_of_Z_ne_zero hv₂z).mp h₂) :=
    WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero h₂ hv₂z
  have h3a : WeierstrassCurve.Projective.Point.toAffine W v₃ =
      .some x₃ y₃ ((W.nonsingular_of_Z_ne_zero hv₃z).mp h₃) :=
    WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero h₃ hv₃z
  have heq₁ : W.toAffine.Equation x₁ y₁ := ((W.nonsingular_of_Z_ne_zero hv₁z).mp h₁).1
  have heq₂ : W.toAffine.Equation x₂ y₂ := ((W.nonsingular_of_Z_ne_zero hv₂z).mp h₂).1
  have heq₃ : W.toAffine.Equation x₃ y₃ := ((W.nonsingular_of_Z_ne_zero hv₃z).mp h₃).1
  have hdet_aff : (x₂ - x₁) * (y₃ - y₁) - (y₂ - y₁) * (x₃ - x₁) = 0 := by
    rw [Matrix.det_fin_three] at hdet
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hdet
    dsimp [x₁, y₁, x₂, y₂, x₃, y₃]
    field_simp [hv₁z, hv₂z, hv₃z]
    linear_combination v₁ 2 * hdet
  have h12_xy : ¬ (x₁ = x₂ ∧ y₁ = y₂) := by
    rintro ⟨hx, hy⟩; apply h12; rw [h1a, h2a, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx, hy⟩
  have h13_xy : ¬ (x₁ = x₃ ∧ y₁ = y₃) := by
    rintro ⟨hx, hy⟩; apply h13; rw [h1a, h3a, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx, hy⟩
  have h23_xy : ¬ (x₂ = x₃ ∧ y₂ = y₃) := by
    rintro ⟨hx, hy⟩; apply h23; rw [h2a, h3a, WeierstrassCurve.Affine.Point.some.injEq]; exact ⟨hx, hy⟩
  by_cases hx12 : x₁ = x₂
  · exfalso
    have hy12 : y₁ ≠ y₂ := fun hy => h12_xy ⟨hx12, hy⟩
    rw [hx12, sub_self, zero_mul, zero_sub, neg_eq_zero] at hdet_aff
    have hx31 : x₃ = x₂ := sub_eq_zero.mp ((mul_eq_zero.mp hdet_aff).resolve_left (sub_ne_zero.mpr hy12.symm))
    have hy1_neg : y₁ = W.toAffine.negY x₂ y₂ :=
      (WeierstrassCurve.Affine.Y_eq_of_X_eq heq₁ heq₂ hx12).resolve_left hy12
    have hy32 : y₃ ≠ y₂ := fun hy => h23_xy ⟨hx31.symm, hy.symm⟩
    have hy3_neg : y₃ = W.toAffine.negY x₂ y₂ :=
      (WeierstrassCurve.Affine.Y_eq_of_X_eq heq₃ heq₂ hx31).resolve_left hy32
    exact h13_xy ⟨hx12.trans hx31.symm, hy1_neg.trans hy3_neg.symm⟩
  · set ℓ : ℂ := W.toAffine.slope x₁ x₂ y₁ y₂
    have hℓ : ℓ = (y₁ - y₂) / (x₁ - x₂) := WeierstrassCurve.Affine.slope_of_X_ne hx12
    have hy3_eq : y₃ = ℓ * (x₃ - x₁) + y₁ := by
      have hx21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hx12)
      rw [hℓ]; field_simp [sub_ne_zero.mpr hx12, hx21]
      linear_combination -hdet_aff
    have hadd_zero : (W.toAffine.addPolynomial x₁ y₁ ℓ).eval x₃ = 0 := by
      have hev := (WeierstrassCurve.Affine.equation_iff x₃ y₃).mp heq₃
      rw [WeierstrassCurve.Affine.addPolynomial_eq, Cubic.toPoly]
      simp only [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [hy3_eq] at hev
      linear_combination hev
    have hfac := WeierstrassCurve.Affine.addPolynomial_slope heq₁ heq₂ (fun h => hx12 h.1)
    change W.toAffine.addPolynomial x₁ y₁ ℓ =
      -((Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) *
        (Polynomial.X - Polynomial.C (W.toAffine.addX x₁ x₂ ℓ))) at hfac
    rw [hfac] at hadd_zero
    simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, neg_eq_zero] at hadd_zero
    have hx31 : x₃ - x₁ ≠ 0 := by
      intro h0; have hx := sub_eq_zero.mp h0
      rw [hx, sub_self, mul_zero, zero_add] at hy3_eq
      exact h13_xy ⟨hx.symm, hy3_eq.symm⟩
    have hx32 : x₃ - x₂ ≠ 0 := by
      intro h0; have hx := sub_eq_zero.mp h0
      have hy : y₃ = y₂ := by
        rw [hx, hℓ] at hy3_eq
        have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
        field_simp [hne] at hy3_eq
        have hmul : (y₃ - y₂) * (x₁ - x₂) = 0 := by linear_combination hy3_eq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)
      exact h23_xy ⟨hx.symm, hy.symm⟩
    have hx3_eq : x₃ = W.toAffine.addX x₁ x₂ ℓ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hadd_zero).resolve_left (mul_ne_zero hx31 hx32))
    have hy3_negAdd : y₃ = W.toAffine.negAddY x₁ x₂ y₁ ℓ := by
      rw [WeierstrassCurve.Affine.negAddY, ← hx3_eq]; exact hy3_eq
    rw [h1a, h2a, h3a, WeierstrassCurve.Affine.Point.add_of_X_ne' hx12]
    have hpt : (WeierstrassCurve.Affine.Point.some x₃ y₃ ((W.nonsingular_of_Z_ne_zero hv₃z).mp h₃)) =
        WeierstrassCurve.Affine.Point.some (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.negAddY x₁ x₂ y₁ ℓ)
          (WeierstrassCurve.Affine.nonsingular_negAdd ((W.nonsingular_of_Z_ne_zero hv₁z).mp h₁)
            ((W.nonsingular_of_Z_ne_zero hv₂z).mp h₂) (fun h => hx12 h.1)) := by
      simp [hx3_eq, hy3_negAdd]
    rw [hpt, neg_add_cancel]

lemma weierstrass_tangent_grad_eq_zero {W : WeierstrassCurve.Projective ℂ}
    {v w : Fin 3 → ℂ} (hv : W.Nonsingular v) (hw : W.Nonsingular w)
    (hne : WeierstrassCurve.Projective.Point.toAffine W v ≠ WeierstrassCurve.Projective.Point.toAffine W w)
    (h2vw : WeierstrassCurve.Projective.Point.toAffine W v +
      WeierstrassCurve.Projective.Point.toAffine W v +
      WeierstrassCurve.Projective.Point.toAffine W w = 0) :
    ∑ j : Fin 3, MvPolynomial.eval v (pderiv j W.polynomial) * w j = 0 := by
  by_cases hvz : v 2 = 0
  · exfalso
    have hv0 : WeierstrassCurve.Projective.Point.toAffine W v = 0 :=
      WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero hvz
    rw [hv0, zero_add, zero_add] at h2vw
    exact hne (hv0.trans h2vw.symm)
  by_cases hwz : w 2 = 0
  · have hw0 : WeierstrassCurve.Projective.Point.toAffine W w = 0 :=
      WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero hwz
    rw [hw0, add_zero, WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero hv hvz] at h2vw
    have hneg := eq_neg_of_add_eq_zero_left h2vw
    rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq] at hneg
    have hy0 : 2 * (v 1 / v 2) + W.a₁ * (v 0 / v 2) + W.a₃ = 0 := by
      have := hneg.2; simp only [WeierstrassCurve.Affine.negY] at this; linear_combination this
    have hwx : w 0 = 0 := W.X_eq_zero_of_Z_eq_zero hw.1 hwz
    rw [Fin.sum_univ_three]
    change MvPolynomial.eval v W.polynomialX * w 0 + MvPolynomial.eval v W.polynomialY * w 1 +
      MvPolynomial.eval v W.polynomialZ * w 2 = 0
    rw [hwx, hwz, mul_zero, mul_zero, zero_add, add_zero, W.eval_polynomialY]
    have hY0 : 2 * v 1 * v 2 + W.a₁ * v 0 * v 2 + W.a₃ * v 2 ^ 2 = 0 := by
      field_simp [hvz] at hy0
      linear_combination v 2 * hy0
    rw [hY0, zero_mul]
  -- Both v and w are affine
  set x₁ : ℂ := v 0 / v 2
  set y₁ : ℂ := v 1 / v 2
  set x₂ : ℂ := w 0 / w 2
  set y₂ : ℂ := w 1 / w 2
  have hva : WeierstrassCurve.Projective.Point.toAffine W v =
      .some x₁ y₁ ((W.nonsingular_of_Z_ne_zero hvz).mp hv) :=
    WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero hv hvz
  have hwa : WeierstrassCurve.Projective.Point.toAffine W w =
      .some x₂ y₂ ((W.nonsingular_of_Z_ne_zero hwz).mp hw) :=
    WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero hw hwz
  have hy_ne : y₁ ≠ W.toAffine.negY x₁ y₁ := by
    intro hy_eq
    rw [hva, hwa, WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy_eq, zero_add] at h2vw
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2vw
  have h2eq : WeierstrassCurve.Projective.Point.toAffine W v +
      WeierstrassCurve.Projective.Point.toAffine W v =
      -WeierstrassCurve.Projective.Point.toAffine W w := eq_neg_of_add_eq_zero_left h2vw
  rw [hva, hwa, WeierstrassCurve.Affine.Point.add_self_of_Y_ne' hy_ne, neg_inj,
    WeierstrassCurve.Affine.Point.some.injEq] at h2eq
  set ℓ : ℂ := W.toAffine.slope x₁ x₁ y₁ y₁
  have hx₂_eq : x₂ = W.toAffine.addX x₁ x₁ ℓ := h2eq.1.symm
  have hy₂_eq : y₂ = ℓ * (x₂ - x₁) + y₁ := by
    have h := h2eq.2.symm
    rw [WeierstrassCurve.Affine.negAddY, ← hx₂_eq] at h
    exact h
  have hℓ : ℓ = -W.toAffine.polynomialX.evalEval x₁ y₁ / W.toAffine.polynomialY.evalEval x₁ y₁ :=
    WeierstrassCurve.Affine.slope_of_Y_ne_eq_evalEval rfl hy_ne
  have hPY_ne : W.toAffine.polynomialY.evalEval x₁ y₁ ≠ 0 := by
    rw [WeierstrassCurve.Affine.evalEval_polynomialY]
    have hne' : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy_ne
    simp only [WeierstrassCurve.Affine.negY] at hne'
    convert hne' using 1; ring
  have haff : W.toAffine.polynomialX.evalEval x₁ y₁ * (x₂ - x₁) +
      W.toAffine.polynomialY.evalEval x₁ y₁ * (y₂ - y₁) = 0 := by
    rw [hy₂_eq, hℓ]
    field_simp [hPY_ne]
    ring
  dsimp only [x₁, y₁, x₂, y₂] at haff
  rw [← W.eval_polynomialX_of_Z_ne_zero hvz, ← W.eval_polynomialY_of_Z_ne_zero hvz] at haff
  have heuler := W.polynomial_relation v
  have hv_eq : MvPolynomial.eval v W.polynomial = 0 := hv.1
  rw [hv_eq, mul_zero] at heuler
  rw [Fin.sum_univ_three]
  change MvPolynomial.eval v W.polynomialX * w 0 + MvPolynomial.eval v W.polynomialY * w 1 +
    MvPolynomial.eval v W.polynomialZ * w 2 = 0
  have hscaled : v 2 * (MvPolynomial.eval v W.polynomialX * w 0 +
      MvPolynomial.eval v W.polynomialY * w 1 + MvPolynomial.eval v W.polynomialZ * w 2) = 0 := by
    have haff' : MvPolynomial.eval v W.polynomialX * (w 0 * v 2 - v 0 * w 2) +
        MvPolynomial.eval v W.polynomialY * (w 1 * v 2 - v 1 * w 2) = 0 := by
      field_simp [hvz, hwz] at haff
      linear_combination haff
    linear_combination haff' - w 2 * heuler
  exact (mul_eq_zero.mp hscaled).resolve_left hvz

lemma smooth_cubic_lower {K : ℕ} {P : MvPolynomial (Fin 2) ℝ}
    (hP_irr : Irreducible P) (hP_deg : P.totalDegree = 3)
    {s S₀ O_out O_sing : Finset ℝ²}
    (hS₀_sub : S₀ ⊆ s) (hpart : s ⊆ S₀ ∪ O_out ∪ O_sing)
    (hO_disj : Disjoint S₀ O_out) (hO_card : O_out.card ≤ K) (hSing_card : O_sing.card ≤ 1)
    (hSing_no_secant : ∀ q ∈ O_sing, ∀ x ∈ S₀, ∀ y ∈ S₀, x ≠ y → q ∉ line[ℝ, x, y])
    (hS₀_zero : ∀ x ∈ S₀, MvPolynomial.eval (fun i => x i) P = 0)
    (hS₀_smooth : ∀ x ∈ S₀, ¬ isSingular P x)
    (hO_ne : ∀ o ∈ O_out, MvPolynomial.eval (fun i => o i) P ≠ 0)
    (hN : 5 * K + 30 ≤ s.card)
    (hF_smooth : ∀ q : Fin 3 → ℂ, q ≠ 0 → MvPolynomial.eval q (homog3 P) = 0 →
      ∃ k : Fin 3, MvPolynomial.eval q (pderiv k (homog3 P)) ≠ 0) :
    s.card < (ordinaryLines s).card + (94 * K + 107) := by
  have hF_hom : (homog3 P).IsHomogeneous 3 := homog3_isHomogeneous (le_of_eq hP_deg)
  have hS₀_card2 : 2 ≤ S₀.card := by
    have h1 : s.card ≤ S₀.card + O_out.card + O_sing.card :=
      (card_le_card hpart).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    omega
  have hF_ne : homog3 P ≠ 0 := by
    intro h0
    obtain ⟨x₁, _, x₂, _, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < S₀.card)
    have hv : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx12.symm
    have hlp := linePoly_ne_zero_of_irreducible hP_irr hP_deg x₁ (x₂ - x₁) hv
    have hvan : ∀ t : ℝ, (linePoly P x₁ (x₂ - x₁)).eval t = 0 := by
      intro t
      rw [eval_linePoly]
      have := congrArg (MvPolynomial.eval ![((x₁ + t • (x₂ - x₁)) 0 : ℂ),
        ((x₁ + t • (x₂ - x₁)) 1 : ℂ), 1]) h0
      rw [eval_homog3_one, map_zero] at this
      exact Complex.ofReal_eq_zero.mp this
    have hfin : (Set.univ : Set ℝ).Finite := by
      refine ((linePoly P x₁ (x₂ - x₁)).roots.toFinset.finite_toSet).subset fun t _ => ?_
      simp [Polynomial.mem_roots hlp, Polynomial.IsRoot, hvan t]
    exact Set.infinite_univ hfin
  -- Find an inflection point O ≠ 0 on homog3 P
  obtain ⟨O, hO_ne0, hO_zero, hO_hess⟩ :
      ∃ O : Fin 3 → ℂ, O ≠ 0 ∧ MvPolynomial.eval O (homog3 P) = 0 ∧
        MvPolynomial.eval O (hessianPoly (homog3 P)) = 0 := by
    by_cases hH : hessianPoly (homog3 P) = 0
    · have hS₀_pos : 0 < S₀.card := by
        have h1 : s.card ≤ S₀.card + O_out.card + O_sing.card :=
          (card_le_card hpart).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
        omega
      obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hS₀_pos
      refine ⟨![(x₀ 0 : ℂ), (x₀ 1 : ℂ), 1], ?_, ?_, ?_⟩
      · intro h0; have := congrArg (fun f : Fin 3 → ℂ => f 2) h0; simp at this
      · rw [eval_homog3_one, hS₀_zero x₀ hx₀, Complex.ofReal_zero]
      · rw [hH, map_zero]
    · exact exists_common_zero_homog3 hF_hom (hessianPoly_isHomogeneous hF_hom) hF_ne hH
  obtain ⟨W, M, c_scale, hM_det, hc_ne, hW_poly⟩ :=
    smooth_to_weierstrass hF_hom hF_smooth hO_ne0 hO_zero hO_hess
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hMu
  let wOf : ℝ² → Fin 3 → ℂ := fun x => M⁻¹.mulVec ![(x 0 : ℂ), (x 1 : ℂ), 1]
  have hw_ns : ∀ x ∈ S₀, W.Nonsingular (wOf x) := by
    intro x hx
    have hMx : M.mulVec (wOf x) = ![(x 0 : ℂ), (x 1 : ℂ), 1] := by
      rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    have heq : W.Equation (wOf x) := by
      rw [WeierstrassCurve.Projective.Equation, hW_poly, map_mul, eval_C, eval_substMat, hMx,
        eval_homog3_one, hS₀_zero x hx, Complex.ofReal_zero, mul_zero]
    refine ⟨heq, ?_⟩
    by_contra hall
    push Not at hall
    obtain ⟨hX0, hY0, hZ0⟩ := hall
    have hgrad0 : ∀ j : Fin 3, MvPolynomial.eval (wOf x) (pderiv j W.polynomial) = 0 := by
      intro j; fin_cases j
      · exact hX0
      · exact hY0
      · exact hZ0
    obtain ⟨i, hi⟩ := (homog3_smooth_iff (le_of_eq hP_deg) (hS₀_zero x hx)).mp (hS₀_smooth x hx)
    apply hi
    have hdot := grad_dot_substMat M (homog3 P) (wOf x)
      (M⁻¹.mulVec (Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ)))
    have hMe : M.mulVec (M⁻¹.mulVec (Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ))) =
        Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ) := by
      rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec]
    rw [hMx, hMe] at hdot
    have hlhs : ∑ j : Fin 3, MvPolynomial.eval (wOf x) (pderiv j (substMat M (homog3 P))) *
        (M⁻¹.mulVec (Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ))) j = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := hgrad0 j
      rw [hW_poly, pderiv_mul, pderiv_C, zero_mul, zero_add, map_mul, eval_C] at hj
      rw [(mul_eq_zero.mp hj).resolve_left hc_ne, zero_mul]
    rw [hlhs] at hdot
    have hrhs : ∑ k : Fin 3, MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv k (homog3 P)) *
        Pi.single (M := fun _ : Fin 3 => ℂ) i (1 : ℂ) k =
        MvPolynomial.eval ![(x 0 : ℂ), (x 1 : ℂ), 1] (pderiv i (homog3 P)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro hi'; exact (hi' (Finset.mem_univ i)).elim
    rw [hrhs] at hdot
    exact hdot.symm
  let φ : ℝ² → W.toAffine.Point := fun x => WeierstrassCurve.Projective.Point.toAffine W (wOf x)
  have hφ_inj : Set.InjOn φ S₀ := by
    intro x₁ hx₁ x₂ hx₂ hφ
    have h1 := hw_ns x₁ hx₁
    have h2 := hw_ns x₂ hx₂
    have hprop : ∃ lam : ℂ, wOf x₁ = lam • wOf x₂ := by
      by_cases h1z : wOf x₁ 2 = 0
      · have h1a : φ x₁ = 0 := WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero h1z
        have h2a : φ x₂ = 0 := hφ.symm.trans h1a
        have h2z : wOf x₂ 2 = 0 := by
          by_contra h2z'
          rw [show φ x₂ = WeierstrassCurve.Projective.Point.toAffine W (wOf x₂) from rfl,
            WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero h2 h2z'] at h2a
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ h2a
        have h1x : wOf x₁ 0 = 0 := W.X_eq_zero_of_Z_eq_zero h1.1 h1z
        have h2x : wOf x₂ 0 = 0 := W.X_eq_zero_of_Z_eq_zero h2.1 h2z
        have h2y : wOf x₂ 1 ≠ 0 := W.Y_ne_zero_of_Z_eq_zero h2 h2z
        refine ⟨wOf x₁ 1 / wOf x₂ 1, ?_⟩
        ext i; fin_cases i
        · change wOf x₁ 0 = (wOf x₁ 1 / wOf x₂ 1) * wOf x₂ 0; simp [h1x, h2x]
        · change wOf x₁ 1 = (wOf x₁ 1 / wOf x₂ 1) * wOf x₂ 1; exact (div_mul_cancel₀ _ h2y).symm
        · change wOf x₁ 2 = (wOf x₁ 1 / wOf x₂ 1) * wOf x₂ 2; simp [h1z, h2z]
      · have h2z : wOf x₂ 2 ≠ 0 := by
          intro h2z'
          have h2a : φ x₂ = 0 := WeierstrassCurve.Projective.Point.toAffine_of_Z_eq_zero h2z'
          rw [h2a, show φ x₁ = WeierstrassCurve.Projective.Point.toAffine W (wOf x₁) from rfl,
            WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero h1 h1z] at hφ
          exact WeierstrassCurve.Affine.Point.some_ne_zero _ hφ
        rw [show φ x₁ = WeierstrassCurve.Projective.Point.toAffine W (wOf x₁) from rfl,
          show φ x₂ = WeierstrassCurve.Projective.Point.toAffine W (wOf x₂) from rfl,
          WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero h1 h1z,
          WeierstrassCurve.Projective.Point.toAffine_of_Z_ne_zero h2 h2z,
          WeierstrassCurve.Affine.Point.some.injEq] at hφ
        refine ⟨wOf x₁ 2 / wOf x₂ 2, ?_⟩
        ext i; fin_cases i
        · change wOf x₁ 0 = (wOf x₁ 2 / wOf x₂ 2) * wOf x₂ 0
          have := hφ.1; field_simp [h1z, h2z] at this ⊢; linear_combination this
        · change wOf x₁ 1 = (wOf x₁ 2 / wOf x₂ 2) * wOf x₂ 1
          have := hφ.2; field_simp [h1z, h2z] at this ⊢; linear_combination this
        · change wOf x₁ 2 = (wOf x₁ 2 / wOf x₂ 2) * wOf x₂ 2
          exact (div_mul_cancel₀ _ h2z).symm
    obtain ⟨lam, hlam_eq⟩ := hprop
    have hMeq : ![(x₁ 0 : ℂ), (x₁ 1 : ℂ), 1] = lam • ![(x₂ 0 : ℂ), (x₂ 1 : ℂ), 1] := by
      have := congrArg M.mulVec hlam_eq
      rw [Matrix.mulVec_smul] at this
      simpa [wOf, Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec] using this
    have hlam1 : lam = 1 := by
      have := congrArg (fun f : Fin 3 → ℂ => f 2) hMeq
      simpa using this.symm
    rw [hlam1, one_smul] at hMeq
    ext i; fin_cases i
    · change x₁ 0 = x₂ 0
      exact Complex.ofReal_injective (by simpa using congrArg (fun f : Fin 3 → ℂ => f 0) hMeq)
    · change x₁ 1 = x₂ 1
      exact Complex.ofReal_injective (by simpa using congrArg (fun f : Fin 3 → ℂ => f 1) hMeq)
  refine ordinaryLines_lower_of_group_law hS₀_sub hpart hO_disj hO_card hSing_card hSing_no_secant
    φ hφ_inj (weierstrass_two_torsion_le_4 W (S₀.image φ))
    (weierstrass_three_torsion_le_9 W (S₀.image φ)) ?_ ?_ hN
  · -- Forward collinearity
    intro x hx y hy z hz hxy hzx hzy hzL
    have hdet0 := det_collinear_fin3 hxy hzL
    have hdet_w : Matrix.det (Matrix.of ![wOf x, wOf y, wOf z]) = 0 := by
      rw [show Matrix.of ![wOf x, wOf y, wOf z] = Matrix.of ![M⁻¹.mulVec _, M⁻¹.mulVec _, M⁻¹.mulVec _] from rfl,
        det_mulVec_fin3, hdet0, mul_zero]
    exact weierstrass_collinear_add_eq_zero (hw_ns x hx) (hw_ns y hy) (hw_ns z hz)
      (fun h => hxy (hφ_inj hx hy h)) (fun h => hzx.symm (hφ_inj hx hz h))
      (fun h => hzy.symm (hφ_inj hy hz h)) hdet_w
  · -- Tangency bound ≤ 45
    intro o ho
    refine tangency_card_le_45 hP_irr hP_deg M hM_det W.polynomial c_scale hc_ne hW_poly
      S₀ hS₀_zero o (hO_ne o ho) _ (filter_subset _ _) fun x hx => ?_
    obtain ⟨hxS, y, hyS, hyx, h2xy, hoL⟩ := mem_filter.mp hx
    refine ⟨y, hyS, hyx, hoL, ?_⟩
    exact weierstrass_tangent_grad_eq_zero (hw_ns x hxS) (hw_ns y hyS)
      (fun h => hyx.symm (hφ_inj hxS hyS h)) h2xy

end Erdos210H1Proof

/- ## Section 6: Main Theorem -/

theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R1_H1_R1_H2_R1.H1 := by
  intro K
  refine ⟨94 * K + 107, 5 * K + 30, ?_⟩
  intro s hN _ hord ⟨P, hP_irr, hP_deg, hK⟩
  exfalso
  let O_out : Finset ℝ² := s.filter (fun x => MvPolynomial.eval (fun i => x i) P ≠ 0)
  let O_sing : Finset ℝ² := s.filter (fun x => Erdos210H1Proof.isSingular P x)
  let S₀ : Finset ℝ² := s.filter (fun x => MvPolynomial.eval (fun i => x i) P = 0 ∧ ¬ Erdos210H1Proof.isSingular P x)
  have hS₀_sub : S₀ ⊆ s := fun x hx => (mem_filter.mp hx).1
  have hpart : s ⊆ S₀ ∪ O_out ∪ O_sing := by
    intro x hx
    by_cases h0 : MvPolynomial.eval (fun i => x i) P = 0
    · by_cases hs : Erdos210H1Proof.isSingular P x
      · exact mem_union_right _ (mem_filter.mpr ⟨hx, hs⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, h0, hs⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx, h0⟩))
  have hO_disj : Disjoint S₀ O_out := by
    rw [Finset.disjoint_left]
    intro x hxS hxO
    exact (mem_filter.mp hxO).2 (mem_filter.mp hxS).2.1
  have hO_card : O_out.card ≤ K := by convert hK
  have hSing_card : O_sing.card ≤ 1 :=
    Erdos210H1Proof.card_singular_le_one hP_irr hP_deg O_sing fun x hx => (mem_filter.mp hx).2
  have hSing_no_secant : ∀ q ∈ O_sing, ∀ x ∈ S₀, ∀ y ∈ S₀, x ≠ y → q ∉ line[ℝ, x, y] := by
    intro q hq x hx y hy hxy
    have hqx : q ≠ x := fun h => (mem_filter.mp hx).2.2 (h ▸ (mem_filter.mp hq).2)
    have hqy : q ≠ y := fun h => (mem_filter.mp hy).2.2 (h ▸ (mem_filter.mp hq).2)
    exact Erdos210H1Proof.not_mem_line_of_singular hP_irr hP_deg
      (mem_filter.mp hq).2 (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1 hxy hqx hqy
  have hS₀_zero : ∀ x ∈ S₀, MvPolynomial.eval (fun i => x i) P = 0 :=
    fun x hx => (mem_filter.mp hx).2.1
  have hS₀_smooth : ∀ x ∈ S₀, ¬ Erdos210H1Proof.isSingular P x :=
    fun x hx => (mem_filter.mp hx).2.2
  have hO_ne : ∀ o ∈ O_out, MvPolynomial.eval (fun i => o i) P ≠ 0 :=
    fun o ho => (mem_filter.mp ho).2
  have hlt : s.card < (ordinaryLines s).card + (94 * K + 107) := by
    by_cases hsing : ∃ q : Fin 3 → ℂ, q ≠ 0 ∧
        MvPolynomial.eval q (Erdos210H1Proof.homog3 P) = 0 ∧
        ∀ i : Fin 3, MvPolynomial.eval q (pderiv i (Erdos210H1Proof.homog3 P)) = 0
    · obtain ⟨q, hq_ne, hq_zero, hq_grad⟩ := hsing
      exact Erdos210H1Proof.singular_cubic_lower hP_irr hP_deg hS₀_sub hpart hO_disj hO_card
        hSing_card hSing_no_secant hS₀_zero hS₀_smooth hO_ne hN hq_ne hq_zero hq_grad
    · push Not at hsing
      exact Erdos210H1Proof.smooth_cubic_lower hP_irr hP_deg hS₀_sub hpart hO_disj hO_card
        hSing_card hSing_no_secant hS₀_zero hS₀_smooth hO_ne hN hsing
  omega
