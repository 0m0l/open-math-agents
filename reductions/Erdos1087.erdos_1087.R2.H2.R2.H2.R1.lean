import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R2

/-!
Group ordered bases by their perpendicular bisectors. At each occupancy threshold,
the ordinary rich-line estimate controls axes with at most the square of that
threshold in ordered bases. Only the more frequently repeated bisectors require
a new tail bound. Summation over the thresholds costs one harmonic factor.
-/

namespace OMA.R_Erdos1087_erdos_1087_R2_H2_R2_H2_R1

open Finset AffineSubspace EuclideanGeometry
open scoped EuclideanGeometry Classical

/-- The classical Szemerédi–Trotter rich-line estimate, with denominators cleared. -/
def H1 : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ (P : Finset ℝ²) (L : Finset (AffineSubspace ℝ ℝ²)) (k : ℕ),
    2 ≤ k → (∀ l ∈ L, IsLine l ∧ k ≤ (P.filter fun x => x ∈ l).card) →
    L.card * k ^ 3 ≤ A * (P.card ^ 2 + P.card * k ^ 2)

/-- Only ordered bases on axes containing at least k points and shared by more
than k² ordered bases. Small k are covered by the total number of bases.
The range k² ≥ |P| is empty by reflection uniqueness. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧ ∀ (P : Finset ℝ²) (k : ℕ),
    2 ≤ k → (P.card : ℝ) ^ δ < k → k ^ 2 < P.card →
    let axis := fun q : ℝ² × ℝ² => perpBisector q.1 q.2
    (k : ℝ) * ((P.offDiag.filter fun q =>
      k ≤ (P.filter fun x => x ∈ axis q).card ∧
      k ^ 2 < (P.offDiag.filter fun u => axis u = axis q).card).card : ℝ) ≤
        B * (P.card : ℝ) ^ (2 + δ)

/-- The first endpoint and a bisector determine the second endpoint. -/
lemma endpoint_of_bisector {a b c : ℝ²} (h : perpBisector a b = perpBisector a c) : b = c := by
  have hm₁ := midpoint_mem_perpBisector a b
  have hm₂ := midpoint_mem_perpBisector a c
  rw [h, mem_perpBisector_iff_dist_eq] at hm₁
  rw [← h, mem_perpBisector_iff_dist_eq] at hm₂
  rw [dist_midpoint_left, Real.norm_two, dist_comm _ c] at hm₁
  rw [dist_midpoint_left, Real.norm_two, dist_comm _ b] at hm₂
  have hc := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq c a b
  have hb := dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq b a c
  rw [← hm₁, dist_comm c a, dist_comm c b] at hc
  rw [← hm₂, dist_comm b a] at hb
  apply dist_eq_zero.mp
  nlinarith [sq_nonneg (dist b c)]

lemma bases_on_axis_le (P : Finset ℝ²) (l : AffineSubspace ℝ ℝ²) :
    (P.offDiag.filter fun q => perpBisector q.1 q.2 = l).card ≤ P.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro q hq
    exact (mem_offDiag.mp (mem_filter.mp hq).1).1
  · rintro ⟨a,b⟩ hab ⟨a',c⟩ hac (h : a = a')
    subst a'
    exact Prod.ext rfl (endpoint_of_bisector ((mem_filter.mp hab).2.trans (mem_filter.mp hac).2.symm))

lemma ordered_count (P : Finset ℝ²) :
    ((P ×ˢ (P ×ˢ P)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
      t.2.1 ≠ t.2.2 ∧ dist t.1 t.2.1 = dist t.1 t.2.2)).card =
      ∑ q ∈ P.offDiag, (P.filter fun x => x ∈ perpBisector q.1 q.2).card := by
  let T := (P ×ˢ (P ×ˢ P)).filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧
      t.2.1 ≠ t.2.2 ∧ dist t.1 t.2.1 = dist t.1 t.2.2)
  change T.card = _
  have maps : Set.MapsTo (Prod.snd : ℝ² × (ℝ² × ℝ²) → ℝ² × ℝ²) (↑T) (↑P.offDiag) := by
    intro t ht
    obtain ⟨hm, hp⟩ := mem_filter.mp ht
    have hb := mem_product.mp (mem_product.mp hm).2
    exact mem_offDiag.mpr ⟨hb.1, hb.2, hp.2.2.1⟩
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl ?_
  rintro ⟨b,c⟩ hbc
  obtain ⟨hb,hc,hne⟩ := mem_offDiag.mp hbc
  apply card_bij (fun t _ => t.1)
  · rintro ⟨a,u⟩ h
    obtain ⟨ht, rfl : u = (b,c)⟩ := mem_filter.mp h
    obtain ⟨hm, hp⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨(mem_product.mp hm).1, mem_perpBisector_iff_dist_eq.mpr hp.2.2.2⟩
  · intro t ht u hu hf
    exact Prod.ext hf ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)
  · intro a ha
    obtain ⟨hap, he⟩ := mem_filter.mp ha
    have hab : a ≠ b := fun e => hne (left_mem_perpBisector.mp (e ▸ he))
    have hac : a ≠ c := fun e => hne (right_mem_perpBisector.mp (e ▸ he))
    refine ⟨(a,b,c), mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hap, mem_product.mpr ⟨hb,hc⟩⟩,
      hab, hac, hne, mem_perpBisector_iff_dist_eq.mp he⟩

lemma bisector_isLine {b c : ℝ²} (h : b ≠ c) : IsLine (perpBisector b c) := by
  rw [IsLine, direction_perpBisector]
  have hdim := (ℝ ∙ (c -ᵥ b)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton (vsub_ne_zero.mpr h.symm), finrank_euclideanSpace_fin] at hdim
  omega

/-- A rich-line bound controls bases of multiplicity at most k². The sparse
and dense estimates use the two caps k² and n in opposite ranges. -/
lemma capped_line_bound {g m n k A : ℕ} (hk : 0 < k)
    (hgk : g ≤ m * k ^ 2) (hgn : g ≤ m * n)
    (hst : m * k ^ 3 ≤ A * (n ^ 2 + n * k ^ 2)) :
    k * g ≤ 2 * A * n ^ 2 := by
  by_cases h : k ^ 2 ≤ n
  · have hsmall : n * k ^ 2 ≤ n ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left n h
    calc k * g ≤ k * (m * k ^ 2) := Nat.mul_le_mul_left _ hgk
         _ = m * k ^ 3 := by ring
         _ ≤ A * (n ^ 2 + n * k ^ 2) := hst
         _ ≤ A * (n ^ 2 + n ^ 2) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hsmall _)
         _ = _ := by ring
  · have hlarge : n ^ 2 ≤ n * k ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul_left n (le_of_not_ge h)
    have hm : m * k ≤ 2 * A * n := by
      apply Nat.le_of_mul_le_mul_right (c := k ^ 2) _ (by positivity)
      calc (m * k) * k ^ 2 = m * k ^ 3 := by ring
           _ ≤ A * (n ^ 2 + n * k ^ 2) := hst
           _ ≤ A * (n * k ^ 2 + n * k ^ 2) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hlarge _)
           _ = _ := by ring
    calc k * g ≤ k * (m * n) := Nat.mul_le_mul_left _ hgn
         _ = (m * k) * n := by ring
         _ ≤ (2 * A * n) * n := Nat.mul_le_mul_right _ hm
         _ = _ := by ring

lemma card_le_image_mul_cap {α β : Type*} [DecidableEq β]
    (G : Finset α) (f : α → β) (cap : ℕ)
    (hc : ∀ l ∈ G.image f, (G.filter fun q => f q = l).card ≤ cap) :
    G.card ≤ (G.image f).card * cap := by
  calc G.card = ∑ l ∈ G.image f, (G.filter fun q => f q = l).card := card_eq_sum_card_image f G
       _ ≤ ∑ _l ∈ G.image f, cap := sum_le_sum hc
       _ = _ := by simp

/-- A weak tail bound for the occupancy of a uniformly counted ordered base. -/
lemma threshold_bound (P : Finset ℝ²) (k A : ℕ) (hn : 1 ≤ P.card)
    (δ B : ℝ) (hδ : 0 < δ) (hBpos : 0 < B)
    (hA : ∀ L : Finset (AffineSubspace ℝ ℝ²), 2 ≤ k →
      (∀ l ∈ L, IsLine l ∧ k ≤ (P.filter fun x => x ∈ l).card) →
      L.card * k ^ 3 ≤ A * (P.card ^ 2 + P.card * k ^ 2))
    (hB : 2 ≤ k → (P.card : ℝ) ^ δ < k → k ^ 2 < P.card →
      let axis := fun q : ℝ² × ℝ² => perpBisector q.1 q.2
      (k : ℝ) * ((P.offDiag.filter fun q =>
        k ≤ (P.filter fun x => x ∈ axis q).card ∧
        k ^ 2 < (P.offDiag.filter fun u => axis u = axis q).card).card : ℝ) ≤
          B * (P.card : ℝ) ^ (2 + δ)) :
    (k : ℝ) * ((P.offDiag.filter fun q => k ≤ (P.filter fun x =>
        x ∈ perpBisector q.1 q.2).card).card : ℝ) ≤
      (2 * A + B + 1) * (P.card : ℝ) ^ (2 + δ) := by
  let axis := fun q : ℝ² × ℝ² => perpBisector q.1 q.2
  let weight := fun l : AffineSubspace ℝ ℝ² => (P.offDiag.filter fun q => axis q = l).card
  let S := P.offDiag.filter fun q => k ≤ (P.filter fun x => x ∈ axis q).card
  change (k : ℝ) * S.card ≤ _
  have hn' : (1 : ℝ) ≤ P.card := by exact_mod_cast hn
  have hn2 : (P.card : ℝ) ^ (2 : ℕ) ≤ (P.card : ℝ) ^ (2 + δ) := by
    calc _ = (P.card : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
  have hs : S.card ≤ P.card ^ 2 := (card_filter_le _ _).trans (by
    rw [offDiag_card, pow_two]; exact Nat.sub_le _ _)
  have hs' : (S.card : ℝ) ≤ (P.card : ℝ) ^ (2 : ℕ) := by exact_mod_cast hs
  by_cases hscale : (P.card : ℝ) ^ δ < (k : ℝ)
  swap
  · calc (k : ℝ) * S.card ≤ (P.card : ℝ) ^ δ * (P.card : ℝ) ^ (2 : ℕ) :=
           mul_le_mul (le_of_not_gt hscale) hs' (by positivity) (by positivity)
         _ = (P.card : ℝ) ^ (2 + δ) := by
           rw [Real.rpow_add (by linarith : 0 < (P.card : ℝ)), Real.rpow_two, mul_comm]
         _ ≤ _ := le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) A])
  have hk2 : 2 ≤ k := by
    have hgt : (1 : ℝ) < k := (Real.one_le_rpow hn' hδ.le).trans_lt hscale
    exact_mod_cast hgt

  let G := S.filter fun q => weight (axis q) ≤ k ^ 2
  let D := S.filter fun q => ¬ weight (axis q) ≤ k ^ 2
  have part : G.card + D.card = S.card := card_filter_add_card_filter_not _
  let L := G.image axis
  have lines : ∀ l ∈ L, IsLine l ∧ k ≤ (P.filter fun x => x ∈ l).card := by
    intro l hl
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
    obtain ⟨hpair, hocc⟩ := mem_filter.mp (mem_filter.mp hq).1
    exact ⟨bisector_isLine (mem_offDiag.mp hpair).2.2, hocc⟩
  have fiber (l) : (G.filter fun q => axis q = l).card ≤ weight l := by
    apply card_le_card
    intro q hq
    obtain ⟨hg,he⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hg).1).1,he⟩
  have small : G.card ≤ L.card * k ^ 2 := by
    apply card_le_image_mul_cap
    intro l hl
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hl
    exact (fiber _).trans (mem_filter.mp hq).2
  have cap : G.card ≤ L.card * P.card :=
    card_le_image_mul_cap G axis _ fun l _ => (fiber l).trans (bases_on_axis_le P l)
  have hg : k * G.card ≤ 2 * A * P.card ^ 2 :=
    capped_line_bound (by omega) small cap (hA L hk2 lines)
  have hd : (k : ℝ) * D.card ≤ B * (P.card : ℝ) ^ (2 + δ) := by
    by_cases hkn : k ^ 2 < P.card
    · simpa only [D,S,weight,axis,filter_filter,not_le] using hB hk2 hscale hkn
    · have hempty : D = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro q hq
        exact (mem_filter.mp hq).2 ((bases_on_axis_le P (axis q)).trans (by omega))
      rw [hempty, card_empty, Nat.cast_zero, mul_zero]
      positivity
  have hg' : (k : ℝ) * G.card ≤ (2 * A : ℝ) * (P.card : ℝ) ^ (2 : ℕ) := by exact_mod_cast hg
  rw [← part, Nat.cast_add, mul_add]
  linarith [mul_le_mul_of_nonneg_left hn2 (by positivity : 0 ≤ (2 * A : ℝ)),
    Real.rpow_nonneg (by positivity : 0 ≤ (P.card : ℝ)) (2 + δ)]

/-- Counting every positive threshold up to a base's occupancy recovers the sum exactly. -/
lemma sum_thresholds {α : Type*} (S : Finset α) (v : α → ℕ) (n : ℕ)
    (hv : ∀ a ∈ S, v a ≤ n) :
    ∑ a ∈ S, v a = ∑ k ∈ Icc 1 n, (S.filter fun a => k ≤ v a).card := by
  calc ∑ a ∈ S, v a = ∑ a ∈ S, ∑ k ∈ Icc 1 n, if k ≤ v a then 1 else 0 := by
         refine sum_congr rfl fun a ha => ?_
         rw [sum_boole]
         have he : (Icc 1 n).filter (fun k => k ≤ v a) = Icc 1 (v a) := by
           ext k
           simp only [mem_filter,mem_Icc]
           exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.trans (hv a ha)⟩,h.2⟩⟩
         simp [he, Nat.card_Icc]
       _ = _ := by rw [sum_comm]; simp only [card_filter]

lemma harmonic_cost (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 < δ) :
    (harmonic n : ℝ) ≤ (1 + 1 / δ) * (n : ℝ) ^ δ := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow := Real.one_le_rpow h1 hδ.le
  have hlog := Real.log_le_rpow_div (Nat.cast_nonneg n) hδ
  have h := harmonic_le_one_add_log n
  calc (harmonic n : ℝ) ≤ 1 + Real.log n := h
       _ ≤ (n : ℝ) ^ δ + (n : ℝ) ^ δ / δ := add_le_add hpow hlog
       _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos1087_erdos_1087_R2_H2_R2.H2 := by
  intro hlines htail ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨A, hA, lines⟩ := hlines
  obtain ⟨B, hB, tail⟩ := htail δ hδ
  let D : ℝ := 2 * A + B + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D * (1 + 1 / δ), by positivity, ?_⟩
  intro P
  by_cases hn : P.card = 0
  · have he := card_eq_zero.mp hn
    subst P
    simp [Real.zero_rpow (by linarith : (2 + ε) ≠ 0)]
  have hn1 : 1 ≤ P.card := by omega
  have hnpos : 0 < (P.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let v := fun q : ℝ² × ℝ² => (P.filter fun x => x ∈ perpBisector q.1 q.2).card
  have hv : ∀ q ∈ P.offDiag, v q ≤ P.card := fun q _ => card_filter_le _ _
  rw [ordered_count, sum_thresholds P.offDiag v P.card hv, Nat.cast_sum]
  have hd : 0 ≤ D * (P.card : ℝ) ^ (2 + δ) := by positivity
  calc ∑ k ∈ Icc 1 P.card, ((P.offDiag.filter fun q => k ≤ v q).card : ℝ)
      ≤ ∑ k ∈ Icc 1 P.card, D * (P.card : ℝ) ^ (2 + δ) * (k : ℝ)⁻¹ := by
          apply sum_le_sum
          intro k hk
          have hk1 := (mem_Icc.mp hk).1
          have h := threshold_bound P k A hn1 δ B hδ hB
            (fun L => lines P L k) (tail P k)
          rw [← div_eq_mul_inv]
          exact (le_div_iff₀ (by exact_mod_cast (show 0 < k by omega))).mpr
            (by simpa only [D, v, mul_comm (k : ℝ)] using h)
    _ = D * (P.card : ℝ) ^ (2 + δ) * (harmonic P.card : ℝ) := by
          rw [← mul_sum]
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ D * (P.card : ℝ) ^ (2 + δ) * ((1 + 1 / δ) * (P.card : ℝ) ^ δ) :=
          mul_le_mul_of_nonneg_left (harmonic_cost _ hn1 _ hδ) hd
    _ = D * (1 + 1 / δ) * (P.card : ℝ) ^ (2 + ε) := by
          have he : 2 + ε = (2 + δ) + δ := by dsimp [δ]; ring
          rw [he, Real.rpow_add hnpos (2 + δ) δ]
          ring

/-- Each exceptional base supports at least k ordered triples. This reverse
implication shows that the exceptional tail estimate is also necessary. -/
lemma exceptional_tail_of_target (ht : OMA.R_Erdos1087_erdos_1087_R2_H2_R2.H2) : H2 := by
  intro δ hδ
  obtain ⟨B,hB,bound⟩ := ht δ hδ
  refine ⟨B,hB,?_⟩
  intro P k _ _ _
  let axis := fun q : ℝ² × ℝ² => perpBisector q.1 q.2
  let v := fun q : ℝ² × ℝ² => (P.filter fun x => x ∈ axis q).card
  let S := P.offDiag.filter fun q => k ≤ v q ∧
    k ^ 2 < (P.offDiag.filter fun u => axis u = axis q).card
  change (k : ℝ) * S.card ≤ _
  have h : k * S.card ≤ ∑ q ∈ P.offDiag, v q := by
    calc k * S.card = ∑ _q ∈ S, k := by simp [Nat.mul_comm]
         _ ≤ ∑ q ∈ S, v q := sum_le_sum fun q hq => (mem_filter.mp hq).2.1
         _ ≤ ∑ q ∈ P.offDiag, v q := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
  have target := bound P
  rw [ordered_count] at target
  exact (show (k : ℝ) * S.card ≤ (∑ q ∈ P.offDiag, v q : ℕ) by exact_mod_cast h).trans target

end OMA.R_Erdos1087_erdos_1087_R2_H2_R2_H2_R1
