import OMAReductions.R_Erdos103_erdos_103_variants_two_le_R1_H2_R2
import Mathlib

open Finset Filter Metric Erdos103 EuclideanGeometry
open scoped Classical ENNReal EuclideanGeometry
namespace OMAProof.Erdos103DiameterPacking

/- The self-contained square-grid comparison below is reproduced from the existing accepted
   proof of Erdos103.erdos_103.R2.H1. We do not need that proof's separate attainment argument.
   Source: https://github.com/lefttosolve2/open-math-agents/blob/7cc2f3060c22127b4924ced31fdf5188d9afd0c7/proofs/Erdos103.erdos_103.R2.H1.lean#L35-L163
-/
/-- The lattice point `(p.1, p.2)` of the plane. -/
def gpt (p : ℕ × ℕ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]

@[simp] theorem gpt_zero (p : ℕ × ℕ) : gpt p 0 = (p.1 : ℝ) := by simp [gpt]

@[simp] theorem gpt_one (p : ℕ × ℕ) : gpt p 1 = (p.2 : ℝ) := by simp [gpt]

theorem gpt_injective : Function.Injective gpt := by
  intro p q h
  have h0 : (p.1 : ℝ) = (q.1 : ℝ) := by rw [← gpt_zero p, ← gpt_zero q, h]
  have h1 : (p.2 : ℝ) = (q.2 : ℝ) := by rw [← gpt_one p, ← gpt_one q, h]
  exact Prod.ext (by exact_mod_cast h0) (by exact_mod_cast h1)

/-- Squared distance between two lattice points, in coordinates. -/
theorem gpt_dist_sq (p q : ℕ × ℕ) :
    dist (gpt p) (gpt q) ^ 2
      = ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [gpt, Real.dist_eq]

/-- For distinct naturals, the squared difference of the real casts is at least one. -/
theorem one_le_sq_sub_cast {a b : ℕ} (h : a ≠ b) : 1 ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have h1 : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have h2 : a + 1 ≤ b := hlt
      have h3 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h2
      linarith
    have h4 : ((a : ℝ) - (b : ℝ)) = -((b : ℝ) - (a : ℝ)) := by ring
    rw [h4, neg_sq]
    nlinarith
  · have h1 : (1 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
      have h2 : b + 1 ≤ a := hlt
      have h3 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast h2
      linarith
    nlinarith

/-- Distinct lattice points are at distance at least one. -/
theorem gpt_dist_ge_one {p q : ℕ × ℕ} (h : p ≠ q) : 1 ≤ dist (gpt p) (gpt q) := by
  have hsq : 1 ≤ dist (gpt p) (gpt q) ^ 2 := by
    rw [gpt_dist_sq]
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := by
        intro h2
        exact h (Prod.ext h1 h2)
      have h3 := one_le_sq_sub_cast h2
      nlinarith [sq_nonneg ((p.1 : ℝ) - (q.1 : ℝ))]
    · have h3 := one_le_sq_sub_cast h1
      nlinarith [sq_nonneg ((p.2 : ℝ) - (q.2 : ℝ))]
  have hnn : (0 : ℝ) ≤ dist (gpt p) (gpt q) := dist_nonneg
  nlinarith

/-- **The grid.** For `n ≥ 1` there are `n` one-separated planar points of diameter `≤ √(2n)`. -/
theorem grid_separated {n : ℕ} (hn : 1 ≤ n) :
    ∃ S : Finset ℝ², S ∈ separatedSets n ∧ Metric.diam (S : Set ℝ²) ≤ Real.sqrt (2 * n) := by
  classical
  set a : ℕ := n.sqrt + 1 with ha_def
  have ha1 : 1 ≤ a := by omega
  have hsq : (a - 1) ^ 2 ≤ n := by
    have h1 : a - 1 = n.sqrt := by omega
    rw [h1]
    exact Nat.sqrt_le' n
  have hle : n ≤ a ^ 2 := by
    have h1 : n < (n.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' n
    rw [ha_def]
    exact le_of_lt h1
  let G : Finset ℝ² := ((Finset.range a) ×ˢ (Finset.range a)).image gpt
  have hGcard : G.card = a ^ 2 := by
    rw [Finset.card_image_of_injective _ gpt_injective, Finset.card_product, Finset.card_range,
      pow_two]
  have hle' : n ≤ G.card := by rw [hGcard]; exact hle
  obtain ⟨S, hSG, hScard⟩ := Finset.exists_subset_card_eq (s := G) hle'
  refine ⟨S, ⟨hScard, ?_⟩, ?_⟩
  · rintro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hSG hx)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hSG hy)
    have hge : (1 : ℝ) ≤ dist (gpt p) (gpt q) :=
      gpt_dist_ge_one (fun hpq => hxy (by rw [hpq]))
    change (1 : ℝ≥0∞) ≤ edist (gpt p) (gpt q)
    rw [edist_dist, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
    exact hge
  · apply Metric.diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hSG hx)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (hSG hy)
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    have hp1' : p.1 < a := Finset.mem_range.mp hp1
    have hp2' : p.2 < a := Finset.mem_range.mp hp2
    have hq1' : q.1 < a := Finset.mem_range.mp hq1
    have hq2' : q.2 < a := Finset.mem_range.mp hq2
    have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub ha1]
      norm_num
    have hcoord : ∀ m : ℕ, m < a → (m : ℝ) ≤ (a : ℝ) - 1 := by
      intro m hm
      have h2 : m ≤ a - 1 := by omega
      rw [← hcast]
      exact_mod_cast h2
    have hp1c : (p.1 : ℝ) ≤ (a : ℝ) - 1 := hcoord p.1 hp1'
    have hp2c : (p.2 : ℝ) ≤ (a : ℝ) - 1 := hcoord p.2 hp2'
    have hq1c : (q.1 : ℝ) ≤ (a : ℝ) - 1 := hcoord q.1 hq1'
    have hq2c : (q.2 : ℝ) ≤ (a : ℝ) - 1 := hcoord q.2 hq2'
    have hb1 : ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 ≤ ((a : ℝ) - 1) ^ 2 := by
      have h1 : |(p.1 : ℝ) - (q.1 : ℝ)| ≤ (a : ℝ) - 1 := by
        rw [abs_le]
        constructor
        · linarith [hp1c, hq1c, (show (0 : ℝ) ≤ (q.1 : ℝ) by positivity)]
        · linarith [hp1c, hq1c, (show (0 : ℝ) ≤ (p.1 : ℝ) by positivity)]
      calc ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 = |(p.1 : ℝ) - (q.1 : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ ((a : ℝ) - 1) ^ 2 := by
            nlinarith [abs_nonneg ((p.1 : ℝ) - (q.1 : ℝ)), h1]
    have hb2 : ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 ≤ ((a : ℝ) - 1) ^ 2 := by
      have h1 : |(p.2 : ℝ) - (q.2 : ℝ)| ≤ (a : ℝ) - 1 := by
        rw [abs_le]
        constructor
        · linarith [hp2c, hq2c, (show (0 : ℝ) ≤ (q.2 : ℝ) by positivity)]
        · linarith [hp2c, hq2c, (show (0 : ℝ) ≤ (p.2 : ℝ) by positivity)]
      calc ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 = |(p.2 : ℝ) - (q.2 : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ ((a : ℝ) - 1) ^ 2 := by
            nlinarith [abs_nonneg ((p.2 : ℝ) - (q.2 : ℝ)), h1]
    have hsqR : ((a : ℝ) - 1) ^ 2 ≤ (n : ℝ) := by
      rw [← hcast]
      exact_mod_cast hsq
    have hd2 : dist (gpt p) (gpt q) ^ 2 ≤ 2 * (n : ℝ) := by
      rw [gpt_dist_sq]
      nlinarith [hb1, hb2, hsqR]
    calc dist (gpt p) (gpt q) = Real.sqrt (dist (gpt p) (gpt q) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ Real.sqrt (2 * (n : ℝ)) := Real.sqrt_le_sqrt hd2

theorem spaced_interval {α : Type*} (S : Finset α) (z : α → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hz : ∀ a ∈ S, 0 ≤ z a ∧ z a ≤ M)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 1 ≤ |z a - z b|) :
    (S.card : ℝ) ≤ M + 1 := by
  classical
  let f (a : α) := ⌊z a⌋₊
  have inj : Set.InjOn f (↑S : Set α) := by
    intro a ha b hb heq
    by_contra hab
    obtain ⟨hza, _⟩ := hz a ha
    obtain ⟨hzb, _⟩ := hz b hb
    have la : (f a : ℝ) ≤ z a := Nat.floor_le hza
    have lb : (f a : ℝ) ≤ z b := heq ▸ Nat.floor_le hzb
    have ua : z a < (f a : ℝ) + 1 := Nat.lt_floor_add_one (z a)
    have ub : z b < (f a : ℝ) + 1 := heq ▸ Nat.lt_floor_add_one (z b)
    have hzab := hsep a ha b hb hab
    rw [abs_sub_comm] at hzab
    have hlt : |z b - z a| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge hzab) hlt
  have sub : S.image f ⊆ range (⌊M⌋₊ + 1) := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hz a ha).2))
  have hcard : S.card ≤ ⌊M⌋₊ + 1 := by
    calc
      S.card = (S.image f).card := (card_image_of_injOn inj).symm
      _ ≤ (range (⌊M⌋₊+1)).card := card_le_card sub
      _ = _ := card_range _
  calc
    (S.card : ℝ) ≤ (⌊M⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    _ ≤ M + 1 := by linarith [Nat.floor_le hM]

theorem separated_antichain {α : Type*} (S : Finset α) (X Y : α → ℝ)
    (xl xu yl yu : ℝ) (hx : xl ≤ xu) (hy : yl ≤ yu)
    (hr : ∀ p ∈ S, xl ≤ X p ∧ X p ≤ xu ∧ yl ≤ Y p ∧ Y p ≤ yu)
    (ha : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ (X p ≤ X q ∧ Y p ≤ Y q))
    (hs : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ |X p - X q| + |Y p - Y q|) :
    (S.card : ℝ) ≤ (xu-xl)+(yu-yl)+1 := by
  let z (p : α) := X p - Y p - xl + yu
  apply spaced_interval S z ((xu-xl)+(yu-yl)) (by linarith)
  · intro p hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hr p hp
    dsimp [z]
    constructor <;> linarith
  · intro p hp q hq hne
    obtain h := hs p hp q hq hne
    by_cases hX : X p ≤ X q
    · have hY : Y q < Y p := lt_of_not_ge (fun hh => ha p hp q hq hne ⟨hX,hh⟩)
      rw [abs_of_nonpos (sub_nonpos.mpr hX), abs_of_nonneg (sub_nonneg.mpr hY.le)] at h
      rw [abs_of_nonpos (show z p - z q ≤ 0 by dsimp [z]; linarith)]
      dsimp [z]
      linarith
    · have hX' := lt_of_not_ge hX
      have hY : Y p < Y q := lt_of_not_ge (fun hh => ha q hq p hp hne.symm ⟨hX'.le,hh⟩)
      rw [abs_of_nonneg (sub_nonneg.mpr hX'.le), abs_of_nonpos (sub_nonpos.mpr hY.le)] at h
      rw [abs_of_nonneg (show z p - z q ≥ 0 by dsimp [z]; linarith)]
      dsimp [z]
      linarith


theorem positive_quadrant {α : Type*} (A S : Finset α) (hs : S ⊆ A)
    (X Y U V : α → ℝ) (r t : α) (hr : r ∈ A) (ht : t ∈ A)
    (hrx : ∀ p ∈ A, X p ≤ X r) (hty : ∀ p ∈ A, Y p ≤ Y t)
    (hUV : ∀ p ∈ S, 0 ≤ U p ∧ 0 ≤ V p)
    (hill : ∀ p ∈ S, ∀ q ∈ A, p ≠ q → 0 < U p * (X p - X q) + V p * (Y p - Y q))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ |X p - X q| + |Y p - Y q|) :
    (S.card : ℝ) ≤ (X r - X t) + (Y t - Y r) + 1 := by
  have contra (p : α) (hp : p ∈ S) (q : α) (hq : q ∈ A) (hne : p ≠ q)
      (hx : X p ≤ X q) (hy : Y p ≤ Y q) : False := by
    obtain ⟨hu,hv⟩ := hUV p hp
    have hu' := mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr hx)
    have hv' := mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr hy)
    have hw := hill p hp q hq hne
    linarith
  apply separated_antichain S X Y (X t) (X r) (Y r) (Y t) (hrx t ht) (hty r hr)
  · intro p hp
    have hpa := hs hp
    have hx : X t ≤ X p := by
      by_contra! h
      exact contra p hp t ht (fun hpt => (lt_irrefl _ (hpt ▸ h))) h.le (hty _ hpa)
    have hy : Y r ≤ Y p := by
      by_contra! h
      exact contra p hp r hr (fun hpr => (lt_irrefl _ (hpr ▸ h))) (hrx _ hpa) h.le
    exact ⟨hx,hrx _ hpa,hy,hty _ hpa⟩
  · intro p hp q hq hne h
    exact contra p hp q (hs hq) hne h.1 h.2
  · exact fun p hp q hq hne => hsep p (hs hp) q (hs hq) hne


theorem four_quadrants {α : Type*} (A S : Finset α) (hSA : S ⊆ A)
    (X Y U V : α → ℝ) (r l t b : α) (hr : r ∈ A) (hl : l ∈ A) (ht : t ∈ A) (hb : b ∈ A)
    (hrx : ∀ p ∈ A, X p ≤ X r) (hlx : ∀ p ∈ A, X l ≤ X p)
    (hty : ∀ p ∈ A, Y p ≤ Y t) (hby : ∀ p ∈ A, Y b ≤ Y p)
    (hill : ∀ p ∈ S, ∀ q ∈ A, p ≠ q → 0 < U p * (X p - X q) + V p * (Y p - Y q))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ |X p - X q| + |Y p - Y q|) :
    (S.card : ℝ) ≤ 2*(X r-X l)+2*(Y t-Y b)+4 := by
  let ne := S.filter fun p => 0 ≤ U p ∧ 0 ≤ V p
  let nw := S.filter fun p => U p ≤ 0 ∧ 0 ≤ V p
  let se := S.filter fun p => 0 ≤ U p ∧ V p ≤ 0
  let sw := S.filter fun p => U p ≤ 0 ∧ V p ≤ 0
  have sne : ne ⊆ S := filter_subset _ _
  have snw : nw ⊆ S := filter_subset _ _
  have sse : se ⊆ S := filter_subset _ _
  have ssw : sw ⊆ S := filter_subset _ _
  have ineqNE : (ne.card : ℝ) ≤ (X r-X t)+(Y t-Y r)+1 :=
    positive_quadrant A ne (sne.trans hSA) X Y U V r t hr ht hrx hty
      (fun p hp => (mem_filter.mp hp).2) (fun p hp => hill p (sne hp)) hsep
  have ineqNW : (nw.card : ℝ) ≤ (-X l - -X t)+(Y t-Y l)+1 := by
    refine positive_quadrant A nw (snw.trans hSA) (fun p => - X p) Y (fun p => - U p) V
      l t hl ht (fun p hp => neg_le_neg (hlx p hp)) hty ?_ ?_ ?_
    · intro p hp
      obtain ⟨hu,hv⟩ := (mem_filter.mp hp).2
      exact ⟨neg_nonneg.mpr hu,hv⟩
    · intro p hp q hq hne
      convert hill p (snw hp) q hq hne using 1 <;> ring
    · intro p hp q hq hne
      rw [show - X p - -X q = -(X p-X q) by ring, abs_neg]
      exact hsep p hp q hq hne
  have ineqSE : (se.card : ℝ) ≤ (X r-X b)+(-Y b - -Y r)+1 := by
    refine positive_quadrant A se (sse.trans hSA) X (fun p => - Y p) U (fun p => - V p)
      r b hr hb hrx (fun p hp => neg_le_neg (hby p hp)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hu,hv⟩ := (mem_filter.mp hp).2
      exact ⟨hu,neg_nonneg.mpr hv⟩
    · intro p hp q hq hne
      convert hill p (sse hp) q hq hne using 1 <;> ring
    · intro p hp q hq hne
      rw [show - Y p - -Y q = -(Y p-Y q) by ring, abs_neg]
      exact hsep p hp q hq hne
  have ineqSW : (sw.card : ℝ) ≤ (-X l - -X b)+(-Y b - -Y l)+1 := by
    refine positive_quadrant A sw (ssw.trans hSA) (fun p => - X p) (fun p => - Y p)
      (fun p => - U p) (fun p => - V p) l b hl hb
      (fun p hp => neg_le_neg (hlx p hp)) (fun p hp => neg_le_neg (hby p hp)) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hu,hv⟩ := (mem_filter.mp hp).2
      exact ⟨neg_nonneg.mpr hu,neg_nonneg.mpr hv⟩
    · intro p hp q hq hne
      convert hill p (ssw hp) q hq hne using 1 <;> ring
    · intro p hp q hq hne
      rw [show - X p - -X q = -(X p-X q) by ring, show - Y p - -Y q = -(Y p-Y q) by ring,
        abs_neg, abs_neg]
      exact hsep p hp q hq hne
  classical
  have huu : S ⊆ (ne ∪ nw) ∪ (se ∪ sw) := by
    intro p hp
    rcases le_total 0 (U p) with hu | hu <;> rcases le_total 0 (V p) with hv | hv
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,hu,hv⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hp,hu,hv⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,hu,hv⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hp,hu,hv⟩))
  have hsle : S.card ≤ ne.card + nw.card + se.card + sw.card := by
    have hl := card_le_card huu
    have h₁ := card_union_le ne nw
    have h₂ := card_union_le se sw
    have h₃ := card_union_le (ne ∪ nw) (se ∪ sw)
    omega
  have hsle' : (S.card : ℝ) ≤ (ne.card : ℝ) + nw.card + se.card + sw.card := by
    exact_mod_cast hsle
  linarith

open scoped EuclideanGeometry

theorem sqdist_coords (p q : (EuclideanSpace ℝ (Fin 2))) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq]

theorem dist_coord_l1 (p q : (EuclideanSpace ℝ (Fin 2))) : dist p q ≤ |p 0-q 0| + |p 1-q 1| := by
  have hxy := sqdist_coords p q
  have he : |p 0-q 0|^2 + |p 1-q 1|^2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by simp
  have hnon := add_nonneg (abs_nonneg (p 0-q 0)) (abs_nonneg (p 1-q 1))
  have hprod := mul_nonneg (abs_nonneg (p 0-q 0)) (abs_nonneg (p 1-q 1))
  apply nonneg_le_nonneg_of_sq_le_sq hnon
  nlinarith only [hxy,he,hprod]

theorem diameter_exposes {A : Finset (EuclideanSpace ℝ (Fin 2))} {p q z : (EuclideanSpace ℝ (Fin 2))} (hq : q ∈ A) (hz : z ∈ A) (hpz : p ≠ z)
    (hd : dist p q = Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    0 < (p 0-q 0) * (p 0-z 0) + (p 1-q 1) * (p 1-z 1) := by
  have hbound : dist z q ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin 2))) :=
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hz hq
  have hpow : dist z q ^ 2 ≤ dist p q ^ 2 := pow_le_pow_left₀ dist_nonneg (hbound.trans_eq hd.symm) 2
  have hpos : 0 < dist p z ^ 2 := sq_pos_of_pos (dist_pos.mpr hpz)
  have heq : 2*((p 0-q 0) * (p 0-z 0) + (p 1-q 1) * (p 1-z 1))
      = dist p q ^ 2 + dist p z ^ 2 - dist z q ^ 2 := by
    rw [sqdist_coords p q, sqdist_coords p z, sqdist_coords z q]
    ring
  linarith


abbrev Point := EuclideanSpace ℝ (Fin 2)

theorem endpoints_le_four_diameter (A : Finset Point) (hne : A.Nonempty)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) :
    ((A.filter fun x => ∃ y ∈ A, dist x y = Metric.diam (A : Set Point)).card : ℝ)
      ≤ 4 * (Metric.diam (A : Set Point) + 1) := by
  classical
  let D := Metric.diam (A : Set Point)
  let E := A.filter fun x => ∃ y ∈ A, dist x y = D
  let q : Point → Point := fun p => if h : p ∈ E then Classical.choose ((mem_filter.mp h).2) else p
  have qok (p : Point) (hp : p ∈ E) : q p ∈ A ∧ dist p (q p) = D := by
    simpa [q, hp] using Classical.choose_spec ((mem_filter.mp hp).2)
  obtain ⟨r, hr, hrx⟩ := A.exists_max_image (fun x : Point => x 0) hne
  obtain ⟨l, hl, hlx⟩ := A.exists_min_image (fun x : Point => x 0) hne
  obtain ⟨t, ht, hty⟩ := A.exists_max_image (fun x : Point => x 1) hne
  obtain ⟨b, hb, hby⟩ := A.exists_min_image (fun x : Point => x 1) hne
  have hb₀ : (E.card : ℝ) ≤ 2*(r 0-l 0)+2*(t 1-b 1)+4 := by
    refine four_quadrants A E (filter_subset _ _) (· 0) (· 1)
      (fun p => p 0 - q p 0) (fun p => p 1 - q p 1)
      r l t b hr hl ht hb hrx hlx hty hby ?_ ?_
    · intro p hp z hz hpz
      exact diameter_exposes (qok p hp).1 hz hpz (qok p hp).2
    · intro p hp z hz hpz
      exact (hsep p hp z hz hpz).trans (dist_coord_l1 p z)
  have hc₀ : r 0 - l 0 ≤ dist r l := by
    apply nonneg_le_nonneg_of_sq_le_sq dist_nonneg
    nlinarith only [sqdist_coords r l, sq_nonneg (r 1-l 1)]
  have hc₁ : t 1 - b 1 ≤ dist t b := by
    apply nonneg_le_nonneg_of_sq_le_sq dist_nonneg
    nlinarith only [sqdist_coords t b, sq_nonneg (t 0-b 0)]
  have hd₀ : dist r l ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hr hl
  have hd₁ : dist t b ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded ht hb
  change (E.card : ℝ) ≤ 4 * (D + 1)
  linarith

end OMAProof.Erdos103DiameterPacking

open OMAProof.Erdos103DiameterPacking

theorem OMA.solution : OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R2.H1 := by
  classical
  unfold OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R2.H1
  filter_upwards [eventually_ge_atTop (8 : ℕ)] with n hn A hmin
  have hcard : A.card = n := hmin.1.1
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  let D := Metric.diam (A : Set ℝ²)
  let E := A.filter fun x => ∃ y ∈ A, dist x y = D
  obtain ⟨B,hB,hBD⟩ := grid_separated (show 1 ≤ n by omega)
  have hDB : D ≤ Metric.diam (B : Set ℝ²) := hmin.2 hB
  have hD : D ≤ Real.sqrt (2*(n:ℝ)) := hDB.trans hBD
  have hnR : (8:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) ≤ n := by positivity
  have hDsq : D^2 ≤ 2*(n:ℝ) := by
    have hh := pow_le_pow_left₀ (show 0 ≤ D from Metric.diam_nonneg) hD 2
    rwa [Real.sq_sqrt (by positivity)] at hh
  have hDhalf : D ≤ (n:ℝ)/2 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    have hh : 0 ≤ ((n : ℝ) - 8) * (n : ℝ) := mul_nonneg (sub_nonneg.mpr hnR) hnpos
    nlinarith only [hDsq,hh]
  have hb : (E.card:ℝ) ≤ 4 * (D+1) :=
    endpoints_le_four_diameter A hne (fun p hp q hq hne' =>
      OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R2.sep_dist hmin.1 hp hq hne')
  have hbsq := pow_le_pow_left₀ (Nat.cast_nonneg E.card : (0 : ℝ) ≤ E.card) hb 2
  have hf : (E.card:ℝ)^2 ≤ 64*(n:ℝ) := by nlinarith only [hbsq,hDsq,hDhalf,hnR]
  change E.card ^ 2 ≤ 64 * n
  exact_mod_cast hf
