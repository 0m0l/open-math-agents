import OMAReductions.R_Erdos107_erdos_107_R1

/-!
Toth and Valtr (1998) projective leftmost-origin radial duality reduction for Erdos Problem 107.

Given points in general position with a leftmost point p0 in non-vertical coordinates, the map
phi(p) = ((y p - y p0) / (x p - x p0), -1 / (x p - x p0))
sends the remaining points to an x-injective planar configuration whose triple orientations
match negative projective determinants and whose convex-hull relations pull back to convex
independence in the plane.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R2

open Finset EuclideanGeometry
open scoped Classical EuclideanGeometry

def H1 : Prop :=
  ∀ r s : ℕ, ∀ Q : Finset (ℝ × ℝ),
    Q.card = (r + s).choose r + 1 →
    Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) →
    (∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0) →
    (∃ C ⊆ Q, C.card = r + 2 ∧ ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a.1 < b.1 → b.1 < c.1 →
      0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)) ∨
    (∃ D ⊆ Q, D.card = s + 2 ∧ ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0)

def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ Q : Finset (ℝ × ℝ),
    Q.card = 2 ^ (n - 2) →
    Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) →
    (∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0) →
    (¬ ∃ D ⊆ Q, D.card = n - 1 ∧ ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0) →
    ∃ Y ⊆ Q, Y.card = n ∧ ∀ b ∈ Y,
      ¬ ((∃ p ∈ Y, ∃ q ∈ Y, p.1 < b.1 ∧ b.1 < q.1 ∧
            (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
         (∃ a ∈ Y, ∃ c ∈ Y, a.1 < b.1 ∧ b.1 < c.1 ∧
            0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)))

section

private lemma finite_image_pullback {α β : Type*} [DecidableEq β] (L : α → β) (X : Finset α)
    (Z : Finset β) (hZ : Z ⊆ X.image L) (hL : Set.InjOn L (X : Set α)) :
    ∃ Y ⊆ X, Y.image L = Z ∧ Y.card = Z.card := by
  classical
  let Y := X.filter fun y => L y ∈ Z
  have hYX : Y ⊆ X := Finset.filter_subset _ _
  have hYZ : Y.image L = Z := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hy).2
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hZ hz)
      exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hz⟩, rfl⟩
  refine ⟨Y, hYX, hYZ, ?_⟩
  rw [← hYZ, Finset.card_image_of_injOn (hL.mono hYX)]

private lemma planar_coordinates (X : Finset ℝ²) :
    ∃ x y : ℝ² →ₗ[ℝ] ℝ, Set.InjOn x (X : Set ℝ²) ∧
      ∀ p q, x p = x q → y p = y q → p = q := by
  classical
  let bad := (X ×ˢ X).image fun uv : ℝ² × ℝ² =>
    (uv.2 0 - uv.1 0) / (uv.1 1 - uv.2 1)
  obtain ⟨t, ht⟩ := bad.exists_notMem
  let x : ℝ² →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + t • EuclideanSpace.projₗ 1
  let y : ℝ² →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1
  have hjoint (p q : ℝ²) (hx : x p = x q) (hy : y p = y q) : p = q := by
    change p 0 + t * p 1 = q 0 + t * q 1 at hx
    change p 1 = q 1 at hy
    apply PiLp.ext
    intro i
    fin_cases i
    · change p 0 = q 0
      rw [hy] at hx
      exact add_right_cancel hx
    · exact hy
  refine ⟨x, y, ?_, hjoint⟩
  intro p hp q hq hx
  by_cases hy : y p = y q
  · exact hjoint p q hx hy
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    change p 0 + t * p 1 = q 0 + t * q 1 at hx
    change p 1 ≠ q 1 at hy
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    nlinarith only [hx]

private lemma collinear_of_det_zero (x y : ℝ² →ₗ[ℝ] ℝ)
    (hjoint : ∀ p q, x p = x q → y p = y q → p = q)
    {a b c : ℝ²} (hxc : x c ≠ x b)
    (hdet : (x b - x a) * (y c - y b) - (y b - y a) * (x c - x b) = 0) :
    Collinear ℝ ({a, b, c} : Set ℝ²) := by
  let r := (x b - x a) / (x c - x b)
  have hden : x c - x b ≠ 0 := sub_ne_zero.mpr hxc
  have hxb : x b - x a = r * (x c - x b) := by
    dsimp [r]
    rw [div_mul_cancel₀ _ hden]
  have hyb : y b - y a = r * (y c - y b) := by
    dsimp [r]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hden).2
    linarith only [hdet]
  have hdiff : b - a = r • (c - b) := by
    apply hjoint
    · simpa only [map_sub, map_smul, smul_eq_mul] using hxb
    · simpa only [map_sub, map_smul, smul_eq_mul] using hyb
  apply (collinear_iff_of_mem (show b ∈ ({a, b, c} : Set ℝ²) by simp)).mpr
  refine ⟨c - b, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨-r, ?_⟩
    change _ = (-r) • (c - b) + b
    rw [neg_smul, ← hdiff]
    abel
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

private lemma radial_fst_injOn (P : Finset ℝ²) (hPnt : EuclideanGeometry.NonTrilinear (P : Set ℝ²))
    (x y : ℝ² →ₗ[ℝ] ℝ) (hjoint : ∀ p q, x p = x q → y p = y q → p = q)
    (p₀ : ℝ²) (hp₀ : p₀ ∈ P) (hpos : ∀ p ∈ P.erase p₀, 0 < x p - x p₀) :
    Set.InjOn (fun p => (y p - y p₀) / (x p - x p₀)) ((P.erase p₀ : Finset ℝ²) : Set ℝ²) := by
  intro p hp q hq he
  by_cases hpq : p = q
  · exact hpq
  · exfalso
    have hpP : p ∈ P := Finset.mem_of_mem_erase hp
    have hqP : q ∈ P := Finset.mem_of_mem_erase hq
    have hp₀p : p₀ ≠ p := (Finset.mem_erase.mp hp).1.symm
    have hp₀q : p₀ ≠ q := (Finset.mem_erase.mp hq).1.symm
    have hxp : x p - x p₀ ≠ 0 := (hpos p hp).ne'
    have hxq : x q - x p₀ ≠ 0 := (hpos q hq).ne'
    have hcross : (y p - y p₀) * (x q - x p₀) = (y q - y p₀) * (x p - x p₀) := by
      have h := he
      rw [div_eq_div_iff hxp hxq] at h
      exact h
    have hdet : (x p - x p₀) * (y q - y p) - (y p - y p₀) * (x q - x p) = 0 := by
      linarith only [hcross]
    have hqpx : x q ≠ x p := by
      intro hxeq
      have hyq : y q - y p₀ = y p - y p₀ := by
        have h1 : (y p - y p₀) * (x p - x p₀) = (y q - y p₀) * (x p - x p₀) := by
          simpa only [hxeq] using hcross
        exact mul_right_cancel₀ hxp h1.symm
      have hy : y p = y q := by linarith only [hyq]
      exact hpq (hjoint p q hxeq.symm hy)
    exact hPnt hp₀ hpP hqP hp₀p hpq hp₀q
      (collinear_of_det_zero x y hjoint hqpx hdet)

private lemma radial_orient_identity (x y : ℝ² →ₗ[ℝ] ℝ) (p₀ a b c : ℝ²)
    (ha : x a - x p₀ ≠ 0) (hb : x b - x p₀ ≠ 0) (hc : x c - x p₀ ≠ 0) :
    let φ : ℝ² → ℝ × ℝ := fun p => ((y p - y p₀) / (x p - x p₀), -1 / (x p - x p₀))
    (x a - x p₀) * (x b - x p₀) * (x c - x p₀) *
      (((φ b).1 - (φ a).1) * ((φ c).2 - (φ b).2) - ((φ b).2 - (φ a).2) * ((φ c).1 - (φ b).1)) =
      - ((x b - x a) * (y c - y b) - (y b - y a) * (x c - x b)) := by
  dsimp only
  field_simp
  ring

private lemma radial_orient_ne (P : Finset ℝ²) (hPnt : EuclideanGeometry.NonTrilinear (P : Set ℝ²))
    (x y : ℝ² →ₗ[ℝ] ℝ) (hx : Set.InjOn x (P : Set ℝ²))
    (hjoint : ∀ p q, x p = x q → y p = y q → p = q)
    (p₀ : ℝ²) (hpos : ∀ p ∈ P.erase p₀, 0 < x p - x p₀) :
    let φ : ℝ² → ℝ × ℝ := fun p => ((y p - y p₀) / (x p - x p₀), -1 / (x p - x p₀))
    let Q := (P.erase p₀).image φ
    ∀ u ∈ Q, ∀ v ∈ Q, ∀ w ∈ Q, u.1 < v.1 → v.1 < w.1 →
      (v.1 - u.1) * (w.2 - v.2) - (v.2 - u.2) * (w.1 - v.1) ≠ 0 := by
  intro φ Q u hu v hv w hw huv hvw he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw
  have hab : a ≠ b := fun h => huv.ne (congrArg (fun p => (φ p).1) h)
  have hbc : b ≠ c := fun h => hvw.ne (congrArg (fun p => (φ p).1) h)
  have hac : a ≠ c := fun h => (huv.trans hvw).ne (congrArg (fun p => (φ p).1) h)
  have hxa : 0 < x a - x p₀ := hpos a ha
  have hxb : 0 < x b - x p₀ := hpos b hb
  have hxc : 0 < x c - x p₀ := hpos c hc
  have hid := radial_orient_identity x y p₀ a b c hxa.ne' hxb.ne' hxc.ne'
  dsimp only at hid
  rw [he, mul_zero] at hid
  have hdet : (x b - x a) * (y c - y b) - (y b - y a) * (x c - x b) = 0 := by
    linarith only [hid]
  have hxcb : x c ≠ x b := fun h => hbc.symm (hx (Finset.mem_of_mem_erase hc) (Finset.mem_of_mem_erase hb) h)
  exact hPnt (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) (Finset.mem_of_mem_erase hc)
    hab hbc hac (collinear_of_det_zero x y hjoint hxcb hdet)

private lemma weighted_double_sum_identity (Y : Finset (ℝ × ℝ))
    (hinj : Set.InjOn Prod.fst (Y : Set (ℝ × ℝ)))
    (u : ℝ × ℝ) (hu : u ∈ Y) (lam : ℝ × ℝ → ℝ)
    (h0 : ∀ v ∈ Y.erase u, 0 ≤ lam v)
    (h1 : ∑ v ∈ Y.erase u, lam v = 1)
    (hx : ∑ v ∈ Y.erase u, lam v * v.1 = u.1) :
    let F := Y.erase u
    let L := F.filter (fun v => v.1 < u.1)
    let R := F.filter (fun v => u.1 < v.1)
    let M := ∑ a ∈ L, lam a * (u.1 - a.1)
    0 < M ∧
      (∃ a₀ ∈ L, 0 < lam a₀) ∧
      (∃ c₀ ∈ R, 0 < lam c₀) ∧
      ∑ a ∈ L, ∑ c ∈ R,
        lam a * lam c * ((u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1)) =
        M * ((∑ v ∈ F, lam v * v.2) - u.2) := by
  intro F L R M
  have hdisj : Disjoint L R := by
    refine Finset.disjoint_filter.mpr fun v _ hv1 hv2 => ?_
    exact lt_asymm hv1 hv2
  have hunion : L ∪ R = F := by
    ext v
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have hne : v.1 ≠ u.1 := by
        intro hveq
        exact (Finset.mem_erase.mp hv).1 (hinj (Finset.mem_of_mem_erase hv) hu hveq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hv, hlt⟩
      · exact Or.inr ⟨hv, hgt⟩
  have hpart (g : ℝ × ℝ → ℝ) : ∑ v ∈ F, g v = (∑ a ∈ L, g a) + ∑ c ∈ R, g c := by
    rw [← hunion, Finset.sum_union hdisj]
  have hM_eq : ∑ c ∈ R, lam c * (c.1 - u.1) = M := by
    have hdiff : (∑ c ∈ R, lam c * (c.1 - u.1)) - M = 0 := by
      have h1' : ∑ v ∈ F, lam v * (v.1 - u.1) = 0 := by
        calc ∑ v ∈ F, lam v * (v.1 - u.1)
            = (∑ v ∈ F, lam v * v.1) - (∑ v ∈ F, lam v) * u.1 := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          _ = u.1 - 1 * u.1 := by rw [hx, h1]
          _ = 0 := by ring
      rw [hpart (fun v => lam v * (v.1 - u.1))] at h1'
      have hneg : ∑ a ∈ L, lam a * (a.1 - u.1) = - M := by
        dsimp [M]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      linarith only [h1', hneg]
    linarith only [hdiff]
  have hM_nonneg : 0 ≤ M := by
    refine Finset.sum_nonneg fun a ha => ?_
    have ha' := Finset.mem_filter.mp ha
    exact mul_nonneg (h0 a ha'.1) (sub_nonneg.mpr ha'.2.le)
  have hM_pos : 0 < M := by
    refine lt_of_le_of_ne hM_nonneg ?_
    intro hMz
    have hL_zero : ∀ a ∈ L, lam a = 0 := by
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun b hb =>
        mul_nonneg (h0 b (Finset.mem_filter.mp hb).1)
          (sub_nonneg.mpr (Finset.mem_filter.mp hb).2.le))).mp hMz.symm a ha
      rcases mul_eq_zero.mp hterm with hlam | hsub
      · exact hlam
      · exact False.elim ((sub_pos.mpr ha'.2).ne' hsub)
    have hR_zero : ∀ c ∈ R, lam c = 0 := by
      intro c hc
      have hc' := Finset.mem_filter.mp hc
      have hMz' : ∑ d ∈ R, lam d * (d.1 - u.1) = 0 := hM_eq.trans hMz.symm
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun d hd =>
        mul_nonneg (h0 d (Finset.mem_filter.mp hd).1)
          (sub_nonneg.mpr (Finset.mem_filter.mp hd).2.le))).mp hMz' c hc
      rcases mul_eq_zero.mp hterm with hlam | hsub
      · exact hlam
      · exact False.elim ((sub_pos.mpr hc'.2).ne' hsub)
    have hsum0 : ∑ v ∈ F, lam v = 0 := by
      rw [hpart lam, Finset.sum_eq_zero hL_zero, Finset.sum_eq_zero hR_zero, add_zero]
    linarith only [h1, hsum0]
  have ha0 : ∃ a₀ ∈ L, 0 < lam a₀ := by
    by_contra! hle
    have hMle : M ≤ 0 := Finset.sum_nonpos fun a ha =>
      mul_nonpos_of_nonpos_of_nonneg (hle a ha) (sub_nonneg.mpr (Finset.mem_filter.mp ha).2.le)
    exact (lt_irrefl (0 : ℝ)) (lt_of_lt_of_le hM_pos hMle)
  have hc0 : ∃ c₀ ∈ R, 0 < lam c₀ := by
    by_contra! hle
    have hMle : M ≤ 0 := by
      rw [← hM_eq]
      exact Finset.sum_nonpos fun c hc =>
        mul_nonpos_of_nonpos_of_nonneg (hle c hc) (sub_nonneg.mpr (Finset.mem_filter.mp hc).2.le)
    exact (lt_irrefl (0 : ℝ)) (lt_of_lt_of_le hM_pos hMle)
  refine ⟨hM_pos, ha0, hc0, ?_⟩
  have hN_eq : (∑ c ∈ R, lam c * (c.2 - u.2)) - (∑ a ∈ L, lam a * (u.2 - a.2)) =
      (∑ v ∈ F, lam v * v.2) - u.2 := by
    have h2 : (∑ v ∈ F, lam v * v.2) - u.2 = ∑ v ∈ F, lam v * (v.2 - u.2) := by
      calc (∑ v ∈ F, lam v * v.2) - u.2
          = (∑ v ∈ F, lam v * v.2) - (∑ v ∈ F, lam v) * u.2 := by rw [h1, one_mul]
        _ = ∑ v ∈ F, lam v * (v.2 - u.2) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [h2, hpart (fun v => lam v * (v.2 - u.2))]
    have hneg : ∑ a ∈ L, lam a * (a.2 - u.2) = - ∑ a ∈ L, lam a * (u.2 - a.2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    linarith only [hneg]
  calc ∑ a ∈ L, ∑ c ∈ R,
        lam a * lam c * ((u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1))
      = ∑ a ∈ L, ∑ c ∈ R,
          ((lam a * (u.1 - a.1)) * (lam c * (c.2 - u.2)) -
           (lam a * (u.2 - a.2)) * (lam c * (c.1 - u.1))) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    _ = M * (∑ c ∈ R, lam c * (c.2 - u.2)) -
        (∑ a ∈ L, lam a * (u.2 - a.2)) * (∑ c ∈ R, lam c * (c.1 - u.1)) := by
          dsimp [M]
          simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = M * ((∑ c ∈ R, lam c * (c.2 - u.2)) - (∑ a ∈ L, lam a * (u.2 - a.2))) := by
          rw [hM_eq]; ring
    _ = M * ((∑ v ∈ F, lam v * v.2) - u.2) := by rw [hN_eq]

private lemma no_opposite_chords_hull_impossible (Y : Finset (ℝ × ℝ))
    (hinj : Set.InjOn Prod.fst (Y : Set (ℝ × ℝ)))
    (hnz : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0)
    (hno : ∀ b ∈ Y,
      ¬ ((∃ p ∈ Y, ∃ q ∈ Y, p.1 < b.1 ∧ b.1 < q.1 ∧
            (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
         (∃ a ∈ Y, ∃ c ∈ Y, a.1 < b.1 ∧ b.1 < c.1 ∧
            0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1))))
    (u : ℝ × ℝ) (hu : u ∈ Y) (lam : ℝ × ℝ → ℝ)
    (h0 : ∀ v ∈ Y.erase u, 0 ≤ lam v)
    (h1 : ∑ v ∈ Y.erase u, lam v = 1)
    (hx : ∑ v ∈ Y.erase u, lam v * v.1 = u.1)
    (hy : ∑ v ∈ Y.erase u, lam v * v.2 = u.2) : False := by
  obtain ⟨_, ⟨a₀, ha₀, hla₀⟩, ⟨c₀, hc₀, hlc₀⟩, hsum⟩ :=
    weighted_double_sum_identity Y hinj u hu lam h0 h1 hx
  rw [hy, sub_self, mul_zero] at hsum
  let F := Y.erase u
  let L := F.filter (fun v => v.1 < u.1)
  let R := F.filter (fun v => u.1 < v.1)
  have hLmem : ∀ a ∈ L, a ∈ Y ∧ a.1 < u.1 := fun a ha =>
    ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2⟩
  have hRmem : ∀ c ∈ R, c ∈ Y ∧ u.1 < c.1 := fun c hc =>
    ⟨Finset.mem_of_mem_erase (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2⟩
  have hor := hno u hu
  rw [not_and_or] at hor
  rcases hor with hnocap | hnocup
  · have hpos_term : ∀ a ∈ L, ∀ c ∈ R,
        0 < (u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1) := by
      intro a ha c hc
      have haY := hLmem a ha
      have hcY := hRmem c hc
      refine lt_of_le_of_ne ?_ (hnz a haY.1 u hu c hcY.1 haY.2 hcY.2).symm
      by_contra! hlt
      exact hnocap ⟨a, haY.1, c, hcY.1, haY.2, hcY.2, hlt⟩
    have hterm_nonneg : ∀ a ∈ L, ∀ c ∈ R,
        0 ≤ lam a * lam c * ((u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1)) := by
      intro a ha c hc
      exact mul_nonneg (mul_nonneg (h0 a (Finset.mem_filter.mp ha).1)
        (h0 c (Finset.mem_filter.mp hc).1)) (hpos_term a ha c hc).le
    have h0term : 0 < lam a₀ * lam c₀ *
        ((u.1 - a₀.1) * (c₀.2 - u.2) - (u.2 - a₀.2) * (c₀.1 - u.1)) :=
      mul_pos (mul_pos hla₀ hlc₀) (hpos_term a₀ ha₀ c₀ hc₀)
    have hinner_pos : 0 < ∑ c ∈ R,
        lam a₀ * lam c * ((u.1 - a₀.1) * (c.2 - u.2) - (u.2 - a₀.2) * (c.1 - u.1)) :=
      Finset.sum_pos' (fun c hc => hterm_nonneg a₀ ha₀ c hc) ⟨c₀, hc₀, h0term⟩
    have houter_pos : 0 < ∑ a ∈ L, ∑ c ∈ R,
        lam a * lam c * ((u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1)) :=
      Finset.sum_pos' (fun a ha => Finset.sum_nonneg fun c hc => hterm_nonneg a ha c hc)
        ⟨a₀, ha₀, hinner_pos⟩
    linarith only [hsum, houter_pos]
  · have hneg_term : ∀ a ∈ L, ∀ c ∈ R,
        (u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1) < 0 := by
      intro a ha c hc
      have haY := hLmem a ha
      have hcY := hRmem c hc
      refine lt_of_le_of_ne ?_ (hnz a haY.1 u hu c hcY.1 haY.2 hcY.2)
      by_contra! hgt
      exact hnocup ⟨a, haY.1, c, hcY.1, haY.2, hcY.2, hgt⟩
    have hterm_nonpos : ∀ a ∈ L, ∀ c ∈ R,
        lam a * lam c * ((u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1)) ≤ 0 := by
      intro a ha c hc
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (h0 a (Finset.mem_filter.mp ha).1) (h0 c (Finset.mem_filter.mp hc).1))
        (hneg_term a ha c hc).le
    have h0term : lam a₀ * lam c₀ *
        ((u.1 - a₀.1) * (c₀.2 - u.2) - (u.2 - a₀.2) * (c₀.1 - u.1)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hla₀ hlc₀) (hneg_term a₀ ha₀ c₀ hc₀)
    have hinner_neg : ∑ c ∈ R,
        lam a₀ * lam c * ((u.1 - a₀.1) * (c.2 - u.2) - (u.2 - a₀.2) * (c.1 - u.1)) < 0 := by
      rw [← neg_pos, ← Finset.sum_neg_distrib]
      exact Finset.sum_pos' (fun c hc => neg_nonneg.mpr (hterm_nonpos a₀ ha₀ c hc))
        ⟨c₀, hc₀, neg_pos.mpr h0term⟩
    have houter_neg : ∑ a ∈ L, ∑ c ∈ R,
        lam a * lam c * ((u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1)) < 0 := by
      rw [← neg_pos, ← Finset.sum_neg_distrib]
      exact Finset.sum_pos'
        (fun a ha => neg_nonneg.mpr (Finset.sum_nonpos fun c hc => hterm_nonpos a ha c hc))
        ⟨a₀, ha₀, neg_pos.mpr hinner_neg⟩
    linarith only [hsum, houter_neg]

private lemma cap_hull_snd_lt (D : Finset (ℝ × ℝ))
    (hinj : Set.InjOn Prod.fst (D : Set (ℝ × ℝ)))
    (hcap : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0)
    (u : ℝ × ℝ) (hu : u ∈ D) (lam : ℝ × ℝ → ℝ)
    (h0 : ∀ v ∈ D.erase u, 0 ≤ lam v)
    (h1 : ∑ v ∈ D.erase u, lam v = 1)
    (hx : ∑ v ∈ D.erase u, lam v * v.1 = u.1) :
    ∑ v ∈ D.erase u, lam v * v.2 < u.2 := by
  obtain ⟨hM_pos, ⟨a₀, ha₀, hla₀⟩, ⟨c₀, hc₀, hlc₀⟩, hsum⟩ :=
    weighted_double_sum_identity D hinj u hu lam h0 h1 hx
  let F := D.erase u
  let L := F.filter (fun v => v.1 < u.1)
  let R := F.filter (fun v => u.1 < v.1)
  have hneg_term : ∀ a ∈ L, ∀ c ∈ R,
      (u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1) < 0 := by
    intro a ha c hc
    exact hcap a (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1)
      u hu c (Finset.mem_of_mem_erase (Finset.mem_filter.mp hc).1)
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hc).2
  have hterm_nonpos : ∀ a ∈ L, ∀ c ∈ R,
      lam a * lam c * ((u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1)) ≤ 0 := by
    intro a ha c hc
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (h0 a (Finset.mem_filter.mp ha).1) (h0 c (Finset.mem_filter.mp hc).1))
      (hneg_term a ha c hc).le
  have h0term : lam a₀ * lam c₀ *
      ((u.1 - a₀.1) * (c₀.2 - u.2) - (u.2 - a₀.2) * (c₀.1 - u.1)) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hla₀ hlc₀) (hneg_term a₀ ha₀ c₀ hc₀)
  have hinner_neg : ∑ c ∈ R,
      lam a₀ * lam c * ((u.1 - a₀.1) * (c.2 - u.2) - (u.2 - a₀.2) * (c.1 - u.1)) < 0 := by
    rw [← neg_pos, ← Finset.sum_neg_distrib]
    exact Finset.sum_pos' (fun c hc => neg_nonneg.mpr (hterm_nonpos a₀ ha₀ c hc))
      ⟨c₀, hc₀, neg_pos.mpr h0term⟩
  have houter_neg : ∑ a ∈ L, ∑ c ∈ R,
      lam a * lam c * ((u.1 - a.1) * (c.2 - u.2) - (u.2 - a.2) * (c.1 - u.1)) < 0 := by
    rw [← neg_pos, ← Finset.sum_neg_distrib]
    exact Finset.sum_pos'
      (fun a ha => neg_nonneg.mpr (Finset.sum_nonpos fun c hc => hterm_nonpos a ha c hc))
      ⟨a₀, ha₀, neg_pos.mpr hinner_neg⟩
  have hprod_neg : (∑ a ∈ L, lam a * (u.1 - a.1)) * ((∑ v ∈ F, lam v * v.2) - u.2) < 0 := by
    linarith only [hsum, houter_neg]
  have hsub_neg : (∑ v ∈ F, lam v * v.2) - u.2 < 0 := by
    by_contra! hge
    exact not_le_of_gt hprod_neg (mul_nonneg hM_pos.le hge)
  exact sub_lt_zero.mp hsub_neg

private lemma projective_weight_transfer (x y : ℝ² →ₗ[ℝ] ℝ) (p₀ b : ℝ²)
    (T : Finset ℝ²) (Z : Finset (ℝ × ℝ))
    (hpos : ∀ q ∈ T, 0 < x q - x p₀) (hxb : 0 < x b - x p₀)
    (hZ : Z = T.image (fun p => ((y p - y p₀) / (x p - x p₀), -1 / (x p - x p₀))))
    (w : ℝ² → ℝ) (hw0 : ∀ q ∈ T, 0 ≤ w q)
    (hsumx : ∑ q ∈ T, w q * (x q - x p₀) = x b - x p₀)
    (hsumy : ∑ q ∈ T, w q * (y q - y p₀) = y b - y p₀) :
    let φ : ℝ² → ℝ × ℝ := fun p => ((y p - y p₀) / (x p - x p₀), -1 / (x p - x p₀))
    let lam : ℝ × ℝ → ℝ := fun v =>
      ∑ q ∈ T, if φ q = v then w q * (x q - x p₀) / (x b - x p₀) else 0
    (∀ v ∈ Z, 0 ≤ lam v) ∧
      (∑ v ∈ Z, lam v = 1) ∧
      (∑ v ∈ Z, lam v * v.1 = (φ b).1) ∧
      (∑ v ∈ Z, lam v * v.2 = - (∑ q ∈ T, w q) / (x b - x p₀)) := by
  intro φ lam
  have hmem : ∀ q ∈ T, φ q ∈ Z := fun q hq => by
    rw [hZ]
    exact Finset.mem_image_of_mem φ hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v _
    refine Finset.sum_nonneg fun q hq => ?_
    split_ifs
    · exact div_nonneg (mul_nonneg (hw0 q hq) (hpos q hq).le) hxb.le
    · exact le_rfl
  · calc ∑ v ∈ Z, lam v
        = ∑ q ∈ T, ∑ v ∈ Z, (if φ q = v then w q * (x q - x p₀) / (x b - x p₀) else 0) :=
            Finset.sum_comm
      _ = ∑ q ∈ T, w q * (x q - x p₀) / (x b - x p₀) := by
            refine Finset.sum_congr rfl fun q hq => ?_
            simp [hmem q hq]
      _ = (∑ q ∈ T, w q * (x q - x p₀)) / (x b - x p₀) := by rw [← Finset.sum_div]
      _ = 1 := by rw [hsumx, div_self hxb.ne']
  · calc ∑ v ∈ Z, lam v * v.1
        = ∑ v ∈ Z, ∑ q ∈ T, (if φ q = v then w q * (x q - x p₀) / (x b - x p₀) else 0) * v.1 := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_mul ..
      _ = ∑ q ∈ T, ∑ v ∈ Z, (if φ q = v then w q * (x q - x p₀) / (x b - x p₀) * v.1 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun v _ => ?_
            split_ifs <;> simp
      _ = ∑ q ∈ T, w q * (x q - x p₀) / (x b - x p₀) * (φ q).1 := by
            refine Finset.sum_congr rfl fun q hq => ?_
            simp [hmem q hq]
      _ = ∑ q ∈ T, w q * (y q - y p₀) / (x b - x p₀) := by
            refine Finset.sum_congr rfl fun q hq => ?_
            have hxq : x q - x p₀ ≠ 0 := (hpos q hq).ne'
            dsimp [φ]
            field_simp [hxq, hxb.ne']
      _ = (∑ q ∈ T, w q * (y q - y p₀)) / (x b - x p₀) := by rw [← Finset.sum_div]
      _ = (φ b).1 := by rw [hsumy]
  · calc ∑ v ∈ Z, lam v * v.2
        = ∑ v ∈ Z, ∑ q ∈ T, (if φ q = v then w q * (x q - x p₀) / (x b - x p₀) else 0) * v.2 := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_mul ..
      _ = ∑ q ∈ T, ∑ v ∈ Z, (if φ q = v then w q * (x q - x p₀) / (x b - x p₀) * v.2 else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun v _ => ?_
            split_ifs <;> simp
      _ = ∑ q ∈ T, w q * (x q - x p₀) / (x b - x p₀) * (φ q).2 := by
            refine Finset.sum_congr rfl fun q hq => ?_
            simp [hmem q hq]
      _ = ∑ q ∈ T, - w q / (x b - x p₀) := by
            refine Finset.sum_congr rfl fun q hq => ?_
            have hxq : x q - x p₀ ≠ 0 := (hpos q hq).ne'
            dsimp [φ]
            field_simp [hxq, hxb.ne']
      _ = - (∑ q ∈ T, w q) / (x b - x p₀) := by
            rw [← Finset.sum_div, Finset.sum_neg_distrib, neg_div]

private lemma pullback_no_opposite_chords (P : Finset ℝ²)
    (x y : ℝ² →ₗ[ℝ] ℝ) (p₀ : ℝ²)
    (hpos : ∀ p ∈ P.erase p₀, 0 < x p - x p₀)
    (hφ_inj : Set.InjOn (fun p => ((y p - y p₀) / (x p - x p₀), -1 / (x p - x p₀)))
      ((P.erase p₀ : Finset ℝ²) : Set ℝ²))
    (Y : Finset (ℝ × ℝ))
    (hYQ : Y ⊆ (P.erase p₀).image (fun p => ((y p - y p₀) / (x p - x p₀), -1 / (x p - x p₀))))
    (hY_inj : Set.InjOn Prod.fst (Y : Set (ℝ × ℝ)))
    (hY_nz : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0)
    (hY_no : ∀ b ∈ Y,
      ¬ ((∃ p ∈ Y, ∃ q ∈ Y, p.1 < b.1 ∧ b.1 < q.1 ∧
            (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
         (∃ a ∈ Y, ∃ c ∈ Y, a.1 < b.1 ∧ b.1 < c.1 ∧
            0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1)))) :
    EuclideanGeometry.HasConvexNGon Y.card (P : Set ℝ²) := by
  let φ : ℝ² → ℝ × ℝ := fun p => ((y p - y p₀) / (x p - x p₀), -1 / (x p - x p₀))
  obtain ⟨S, hSP', hSY, hScard⟩ := finite_image_pullback φ (P.erase p₀) Y hYQ hφ_inj
  refine ⟨S, hScard, fun q hq => Finset.mem_of_mem_erase (hSP' hq), ?_⟩
  intro b hb hmem
  have hbS : b ∈ S := hb
  rw [← Finset.coe_erase] at hmem
  obtain ⟨w, hw0, hw1, hwb⟩ := Finset.mem_convexHull'.mp hmem
  have hsumx : ∑ q ∈ S.erase b, w q * (x q - x p₀) = x b - x p₀ := by
    have hwx : ∑ q ∈ S.erase b, w q * x q = x b := by
      simpa only [map_sum, map_smul, smul_eq_mul] using congrArg x hwb
    calc ∑ q ∈ S.erase b, w q * (x q - x p₀)
        = (∑ q ∈ S.erase b, w q * x q) - (∑ q ∈ S.erase b, w q) * x p₀ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = x b - x p₀ := by rw [hwx, hw1, one_mul]
  have hsumy : ∑ q ∈ S.erase b, w q * (y q - y p₀) = y b - y p₀ := by
    have hwy : ∑ q ∈ S.erase b, w q * y q = y b := by
      simpa only [map_sum, map_smul, smul_eq_mul] using congrArg y hwb
    calc ∑ q ∈ S.erase b, w q * (y q - y p₀)
        = (∑ q ∈ S.erase b, w q * y q) - (∑ q ∈ S.erase b, w q) * y p₀ := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      _ = y b - y p₀ := by rw [hwy, hw1, one_mul]
  have himg : Y.erase (φ b) = (S.erase b).image φ := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvne, hvY⟩ := Finset.mem_erase.mp hv
      rw [← hSY] at hvY
      obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hvY
      exact Finset.mem_image_of_mem φ (Finset.mem_erase.mpr ⟨fun h => hvne (congrArg φ h), hqS⟩)
    · intro hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hqne, hqS⟩ := Finset.mem_erase.mp hq
      refine Finset.mem_erase.mpr ⟨?_, hSY ▸ Finset.mem_image_of_mem φ hqS⟩
      intro heq
      exact hqne (hφ_inj (hSP' hqS) (hSP' hbS) heq)
  obtain ⟨h0, h1, hx', hy'⟩ := projective_weight_transfer x y p₀ b (S.erase b) (Y.erase (φ b))
    (fun q hq => hpos q (hSP' (Finset.mem_of_mem_erase hq))) (hpos b (hSP' hbS))
    himg w (fun q hq => hw0 q hq) hsumx hsumy
  rw [hw1] at hy'
  have hfb : φ b ∈ Y := hSY ▸ Finset.mem_image_of_mem φ hbS
  exact no_opposite_chords_hull_impossible Y hY_inj hY_nz hY_no (φ b) hfb _ h0 h1 hx'
    (by simpa [φ] using hy')

private lemma pullback_cap_with_origin (P : Finset ℝ²)
    (x y : ℝ² →ₗ[ℝ] ℝ) (p₀ : ℝ²) (hp₀ : p₀ ∈ P)
    (hpos : ∀ p ∈ P.erase p₀, 0 < x p - x p₀)
    (hφ_inj : Set.InjOn (fun p => ((y p - y p₀) / (x p - x p₀), -1 / (x p - x p₀)))
      ((P.erase p₀ : Finset ℝ²) : Set ℝ²))
    (D : Finset (ℝ × ℝ))
    (hDQ : D ⊆ (P.erase p₀).image (fun p => ((y p - y p₀) / (x p - x p₀), -1 / (x p - x p₀))))
    (hD_inj : Set.InjOn Prod.fst (D : Set (ℝ × ℝ)))
    (hD_cap : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a.1 < b.1 → b.1 < c.1 →
      (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0) :
    EuclideanGeometry.HasConvexNGon (D.card + 1) (P : Set ℝ²) := by
  let φ : ℝ² → ℝ × ℝ := fun p => ((y p - y p₀) / (x p - x p₀), -1 / (x p - x p₀))
  obtain ⟨S₀, hS₀P', hS₀D, hS₀card⟩ := finite_image_pullback φ (P.erase p₀) D hDQ hφ_inj
  have hp₀_not : p₀ ∉ S₀ := fun h => (Finset.mem_erase.mp (hS₀P' h)).1 rfl
  refine ⟨insert p₀ S₀, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hp₀_not, hS₀card]
  · intro q hq
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hq) with rfl | hqS₀
    · exact hp₀
    · exact Finset.mem_of_mem_erase (hS₀P' hqS₀)
  · intro z hz hmem
    rw [← Finset.coe_erase] at hmem
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hbS₀
    · rw [Finset.erase_insert hp₀_not] at hmem
      obtain ⟨w, hw0, hw1, hwz⟩ := Finset.mem_convexHull'.mp hmem
      have hwx : ∑ q ∈ S₀, w q * x q = x z := by
        simpa only [map_sum, map_smul, smul_eq_mul] using congrArg x hwz
      have hsum0 : ∑ q ∈ S₀, w q * (x q - x z) = 0 := by
        calc ∑ q ∈ S₀, w q * (x q - x z)
            = (∑ q ∈ S₀, w q * x q) - (∑ q ∈ S₀, w q) * x z := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          _ = x z - 1 * x z := by rw [hwx, hw1]
          _ = 0 := by ring
      have hw_zero : ∀ q ∈ S₀, w q = 0 := by
        intro q hq
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun r hr =>
          mul_nonneg (hw0 r hr) (hpos r (hS₀P' hr)).le)).mp hsum0 q hq
        rcases mul_eq_zero.mp hterm with hwl | hsub
        · exact hwl
        · exact False.elim ((hpos q (hS₀P' hq)).ne' hsub)
      have hsum1 : ∑ q ∈ S₀, w q = 0 := Finset.sum_eq_zero hw_zero
      linarith only [hw1, hsum1]
    · have hp₀b : p₀ ≠ z := fun h => hp₀_not (h ▸ hbS₀)
      have herase : (insert p₀ S₀).erase z = insert p₀ (S₀.erase z) := by
        ext q
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hqz, rfl | hqS₀⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hqz, hqS₀⟩
        · rintro (rfl | ⟨hqz, hqS₀⟩)
          · exact ⟨hp₀b, Or.inl rfl⟩
          · exact ⟨hqz, Or.inr hqS₀⟩
      rw [herase] at hmem
      obtain ⟨w, hw0, hw1, hwb⟩ := Finset.mem_convexHull'.mp hmem
      have hp₀_notin : p₀ ∉ S₀.erase z := fun h => hp₀_not (Finset.mem_of_mem_erase h)
      have hw1' : w p₀ + ∑ q ∈ S₀.erase z, w q = 1 := by
        simpa only [Finset.sum_insert hp₀_notin] using hw1
      have hwx : w p₀ * x p₀ + ∑ q ∈ S₀.erase z, w q * x q = x z := by
        have h := congrArg x hwb
        simp only [Finset.sum_insert hp₀_notin, map_add, map_sum, map_smul, smul_eq_mul] at h
        exact h
      have hwy : w p₀ * y p₀ + ∑ q ∈ S₀.erase z, w q * y q = y z := by
        have h := congrArg y hwb
        simp only [Finset.sum_insert hp₀_notin, map_add, map_sum, map_smul, smul_eq_mul] at h
        exact h
      have hsumx : ∑ q ∈ S₀.erase z, w q * (x q - x p₀) = x z - x p₀ := by
        calc ∑ q ∈ S₀.erase z, w q * (x q - x p₀)
            = (∑ q ∈ S₀.erase z, w q * x q) - (∑ q ∈ S₀.erase z, w q) * x p₀ := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          _ = (x z - w p₀ * x p₀) - (1 - w p₀) * x p₀ := by
                rw [show ∑ q ∈ S₀.erase z, w q * x q = x z - w p₀ * x p₀ by linarith only [hwx],
                    show ∑ q ∈ S₀.erase z, w q = 1 - w p₀ by linarith only [hw1']]
          _ = x z - x p₀ := by ring
      have hsumy : ∑ q ∈ S₀.erase z, w q * (y q - y p₀) = y z - y p₀ := by
        calc ∑ q ∈ S₀.erase z, w q * (y q - y p₀)
            = (∑ q ∈ S₀.erase z, w q * y q) - (∑ q ∈ S₀.erase z, w q) * y p₀ := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          _ = (y z - w p₀ * y p₀) - (1 - w p₀) * y p₀ := by
                rw [show ∑ q ∈ S₀.erase z, w q * y q = y z - w p₀ * y p₀ by linarith only [hwy],
                    show ∑ q ∈ S₀.erase z, w q = 1 - w p₀ by linarith only [hw1']]
          _ = y z - y p₀ := by ring
      have himg : D.erase (φ z) = (S₀.erase z).image φ := by
        ext v
        constructor
        · intro hv
          obtain ⟨hvne, hvD⟩ := Finset.mem_erase.mp hv
          rw [← hS₀D] at hvD
          obtain ⟨q, hqS₀, rfl⟩ := Finset.mem_image.mp hvD
          exact Finset.mem_image_of_mem φ
            (Finset.mem_erase.mpr ⟨fun h => hvne (congrArg φ h), hqS₀⟩)
        · intro hv
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨hqne, hqS₀⟩ := Finset.mem_erase.mp hq
          refine Finset.mem_erase.mpr ⟨?_, hS₀D ▸ Finset.mem_image_of_mem φ hqS₀⟩
          intro heq
          exact hqne (hφ_inj (hS₀P' hqS₀) (hS₀P' hbS₀) heq)
      have hw0' : ∀ q ∈ S₀.erase z, 0 ≤ w q :=
        fun q hq => hw0 q (Finset.mem_insert_of_mem hq)
      obtain ⟨h0, h1, hx', hy'⟩ := projective_weight_transfer x y p₀ z (S₀.erase z) (D.erase (φ z))
        (fun q hq => hpos q (hS₀P' (Finset.mem_of_mem_erase hq))) (hpos z (hS₀P' hbS₀))
        himg w hw0' hsumx hsumy
      have hfz : φ z ∈ D := hS₀D ▸ Finset.mem_image_of_mem φ hbS₀
      have hlt := cap_hull_snd_lt D hD_inj hD_cap (φ z) hfz _ h0 h1 hx'
      have hwp0 : 0 ≤ w p₀ := hw0 p₀ (Finset.mem_insert_self p₀ _)
      have hsum_le : ∑ q ∈ S₀.erase z, w q ≤ 1 := by linarith only [hw1', hwp0]
      have hxb_pos : 0 < x z - x p₀ := hpos z (hS₀P' hbS₀)
      have hge : (φ z).2 ≤ - (∑ q ∈ S₀.erase z, w q) / (x z - x p₀) := by
        dsimp [φ]
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right hsum_le hxb_pos.le
      linarith only [hlt, hy', hge]

theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1.H1 := by
  intro h1 h2 n hn
  by_cases hn3 : n = 3
  · subst n
    exact le_of_eq Erdos107.f_three_eq
  · apply Nat.sInf_le
    intro P hPcard hPnt
    have hPne : P.Nonempty := by
      rw [← Finset.card_pos, hPcard]
      exact Nat.succ_pos _
    obtain ⟨x, y, hx, hjoint⟩ := planar_coordinates P
    obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image P x hPne
    have hpos : ∀ p ∈ P.erase p₀, 0 < x p - x p₀ := by
      intro p hp
      obtain ⟨hne, hpP⟩ := Finset.mem_erase.mp hp
      have hxne : x p ≠ x p₀ := fun h => hne (hx hpP hp₀ h)
      exact sub_pos.mpr (lt_of_le_of_ne (hmin p hpP) hxne.symm)
    let φ : ℝ² → ℝ × ℝ := fun p => ((y p - y p₀) / (x p - x p₀), -1 / (x p - x p₀))
    let P' := P.erase p₀
    let Q := P'.image φ
    have hfst_inj : Set.InjOn (fun p => (y p - y p₀) / (x p - x p₀)) (P' : Set ℝ²) :=
      radial_fst_injOn P hPnt x y hjoint p₀ hp₀ hpos
    have hφ_inj : Set.InjOn φ (P' : Set ℝ²) := by
      intro a ha b hb he
      exact hfst_inj ha hb (congrArg Prod.fst he)
    have hQ_inj : Set.InjOn Prod.fst (Q : Set (ℝ × ℝ)) := by
      intro u hu v hv he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact congrArg φ (hfst_inj ha hb he)
    have hQ_nz : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, a.1 < b.1 → b.1 < c.1 →
        (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0 :=
      radial_orient_ne P hPnt x y hx hjoint p₀ hpos
    have hQ_card : Q.card = 2 ^ (n - 2) := by
      have hpow : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ _ (by norm_num)
      rw [Finset.card_image_of_injOn hφ_inj, Finset.card_erase_of_mem hp₀, hPcard]
      omega
    by_cases hn4 : n = 4
    · subst n
      have hQ4 : Q.card = (2 + 1).choose 2 + 1 := by simpa using hQ_card
      rcases h1 2 1 Q hQ4 hQ_inj hQ_nz with ⟨C, hCQ, hCcard, hCcup⟩ | ⟨D, hDQ, hDcard, hDcap⟩
      · have hCno : ∀ b ∈ C,
            ¬ ((∃ p ∈ C, ∃ q ∈ C, p.1 < b.1 ∧ b.1 < q.1 ∧
                  (b.1 - p.1) * (q.2 - b.2) - (b.2 - p.2) * (q.1 - b.1) < 0) ∧
               (∃ a ∈ C, ∃ c ∈ C, a.1 < b.1 ∧ b.1 < c.1 ∧
                  0 < (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1))) := by
          rintro b hb ⟨⟨p, hp, q, hq, hpb, hbq, hneg⟩, _⟩
          exact not_lt_of_gt (hCcup p hp b hb q hq hpb hbq) hneg
        have hconv := pullback_no_opposite_chords P x y p₀ hpos hφ_inj C hCQ
          (hQ_inj.mono hCQ) (fun a ha b hb c hc => hQ_nz a (hCQ ha) b (hCQ hb) c (hCQ hc)) hCno
        simpa [hCcard] using hconv
      · have hconv := pullback_cap_with_origin P x y p₀ hp₀ hpos hφ_inj D hDQ
          (hQ_inj.mono hDQ) hDcap
        simpa [hDcard] using hconv
    · have hn5 : 5 ≤ n := by omega
      by_cases hcap : ∃ D ⊆ Q, D.card = n - 1 ∧
          ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, a.1 < b.1 → b.1 < c.1 →
            (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) < 0
      · obtain ⟨D, hDQ, hDcard, hDcap⟩ := hcap
        have hconv := pullback_cap_with_origin P x y p₀ hp₀ hpos hφ_inj D hDQ
          (hQ_inj.mono hDQ) hDcap
        have hcard_eq : D.card + 1 = n := by omega
        simpa [hcard_eq] using hconv
      · obtain ⟨Y, hYQ, hYcard, hYno⟩ := h2 n hn5 Q hQ_card hQ_inj hQ_nz hcap
        have hconv := pullback_no_opposite_chords P x y p₀ hpos hφ_inj Y hYQ
          (hQ_inj.mono hYQ) (fun a ha b hb c hc => hQ_nz a (hYQ ha) b (hYQ hb) c (hYQ hc)) hYno
        simpa [hYcard] using hconv

end

end OMA.R_Erdos107_erdos_107_R1_H1_R2
