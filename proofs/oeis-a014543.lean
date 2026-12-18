import OMAStatements.S_oeis_a014543
import Mathlib

namespace OMA.Aux14543
open OMA.S_oeis_a014543 Set

def pr (p : ℝ × ℝ) : Torus := ((p.1 : AddCircle (1:ℝ)), (p.2 : AddCircle (1:ℝ)))

lemma coe_eq_iff (x y : ℝ) :
    ((x : AddCircle (1:ℝ)) = (y : AddCircle (1:ℝ))) ↔ ∃ k : ℤ, x - y = k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa using hn.symm⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa using hn.symm⟩

lemma pr_eq_iff (p q : ℝ × ℝ) :
    pr p = pr q ↔ ∃ k1 k2 : ℤ, p.1 - q.1 = k1 ∧ p.2 - q.2 = k2 := by
  unfold pr
  rw [Prod.mk.injEq, coe_eq_iff, coe_eq_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨a, b, ha, hb⟩
  · rintro ⟨a, b, ha, hb⟩; exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

lemma int_eq_zero (k : ℤ) (h : |(k:ℝ)| < 1) : k = 0 := by
  have h1 := (abs_lt.mp h).1
  have h2 := (abs_lt.mp h).2
  have h3 : (-1 : ℤ) < k := by exact_mod_cast h1
  have h4 : k < 1 := by exact_mod_cast h2
  omega

def I (a d : ℝ × ℝ) : Set Torus :=
  (fun t : ℝ => pr (a.1 + t * d.1, a.2 + t * d.2)) '' Ioo 0 1

lemma bnd (p q c1 c2 ε : ℝ) (hp : |p| < 1 + ε) (hq : |q| < ε) (hc1 : 2 * ε ≤ 1 - |c1|)
    (hc2 : |c2| < 1) : |p * c1 - q * c2| < 1 := by
  have e1 : |p * c1| ≤ (1 + ε) * |c1| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hp.le (abs_nonneg _)
  have e2 : |q * c2| < ε := by
    rw [abs_mul]; nlinarith [abs_nonneg q, abs_nonneg c2]
  have e3 := abs_sub (p * c1) (q * c2)
  have : 0 ≤ ε := le_trans (abs_nonneg q) hq.le
  have : |c1| ≤ 1 := by linarith
  nlinarith [abs_nonneg c1]

lemma axis (X Y v w : ℝ × ℝ) (u0 u α β ε : ℝ) (k1 k2 : ℤ)
    (hk1 : Y.1 + u0 * v.1 - X.1 = k1) (hk2 : Y.2 + u0 * v.2 - X.2 = k2)
    (hu0 : u0 ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1)
    (hα : |α| < ε) (hβ : |β| < ε) (hv1 : 2 * ε ≤ 1 - |v.1|) (hv2 : 2 * ε ≤ 1 - |v.2|)
    (hw1 : |w.1| < 1) (hw2 : |w.2| < 1) (hdet : v.1 * w.2 - v.2 * w.1 ≠ 0)
    (h : pr (Y.1 + u * v.1, Y.2 + u * v.2) =
      pr (X.1 + α * v.1 + β * w.1, X.2 + α * v.2 + β * w.2)) :
    β = 0 ∧ u = u0 + α := by
  obtain ⟨j1, j2, h1, h2⟩ := (pr_eq_iff _ _).mp h
  simp only at h1 h2
  have hp : |u - u0 - α| < 1 + ε := by
    have := abs_sub (u - u0) α
    have : |u - u0| < 1 := by
      rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hu0.1, hu0.2]
    linarith
  have n1 : ((j1 - k1 : ℤ) : ℝ) = (u - u0 - α) * v.1 - β * w.1 := by
    push_cast; linarith
  have n2 : ((j2 - k2 : ℤ) : ℝ) = (u - u0 - α) * v.2 - β * w.2 := by
    push_cast; linarith
  have z1 := int_eq_zero _ (by rw [n1]; exact bnd _ _ _ _ ε hp hβ hv1 hw1)
  have z2 := int_eq_zero _ (by rw [n2]; exact bnd _ _ _ _ ε hp hβ hv2 hw2)
  rw [z1] at n1; rw [z2] at n2
  push_cast at n1 n2
  have hb : β * (v.1 * w.2 - v.2 * w.1) = 0 := by linear_combination v.1 * n2 - v.2 * n1
  have hp0 : (u - u0 - α) * (v.1 * w.2 - v.2 * w.1) = 0 := by
    linear_combination w.1 * n2 - w.2 * n1
  have hb' := (mul_eq_zero.mp hb).resolve_right hdet
  have hp' := (mul_eq_zero.mp hp0).resolve_right hdet
  exact ⟨hb', by linarith⟩

noncomputable def Lh (X d e : ℝ × ℝ) (h : d.1 * e.2 - d.2 * e.1 ≠ 0) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun z := (X.1 + z.1 * d.1 + z.2 * e.1, X.2 + z.1 * d.2 + z.2 * e.2)
  invFun w := (((w.1 - X.1) * e.2 - (w.2 - X.2) * e.1) / (d.1 * e.2 - d.2 * e.1),
    ((w.2 - X.2) * d.1 - (w.1 - X.1) * d.2) / (d.1 * e.2 - d.2 * e.1))
  left_inv z := by
    ext
    · show ((X.1 + z.1 * d.1 + z.2 * e.1 - X.1) * e.2 - (X.2 + z.1 * d.2 + z.2 * e.2 - X.2) * e.1)
        / (d.1 * e.2 - d.2 * e.1) = z.1
      rw [div_eq_iff h]; ring
    · show ((X.2 + z.1 * d.2 + z.2 * e.2 - X.2) * d.1 - (X.1 + z.1 * d.1 + z.2 * e.1 - X.1) * d.2)
        / (d.1 * e.2 - d.2 * e.1) = z.2
      rw [div_eq_iff h]; ring
  right_inv w := by
    ext
    · show X.1 + ((w.1 - X.1) * e.2 - (w.2 - X.2) * e.1) / (d.1 * e.2 - d.2 * e.1) * d.1
        + ((w.2 - X.2) * d.1 - (w.1 - X.1) * d.2) / (d.1 * e.2 - d.2 * e.1) * e.1 = w.1
      rw [add_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        show ((w.1 - X.1) * e.2 - (w.2 - X.2) * e.1) * d.1 + ((w.2 - X.2) * d.1
          - (w.1 - X.1) * d.2) * e.1 = (w.1 - X.1) * (d.1 * e.2 - d.2 * e.1) by ring,
        mul_div_assoc, div_self h, mul_one]; ring
    · show X.2 + ((w.1 - X.1) * e.2 - (w.2 - X.2) * e.1) / (d.1 * e.2 - d.2 * e.1) * d.2
        + ((w.2 - X.2) * d.1 - (w.1 - X.1) * d.2) / (d.1 * e.2 - d.2 * e.1) * e.2 = w.2
      rw [add_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        show ((w.1 - X.1) * e.2 - (w.2 - X.2) * e.1) * d.2 + ((w.2 - X.2) * d.1
          - (w.1 - X.1) * d.2) * e.2 = (w.2 - X.2) * (d.1 * e.2 - d.2 * e.1) by ring,
        mul_div_assoc, div_self h, mul_one]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

noncomputable def Phi (X d e : ℝ × ℝ) (h : d.1 * e.2 - d.2 * e.1 ≠ 0) :
    OpenPartialHomeomorph (ℝ × ℝ) Torus :=
  (Lh X d e h).toOpenPartialHomeomorph.trans
    ((AddCircle.openPartialHomeomorphCoe (1:ℝ) (X.1 - 1/2)).prod
      (AddCircle.openPartialHomeomorphCoe (1:ℝ) (X.2 - 1/2)))

lemma Phi_apply (X d e : ℝ × ℝ) (h : d.1 * e.2 - d.2 * e.1 ≠ 0) (z : ℝ × ℝ) :
    Phi X d e h z = pr (X.1 + z.1 * d.1 + z.2 * e.1, X.2 + z.1 * d.2 + z.2 * e.2) := rfl

lemma small (z1 z2 c1 c2 ε : ℝ) (h1 : |z1| < ε) (h2 : |z2| < ε) (hc1 : |c1| < 1)
    (hc2 : |c2| < 1) : |z1 * c1 + z2 * c2| < 2 * ε := by
  have e1 : |z1 * c1| < ε := by rw [abs_mul]; nlinarith [abs_nonneg z1, abs_nonneg c1]
  have e2 : |z2 * c2| < ε := by rw [abs_mul]; nlinarith [abs_nonneg z2, abs_nonneg c2]
  have := abs_add_le (z1 * c1) (z2 * c2)
  linarith

lemma Phi_src (X d e : ℝ × ℝ) (h : d.1 * e.2 - d.2 * e.1 ≠ 0) (ε : ℝ) (hε : 4 * ε ≤ 1)
    (hd1 : |d.1| < 1) (hd2 : |d.2| < 1) (he1 : |e.1| < 1) (he2 : |e.2| < 1)
    (z : ℝ × ℝ) (hz1 : |z.1| < ε) (hz2 : |z.2| < ε) : z ∈ (Phi X d e h).source := by
  have a1 := abs_lt.mp (small _ _ _ _ ε hz1 hz2 hd1 he1)
  have a2 := abs_lt.mp (small _ _ _ _ ε hz1 hz2 hd2 he2)
  simp only [Phi, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.prod_source,
    Homeomorph.toOpenPartialHomeomorph_source, univ_inter, mem_preimage,
    Homeomorph.toOpenPartialHomeomorph_apply, mem_prod, AddCircle.openPartialHomeomorphCoe_source]
  show (X.1 + z.1 * d.1 + z.2 * e.1 ∈ Ioo _ _) ∧ (X.2 + z.1 * d.2 + z.2 * e.2 ∈ Ioo _ _)
  constructor <;> constructor <;> linarith

lemma proper (a d b e : ℝ × ℝ) (hd1 : |d.1| < 1) (hd2 : |d.2| < 1) (he1 : |e.1| < 1)
    (he2 : |e.2| < 1) (hdet : d.1 * e.2 - d.2 * e.1 ≠ 0) (x : Torus) (hx1 : x ∈ I a d)
    (hx2 : x ∈ I b e) : ProperCrossing (I a d) (I b e) x := by
  obtain ⟨s0, hs0, rfl⟩ := hx1
  obtain ⟨t0, ht0, hxe⟩ := hx2
  obtain ⟨k1, k2, hk1, hk2⟩ := (pr_eq_iff _ _).mp hxe
  simp only at hk1 hk2
  set X : ℝ × ℝ := (a.1 + s0 * d.1, a.2 + s0 * d.2) with hX
  set m1 := min s0 (1 - s0)
  set m2 := min t0 (1 - t0)
  set m3 := min ((1 - |d.1|) / 2) ((1 - |d.2|) / 2)
  set m4 := min ((1 - |e.1|) / 2) ((1 - |e.2|) / 2)
  set ε := min (min m1 m2) (min (1 / 4) (min m3 m4)) with hεdef
  have hA : ε ≤ min m1 m2 := min_le_left _ _
  have hB : ε ≤ min (1 / 4) (min m3 m4) := min_le_right _ _
  have h1 : ε ≤ m1 := hA.trans (min_le_left _ _)
  have h2 : ε ≤ m2 := hA.trans (min_le_right _ _)
  have h3 : ε ≤ 1 / 4 := hB.trans (min_le_left _ _)
  have h34 : ε ≤ min m3 m4 := hB.trans (min_le_right _ _)
  have h3' : ε ≤ m3 := h34.trans (min_le_left _ _)
  have h4' : ε ≤ m4 := h34.trans (min_le_right _ _)
  have hεs1 : ε ≤ s0 := h1.trans (min_le_left _ _)
  have hεs2 : ε ≤ 1 - s0 := h1.trans (min_le_right _ _)
  have hεt1 : ε ≤ t0 := h2.trans (min_le_left _ _)
  have hεt2 : ε ≤ 1 - t0 := h2.trans (min_le_right _ _)
  have hεd1 : 2 * ε ≤ 1 - |d.1| := by have := h3'.trans (min_le_left _ _); linarith
  have hεd2 : 2 * ε ≤ 1 - |d.2| := by have := h3'.trans (min_le_right _ _); linarith
  have hεe1 : 2 * ε ≤ 1 - |e.1| := by have := h4'.trans (min_le_left _ _); linarith
  have hεe2 : 2 * ε ≤ 1 - |e.2| := by have := h4'.trans (min_le_right _ _); linarith
  have hε4 : 4 * ε ≤ 1 := by linarith
  have hε0 : 0 < ε := by
    have := hs0.1; have := hs0.2; have := ht0.1; have := ht0.2
    simp only [hεdef, m1, m2, m3, m4, lt_min_iff]
    refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by norm_num,
      ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  set B : Set (ℝ × ℝ) := Ioo (-ε) ε ×ˢ Ioo (-ε) ε with hBdef
  have hBo : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  set Φ := Phi X d e hdet with hΦ
  have hsrcB : ∀ z ∈ B, z ∈ Φ.source := fun z hz =>
    Phi_src X d e hdet ε hε4 hd1 hd2 he1 he2 z (abs_lt.mpr ⟨hz.1.1, hz.1.2⟩)
      (abs_lt.mpr ⟨hz.2.1, hz.2.2⟩)
  have h0B : (0 : ℝ × ℝ) ∈ B := ⟨⟨by simp; linarith, by simpa using hε0⟩,
    ⟨by simp; linarith, by simpa using hε0⟩⟩
  have h0s := hsrcB 0 h0B
  have h0 : Φ 0 = pr X := by rw [hΦ, Phi_apply]; simp
  refine ⟨⟨(Φ.restrOpen B hBo).symm, ?_, ?_, ?_, ?_⟩⟩
  · show pr X ∈ Φ.target ∩ Φ.symm ⁻¹' B
    refine ⟨h0 ▸ Φ.map_source h0s, ?_⟩
    show Φ.symm (pr X) ∈ B
    rw [← h0, Φ.left_inv h0s]; exact h0B
  · show Φ.symm (pr X) = (0, 0)
    rw [← h0, Φ.left_inv h0s]; rfl
  · show Φ.symm '' ((Φ.target ∩ Φ.symm ⁻¹' B) ∩ I a d) = (Φ.source ∩ B) ∩ {image | image.2 = 0}
    ext w; constructor
    · rintro ⟨y, ⟨⟨hyT, hyB⟩, s, hs, rfl⟩, rfl⟩
      have hz := Φ.map_target hyT
      have hzy := Φ.right_inv hyT
      have hzB : Φ.symm _ ∈ B := hyB
      rw [hΦ, Phi_apply] at hzy
      obtain ⟨hβ, -⟩ := axis X a d e s0 s _ _ ε 0 0 (by rw [hX]; simp) (by rw [hX]; simp) hs0 hs
        (abs_lt.mpr ⟨hzB.1.1, hzB.1.2⟩) (abs_lt.mpr ⟨hzB.2.1, hzB.2.2⟩) hεd1 hεd2 he1 he2 hdet
        hzy.symm
      exact ⟨⟨hz, hzB⟩, hβ⟩
    · rintro ⟨⟨hzS, hzB⟩, hz2⟩
      simp only [mem_setOf_eq] at hz2
      refine ⟨Φ w, ⟨⟨Φ.map_source hzS, ?_⟩, s0 + w.1, ?_, ?_⟩, Φ.left_inv hzS⟩
      · show Φ.symm (Φ w) ∈ B
        rw [Φ.left_inv hzS]; exact hzB
      · exact ⟨by linarith [hzB.1.1], by linarith [hzB.1.2]⟩
      · show pr (a.1 + (s0 + w.1) * d.1, a.2 + (s0 + w.1) * d.2) = Φ w
        rw [hΦ, Phi_apply, hz2]
        congr 1; ext <;> simp only [hX] <;> ring
  · show Φ.symm '' ((Φ.target ∩ Φ.symm ⁻¹' B) ∩ I b e) = (Φ.source ∩ B) ∩ {image | image.1 = 0}
    ext w; constructor
    · rintro ⟨y, ⟨⟨hyT, hyB⟩, t, ht, rfl⟩, rfl⟩
      have hz := Φ.map_target hyT
      have hzy := Φ.right_inv hyT
      have hzB : Φ.symm _ ∈ B := hyB
      rw [hΦ, Phi_apply] at hzy
      have hzy' := hzy.symm
      rw [show ∀ p q : ℝ, pr (X.1 + p * d.1 + q * e.1, X.2 + p * d.2 + q * e.2) =
        pr (X.1 + q * e.1 + p * d.1, X.2 + q * e.2 + p * d.2) from fun p q => by
          congr 1; ext <;> simp only <;> ring] at hzy'
      obtain ⟨hβ, -⟩ := axis X b e d t0 t _ _ ε k1 k2 hk1 hk2 ht0 ht
        (abs_lt.mpr ⟨hzB.2.1, hzB.2.2⟩) (abs_lt.mpr ⟨hzB.1.1, hzB.1.2⟩) hεe1 hεe2 hd1 hd2
        (fun h => hdet (by linarith)) hzy'
      exact ⟨⟨hz, hzB⟩, hβ⟩
    · rintro ⟨⟨hzS, hzB⟩, hz1⟩
      simp only [mem_setOf_eq] at hz1
      refine ⟨Φ w, ⟨⟨Φ.map_source hzS, ?_⟩, t0 + w.2, ?_, ?_⟩, Φ.left_inv hzS⟩
      · show Φ.symm (Φ w) ∈ B
        rw [Φ.left_inv hzS]; exact hzB
      · exact ⟨by linarith [hzB.2.1], by linarith [hzB.2.2]⟩
      · show pr (b.1 + (t0 + w.2) * e.1, b.2 + (t0 + w.2) * e.2) = Φ w
        rw [hΦ, Phi_apply, hz1]
        apply (pr_eq_iff _ _).mpr
        refine ⟨k1, k2, ?_, ?_⟩
        · simp only; linear_combination hk1
        · simp only; linear_combination hk2

def Pl : List (ℤ × ℤ) := [(5, 19), (33, 8), (9, 20), (28, 26), (39, 27), (0, 16), (22, 15), (38, 22), (6, 33), (31, 30), (13, 5)]
def Wl : List (List (ℤ × ℤ)) := [
  [(0, 0), (0, 1), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (-1, -1), (0, 0)],
  [(0, 0), (0, 0), (0, -1), (0, -1), (-1, -1), (1, 0), (0, 0), (0, 0), (0, -1), (0, -1), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1), (0, 0), (0, 0), (1, 0), (0, 0), (1, 1)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (1, 0), (0, 0), (1, 1)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (-1, -1), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, -1), (-1, -1), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, -1), (0, -1), (0, 0)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 1)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 1)],
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]
]
def Lc : List (ℕ × ℕ × ℕ × ℕ × ℤ × ℤ) := [
  (0, 1, 2, 8, 0, 0),
  (0, 3, 1, 2, 0, 1),
  (0, 3, 2, 8, 0, 0),
  (0, 3, 2, 9, 0, 0),
  (0, 4, 5, 8, 0, 0),
  (0, 6, 2, 5, 0, 0),
  (0, 6, 2, 10, 0, 0),
  (0, 7, 4, 5, -1, 0),
  (0, 7, 5, 8, 0, 0),
  (0, 8, 1, 4, 0, 1),
  (0, 9, 2, 5, 0, 0),
  (0, 9, 5, 6, 0, 0),
  (0, 9, 5, 10, 0, 0),
  (0, 10, 2, 5, 0, 0),
  (0, 10, 5, 6, 0, 0),
  (0, 10, 6, 9, 0, 0),
  (1, 3, 2, 9, 0, -1),
  (1, 4, 2, 8, 0, -1),
  (1, 4, 5, 8, 0, -1),
  (1, 5, 7, 9, 0, 0),
  (1, 6, 7, 8, 0, 0),
  (1, 6, 7, 10, 0, 0),
  (1, 9, 3, 5, 0, -1),
  (1, 10, 6, 8, 0, 0),
  (1, 10, 7, 8, 0, 0),
  (2, 4, 3, 6, 0, 0),
  (2, 4, 3, 7, 0, 0),
  (2, 7, 3, 6, 0, 0),
  (2, 7, 4, 6, 0, 0),
  (2, 9, 3, 5, 0, 0),
  (2, 10, 5, 6, 0, 0),
  (2, 10, 6, 9, 0, 0),
  (3, 5, 7, 9, 0, 1),
  (3, 7, 4, 6, 0, 0),
  (3, 8, 4, 9, 0, 0),
  (3, 8, 4, 10, 0, 0),
  (3, 10, 4, 9, 0, 0),
  (3, 10, 8, 9, 1, 0),
  (4, 10, 8, 9, 1, 0),
  (5, 10, 6, 9, 0, 0),
  (6, 8, 7, 10, 0, 0)]
def ET : List (ℕ × ℕ × ℤ × ℤ × ℤ × ℤ) := [
  (0, 1, 5, 19, 28, 29),
  (0, 2, 5, 19, 4, 1),
  (0, 3, 5, 19, 23, 7),
  (0, 4, 5, 19, -6, 8),
  (0, 5, 5, 19, -5, -3),
  (0, 6, 5, 19, 17, -4),
  (0, 7, 5, 19, -7, 3),
  (0, 8, 5, 19, 1, 14),
  (0, 9, 5, 19, -14, -29),
  (0, 10, 5, 19, 8, -14),
  (1, 2, 33, 8, -24, -28),
  (1, 3, 33, 8, -5, -22),
  (1, 4, 33, 8, -34, -21),
  (1, 5, 33, 8, 7, 8),
  (1, 6, 33, 8, -11, 7),
  (1, 7, 33, 8, 5, 14),
  (1, 8, 33, 8, -27, -15),
  (1, 9, 33, 8, -2, -18),
  (1, 10, 33, 8, -20, -3),
  (2, 3, 9, 20, 19, 6),
  (2, 4, 9, 20, 30, 7),
  (2, 5, 9, 20, -9, -4),
  (2, 6, 9, 20, 13, -5),
  (2, 7, 9, 20, 29, 2),
  (2, 8, 9, 20, -3, 13),
  (2, 9, 9, 20, 22, 10),
  (2, 10, 9, 20, 4, -15),
  (3, 4, 28, 26, 11, 1),
  (3, 5, 28, 26, 12, 30),
  (3, 6, 28, 26, -6, -11),
  (3, 7, 28, 26, 10, -4),
  (3, 8, 28, 26, 18, 7),
  (3, 9, 28, 26, 3, 4),
  (3, 10, 28, 26, 25, 19),
  (4, 5, 39, 27, 1, -11),
  (4, 6, 39, 27, -17, -12),
  (4, 7, 39, 27, -1, -5),
  (4, 8, 39, 27, 7, 6),
  (4, 9, 39, 27, -8, 3),
  (4, 10, 39, 27, 14, 18),
  (5, 6, 0, 16, 22, -1),
  (5, 7, 0, 16, -2, 6),
  (5, 8, 0, 16, 6, 17),
  (5, 9, 0, 16, -9, -26),
  (5, 10, 0, 16, 13, -11),
  (6, 7, 22, 15, 16, 7),
  (6, 8, 22, 15, -16, -22),
  (6, 9, 22, 15, -31, -25),
  (6, 10, 22, 15, -9, -10),
  (7, 8, 38, 22, -32, -29),
  (7, 9, 38, 22, -7, -32),
  (7, 10, 38, 22, -25, -17),
  (8, 9, 6, 33, -15, -3),
  (8, 10, 6, 33, 7, 12),
  (9, 10, 31, 30, 22, 15)]

def P (i : ℕ) : ℤ × ℤ := Pl.getD i (0, 0)
def W (u v : ℕ) : ℤ × ℤ := (Wl.getD u []).getD v (0, 0)
def Dv (u v : ℕ) : ℤ × ℤ :=
  ((P v).1 + 40 * (W u v).1 - (P u).1, (P v).2 + 40 * (W u v).2 - (P u).2)
def btw (n d : ℤ) : Bool := (decide (0 < n) && decide (n < d)) || (decide (d < n) && decide (n < 0))
def ms : List ℤ := [-2, -1, 0, 1, 2]
def pairOK (u1 v1 u2 v2 : ℕ) (A1 A2 D1 D2 B1 B2 F1 F2 : ℤ) : Bool :=
  decide (D1 * -F2 + F1 * D2 ≠ 0) && ms.all fun m1 => ms.all fun m2 =>
    !(btw ((B1 + 40 * m1 - A1) * -F2 + F1 * (B2 + 40 * m2 - A2)) (D1 * -F2 + F1 * D2) &&
      btw (D1 * (B2 + 40 * m2 - A2) - D2 * (B1 + 40 * m1 - A1)) (D1 * -F2 + F1 * D2))
    || Lc.contains (u1, v1, u2, v2, m1, m2)
def vokR (A1 A2 D1 D2 : ℤ) (x : ℕ) (m1 m2 : ℤ) : Bool :=
  !(decide (((P x).1 + 40 * m1 - A1) * D2 = ((P x).2 + 40 * m2 - A2) * D1) &&
    (btw ((P x).1 + 40 * m1 - A1) D1 || (decide (D1 = 0) && btw ((P x).2 + 40 * m2 - A2) D2)))
def rowOK (e : ℕ × ℕ × ℤ × ℤ × ℤ × ℤ) : Bool :=
  (ET.all fun f => !decide (11 * e.1 + e.2.1 < 11 * f.1 + f.2.1) ||
    pairOK e.1 e.2.1 f.1 f.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2
      f.2.2.1 f.2.2.2.1 f.2.2.2.2.1 f.2.2.2.2.2) &&
  ((List.range 11).all fun x => ms.all fun m1 => ms.all fun m2 =>
    vokR e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2 x m1 m2)
def row (u v : ℕ) : ℕ × ℕ × ℤ × ℤ × ℤ × ℤ := (u, v, (P u).1, (P u).2, (Dv u v).1, (Dv u v).2)

theorem link_ok : ∀ u < 11, ∀ v < 11, u < v → ET.contains (row u v) = true := by decide +kernel

theorem allC_ok : ∀ e ∈ ET, rowOK e = true := by
  intro e he
  simp only [ET, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := he
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

def detI (u1 v1 u2 v2 : ℕ) : ℤ := (Dv u1 v1).1 * -(Dv u2 v2).2 + (Dv u2 v2).1 * (Dv u1 v1).2
def r1I (u1 u2 : ℕ) (m1 : ℤ) : ℤ := (P u2).1 + 40 * m1 - (P u1).1
def r2I (u1 u2 : ℕ) (m2 : ℤ) : ℤ := (P u2).2 + 40 * m2 - (P u1).2
def snI (u1 v1 u2 v2 : ℕ) (m1 m2 : ℤ) : ℤ :=
  r1I u1 u2 m1 * -(Dv u2 v2).2 + (Dv u2 v2).1 * r2I u1 u2 m2
def tnI (u1 v1 u2 v2 : ℕ) (m1 m2 : ℤ) : ℤ :=
  (Dv u1 v1).1 * r2I u1 u2 m2 - (Dv u1 v1).2 * r1I u1 u2 m1
def N1 (l : ℕ × ℕ × ℕ × ℕ × ℤ × ℤ) : ℤ :=
  (P l.1).1 * detI l.1 l.2.1 l.2.2.1 l.2.2.2.1 +
    snI l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2 * (Dv l.1 l.2.1).1
def N2 (l : ℕ × ℕ × ℕ × ℕ × ℤ × ℤ) : ℤ :=
  (P l.1).2 * detI l.1 l.2.1 l.2.2.1 l.2.2.2.1 +
    snI l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2 * (Dv l.1 l.2.1).2
def den (l : ℕ × ℕ × ℕ × ℕ × ℤ × ℤ) : ℤ := 40 * detI l.1 l.2.1 l.2.2.1 l.2.2.2.1
def ptNe (l l' : ℕ × ℕ × ℕ × ℕ × ℤ × ℤ) : Bool :=
  decide ((N1 l * den l' - N1 l' * den l) % (den l * den l') ≠ 0) ||
  decide ((N2 l * den l' - N2 l' * den l) % (den l * den l') ≠ 0)

theorem dist_ok : Lc.Pairwise (fun l l' => ptNe l l' = true) := by decide +kernel
theorem den_ok : ∀ l ∈ Lc, den l ≠ 0 := by decide +kernel
theorem len_ok : Lc.length = 41 := by decide +kernel
theorem bnd_ok : ∀ u < 11, 0 ≤ (P u).1 ∧ (P u).1 ≤ 39 ∧ 0 ≤ (P u).2 ∧ (P u).2 ≤ 39 := by
  decide +kernel
theorem dbnd_ok : ∀ u < 11, ∀ v < 11, u < v → -39 ≤ (Dv u v).1 ∧ (Dv u v).1 ≤ 39 ∧
    -39 ≤ (Dv u v).2 ∧ (Dv u v).2 ≤ 39 ∧ ((Dv u v).1 ≠ 0 ∨ (Dv u v).2 ≠ 0) := by decide +kernel
theorem pinj_ok : ∀ i < 11, ∀ j < 11, P i = P j → i = j := by decide +kernel


noncomputable def aR (u : ℕ) : ℝ × ℝ := (((P u).1 : ℝ) / 40, ((P u).2 : ℝ) / 40)
noncomputable def dR (u v : ℕ) : ℝ × ℝ := (((Dv u v).1 : ℝ) / 40, ((Dv u v).2 : ℝ) / 40)
noncomputable def ptOf (l : ℕ × ℕ × ℕ × ℕ × ℤ × ℤ) : Torus :=
  pr ((aR l.1).1 + ((snI l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2 : ℝ) /
      (detI l.1 l.2.1 l.2.2.1 l.2.2.2.1 : ℝ)) * (dR l.1 l.2.1).1,
    (aR l.1).2 + ((snI l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2 : ℝ) /
      (detI l.1 l.2.1 l.2.2.1 l.2.2.2.1 : ℝ)) * (dR l.1 l.2.1).2)

lemma ptOf_eq (l : ℕ × ℕ × ℕ × ℕ × ℤ × ℤ) (h : den l ≠ 0) :
    ptOf l = pr ((N1 l : ℝ) / (den l : ℝ), (N2 l : ℝ) / (den l : ℝ)) := by
  have hd : (detI l.1 l.2.1 l.2.2.1 l.2.2.2.1 : ℝ) ≠ 0 := by
    intro h0; apply h
    have : ((40 * detI l.1 l.2.1 l.2.2.1 l.2.2.2.1 : ℤ) : ℝ) = 0 := by push_cast; rw [h0]; ring
    unfold den; exact_mod_cast this
  unfold ptOf; congr 1; ext <;> simp only [aR, dR, N1, N2, den] <;> push_cast <;>
    field_simp <;> ring

lemma ptNe_sound (l l' : ℕ × ℕ × ℕ × ℕ × ℤ × ℤ) (h : ptNe l l' = true) (hl : den l ≠ 0)
    (hl' : den l' ≠ 0) : ptOf l ≠ ptOf l' := by
  intro heq
  rw [ptOf_eq l hl, ptOf_eq l' hl', pr_eq_iff] at heq
  obtain ⟨k1, k2, h1, h2⟩ := heq
  simp only at h1 h2
  have hl1 : (den l : ℝ) ≠ 0 := by exact_mod_cast hl
  have hl2 : (den l' : ℝ) ≠ 0 := by exact_mod_cast hl'
  rw [div_sub_div _ _ hl1 hl2, div_eq_iff (mul_ne_zero hl1 hl2)] at h1 h2
  have e1 : N1 l * den l' - N1 l' * den l = k1 * (den l * den l') := by
    exact_mod_cast (by linear_combination h1 :
      ((N1 l : ℝ) * den l' - N1 l' * den l = k1 * (den l * den l')))
  have e2 : N2 l * den l' - N2 l' * den l = k2 * (den l * den l') := by
    exact_mod_cast (by linear_combination h2 :
      ((N2 l : ℝ) * den l' - N2 l' * den l = k2 * (den l * den l')))
  simp only [ptNe, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · rw [e1, Int.mul_emod_left] at h; exact h rfl
  · rw [e2, Int.mul_emod_left] at h; exact h rfl

lemma btw_of (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) (n d : ℤ) (hd : d ≠ 0) (h : s * d = n) :
    btw n d = true := by
  have hs0 := hs.1; have hs1 := hs.2
  simp only [btw, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases lt_or_gt_of_ne hd with hd | hd
  · right
    have hd' : (d : ℝ) < 0 := by exact_mod_cast hd
    constructor
    · have : (d : ℝ) < n := by rw [← h]; nlinarith
      exact_mod_cast this
    · have : (n : ℝ) < 0 := by rw [← h]; nlinarith
      exact_mod_cast this
  · left
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    constructor
    · have : (0 : ℝ) < n := by rw [← h]; nlinarith
      exact_mod_cast this
    · have : (n : ℝ) < d := by rw [← h]; nlinarith
      exact_mod_cast this

lemma mem_ms (k : ℤ) (h1 : -2 ≤ k) (h2 : k ≤ 2) : k ∈ ms := by
  have : k = -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

lemma kbound (k : ℤ) (x : ℝ) (hx1 : -120 < x) (hx2 : x < 120) (h : x = 40 * k) :
    -2 ≤ k ∧ k ≤ 2 := by
  have a1 : (-3 : ℝ) < k := by linarith
  have a2 : (k : ℝ) < 3 := by linarith
  have b1 : (-3 : ℤ) < k := by exact_mod_cast a1
  have b2 : k < 3 := by exact_mod_cast a2
  omega

lemma Pb (u : ℕ) (hu : u < 11) : (0 : ℝ) ≤ (P u).1 ∧ ((P u).1 : ℝ) ≤ 39 ∧ (0 : ℝ) ≤ (P u).2 ∧
    ((P u).2 : ℝ) ≤ 39 := by
  obtain ⟨a, b, c, d⟩ := bnd_ok u hu
  exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c, by exact_mod_cast d⟩

lemma Db (u v : ℕ) (hu : u < 11) (hv : v < 11) (huv : u < v) :
    (-39 : ℝ) ≤ (Dv u v).1 ∧ ((Dv u v).1 : ℝ) ≤ 39 ∧ (-39 : ℝ) ≤ (Dv u v).2 ∧
    ((Dv u v).2 : ℝ) ≤ 39 := by
  obtain ⟨a, b, c, d, -⟩ := dbnd_ok u hu v hv huv
  exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c, by exact_mod_cast d⟩

lemma cross_sound (u1 v1 u2 v2 : ℕ) (hu1 : u1 < 11) (hv1 : v1 < 11) (h1 : u1 < v1)
    (hu2 : u2 < 11) (hv2 : v2 < 11) (h2 : u2 < v2) (s t : ℝ) (hs : s ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1)
    (h : pr ((aR u1).1 + s * (dR u1 v1).1, (aR u1).2 + s * (dR u1 v1).2) =
      pr ((aR u2).1 + t * (dR u2 v2).1, (aR u2).2 + t * (dR u2 v2).2)) :
    ∃ m1 m2 : ℤ, m1 ∈ ms ∧ m2 ∈ ms ∧ s * detI u1 v1 u2 v2 = snI u1 v1 u2 v2 m1 m2 ∧
      t * detI u1 v1 u2 v2 = tnI u1 v1 u2 v2 m1 m2 := by
  obtain ⟨k1, k2, e1, e2⟩ := (pr_eq_iff _ _).mp h
  simp only [aR, dR] at e1 e2
  obtain ⟨p1, p2, p3, p4⟩ := Pb u1 hu1
  obtain ⟨q1, q2, q3, q4⟩ := Pb u2 hu2
  obtain ⟨d1, d2, d3, d4⟩ := Db u1 v1 hu1 hv1 h1
  obtain ⟨f1, f2, f3, f4⟩ := Db u2 v2 hu2 hv2 h2
  have hs0 := hs.1; have hs1 := hs.2; have ht0 := ht.1; have ht1 := ht.2
  have E1 : s * (Dv u1 v1).1 - t * (Dv u2 v2).1 = (P u2).1 + 40 * k1 - (P u1).1 := by
    linear_combination 40 * e1
  have E2 : s * (Dv u1 v1).2 - t * (Dv u2 v2).2 = (P u2).2 + 40 * k2 - (P u1).2 := by
    linear_combination 40 * e2
  have B1 := kbound k1 ((P u1).1 - (P u2).1 + s * (Dv u1 v1).1 - t * (Dv u2 v2).1)
    (by nlinarith) (by nlinarith) (by linarith)
  have B2 := kbound k2 ((P u1).2 - (P u2).2 + s * (Dv u1 v1).2 - t * (Dv u2 v2).2)
    (by nlinarith) (by nlinarith) (by linarith)
  refine ⟨k1, k2, mem_ms _ B1.1 B1.2, mem_ms _ B2.1 B2.2, ?_, ?_⟩
  · simp only [detI, snI, r1I, r2I]; push_cast
    linear_combination (-((Dv u2 v2).2 : ℝ)) * E1 + ((Dv u2 v2).1 : ℝ) * E2
  · simp only [detI, tnI, r1I, r2I]; push_cast
    linear_combination (-((Dv u1 v1).2 : ℝ)) * E1 + ((Dv u1 v1).1 : ℝ) * E2

lemma vert_sound (u v x : ℕ) (hu : u < 11) (hv : v < 11) (huv : u < v) (hx : x < 11)
    (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1)
    (h : pr ((aR u).1 + s * (dR u v).1, (aR u).2 + s * (dR u v).2) = pr (aR x)) : False := by
  obtain ⟨k1, k2, e1, e2⟩ := (pr_eq_iff _ _).mp h
  simp only [aR, dR] at e1 e2
  obtain ⟨p1, p2, p3, p4⟩ := Pb u hu
  obtain ⟨q1, q2, q3, q4⟩ := Pb x hx
  obtain ⟨d1, d2, d3, d4⟩ := Db u v hu hv huv
  have hnz := (dbnd_ok u hu v hv huv).2.2.2.2
  have hs0 := hs.1; have hs1 := hs.2
  have E1 : s * (Dv u v).1 = (P x).1 + 40 * k1 - (P u).1 := by linear_combination 40 * e1
  have E2 : s * (Dv u v).2 = (P x).2 + 40 * k2 - (P u).2 := by linear_combination 40 * e2
  have B1 := kbound k1 ((P u).1 - (P x).1 + s * (Dv u v).1) (by nlinarith) (by nlinarith)
    (by linarith)
  have B2 := kbound k2 ((P u).2 - (P x).2 + s * (Dv u v).2) (by nlinarith) (by nlinarith)
    (by linarith)
  have hrow := allC_ok (row u v) (List.contains_iff_mem.mp (link_ok u hu v hv huv))
  simp only [rowOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hrow
  have hv' : vokR (P u).1 (P u).2 (Dv u v).1 (Dv u v).2 x k1 k2 = true :=
    hrow.2 x hx k1 (mem_ms _ B1.1 B1.2) k2 (mem_ms _ B2.1 B2.2)
  simp only [vokR, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hv'
  have hcol : ((P x).1 + 40 * k1 - (P u).1) * (Dv u v).2 =
      ((P x).2 + 40 * k2 - (P u).2) * (Dv u v).1 := by
    have : (((P x).1 + 40 * k1 - (P u).1 : ℤ) : ℝ) * (Dv u v).2 =
        (((P x).2 + 40 * k2 - (P u).2 : ℤ) : ℝ) * (Dv u v).1 := by
      push_cast; rw [← E1, ← E2]; ring
    exact_mod_cast this
  rcases hv' with hv' | hv'
  · exact hv' hcol
  · simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hv'
    by_cases hd1 : (Dv u v).1 = 0
    · have hd2 : (Dv u v).2 ≠ 0 := hnz.resolve_left (not_not.mpr hd1)
      have := btw_of s hs ((P x).2 + 40 * k2 - (P u).2) _ hd2 (by push_cast; exact E2)
      rcases hv'.2 with h' | h'
      · exact h' hd1
      · rw [this] at h'; exact Bool.noConfusion h'
    · have := btw_of s hs ((P x).1 + 40 * k1 - (P u).1) _ hd1 (by push_cast; exact E1)
      rw [this] at hv'; exact Bool.noConfusion hv'.1

lemma pair_ok (u1 v1 u2 v2 : ℕ) (hu1 : u1 < 11) (hv1 : v1 < 11) (h1 : u1 < v1)
    (hu2 : u2 < 11) (hv2 : v2 < 11) (h2 : u2 < v2) (hk : 11 * u1 + v1 < 11 * u2 + v2) :
    pairOK u1 v1 u2 v2 (P u1).1 (P u1).2 (Dv u1 v1).1 (Dv u1 v1).2 (P u2).1 (P u2).2
      (Dv u2 v2).1 (Dv u2 v2).2 = true := by
  have hrow := allC_ok (row u1 v1) (List.contains_iff_mem.mp (link_ok u1 hu1 v1 hv1 h1))
  simp only [rowOK, Bool.and_eq_true, List.all_eq_true] at hrow
  have := hrow.1 (row u2 v2) (List.contains_iff_mem.mp (link_ok u2 hu2 v2 hv2 h2))
  simp only [row] at this
  rw [Bool.or_eq_true] at this
  rcases this with h | h
  · exfalso; simp at h
    first | exact Bool.false_ne_true (h.symm.trans (decide_eq_true hk)) | exact absurd h (by simp [hk]) | omega
  · exact h

lemma det_ok (u1 v1 u2 v2 : ℕ) (hu1 : u1 < 11) (hv1 : v1 < 11) (h1 : u1 < v1)
    (hu2 : u2 < 11) (hv2 : v2 < 11) (h2 : u2 < v2) (hk : 11 * u1 + v1 < 11 * u2 + v2) :
    detI u1 v1 u2 v2 ≠ 0 := by
  have hp := pair_ok u1 v1 u2 v2 hu1 hv1 h1 hu2 hv2 h2 hk
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq] at hp
  exact hp.1

lemma cross_mem (u1 v1 u2 v2 : ℕ) (hu1 : u1 < 11) (hv1 : v1 < 11) (h1 : u1 < v1)
    (hu2 : u2 < 11) (hv2 : v2 < 11) (h2 : u2 < v2) (hk : 11 * u1 + v1 < 11 * u2 + v2)
    (s t : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (h : pr ((aR u1).1 + s * (dR u1 v1).1, (aR u1).2 + s * (dR u1 v1).2) =
      pr ((aR u2).1 + t * (dR u2 v2).1, (aR u2).2 + t * (dR u2 v2).2)) :
    ∃ l ∈ Lc, l.1 = u1 ∧ l.2.1 = v1 ∧ l.2.2.1 = u2 ∧ l.2.2.2.1 = v2 ∧
      pr ((aR u1).1 + s * (dR u1 v1).1, (aR u1).2 + s * (dR u1 v1).2) = ptOf l := by
  obtain ⟨m1, m2, hm1, hm2, hs', ht'⟩ := cross_sound u1 v1 u2 v2 hu1 hv1 h1 hu2 hv2 h2 s t hs ht h
  have hdet := det_ok u1 v1 u2 v2 hu1 hv1 h1 hu2 hv2 h2 hk
  have hp := pair_ok u1 v1 u2 v2 hu1 hv1 h1 hu2 hv2 h2 hk
  simp only [pairOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff] at hp
  have b1 : btw (snI u1 v1 u2 v2 m1 m2) (detI u1 v1 u2 v2) = true := btw_of s hs _ _ hdet hs'
  have b2 : btw (tnI u1 v1 u2 v2 m1 m2) (detI u1 v1 u2 v2) = true := btw_of t ht _ _ hdet ht'
  rcases hp.2 m1 hm1 m2 hm2 with h' | h'
  · exfalso
    rcases h' with h' | h'
    · have : btw (snI u1 v1 u2 v2 m1 m2) (detI u1 v1 u2 v2) = false := h'
      rw [b1] at this; exact Bool.noConfusion this
    · have : btw (tnI u1 v1 u2 v2 m1 m2) (detI u1 v1 u2 v2) = false := h'
      rw [b2] at this; exact Bool.noConfusion this
  · refine ⟨(u1, v1, u2, v2, m1, m2), List.contains_iff_mem.mp h', rfl, rfl, rfl, rfl, ?_⟩
    have hd : (detI u1 v1 u2 v2 : ℝ) ≠ 0 := by exact_mod_cast hdet
    have hs2 : s = (snI u1 v1 u2 v2 m1 m2 : ℝ) / (detI u1 v1 u2 v2 : ℝ) := by
      rw [eq_div_iff hd]; exact hs'
    unfold ptOf; rw [hs2]


lemma pr_cont : Continuous pr :=
  ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_snd)

noncomputable def vtx (i : Fin 11) : Torus := pr (aR i.val)

lemma endpt (u v : ℕ) : pr ((aR u).1 + 1 * (dR u v).1, (aR u).2 + 1 * (dR u v).2) = pr (aR v) := by
  apply (pr_eq_iff _ _).mpr
  refine ⟨(W u v).1, (W u v).2, ?_, ?_⟩ <;> simp only [aR, dR, Dv] <;> push_cast <;> ring

noncomputable def ePath (e : CompleteEdge 11) : Path (vtx e.val.1) (vtx e.val.2) where
  toFun t := pr ((aR e.val.1.val).1 + (t : ℝ) * (dR e.val.1.val e.val.2.val).1,
    (aR e.val.1.val).2 + (t : ℝ) * (dR e.val.1.val e.val.2.val).2)
  continuous_toFun := pr_cont.comp (by fun_prop)
  source' := by simp [vtx]
  target' := by simpa [vtx] using endpt e.val.1.val e.val.2.val

lemma dRb (u v : ℕ) (hu : u < 11) (hv : v < 11) (huv : u < v) :
    |(dR u v).1| < 1 ∧ |(dR u v).2| < 1 := by
  obtain ⟨d1, d2, d3, d4⟩ := Db u v hu hv huv
  simp only [dR]
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

lemma int_zero_of (k : ℤ) (h1 : (-1 : ℝ) < k) (h2 : (k : ℝ) < 1) : k = 0 := by
  have b1 : (-1 : ℤ) < k := by exact_mod_cast h1
  have b2 : k < 1 := by exact_mod_cast h2
  omega

lemma seg_inj (u v : ℕ) (hu : u < 11) (hv : v < 11) (huv : u < v) (t t' : ℝ)
    (ht : t ∈ Icc (0:ℝ) 1) (ht' : t' ∈ Icc (0:ℝ) 1)
    (h : pr ((aR u).1 + t * (dR u v).1, (aR u).2 + t * (dR u v).2) =
      pr ((aR u).1 + t' * (dR u v).1, (aR u).2 + t' * (dR u v).2)) : t = t' := by
  obtain ⟨k1, k2, e1, e2⟩ := (pr_eq_iff _ _).mp h
  simp only [aR, dR] at e1 e2
  obtain ⟨d1, d2, d3, d4⟩ := Db u v hu hv huv
  have hnz := (dbnd_ok u hu v hv huv).2.2.2.2
  have := ht.1; have := ht.2; have := ht'.1; have := ht'.2
  have z1 : k1 = 0 := int_zero_of k1 (by nlinarith) (by nlinarith)
  have z2 : k2 = 0 := int_zero_of k2 (by nlinarith) (by nlinarith)
  rw [z1] at e1; rw [z2] at e2
  push_cast at e1 e2
  have f1 : (t - t') * ((Dv u v).1 : ℝ) = 0 := by linear_combination 40 * e1
  have f2 : (t - t') * ((Dv u v).2 : ℝ) = 0 := by linear_combination 40 * e2
  rcases hnz with hn | hn
  · have : ((Dv u v).1 : ℝ) ≠ 0 := by exact_mod_cast hn
    have := (mul_eq_zero.mp f1).resolve_right this; linarith
  · have : ((Dv u v).2 : ℝ) ≠ 0 := by exact_mod_cast hn
    have := (mul_eq_zero.mp f2).resolve_right this; linarith

noncomputable def CD : ContinuousDrawing (completeGraph 11) where
  vertex := vtx
  vertex_injective := by
    intro i j h
    obtain ⟨k1, k2, e1, e2⟩ := (pr_eq_iff _ _).mp h
    simp only [aR] at e1 e2
    obtain ⟨p1, p2, p3, p4⟩ := Pb i.val i.2
    obtain ⟨q1, q2, q3, q4⟩ := Pb j.val j.2
    have z1 : k1 = 0 := int_zero_of k1 (by linarith) (by linarith)
    have z2 : k2 = 0 := int_zero_of k2 (by linarith) (by linarith)
    rw [z1] at e1; rw [z2] at e2
    push_cast at e1 e2
    have f1 : (P i.val).1 = (P j.val).1 := by
      have : ((P i.val).1 : ℝ) = (P j.val).1 := by linear_combination 40 * e1
      exact_mod_cast this
    have f2 : (P i.val).2 = (P j.val).2 := by
      have : ((P i.val).2 : ℝ) = (P j.val).2 := by linear_combination 40 * e2
      exact_mod_cast this
    exact Fin.ext (pinj_ok i.val i.2 j.val j.2 (Prod.ext f1 f2))
  edge := ePath
  edge_injective sel := by
    intro t t' h
    exact Subtype.ext (seg_inj _ _ sel.val.1.2 sel.val.2.2 sel.2 t t' t.2 t'.2 h)
  interior_avoids_vertices sel time htime other := by
    intro h
    exact vert_sound _ _ other.val sel.val.1.2 sel.val.2.2 sel.2 other.2 time
      ⟨htime.1, htime.2⟩ h

lemma interior_eq (e : CompleteEdge 11) :
    edgeInterior CD e = I (aR e.val.1.val) (dR e.val.1.val e.val.2.val) := by
  ext x; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.val, ⟨ht.1, ht.2⟩, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs.1.le, hs.2.le⟩, ⟨hs.1, hs.2⟩, rfl⟩

lemma edge_ext (e f : CompleteEdge 11) (h1 : e.val.1.val = f.val.1.val)
    (h2 : e.val.2.val = f.val.2.val) : e = f :=
  Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

lemma crossing_in (e f : CompleteEdge 11) (hne : e ≠ f) (x : Torus)
    (h1 : x ∈ edgeInterior CD e) (h2 : x ∈ edgeInterior CD f) :
    ∃ l ∈ Lc, x = ptOf l ∧
      ((l.1 = e.val.1.val ∧ l.2.1 = e.val.2.val ∧ l.2.2.1 = f.val.1.val ∧
        l.2.2.2.1 = f.val.2.val) ∨
       (l.1 = f.val.1.val ∧ l.2.1 = f.val.2.val ∧ l.2.2.1 = e.val.1.val ∧
        l.2.2.2.1 = e.val.2.val)) := by
  rw [interior_eq] at h1 h2
  obtain ⟨s, hs, rfl⟩ := h1
  obtain ⟨t, ht, hxt⟩ := h2
  have a1 := e.val.1.2; have a2 := e.val.2.2; have a3 := f.val.1.2; have a4 := f.val.2.2
  have a5 : e.val.1.val < e.val.2.val := e.2
  have a6 : f.val.1.val < f.val.2.val := f.2
  have hk : 11 * e.val.1.val + e.val.2.val ≠ 11 * f.val.1.val + f.val.2.val := by
    intro hk; exact hne (edge_ext e f (by omega) (by omega))
  rcases lt_or_gt_of_ne hk with hk | hk
  · obtain ⟨l, hl, q1, q2, q3, q4, hx⟩ := cross_mem _ _ _ _ a1 a2 a5 a3 a4 a6 hk s t hs ht hxt.symm
    exact ⟨l, hl, hx, Or.inl ⟨q1, q2, q3, q4⟩⟩
  · obtain ⟨l, hl, q1, q2, q3, q4, hx⟩ := cross_mem _ _ _ _ a3 a4 a6 a1 a2 a5 hk t s ht hs hxt
    exact ⟨l, hl, hxt.symm.trans hx, Or.inr ⟨q1, q2, q3, q4⟩⟩

lemma pts_ne : Lc.Pairwise (fun l l' => ptOf l ≠ ptOf l') :=
  dist_ok.imp_of_mem fun ha hb h => ptNe_sound _ _ h (den_ok _ ha) (den_ok _ hb)

open Classical in
noncomputable def S : Finset Torus := (Lc.map ptOf).toFinset

lemma cross_sub : crossingPoints CD ⊆ (S : Set Torus) := by
  rintro x ⟨e, f, hne, h1, h2⟩
  obtain ⟨l, hl, rfl, -⟩ := crossing_in e f hne x h1 h2
  simp only [S, Finset.mem_coe, List.mem_toFinset, List.mem_map]
  exact ⟨l, hl, rfl⟩

lemma real_det (e f : CompleteEdge 11) (hne : e ≠ f) :
    (dR e.val.1.val e.val.2.val).1 * (dR f.val.1.val f.val.2.val).2 -
      (dR e.val.1.val e.val.2.val).2 * (dR f.val.1.val f.val.2.val).1 ≠ 0 := by
  have a1 := e.val.1.2; have a2 := e.val.2.2; have a3 := f.val.1.2; have a4 := f.val.2.2
  have a5 : e.val.1.val < e.val.2.val := e.2
  have a6 : f.val.1.val < f.val.2.val := f.2
  have hk : 11 * e.val.1.val + e.val.2.val ≠ 11 * f.val.1.val + f.val.2.val := by
    intro hk; exact hne (edge_ext e f (by omega) (by omega))
  intro h0
  simp only [dR] at h0
  rcases lt_or_gt_of_ne hk with hk | hk
  · apply det_ok _ _ _ _ a1 a2 a5 a3 a4 a6 hk
    have : (detI e.val.1.val e.val.2.val f.val.1.val f.val.2.val : ℝ) = 0 := by
      simp only [detI]; push_cast; linear_combination (-1600 : ℝ) * h0
    exact_mod_cast this
  · apply det_ok _ _ _ _ a3 a4 a6 a1 a2 a5 hk
    have : (detI f.val.1.val f.val.2.val e.val.1.val e.val.2.val : ℝ) = 0 := by
      simp only [detI]; push_cast; linear_combination (1600 : ℝ) * h0
    exact_mod_cast this

noncomputable def AD : AdmissibleDrawing (completeGraph 11) where
  toContinuousDrawing := CD
  crossings_finite := S.finite_toSet.subset cross_sub
  crossings_proper e f hne x h1 h2 := by
    have b1 := dRb _ _ e.val.1.2 e.val.2.2 e.2
    have b2 := dRb _ _ f.val.1.2 f.val.2.2 f.2
    rw [interior_eq] at h1 h2 ⊢
    rw [interior_eq]
    exact proper _ _ _ _ b1.1 b1.2 b2.1 b2.2 (real_det e f hne) x h1 h2
  no_triples e f g hef heg hfg := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨h1, h2⟩ h3
    obtain ⟨l, hl, hx, hle⟩ := crossing_in e f hef x h1 h2
    obtain ⟨l', hl', hx', hle'⟩ := crossing_in e g heg x h1 h3
    by_cases hll : l = l'
    · subst hll
      have a1 := e.val.1.2; have a2 := e.val.2.2; have a3 := f.val.1.2; have a4 := f.val.2.2
      have a7 := g.val.1.2; have a8 := g.val.2.2
      rcases hle with ⟨q1, q2, q3, q4⟩ | ⟨q1, q2, q3, q4⟩ <;>
        rcases hle' with ⟨r1, r2, r3, r4⟩ | ⟨r1, r2, r3, r4⟩
      · exact hfg (edge_ext f g (by omega) (by omega))
      · exact heg (edge_ext e g (by omega) (by omega))
      · exact hef (edge_ext e f (by omega) (by omega))
      · exact hfg (edge_ext f g (by omega) (by omega))
    · have : Std.Symm (fun l l' : ℕ × ℕ × ℕ × ℕ × ℤ × ℤ => ptOf l ≠ ptOf l') :=
        ⟨fun _ _ h => Ne.symm h⟩
      exact pts_ne.forall hl hl' hll (hx.symm.trans hx')

lemma AD_count : crossingCount AD ≤ 41 := by
  unfold crossingCount
  calc AD.crossings_finite.toFinset.card ≤ S.card :=
        Finset.card_le_card (Set.Finite.toFinset_subset.mpr cross_sub)
    _ ≤ (Lc.map ptOf).length := List.toFinset_card_le _
    _ = 41 := by rw [List.length_map, len_ok]

theorem final : toroidalCrossingNumber (completeGraph 11) ≠ 42 := by
  intro h
  have h1 : toroidalCrossingNumber (completeGraph 11) ≤ crossingCount AD :=
    Nat.sInf_le ⟨AD, rfl⟩
  have := AD_count
  omega

end OMA.Aux14543

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a014543.main) := OMA.Aux14543.final
