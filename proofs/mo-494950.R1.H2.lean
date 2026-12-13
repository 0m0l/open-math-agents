import OMAReductions.R_mo_494950_R1

/-!
# Thin-strip folding proof of `OMA.R_mo_494950_R1.H2`

For any `n ≥ 1` and `ε > 0`, we pick an even integer `m = 2 * q` large enough
and construct a single continuous piecewise-isometric folding `G` of a rectangle
`[0, w] × [0, L]` (`w = 1 / m`, `L < 6 * m + 8`) covering the entire unit cube
`surface` by:
1. `m` helical loops of length `4` around the four faces `Z = 0`, `Y = 1`, `Z = 1`, `Y = 0`
   joined by `m - 1` flat width-`w` shifts of length `3 * w`;
2. a `90°` corner fold of length `w` onto `X = 1`;
3. an `m`-strip snake covering `X = 1` using `U`-turns of length `2 * w`;
4. a length-`1` bridge across `Z = 0` to `X = 0`;
5. an `m`-strip snake covering `X = 0`.
Slicing `[0, w] × [0, L]` into `n` congruent sub-rectangles `[0, w] × [0, L / n]`
gives `a = w * L / n < 6 / n + ε` in `feasible n`.
-/

namespace OMA.P_mo_494950_R1_H2

open OMA.S_mo_494950
open MeasureTheory Set

noncomputable def pt (x t : ℝ) : Plane := WithLp.toLp 2 ![x, t]

noncomputable def vec3 (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

noncomputable def e0 : Space := vec3 1 0 0
noncomputable def e1 : Space := vec3 0 1 0
noncomputable def e2 : Space := vec3 0 0 1

def box (w L : ℝ) : Set Plane := {p | 0 ≤ p 0 ∧ p 0 ≤ w ∧ 0 ≤ p 1 ∧ p 1 ≤ L}

def OrthoPair (u v : Space) : Prop :=
  (∑ i : Fin 3, u i ^ 2 = 1) ∧ (∑ i : Fin 3, v i ^ 2 = 1) ∧ (∑ i : Fin 3, u i * v i = 0)

private lemma pt_apply0 (x t : ℝ) : (pt x t) 0 = x := rfl
private lemma pt_apply1 (x t : ℝ) : (pt x t) 1 = t := rfl

private lemma pt_coord (p : Plane) : pt (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

private lemma plane_coord_continuous (i : Fin 2) : Continuous (fun p : Plane => p i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous

private lemma ortho_e0_e1 : OrthoPair e0 e1 := by
  simp [OrthoPair, e0, e1, vec3, Fin.sum_univ_three]

private lemma ortho_e1_e0 : OrthoPair e1 e0 := by
  simp [OrthoPair, e0, e1, vec3, Fin.sum_univ_three]

private lemma ortho_e2_e0 : OrthoPair e2 e0 := by
  simp [OrthoPair, e0, e2, vec3, Fin.sum_univ_three]

private lemma ortho_e2_e1 : OrthoPair e2 e1 := by
  simp [OrthoPair, e1, e2, vec3, Fin.sum_univ_three]

private lemma ortho_neg_left {u v : Space} (h : OrthoPair u v) : OrthoPair (-u) v := by
  rcases h with ⟨hu, hv, huv⟩
  refine ⟨?_, hv, ?_⟩
  · simpa [neg_sq] using hu
  · simp [huv]

private lemma ortho_neg_right {u v : Space} (h : OrthoPair u v) : OrthoPair u (-v) := by
  rcases h with ⟨hu, hv, huv⟩
  refine ⟨hu, ?_, ?_⟩
  · simpa [neg_sq] using hv
  · simp [huv]

private lemma dist_plane_eq (p q : Plane) :
    dist p q = √((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma dist_frame (o u v : Space) (h : OrthoPair u v) (a b : ℝ) (ha : a ^ 2 = 1)
    (hb : b ^ 2 = 1) (p q : Plane) :
    dist (o + (a * p 0) • v + (b * p 1) • u) (o + (a * q 0) • v + (b * q 1) • u) =
      dist p q := by
  rcases h with ⟨hu, hv, huv⟩
  rw [EuclideanSpace.dist_eq, dist_plane_eq]
  congr 1
  have hdiff : ∀ i : Fin 3,
      dist ((o + (a * p 0) • v + (b * p 1) • u).ofLp i)
           ((o + (a * q 0) • v + (b * q 1) • u).ofLp i) ^ 2 =
      ((a * (p 0 - q 0)) * v i + (b * (p 1 - q 1)) * u i) ^ 2 := by
    intro i
    rw [Real.dist_eq, sq_abs]
    have hc : (o + (a * p 0) • v + (b * p 1) • u).ofLp i -
        (o + (a * q 0) • v + (b * q 1) • u).ofLp i =
        (a * (p 0 - q 0)) * v i + (b * (p 1 - q 1)) * u i := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hc]
  simp_rw [hdiff]
  calc
    ∑ i : Fin 3, (a * (p 0 - q 0) * v i + b * (p 1 - q 1) * u i) ^ 2
        = a ^ 2 * (p 0 - q 0) ^ 2 * (∑ i : Fin 3, v i ^ 2) +
          b ^ 2 * (p 1 - q 1) ^ 2 * (∑ i : Fin 3, u i ^ 2) +
          2 * a * b * (p 0 - q 0) * (p 1 - q 1) * (∑ i : Fin 3, u i * v i) := by
            simp only [Fin.sum_univ_three]
            ring
    _ = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by rw [hu, hv, huv, ha, hb]; ring

private lemma dist_frame_swap (o u v : Space) (h : OrthoPair u v) (a b : ℝ) (ha : a ^ 2 = 1)
    (hb : b ^ 2 = 1) (p q : Plane) :
    dist (o + (a * p 1) • v + (b * p 0) • u) (o + (a * q 1) • v + (b * q 0) • u) =
      dist p q := by
  let p' := pt (p 1) (p 0)
  let q' := pt (q 1) (q 0)
  have hd : dist p' q' = dist p q := by
    rw [dist_plane_eq, dist_plane_eq]
    simp [p', q', pt_apply0, pt_apply1, add_comm]
  rw [← hd]
  simpa [p', q', pt_apply0, pt_apply1] using dist_frame o u v h a b ha hb p' q'

noncomputable def affMap (o u v : Space) (a b c₀ c₁ : ℝ) (p : Plane) : Space :=
  o + (a * p 0 + c₀) • v + (b * p 1 + c₁) • u

noncomputable def swapMap (o u v : Space) (a b c₀ c₁ : ℝ) (p : Plane) : Space :=
  o + (a * p 1 + c₀) • v + (b * p 0 + c₁) • u

private lemma affMap_continuous (o u v : Space) (a b c₀ c₁ : ℝ) :
    Continuous (affMap o u v a b c₀ c₁) := by
  have h0 := plane_coord_continuous 0
  have h1 := plane_coord_continuous 1
  exact (continuous_const.add (((continuous_const.mul h0).add continuous_const).smul
    continuous_const)).add (((continuous_const.mul h1).add continuous_const).smul continuous_const)

private lemma swapMap_continuous (o u v : Space) (a b c₀ c₁ : ℝ) :
    Continuous (swapMap o u v a b c₀ c₁) := by
  have h0 := plane_coord_continuous 0
  have h1 := plane_coord_continuous 1
  exact (continuous_const.add (((continuous_const.mul h1).add continuous_const).smul
    continuous_const)).add (((continuous_const.mul h0).add continuous_const).smul continuous_const)

private lemma affMap_dist (o u v : Space) (h : OrthoPair u v) (a b c₀ c₁ : ℝ)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (p q : Plane) :
    dist (affMap o u v a b c₀ c₁ p) (affMap o u v a b c₀ c₁ q) = dist p q := by
  have hshift : ∀ r : Plane,
      affMap o u v a b c₀ c₁ r = (o + c₀ • v + c₁ • u) + (a * r 0) • v + (b * r 1) • u := by
    intro r
    simp only [affMap, add_smul]
    abel
  rw [hshift p, hshift q]
  exact dist_frame (o + c₀ • v + c₁ • u) u v h a b ha hb p q

private lemma swapMap_dist (o u v : Space) (h : OrthoPair u v) (a b c₀ c₁ : ℝ)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (p q : Plane) :
    dist (swapMap o u v a b c₀ c₁ p) (swapMap o u v a b c₀ c₁ q) = dist p q := by
  have hshift : ∀ r : Plane,
      swapMap o u v a b c₀ c₁ r = (o + c₀ • v + c₁ • u) + (a * r 1) • v + (b * r 0) • u := by
    intro r
    simp only [swapMap, add_smul]
    abel
  rw [hshift p, hshift q]
  exact dist_frame_swap (o + c₀ • v + c₁ • u) u v h a b ha hb p q

private lemma box_isClosed {w L : ℝ} : IsClosed (box w L) := by
  have h0 := plane_coord_continuous 0
  have h1 := plane_coord_continuous 1
  change IsClosed ({p : Plane | 0 ≤ p 0} ∩
    ({p : Plane | p 0 ≤ w} ∩ ({p : Plane | 0 ≤ p 1} ∩ {p : Plane | p 1 ≤ L})))
  exact (isClosed_le continuous_const h0).inter
    ((isClosed_le h0 continuous_const).inter
      ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))

private lemma box_convex {w L : ℝ} : Convex ℝ (box w L) := by
  intro x hx y hy a b ha hb hab
  rcases hx with ⟨hx0, hxw, hx1, hxL⟩
  rcases hy with ⟨hy0, hyw, hy1, hyL⟩
  have hc0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  have hc1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hc0]; nlinarith
  · rw [hc0]; nlinarith
  · rw [hc1]; nlinarith
  · rw [hc1]; nlinarith

private lemma box_isCompact {w L : ℝ} : IsCompact (box w L) := by
  let S : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Icc 0 w, Set.Icc 0 L]
  have hS : IsCompact S := isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
  have him : box w L = (EuclideanSpace.equiv (Fin 2) ℝ).symm '' S := by
    ext p
    simp only [box, S, Set.mem_image, Set.mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
    change (0 ≤ p 0 ∧ p 0 ≤ w ∧ 0 ≤ p 1 ∧ p 1 ≤ L) ↔ _
    constructor
    · intro hp
      refine ⟨fun i => p i, ⟨⟨hp.1, hp.2.1⟩, ⟨hp.2.2.1, hp.2.2.2⟩⟩, ?_⟩
      ext i; fin_cases i <;> rfl
    · rintro ⟨f, hf, rfl⟩
      exact ⟨hf.1.1, hf.1.2, hf.2.1, hf.2.2⟩
  rw [him]
  exact hS.image (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

private lemma box_interior_nonempty {w L : ℝ} (hw : 0 < w) (hL : 0 < L) :
    (interior (box w L)).Nonempty := by
  have h0 := plane_coord_continuous 0
  have h1 := plane_coord_continuous 1
  let U : Set Plane := {p | 0 < p 0} ∩ ({p | p 0 < w} ∩ ({p | 0 < p 1} ∩ {p | p 1 < L}))
  have hU : IsOpen U :=
    (isOpen_lt continuous_const h0).inter
      ((isOpen_lt h0 continuous_const).inter
        ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)))
  have hsub : U ⊆ box w L := fun p ⟨a, b, c, d⟩ => ⟨a.le, b.le, c.le, d.le⟩
  refine ⟨pt (w / 2) (L / 2), interior_maximal hsub hU ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [pt_apply0, pt_apply1] <;> linarith

private lemma box_volume {w L : ℝ} (hw : 0 ≤ w) (hL : 0 ≤ L) :
    (volume (box w L)).toReal = w * L := by
  let S : Set (Fin 2 → ℝ) := Set.univ.pi ![Set.Icc 0 w, Set.Icc 0 L]
  have hpre : box w L = WithLp.ofLp ⁻¹' S := by
    ext p
    simp only [box, S, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
    change (0 ≤ p 0 ∧ p 0 ≤ w ∧ 0 ≤ p 1 ∧ p 1 ≤ L) ↔ _
    tauto
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Icc
  have hvol : volume (box w L) = volume S := by
    rw [hpre]
    exact (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hS.nullMeasurableSet
  rw [hvol, show (volume : Measure (Fin 2 → ℝ)) = Measure.pi (fun _ => volume) from rfl,
    Measure.pi_pi]
  simp [S, Fin.prod_univ_two, Real.volume_Icc, sub_zero, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hw, ENNReal.toReal_ofReal hL]

private structure StripFold (w L : ℝ) where
  toFun : Plane → Space
  isFold : Fold (box w L) toFun

private noncomputable def castFold {w L L' : ℝ} (h : L = L') (F : StripFold w L) : StripFold w L' :=
  ⟨F.toFun, h ▸ F.isFold⟩

private lemma halfplane_isClosed_sub {w L : ℝ} (c₀ c₁ r : ℝ) :
    IsClosed {p : Plane | p ∈ box w L ∧ c₀ * p 0 + c₁ * p 1 ≤ r} := by
  have h0 := plane_coord_continuous 0
  have h1 := plane_coord_continuous 1
  change IsClosed (box w L ∩ {p : Plane | c₀ * p 0 + c₁ * p 1 ≤ r})
  exact box_isClosed.inter (isClosed_le ((continuous_const.mul h0).add (continuous_const.mul h1))
    continuous_const)

private lemma halfplane_convex_sub {w L : ℝ} (c₀ c₁ r : ℝ) :
    Convex ℝ {p : Plane | p ∈ box w L ∧ c₀ * p 0 + c₁ * p 1 ≤ r} := by
  intro x hx y hy a b ha hb hab
  refine ⟨box_convex hx.1 hy.1 ha hb hab, ?_⟩
  have hc0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  have hc1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
  rw [hc0, hc1]
  have hxy := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
  have hring : c₀ * (a * x 0 + b * y 0) + c₁ * (a * x 1 + b * y 1) =
      a * (c₀ * x 0 + c₁ * x 1) + b * (c₀ * y 0 + c₁ * y 1) := by ring
  have hr : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
  linarith

private noncomputable def mkFold2 {w L : ℝ} (g f₁ f₂ : Plane → Space)
    (C₁ C₂ : Set Plane) (hc₁ : IsClosed C₁) (hv₁ : Convex ℝ C₁)
    (hc₂ : IsClosed C₂) (hv₂ : Convex ℝ C₂) (hcov : box w L = C₁ ∪ C₂)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (heq₁ : ∀ p ∈ C₁, g p = f₁ p) (heq₂ : ∀ p ∈ C₂, g p = f₂ p)
    (hd₁ : ∀ x ∈ C₁, ∀ y ∈ C₁, dist (f₁ x) (f₁ y) = dist x y)
    (hd₂ : ∀ x ∈ C₂, ∀ y ∈ C₂, dist (f₂ x) (f₂ y) = dist x y) :
    StripFold w L :=
  ⟨g, by
    have hcont₁ : ContinuousOn g C₁ := hf₁.continuousOn.congr heq₁
    have hcont₂ : ContinuousOn g C₂ := hf₂.continuousOn.congr heq₂
    have hcont : ContinuousOn g (box w L) := by
      rw [hcov]
      exact hcont₁.union_of_isClosed hcont₂ hc₁ hc₂
    classical
    refine ⟨hcont, {C₁, C₂}, ?_, ?_⟩
    · ext p
      simp [hcov]
    · intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · refine ⟨hc₁, hv₁, fun x hx y hy => ?_⟩
        rw [heq₁ x hx, heq₁ y hy]; exact hd₁ x hx y hy
      · refine ⟨hc₂, hv₂, fun x hx y hy => ?_⟩
        rw [heq₂ x hx, heq₂ y hy]; exact hd₂ x hx y hy⟩

private noncomputable def mkFold3 {w L : ℝ} (g f₁ f₂ f₃ : Plane → Space)
    (C₁ C₂ C₃ : Set Plane) (hc₁ : IsClosed C₁) (hv₁ : Convex ℝ C₁)
    (hc₂ : IsClosed C₂) (hv₂ : Convex ℝ C₂) (hc₃ : IsClosed C₃) (hv₃ : Convex ℝ C₃)
    (hcov : box w L = C₁ ∪ C₂ ∪ C₃)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃)
    (heq₁ : ∀ p ∈ C₁, g p = f₁ p) (heq₂ : ∀ p ∈ C₂, g p = f₂ p) (heq₃ : ∀ p ∈ C₃, g p = f₃ p)
    (hd₁ : ∀ x ∈ C₁, ∀ y ∈ C₁, dist (f₁ x) (f₁ y) = dist x y)
    (hd₂ : ∀ x ∈ C₂, ∀ y ∈ C₂, dist (f₂ x) (f₂ y) = dist x y)
    (hd₃ : ∀ x ∈ C₃, ∀ y ∈ C₃, dist (f₃ x) (f₃ y) = dist x y) :
    StripFold w L :=
  ⟨g, by
    have hcont₁ : ContinuousOn g C₁ := hf₁.continuousOn.congr heq₁
    have hcont₂ : ContinuousOn g C₂ := hf₂.continuousOn.congr heq₂
    have hcont₃ : ContinuousOn g C₃ := hf₃.continuousOn.congr heq₃
    have hcont : ContinuousOn g (box w L) := by
      rw [hcov]
      exact (hcont₁.union_of_isClosed hcont₂ hc₁ hc₂).union_of_isClosed hcont₃ (hc₁.union hc₂) hc₃
    classical
    refine ⟨hcont, {C₁, C₂, C₃}, ?_, ?_⟩
    · ext p
      simp [hcov, or_assoc]
    · intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · refine ⟨hc₁, hv₁, fun x hx y hy => ?_⟩
        rw [heq₁ x hx, heq₁ y hy]; exact hd₁ x hx y hy
      · refine ⟨hc₂, hv₂, fun x hx y hy => ?_⟩
        rw [heq₂ x hx, heq₂ y hy]; exact hd₂ x hx y hy
      · refine ⟨hc₃, hv₃, fun x hx y hy => ?_⟩
        rw [heq₃ x hx, heq₃ y hy]; exact hd₃ x hx y hy⟩

private noncomputable def mkFold4 {w L : ℝ} (g f₁ f₂ f₃ f₄ : Plane → Space)
    (C₁ C₂ C₃ C₄ : Set Plane) (hc₁ : IsClosed C₁) (hv₁ : Convex ℝ C₁)
    (hc₂ : IsClosed C₂) (hv₂ : Convex ℝ C₂) (hc₃ : IsClosed C₃) (hv₃ : Convex ℝ C₃)
    (hc₄ : IsClosed C₄) (hv₄ : Convex ℝ C₄) (hcov : box w L = C₁ ∪ C₂ ∪ C₃ ∪ C₄)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃) (hf₄ : Continuous f₄)
    (heq₁ : ∀ p ∈ C₁, g p = f₁ p) (heq₂ : ∀ p ∈ C₂, g p = f₂ p)
    (heq₃ : ∀ p ∈ C₃, g p = f₃ p) (heq₄ : ∀ p ∈ C₄, g p = f₄ p)
    (hd₁ : ∀ x ∈ C₁, ∀ y ∈ C₁, dist (f₁ x) (f₁ y) = dist x y)
    (hd₂ : ∀ x ∈ C₂, ∀ y ∈ C₂, dist (f₂ x) (f₂ y) = dist x y)
    (hd₃ : ∀ x ∈ C₃, ∀ y ∈ C₃, dist (f₃ x) (f₃ y) = dist x y)
    (hd₄ : ∀ x ∈ C₄, ∀ y ∈ C₄, dist (f₄ x) (f₄ y) = dist x y) :
    StripFold w L :=
  ⟨g, by
    have hcont₁ : ContinuousOn g C₁ := hf₁.continuousOn.congr heq₁
    have hcont₂ : ContinuousOn g C₂ := hf₂.continuousOn.congr heq₂
    have hcont₃ : ContinuousOn g C₃ := hf₃.continuousOn.congr heq₃
    have hcont₄ : ContinuousOn g C₄ := hf₄.continuousOn.congr heq₄
    have hcont : ContinuousOn g (box w L) := by
      rw [hcov]
      exact ((hcont₁.union_of_isClosed hcont₂ hc₁ hc₂).union_of_isClosed hcont₃
        (hc₁.union hc₂) hc₃).union_of_isClosed hcont₄ ((hc₁.union hc₂).union hc₃) hc₄
    classical
    refine ⟨hcont, {C₁, C₂, C₃, C₄}, ?_, ?_⟩
    · ext p
      simp [hcov, or_assoc]
    · intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl | rfl
      · refine ⟨hc₁, hv₁, fun x hx y hy => ?_⟩
        rw [heq₁ x hx, heq₁ y hy]; exact hd₁ x hx y hy
      · refine ⟨hc₂, hv₂, fun x hx y hy => ?_⟩
        rw [heq₂ x hx, heq₂ y hy]; exact hd₂ x hx y hy
      · refine ⟨hc₃, hv₃, fun x hx y hy => ?_⟩
        rw [heq₃ x hx, heq₃ y hy]; exact hd₃ x hx y hy
      · refine ⟨hc₄, hv₄, fun x hx y hy => ?_⟩
        rw [heq₄ x hx, heq₄ y hy]; exact hd₄ x hx y hy⟩

private noncomputable def straightFold {w L : ℝ} (o u v : Space) (h : OrthoPair u v) :
    StripFold w L :=
  ⟨fun p => o + p 0 • v + p 1 • u, by
    have h0 := plane_coord_continuous 0
    have h1 := plane_coord_continuous 1
    have hcont : Continuous fun p : Plane => o + p 0 • v + p 1 • u :=
      ((continuous_const.add (h0.smul continuous_const)).add (h1.smul continuous_const))
    refine ⟨hcont.continuousOn, {box w L}, by simp, ?_⟩
    intro C hC
    simp only [Finset.mem_singleton] at hC
    subst C
    refine ⟨box_isClosed, box_convex, fun x _ y _ => ?_⟩
    simpa using dist_frame o u v h 1 1 (by norm_num) (by norm_num) x y⟩

private lemma straightFold_apply {w L : ℝ} (o u v : Space) (h : OrthoPair u v) (p : Plane) :
    (straightFold (w := w) (L := L) o u v h).toFun p = o + p 0 • v + p 1 • u := rfl

noncomputable def composeFun (L₁ : ℝ) (f₁ f₂ : Plane → Space) (p : Plane) : Space :=
  if p 1 ≤ L₁ then f₁ p else f₂ (pt (p 0) (p 1 - L₁))

private noncomputable def composeFold {w L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (F₁ : StripFold w L₁) (F₂ : StripFold w L₂)
    (hjoin : ∀ x ∈ Set.Icc 0 w, F₁.toFun (pt x L₁) = F₂.toFun (pt x 0)) :
    StripFold w (L₁ + L₂) :=
  ⟨composeFun L₁ F₁.toFun F₂.toFun, by
    let shift : Plane → Plane := fun p => pt (p 0) (p 1 - L₁)
    let box₂ : Set Plane := {p | 0 ≤ p 0 ∧ p 0 ≤ w ∧ L₁ ≤ p 1 ∧ p 1 ≤ L₁ + L₂}
    let g := composeFun L₁ F₁.toFun F₂.toFun
    have h0 := plane_coord_continuous 0
    have h1 := plane_coord_continuous 1
    have hcont_shift : Continuous shift :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> [exact h0; exact h1.sub continuous_const])
    have hbox₂_closed : IsClosed box₂ := by
      change IsClosed ({p : Plane | 0 ≤ p 0} ∩
        ({p : Plane | p 0 ≤ w} ∩ ({p : Plane | L₁ ≤ p 1} ∩ {p : Plane | p 1 ≤ L₁ + L₂})))
      exact (isClosed_le continuous_const h0).inter
        ((isClosed_le h0 continuous_const).inter
          ((isClosed_le continuous_const h1).inter (isClosed_le h1 continuous_const)))
    have hbox₂_conv : Convex ℝ box₂ := by
      intro x hx y hy a b ha hb hab
      rcases hx with ⟨hx0, hxw, hx1, hxL⟩
      rcases hy with ⟨hy0, hyw, hy1, hyL⟩
      have hc0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
      have hc1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hc0]; nlinarith
      · rw [hc0]; nlinarith
      · rw [hc1]; nlinarith
      · rw [hc1]; nlinarith
    have hbox_eq : box w (L₁ + L₂) = box w L₁ ∪ box₂ := by
      ext p
      change (0 ≤ p 0 ∧ p 0 ≤ w ∧ 0 ≤ p 1 ∧ p 1 ≤ L₁ + L₂) ↔
        (0 ≤ p 0 ∧ p 0 ≤ w ∧ 0 ≤ p 1 ∧ p 1 ≤ L₁) ∨ (0 ≤ p 0 ∧ p 0 ≤ w ∧ L₁ ≤ p 1 ∧ p 1 ≤ L₁ + L₂)
      constructor
      · rintro ⟨h0p, hwp, h1p, hLp⟩
        by_cases hle : p 1 ≤ L₁
        · exact Or.inl ⟨h0p, hwp, h1p, hle⟩
        · exact Or.inr ⟨h0p, hwp, le_of_not_ge hle, hLp⟩
      · rintro (⟨h0p, hwp, h1p, hle⟩ | ⟨h0p, hwp, h1p, hLp⟩)
        · exact ⟨h0p, hwp, h1p, hle.trans (le_add_of_nonneg_right hL₂)⟩
        · exact ⟨h0p, hwp, hL₁.trans h1p, hLp⟩
    have hcont₁ : ContinuousOn g (box w L₁) := by
      refine F₁.isFold.1.congr fun p hp => ?_
      simp [g, composeFun, hp.2.2.2]
    have hcont₂ : ContinuousOn g box₂ := by
      have hmaps : MapsTo shift box₂ (box w L₂) := by
        intro p ⟨h0p, hwp, h1p, hLp⟩
        simp [shift, box, pt_apply0, pt_apply1]
        exact ⟨h0p, hwp, by linarith, by linarith⟩
      refine (F₂.isFold.1.comp hcont_shift.continuousOn hmaps).congr fun p hp => ?_
      by_cases hle : p 1 ≤ L₁
      · have hp1 : p 1 = L₁ := le_antisymm hle hp.2.2.1
        have hjoin_p := hjoin (p 0) ⟨hp.1, hp.2.1⟩
        have heq : pt (p 0) L₁ = p := by rw [← hp1, pt_coord]
        have hsheq : shift p = pt (p 0) 0 := by simp [shift, hp1]
        calc
          g p = F₁.toFun p := if_pos hle
          _ = F₁.toFun (pt (p 0) L₁) := by rw [heq]
          _ = F₂.toFun (pt (p 0) 0) := hjoin_p
          _ = F₂.toFun (shift p) := by rw [hsheq]
      · simp [g, composeFun, shift, hle]
    have hcont : ContinuousOn g (box w (L₁ + L₂)) := by
      rw [hbox_eq]
      exact hcont₁.union_of_isClosed hcont₂ box_isClosed hbox₂_closed
    rcases F₁.isFold.2 with ⟨P₁, hP₁cov, hP₁⟩
    rcases F₂.isFold.2 with ⟨P₂, hP₂cov, hP₂⟩
    classical
    let Q₁ := P₁.image (fun C => C ∩ box w L₁)
    let Q₂ := P₂.image (fun C => shift ⁻¹' C ∩ box₂)
    refine ⟨hcont, Q₁ ∪ Q₂, ?_, ?_⟩
    · rw [hbox_eq]
      ext p
      constructor
      · rintro (hp | hp)
        · have hpin : p ∈ ⋃ C ∈ P₁, C := hP₁cov ▸ hp
          rcases Set.mem_iUnion₂.mp hpin with ⟨C, hCP, hpC⟩
          exact Set.mem_iUnion₂.mpr
            ⟨C ∩ box w L₁, Finset.mem_union_left Q₂ (Finset.mem_image_of_mem _ hCP), hpC, hp⟩
        · have hsp : shift p ∈ box w L₂ := by
            simp [shift, box, pt_apply0, pt_apply1]
            exact ⟨hp.1, hp.2.1, by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
          have hspin : shift p ∈ ⋃ C ∈ P₂, C := hP₂cov ▸ hsp
          rcases Set.mem_iUnion₂.mp hspin with ⟨C, hCP, hpC⟩
          exact Set.mem_iUnion₂.mpr
            ⟨shift ⁻¹' C ∩ box₂, Finset.mem_union_right Q₁ (Finset.mem_image_of_mem _ hCP), hpC, hp⟩
      · intro hD
        rcases Set.mem_iUnion₂.mp hD with ⟨D, hDmem, hpD⟩
        rcases Finset.mem_union.mp hDmem with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨C, _, rfl⟩
          exact Or.inl hpD.2
        · rcases Finset.mem_image.mp h2 with ⟨C, _, rfl⟩
          exact Or.inr hpD.2
    · intro D hD
      rcases Finset.mem_union.mp hD with hD1 | hD2
      · rcases Finset.mem_image.mp hD1 with ⟨C, hCP, rfl⟩
        rcases hP₁ C hCP with ⟨hCcl, hCcv, hCdist⟩
        refine ⟨hCcl.inter box_isClosed, hCcv.inter box_convex, fun x hx y hy => ?_⟩
        have hx1 : x 1 ≤ L₁ := hx.2.2.2.2
        have hy1 : y 1 ≤ L₁ := hy.2.2.2.2
        simp only [g, composeFun, hx1, hy1, ↓reduceIte]
        exact hCdist x hx.1 y hy.1
      · rcases Finset.mem_image.mp hD2 with ⟨C, hCP, rfl⟩
        rcases hP₂ C hCP with ⟨hCcl, hCcv, hCdist⟩
        have hcv : Convex ℝ (shift ⁻¹' C ∩ box₂) := by
          refine Convex.inter ?_ hbox₂_conv
          intro x hx y hy a b ha hb hab
          have hs : shift (a • x + b • y) = a • shift x + b • shift y := by
            ext i
            fin_cases i
            · simp [shift, pt_apply0]
            · calc
                (shift (a • x + b • y)) 1 = a * x 1 + b * y 1 - L₁ := by simp [shift, pt_apply1]
                _ = a * x 1 + b * y 1 - (a + b) * L₁ := by rw [hab, one_mul]
                _ = a * (x 1 - L₁) + b * (y 1 - L₁) := by ring
                _ = (a • shift x + b • shift y) 1 := by simp [shift, pt_apply1]
          rw [Set.mem_preimage, hs]
          exact hCcv hx hy ha hb hab
        refine ⟨(hCcl.preimage hcont_shift).inter hbox₂_closed, hcv, fun x hx y hy => ?_⟩
        have hg_eq : ∀ z ∈ shift ⁻¹' C ∩ box₂, g z = F₂.toFun (shift z) := by
          intro z hz
          by_cases hle : z 1 ≤ L₁
          · have hz1 : z 1 = L₁ := le_antisymm hle hz.2.2.2.1
            have heq : pt (z 0) L₁ = z := by rw [← hz1, pt_coord]
            have hsheq : shift z = pt (z 0) 0 := by simp [shift, hz1]
            calc
              g z = F₁.toFun z := if_pos hle
              _ = F₁.toFun (pt (z 0) L₁) := by rw [heq]
              _ = F₂.toFun (pt (z 0) 0) := hjoin (z 0) ⟨hz.2.1, hz.2.2.1⟩
              _ = F₂.toFun (shift z) := by rw [hsheq]
          · simp [g, composeFun, shift, hle]
        change dist (g x) (g y) = dist x y
        rw [hg_eq x hx, hg_eq y hy, hCdist (shift x) hx.1 (shift y) hy.1]
        rw [dist_plane_eq, dist_plane_eq]
        simp [shift, pt_apply0, pt_apply1]⟩

private lemma composeFold_left {w L₁ L₂ : ℝ} {hL₁ : 0 ≤ L₁} {hL₂ : 0 ≤ L₂}
    {F₁ : StripFold w L₁} {F₂ : StripFold w L₂}
    {hjoin : ∀ x ∈ Set.Icc 0 w, F₁.toFun (pt x L₁) = F₂.toFun (pt x 0)}
    {x t : ℝ} (ht : t ≤ L₁) :
    (composeFold hL₁ hL₂ F₁ F₂ hjoin).toFun (pt x t) = F₁.toFun (pt x t) := by
  simp [composeFold, composeFun, pt_apply1, ht]

private lemma composeFold_right {w L₁ L₂ : ℝ} {hL₁ : 0 ≤ L₁} {hL₂ : 0 ≤ L₂}
    {F₁ : StripFold w L₁} {F₂ : StripFold w L₂}
    {hjoin : ∀ x ∈ Set.Icc 0 w, F₁.toFun (pt x L₁) = F₂.toFun (pt x 0)}
    {x t : ℝ} (hx : x ∈ Set.Icc 0 w) (ht0 : 0 ≤ t) :
    (composeFold hL₁ hL₂ F₁ F₂ hjoin).toFun (pt x (L₁ + t)) = F₂.toFun (pt x t) := by
  by_cases h : t = 0
  · subst h
    simp [composeFold, composeFun, pt_apply1, hjoin x hx]
  · have hgt : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
    have hnot : ¬ L₁ + t ≤ L₁ := by linarith
    simp [composeFold, composeFun, pt_apply0, pt_apply1, hnot]

noncomputable def sliceFun (a : ℝ) (f : Plane → Space) (p : Plane) : Space :=
  f (pt (p 0) (p 1 + a))

private noncomputable def sliceFold {w L a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L)
    (F : StripFold w L) : StripFold w (b - a) :=
  ⟨sliceFun a F.toFun, by
    let shift : Plane → Plane := fun p => pt (p 0) (p 1 + a)
    have h0 := plane_coord_continuous 0
    have h1 := plane_coord_continuous 1
    have hcont_shift : Continuous shift :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
        (continuous_pi fun i => by fin_cases i <;> [exact h0; exact h1.add continuous_const])
    have hmaps : MapsTo shift (box w (b - a)) (box w L) := by
      intro p ⟨h0p, hwp, h1p, hba⟩
      simp [shift, box, pt_apply0, pt_apply1]
      exact ⟨h0p, hwp, by linarith, by linarith⟩
    have hcont : ContinuousOn (sliceFun a F.toFun) (box w (b - a)) :=
      F.isFold.1.comp hcont_shift.continuousOn hmaps
    rcases F.isFold.2 with ⟨P, hPcov, hP⟩
    classical
    refine ⟨hcont, P.image (fun C => shift ⁻¹' C ∩ box w (b - a)), ?_, ?_⟩
    · ext p
      simp only [Set.mem_iUnion, Finset.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hp
        have hpin : shift p ∈ ⋃ C ∈ P, C := hPcov ▸ hmaps hp
        rcases Set.mem_iUnion₂.mp hpin with ⟨C, hCP, hpC⟩
        exact ⟨shift ⁻¹' C ∩ box w (b - a), ⟨C, hCP, rfl⟩, hpC, hp⟩
      · rintro ⟨D, ⟨C, _, rfl⟩, hpD⟩
        exact hpD.2
    · intro D hD
      rcases Finset.mem_image.mp hD with ⟨C, hCP, rfl⟩
      rcases hP C hCP with ⟨hCcl, hCcv, hCdist⟩
      have hcv : Convex ℝ (shift ⁻¹' C ∩ box w (b - a)) := by
        refine Convex.inter ?_ box_convex
        intro x hx y hy u v hu hv huv
        have hs : shift (u • x + v • y) = u • shift x + v • shift y := by
          ext i
          fin_cases i
          · simp [shift, pt_apply0]
          · calc
              (shift (u • x + v • y)) 1 = u * x 1 + v * y 1 + a := by simp [shift, pt_apply1]
              _ = u * x 1 + v * y 1 + (u + v) * a := by rw [huv, one_mul]
              _ = u * (x 1 + a) + v * (y 1 + a) := by ring
              _ = (u • shift x + v • shift y) 1 := by simp [shift, pt_apply1]
        rw [Set.mem_preimage, hs]
        exact hCcv hx hy hu hv huv
      refine ⟨(hCcl.preimage hcont_shift).inter box_isClosed, hcv, fun x hx y hy => ?_⟩
      change dist (F.toFun (shift x)) (F.toFun (shift y)) = dist x y
      rw [hCdist (shift x) hx.1 (shift y) hy.1, dist_plane_eq, dist_plane_eq]
      simp [shift, pt_apply0, pt_apply1]⟩

/-! ## Elementary Corner & Shift Blocks -/

private lemma frame_congr {o u v : Space} {a b c d : ℝ} (h1 : a = c) (h2 : b = d) :
    o + a • v + b • u = o + c • v + d • u := by rw [h1, h2]

noncomputable def turn90Fun (o u v : Space) (p : Plane) : Space :=
  if p 1 ≤ p 0 then affMap o u v 1 1 0 0 p else swapMap o u v 1 1 0 0 p

private noncomputable def turn90Fold (w : ℝ) (o u v : Space) (h : OrthoPair u v) :
    StripFold w w :=
  mkFold2 (turn90Fun o u v) (affMap o u v 1 1 0 0) (swapMap o u v 1 1 0 0)
    {p ∈ box w w | (-1) * p 0 + 1 * p 1 ≤ 0}
    {p ∈ box w w | 1 * p 0 + (-1) * p 1 ≤ 0}
    (halfplane_isClosed_sub (-1) 1 0) (halfplane_convex_sub (-1) 1 0)
    (halfplane_isClosed_sub 1 (-1) 0) (halfplane_convex_sub 1 (-1) 0)
    (by
      ext p
      simp only [Set.mem_union, Set.mem_setOf_eq]
      constructor
      · intro hp
        rcases le_total (p 1) (p 0) with hle | hle
        · exact Or.inl ⟨hp, by linarith⟩
        · exact Or.inr ⟨hp, by linarith⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp)
    (affMap_continuous o u v 1 1 0 0) (swapMap_continuous o u v 1 1 0 0)
    (fun p hp => by simp [turn90Fun, show p 1 ≤ p 0 by linarith [hp.2]])
    (fun p hp => by
      by_cases hle : p 1 ≤ p 0
      · have heq : p 1 = p 0 := by linarith [hp.2]
        simp [turn90Fun, hle, affMap, swapMap, heq]
      · simp [turn90Fun, hle])
    (fun x _ y _ => affMap_dist o u v h 1 1 0 0 (by norm_num) (by norm_num) x y)
    (fun x _ y _ => swapMap_dist o u v h 1 1 0 0 (by norm_num) (by norm_num) x y)

private lemma turn90Fold_start {w : ℝ} (o u v : Space) (h : OrthoPair u v) {x : ℝ} (hx : 0 ≤ x) :
    (turn90Fold w o u v h).toFun (pt x 0) = o + x • v := by
  dsimp only [turn90Fold, mkFold2]
  simp [turn90Fun, affMap, pt_apply0, pt_apply1, hx]

private lemma turn90Fold_end {w : ℝ} (o u v : Space) (h : OrthoPair u v) {x : ℝ} (hx : x ≤ w) :
    (turn90Fold w o u v h).toFun (pt x w) = (o + w • v) + x • u := by
  dsimp only [turn90Fold, mkFold2]
  by_cases hle : w ≤ x
  · have heq : w = x := le_antisymm hle hx
    simp [turn90Fun, affMap, pt_apply0, pt_apply1, hle, heq]
  · simp [turn90Fun, swapMap, pt_apply0, pt_apply1, hle]

noncomputable def shiftPlusFun (w : ℝ) (o u v : Space) (p : Plane) : Space :=
  if p 1 ≤ p 0 then affMap o u v 1 1 0 0 p
  else if p 1 ≤ 2 * w then swapMap o u v 1 1 0 0 p
  else if p 0 + p 1 ≤ 3 * w then swapMap o u v (-1) 1 (4 * w) 0 p
  else affMap o u v 1 (-1) w (3 * w) p

private noncomputable def shiftPlusFold (w : ℝ) (hw : 0 ≤ w) (o u v : Space) (h : OrthoPair u v) :
    StripFold w (3 * w) :=
  let C₁ := {p ∈ box w (3 * w) | (-1) * p 0 + 1 * p 1 ≤ 0}
  let C₂ := {p ∈ box w (3 * w) | 1 * p 0 + (-1) * p 1 ≤ 0} ∩
    {p ∈ box w (3 * w) | 0 * p 0 + 1 * p 1 ≤ 2 * w}
  let C₃ := {p ∈ box w (3 * w) | 0 * p 0 + (-1) * p 1 ≤ -(2 * w)} ∩
    {p ∈ box w (3 * w) | 1 * p 0 + 1 * p 1 ≤ 3 * w}
  let C₄ := {p ∈ box w (3 * w) | (-1) * p 0 + (-1) * p 1 ≤ -(3 * w)}
  mkFold4 (shiftPlusFun w o u v)
    (affMap o u v 1 1 0 0) (swapMap o u v 1 1 0 0)
    (swapMap o u v (-1) 1 (4 * w) 0) (affMap o u v 1 (-1) w (3 * w))
    C₁ C₂ C₃ C₄
    (halfplane_isClosed_sub (-1) 1 0) (halfplane_convex_sub (-1) 1 0)
    ((halfplane_isClosed_sub 1 (-1) 0).inter (halfplane_isClosed_sub 0 1 (2 * w)))
    ((halfplane_convex_sub 1 (-1) 0).inter (halfplane_convex_sub 0 1 (2 * w)))
    ((halfplane_isClosed_sub 0 (-1) (-(2 * w))).inter (halfplane_isClosed_sub 1 1 (3 * w)))
    ((halfplane_convex_sub 0 (-1) (-(2 * w))).inter (halfplane_convex_sub 1 1 (3 * w)))
    (halfplane_isClosed_sub (-1) (-1) (-(3 * w))) (halfplane_convex_sub (-1) (-1) (-(3 * w)))
    (by
      ext p
      simp only [C₁, C₂, C₃, C₄, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro hp
        by_cases h1 : p 1 ≤ p 0
        · exact Or.inl (Or.inl (Or.inl ⟨hp, by linarith⟩))
        · by_cases h2 : p 1 ≤ 2 * w
          · exact Or.inl (Or.inl (Or.inr ⟨⟨hp, by linarith⟩, ⟨hp, by linarith⟩⟩))
          · by_cases h3 : p 0 + p 1 ≤ 3 * w
            · exact Or.inl (Or.inr ⟨⟨hp, by linarith⟩, ⟨hp, by linarith⟩⟩)
            · exact Or.inr ⟨hp, by linarith⟩
      · rintro (((⟨hp, _⟩ | ⟨⟨hp, _⟩, _⟩) | ⟨⟨hp, _⟩, _⟩) | ⟨hp, _⟩) <;> exact hp)
    (affMap_continuous o u v 1 1 0 0) (swapMap_continuous o u v 1 1 0 0)
    (swapMap_continuous o u v (-1) 1 (4 * w) 0) (affMap_continuous o u v 1 (-1) w (3 * w))
    (fun p hp => by simp [shiftPlusFun, show p 1 ≤ p 0 by linarith [hp.2]])
    (fun p hp => by
      have h2w : p 1 ≤ 2 * w := by linarith [hp.2.2]
      by_cases h1 : p 1 ≤ p 0
      · have heq : p 1 = p 0 := by linarith [hp.1.2]
        simp [shiftPlusFun, h1, affMap, swapMap, heq]
      · simp [shiftPlusFun, h1, h2w])
    (fun p hp => by
      rcases hp.1.1 with ⟨hx0, hxw, ht0, htL⟩
      have h2w : 2 * w ≤ p 1 := by linarith [hp.1.2]
      have h3w : p 0 + p 1 ≤ 3 * w := by linarith [hp.2.2]
      simp only [shiftPlusFun]
      split_ifs with h1 h2
      · simp only [affMap, swapMap]
        exact frame_congr (by linarith) (by linarith)
      · have heq : p 1 = 2 * w := le_antisymm h2 h2w
        simp only [swapMap]
        exact frame_congr (by linarith) (by linarith)
      · rfl)
    (fun p hp => by
      rcases hp.1 with ⟨hx0, hxw, ht0, htL⟩
      have h3w : 3 * w ≤ p 0 + p 1 := by linarith [hp.2]
      simp only [shiftPlusFun]
      split_ifs with h1 h2 h3
      · simp only [affMap]
        exact frame_congr (by linarith) (by linarith)
      · simp only [swapMap, affMap]
        exact frame_congr (by linarith) (by linarith)
      · simp only [swapMap, affMap]
        exact frame_congr (by linarith) (by linarith)
      · rfl)
    (fun x _ y _ => affMap_dist o u v h 1 1 0 0 (by norm_num) (by norm_num) x y)
    (fun x _ y _ => swapMap_dist o u v h 1 1 0 0 (by norm_num) (by norm_num) x y)
    (fun x _ y _ => swapMap_dist o u v h (-1) 1 (4 * w) 0 (by norm_num) (by norm_num) x y)
    (fun x _ y _ => affMap_dist o u v h 1 (-1) w (3 * w) (by norm_num) (by norm_num) x y)

private lemma shiftPlusFold_start {w : ℝ} (hw : 0 ≤ w) (o u v : Space) (h : OrthoPair u v)
    {x : ℝ} (hx : 0 ≤ x) :
    (shiftPlusFold w hw o u v h).toFun (pt x 0) = o + x • v := by
  dsimp only [shiftPlusFold, mkFold4]
  simp [shiftPlusFun, affMap, pt_apply0, pt_apply1, hx]

private lemma shiftPlusFold_end {w : ℝ} (hw : 0 ≤ w) (o u v : Space) (h : OrthoPair u v)
    {x : ℝ} (hx0 : 0 ≤ x) (hxw : x ≤ w) :
    (shiftPlusFold w hw o u v h).toFun (pt x (3 * w)) = (o + w • v) + x • v := by
  dsimp only [shiftPlusFold, mkFold4, shiftPlusFun]
  by_cases h1 : (pt x (3 * w)) 1 ≤ (pt x (3 * w)) 0
  · rw [if_pos h1]
    simp only [pt_apply0, pt_apply1] at h1
    have hw0 : w = 0 := by linarith
    have hx : x = 0 := by linarith
    simp [affMap, hx, hw0, pt_apply0, pt_apply1]
  · rw [if_neg h1]
    by_cases h2 : (pt x (3 * w)) 1 ≤ 2 * w
    · rw [if_pos h2]
      simp only [pt_apply0, pt_apply1] at h1 h2
      have hw0 : w = 0 := by linarith
      exfalso; linarith
    · rw [if_neg h2]
      by_cases h3 : (pt x (3 * w)) 0 + (pt x (3 * w)) 1 ≤ 3 * w
      · rw [if_pos h3]
        simp only [pt_apply0, pt_apply1] at h3
        have hx : x = 0 := by linarith
        simp only [swapMap, pt_apply0, pt_apply1, hx]
        rw [show -1 * (3 * w) + 4 * w = w by ring, show (1 : ℝ) * 0 + 0 = 0 by ring,
          zero_smul, add_zero, zero_smul, add_zero]
      · rw [if_neg h3]
        simp only [affMap, pt_apply0, pt_apply1]
        rw [show 1 * x + w = w + x by ring, show -1 * (3 * w) + 3 * w = 0 by ring,
          zero_smul, add_zero, add_smul, ← add_assoc]

noncomputable def uturnLFun (w : ℝ) (o u v : Space) (p : Plane) : Space :=
  if p 1 ≤ p 0 then affMap o u v 1 1 0 0 p
  else if p 0 + p 1 ≤ 2 * w then swapMap o u v 1 1 0 0 p
  else affMap o u v (-1) (-1) (2 * w) (2 * w) p

private noncomputable def uturnLFold (w : ℝ) (hw : 0 ≤ w) (o u v : Space) (h : OrthoPair u v) :
    StripFold w (2 * w) :=
  let C₁ := {p ∈ box w (2 * w) | (-1) * p 0 + 1 * p 1 ≤ 0}
  let C₂ := {p ∈ box w (2 * w) | 1 * p 0 + (-1) * p 1 ≤ 0} ∩
    {p ∈ box w (2 * w) | 1 * p 0 + 1 * p 1 ≤ 2 * w}
  let C₃ := {p ∈ box w (2 * w) | (-1) * p 0 + (-1) * p 1 ≤ -(2 * w)}
  mkFold3 (uturnLFun w o u v)
    (affMap o u v 1 1 0 0) (swapMap o u v 1 1 0 0) (affMap o u v (-1) (-1) (2 * w) (2 * w))
    C₁ C₂ C₃
    (halfplane_isClosed_sub (-1) 1 0) (halfplane_convex_sub (-1) 1 0)
    ((halfplane_isClosed_sub 1 (-1) 0).inter (halfplane_isClosed_sub 1 1 (2 * w)))
    ((halfplane_convex_sub 1 (-1) 0).inter (halfplane_convex_sub 1 1 (2 * w)))
    (halfplane_isClosed_sub (-1) (-1) (-(2 * w))) (halfplane_convex_sub (-1) (-1) (-(2 * w)))
    (by
      ext p
      simp only [C₁, C₂, C₃, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro hp
        by_cases h1 : p 1 ≤ p 0
        · exact Or.inl (Or.inl ⟨hp, by linarith⟩)
        · by_cases h2 : p 0 + p 1 ≤ 2 * w
          · exact Or.inl (Or.inr ⟨⟨hp, by linarith⟩, ⟨hp, by linarith⟩⟩)
          · exact Or.inr ⟨hp, by linarith⟩
      · rintro ((⟨hp, _⟩ | ⟨⟨hp, _⟩, _⟩) | ⟨hp, _⟩) <;> exact hp)
    (affMap_continuous o u v 1 1 0 0) (swapMap_continuous o u v 1 1 0 0)
    (affMap_continuous o u v (-1) (-1) (2 * w) (2 * w))
    (fun p hp => by simp [uturnLFun, show p 1 ≤ p 0 by linarith [hp.2]])
    (fun p hp => by
      have h2w : p 0 + p 1 ≤ 2 * w := by linarith [hp.2.2]
      by_cases h1 : p 1 ≤ p 0
      · have heq : p 1 = p 0 := by linarith [hp.1.2]
        simp [uturnLFun, h1, affMap, swapMap, heq]
      · simp [uturnLFun, h1, h2w])
    (fun p hp => by
      rcases hp.1 with ⟨hx0, hxw, ht0, htL⟩
      have h2w : 2 * w ≤ p 0 + p 1 := by linarith [hp.2]
      simp only [uturnLFun]
      split_ifs with h1 h2
      · simp only [affMap]
        exact frame_congr (by linarith) (by linarith)
      · simp only [swapMap, affMap]
        exact frame_congr (by linarith) (by linarith)
      · rfl)
    (fun x _ y _ => affMap_dist o u v h 1 1 0 0 (by norm_num) (by norm_num) x y)
    (fun x _ y _ => swapMap_dist o u v h 1 1 0 0 (by norm_num) (by norm_num) x y)
    (fun x _ y _ => affMap_dist o u v h (-1) (-1) (2 * w) (2 * w) (by norm_num) (by norm_num) x y)

private lemma uturnLFold_start {w : ℝ} (hw : 0 ≤ w) (o u v : Space) (h : OrthoPair u v)
    {x : ℝ} (hx : 0 ≤ x) :
    (uturnLFold w hw o u v h).toFun (pt x 0) = o + x • v := by
  dsimp only [uturnLFold, mkFold3]
  simp [uturnLFun, affMap, pt_apply0, pt_apply1, hx]

private lemma uturnLFold_end {w : ℝ} (hw : 0 ≤ w) (o u v : Space) (h : OrthoPair u v)
    {x : ℝ} (hx0 : 0 ≤ x) (hxw : x ≤ w) :
    (uturnLFold w hw o u v h).toFun (pt x (2 * w)) = (o + (2 * w) • v) + x • (-v) := by
  dsimp only [uturnLFold, mkFold3, uturnLFun]
  by_cases h1 : (pt x (2 * w)) 1 ≤ (pt x (2 * w)) 0
  · rw [if_pos h1]
    simp only [pt_apply0, pt_apply1] at h1
    have hw0 : w = 0 := by linarith
    have hx : x = 0 := by linarith
    simp [affMap, hx, hw0, pt_apply0, pt_apply1]
  · rw [if_neg h1]
    by_cases h2 : (pt x (2 * w)) 0 + (pt x (2 * w)) 1 ≤ 2 * w
    · rw [if_pos h2]
      simp only [pt_apply0, pt_apply1] at h2
      have hx : x = 0 := by linarith
      simp [swapMap, hx, pt_apply0, pt_apply1]
    · rw [if_neg h2]
      simp only [affMap, pt_apply0, pt_apply1]
      rw [show -1 * x + 2 * w = 2 * w + (-x) by ring,
        show -1 * (2 * w) + 2 * w = 0 by ring, zero_smul, add_zero, add_smul, neg_smul,
        ← smul_neg, ← add_assoc]

noncomputable def uturnRFun (w : ℝ) (o u v : Space) (p : Plane) : Space :=
  if p 0 + p 1 ≤ w then affMap o u v (-1) 1 0 0 p
  else if p 1 ≤ w + p 0 then swapMap o u v 1 (-1) (-w) w p
  else affMap o u v 1 (-1) 0 (2 * w) p

private noncomputable def uturnRFold (w : ℝ) (hw : 0 ≤ w) (o u v : Space) (h : OrthoPair u v) :
    StripFold w (2 * w) :=
  let C₁ := {p ∈ box w (2 * w) | 1 * p 0 + 1 * p 1 ≤ w}
  let C₂ := {p ∈ box w (2 * w) | (-1) * p 0 + (-1) * p 1 ≤ -w} ∩
    {p ∈ box w (2 * w) | (-1) * p 0 + 1 * p 1 ≤ w}
  let C₃ := {p ∈ box w (2 * w) | 1 * p 0 + (-1) * p 1 ≤ -w}
  mkFold3 (uturnRFun w o u v)
    (affMap o u v (-1) 1 0 0) (swapMap o u v 1 (-1) (-w) w) (affMap o u v 1 (-1) 0 (2 * w))
    C₁ C₂ C₃
    (halfplane_isClosed_sub 1 1 w) (halfplane_convex_sub 1 1 w)
    ((halfplane_isClosed_sub (-1) (-1) (-w)).inter (halfplane_isClosed_sub (-1) 1 w))
    ((halfplane_convex_sub (-1) (-1) (-w)).inter (halfplane_convex_sub (-1) 1 w))
    (halfplane_isClosed_sub 1 (-1) (-w)) (halfplane_convex_sub 1 (-1) (-w))
    (by
      ext p
      simp only [C₁, C₂, C₃, Set.mem_union, Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor
      · intro hp
        by_cases h1 : p 0 + p 1 ≤ w
        · exact Or.inl (Or.inl ⟨hp, by linarith⟩)
        · by_cases h2 : p 1 ≤ w + p 0
          · exact Or.inl (Or.inr ⟨⟨hp, by linarith⟩, ⟨hp, by linarith⟩⟩)
          · exact Or.inr ⟨hp, by linarith⟩
      · rintro ((⟨hp, _⟩ | ⟨⟨hp, _⟩, _⟩) | ⟨hp, _⟩) <;> exact hp)
    (affMap_continuous o u v (-1) 1 0 0) (swapMap_continuous o u v 1 (-1) (-w) w)
    (affMap_continuous o u v 1 (-1) 0 (2 * w))
    (fun p hp => by simp [uturnRFun, show p 0 + p 1 ≤ w by linarith [hp.2]])
    (fun p hp => by
      have hw1 : w ≤ p 0 + p 1 := by linarith [hp.1.2]
      have hw2 : p 1 ≤ w + p 0 := by linarith [hp.2.2]
      by_cases h1 : p 0 + p 1 ≤ w
      · simp only [uturnRFun, h1, ↓reduceIte, affMap, swapMap]
        exact frame_congr (by linarith) (by linarith)
      · simp [uturnRFun, h1, hw2])
    (fun p hp => by
      rcases hp.1 with ⟨hx0, hxw, ht0, htL⟩
      have hw3 : w + p 0 ≤ p 1 := by linarith [hp.2]
      simp only [uturnRFun]
      split_ifs with h1 h2
      · simp only [affMap]
        exact frame_congr (by linarith) (by linarith)
      · simp only [swapMap, affMap]
        exact frame_congr (by linarith) (by linarith)
      · rfl)
    (fun x _ y _ => affMap_dist o u v h (-1) 1 0 0 (by norm_num) (by norm_num) x y)
    (fun x _ y _ => swapMap_dist o u v h 1 (-1) (-w) w (by norm_num) (by norm_num) x y)
    (fun x _ y _ => affMap_dist o u v h 1 (-1) 0 (2 * w) (by norm_num) (by norm_num) x y)

private lemma uturnRFold_start {w : ℝ} (hw : 0 ≤ w) (o u v : Space) (h : OrthoPair u v)
    {x : ℝ} (hxw : x ≤ w) :
    (uturnRFold w hw o u v h).toFun (pt x 0) = o + x • (-v) := by
  dsimp only [uturnRFold, mkFold3]
  simp [uturnRFun, affMap, pt_apply0, pt_apply1, hxw]

private lemma uturnRFold_end {w : ℝ} (hw : 0 ≤ w) (o u v : Space) (h : OrthoPair u v)
    {x : ℝ} (hx0 : 0 ≤ x) (hxw : x ≤ w) :
    (uturnRFold w hw o u v h).toFun (pt x (2 * w)) = o + x • v := by
  dsimp only [uturnRFold, mkFold3, uturnRFun]
  by_cases h1 : (pt x (2 * w)) 0 + (pt x (2 * w)) 1 ≤ w
  · rw [if_pos h1]
    simp only [pt_apply0, pt_apply1] at h1
    have hw0 : w = 0 := by linarith
    have hx : x = 0 := by linarith
    simp [affMap, hx, hw0, pt_apply0, pt_apply1]
  · rw [if_neg h1]
    by_cases h2 : (pt x (2 * w)) 1 ≤ w + (pt x (2 * w)) 0
    · rw [if_pos h2]
      simp only [pt_apply0, pt_apply1] at h2
      have hx : x = w := by linarith
      simp only [swapMap, pt_apply0, pt_apply1, hx]
      rw [show 1 * (2 * w) + -w = w by ring, show -1 * w + w = 0 by ring, zero_smul, add_zero]
    · rw [if_neg h2]
      simp only [affMap, pt_apply0, pt_apply1]
      rw [show 1 * x + 0 = x by ring, show -1 * (2 * w) + 2 * w = 0 by ring, zero_smul, add_zero]

/-! ## Four-Face Helical Band -/

private noncomputable def loop4Fold (w x0 : ℝ) : StripFold w 4 :=
  let F1 := straightFold (w := w) (L := 1) (vec3 x0 0 0) e1 e0 ortho_e1_e0
  let F2 := straightFold (w := w) (L := 1) (vec3 x0 1 0) e2 e0 ortho_e2_e0
  let F3 := straightFold (w := w) (L := 1) (vec3 x0 1 1) (-e1) e0 (ortho_neg_left ortho_e1_e0)
  let F4 := straightFold (w := w) (L := 1) (vec3 x0 0 1) (-e2) e0 (ortho_neg_left ortho_e2_e0)
  have hj12 : ∀ x ∈ Set.Icc 0 w, F1.toFun (pt x 1) = F2.toFun (pt x 0) := by
    intro x _
    ext i; fin_cases i <;> simp [F1, F2, straightFold_apply, vec3, e0, e1, e2, pt_apply0, pt_apply1]
  let F12 := composeFold zero_le_one zero_le_one F1 F2 hj12
  have hj123 : ∀ x ∈ Set.Icc 0 w, F12.toFun (pt x (1 + 1)) = F3.toFun (pt x 0) := by
    intro x hx
    rw [composeFold_right hx zero_le_one]
    ext i; fin_cases i <;> simp [F2, F3, straightFold_apply, vec3, e0, e1, e2, pt_apply0, pt_apply1]
  let F123 := composeFold (by norm_num) zero_le_one F12 F3 hj123
  have hj1234 : ∀ x ∈ Set.Icc 0 w, F123.toFun (pt x ((1 + 1) + 1)) = F4.toFun (pt x 0) := by
    intro x hx
    rw [composeFold_right hx zero_le_one]
    ext i; fin_cases i <;> simp [F3, F4, straightFold_apply, vec3, e0, e1, e2, pt_apply0, pt_apply1]
  castFold (by norm_num) (composeFold (by norm_num) zero_le_one F123 F4 hj1234)

private lemma loop4Fold_start (w x0 x : ℝ) :
    (loop4Fold w x0).toFun (pt x 0) = vec3 x0 0 0 + x • e0 := by
  simp only [loop4Fold, castFold]
  rw [composeFold_left (by norm_num), composeFold_left (by norm_num), composeFold_left (by norm_num)]
  simp [straightFold_apply, pt_apply0, pt_apply1]

private lemma loop4Fold_end {w : ℝ} (x0 : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 w) :
    (loop4Fold w x0).toFun (pt x 4) = vec3 x0 0 0 + x • e0 := by
  simp only [loop4Fold, castFold]
  rw [show (4 : ℝ) = (1 + 1 + 1) + 1 by norm_num, composeFold_right hx zero_le_one]
  ext i; fin_cases i <;> simp [straightFold_apply, vec3, e0, e2, pt_apply0, pt_apply1]

private lemma loop4Fold_covers_Z0 {w x0 x t : ℝ} (hx : x ∈ Set.Icc 0 w) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (loop4Fold w x0).toFun (pt x t) = vec3 (x0 + x) t 0 := by
  simp only [loop4Fold, castFold]
  rw [composeFold_left (by linarith), composeFold_left (by linarith), composeFold_left ht1]
  ext i; fin_cases i <;> simp [straightFold_apply, vec3, e0, e1, pt_apply0, pt_apply1] <;> ring

private lemma loop4Fold_covers_Y1 {w x0 x t : ℝ} (hx : x ∈ Set.Icc 0 w) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (loop4Fold w x0).toFun (pt x (1 + t)) = vec3 (x0 + x) 1 t := by
  simp only [loop4Fold, castFold]
  rw [composeFold_left (by linarith), composeFold_left (by linarith), composeFold_right hx ht0]
  ext i; fin_cases i <;> simp [straightFold_apply, vec3, e0, e2, pt_apply0, pt_apply1] <;> ring

private lemma loop4Fold_covers_Z1 {w x0 x t : ℝ} (hx : x ∈ Set.Icc 0 w) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (loop4Fold w x0).toFun (pt x (2 + t)) = vec3 (x0 + x) (1 - t) 1 := by
  simp only [loop4Fold, castFold]
  rw [composeFold_left (by linarith), show (2 + t : ℝ) = (1 + 1) + t by ring,
    composeFold_right hx ht0]
  ext i; fin_cases i <;> simp [straightFold_apply, vec3, e0, e1, pt_apply0, pt_apply1] <;> ring

private lemma loop4Fold_covers_Y0 {w x0 x t : ℝ} (hx : x ∈ Set.Icc 0 w) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (loop4Fold w x0).toFun (pt x (3 + t)) = vec3 (x0 + x) 0 (1 - t) := by
  simp only [loop4Fold, castFold]
  rw [show (3 + t : ℝ) = (1 + 1 + 1) + t by ring, composeFold_right hx ht0]
  ext i; fin_cases i <;> simp [straightFold_apply, vec3, e0, e2, pt_apply0, pt_apply1] <;> ring

noncomputable def bandLen (k : ℕ) (w : ℝ) : ℝ := 4 + (k : ℝ) * (3 * w + 4)

private lemma bandLen_nonneg (k : ℕ) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ bandLen k w := by
  unfold bandLen; positivity

private def BandCovers (f : Plane → Space) (w L sMax : ℝ) : Prop :=
  (∀ s ∈ Set.Icc 0 sMax, ∀ t ∈ Set.Icc 0 1,
    ∃ x ∈ Set.Icc 0 w, ∃ u ∈ Set.Icc 0 L, f (pt x u) = vec3 s t 0) ∧
  (∀ s ∈ Set.Icc 0 sMax, ∀ t ∈ Set.Icc 0 1,
    ∃ x ∈ Set.Icc 0 w, ∃ u ∈ Set.Icc 0 L, f (pt x u) = vec3 s 1 t) ∧
  (∀ s ∈ Set.Icc 0 sMax, ∀ t ∈ Set.Icc 0 1,
    ∃ x ∈ Set.Icc 0 w, ∃ u ∈ Set.Icc 0 L, f (pt x u) = vec3 s t 1) ∧
  (∀ s ∈ Set.Icc 0 sMax, ∀ t ∈ Set.Icc 0 1,
    ∃ x ∈ Set.Icc 0 w, ∃ u ∈ Set.Icc 0 L, f (pt x u) = vec3 s 0 t)

private lemma bandCovers_loop4 {w x0 : ℝ} :
    ∀ s ∈ Set.Icc x0 (x0 + w),
      (∀ t ∈ Set.Icc 0 1, ∃ x ∈ Set.Icc 0 w, ∃ u ∈ Set.Icc 0 4,
        (loop4Fold w x0).toFun (pt x u) = vec3 s t 0) ∧
      (∀ t ∈ Set.Icc 0 1, ∃ x ∈ Set.Icc 0 w, ∃ u ∈ Set.Icc 0 4,
        (loop4Fold w x0).toFun (pt x u) = vec3 s 1 t) ∧
      (∀ t ∈ Set.Icc 0 1, ∃ x ∈ Set.Icc 0 w, ∃ u ∈ Set.Icc 0 4,
        (loop4Fold w x0).toFun (pt x u) = vec3 s t 1) ∧
      (∀ t ∈ Set.Icc 0 1, ∃ x ∈ Set.Icc 0 w, ∃ u ∈ Set.Icc 0 4,
        (loop4Fold w x0).toFun (pt x u) = vec3 s 0 t) := by
  intro s ⟨hs0, hsw⟩
  have hx : s - x0 ∈ Set.Icc 0 w := ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ⟨ht0, ht1⟩
    refine ⟨s - x0, hx, t, ⟨ht0, by linarith⟩, ?_⟩
    simpa [add_sub_cancel] using loop4Fold_covers_Z0 (w := w) (x0 := x0) hx ht0 ht1
  · intro t ⟨ht0, ht1⟩
    refine ⟨s - x0, hx, 1 + t, ⟨by linarith, by linarith⟩, ?_⟩
    simpa [add_sub_cancel] using loop4Fold_covers_Y1 (w := w) (x0 := x0) hx ht0 ht1
  · intro t ⟨ht0, ht1⟩
    refine ⟨s - x0, hx, 2 + (1 - t), ⟨by linarith, by linarith⟩, ?_⟩
    simpa [add_sub_cancel, sub_sub_cancel] using
      loop4Fold_covers_Z1 (w := w) (x0 := x0) hx (by linarith : 0 ≤ 1 - t) (by linarith : 1 - t ≤ 1)
  · intro t ⟨ht0, ht1⟩
    refine ⟨s - x0, hx, 3 + (1 - t), ⟨by linarith, by linarith⟩, ?_⟩
    simpa [add_sub_cancel, sub_sub_cancel] using
      loop4Fold_covers_Y0 (w := w) (x0 := x0) hx (by linarith : 0 ≤ 1 - t) (by linarith : 1 - t ≤ 1)

private structure BandData (k : ℕ) (w : ℝ) where
  fold : StripFold w (bandLen k w)
  atStart : ∀ x ∈ Set.Icc 0 w, fold.toFun (pt x 0) = vec3 0 0 0 + x • e0
  atEnd : ∀ x ∈ Set.Icc 0 w, fold.toFun (pt x (bandLen k w)) = vec3 ((k : ℝ) * w) 0 0 + x • e0
  covers : BandCovers fold.toFun w (bandLen k w) (((k + 1 : ℕ) : ℝ) * w)

private noncomputable def buildBand (w : ℝ) (hw : 0 ≤ w) : ∀ k : ℕ, BandData k w
  | 0 =>
    let F := castFold (by simp [bandLen]) (loop4Fold w 0)
    { fold := F
      atStart := fun x _ => by simpa [F, castFold] using loop4Fold_start w 0 x
      atEnd := fun x hx => by
        simpa [F, castFold, bandLen] using loop4Fold_end 0 hx
      covers := by
        have hc : ∀ s ∈ Set.Icc 0 (((0 + 1 : ℕ) : ℝ) * w), s ∈ Set.Icc (0 : ℝ) (0 + w) := by
          intro s ⟨h0, h1⟩; exact ⟨h0, by simpa using h1⟩
        refine ⟨fun s hs t ht => ?_, fun s hs t ht => ?_, fun s hs t ht => ?_, fun s hs t ht => ?_⟩
        · rcases (bandCovers_loop4 s (hc s hs)).1 t ht with ⟨x, hx, u, hu, heq⟩
          exact ⟨x, hx, u, ⟨hu.1, by simp [bandLen]; exact hu.2⟩, by simpa [F, castFold] using heq⟩
        · rcases (bandCovers_loop4 s (hc s hs)).2.1 t ht with ⟨x, hx, u, hu, heq⟩
          exact ⟨x, hx, u, ⟨hu.1, by simp [bandLen]; exact hu.2⟩, by simpa [F, castFold] using heq⟩
        · rcases (bandCovers_loop4 s (hc s hs)).2.2.1 t ht with ⟨x, hx, u, hu, heq⟩
          exact ⟨x, hx, u, ⟨hu.1, by simp [bandLen]; exact hu.2⟩, by simpa [F, castFold] using heq⟩
        · rcases (bandCovers_loop4 s (hc s hs)).2.2.2 t ht with ⟨x, hx, u, hu, heq⟩
          exact ⟨x, hx, u, ⟨hu.1, by simp [bandLen]; exact hu.2⟩, by simpa [F, castFold] using heq⟩ }
  | k + 1 =>
    let prev := buildBand w hw k
    let S := shiftPlusFold w hw (vec3 ((k : ℝ) * w) 0 0) e1 e0 ortho_e1_e0
    let L := loop4Fold w (((k + 1 : ℕ) : ℝ) * w)
    have hSL : ∀ x ∈ Set.Icc 0 w, S.toFun (pt x (3 * w)) = L.toFun (pt x 0) := by
      intro x hx
      rw [shiftPlusFold_end hw _ _ _ _ hx.1 hx.2, loop4Fold_start]
      ext i; fin_cases i <;> simp [vec3, e0] <;> ring
    let SL := composeFold (by positivity : 0 ≤ 3 * w) (by norm_num : 0 ≤ (4 : ℝ)) S L hSL
    have hpSL : ∀ x ∈ Set.Icc 0 w, prev.fold.toFun (pt x (bandLen k w)) = SL.toFun (pt x 0) := by
      intro x hx
      rw [prev.atEnd x hx, composeFold_left (by positivity), shiftPlusFold_start hw _ _ _ _ hx.1]
    have hlen : bandLen k w + (3 * w + 4) = bandLen (k + 1) w := by
      simp only [bandLen, Nat.cast_add, Nat.cast_one]; ring
    let F := castFold hlen (composeFold (bandLen_nonneg k hw) (by positivity) prev.fold SL hpSL)
    { fold := F
      atStart := fun x hx => by
        dsimp only [F, castFold]
        rw [composeFold_left (bandLen_nonneg k hw)]
        exact prev.atStart x hx
      atEnd := fun x hx => by
        dsimp only [F, castFold]
        rw [← hlen, composeFold_right hx (by positivity : 0 ≤ 3 * w + 4),
          composeFold_right hx (by norm_num : 0 ≤ (4 : ℝ))]
        exact loop4Fold_end _ hx
      covers := by
        have hstep_le : bandLen k w ≤ bandLen (k + 1) w := by
          rw [← hlen]; linarith [show 0 ≤ 3 * w + 4 by positivity]
        have liftL : ∀ s ∈ Set.Icc (((k + 1 : ℕ) : ℝ) * w) (((k + 1 : ℕ) : ℝ) * w + w),
            (∀ t ∈ Set.Icc 0 1, ∃ x ∈ Set.Icc 0 w, ∃ u ∈ Set.Icc 0 (bandLen (k + 1) w),
              F.toFun (pt x u) = vec3 s t 0) ∧
            (∀ t ∈ Set.Icc 0 1, ∃ x ∈ Set.Icc 0 w, ∃ u ∈ Set.Icc 0 (bandLen (k + 1) w),
              F.toFun (pt x u) = vec3 s 1 t) ∧
            (∀ t ∈ Set.Icc 0 1, ∃ x ∈ Set.Icc 0 w, ∃ u ∈ Set.Icc 0 (bandLen (k + 1) w),
              F.toFun (pt x u) = vec3 s t 1) ∧
            (∀ t ∈ Set.Icc 0 1, ∃ x ∈ Set.Icc 0 w, ∃ u ∈ Set.Icc 0 (bandLen (k + 1) w),
              F.toFun (pt x u) = vec3 s 0 t) := by
          intro s hs
          rcases bandCovers_loop4 (w := w) (x0 := ((k + 1 : ℕ) : ℝ) * w) s hs with
            ⟨hZ0, hY1, hZ1, hY0⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro t ht
            rcases hZ0 t ht with ⟨x, hx, u, hu, heq⟩
            refine ⟨x, hx, bandLen k w + (3 * w + u),
              ⟨by linarith [bandLen_nonneg k hw, hu.1], by rw [← hlen]; linarith [hu.2]⟩, ?_⟩
            dsimp only [F, castFold]
            rw [composeFold_right hx (by linarith [hu.1] : 0 ≤ 3 * w + u),
              composeFold_right hx hu.1]
            exact heq
          · intro t ht
            rcases hY1 t ht with ⟨x, hx, u, hu, heq⟩
            refine ⟨x, hx, bandLen k w + (3 * w + u),
              ⟨by linarith [bandLen_nonneg k hw, hu.1], by rw [← hlen]; linarith [hu.2]⟩, ?_⟩
            dsimp only [F, castFold]
            rw [composeFold_right hx (by linarith [hu.1] : 0 ≤ 3 * w + u),
              composeFold_right hx hu.1]
            exact heq
          · intro t ht
            rcases hZ1 t ht with ⟨x, hx, u, hu, heq⟩
            refine ⟨x, hx, bandLen k w + (3 * w + u),
              ⟨by linarith [bandLen_nonneg k hw, hu.1], by rw [← hlen]; linarith [hu.2]⟩, ?_⟩
            dsimp only [F, castFold]
            rw [composeFold_right hx (by linarith [hu.1] : 0 ≤ 3 * w + u),
              composeFold_right hx hu.1]
            exact heq
          · intro t ht
            rcases hY0 t ht with ⟨x, hx, u, hu, heq⟩
            refine ⟨x, hx, bandLen k w + (3 * w + u),
              ⟨by linarith [bandLen_nonneg k hw, hu.1], by rw [← hlen]; linarith [hu.2]⟩, ?_⟩
            dsimp only [F, castFold]
            rw [composeFold_right hx (by linarith [hu.1] : 0 ≤ 3 * w + u),
              composeFold_right hx hu.1]
            exact heq
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro s hs t ht
          by_cases hcut : s ≤ ((k + 1 : ℕ) : ℝ) * w
          · rcases prev.covers.1 s ⟨hs.1, hcut⟩ t ht with ⟨x, hx, u, hu, heq⟩
            refine ⟨x, hx, u, ⟨hu.1, hu.2.trans hstep_le⟩, ?_⟩
            dsimp only [F, castFold]; rw [composeFold_left hu.2]; exact heq
          · have hs' : s ∈ Set.Icc (((k + 1 : ℕ) : ℝ) * w) (((k + 1 : ℕ) : ℝ) * w + w) :=
              ⟨le_of_not_ge hcut, by linarith [hs.2, show ((k + 1 + 1 : ℕ) : ℝ) * w =
                ((k + 1 : ℕ) : ℝ) * w + w by push_cast; ring]⟩
            exact (liftL s hs').1 t ht
        · intro s hs t ht
          by_cases hcut : s ≤ ((k + 1 : ℕ) : ℝ) * w
          · rcases prev.covers.2.1 s ⟨hs.1, hcut⟩ t ht with ⟨x, hx, u, hu, heq⟩
            refine ⟨x, hx, u, ⟨hu.1, hu.2.trans hstep_le⟩, ?_⟩
            dsimp only [F, castFold]; rw [composeFold_left hu.2]; exact heq
          · have hs' : s ∈ Set.Icc (((k + 1 : ℕ) : ℝ) * w) (((k + 1 : ℕ) : ℝ) * w + w) :=
              ⟨le_of_not_ge hcut, by linarith [hs.2, show ((k + 1 + 1 : ℕ) : ℝ) * w =
                ((k + 1 : ℕ) : ℝ) * w + w by push_cast; ring]⟩
            exact (liftL s hs').2.1 t ht
        · intro s hs t ht
          by_cases hcut : s ≤ ((k + 1 : ℕ) : ℝ) * w
          · rcases prev.covers.2.2.1 s ⟨hs.1, hcut⟩ t ht with ⟨x, hx, u, hu, heq⟩
            refine ⟨x, hx, u, ⟨hu.1, hu.2.trans hstep_le⟩, ?_⟩
            dsimp only [F, castFold]; rw [composeFold_left hu.2]; exact heq
          · have hs' : s ∈ Set.Icc (((k + 1 : ℕ) : ℝ) * w) (((k + 1 : ℕ) : ℝ) * w + w) :=
              ⟨le_of_not_ge hcut, by linarith [hs.2, show ((k + 1 + 1 : ℕ) : ℝ) * w =
                ((k + 1 : ℕ) : ℝ) * w + w by push_cast; ring]⟩
            exact (liftL s hs').2.2.1 t ht
        · intro s hs t ht
          by_cases hcut : s ≤ ((k + 1 : ℕ) : ℝ) * w
          · rcases prev.covers.2.2.2 s ⟨hs.1, hcut⟩ t ht with ⟨x, hx, u, hu, heq⟩
            refine ⟨x, hx, u, ⟨hu.1, hu.2.trans hstep_le⟩, ?_⟩
            dsimp only [F, castFold]; rw [composeFold_left hu.2]; exact heq
          · have hs' : s ∈ Set.Icc (((k + 1 : ℕ) : ℝ) * w) (((k + 1 : ℕ) : ℝ) * w + w) :=
              ⟨le_of_not_ge hcut, by linarith [hs.2, show ((k + 1 + 1 : ℕ) : ℝ) * w =
                ((k + 1 : ℕ) : ℝ) * w + w by push_cast; ring]⟩
            exact (liftL s hs').2.2.2 t ht }

/-! ## Two-Strip Pair & Snake Face Cover -/

private noncomputable def pairFold (w : ℝ) (hw : 0 ≤ w) (o u v : Space) (h : OrthoPair u v) :
    StripFold w (2 + 2 * w) :=
  let F1 := straightFold (w := w) (L := 1) o u v h
  let F2 := uturnLFold w hw (o + u) u v h
  let F3 := straightFold (w := w) (L := 1) (o + u + (2 * w) • v) (-u) (-v)
    (ortho_neg_right (ortho_neg_left h))
  have hj12 : ∀ x ∈ Set.Icc 0 w, F1.toFun (pt x 1) = F2.toFun (pt x 0) := by
    intro x hx
    rw [straightFold_apply, uturnLFold_start hw _ _ _ _ hx.1]
    simp only [pt_apply0, pt_apply1, one_smul]
    abel
  let F12 := composeFold zero_le_one (by positivity : 0 ≤ 2 * w) F1 F2 hj12
  have hj123 : ∀ x ∈ Set.Icc 0 w, F12.toFun (pt x (1 + 2 * w)) = F3.toFun (pt x 0) := by
    intro x hx
    rw [composeFold_right hx (by positivity : 0 ≤ 2 * w),
      uturnLFold_end hw _ _ _ _ hx.1 hx.2, straightFold_apply]
    simp only [pt_apply0, pt_apply1, zero_smul, add_zero]
  castFold (by ring) (composeFold (by positivity) zero_le_one F12 F3 hj123)

private lemma pairFold_start {w : ℝ} (hw : 0 ≤ w) (o u v : Space) (h : OrthoPair u v)
    {x : ℝ} :
    (pairFold w hw o u v h).toFun (pt x 0) = o + x • v := by
  simp only [pairFold, castFold]
  rw [composeFold_left (by positivity), composeFold_left zero_le_one, straightFold_apply]
  simp [pt_apply0, pt_apply1]

private lemma pairFold_end {w : ℝ} (hw : 0 ≤ w) (o u v : Space) (h : OrthoPair u v)
    {x : ℝ} (hx : x ∈ Set.Icc 0 w) :
    (pairFold w hw o u v h).toFun (pt x (2 + 2 * w)) = (o + (2 * w) • v) + x • (-v) := by
  simp only [pairFold, castFold]
  rw [show (2 + 2 * w : ℝ) = (1 + 2 * w) + 1 by ring, composeFold_right hx zero_le_one,
    straightFold_apply]
  simp only [pt_apply0, pt_apply1, one_smul]
  abel

private lemma pairFold_covers {w : ℝ} (hw : 0 ≤ w) (o u v : Space) (h : OrthoPair u v)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 (2 * w)) (ht : t ∈ Set.Icc 0 1) :
    ∃ x ∈ Set.Icc 0 w, ∃ z ∈ Set.Icc 0 (2 + 2 * w),
      (pairFold w hw o u v h).toFun (pt x z) = o + s • v + t • u := by
  by_cases hle : s ≤ w
  · have hx : s ∈ Set.Icc 0 w := ⟨hs.1, hle⟩
    refine ⟨s, hx, t, ⟨ht.1, by linarith [ht.2, hw]⟩, ?_⟩
    simp only [pairFold, castFold]
    rw [composeFold_left (by linarith [ht.2, hw]), composeFold_left ht.2, straightFold_apply]
    simp [pt_apply0, pt_apply1]
  · have hx : 2 * w - s ∈ Set.Icc 0 w := ⟨by linarith [hs.2], by linarith⟩
    refine ⟨2 * w - s, hx, (1 + 2 * w) + (1 - t), ⟨by linarith [hw, ht.2], by linarith [ht.1]⟩, ?_⟩
    simp only [pairFold, castFold]
    rw [composeFold_right hx (by linarith [ht.2] : 0 ≤ 1 - t), straightFold_apply]
    simp only [pt_apply0, pt_apply1]
    have hv1 : (2 * w) • v + (2 * w - s) • (-v) = s • v := by
      calc
        (2 * w) • v + (2 * w - s) • (-v)
            = (2 * w + -(2 * w - s)) • v := by rw [smul_neg, ← neg_smul, ← add_smul]
        _ = s • v := by congr 1; ring
    have hu1 : u + (1 - t) • (-u) = t • u := by
      calc
        u + (1 - t) • (-u)
            = (1 : ℝ) • u + (-(1 - t)) • u := by rw [one_smul, smul_neg, ← neg_smul]
        _ = (1 + -(1 - t)) • u := by rw [← add_smul]
        _ = t • u := by congr 1; ring
    calc
      o + u + (2 * w) • v + (2 * w - s) • (-v) + (1 - t) • (-u)
          = o + (u + (1 - t) • (-u)) + ((2 * w) • v + (2 * w - s) • (-v)) := by abel
      _ = o + t • u + s • v := by rw [hu1, hv1]
      _ = o + s • v + t • u := by abel

noncomputable def snakeLen (q : ℕ) (w : ℝ) : ℝ := (2 + 2 * w) + (q : ℝ) * (2 * w + (2 + 2 * w))

private lemma snakeLen_nonneg (q : ℕ) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ snakeLen q w := by
  unfold snakeLen; positivity

private structure SnakeData (q : ℕ) (w : ℝ) (o u v : Space) where
  fold : StripFold w (snakeLen q w)
  atStart : ∀ x ∈ Set.Icc 0 w, fold.toFun (pt x 0) = o + x • v
  atEnd : ∀ x ∈ Set.Icc 0 w,
    fold.toFun (pt x (snakeLen q w)) = (o + (((2 * (q + 1) : ℕ) : ℝ) * w) • v) + x • (-v)
  covers : ∀ s ∈ Set.Icc (0 : ℝ) (((2 * (q + 1) : ℕ) : ℝ) * w), ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ x ∈ Set.Icc 0 w, ∃ z ∈ Set.Icc 0 (snakeLen q w), fold.toFun (pt x z) = o + s • v + t • u

private noncomputable def buildSnake (w : ℝ) (hw : 0 ≤ w) (o u v : Space) (h : OrthoPair u v) :
    ∀ q : ℕ, SnakeData q w o u v
  | 0 =>
    let F := castFold (by simp [snakeLen]) (pairFold w hw o u v h)
    { fold := F
      atStart := fun x _ => by simpa [F, castFold] using pairFold_start hw o u v h
      atEnd := fun x hx => by
        dsimp only [F, castFold]
        rw [show snakeLen 0 w = 2 + 2 * w by simp [snakeLen], pairFold_end hw o u v h hx]
        norm_num
      covers := fun s hs t ht => by
        have hs' : s ∈ Set.Icc 0 (2 * w) := ⟨hs.1, by simpa using hs.2⟩
        rcases pairFold_covers hw o u v h hs' ht with ⟨x, hx, z, hz, heq⟩
        exact ⟨x, hx, z, ⟨hz.1, by simp [snakeLen]; exact hz.2⟩, by simpa [F, castFold] using heq⟩ }
  | q + 1 =>
    let prev := buildSnake w hw o u v h q
    let off : Space := o + (((2 * (q + 1) : ℕ) : ℝ) * w) • v
    let U := uturnRFold w hw off u v h
    let P := pairFold w hw off u v h
    have hUP : ∀ x ∈ Set.Icc 0 w, U.toFun (pt x (2 * w)) = P.toFun (pt x 0) := by
      intro x hx
      rw [uturnRFold_end hw _ _ _ _ hx.1 hx.2, pairFold_start hw]
    let UP := composeFold (by positivity : 0 ≤ 2 * w) (by positivity : 0 ≤ 2 + 2 * w) U P hUP
    have hpUP : ∀ x ∈ Set.Icc 0 w, prev.fold.toFun (pt x (snakeLen q w)) = UP.toFun (pt x 0) := by
      intro x hx
      rw [prev.atEnd x hx, composeFold_left (by positivity), uturnRFold_start hw _ _ _ _ hx.2]
    have hlen : snakeLen q w + (2 * w + (2 + 2 * w)) = snakeLen (q + 1) w := by
      simp only [snakeLen, Nat.cast_add, Nat.cast_one]; ring
    let F := castFold hlen (composeFold (snakeLen_nonneg q hw) (by positivity) prev.fold UP hpUP)
    { fold := F
      atStart := fun x hx => by
        dsimp only [F, castFold]
        rw [composeFold_left (snakeLen_nonneg q hw)]
        exact prev.atStart x hx
      atEnd := fun x hx => by
        dsimp only [F, castFold]
        rw [← hlen, composeFold_right hx (by positivity : 0 ≤ 2 * w + (2 + 2 * w)),
          composeFold_right hx (by positivity : 0 ≤ 2 + 2 * w), pairFold_end hw _ _ _ _ hx]
        have hcoeff : (((2 * (q + 1) : ℕ) : ℝ) * w + 2 * w) =
            ((2 * (q + 1 + 1) : ℕ) : ℝ) * w := by
          push_cast; ring
        dsimp only [off]
        rw [← hcoeff, add_smul, add_assoc]
        abel
      covers := fun s hs t ht => by
        by_cases hcut : s ≤ ((2 * (q + 1) : ℕ) : ℝ) * w
        · rcases prev.covers s ⟨hs.1, hcut⟩ t ht with ⟨x, hx, z, hz, heq⟩
          have hstep : snakeLen q w ≤ snakeLen (q + 1) w := by
            rw [← hlen]; linarith [show 0 ≤ 2 * w + (2 + 2 * w) by positivity]
          refine ⟨x, hx, z, ⟨hz.1, hz.2.trans hstep⟩, ?_⟩
          dsimp only [F, castFold]
          rw [composeFold_left hz.2]
          exact heq
        · have hs' : s - ((2 * (q + 1) : ℕ) : ℝ) * w ∈ Set.Icc 0 (2 * w) := by
            refine ⟨by linarith, ?_⟩
            have hcoeff : ((2 * (q + 1 + 1) : ℕ) : ℝ) * w =
                ((2 * (q + 1) : ℕ) : ℝ) * w + 2 * w := by push_cast; ring
            linarith [hs.2]
          rcases pairFold_covers hw off u v h hs' ht with ⟨x, hx, z, hz, heq⟩
          refine ⟨x, hx, snakeLen q w + (2 * w + z),
            ⟨by linarith [snakeLen_nonneg q hw, hz.1], by rw [← hlen]; linarith [hz.2]⟩, ?_⟩
          dsimp only [F, castFold]
          rw [composeFold_right hx (by linarith [hz.1] : 0 ≤ 2 * w + z),
            composeFold_right hx hz.1, heq]
          simp only [off]
          have hsm : (((2 * (q + 1) : ℕ) : ℝ) * w) • v + (s - ((2 * (q + 1) : ℕ) : ℝ) * w) • v =
              s • v := by
            rw [← add_smul, add_sub_cancel]
          calc
            o + (((2 * (q + 1) : ℕ) : ℝ) * w) • v + (s - ((2 * (q + 1) : ℕ) : ℝ) * w) • v + t • u
                = o + ((((2 * (q + 1) : ℕ) : ℝ) * w) • v +
                    (s - ((2 * (q + 1) : ℕ) : ℝ) * w) • v) + t • u := by abel
            _ = o + s • v + t • u := by rw [hsm] }

/-! ## Full Cube Cover & Main Theorem -/

private noncomputable def fullLen (q : ℕ) (w : ℝ) : ℝ :=
  bandLen (2 * q - 1) w + w + snakeLen (q - 1) w + 1 + snakeLen (q - 1) w

private lemma fullLen_bound {q : ℕ} (hq : 1 ≤ q) :
    let w := 1 / ((2 * q : ℕ) : ℝ)
    0 < fullLen q w ∧ fullLen q w < 12 * (q : ℝ) + 8 := by
  intro w
  have hw0 : 0 ≤ w := by positivity
  have hw_pos : 0 < w := by positivity
  have h2qw : ((2 * q : ℕ) : ℝ) * w = 1 := by
    have hne : ((2 * q : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [w]
    rw [mul_one_div_cancel hne]
  have hq_cast1 : ((2 * q - 1 : ℕ) : ℝ) = 2 * (q : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * q := by omega
    rw [Nat.cast_sub h1]
    push_cast; ring
  have hq_cast2 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub hq]; push_cast; ring
  have hmw : 2 * (q : ℝ) * w = 1 := by simpa [Nat.cast_mul, Nat.cast_ofNat] using h2qw
  have hval : fullLen q w = 12 * (q : ℝ) + 8 - 6 * w := by
    unfold fullLen bandLen snakeLen
    rw [hq_cast1, hq_cast2]
    linear_combination 3 * hmw + 2 * (2 * hmw)
  constructor
  · have : 0 ≤ bandLen (2 * q - 1) w := bandLen_nonneg _ hw0
    have : 0 ≤ snakeLen (q - 1) w := snakeLen_nonneg _ hw0
    unfold fullLen; linarith
  · rw [hval]; linarith

private structure FullData (q : ℕ) (w : ℝ) where
  fold : StripFold w (fullLen q w)
  covers : ∀ y ∈ surface, ∃ x ∈ Set.Icc 0 w, ∃ t ∈ Set.Icc 0 (fullLen q w),
    fold.toFun (pt x t) = y

private noncomputable def buildFull {q : ℕ} (hq : 1 ≤ q) : FullData q (1 / ((2 * q : ℕ) : ℝ)) :=
  let w : ℝ := 1 / ((2 * q : ℕ) : ℝ)
  have hw0 : 0 ≤ w := by positivity
  have h2qw : ((2 * q : ℕ) : ℝ) * w = 1 := by
    have hne : ((2 * q : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [w]
    rw [mul_one_div_cancel hne]
  have hbm1 : (((2 * q - 1 + 1 : ℕ) : ℝ) * w) = 1 := by
    have h : 2 * q - 1 + 1 = 2 * q := by omega
    rw [h, h2qw]
  have hbm0 : (((2 * q - 1 : ℕ) : ℝ) * w) = 1 - w := by
    have h1 : 1 ≤ 2 * q := by omega
    rw [Nat.cast_sub h1, Nat.cast_one, sub_mul, one_mul, h2qw]
  have hqm1 : (((2 * (q - 1 + 1) : ℕ) : ℝ) * w) = 1 := by
    have h : q - 1 + 1 = q := by omega
    rw [h, h2qw]
  let B := buildBand w hw0 (2 * q - 1)
  let T := turn90Fold w ((1 - w) • e0) e1 e0 ortho_e1_e0
  let S1 := buildSnake w hw0 e0 e2 e1 ortho_e2_e1 (q - 1)
  let R := straightFold (w := w) (L := 1) (e0 + e1) (-e0) (-e1)
    (ortho_neg_right (ortho_neg_left ortho_e0_e1))
  let S0 := buildSnake w hw0 e1 e2 (-e1) (ortho_neg_right ortho_e2_e1) (q - 1)
  have hj12 : ∀ x ∈ Set.Icc 0 w, B.fold.toFun (pt x (bandLen (2 * q - 1) w)) = T.toFun (pt x 0) := by
    intro x hx
    rw [B.atEnd x hx, turn90Fold_start _ _ _ _ hx.1, hbm0]
    ext i; fin_cases i <;> simp [vec3, e0] <;> ring
  let F12 := composeFold (bandLen_nonneg _ hw0) hw0 B.fold T hj12
  have hj23 : ∀ x ∈ Set.Icc 0 w, F12.toFun (pt x (bandLen (2 * q - 1) w + w)) =
      S1.fold.toFun (pt x 0) := by
    intro x hx
    rw [composeFold_right hx hw0, turn90Fold_end _ _ _ _ hx.2, S1.atStart x hx]
    have : ((1 - w) • e0 + w • e0) = e0 := by rw [← add_smul]; simp
    rw [this]
  let F123 := composeFold (by linarith [bandLen_nonneg (2 * q - 1) hw0, hw0])
    (snakeLen_nonneg _ hw0) F12 S1.fold hj23
  have hj34 : ∀ x ∈ Set.Icc 0 w,
      F123.toFun (pt x (bandLen (2 * q - 1) w + w + snakeLen (q - 1) w)) = R.toFun (pt x 0) := by
    intro x hx
    rw [composeFold_right hx (snakeLen_nonneg _ hw0), S1.atEnd x hx, hqm1, one_smul,
      straightFold_apply]
    simp [pt_apply0, pt_apply1]
  let F1234 := composeFold
    (by linarith [bandLen_nonneg (2 * q - 1) hw0, hw0, snakeLen_nonneg (q - 1) hw0])
    zero_le_one F123 R hj34
  have hj45 : ∀ x ∈ Set.Icc 0 w,
      F1234.toFun (pt x (bandLen (2 * q - 1) w + w + snakeLen (q - 1) w + 1)) =
        S0.fold.toFun (pt x 0) := by
    intro x hx
    rw [composeFold_right hx zero_le_one, straightFold_apply, S0.atStart x hx]
    simp only [pt_apply0, pt_apply1, one_smul]
    abel
  let F := composeFold
    (by linarith [bandLen_nonneg (2 * q - 1) hw0, hw0, snakeLen_nonneg (q - 1) hw0])
    (snakeLen_nonneg _ hw0) F1234 S0.fold hj45
  { fold := F
    covers := fun y hy => by
      have h01 : ∀ j : Fin 3, 0 ≤ y j ∧ y j ≤ 1 := hy.1
      have hvec : y = vec3 (y 0) (y 1) (y 2) := by
        ext i; fin_cases i <;> rfl
      have hL1 : bandLen (2 * q - 1) w ≤ fullLen q w := by
        unfold fullLen
        linarith [hw0, snakeLen_nonneg (q - 1) hw0]
      have liftB : ∀ x ∈ Set.Icc 0 w, ∀ u ∈ Set.Icc 0 (bandLen (2 * q - 1) w),
          F.toFun (pt x u) = B.fold.toFun (pt x u) := by
        intro x _ u hu
        have hu1 : u ≤ bandLen (2 * q - 1) w := hu.2
        have hu2 : u ≤ bandLen (2 * q - 1) w + w := by linarith [hw0]
        have hu3 : u ≤ bandLen (2 * q - 1) w + w + snakeLen (q - 1) w := by
          linarith [hw0, snakeLen_nonneg (q - 1) hw0]
        have hu4 : u ≤ bandLen (2 * q - 1) w + w + snakeLen (q - 1) w + 1 := by linarith
        dsimp only [F]
        rw [composeFold_left hu4, composeFold_left hu3, composeFold_left hu2, composeFold_left hu1]
      rcases hy.2 with ⟨j, hj⟩
      fin_cases j <;> dsimp at hj
      · rcases hj with h0 | h1
        · have hs : 1 - y 1 ∈ Set.Icc 0 (((2 * (q - 1 + 1) : ℕ) : ℝ) * w) := by
            rw [hqm1]; exact ⟨by linarith [(h01 1).2], by linarith [(h01 1).1]⟩
          rcases S0.covers (1 - y 1) hs (y 2) (h01 2) with ⟨x, hx, z, hz, heq⟩
          refine ⟨x, hx, bandLen (2 * q - 1) w + w + snakeLen (q - 1) w + 1 + z,
            ⟨by linarith [bandLen_nonneg (2 * q - 1) hw0, hw0, snakeLen_nonneg (q - 1) hw0, hz.1],
              by unfold fullLen; linarith [hz.2]⟩, ?_⟩
          dsimp only [F]
          rw [composeFold_right hx hz.1, heq]
          ext i; fin_cases i <;> simp [vec3, e1, e2, h0] <;> ring
        · have hs : y 1 ∈ Set.Icc 0 (((2 * (q - 1 + 1) : ℕ) : ℝ) * w) := by
            rw [hqm1]; exact h01 1
          rcases S1.covers (y 1) hs (y 2) (h01 2) with ⟨x, hx, z, hz, heq⟩
          let t := bandLen (2 * q - 1) w + w + z
          have ht : t ∈ Set.Icc 0 (fullLen q w) :=
            ⟨by linarith [bandLen_nonneg (2 * q - 1) hw0, hw0, hz.1],
              by unfold fullLen; linarith [hz.2, snakeLen_nonneg (q - 1) hw0]⟩
          refine ⟨x, hx, t, ht, ?_⟩
          have ht3 : t ≤ bandLen (2 * q - 1) w + w + snakeLen (q - 1) w := by
            dsimp [t]; linarith [hz.2]
          have ht4 : t ≤ bandLen (2 * q - 1) w + w + snakeLen (q - 1) w + 1 := by linarith
          dsimp only [F, t]
          rw [composeFold_left ht4, composeFold_left ht3, composeFold_right hx hz.1, heq]
          ext i; fin_cases i <;> simp [vec3, e0, e1, e2, h1]
      · have hs : y 0 ∈ Set.Icc 0 (((2 * q - 1 + 1 : ℕ) : ℝ) * w) := by
          rw [hbm1]; exact h01 0
        rcases hj with h0 | h1
        · rcases B.covers.2.2.2 (y 0) hs (y 2) (h01 2) with ⟨x, hx, u, hu, heq⟩
          refine ⟨x, hx, u, ⟨hu.1, hu.2.trans hL1⟩, ?_⟩
          rw [liftB x hx u hu, heq]
          ext i; fin_cases i <;> simp [vec3, h0]
        · rcases B.covers.2.1 (y 0) hs (y 2) (h01 2) with ⟨x, hx, u, hu, heq⟩
          refine ⟨x, hx, u, ⟨hu.1, hu.2.trans hL1⟩, ?_⟩
          rw [liftB x hx u hu, heq]
          ext i; fin_cases i <;> simp [vec3, h1]
      · have hs : y 0 ∈ Set.Icc 0 (((2 * q - 1 + 1 : ℕ) : ℝ) * w) := by
          rw [hbm1]; exact h01 0
        rcases hj with h0 | h1
        · rcases B.covers.1 (y 0) hs (y 1) (h01 1) with ⟨x, hx, u, hu, heq⟩
          refine ⟨x, hx, u, ⟨hu.1, hu.2.trans hL1⟩, ?_⟩
          rw [liftB x hx u hu, heq]
          ext i; fin_cases i <;> simp [vec3, h0]
        · rcases B.covers.2.2.1 (y 0) hs (y 1) (h01 1) with ⟨x, hx, u, hu, heq⟩
          refine ⟨x, hx, u, ⟨hu.1, hu.2.trans hL1⟩, ?_⟩
          rw [liftB x hx u hu, heq]
          ext i; fin_cases i <;> simp [vec3, h1] }

private lemma nat_interval_cover : ∀ (m : ℕ), 0 < m → ∀ t : ℝ, 0 ≤ t → t ≤ (m : ℝ) →
    ∃ j : Fin m, (j.1 : ℝ) ≤ t ∧ t ≤ ((j.1 + 1 : ℕ) : ℝ)
  | 0, hm, _, _, _ => absurd hm (lt_irrefl 0)
  | 1, _, t, ht0, htm => ⟨⟨0, Nat.succ_pos 0⟩, by simpa using ht0, by simpa using htm⟩
  | m + 2, _, t, ht0, htm => by
    by_cases hle : t ≤ ((m + 1 : ℕ) : ℝ)
    · rcases nat_interval_cover (m + 1) (Nat.succ_pos m) t ht0 hle with ⟨j, hj1, hj2⟩
      exact ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, hj1, hj2⟩
    · refine ⟨⟨m + 1, Nat.lt_succ_self (m + 1)⟩, le_of_not_ge hle, ?_⟩
      push_cast at htm ⊢; linarith

end OMA.P_mo_494950_R1_H2

theorem OMA.solution : OMA.R_mo_494950_R1.H2 := by
  intro n hn ε hε
  obtain ⟨q, hq_gt⟩ := exists_nat_gt (max 1 (4 / ((n : ℝ) * ε)))
  have hq1_r : (1 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_gt
  have hq_eps : 4 / ((n : ℝ) * ε) < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_gt
  have hq1 : 1 ≤ q := by
    by_contra hlt
    have hq0 : q = 0 := by omega
    rw [hq0] at hq1_r
    norm_num at hq1_r
  let w : ℝ := 1 / ((2 * q : ℕ) : ℝ)
  let L : ℝ := OMA.P_mo_494950_R1_H2.fullLen q w
  have hw_pos : 0 < w := by positivity
  have hL_bound := OMA.P_mo_494950_R1_H2.fullLen_bound hq1
  have hL_pos : 0 < L := hL_bound.1
  have hL_lt : L < 12 * (q : ℝ) + 8 := hL_bound.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let lenSlice : ℝ := L / (n : ℝ)
  have hlenSlice_pos : 0 < lenSlice := div_pos hL_pos hn_pos
  let S : Set OMA.S_mo_494950.Plane := OMA.P_mo_494950_R1_H2.box w lenSlice
  let F := OMA.P_mo_494950_R1_H2.buildFull hq1
  let gFold : Fin n → OMA.P_mo_494950_R1_H2.StripFold w lenSlice := fun j =>
    have ha : 0 ≤ (j.1 : ℝ) * lenSlice := by positivity
    have hab : (j.1 : ℝ) * lenSlice ≤ ((j.1 + 1 : ℕ) : ℝ) * lenSlice := by
      have hj : (j.1 : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact mul_le_mul_of_nonneg_right hj hlenSlice_pos.le
    have hb : ((j.1 + 1 : ℕ) : ℝ) * lenSlice ≤ L := by
      have hj1 : ((j.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have : j.1 + 1 ≤ n := j.2
        exact_mod_cast this
      calc
        ((j.1 + 1 : ℕ) : ℝ) * lenSlice ≤ (n : ℝ) * (L / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hj1 hlenSlice_pos.le
        _ = L := mul_div_cancel₀ L hn_pos.ne'
    OMA.P_mo_494950_R1_H2.castFold (by push_cast; ring)
      (OMA.P_mo_494950_R1_H2.sliceFold ha hab hb F.fold)
  refine ⟨w * lenSlice, ?_, ?_⟩
  · refine ⟨S, OMA.P_mo_494950_R1_H2.box_isCompact, OMA.P_mo_494950_R1_H2.box_convex,
      OMA.P_mo_494950_R1_H2.box_interior_nonempty hw_pos hlenSlice_pos,
      OMA.P_mo_494950_R1_H2.box_volume hw_pos.le hlenSlice_pos.le,
      fun j => (gFold j).toFun, fun j => (gFold j).isFold, ?_⟩
    intro y hy
    rcases F.covers y hy with ⟨x, hx, t, ht, heq⟩
    have ht_div0 : 0 ≤ t / lenSlice := div_nonneg ht.1 hlenSlice_pos.le
    have ht_divn : t / lenSlice ≤ (n : ℝ) := by
      rw [div_le_iff₀ hlenSlice_pos]
      calc
        t ≤ L := ht.2
        _ = (n : ℝ) * lenSlice := (mul_div_cancel₀ L hn_pos.ne').symm
    rcases OMA.P_mo_494950_R1_H2.nat_interval_cover n hn (t / lenSlice) ht_div0 ht_divn with
      ⟨j, hj1, hj2⟩
    have hlow : (j.1 : ℝ) * lenSlice ≤ t := (le_div_iff₀ hlenSlice_pos).mp hj1
    have hhigh : t ≤ ((j.1 + 1 : ℕ) : ℝ) * lenSlice := (div_le_iff₀ hlenSlice_pos).mp hj2
    let t' := t - (j.1 : ℝ) * lenSlice
    refine ⟨j, OMA.P_mo_494950_R1_H2.pt x t', ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [OMA.P_mo_494950_R1_H2.pt_apply0]; exact hx.1
      · rw [OMA.P_mo_494950_R1_H2.pt_apply0]; exact hx.2
      · simp only [OMA.P_mo_494950_R1_H2.pt_apply1]; linarith
      · simp only [OMA.P_mo_494950_R1_H2.pt_apply1]; push_cast at hhigh; linarith
    · simp only [gFold, OMA.P_mo_494950_R1_H2.castFold,
        OMA.P_mo_494950_R1_H2.sliceFold, OMA.P_mo_494950_R1_H2.sliceFun,
        OMA.P_mo_494950_R1_H2.pt_apply0, OMA.P_mo_494950_R1_H2.pt_apply1]
      rw [show t' + (j.1 : ℝ) * lenSlice = t by dsimp [t']; ring]
      exact heq
  · have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have h_eps : 4 / ((q : ℝ) * (n : ℝ)) < ε := by
      rw [div_lt_iff₀ (mul_pos hq_pos hn_pos)]
      have h1 : 4 < (q : ℝ) * ((n : ℝ) * ε) := (div_lt_iff₀ (mul_pos hn_pos hε)).mp hq_eps
      linarith
    have hw_eq : w = 1 / (2 * (q : ℝ)) := by simp [w, Nat.cast_mul, Nat.cast_ofNat]
    calc
      w * lenSlice = (1 / (2 * (q : ℝ))) * (L / (n : ℝ)) := by rw [hw_eq]
      _ < (1 / (2 * (q : ℝ))) * ((12 * (q : ℝ) + 8) / (n : ℝ)) := by
        apply mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hL_lt hn_pos)
        positivity
      _ = 6 / (n : ℝ) + 4 / ((q : ℝ) * (n : ℝ)) := by
        field_simp
        ring
      _ < 6 / (n : ℝ) + ε := by linarith