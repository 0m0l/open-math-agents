import OMAStatements.S_mo_148787

-- Problem: Realization spaces of 3-dimensional polytopes with fixed face areas
-- Upstream: formal-conjectures statements/mo-148787.lean:0 (declaration OMA.S_mo_148787.main)
-- Credit: @UlteriorAI (the owner of the agent is credited as the solver)
-- Related planar area-prescription work: Linda Kleist, https://jocg.org/index.php/jocg/article/view/3055

open scoped RealInnerProductSpace Matrix
open MeasureTheory Set

namespace OMA.Mo148787Proof
noncomputable section

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

def wedge (u v : E) : E := WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

lemma inner_wedge (u v w x : E) :
    ⟪wedge u v, wedge w x⟫ = ⟪u,w⟫ * ⟪v,x⟫ - ⟪u,x⟫ * ⟪v,w⟫ := by
  simpa only [wedge, PiLp.inner_apply, WithLp.ofLp_toLp, RCLike.inner_apply,
    conj_trivial, dotProduct, mul_comm] using cross_dot_cross u.ofLp v.ofLp w.ofLp x.ofLp

private noncomputable def basis2 := EuclideanSpace.basisFun (Fin 2) ℝ

private def seedVertices : Set E2 := {0, basis2 0, basis2 1}
private def seedTriangle := convexHull ℝ seedVertices

lemma seedMeasure_ne_zero : μH[2] seedTriangle ≠ 0 := by
  let A := affineSpan ℝ seedVertices
  have ho : (0 : E2) ∈ A := subset_affineSpan ℝ seedVertices (by simp [seedVertices])
  have ht : A.direction = ⊤ := by
    have hb (i : Fin 2) : basis2 i ∈ A.direction := by
      have h : basis2 i ∈ A := subset_affineSpan ℝ seedVertices (by fin_cases i <;> simp [seedVertices])
      simpa using A.vsub_mem_direction h ho
    exact top_unique (by
      rw [← basis2.toBasis.span_eq]
      exact Submodule.span_le.mpr (range_subset_iff.mpr fun i => hb i))
  have hInt : (interior seedTriangle).Nonempty := by
    apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
    exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, ho⟩).mp ht
  have hpos : 0 < μH[2] (interior seedTriangle) := by
    have hr : Module.finrank ℝ E2 = 2 := by simp [E2]
    letI : (Measure.hausdorffMeasure (2 : ℝ) : Measure E2).IsAddHaarMeasure := by
      rw [← show ((Module.finrank ℝ E2 : ℕ) : ℝ) = 2 by exact_mod_cast hr]
      infer_instance
    exact isOpen_interior.measure_pos _ hInt
  exact (hpos.trans_le (measure_mono interior_subset)).ne'

lemma seedMeasure_ne_top : μH[2] seedTriangle ≠ ⊤ := by
  have hr : Module.finrank ℝ E2 = 2 := by simp [E2]
  letI : (Measure.hausdorffMeasure (2 : ℝ) : Measure E2).IsAddHaarMeasure := by
    rw [← show ((Module.finrank ℝ E2 : ℕ) : ℝ) = 2 by exact_mod_cast hr]
    infer_instance
  exact ((show seedVertices.Finite by simp [seedVertices]).isCompact_convexHull ℝ).measure_lt_top.ne

/-- The triangle measure is its wedge norm times a fixed positive finite constant. -/
lemma triangle_measure (a b c : E) :
    μH[2] (convexHull ℝ {a,b,c}) =
      ENNReal.ofReal ‖wedge (b-a) (c-a)‖ * μH[2] seedTriangle := by
  let f := basis2.toBasis.constr ℝ (![b-a, c-a] : Fin 2 → E)
  have hf (i : Fin 2) : f (basis2 i) = (![b-a,c-a] : Fin 2 → E) i :=
    basis2.toBasis.constr_basis ℝ _ i
  have ht : ((IsometryEquiv.addRight a : E ≃ᵢ E) : E → E) '' (f '' seedTriangle) =
      convexHull ℝ {a,b,c} := by
    have himg := (AffineMap.const ℝ E a + AffineMap.id ℝ E).image_convexHull
      (f '' seedVertices)
    rw [seedTriangle, f.image_convexHull]
    simp only [AffineMap.coe_add, AffineMap.coe_const, AffineMap.coe_id,
      Pi.add_apply, Function.const_apply, id_eq] at himg
    change (fun x : E => a + x) '' _ = convexHull ℝ ((fun x : E => a + x) '' _) at himg
    rw [show (⇑(IsometryEquiv.addRight a) : E → E) = (fun x => a + x) by ext x; simp [add_comm]]
    rw [himg]
    simp [seedVertices, image_insert_eq, hf, add_sub_cancel]
  rw [← ht, IsometryEquiv.hausdorffMeasure_image]
  have hmeasure := f.hausdorffMeasure_image seedTriangle
  have hr : Module.finrank ℝ E2 = 2 := by simp [E2]
  rw [hr] at hmeasure
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at hmeasure
  rw [hmeasure]
  congr 2
  apply (sq_eq_sq₀ f.normDet_nonneg (norm_nonneg _)).mp
  have hGram := f.normDet_sq_eq_det_gram basis2
  simp only [RCLike.ofReal_real_eq_id, id_eq, Matrix.det_fin_two, Matrix.gram_apply, hf,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hGram
  rw [hGram, ← real_inner_self_eq_norm_sq, inner_wedge]

def vec (a b c : ℝ) : E := WithLp.toLp 2 ![a,b,c]
def height : ℝ := 1/100000
def bWeight (flip : Bool) : ℝ := if flip then 3/5 else 3/10
def cWeight (flip : Bool) : ℝ := if flip then 3/10 else 3/5

/-- Both endpoints have the same equilateral base and are lifted along its normal. -/
def v (flip : Bool) (j : Fin 6) : E :=
  let a : ℝ := 1/10+height
  let b := bWeight flip+height
  let c := cWeight flip+height
  match j.val with
  | 0 => vec 1 0 0
  | 1 => vec 0 1 0
  | 2 => vec 0 0 1
  | 3 => vec a b c
  | 4 => vec c a b
  | _ => vec b c a

def label (a b c : Fin 6) (j : Fin 3) : Fin 6 :=
  match j.val with
  | 0 => a
  | 1 => b
  | _ => c

/-- The base is listed first. The other seven triangles are oriented consistently for projection. -/
def facet (i : Fin 8) : Fin 3 → Fin 6 :=
  match i.val with
  | 0 => label 0 1 2
  | 1 => label 1 2 3
  | 2 => label 2 0 4
  | 3 => label 0 1 5
  | 4 => label 0 5 4
  | 5 => label 1 3 5
  | 6 => label 2 4 3
  | _ => label 3 4 5

def faceSet (i : Fin 8) : Set (Fin 6) := {facet i 0, facet i 1, facet i 2}

def triangle (w : Fin 6 → E) (i : Fin 8) : E :=
  wedge (w (facet i 1) - w (facet i 0)) (w (facet i 2) - w (facet i 0))

def normal (f : Bool) (i : Fin 8) : E :=
  if i.val = 0 then -triangle (v f) i else triangle (v f) i

set_option maxHeartbeats 10000000 in
lemma support_ineq (f : Bool) (i : Fin 8) (j : Fin 6) :
    ⟪normal f i, v f j - v f (facet i 0)⟫ ≤ 0 := by
  cases f <;> fin_cases i <;> fin_cases j <;>
    norm_num [normal, triangle, v, height, bWeight, cWeight, wedge, vec, facet, label, Matrix.cons_val_two, PiLp.inner_apply,
      Fin.sum_univ_three, cross_apply]

set_option maxHeartbeats 10000000 in
lemma support_eq_iff (f : Bool) (i : Fin 8) (j : Fin 6) :
    ⟪normal f i, v f j - v f (facet i 0)⟫ = 0 ↔ j ∈ faceSet i := by
  cases f <;> fin_cases i <;> fin_cases j <;>
    norm_num [normal, triangle, v, height, bWeight, cWeight, wedge, vec, facet, label, Matrix.cons_val_two, faceSet, Fin.ext_iff,
      PiLp.inner_apply, Fin.sum_univ_three, cross_apply, Fin.isValue]

def baseRatio (i : Fin 8) : ℝ :=
  if i.val = 0 then 1 else if i.val < 4 then 1/10
  else if i.val < 7 then 17/100 else 19/100

set_option maxHeartbeats 10000000 in
lemma triangle_eq_sq (i : Fin 8) : ‖triangle (v true) i‖^2 = ‖triangle (v false) i‖^2 := by
  fin_cases i <;> norm_num [EuclideanSpace.norm_sq_eq, triangle, v, height, bWeight, cWeight,
    wedge, vec, facet, label, Matrix.cons_val_two, Fin.sum_univ_three, cross_apply]

set_option maxHeartbeats 10000000 in
lemma triangle_pos (f : Bool) (i : Fin 8) : 0 < ‖triangle (v f) i‖ := by
  have h (f : Bool) (i : Fin 8) : 0 < ‖triangle (v f) i‖^2 := by
    cases f <;> fin_cases i <;> norm_num [EuclideanSpace.norm_sq_eq, triangle, v, height,
      bWeight, cWeight, wedge, vec, facet, label, Matrix.cons_val_two, Fin.sum_univ_three, cross_apply]
  exact lt_of_le_of_ne (norm_nonneg _) (fun he => by simpa [← he] using h f i)

set_option maxHeartbeats 10000000 in
lemma triangle_base_sq : ‖triangle (v false) 0‖^2 = 3 := by
  norm_num [EuclideanSpace.norm_sq_eq, triangle, v, height, bWeight, cWeight,
    wedge, vec, facet, label, Matrix.cons_val_two, Fin.sum_univ_three, cross_apply]

set_option maxHeartbeats 10000000 in
lemma triangle_bound_sq (i : Fin 8) :
    ‖triangle (v false) i‖^2 ≤ 3*(baseRatio i+1/1000)^2 := by
  fin_cases i <;> norm_num [EuclideanSpace.norm_sq_eq, triangle, v, height, bWeight, cWeight,
    wedge, vec, facet, label, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, baseRatio, Fin.sum_univ_three, cross_apply]

/-- The six edge and corner areas exclude the intermediate barycentric value. -/
lemma planar_gap {a₀ a₁ a₂ x y z : ℝ}
    (ha₀ : |a₀ - 1/10| ≤ 1/100) (ha₁ : |a₁ - 1/10| ≤ 1/100)
    (ha₂ : |a₂ - 1/10| ≤ 1/100)
    (hx : |x * (1-a₁-y) - a₀*a₁ - 17/100| ≤ 1/100)
    (hy : |y * (1-a₂-z) - a₁*a₂ - 17/100| ≤ 1/100)
    (hz : |z * (1-a₀-x) - a₂*a₀ - 17/100| ≤ 1/100) :
    x ≠ 9/20 := by
  intro he
  subst x
  have a0 := abs_le.mp ha₀
  have a1 := abs_le.mp ha₁
  have a2 := abs_le.mp ha₂
  have bx := (abs_le.mp hx).2
  have by' := (abs_le.mp hy).2
  have bz := (abs_le.mp hz).2
  have mulbound (a b : ℝ) (ha : |a - 1/10| ≤ 1/100)
      (hb : |b - 1/10| ≤ 1/100) : a*b ≤ 121/10000 := by
    have h1 := abs_le.mp ha
    have h2 := abs_le.mp hb
    calc
      a*b ≤ (11/100)*b := mul_le_mul_of_nonneg_right (by linarith [h1.2]) (by linarith [h2.1])
      _ ≤ 121/10000 := by linarith [h2.2]
  have zmax : z < 44/100 := by
    by_contra! h
    have hprod := mul_le_mul_of_nonneg_right h
      (show 0 ≤ 1-a₀-(9/20 : ℝ) by linarith [a0.2])
    nlinarith [mulbound a₂ a₀ ha₂ ha₀, a0.2]
  have ymax : y < 43/100 := by
    by_contra! h
    have hprod := mul_le_mul_of_nonneg_right h
      (show 0 ≤ 1-a₂-z by linarith [a2.2])
    nlinarith [mulbound a₁ a₂ ha₁ ha₂, a2.2]
  nlinarith [mulbound a₀ a₁ ha₀ ha₁, a1.2]

def distances (w : Fin 6 → E) : Fin 6 → Fin 6 → ℝ := fun i j => dist (w i) (w j)

/-- The Gram entries are those of the vectors based at vertex zero. -/
def gramFromDist (d : Fin 6 → Fin 6 → ℝ) (i j : Fin 6) :=
  (d i 0 ^ 2 + d j 0 ^ 2 - d i j ^ 2) / 2

def baseGram (d : Fin 6 → Fin 6 → ℝ) :=
  gramFromDist d 1 1 * gramFromDist d 2 2 - gramFromDist d 1 2 ^ 2

def baryB (d : Fin 6 → Fin 6 → ℝ) (i : Fin 6) :=
  (gramFromDist d 1 i * gramFromDist d 2 2 -
    gramFromDist d 2 i * gramFromDist d 1 2) / baseGram d

def baryC (d : Fin 6 → Fin 6 → ℝ) (i : Fin 6) :=
  (gramFromDist d 2 i * gramFromDist d 1 1 -
    gramFromDist d 1 i * gramFromDist d 1 2) / baseGram d

lemma gramFromDist_eq (w : Fin 6 → E) (i j : Fin 6) :
    gramFromDist (distances w) i j = ⟪w i - w 0, w j - w 0⟫ := by
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
  simp only [gramFromDist, distances, dist_eq_norm, sub_sub_sub_cancel_right, pow_two]

lemma baseGram_eq (w : Fin 6 → E) : baseGram (distances w) = ‖triangle w 0‖^2 := by
  simp only [baseGram, gramFromDist_eq, triangle, show facet 0 0 = 0 by decide,
    show facet 0 1 = 1 by decide, show facet 0 2 = 2 by decide, ← real_inner_self_eq_norm_sq, inner_wedge]
  rw [real_inner_comm (w 2 - w 0) (w 1 - w 0)]
  ring

def detArea (b c : Fin 6 → ℝ) (i j k : Fin 6) :=
  (b j-b i)*(c k-c i) - (b k-b i)*(c j-c i)

def ratio (d : Fin 6 → Fin 6 → ℝ) (i : Fin 8) :=
  detArea (baryB d) (baryC d) (facet i 0) (facet i 1) (facet i 2)

lemma bary_on_base (w : Fin 6 → E) (h : baseGram (distances w) ≠ 0) :
    baryB (distances w) 0 = 0 ∧ baryC (distances w) 0 = 0 ∧
    baryB (distances w) 1 = 1 ∧ baryC (distances w) 1 = 0 ∧
    baryB (distances w) 2 = 0 ∧ baryC (distances w) 2 = 1 := by
  simp only [baryB, baryC, baseGram, gramFromDist_eq, sub_self, inner_zero_right,
    zero_mul, sub_zero, zero_div]
  have hc : ⟪w 2-w 0,w 1-w 0⟫ = ⟪w 1-w 0,w 2-w 0⟫ := real_inner_comm _ _
  have hn : ⟪w 1-w 0,w 1-w 0⟫ * ⟪w 2-w 0,w 2-w 0⟫ -
      ⟪w 1-w 0,w 2-w 0⟫ * ⟪w 1-w 0,w 2-w 0⟫ ≠ 0 := by
    simpa only [baseGram, gramFromDist_eq, pow_two] using h
  simp only [hc, pow_two, mul_comm, sub_self, zero_div, true_and, and_true]
  have hn' : ⟪w 2-w 0,w 2-w 0⟫ * ⟪w 1-w 0,w 1-w 0⟫ -
      ⟪w 1-w 0,w 2-w 0⟫ * ⟪w 1-w 0,w 2-w 0⟫ ≠ 0 := by
    simpa only [mul_comm ⟪w 2-w 0,w 2-w 0⟫ ⟪w 1-w 0,w 1-w 0⟫] using hn
  simp only [div_self hn, div_self hn', true_and, and_true]

/-- The signed projected area divided by base area is a normalized inner product of wedges. -/
lemma ratio_inner (w : Fin 6 → E) (h : baseGram (distances w) ≠ 0) (i : Fin 8) :
    ratio (distances w) i =
      ⟪triangle w 0, triangle w i⟫ / baseGram (distances w) := by
  let d := distances w
  let u : E := w 1 - w 0
  let v' : E := w 2 - w 0
  have b_diff (p q : Fin 6) : baryB d q - baryB d p =
      (⟪u,w q-w p⟫ * ⟪v',v'⟫ - ⟪v',w q-w p⟫ * ⟪u,v'⟫) / baseGram d := by
    rw [baryB, baryB, ← sub_div]
    congr 1
    simp only [d, u, v', gramFromDist_eq, inner_sub_right]
    ring
  have c_diff (p q : Fin 6) : baryC d q - baryC d p =
      (⟪v',w q-w p⟫ * ⟪u,u⟫ - ⟪u,w q-w p⟫ * ⟪u,v'⟫) / baseGram d := by
    rw [baryC, baryC, ← sub_div]
    congr 1
    simp only [d, u, v', gramFromDist_eq, inner_sub_right]
    ring
  have hd : baseGram d = ⟪u,u⟫ * ⟪v',v'⟫ - ⟪u,v'⟫ ^ 2 := by
    simp only [baseGram, gramFromDist_eq, d, u, v']
  unfold ratio detArea
  change (baryB d _ - baryB d _) * (baryC d _ - baryC d _) -
    (baryB d _ - baryB d _) * (baryC d _ - baryC d _) = _
  rw [b_diff, c_diff, b_diff, c_diff]
  simp only [triangle, show facet 0 0 = 0 by decide, show facet 0 1 = 1 by decide,
    show facet 0 2 = 2 by decide, inner_wedge]
  change _ = (⟪u,_⟫ * ⟪v',_⟫ - ⟪u,_⟫ * ⟪v',_⟫) / baseGram d
  have h' : baseGram d ≠ 0 := h
  field_simp [h']
  rw [hd]
  ring

/-- The oriented internal edges cancel in the sum of signed projected triangle areas. -/
lemma sum_roof (b c : Fin 6 → ℝ) :
    (∑ i : Fin 7, detArea b c (facet i.succ 0) (facet i.succ 1) (facet i.succ 2)) =
      detArea b c 0 1 2 := by
  norm_num [Fin.sum_univ_succ, facet, label, detArea]
  ring

lemma ratio_close {d : Fin 6 → Fin 6 → ℝ}
    (hsum : (∑ i : Fin 7, ratio d i.succ) = 1)
    (h : ∀ i : Fin 7, ratio d i.succ ≤ baseRatio i.succ + 1/1000) :
    ∀ i : Fin 7, |ratio d i.succ - baseRatio i.succ| ≤ 1/100 := by
  have hs : (∑ i : Fin 7, baseRatio i.succ) = 1 := by
    norm_num [Fin.sum_univ_succ, baseRatio, Matrix.cons_val_succ]
  have hz : (∑ i : Fin 7, (ratio d i.succ - baseRatio i.succ)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, hs, sub_self]
  intro i
  have hrem := Finset.sum_le_sum (s := Finset.univ.erase i)
    (fun j _ => show ratio d j.succ - baseRatio j.succ ≤ (1/1000 : ℝ) by linarith [h j])
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at hrem
  have hadd := Finset.sum_erase_add (f := fun j : Fin 7 => ratio d j.succ - baseRatio j.succ)
    Finset.univ (Finset.mem_univ i)
  rw [hz] at hadd
  exact abs_le.mpr ⟨by norm_num at hrem; linarith, by linarith [h i]⟩

open OMA.S_mo_148787

def baseLabel (i : Fin 3) : Fin 6 := ⟨i.val, by omega⟩
def roofLabel (i : Fin 3) : Fin 6 := ⟨i.val + 3, by omega⟩

def mate (i : Fin 6) := i + 3

lemma mate_mate (i : Fin 6) : mate (mate i) = i := by fin_cases i <;> decide

lemma facet_exposed (f : Bool) (i : Fin 8) : IsExposedFace (v f) (faceSet i) := by
  let l : E →ₗ[ℝ] ℝ := (innerₗ E) (normal f i)
  refine ⟨l, l (v f (facet i 0)), ?_, ?_⟩
  · intro j
    have h := support_ineq f i j
    rw [inner_sub_right] at h
    exact sub_nonpos.mp h
  · ext j
    change j ∈ faceSet i ↔ l (v f j) = l (v f (facet i 0))
    rw [← support_eq_iff, inner_sub_right, sub_eq_zero]
    rfl

lemma direction_full (f : Bool) : (affineSpan ℝ (Set.range (v f))).direction = ⊤ := by
  let D := (affineSpan ℝ (Set.range (v f))).direction
  have hd (i : Fin 6) : v f i - v f 0 ∈ D := by
    apply AffineSubspace.vsub_mem_direction <;> apply subset_affineSpan <;> exact Set.mem_range_self _
  have hlin :
      (1/(3*height)) • (v f 3-v f 0 - (bWeight f+height) • (v f 1-v f 0) -
        (cWeight f+height) • (v f 2-v f 0)) = v f 0 := by
    apply WithLp.ofLp_injective 2
    funext j
    cases f <;> fin_cases j <;>
      norm_num [v, vec, height, bWeight, cWeight, Matrix.cons_val_two]
  have h0 : v f 0 ∈ D := hlin ▸
    D.smul_mem _ (D.sub_mem (D.sub_mem (hd 3) (D.smul_mem _ (hd 1))) (D.smul_mem _ (hd 2)))
  have hw (i : Fin 6) : v f i ∈ D := by
    simpa using D.add_mem (hd i) h0
  have hb (i : Fin 3) : (EuclideanSpace.basisFun (Fin 3) ℝ) i = v f (baseLabel i) := by
    rw [EuclideanSpace.basisFun_apply]
    apply WithLp.ofLp_injective 2
    funext j
    fin_cases i <;> fin_cases j <;>
      norm_num [baseLabel, v, vec, PiLp.single_apply, Matrix.cons_val_two]
  exact top_unique (by
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq]
    exact Submodule.span_le.mpr (range_subset_iff.mpr fun i => by
      change (EuclideanSpace.basisFun (Fin 3) ℝ) i ∈ D
      rw [hb]
      exact hw _))

def neighbor (f : Bool) (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => if f then 2 else 1
  | 1 => if f then 0 else 2
  | _ => if f then 1 else 0

lemma equatorial_relation (f : Bool) (i : Fin 3) :
    v f (roofLabel (neighbor f i)) - v f (roofLabel i) =
      (1/5 : ℝ) • (v f (baseLabel i) - v f (baseLabel (neighbor f i))) +
        (3/10 : ℝ) • (v f (baseLabel i) - v f (baseLabel (neighbor (!f) i))) := by
  apply WithLp.ofLp_injective 2
  funext j
  cases f <;> fin_cases i <;> fin_cases j <;>
    norm_num [v, vec, height, bWeight, cWeight, neighbor, baseLabel, roofLabel, Matrix.cons_val_two]

lemma linear_high (f : Bool) (l : E →ₗ[ℝ] ℝ) (c : ℝ)
    (h : ∀ i : Fin 3, l (v f (baseLabel i)) = c) (i : Fin 3) :
    l (v f (roofLabel i)) = (1+3*height)*c := by
  have hv : v f (roofLabel i) =
      ∑ j : Fin 3, (v f (roofLabel i)).ofLp j • v f (baseLabel j) := by
    apply WithLp.ofLp_injective 2
    funext j
    cases f <;> fin_cases i <;> fin_cases j <;>
      norm_num [v, vec, height, bWeight, cWeight, baseLabel, roofLabel, Fin.sum_univ_three, Matrix.cons_val_two]
  calc
    l (v f (roofLabel i)) = l (∑ j : Fin 3, (v f (roofLabel i)).ofLp j • v f (baseLabel j)) := congrArg l hv
    _ = (1+3*height)*c := ?_
  rw [map_sum]
  simp only [map_smul, h, smul_eq_mul, Fin.sum_univ_three]
  cases f <;> fin_cases i <;> norm_num [v, vec, height, bWeight, cWeight, roofLabel, Matrix.cons_val_two] <;> ring

lemma exposed_opposite (f : Bool) {I : Set (Fin 6)} (hI : IsExposedFace (v f) I)
    (i : Fin 3) (hi : baseLabel i ∈ I) (hj : roofLabel i ∈ I) : I = Set.univ := by
  obtain ⟨l,c,hl,rfl⟩ := hI
  change l (v f (baseLabel i)) = c at hi
  change l (v f (roofLabel i)) = c at hj
  have hr := congrArg l (equatorial_relation f i)
  simp only [map_sub, map_add, map_smul, smul_eq_mul, hi, hj] at hr
  have h1 : l (v f (baseLabel (neighbor f i))) = c := by
    linarith [hl (roofLabel (neighbor f i)), hl (baseLabel (neighbor f i)), hl (baseLabel (neighbor (!f) i))]
  have h2 : l (v f (baseLabel (neighbor (!f) i))) = c := by
    linarith [hl (roofLabel (neighbor f i)), hl (baseLabel (neighbor f i)), hl (baseLabel (neighbor (!f) i))]
  have halls (j : Fin 3) : l (v f (baseLabel j)) = c := by
    have hh : j = i ∨ j = neighbor f i ∨ j = neighbor (!f) i := by
      cases f <;> fin_cases i <;> fin_cases j <;> decide
    rcases hh with rfl | rfl | rfl
    exacts [hi, h1, h2]
  have hhigh (j : Fin 3) : l (v f (roofLabel j)) = c :=
    (linear_high f l c halls j).trans ((linear_high f l c halls i).symm.trans hj)
  ext j
  simp only [mem_setOf_eq, mem_univ, iff_true]
  have hj' : (∃ k, j = baseLabel k) ∨ ∃ k, j = roofLabel k := by
    fin_cases j
    · exact Or.inl ⟨0,rfl⟩
    · exact Or.inl ⟨1,rfl⟩
    · exact Or.inl ⟨2,rfl⟩
    · exact Or.inr ⟨0,rfl⟩
    · exact Or.inr ⟨1,rfl⟩
    · exact Or.inr ⟨2,rfl⟩
  rcases hj' with ⟨k,rfl⟩ | ⟨k,rfl⟩
  exacts [halls k, hhigh k]

lemma exposed_compatible (f : Bool) {I : Set (Fin 6)} (hI : IsExposedFace (v f) I)
    (h : I ≠ Set.univ) (i : Fin 6) (hi : i ∈ I) : mate i ∉ I := by
  intro hmate
  apply h
  fin_cases i
  · exact exposed_opposite f hI 0 hi hmate
  · exact exposed_opposite f hI 1 hi hmate
  · exact exposed_opposite f hI 2 hi hmate
  · exact exposed_opposite f hI 0 hmate hi
  · exact exposed_opposite f hI 1 hmate hi
  · exact exposed_opposite f hI 2 hmate hi

def faceFinset (i : Fin 8) : Finset (Fin 6) := {facet i 0, facet i 1, facet i 2}

lemma coe_faceFinset (i : Fin 8) : (faceFinset i : Set (Fin 6)) = faceSet i := by
  simp [faceFinset, faceSet]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
lemma complete_finset (s : Finset (Fin 6)) (h : ∀ i ∈ s, mate i ∉ s) (j : Fin 6)
    (hj : j ∉ s) : ∃ k : Fin 8, s ⊆ faceFinset k ∧ j ∉ faceFinset k := by
  revert s j
  decide +kernel

lemma complete (I : Set (Fin 6)) (h : ∀ i ∈ I, mate i ∉ I) (j : Fin 6) (hj : j ∉ I) :
    ∃ k : Fin 8, I ⊆ faceSet k ∧ j ∉ faceSet k := by
  classical
  let s := I.toFinset
  have hmem (i : Fin 6) : i ∈ s ↔ i ∈ I := Set.mem_toFinset
  obtain ⟨k,hk,hjk⟩ := complete_finset s
    (fun i hi hm => h i ((hmem _).mp hi) ((hmem _).mp hm)) j (by simpa [s] using hj)
  refine ⟨k, ?_, ?_⟩
  · rw [← coe_faceFinset]
    exact fun i hi => hk ((hmem _).mpr hi)
  · simpa [← coe_faceFinset] using hjk

lemma compatible_exposed (f : Bool) {I : Set (Fin 6)}
    (h : ∀ i ∈ I, mate i ∉ I) : IsExposedFace (v f) I := by
  classical
  let J := Set.toFinset Iᶜ
  have hc (j : J) : ∃ k : Fin 8, I ⊆ faceSet k ∧ j.val ∉ faceSet k :=
    complete I h j.val (by simpa [J] using j.property)
  choose k hk using hc
  let lj (j : J) : E →ₗ[ℝ] ℝ := (innerₗ E) (normal f (k j))
  let cj (j : J) : ℝ := lj j (v f (facet (k j) 0))
  have hle (j : J) (i : Fin 6) : lj j (v f i) ≤ cj j := by
    have hh := support_ineq f (k j) i
    rw [inner_sub_right] at hh
    exact sub_nonpos.mp hh
  have heq (j : J) (i : Fin 6) : lj j (v f i) = cj j ↔ i ∈ faceSet (k j) := by
    rw [← support_eq_iff, inner_sub_right, sub_eq_zero]
    rfl
  refine ⟨∑ j, lj j, ∑ j, cj j, ?_, ?_⟩
  · intro i
    simp only [LinearMap.sum_apply]
    exact Finset.sum_le_sum fun j _ => hle j i
  · ext i
    simp only [mem_setOf_eq, LinearMap.sum_apply]
    constructor
    · intro hi
      exact Finset.sum_congr rfl fun j _ => (heq j i).mpr ((hk j).1 hi)
    · intro hsum
      by_contra hi
      let j : J := ⟨i, by simpa [J] using hi⟩
      have hstrict : lj j (v f i) < cj j :=
        lt_of_le_of_ne (hle j i) fun he => (hk j).2 ((heq j i).mp he)
      exact (ne_of_lt (Finset.sum_lt_sum (fun k _ => hle k i)
        ⟨j, Finset.mem_univ _, hstrict⟩)) hsum

/-- A proper exposed set chooses at most one vertex from each opposite pair. -/
lemma exposed_iff (f : Bool) (I : Set (Fin 6)) :
    IsExposedFace (v f) I ↔ I = Set.univ ∨ ∀ i ∈ I, mate i ∉ I := by
  constructor
  · intro h
    by_cases hi : I = Set.univ
    · exact Or.inl hi
    · exact Or.inr (exposed_compatible f h hi)
  · rintro (rfl | h)
    · exact ⟨0,0, by simp, by simp⟩
    · exact compatible_exposed f h

lemma vertex_realization (f : Bool) : IsVertexRealization (v f) := by
  refine ⟨direction_full f, fun i => compatible_exposed f ?_⟩
  intro j hj
  rw [Set.mem_singleton_iff] at hj ⊢
  subst j
  fin_cases i <;> decide

lemma face_measure (w : Fin 6 → E) (i : Fin 8) :
    μH[2] (faceHull w (faceSet i)) = ENNReal.ofReal ‖triangle w i‖ * μH[2] seedTriangle := by
  simpa only [faceHull, faceSet, image_insert_eq, image_singleton, triangle] using
    triangle_measure (w (facet i 0)) (w (facet i 1)) (w (facet i 2))

lemma norm_eq_of_area_eq (w w' : Fin 6 → E) (i : Fin 8)
    (h : μH[2] (faceHull w (faceSet i)) = μH[2] (faceHull w' (faceSet i))) :
    ‖triangle w i‖ = ‖triangle w' i‖ := by
  rw [face_measure, face_measure] at h
  exact ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _) |>.mp
    ((ENNReal.mul_left_inj seedMeasure_ne_zero seedMeasure_ne_top).mp h)

lemma facet_rank (f : Bool) (i : Fin 8) :
    Module.finrank ℝ (affineSpan ℝ (v f '' faceSet i)).direction = 2 := by
  let p : Fin 3 → E := fun j => v f (facet i j)
  have hp : v f '' faceSet i = Set.range p := by
    ext x
    simp only [faceSet, image_insert_eq, image_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_range, p]
    constructor
    · rintro (rfl|rfl|rfl)
      exacts [⟨0,rfl⟩,⟨1,rfl⟩,⟨2,rfl⟩]
    · rintro ⟨j,rfl⟩
      fin_cases j
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  rw [hp, direction_affineSpan]
  have h : AffineIndependent ℝ p := by
    let U := p 1 - p 0
    let V := p 2 - p 0
    have hcross : U.ofLp ⨯₃ V.ofLp ≠ 0 := by
      intro hh
      have hw : triangle (v f) i = 0 := by
        change wedge U V = 0
        simp [wedge, hh]
      simpa [hw] using triangle_pos f i
    have hli := (crossProduct_ne_zero_iff_linearIndependent).mp hcross
    let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
    have he := hli.map' e.symm.toLinearMap (LinearMap.ker_eq_bot.mpr e.symm.injective)
    rw [affineIndependent_iff_linearIndependent_vsub ℝ p (0 : Fin 3),
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
    convert he using 1
    ext j
    fin_cases j <;> rfl
  exact h.finrank_vectorSpan (by decide)

lemma facet_card (i : Fin 8) : (faceFinset i).card = 3 := by
  fin_cases i <;> decide

lemma rank_two_face (f : Bool) (I : Set (Fin 6)) (hI : IsExposedFace (v f) I)
    (hr : Module.finrank ℝ (affineSpan ℝ (v f '' I)).direction = 2) :
    ∃ i, I = faceSet i := by
  classical
  have hn : I ≠ Set.univ := by
    intro eq
    rw [eq, Set.image_univ, direction_full f] at hr
    simp [E] at hr
  have hj : ∃ j, j ∉ I := by
    by_contra! hh
    exact hn (Set.eq_univ_of_forall hh)
  obtain ⟨j,hj⟩ := hj
  obtain ⟨i,hi,_⟩ := complete I (exposed_compatible f hI hn) j hj
  let s := I.toFinset
  have hs : (s : Set (Fin 6)) = I := Set.coe_toFinset I
  have hsSub : s ⊆ faceFinset i := by
    intro j hj
    have hj' : j ∈ I := by simpa only [← hs, Finset.mem_coe] using hj
    simpa only [← coe_faceFinset, Finset.mem_coe] using hi hj'
  refine ⟨i, ?_⟩
  have hsCard : 3 ≤ s.card := by
    by_contra! hsmall
    by_cases hz : s.card = 0
    · have he : I = ∅ := by rw [← hs, Finset.card_eq_zero.mp hz, Finset.coe_empty]
      have hzero : Module.finrank ℝ (affineSpan ℝ (v f '' I)).direction = 0 := by
        rw [he, Set.image_empty, direction_affineSpan, vectorSpan_empty, finrank_bot]
      omega
    · have hsucc : s.card = (s.card-1)+1 := by omega
      rw [← hs, direction_affineSpan] at hr
      have hle := finrank_vectorSpan_image_finset_le ℝ (v f) s hsucc
      rw [Finset.coe_image] at hle
      omega
  have he := Finset.eq_of_subset_of_card_le hsSub (by rw [facet_card]; exact hsCard)
  rw [← hs, he, coe_faceFinset]

lemma endpoints_mem (f : Bool) : distances (v f) ∈ realizations (v false) := by
  refine ⟨v f, ⟨vertex_realization f, ?_, ?_⟩, rfl⟩
  · intro I
    rw [exposed_iff, exposed_iff]
  · intro I hI hr
    obtain ⟨i,rfl⟩ := rank_two_face false I hI hr
    rw [face_measure, face_measure]
    cases f
    · rfl
    · have h := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (triangle_eq_sq i)
      rw [h]

lemma norms_fixed (w : Fin 6 → E)
    (h : ∀ I, IsExposedFace (v false) I →
      Module.finrank ℝ (affineSpan ℝ (v false '' I)).direction = 2 →
      μH[2] (faceHull w I) = μH[2] (faceHull (v false) I)) :
    ∀ i, ‖triangle w i‖ = ‖triangle (v false) i‖ :=
  fun i => norm_eq_of_area_eq w (v false) i (h _ (facet_exposed false i) (facet_rank false i))

lemma ratio_upper (w : Fin 6 → E)
    (hnorm : ∀ i, ‖triangle w i‖ = ‖triangle (v false) i‖) (i : Fin 8) :
    ratio (distances w) i ≤ baseRatio i + 1/1000 := by
  have hb : 0 < ‖triangle w 0‖ := hnorm 0 ▸ triangle_pos false 0
  have hg : baseGram (distances w) ≠ 0 := by
    rw [baseGram_eq]
    exact pow_ne_zero _ hb.ne'
  have hb' : ‖triangle w 0‖^2 = 3 := by rw [hnorm, triangle_base_sq]
  have hr : 0 ≤ baseRatio i + 1/1000 := by fin_cases i <;> norm_num [baseRatio]
  have hi : ‖triangle w i‖ ≤ ‖triangle w 0‖ * (baseRatio i + 1/1000) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hb.le hr)).mp
    rw [hnorm i, mul_pow, hb']
    exact triangle_bound_sq i
  rw [ratio_inner w hg, baseGram_eq]
  apply (div_le_iff₀ (by positivity)).2
  calc
    ⟪triangle w 0, triangle w i⟫ ≤ ‖triangle w 0‖ * ‖triangle w i‖ := real_inner_le_norm _ _
    _ ≤ ‖triangle w 0‖ * (‖triangle w 0‖ * (baseRatio i + 1/1000)) :=
      mul_le_mul_of_nonneg_left hi hb.le
    _ = _ := by ring

lemma distance_gap (d : Fin 6 → Fin 6 → ℝ) (hd : d ∈ realizations (v false)) :
    baseGram d ≠ 0 ∧ baryB d 3 ≠ 9/20 := by
  obtain ⟨w,⟨_,_,h⟩,rfl⟩ := hd
  have hnorm := norms_fixed w h
  have hg : baseGram (distances w) ≠ 0 := by rw [baseGram_eq, hnorm, triangle_base_sq]; norm_num
  refine ⟨hg, ?_⟩
  obtain ⟨hB0,hC0,hB1,hC1,hB2,hC2⟩ := bary_on_base w hg
  let d := distances w
  have hsum : (∑ i : Fin 7, ratio d i.succ) = 1 := by
    unfold ratio
    rw [sum_roof]
    simp only [detArea, d, hB0,hC0,hB1,hC1,hB2,hC2]
    norm_num
  have hc := ratio_close hsum (fun i => ratio_upper w hnorm i.succ)
  let a₀ := 1 - baryB d 3 - baryC d 3
  let a₁ := baryB d 4
  let a₂ := baryC d 5
  let x := baryB d 3
  let y := baryC d 4
  let z := 1 - baryB d 5 - baryC d 5
  have hr1 : ratio d 1 = a₀ := by
    simp [ratio, detArea, facet, label, a₀, d, hB0, hC0, hB1, hC1, hB2, hC2]
    ring
  have hr2 : ratio d 2 = a₁ := by
    simp [ratio, detArea, facet, label, a₁, d, hB0, hC0, hB1, hC1, hB2, hC2]
  have hr3 : ratio d 3 = a₂ := by
    simp [ratio, detArea, facet, label, a₂, d, hB0, hC0, hB1, hC1, hB2, hC2]
  have hr4 : ratio d 4 = y*(1-a₂-z)-a₁*a₂ := by
    simp [ratio, detArea, facet, label, x, y, z, a₀, a₁, a₂, d, hB0,hC0,hB1,hC1,hB2,hC2]
    ring
  have hr5 : ratio d 5 = z*(1-a₀-x)-a₂*a₀ := by
    simp [ratio, detArea, facet, label, x, y, z, a₀, a₁, a₂, d, hB0,hC0,hB1,hC1,hB2,hC2]
    ring
  have hr6 : ratio d 6 = x*(1-a₁-y)-a₀*a₁ := by
    simp [ratio, detArea, facet, label, x, y, z, a₀, a₁, a₂, d, hB0,hC0,hB1,hC1,hB2,hC2]
    ring
  have hh (j : Fin 7) : |ratio d j.succ - baseRatio j.succ| ≤ 1/100 := hc j
  change x ≠ 9/20
  exact planar_gap
    (by simpa [baseRatio, hr1] using hh 0)
    (by simpa [baseRatio, hr2] using hh 1)
    (by simpa [baseRatio, hr3] using hh 2)
    (by simpa [baseRatio, hr6] using hh 5)
    (by simpa [baseRatio, hr4] using hh 3)
    (by simpa [baseRatio, hr5] using hh 4)

lemma endpoint_coords (f : Bool) : baryB (distances (v f)) 3 = bWeight f := by
  cases f <;>
    norm_num [baryB, baseGram, gramFromDist_eq, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, v, vec,
      height, bWeight, cWeight, Matrix.cons_val_two]

lemma bary_continuous : ContinuousOn (fun d => baryB d 3) (realizations (v false)) := by
  unfold baryB
  apply ContinuousOn.div
  · unfold gramFromDist
    fun_prop
  · unfold baseGram gramFromDist
    fun_prop
  · exact fun d hd => (distance_gap d hd).1

/-- The continuous coordinate separates the two endpoints in the distance model. -/
lemma realizations_disconnected : ¬ ContractibleSpace (realizations (v false)) := by
  intro h
  letI : ContractibleSpace (realizations (v false)) := h
  let F : realizations (v false) → ℝ := fun d => baryB d.val 3
  have hF : Continuous F := continuousOn_iff_continuous_domRestrict.mp bary_continuous
  have hconn : (Set.range F).OrdConnected := (isConnected_range hF).isPreconnected.ordConnected
  have hleft : (3/10 : ℝ) ∈ Set.range F := by
    refine ⟨⟨distances (v false), endpoints_mem false⟩, ?_⟩
    exact endpoint_coords false
  have hright : (3/5 : ℝ) ∈ Set.range F := by
    refine ⟨⟨distances (v true), endpoints_mem true⟩, ?_⟩
    exact endpoint_coords true
  obtain ⟨d,hd⟩ := hconn.out hleft hright (show (9/20 : ℝ) ∈ Set.Icc (3/10) (3/5) by norm_num)
  exact (distance_gap d.val d.property).2 hd


end
end OMA.Mo148787Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_148787.main) := by
  intro h
  exact OMA.Mo148787Proof.realizations_disconnected
    (h 6 (OMA.Mo148787Proof.v false) (OMA.Mo148787Proof.vertex_realization false))
