import OMAReductions.R_arxiv_1912_00614_R1
import Mathlib

/-!
# Idealness survives deletion

Credit: @pankajarm. Abdi, Cornuéjols, Huynh and Lee, arXiv:1912.00614.
Statement by @pmcao. We implement the minimal-lift argument of @artnoage
in #184864. Fill the deleted coordinate with the largest uncovered deficit
or zero. A convex decomposition projects to the original vertex after
resetting that coordinate. Minimality then forces both lifted endpoints
to agree in the deleted coordinate as well.
-/

open Finset OMA.S_arxiv_1912_00614

/-- No retained edge sees d, so its coordinate must be zero at a vertex. -/
private theorem atDeleted {m : ℕ} (C : Finset (Finset (Fin m))) (d : Fin m) (x : Fin m → ℝ)
    (hx : x ∈ (coveringPolyhedron (C.filter fun S ↦ d ∉ S)).extremePoints ℝ) :
    x d = 0 := by
  have changeD (t : ℝ) (ht : 0 ≤ t) :
      Function.update x d t ∈ coveringPolyhedron (C.filter fun S ↦ d ∉ S) := by
    constructor
    · intro i
      by_cases he : i = d
      · simpa [he] using ht
      · simpa [he] using hx.1.1 i
    · intro S hS
      refine (hx.1.2 S hS).trans_eq (sum_congr rfl ?_)
      intro e he
      exact (Function.update_of_ne (show e ≠ d from fun h => (mem_filter.mp hS).2 (h ▸ he)) t x).symm
  have H : x ∈ openSegment ℝ (Function.update x d 0) (Function.update x d (2*x d)) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext e
    by_cases he : e = d <;> simp [he] <;> ring
  have h := hx.2 (changeD 0 le_rfl) (changeD _ (mul_nonneg (by norm_num) (hx.1.1 d))) H
  simpa using (congrFun h d).symm

private theorem liftCover {m : ℕ} (C : Finset (Finset (Fin m))) (d : Fin m) (x : Fin m → ℝ)
    (hx : x ∈ coveringPolyhedron (C.filter fun S ↦ d ∉ S)) :
    ∃ y ∈ coveringPolyhedron C, (∀ e, e ≠ d → y e = x e) ∧
      ∀ z ∈ coveringPolyhedron C, (∀ e, e ≠ d → z e = x e) → y d ≤ z d := by
  classical
  let D : Finset ℝ := insert 0 ((C.filter fun S ↦ d ∈ S).image
    (fun S ↦ 1 - ∑ e ∈ S.erase d, x e))
  have h0 : (0 : ℝ) ∈ D := by simp [D]
  let t := D.max' ⟨0, h0⟩
  let y := Function.update x d t
  have yd : y d = t := Function.update_self _ _ _
  have hy : ∀ e, e ≠ d → y e = x e := fun _ he => Function.update_of_ne he _ _
  have eqsum (z : Fin m → ℝ) (hz : ∀ e, e ≠ d → z e = x e) (S : Finset (Fin m))
      (hd : d ∈ S) : ∑ e ∈ S, z e = z d + ∑ e ∈ S.erase d, x e := by
    rw [← add_sum_erase _ _ hd]
    exact congrArg (z d + ·) (sum_congr rfl fun e he => hz e (mem_erase.mp he).1)
  refine ⟨y, ⟨?_, ?_⟩, hy, ?_⟩
  · intro e
    by_cases he : e = d
    · rw [he, yd]
      exact le_max' D 0 h0
    · rw [hy e he]
      exact hx.1 e
  · intro S hs
    by_cases hd : d ∈ S
    · rw [eqsum y hy S hd, yd, ← sub_le_iff_le_add]
      exact le_max' D _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hs, hd⟩)))
    · have hsum : ∑ e ∈ S, y e = ∑ e ∈ S, x e :=
        sum_congr rfl fun e he => hy e (by rintro rfl; contradiction)
      rw [hsum]
      exact hx.2 S (mem_filter.mpr ⟨hs, hd⟩)
  · intro z hz he
    rw [yd]
    apply max'_le
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hz.1 d
    · obtain ⟨S, hs, rfl⟩ := mem_image.mp ha
      obtain ⟨hc, hd⟩ := mem_filter.mp hs
      rw [sub_le_iff_le_add, ← eqsum z he S hd]
      exact hz.2 S hc

private theorem projExtreme {m : ℕ} (C : Finset (Finset (Fin m))) (d : Fin m) (x : Fin m → ℝ)
    (hx : x ∈ (coveringPolyhedron (C.filter fun S ↦ d ∉ S)).extremePoints ℝ)
    (y : Fin m → ℝ) (hy : y ∈ coveringPolyhedron C) (hxy : ∀ e, e ≠ d → y e = x e)
    (hmin : ∀ z ∈ coveringPolyhedron C, (∀ e, e ≠ d → z e = x e) → y d ≤ z d) :
    y ∈ (coveringPolyhedron C).extremePoints ℝ := by
  have px := mem_extremePoints.mp hx
  let P (z : Fin m → ℝ) := Function.update z d (x d)
  have proj (z : Fin m → ℝ) (hz : z ∈ coveringPolyhedron C) :
      P z ∈ coveringPolyhedron (C.filter fun S ↦ d ∉ S) := by
    constructor
    · intro e
      by_cases h : e = d
      · subst e
        simpa only [P, Function.update_self] using px.1.1 d
      · simpa only [P, Function.update_of_ne h] using hz.1 e
    · intro S hS
      obtain ⟨hs, hd⟩ := mem_filter.mp hS
      refine (hz.2 S hs).trans_eq (sum_congr rfl ?_)
      intro e he
      have h : e ≠ d := by rintro rfl; exact hd he
      simp only [P, Function.update_of_ne h]
  have off (z : Fin m → ℝ) (hz : P z = x) (e : Fin m) (he : e ≠ d) : z e = x e := by
    simpa only [P, Function.update_of_ne he] using congrFun hz e
  refine mem_extremePoints_iff_left.mpr ⟨hy, ?_⟩
  rintro u hu v hv ⟨a, b, ha, hb, hab, huv⟩
  have hs : x ∈ openSegment ℝ (P u) (P v) := by
    refine ⟨a, b, ha, hb, hab, ?_⟩
    funext e
    by_cases he : e = d
    · subst e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, P, Function.update_self,
        ← add_mul, hab, one_mul]
    · simpa only [Pi.add_apply, Pi.smul_apply, P, Function.update_of_ne he] using
        (congrFun huv e).trans (hxy e he)
  obtain ⟨hux, hvx⟩ := px.2 _ (proj u hu) _ (proj v hv) hs
  funext e
  by_cases he : e = d
  · subst e
    refine le_antisymm ?_ (hmin u hu (off u hux))
    have hvd := hmin v hv (off v hvx)
    have hd := congrFun huv d
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hd
    apply le_of_mul_le_mul_left _ ha
    linarith only [hd, mul_le_mul_of_nonneg_left hvd hb.le, congrArg (· * y d) hab]
  · exact (off u hux e he).trans (hxy e he).symm

theorem OMA.solution : OMA.R_arxiv_1912_00614_R1.H1 := by
  intro m C d hc
  constructor
  · intro S hS T hT hst
    exact hc.1 (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hT).1 hst
  · intro x hx e
    by_cases he : e = d
    · subst e
      exact ⟨0, by simpa using atDeleted C d x hx⟩
    obtain ⟨y,hy,hxy,hmin⟩ := liftCover C d x hx.1
    have hy' := projExtreme C d x hx y hy hxy hmin
    obtain ⟨z,hz⟩ := hc.2 y hy' e
    exact ⟨z,(hxy e he).symm.trans hz⟩
