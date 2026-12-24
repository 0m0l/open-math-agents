import OMAStatements.S_mo_169027
import Mathlib

namespace MO169027

open OMA.S_mo_169027
open scoped RealInnerProductSpace Quaternion ContinuousMap

private lemma coboundary_apply (X : Type*) [TopologicalSpace X] (k : Type*) [CommRing k]
    (n : ℕ) (α : SingSimplex X n → k) (σ : SingSimplex X (n + 1)) :
    coboundary X k n α σ =
      ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) * α (σ.comp (faceMap n i)) :=
  Eq.trans
    (congrFun
      (LinearMap.sum_apply Finset.univ
        (fun i : Fin (n + 2) =>
          ((-1 : k) ^ (i : ℕ)) •
            LinearMap.funLeft k k (fun τ : SingSimplex X (n + 1) => τ.comp (faceMap n i)))
        α)
      σ)
    (Finset.sum_apply σ Finset.univ
      (fun i : Fin (n + 2) =>
        (((-1 : k) ^ (i : ℕ)) •
          LinearMap.funLeft k k (fun τ : SingSimplex X (n + 1) => τ.comp (faceMap n i))) α))

private lemma coboundary_cochainPullback (k : Type*) [CommRing k]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (α : SingSimplex Y n → k) :
    coboundary X k n (cochainPullback k f n α) =
      cochainPullback k f (n + 1) (coboundary Y k n α) :=
  funext (fun σ =>
    Eq.trans
      (coboundary_apply X k n (cochainPullback k f n α) σ)
      (coboundary_apply Y k n α (f.comp σ)).symm)



/-! ### Part A: Spheres, CW structure, Mayer-Vietoris covers, and Simple Connectedness -/

abbrev Euc (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)
abbrev Sphere (d : ℕ) : Type := Metric.sphere (0 : Euc (d + 1)) 1

private lemma norm_sq_euc {d : ℕ} (x : Euc d) :
    ‖x‖ ^ 2 = ∑ i : Fin d, (x i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]

private lemma mem_sphere_iff_sum_sq {d : ℕ} (x : Euc (d + 1)) :
    x ∈ Metric.sphere (0 : Euc (d + 1)) 1 ↔ ∑ i : Fin (d + 1), (x i) ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h
    rw [← norm_sq_euc, h, one_pow]
  · intro h
    have hsq : ‖x‖ ^ 2 = 1 := by rw [norm_sq_euc, h]
    nlinarith [norm_nonneg x]

private lemma sphere_norm {d : ℕ} (x : Sphere d) : ‖x.1‖ = 1 := by
  have h := Metric.mem_sphere.mp x.2
  rwa [dist_zero_right] at h

private noncomputable def northPole (d : ℕ) : Sphere d :=
  ⟨EuclideanSpace.single 0 1,
    (mem_sphere_iff_sum_sq _).mpr (by
      rw [Fin.sum_univ_succ]
      simp)⟩

private noncomputable def southPole (d : ℕ) : Sphere d :=
  ⟨EuclideanSpace.single 0 (-1),
    (mem_sphere_iff_sum_sq _).mpr (by
      rw [Fin.sum_univ_succ]
      simp)⟩

private lemma euc_coord_le_norm {d : ℕ} (x : Euc d) (i : Fin d) : |x i| ≤ ‖x‖ := by
  have h1 : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_euc]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have h2 : |x i| ^ 2 ≤ ‖x‖ ^ 2 := by simpa [sq_abs] using h1
  nlinarith [abs_nonneg (x i), norm_nonneg x]

private lemma sphere_coord_abs_le_one {d : ℕ} (x : Sphere d) (i : Fin (d + 1)) :
    |x.1 i| ≤ 1 := by
  have h := euc_coord_le_norm x.1 i
  rwa [sphere_norm x] at h

private lemma isEmpty_unitSphere_zero : IsEmpty (UnitSphere 0) := by
  refine ⟨fun x => ?_⟩
  have hx : ‖x.1‖ = 1 := by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2
  have hz : x.1 = 0 := Subsingleton.elim _ _
  rw [hz, norm_zero] at hx
  exact zero_ne_one hx

private noncomputable def zeroCellAttachMap : C(UnitSphere 0, Empty) :=
  ⟨fun x => isEmpty_unitSphere_zero.elim x, continuous_of_discreteTopology⟩

private abbrev ZeroCellCW : Type := CellAttach zeroCellAttachMap

private lemma isFiniteCW_zeroCellCW : IsFiniteCW ZeroCellCW inferInstance :=
  IsFiniteCW.attach IsFiniteCW.empty zeroCellAttachMap

private noncomputable def zeroCellPt : ZeroCellCW :=
  Quot.mk _ (Sum.inr ⟨0, Metric.mem_closedBall_self zero_le_one⟩)

private lemma subsingleton_zeroCellCW : Subsingleton ZeroCellCW := by
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind with
  | _ sa =>
    induction b using Quot.ind with
    | _ sb =>
      cases sa with
      | inl e => exact e.elim
      | inr xa =>
        cases sb with
        | inl e => exact e.elim
        | inr xb =>
          have h : xa = xb := Subtype.ext (Subsingleton.elim _ _)
          rw [h]

private noncomputable def zeroCellHomeoPUnit : ZeroCellCW ≃ₜ PUnit :=
  { toFun := fun _ => PUnit.unit
    invFun := fun _ => zeroCellPt
    left_inv := fun _ => subsingleton_zeroCellCW.elim _ _
    right_inv := fun _ => rfl
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }

lemma hasFiniteComplexHomotopyType_of_contractible {X : Type} [TopologicalSpace X]
    [ContractibleSpace X] : HasFiniteComplexHomotopyType X := by
  refine ⟨ZeroCellCW, inferInstance, isFiniteCW_zeroCellCW, ?_⟩
  obtain ⟨x₀, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).mp inferInstance
  let h1 : ContinuousMap.HomotopyEquiv X PUnit.{1} :=
    { toFun := ContinuousMap.const X PUnit.unit
      invFun := ContinuousMap.const PUnit.{1} x₀
      left_inv := ⟨H.symm⟩
      right_inv := by
        have : (ContinuousMap.const X PUnit.unit).comp (ContinuousMap.const PUnit.{1} x₀) =
            ContinuousMap.id PUnit.{1} := by ext ⟨⟩
        rw [this] }
  exact ⟨h1.trans zeroCellHomeoPUnit.symm.toHomotopyEquiv⟩

private noncomputable def ballToSphereVec {d : ℕ} (x : ClosedBall d) : Euc (d + 1) :=
  (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm
    (Fin.cons (1 - 2 * ‖x.1‖ ^ 2) (fun j => 2 * Real.sqrt (1 - ‖x.1‖ ^ 2) * x.1 j))

private lemma ballToSphereVec_mem_sphere {d : ℕ} (x : ClosedBall d) :
    ballToSphereVec x ∈ Metric.sphere (0 : Euc (d + 1)) 1 := by
  rw [mem_sphere_iff_sum_sq, Fin.sum_univ_succ]
  have hxle : ‖x.1‖ ≤ 1 := by simpa [dist_zero_right] using Metric.mem_closedBall.mp x.2
  have h1m : 0 ≤ 1 - ‖x.1‖ ^ 2 := by nlinarith [norm_nonneg x.1]
  have hsum : ∑ j : Fin d, (2 * Real.sqrt (1 - ‖x.1‖ ^ 2) * x.1 j) ^ 2 =
      4 * (1 - ‖x.1‖ ^ 2) * ‖x.1‖ ^ 2 := by
    have hsq : Real.sqrt (1 - ‖x.1‖ ^ 2) ^ 2 = 1 - ‖x.1‖ ^ 2 := Real.sq_sqrt h1m
    have hstep : ∑ j : Fin d, (2 * Real.sqrt (1 - ‖x.1‖ ^ 2) * x.1 j) ^ 2 =
        ∑ j : Fin d, 4 * (1 - ‖x.1‖ ^ 2) * (x.1 j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      calc
        (2 * Real.sqrt (1 - ‖x.1‖ ^ 2) * x.1 j) ^ 2
            = 4 * Real.sqrt (1 - ‖x.1‖ ^ 2) ^ 2 * (x.1 j) ^ 2 := by ring
        _ = 4 * (1 - ‖x.1‖ ^ 2) * (x.1 j) ^ 2 := by rw [hsq]
    rw [hstep, ← Finset.mul_sum, ← norm_sq_euc]
  change (1 - 2 * ‖x.1‖ ^ 2) ^ 2 +
      ∑ j : Fin d, (2 * Real.sqrt (1 - ‖x.1‖ ^ 2) * x.1 j) ^ 2 = 1
  rw [hsum]
  ring

private noncomputable def ballToSphere {d : ℕ} (x : ClosedBall d) : Sphere d :=
  ⟨ballToSphereVec x, ballToSphereVec_mem_sphere x⟩

private lemma continuous_ballToSphere (d : ℕ) : Continuous (@ballToSphere d) := by
  refine Continuous.subtype_mk ?_ _
  have hcont : Continuous (fun x : ClosedBall d =>
      Fin.cons (α := fun _ => ℝ) (1 - 2 * ‖x.1‖ ^ 2)
        (fun j => 2 * Real.sqrt (1 - ‖x.1‖ ^ 2) * x.1 j)) := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cons_zero]
      exact continuous_const.sub
        (continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2))
    · intro j
      simp only [Fin.cons_succ]
      have hsq : Continuous (fun x : ClosedBall d => Real.sqrt (1 - ‖x.1‖ ^ 2)) :=
        Real.continuous_sqrt.comp
          (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2))
      have hcoord : Continuous (fun x : ClosedBall d => x.1 j) :=
        (EuclideanSpace.proj j).continuous.comp continuous_subtype_val
      exact (continuous_const.mul hsq).mul hcoord
  exact (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp hcont

private lemma ballToSphere_of_norm_eq_one {d : ℕ} (x : ClosedBall d) (hx : ‖x.1‖ = 1) :
    ballToSphere x = southPole d := by
  apply Subtype.ext
  ext i
  refine Fin.cases ?_ ?_ i
  · change 1 - 2 * ‖x.1‖ ^ 2 = (EuclideanSpace.single (0 : Fin (d + 1)) (-1 : ℝ)) 0
    rw [hx]; simp
    norm_num
  · intro j
    change 2 * Real.sqrt (1 - ‖x.1‖ ^ 2) * x.1 j =
      (EuclideanSpace.single (0 : Fin (d + 1)) (-1 : ℝ)) j.succ
    rw [hx]; simp

lemma isFiniteCWComplex_sphere (d : ℕ) : IsFiniteCWComplex (Sphere d) := by
  let φ : C(UnitSphere d, ZeroCellCW) := ⟨fun _ => zeroCellPt, continuous_const⟩
  let K := CellAttach φ
  have hK : IsFiniteCW K inferInstance := IsFiniteCW.attach isFiniteCW_zeroCellCW φ
  let Fsum : ZeroCellCW ⊕ ClosedBall d → Sphere d :=
    Sum.elim (fun _ => southPole d) ballToSphere
  have hFsum_cont : Continuous Fsum :=
    Continuous.sumElim continuous_const (continuous_ballToSphere d)
  have hFsum_rel : ∀ a b, CellAttachRel φ a b → Fsum a = Fsum b := by
    intro a b hr
    cases hr with
    | attach x =>
      change ballToSphere ⟨x.1, _⟩ = southPole d
      exact ballToSphere_of_norm_eq_one _ (by
        rw [← dist_zero_right]
        exact Metric.mem_sphere.mp x.2)
  let F : K → Sphere d := Quot.lift Fsum hFsum_rel
  have hF_cont : Continuous F := continuous_quot_lift _ hFsum_cont
  have hF_bij : Function.Bijective F := by
    constructor
    · intro a b hab
      induction a using Quot.ind with
      | _ sa =>
        induction b using Quot.ind with
        | _ sb =>
          have mk_inr_eq_inl : ∀ x : ClosedBall d, ‖x.1‖ = 1 →
              Quot.mk (CellAttachRel φ) (Sum.inr x) =
                Quot.mk (CellAttachRel φ) (Sum.inl zeroCellPt) :=
            fun x hx => Quot.sound (CellAttachRel.attach ⟨x.1,
              by rw [Metric.mem_sphere, dist_zero_right]; exact hx⟩)
          cases sa with
          | inl za =>
            cases sb with
            | inl zb => rw [subsingleton_zeroCellCW.elim za zb]
            | inr xb =>
              have h0 : (southPole d).1 0 = (ballToSphere xb).1 0 := congrArg (fun y => y.1 0) hab
              change (EuclideanSpace.single (0 : Fin (d + 1)) (-1 : ℝ)) 0 =
                1 - 2 * ‖xb.1‖ ^ 2 at h0
              simp at h0
              have hxb : ‖xb.1‖ = 1 := by nlinarith [norm_nonneg xb.1]
              rw [subsingleton_zeroCellCW.elim za zeroCellPt, mk_inr_eq_inl xb hxb]
          | inr xa =>
            cases sb with
            | inl zb =>
              have h0 : (ballToSphere xa).1 0 = (southPole d).1 0 := congrArg (fun y => y.1 0) hab
              change 1 - 2 * ‖xa.1‖ ^ 2 =
                (EuclideanSpace.single (0 : Fin (d + 1)) (-1 : ℝ)) 0 at h0
              simp at h0
              have hxa : ‖xa.1‖ = 1 := by nlinarith [norm_nonneg xa.1]
              rw [subsingleton_zeroCellCW.elim zb zeroCellPt, mk_inr_eq_inl xa hxa]
            | inr xb =>
              have h0 : (ballToSphere xa).1 0 = (ballToSphere xb).1 0 :=
                congrArg (fun y => y.1 0) hab
              change 1 - 2 * ‖xa.1‖ ^ 2 = 1 - 2 * ‖xb.1‖ ^ 2 at h0
              have hnorm : ‖xa.1‖ = ‖xb.1‖ := by nlinarith [norm_nonneg xa.1, norm_nonneg xb.1]
              by_cases h1 : ‖xa.1‖ = 1
              · rw [mk_inr_eq_inl xa h1, mk_inr_eq_inl xb (hnorm ▸ h1)]
              · have hlt : ‖xa.1‖ < 1 :=
                  lt_of_le_of_ne (by simpa [dist_zero_right] using Metric.mem_closedBall.mp xa.2) h1
                have hpos : 0 < Real.sqrt (1 - ‖xa.1‖ ^ 2) :=
                  Real.sqrt_pos.mpr (by nlinarith [norm_nonneg xa.1])
                have heq : xa = xb := by
                  apply Subtype.ext
                  ext j
                  have hj : (ballToSphere xa).1 j.succ = (ballToSphere xb).1 j.succ :=
                    congrArg (fun y => y.1 j.succ) hab
                  change 2 * Real.sqrt (1 - ‖xa.1‖ ^ 2) * xa.1 j =
                    2 * Real.sqrt (1 - ‖xb.1‖ ^ 2) * xb.1 j at hj
                  rw [← hnorm] at hj
                  exact mul_left_cancel₀ (by linarith) hj
                rw [heq]
    · intro y
      by_cases hy : y = southPole d
      · exact ⟨Quot.mk _ (Sum.inl zeroCellPt), hy.symm⟩
      · have hle1 : |y.1 0| ≤ 1 := sphere_coord_abs_le_one y 0
        have hy0_ne : y.1 0 ≠ -1 := by
          intro hneg
          apply hy
          apply Subtype.ext
          ext i
          refine Fin.cases ?_ ?_ i
          · simp [southPole, hneg]
          · intro j
            have hsum := (mem_sphere_iff_sum_sq y.1).mp y.2
            rw [Fin.sum_univ_succ, hneg] at hsum
            have hrest : ∑ k : Fin d, (y.1 k.succ) ^ 2 = 0 := by linarith
            have hjle : (y.1 j.succ) ^ 2 ≤ 0 := by
              rw [← hrest]
              exact Finset.single_le_sum (fun k _ => sq_nonneg (y.1 k.succ)) (Finset.mem_univ j)
            have hj0 : (y.1 j.succ) ^ 2 = 0 := le_antisymm hjle (sq_nonneg _)
            simp [southPole, sq_eq_zero_iff.mp hj0]
        have hy0_gt : -1 < y.1 0 := lt_of_le_of_ne (neg_le_of_abs_le hle1) hy0_ne.symm
        have h1p : 0 < 1 + y.1 0 := by linarith
        have hdenom : 0 < Real.sqrt (2 * (1 + y.1 0)) := Real.sqrt_pos.mpr (by linarith)
        let xvec : Euc d := (WithLp.equiv 2 (Fin d → ℝ)).symm
          (fun j => y.1 j.succ / Real.sqrt (2 * (1 + y.1 0)))
        have hxnorm_sq : ‖xvec‖ ^ 2 = (1 - y.1 0) / 2 := by
          rw [norm_sq_euc]
          have hsum := (mem_sphere_iff_sum_sq y.1).mp y.2
          rw [Fin.sum_univ_succ] at hsum
          have hrest : ∑ j : Fin d, (y.1 j.succ) ^ 2 = 1 - (y.1 0) ^ 2 := by linarith
          calc
            ∑ j : Fin d, (xvec j) ^ 2
                = ∑ j : Fin d, (y.1 j.succ) ^ 2 / (2 * (1 + y.1 0)) := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  change (y.1 j.succ / Real.sqrt (2 * (1 + y.1 0))) ^ 2 = _
                  rw [div_pow, Real.sq_sqrt (by linarith)]
            _ = (∑ j : Fin d, (y.1 j.succ) ^ 2) / (2 * (1 + y.1 0)) := by rw [Finset.sum_div]
            _ = (1 - (y.1 0) ^ 2) / (2 * (1 + y.1 0)) := by rw [hrest]
            _ = (1 - y.1 0) / 2 := by
                  have hne : 1 + y.1 0 ≠ 0 := by linarith
                  field_simp [hne]
                  ring
        have hxmem : xvec ∈ Metric.closedBall (0 : Euc d) 1 := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hle : ‖xvec‖ ^ 2 ≤ 1 := by
            rw [hxnorm_sq]
            linarith [neg_le_of_abs_le hle1]
          nlinarith [norm_nonneg xvec]
        refine ⟨Quot.mk _ (Sum.inr ⟨xvec, hxmem⟩), ?_⟩
        apply Subtype.ext
        ext i
        refine Fin.cases ?_ ?_ i
        · change 1 - 2 * ‖xvec‖ ^ 2 = y.1 0
          rw [hxnorm_sq]
          ring
        · intro j
          change 2 * Real.sqrt (1 - ‖xvec‖ ^ 2) * (y.1 j.succ / Real.sqrt (2 * (1 + y.1 0))) =
            y.1 j.succ
          rw [hxnorm_sq]
          have h1 : 1 - (1 - y.1 0) / 2 = (1 + y.1 0) / 2 := by ring
          rw [h1]
          have hmul : 2 * Real.sqrt ((1 + y.1 0) / 2) = Real.sqrt (2 * (1 + y.1 0)) := by
            have h2 : (2 : ℝ) = Real.sqrt 4 := by norm_num
            rw [h2, ← Real.sqrt_mul (by norm_num)]
            congr 1
            ring
          rw [hmul, mul_div_cancel₀ _ (ne_of_gt hdenom)]
  have : Subsingleton ZeroCellCW := subsingleton_zeroCellCW
  have : Finite ZeroCellCW := Finite.of_subsingleton (α := ZeroCellCW)
  have : CompactSpace ZeroCellCW := inferInstance
  have : CompactSpace (ClosedBall d) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace K := ⟨by
    have h := isCompact_range (f := Quot.mk (CellAttachRel φ)) continuous_quot_mk
    rwa [Set.range_eq_univ.mpr Quot.exists_rep] at h⟩
  let e : K ≃ₜ Sphere d := Continuous.homeoOfEquivCompactToT2 (f :=
    Equiv.ofBijective F hF_bij) hF_cont
  exact ⟨K, inferInstance, hK, ⟨e.symm⟩⟩

/-! ### Mayer-Vietoris Open Cover of `Sphere d` (`d ≥ 1`) -/

def sphereUpper (d : ℕ) : Set (Sphere d) := {x | -1 / 2 < x.1 0}
def sphereLower (d : ℕ) : Set (Sphere d) := {x | x.1 0 < 1 / 2}

lemma isOpen_sphereUpper (d : ℕ) : IsOpen (sphereUpper d) :=
  isOpen_lt continuous_const ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)

lemma isOpen_sphereLower (d : ℕ) : IsOpen (sphereLower d) :=
  isOpen_lt ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val) continuous_const

lemma sphereUpper_union_sphereLower (d : ℕ) : sphereUpper d ∪ sphereLower d = Set.univ := by
  ext x
  simp only [Set.mem_union, sphereUpper, sphereLower, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases h : x.1 0 < 1 / 2
  · exact Or.inr h
  · exact Or.inl (by linarith)

private noncomputable def normalizeSphere {d : ℕ} (v : Euc (d + 1)) (hv : v ≠ 0) : Sphere d :=
  ⟨‖v‖⁻¹ • v, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)⟩

private lemma convex_combo_norm_sq {d : ℕ} {a b : Euc (d + 1)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (t : unitInterval) :
    ‖(1 - (t : ℝ)) • a + (t : ℝ) • b‖ ^ 2 =
      (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 + 2 * (1 - (t : ℝ)) * (t : ℝ) * ⟪a, b⟫ := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2]),
    Real.norm_of_nonneg t.2.1, inner_smul_left, inner_smul_right, ha, hb]
  simp only [conj_trivial]
  ring

private lemma convex_combo_ne_zero {d : ℕ} {a b : Euc (d + 1)} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hdist : ‖a - b‖ < 2) (t : unitInterval) :
    (1 - (t : ℝ)) • a + (t : ℝ) • b ≠ 0 := by
  intro hzero
  have h1 := convex_combo_norm_sq ha hb t
  have h2 : ‖a - b‖ ^ 2 = 2 - 2 * ⟪a, b⟫ := by
    rw [norm_sub_sq_real, ha, hb]
    ring
  rw [hzero, norm_zero, zero_pow two_ne_zero] at h1
  have h3 : 0 = 1 - (t : ℝ) * (1 - (t : ℝ)) * ‖a - b‖ ^ 2 := by nlinarith
  have hprod : (t : ℝ) * (1 - (t : ℝ)) ≤ 1 / 4 := by nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
  have hprod_nn : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) := mul_nonneg t.2.1 (sub_nonneg.mpr t.2.2)
  have hd2 : ‖a - b‖ ^ 2 < 4 := by nlinarith [norm_nonneg (a - b)]
  nlinarith [sq_nonneg ‖a - b‖]

private lemma sphere_dist_lt_two_of_ne_neg {d : ℕ} (x y : Sphere d) (h : x.1 ≠ -y.1) :
    ‖x.1 - y.1‖ < 2 := by
  have hle : ‖x.1 - y.1‖ ≤ 2 := by
    calc ‖x.1 - y.1‖ ≤ ‖x.1‖ + ‖y.1‖ := norm_sub_le _ _
    _ = 2 := by rw [sphere_norm x, sphere_norm y]; norm_num
  refine lt_of_le_of_ne hle fun heq => h ?_
  have hsum : ‖x.1 + y.1‖ ^ 2 = 0 := by
    have h1 : ‖x.1 + y.1‖ ^ 2 + ‖x.1 - y.1‖ ^ 2 = 2 * (‖x.1‖ ^ 2 + ‖y.1‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    rw [heq, sphere_norm x, sphere_norm y] at h1
    nlinarith
  exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum))

private lemma inner_northPole {d : ℕ} (x : Euc (d + 1)) :
    ⟪x, (northPole d).1⟫ = x 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change ∑ i : Fin (d + 1), (northPole d).1 i * x i = x 0
  rw [Fin.sum_univ_succ]
  simp [northPole]

lemma contractible_sphereUpper (d : ℕ) : ContractibleSpace (sphereUpper d) := by
  let np : sphereUpper d := ⟨northPole d, by
    change -1 / 2 < (EuclideanSpace.single (0 : Fin (d + 1)) (1 : ℝ)) 0
    simp; norm_num⟩
  have hne : ∀ (x : sphereUpper d) (t : unitInterval),
      (1 - (t : ℝ)) • x.1.1 + (t : ℝ) • (northPole d).1 ≠ 0 := by
    intro x t
    refine convex_combo_ne_zero (sphere_norm x.1) (sphere_norm (northPole d)) ?_ t
    refine sphere_dist_lt_two_of_ne_neg x.1 (northPole d) fun h => ?_
    have h0 : x.1.1 0 = -(northPole d).1 0 := congrArg (fun v => v 0) h
    have hnp0 : (northPole d).1 0 = 1 := by simp [northPole]
    have hx0 : -1 / 2 < x.1.1 0 := x.2
    linarith
  have hmem : ∀ (x : sphereUpper d) (t : unitInterval),
      normalizeSphere ((1 - (t : ℝ)) • x.1.1 + (t : ℝ) • (northPole d).1) (hne x t) ∈
        sphereUpper d := by
    intro x t
    set v := (1 - (t : ℝ)) • x.1.1 + (t : ℝ) • (northPole d).1
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (hne x t)
    have hnp0 : (northPole d).1 0 = 1 := by simp [northPole]
    have hv0 : v 0 = (1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) := by
      change (1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) * (northPole d).1 0 = _
      rw [hnp0, mul_one]
    have hvsq : ‖v‖ ^ 2 =
      (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 + 2 * (1 - (t : ℝ)) * (t : ℝ) * x.1.1 0 := by
      simpa [inner_northPole] using convex_combo_norm_sq (sphere_norm x.1) (sphere_norm
        (northPole d)) t
    change -1 / 2 < ‖v‖⁻¹ * v 0
    have hge : x.1.1 0 ≤ ‖v‖⁻¹ * v 0 := by
      rw [le_inv_mul_iff₀ hv_pos]
      have ha_abs : |x.1.1 0| ≤ 1 := sphere_coord_abs_le_one x.1 0
      have ha_sq : (x.1.1 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha_abs]
      by_cases hv0_pos : 0 ≤ v 0
      · by_cases ha_pos : 0 ≤ x.1.1 0
        · have hdiff : (v 0) ^ 2 - (x.1.1 0 * ‖v‖) ^ 2 =
              (t : ℝ) * (1 - (x.1.1 0) ^ 2) * ((t : ℝ) + 2 * (1 - (t : ℝ)) * x.1.1 0) := by
            rw [mul_pow, hvsq, hv0]; ring
          have hnn : 0 ≤ (v 0) ^ 2 - (x.1.1 0 * ‖v‖) ^ 2 := by
            rw [hdiff]
            exact mul_nonneg (mul_nonneg t.2.1 (by linarith))
              (by nlinarith [t.2.1, t.2.2, ha_pos])
          nlinarith [mul_nonneg ha_pos (le_of_lt hv_pos), hv0_pos]
        · push Not at ha_pos
          have : x.1.1 0 * ‖v‖ ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha_pos) (le_of_lt hv_pos)
          linarith
      · push Not at hv0_pos
        have ha_neg : x.1.1 0 < 0 := by nlinarith [t.2.1, t.2.2, hv0, hv0_pos]
        have hdiff : (x.1.1 0 * ‖v‖) ^ 2 - (v 0) ^ 2 =
            (t : ℝ) * (1 - (x.1.1 0) ^ 2) * (-(2 * (1 - (t : ℝ)) * x.1.1 0 + (t : ℝ))) := by
          rw [mul_pow, hvsq, hv0]; ring
        have hnn : 0 ≤ (x.1.1 0 * ‖v‖) ^ 2 - (v 0) ^ 2 := by
          rw [hdiff]
          exact mul_nonneg (mul_nonneg t.2.1 (by linarith)) (by nlinarith [t.2.1, t.2.2, hv0,
            hv0_pos])
        have hneg2 : x.1.1 0 * ‖v‖ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha_neg) (le_of_lt hv_pos)
        nlinarith
    have hx0 : -1 / 2 < x.1.1 0 := x.2
    linarith
  have hcont : Continuous (fun p : unitInterval × sphereUpper d =>
      (⟨normalizeSphere ((1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • (northPole d).1) (hne p.2 p.1),
        hmem p.2 p.1⟩ : sphereUpper d)) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hv : Continuous (fun p : unitInterval × sphereUpper d =>
        (1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • (northPole d).1) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    exact ((continuous_norm.comp hv).inv₀ (fun p => norm_ne_zero_iff.mpr (hne p.2 p.1))).smul hv
  refine (contractible_iff_id_nullhomotopic (sphereUpper d)).mpr ⟨np, ⟨{
    toFun := fun p => ⟨normalizeSphere ((1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • (northPole d).1)
      (hne p.2 p.1), hmem p.2 p.1⟩
    continuous_toFun := hcont
    map_zero_left := fun x => by
      apply Subtype.ext; apply Subtype.ext
      change ‖(1 - (0 : ℝ)) • x.1.1 + (0 : ℝ) • (northPole d).1‖⁻¹ •
        ((1 - (0 : ℝ)) • x.1.1 + (0 : ℝ) • (northPole d).1) = x.1.1
      simp [sphere_norm x.1]
    map_one_left := fun x => by
      apply Subtype.ext; apply Subtype.ext
      change ‖(1 - (1 : ℝ)) • x.1.1 + (1 : ℝ) • (northPole d).1‖⁻¹ •
        ((1 - (1 : ℝ)) • x.1.1 + (1 : ℝ) • (northPole d).1) = (northPole d).1
      simp [sphere_norm (northPole d)]
  }⟩⟩

/-- Antipodal homeomorphism `x ↦ -x` maps `sphereLower d` homeomorphically to `sphereUpper d`. -/
lemma contractible_sphereLower (d : ℕ) : ContractibleSpace (sphereLower d) := by
  have : ContractibleSpace (sphereUpper d) := contractible_sphereUpper d
  let negS : Sphere d → Sphere d := fun x =>
    ⟨-x.1, by
      rw [Metric.mem_sphere, dist_zero_right, norm_neg, ← dist_zero_right]
      exact Metric.mem_sphere.mp x.2⟩
  have hnegS : Continuous negS :=
    Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _
  let e : sphereLower d ≃ₜ sphereUpper d := {
    toFun := fun x => ⟨negS x.1, by
      have hx0 : x.1.1 0 < 1 / 2 := x.2; change -1 / 2 < -x.1.1 0; linarith⟩
    invFun := fun x => ⟨negS x.1, by
      have hx0 : -1 / 2 < x.1.1 0 := x.2; change -x.1.1 0 < 1 / 2; linarith⟩
    left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; simp [negS]
    right_inv := fun x => by apply Subtype.ext; apply Subtype.ext; simp [negS]
    continuous_toFun := by exact Continuous.subtype_mk (hnegS.comp continuous_subtype_val) _
    continuous_invFun := by exact Continuous.subtype_mk (hnegS.comp continuous_subtype_val) _
  }
  exact e.toHomotopyEquiv.contractibleSpace

/-- Equatorial homotopy equivalence `(sphereUpper (d + 1) ∩ sphereLower (d + 1)) ≃ₕ Sphere d`. -/
lemma nonempty_sphereInterHomotopyEquiv (d : ℕ) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(sphereUpper (d + 1) ∩ sphereLower (d +
      1)) (Sphere d)) := by
  let tailVec : ↥(sphereUpper (d + 1) ∩ sphereLower (d + 1)) → Euc (d + 1) :=
    fun x => (WithLp.equiv 2 (Fin (d + 1) → ℝ)).symm (fun j => x.1.1 j.succ)
  have htail_ne : ∀ x, tailVec x ≠ 0 := by
    intro x h0
    have hsum := (mem_sphere_iff_sum_sq x.1.1).mp x.1.2
    rw [Fin.sum_univ_succ] at hsum
    have hrest : ∑ j : Fin (d + 1), (x.1.1 j.succ) ^ 2 = 0 := by
      have : ∀ j : Fin (d + 1), x.1.1 j.succ = 0 := fun j => congrArg (fun v => v j) h0
      simp [this]
    have hx0sq : (x.1.1 0) ^ 2 = 1 := by linarith
    have hlo : -1 / 2 < x.1.1 0 := x.2.1
    have hhi : x.1.1 0 < 1 / 2 := x.2.2
    nlinarith
  have htail_cont : Continuous tailVec :=
    (EuclideanSpace.equiv (Fin (d + 1)) ℝ).symm.continuous.comp
      (continuous_pi fun j =>
        (EuclideanSpace.proj j.succ).continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val))
  let toFun : C(↥(sphereUpper (d + 1) ∩ sphereLower (d + 1)), Sphere d) :=
    ⟨fun x => normalizeSphere (tailVec x) (htail_ne x),
      Continuous.subtype_mk
        (((continuous_norm.comp htail_cont).inv₀ (fun x => norm_ne_zero_iff.mpr (htail_ne x))).smul
          htail_cont) _⟩
  let embedVec : Sphere d → Euc (d + 1 + 1) :=
    fun y => (WithLp.equiv 2 (Fin (d + 1 + 1) → ℝ)).symm (Fin.cons 0 (fun j => y.1 j))
  have hembed_mem : ∀ y : Sphere d, embedVec y ∈ Metric.sphere (0 : Euc (d + 1 + 1)) 1 := by
    intro y
    rw [mem_sphere_iff_sum_sq, Fin.sum_univ_succ]
    have h := (mem_sphere_iff_sum_sq y.1).mp y.2
    simpa [embedVec] using h
  have hembed_cont : Continuous embedVec :=
    (EuclideanSpace.equiv (Fin (d + 1 + 1)) ℝ).symm.continuous.comp
      (continuous_pi fun i => Fin.cases continuous_const
        (fun j => (EuclideanSpace.proj j).continuous.comp continuous_subtype_val) i)
  let invFun : C(Sphere d, ↥(sphereUpper (d + 1) ∩ sphereLower (d + 1))) :=
    ⟨fun y => ⟨⟨embedVec y, hembed_mem y⟩, by
      constructor
      · change -1 / 2 < (0 : ℝ); norm_num
      · change (0 : ℝ) < 1 / 2; norm_num⟩,
      by exact Continuous.subtype_mk (Continuous.subtype_mk hembed_cont _) _⟩
  have hright : ∀ y : Sphere d, toFun (invFun y) = y := by
    intro y
    apply Subtype.ext
    have ht : tailVec (invFun y) = y.1 := by ext j; rfl
    change ‖tailVec (invFun y)‖⁻¹ • tailVec (invFun y) = y.1
    rw [ht, sphere_norm y, inv_one, one_smul]
  have hhom_ne : ∀ (t : unitInterval) (x : ↥(sphereUpper (d + 1) ∩ sphereLower (d + 1))),
      (1 - (t : ℝ)) • x.1.1 + (t : ℝ) • (invFun (toFun x)).1.1 ≠ 0 := by
    intro t x
    refine convex_combo_ne_zero (sphere_norm x.1) (sphere_norm (invFun (toFun x)).1) ?_ t
    refine sphere_dist_lt_two_of_ne_neg x.1 (invFun (toFun x)).1 fun h => ?_
    have h0 : x.1.1 0 = -(invFun (toFun x)).1.1 0 := congrArg (fun v => v 0) h
    have hz : (invFun (toFun x)).1.1 0 = 0 := rfl
    have hx0 : x.1.1 0 = 0 := by linarith
    have hnorm1 : ‖tailVec x‖ = 1 := by
      have hsq : ‖tailVec x‖ ^ 2 = 1 := by
        rw [norm_sq_euc]
        have hs := (mem_sphere_iff_sum_sq x.1.1).mp x.1.2
        rw [Fin.sum_univ_succ, hx0] at hs
        simpa [tailVec] using hs
      nlinarith [norm_nonneg (tailVec x)]
    have hneg_tail : tailVec x = -tailVec x := by
      ext j
      have hj := congrArg (fun v => v j.succ) h
      change x.1.1 j.succ = -(‖tailVec x‖⁻¹ * x.1.1 j.succ) at hj
      rw [hnorm1, inv_one, one_mul] at hj
      exact hj
    have : tailVec x = 0 := by
      ext j
      have hj := congrArg (fun v => v j) hneg_tail
      simp only [PiLp.neg_apply] at hj
      change (tailVec x) j = 0
      linarith
    exact htail_ne x this
  have hhom_mem : ∀ (t : unitInterval) (x : ↥(sphereUpper (d + 1) ∩ sphereLower (d + 1))),
      normalizeSphere ((1 - (t : ℝ)) • x.1.1 + (t : ℝ) • (invFun (toFun x)).1.1) (hhom_ne t x) ∈
        sphereUpper (d + 1) ∩ sphereLower (d + 1) := by
    intro t x
    set y := (invFun (toFun x)).1
    set v := (1 - (t : ℝ)) • x.1.1 + (t : ℝ) • y.1
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (hhom_ne t x)
    have hy0 : y.1 0 = 0 := rfl
    have hv0 : v 0 = (1 - (t : ℝ)) * x.1.1 0 := by
      change (1 - (t : ℝ)) * x.1.1 0 + (t : ℝ) * y.1 0 = _
      rw [hy0, mul_zero, add_zero]
    have hinner : ⟪x.1.1, y.1⟫ = ‖tailVec x‖ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change ∑ i : Fin (d + 1 + 1), y.1 i * x.1.1 i = ‖tailVec x‖
      rw [Fin.sum_univ_succ, hy0, zero_mul, zero_add]
      have hsum : ∑ j : Fin (d + 1), (‖tailVec x‖⁻¹ * x.1.1 j.succ) * x.1.1 j.succ =
          ‖tailVec x‖⁻¹ * ‖tailVec x‖ ^ 2 := by
        rw [norm_sq_euc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (‖tailVec x‖⁻¹ * x.1.1 j.succ) * x.1.1 j.succ = ‖tailVec x‖⁻¹ * (x.1.1 j.succ) ^ 2
        ring
      change ∑ j : Fin (d + 1), (‖tailVec x‖⁻¹ * x.1.1 j.succ) * x.1.1 j.succ = ‖tailVec x‖
      rw [hsum, sq, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (htail_ne x)), one_mul]
    have htail_sq : ‖tailVec x‖ ^ 2 = 1 - (x.1.1 0) ^ 2 := by
      rw [norm_sq_euc]
      have hs := (mem_sphere_iff_sum_sq x.1.1).mp x.1.2
      rw [Fin.sum_univ_succ] at hs
      change ∑ j : Fin (d + 1), (x.1.1 j.succ) ^ 2 = 1 - (x.1.1 0) ^ 2
      linarith
    have hvsq : ‖v‖ ^ 2 =
      (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 + 2 * (1 - (t : ℝ)) * (t : ℝ) * ‖tailVec x‖ := by
      simpa [hinner] using convex_combo_norm_sq (sphere_norm x.1) (sphere_norm y) t
    have hbound : |v 0| < (1 / 2) * ‖v‖ := by
      have hxlo : -1 / 2 < x.1.1 0 := x.2.1
      have hxhi : x.1.1 0 < 1 / 2 := x.2.2
      have ha_sq : (x.1.1 0) ^ 2 < 1 / 4 := by nlinarith
      have htail_gt : 1 / 2 < ‖tailVec x‖ := by nlinarith [norm_nonneg (tailVec x), htail_sq]
      have hvsq_gt : 4 * (v 0) ^ 2 < ‖v‖ ^ 2 := by
        rw [hvsq, hv0]
        by_cases ht1 : (t : ℝ) = 1
        · rw [ht1]; norm_num
        · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
          have h1mt_pos : 0 < 1 - (t : ℝ) := sub_pos.mpr ht_lt
          have h1mt_sq : 0 < (1 - (t : ℝ)) ^ 2 := sq_pos_of_pos h1mt_pos
          have hprod_nn : 0 ≤ 2 * (1 - (t : ℝ)) * (t : ℝ) * ‖tailVec x‖ := by
            have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (le_of_lt h1mt_pos)) t.2.1
            exact mul_nonneg this (norm_nonneg _)
          nlinarith [sq_nonneg (t : ℝ)]
      have habs_sq : |v 0| ^ 2 < ((1 / 2) * ‖v‖) ^ 2 := by
        rw [sq_abs]; linarith
      nlinarith [abs_nonneg (v 0), hv_pos]
    have habs_div : |‖v‖⁻¹ * v 0| < 1 / 2 := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_lt_iff₀ hv_pos]
      linarith
    have hlt := abs_lt.mp habs_div
    exact ⟨by change -1 / 2 < ‖v‖⁻¹ * v 0; linarith [hlt.1],
      by change ‖v‖⁻¹ * v 0 < 1 / 2; exact hlt.2⟩
  have hhom_cont : Continuous (fun p : unitInterval × ↥(sphereUpper (d + 1) ∩ sphereLower (d +
    1)) =>
      (⟨normalizeSphere ((1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • (invFun (toFun p.2)).1.1)
        (hhom_ne p.1 p.2), hhom_mem p.1 p.2⟩ : ↥(sphereUpper (d + 1) ∩ sphereLower (d + 1)))) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hv : Continuous (fun p : unitInterval × ↥(sphereUpper (d + 1) ∩ sphereLower (d + 1)) =>
        (1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • (invFun (toFun p.2)).1.1) :=
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp (continuous_subtype_val.comp
            ((invFun.comp toFun).continuous.comp continuous_snd))))
    exact ((continuous_norm.comp hv).inv₀ (fun p => norm_ne_zero_iff.mpr (hhom_ne p.1 p.2))).smul hv
  let Hleft : ContinuousMap.Homotopy (ContinuousMap.id _) (invFun.comp toFun) := {
    toFun := fun p => ⟨normalizeSphere
      ((1 - (p.1 : ℝ)) • p.2.1.1 + (p.1 : ℝ) • (invFun (toFun p.2)).1.1)
      (hhom_ne p.1 p.2), hhom_mem p.1 p.2⟩
    continuous_toFun := hhom_cont
    map_zero_left := fun x => by
      apply Subtype.ext; apply Subtype.ext
      change ‖(1 - (0 : ℝ)) • x.1.1 + (0 : ℝ) • (invFun (toFun x)).1.1‖⁻¹ •
        ((1 - (0 : ℝ)) • x.1.1 + (0 : ℝ) • (invFun (toFun x)).1.1) = x.1.1
      simp [sphere_norm x.1]
    map_one_left := fun x => by
      apply Subtype.ext; apply Subtype.ext
      change ‖(1 - (1 : ℝ)) • x.1.1 + (1 : ℝ) • (invFun (toFun x)).1.1‖⁻¹ •
        ((1 - (1 : ℝ)) • x.1.1 + (1 : ℝ) • (invFun (toFun x)).1.1) = (invFun (toFun x)).1.1
      simp [sphere_norm (invFun (toFun x)).1]
  }
  exact ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := ⟨Hleft.symm⟩
    right_inv := by
      have heq : toFun.comp invFun = ContinuousMap.id _ := by
        ext y i; exact congrArg (fun z => z.1 i) (hright y)
      rw [heq]
  }⟩

/-! ### Simple Connectedness of `Sphere 2` -/

private lemma exists_nonzero_orth_vec3 (a b : Euc 3) :
    ∃ n : Euc 3, n ≠ 0 ∧ ⟪n, a⟫ = 0 ∧ ⟪n, b⟫ = 0 := by
  let c : Euc 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]
  have hca : ⟪c, a⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ i : Fin 3, a i * c i = 0
    rw [Fin.sum_univ_three]
    change a 0 * (a 1 * b 2 - a 2 * b 1) + a 1 * (a 2 * b 0 - a 0 * b 2) +
      a 2 * (a 0 * b 1 - a 1 * b 0) = 0
    ring
  have hcb : ⟪c, b⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ i : Fin 3, b i * c i = 0
    rw [Fin.sum_univ_three]
    change b 0 * (a 1 * b 2 - a 2 * b 1) + b 1 * (a 2 * b 0 - a 0 * b 2) +
      b 2 * (a 0 * b 1 - a 1 * b 0) = 0
    ring
  by_cases hc : c ≠ 0
  · exact ⟨c, hc, hca, hcb⟩
  · push Not at hc
    have hc0 : a 1 * b 2 - a 2 * b 1 = 0 := congrArg (fun v => v 0) hc
    have hc1 : a 2 * b 0 - a 0 * b 2 = 0 := congrArg (fun v => v 1) hc
    have hc2 : a 0 * b 1 - a 1 * b 0 = 0 := congrArg (fun v => v 2) hc
    by_cases ha0 : a 0 ≠ 0
    · let n : Euc 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-a 1, a 0, 0]
      refine ⟨n, fun h => ha0 (by simpa [n] using congrArg (fun v => v 1) h), ?_, ?_⟩
      · rw [EuclideanSpace.inner_eq_star_dotProduct]
        change ∑ i : Fin 3, a i * n i = 0
        rw [Fin.sum_univ_three]; change a 0 * (-a 1) + a 1 * a 0 + a 2 * 0 = 0; ring
      · rw [EuclideanSpace.inner_eq_star_dotProduct]
        change ∑ i : Fin 3, b i * n i = 0
        rw [Fin.sum_univ_three]; change b 0 * (-a 1) + b 1 * a 0 + b 2 * 0 = 0; linarith
    · push Not at ha0
      by_cases ha1 : a 1 ≠ 0
      · let n : Euc 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
        refine ⟨n, fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (by
          simpa [n] using congrArg (fun v => v 0) h), ?_, ?_⟩
        · rw [EuclideanSpace.inner_eq_star_dotProduct]
          change ∑ i : Fin 3, a i * n i = 0
          rw [Fin.sum_univ_three]; change a 0 * 1 + a 1 * 0 + a 2 * 0 = 0; linarith
        · rw [EuclideanSpace.inner_eq_star_dotProduct]
          change ∑ i : Fin 3, b i * n i = 0
          rw [Fin.sum_univ_three]; change b 0 * 1 + b 1 * 0 + b 2 * 0 = 0
          have : a 1 * b 0 = 0 := by rw [ha0, zero_mul, zero_sub] at hc2; linarith
          have hb0 : b 0 = 0 := (mul_eq_zero.mp this).resolve_left ha1
          linarith
      · push Not at ha1
        by_cases ha2 : a 2 ≠ 0
        · let n : Euc 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
          refine ⟨n, fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (by
            simpa [n] using congrArg (fun v => v 0) h), ?_, ?_⟩
          · rw [EuclideanSpace.inner_eq_star_dotProduct]
            change ∑ i : Fin 3, a i * n i = 0
            rw [Fin.sum_univ_three]; change a 0 * 1 + a 1 * 0 + a 2 * 0 = 0; linarith
          · rw [EuclideanSpace.inner_eq_star_dotProduct]
            change ∑ i : Fin 3, b i * n i = 0
            rw [Fin.sum_univ_three]; change b 0 * 1 + b 1 * 0 + b 2 * 0 = 0
            have : a 2 * b 0 = 0 := by rw [ha0, zero_mul, sub_zero] at hc1; linarith
            have hb0 : b 0 = 0 := (mul_eq_zero.mp this).resolve_left ha2
            linarith
        · push Not at ha2
          -- `a = 0`, pick nonzero vector orthogonal to `b`
          by_cases hb0 : b 0 ≠ 0
          · let n : Euc 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-b 1, b 0, 0]
            refine ⟨n, fun h => hb0 (by simpa [n] using congrArg (fun v => v 1) h), ?_, ?_⟩
            · rw [EuclideanSpace.inner_eq_star_dotProduct]
              change ∑ i : Fin 3, a i * n i = 0
              rw [Fin.sum_univ_three]; simp [ha0, ha1, ha2]
            · rw [EuclideanSpace.inner_eq_star_dotProduct]
              change ∑ i : Fin 3, b i * n i = 0
              rw [Fin.sum_univ_three]; change b 0 * (-b 1) + b 1 * b 0 + b 2 * 0 = 0; ring
          · push Not at hb0
            let n : Euc 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
            refine ⟨n, fun h => (one_ne_zero : (1 : ℝ) ≠ 0) (by
              simpa [n] using congrArg (fun v => v 0) h), ?_, ?_⟩
            · rw [EuclideanSpace.inner_eq_star_dotProduct]
              change ∑ i : Fin 3, a i * n i = 0
              rw [Fin.sum_univ_three]; simp [ha0, ha1, ha2]
            · rw [EuclideanSpace.inner_eq_star_dotProduct]
              change ∑ i : Fin 3, b i * n i = 0
              rw [Fin.sum_univ_three]; change b 0 * 1 + b 1 * 0 + b 2 * 0 = 0; linarith

private noncomputable def gridPt (N : ℕ) (k : ℕ) : unitInterval :=
  ⟨min 1 ((k : ℝ) / (N : ℝ)),
    ⟨le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)),
     min_le_left _ _⟩⟩

private lemma gridPt_zero (N : ℕ) : gridPt N 0 = 0 := by
  apply Subtype.ext; simp [gridPt]

private lemma gridPt_self {N : ℕ} (hN : 0 < N) : gridPt N N = 1 := by
  apply Subtype.ext
  have h : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  simp [gridPt, div_self h]

private lemma gridPt_mono (N : ℕ) {j k : ℕ} (h : j ≤ k) :
    (gridPt N j : ℝ) ≤ (gridPt N k : ℝ) := by
  apply min_le_min_left
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg N)

private noncomputable def clampPt (N k : ℕ) (t : unitInterval) : unitInterval :=
  ⟨max (gridPt N k : ℝ) (min (gridPt N (k + 1) : ℝ) (t : ℝ)),
    ⟨le_trans (gridPt N k).2.1 (le_max_left _ _),
     max_le (gridPt N k).2.2 (le_trans (min_le_right _ _) t.2.2)⟩⟩

private lemma continuous_clampPt (N k : ℕ) : Continuous (clampPt N k) :=
  Continuous.subtype_mk
    (continuous_const.max (continuous_const.min continuous_subtype_val)) _

private lemma clampPt_zero (N k : ℕ) : clampPt N k 0 = gridPt N k := by
  apply Subtype.ext
  change max (gridPt N k : ℝ) (min (gridPt N (k + 1) : ℝ) 0) = (gridPt N k : ℝ)
  have h1 : min (gridPt N (k + 1) : ℝ) 0 = 0 := min_eq_right (gridPt N (k + 1)).2.1
  rw [h1, max_eq_left (gridPt N k).2.1]

private lemma clampPt_of_le (N k : ℕ) {t : unitInterval} (h : (t : ℝ) ≤ (gridPt N k : ℝ)) :
    clampPt N k t = gridPt N k := by
  apply Subtype.ext
  change max (gridPt N k : ℝ) (min (gridPt N (k + 1) : ℝ) (t : ℝ)) = (gridPt N k : ℝ)
  exact max_eq_left (le_trans (min_le_right _ _) h)

private lemma clampPt_of_ge (N k : ℕ) {t : unitInterval} (h : (gridPt N (k + 1) : ℝ) ≤ (t : ℝ)) :
    clampPt N k t = gridPt N (k + 1) := by
  apply Subtype.ext
  change max (gridPt N k : ℝ) (min (gridPt N (k + 1) : ℝ) (t : ℝ)) = (gridPt N (k + 1) : ℝ)
  rw [min_eq_left h, max_eq_right (gridPt_mono N (Nat.le_succ k))]

private lemma clampPt_of_mem (N k : ℕ) {t : unitInterval}
    (h1 : (gridPt N k : ℝ) ≤ (t : ℝ)) (h2 : (t : ℝ) ≤ (gridPt N (k + 1) : ℝ)) :
    clampPt N k t = t := by
  apply Subtype.ext
  change max (gridPt N k : ℝ) (min (gridPt N (k + 1) : ℝ) (t : ℝ)) = (t : ℝ)
  rw [min_eq_right h2, max_eq_right h1]

private lemma clampPt_sub_gridPt_le {N : ℕ} (hN : 0 < N) (k : ℕ) (t : unitInterval) :
    |(clampPt N k t : ℝ) - (gridPt N k : ℝ)| ≤ 1 / (N : ℝ) := by
  have hlo : (gridPt N k : ℝ) ≤ (clampPt N k t : ℝ) := le_max_left _ _
  have hhi : (clampPt N k t : ℝ) ≤ (gridPt N (k + 1) : ℝ) :=
    max_le (gridPt_mono N (Nat.le_succ k)) (min_le_left _ _)
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep : (gridPt N (k + 1) : ℝ) - (gridPt N k : ℝ) ≤ 1 / (N : ℝ) := by
    change min 1 (((k + 1 : ℕ) : ℝ) / (N : ℝ)) - min 1 ((k : ℝ) / (N : ℝ)) ≤ 1 / (N : ℝ)
    by_cases hk : (k : ℝ) / (N : ℝ) ≤ 1
    · rw [min_eq_right hk]
      have h1 : min 1 (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) :=
        min_le_right _ _
      push_cast at h1 ⊢
      linarith [show ((k : ℝ) + 1) / (N : ℝ) - (k : ℝ) / (N : ℝ) = 1 / (N : ℝ) by ring]
    · push Not at hk
      have hk1 : 1 ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
        have : (k : ℝ) / (N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (le_of_lt hNpos)
        linarith
      rw [min_eq_left (le_of_lt hk), min_eq_left hk1, sub_self]
      positivity
  linarith

/-- Piecewise-linear curve in `Euc 3` interpolating `γ` at `0, 1/N, ..., N/N`. -/
private noncomputable def plInterp (γ : unitInterval → Euc 3) (N : ℕ) (s : unitInterval) : Euc 3 :=
  γ 0 + ∑ k ∈ Finset.range N,
    ((N : ℝ) * ((clampPt N k s : ℝ) - (gridPt N k : ℝ))) •
      (γ (gridPt N (k + 1)) - γ (gridPt N k))

private lemma continuous_plInterp (γ : unitInterval → Euc 3) (N : ℕ) :
    Continuous (plInterp γ N) := by
  refine continuous_const.add (continuous_finsetSum _ fun k _ => ?_)
  exact (continuous_const.mul
    ((continuous_subtype_val.comp (continuous_clampPt N k)).sub continuous_const)).smul
    continuous_const

private lemma plInterp_zero (γ : unitInterval → Euc 3) (N : ℕ) :
    plInterp γ N 0 = γ 0 := by
  simp [plInterp, clampPt_zero]

private lemma plInterp_on_seg (γ : unitInterval → Euc 3) {N : ℕ} (hN : 0 < N)
    {k₀ : ℕ} (hk₀ : k₀ < N) {s : unitInterval}
    (hs1 : (gridPt N k₀ : ℝ) ≤ (s : ℝ)) (hs2 : (s : ℝ) ≤ (gridPt N (k₀ + 1) : ℝ)) :
    plInterp γ N s =
      (1 - (N : ℝ) * ((s : ℝ) - (gridPt N k₀ : ℝ))) • γ (gridPt N k₀) +
      ((N : ℝ) * ((s : ℝ) - (gridPt N k₀ : ℝ))) • γ (gridPt N (k₀ + 1)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hcoeff_lt : ∀ k < k₀,
      (N : ℝ) * ((clampPt N k s : ℝ) - (gridPt N k : ℝ)) = 1 := by
    intro k hk
    have hge : (gridPt N (k + 1) : ℝ) ≤ (s : ℝ) := le_trans (gridPt_mono N hk) hs1
    rw [clampPt_of_ge N k hge]
    have hk1le : k + 1 ≤ N := le_trans hk (le_of_lt hk₀)
    have h1 : (gridPt N (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) / (N : ℝ) :=
      min_eq_right ((div_le_one hNpos).mpr (Nat.cast_le.mpr hk1le))
    have h0 : (gridPt N k : ℝ) = (k : ℝ) / (N : ℝ) :=
      min_eq_right ((div_le_one hNpos).mpr (Nat.cast_le.mpr (le_trans (Nat.le_succ k) hk1le)))
    rw [h1, h0]
    push_cast
    field_simp [hNne]
    ring
  have hcoeff_gt : ∀ k, k₀ < k →
      (N : ℝ) * ((clampPt N k s : ℝ) - (gridPt N k : ℝ)) = 0 := by
    intro k hk
    have hle : (s : ℝ) ≤ (gridPt N k : ℝ) := le_trans hs2 (gridPt_mono N hk)
    rw [clampPt_of_le N k hle, sub_self, mul_zero]
  have hsplit : ∑ k ∈ Finset.range N,
      ((N : ℝ) * ((clampPt N k s : ℝ) - (gridPt N k : ℝ))) •
        (γ (gridPt N (k + 1)) - γ (gridPt N k)) =
      (∑ k ∈ Finset.range k₀, (γ (gridPt N (k + 1)) - γ (gridPt N k))) +
      ((N : ℝ) * ((s : ℝ) - (gridPt N k₀ : ℝ))) •
        (γ (gridPt N (k₀ + 1)) - γ (gridPt N k₀)) := by
    have hsub : Finset.range (k₀ + 1) ⊆ Finset.range N := Finset.range_mono hk₀
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [hcoeff_lt k (Finset.mem_range.mp hk), one_smul]
      · rw [clampPt_of_mem N k₀ hs1 hs2]
    · intro k _ hk
      have hgt : k₀ < k :=
        Nat.lt_of_not_ge (fun h => hk (Finset.mem_range.mpr (Nat.lt_succ_of_le h)))
      rw [hcoeff_gt k hgt, zero_smul]
  have htele : ∑ k ∈ Finset.range k₀, (γ (gridPt N (k + 1)) - γ (gridPt N k)) =
      γ (gridPt N k₀) - γ (gridPt N 0) :=
    Finset.sum_range_sub (fun k => γ (gridPt N k)) k₀
  rw [plInterp, hsplit, htele, gridPt_zero]
  set α := (N : ℝ) * ((s : ℝ) - (gridPt N k₀ : ℝ))
  rw [sub_smul, one_smul, smul_sub]
  abel

private lemma plInterp_one (γ : unitInterval → Euc 3) {N : ℕ} (hN : 0 < N) :
    plInterp γ N 1 = γ 1 := by
  have hk₀ : N - 1 < N := Nat.sub_lt hN zero_lt_one
  have hk1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
  have hs1 : (gridPt N (N - 1) : ℝ) ≤ ((1 : unitInterval) : ℝ) := (gridPt N (N - 1)).2.2
  have hs2 : ((1 : unitInterval) : ℝ) ≤ (gridPt N (N - 1 + 1) : ℝ) := by
    rw [hk1, gridPt_self hN]
  rw [plInterp_on_seg γ hN hk₀ hs1 hs2, hk1, gridPt_self hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hgp : (gridPt N (N - 1) : ℝ) = ((N - 1 : ℕ) : ℝ) / (N : ℝ) :=
    min_eq_right ((div_le_one hNpos).mpr (Nat.cast_le.mpr (le_of_lt hk₀)))
  have hα : (N : ℝ) * (((1 : unitInterval) : ℝ) - (gridPt N (N - 1) : ℝ)) = 1 := by
    rw [hgp, Set.Icc.coe_one, Nat.cast_sub hN, Nat.cast_one]
    field_simp [hNne]
    ring
  rw [hα]
  simp

private lemma exists_grid_interval {N : ℕ} (hN : 0 < N) (s : unitInterval) :
    ∃ k₀ < N, (gridPt N k₀ : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) ≤ (gridPt N (k₀ + 1) : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  by_cases hs1 : (s : ℝ) = 1
  · refine ⟨N - 1, Nat.sub_lt hN zero_lt_one, ?_, ?_⟩
    · rw [hs1]; exact (gridPt N (N - 1)).2.2
    · have hk : N - 1 + 1 = N := Nat.sub_add_cancel hN; rw [hk, gridPt_self hN, hs1]; rfl
  · have hslt : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 hs1
    let k₀ := ⌊(N : ℝ) * (s : ℝ)⌋₊
    have hk₀_lt : k₀ < N := by
      have : (N : ℝ) * (s : ℝ) < (N : ℝ) := by nlinarith
      exact (Nat.floor_lt (mul_nonneg (le_of_lt hNpos) s.2.1)).mpr this
    refine ⟨k₀, hk₀_lt, ?_, ?_⟩
    · have h1 : (k₀ : ℝ) ≤ (N : ℝ) * (s : ℝ) :=
        Nat.floor_le (mul_nonneg (le_of_lt hNpos) s.2.1)
      have h2 : (k₀ : ℝ) / (N : ℝ) ≤ (s : ℝ) := (div_le_iff₀ hNpos).mpr (by linarith)
      exact le_trans (min_le_right _ _) h2
    · have h1 : (N : ℝ) * (s : ℝ) < ((k₀ + 1 : ℕ) : ℝ) := by
        simpa using Nat.lt_floor_add_one ((N : ℝ) * (s : ℝ))
      have h2 : (s : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) / (N : ℝ) :=
        le_of_lt ((lt_div_iff₀ hNpos).mpr (by linarith))
      exact le_min s.2.2 h2

/-- Stereographic contraction of any loop on `Sphere 2` missing a point `p ≠ x₀`. -/
private lemma loop_nullhomotopic_of_avoids_point {x₀ p : Sphere 2} (hpx : p ≠ x₀)
    (γ : Path x₀ x₀) (havoid : ∀ s : unitInterval, γ s ≠ p) :
    Path.Homotopic γ (Path.refl x₀) := by
  let stereo : ∀ y : Sphere 2, Euc 3 :=
    fun y => (1 - ⟪y.1, p.1⟫)⁻¹ • (y.1 - ⟪y.1, p.1⟫ • p.1)
  let stereoInv : Euc 3 → Euc 3 :=
    fun w => (‖w‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • w + (‖w‖ ^ 2 - 1) • p.1)
  have h1m_pos : ∀ y : Sphere 2, y ≠ p → 0 < 1 - ⟪y.1, p.1⟫ := by
    intro y hyp
    have hnorm : 0 < ‖y.1 - p.1‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hyp (Subtype.ext h))))
    have hsq : ‖y.1 - p.1‖ ^ 2 = 2 - 2 * ⟪y.1, p.1⟫ := by
      rw [norm_sub_sq_real, sphere_norm y, sphere_norm p]; ring
    linarith
  have hstereo_orth : ∀ y : Sphere 2, ⟪stereo y, p.1⟫ = 0 := by
    intro y
    change ⟪(1 - ⟪y.1, p.1⟫)⁻¹ • (y.1 - ⟪y.1, p.1⟫ • p.1), p.1⟫ = 0
    rw [inner_smul_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
      sphere_norm p]
    simp
  have hstereo_norm_sq : ∀ y : Sphere 2, y ≠ p →
      ‖stereo y‖ ^ 2 = (1 + ⟪y.1, p.1⟫) / (1 - ⟪y.1, p.1⟫) := by
    intro y hyp
    have hpos := h1m_pos y hyp
    have hne : 1 - ⟪y.1, p.1⟫ ≠ 0 := ne_of_gt hpos
    change ‖(1 - ⟪y.1, p.1⟫)⁻¹ • (y.1 - ⟪y.1, p.1⟫ • p.1)‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)), mul_pow, inv_pow,
      norm_sub_sq_real, norm_smul, inner_smul_right,
      sphere_norm y, sphere_norm p]
    rw [Real.norm_eq_abs, mul_one, sq_abs]
    field_simp [hne]
    ring
  have hstereoInv_sphere : ∀ w : Euc 3, ⟪w, p.1⟫ = 0 →
      stereoInv w ∈ Metric.sphere (0 : Euc 3) 1 := by
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right]
    have hpos : 0 < ‖w‖ ^ 2 + 1 := by positivity
    change ‖(‖w‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • w + (‖w‖ ^ 2 - 1) • p.1)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos))]
    have hsq : ‖(2 : ℝ) • w + (‖w‖ ^ 2 - 1) • p.1‖ ^ 2 = (‖w‖ ^ 2 + 1) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hw,
        sphere_norm p, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]
      simp only [conj_trivial, mul_zero, mul_one]
      have habs : |‖w‖ ^ 2 - 1| ^ 2 = (‖w‖ ^ 2 - 1) ^ 2 := sq_abs _
      nlinarith
    have hnorm : ‖(2 : ℝ) • w + (‖w‖ ^ 2 - 1) • p.1‖ = ‖w‖ ^ 2 + 1 := by
      nlinarith [norm_nonneg ((2 : ℝ) • w + (‖w‖ ^ 2 - 1) • p.1), hpos]
    rw [hnorm, inv_mul_cancel₀ (ne_of_gt hpos)]
  have hstereoInv_left : ∀ y : Sphere 2, y ≠ p → stereoInv (stereo y) = y.1 := by
    intro y hyp
    have hpos := h1m_pos y hyp
    have hne : 1 - ⟪y.1, p.1⟫ ≠ 0 := ne_of_gt hpos
    have hns := hstereo_norm_sq y hyp
    change (‖stereo y‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • stereo y + (‖stereo y‖ ^ 2 - 1) • p.1) = y.1
    rw [hns]
    have hadd : (1 + ⟪y.1, p.1⟫) / (1 - ⟪y.1, p.1⟫) + 1 = 2 / (1 - ⟪y.1, p.1⟫) := by
      field_simp [hne]; ring
    have hsub : (1 + ⟪y.1, p.1⟫) / (1 - ⟪y.1, p.1⟫) - 1 = 2 * ⟪y.1, p.1⟫ / (1 - ⟪y.1, p.1⟫) := by
      field_simp [hne]; ring
    rw [hadd, hsub]
    change (2 / (1 - ⟪y.1, p.1⟫))⁻¹ •
      ((2 : ℝ) • ((1 - ⟪y.1, p.1⟫)⁻¹ • (y.1 - ⟪y.1, p.1⟫ • p.1)) +
        (2 * ⟪y.1, p.1⟫ / (1 - ⟪y.1, p.1⟫)) • p.1) = y.1
    rw [smul_sub, smul_smul, smul_sub, smul_smul, smul_smul, smul_add, smul_sub, smul_smul,
      smul_smul, smul_smul]
    have hc1 : (2 / (1 - ⟪y.1, p.1⟫))⁻¹ * (2 * (1 - ⟪y.1, p.1⟫)⁻¹) = 1 := by
      field_simp [hne]
    have hc2 : (2 / (1 - ⟪y.1, p.1⟫))⁻¹ * (2 * ((1 - ⟪y.1, p.1⟫)⁻¹ * ⟪y.1, p.1⟫)) = ⟪y.1, p.1⟫ := by
      field_simp [hne]
    have hc3 : (2 / (1 - ⟪y.1, p.1⟫))⁻¹ * (2 * ⟪y.1, p.1⟫ / (1 - ⟪y.1, p.1⟫)) = ⟪y.1, p.1⟫ := by
      field_simp [hne]
    rw [hc1, hc2, hc3, one_smul, sub_add_cancel]
  let wFun : unitInterval × unitInterval → Euc 3 :=
    fun q => (1 - (q.1 : ℝ)) • stereo (γ q.2) + (q.1 : ℝ) • stereo x₀
  have hw_orth : ∀ q, ⟪wFun q, p.1⟫ = 0 := by
    intro q
    simp only [wFun, inner_add_left, inner_smul_left, hstereo_orth, mul_zero, add_zero]
  have hw_cont : Continuous wFun := by
    have hst_cont : Continuous (fun s : unitInterval => stereo (γ s)) := by
      have hden : Continuous (fun s : unitInterval => 1 - ⟪(γ s).1, p.1⟫) :=
        continuous_const.sub ((continuous_subtype_val.comp γ.continuous).inner continuous_const)
      have hinner_c : Continuous (fun s : unitInterval => ⟪(γ s).1, p.1⟫) :=
        (continuous_subtype_val.comp γ.continuous).inner continuous_const
      have hnum : Continuous (fun s : unitInterval => (γ s).1 - ⟪(γ s).1, p.1⟫ • p.1) :=
        (continuous_subtype_val.comp γ.continuous).sub (hinner_c.smul continuous_const)
      exact (hden.inv₀ (fun s => ne_of_gt (h1m_pos (γ s) (havoid s)))).smul hnum
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (hst_cont.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
  have hinv_cont : Continuous (fun q : unitInterval × unitInterval => stereoInv (wFun q)) := by
    have hden : Continuous (fun q => ‖wFun q‖ ^ 2 + 1) :=
      ((continuous_norm.comp hw_cont).pow 2).add continuous_const
    have hnum : Continuous (fun q => (2 : ℝ) • wFun q + (‖wFun q‖ ^ 2 - 1) • p.1) := by
      have h1 : Continuous (fun q => (2 : ℝ) • wFun q) := hw_cont.const_smul (2 : ℝ)
      have h2 : Continuous (fun q => (‖wFun q‖ ^ 2 - 1) • p.1) :=
        (((continuous_norm.comp hw_cont).pow 2).sub continuous_const).smul continuous_const
      exact h1.add h2
    exact (hden.inv₀ (fun q => by positivity)).smul hnum
  refine ⟨{
    toFun := fun q => ⟨stereoInv (wFun q), hstereoInv_sphere (wFun q) (hw_orth q)⟩
    continuous_toFun := Continuous.subtype_mk hinv_cont _
    map_zero_left := fun s => Subtype.ext (by
      change stereoInv ((1 - (0 : ℝ)) • stereo (γ s) + (0 : ℝ) • stereo x₀) = (γ s).1
      simp [hstereoInv_left (γ s) (havoid s)])
    map_one_left := fun s => Subtype.ext (by
      change stereoInv ((1 - (1 : ℝ)) • stereo (γ s) + (1 : ℝ) • stereo x₀) = x₀.1
      simp [hstereoInv_left x₀ hpx.symm])
    prop' := fun t s hs => by
      rcases hs with rfl | rfl
      · apply Subtype.ext
        change stereoInv ((1 - (t : ℝ)) • stereo (γ 0) + (t : ℝ) • stereo x₀) = (γ 0).1
        rw [γ.source]
        have : (1 - (t : ℝ)) • stereo x₀ + (t : ℝ) • stereo x₀ = stereo x₀ := by
          rw [← add_smul]; simp
        rw [this, hstereoInv_left x₀ hpx.symm]
      · apply Subtype.ext
        change stereoInv ((1 - (t : ℝ)) • stereo (γ 1) + (t : ℝ) • stereo x₀) = (γ 1).1
        rw [γ.target]
        have : (1 - (t : ℝ)) • stereo x₀ + (t : ℝ) • stereo x₀ = stereo x₀ := by
          rw [← add_smul]; simp
        rw [this, hstereoInv_left x₀ hpx.symm]
  }⟩

instance simplyConnectedSpace_sphere2 : SimplyConnectedSpace (Sphere 2) := by
  have hpc : PathConnectedSpace (Sphere 2) := by
    refine ⟨⟨northPole 2⟩, fun x y => ?_⟩
    by_cases hxy : x.1 = -y.1
    · -- Connect `x` to an orthogonal unit vector `z` then `z` to `y`
      obtain ⟨n, hn, hnx, _⟩ := exists_nonzero_orth_vec3 x.1 x.1
      let z := normalizeSphere n hn
      have hxz : ‖x.1 - z.1‖ < 2 := sphere_dist_lt_two_of_ne_neg x z fun h => by
        have h1 : ⟪z.1, x.1⟫ = 0 := by
          change ⟪‖n‖⁻¹ • n, x.1⟫ = 0; rw [inner_smul_left, hnx, mul_zero]
        rw [h] at h1
        have : ⟪z.1, z.1⟫ = 0 := by simp [inner_neg_right] at h1
        rw [real_inner_self_eq_norm_sq, sphere_norm z] at this
        norm_num at this
      have hzy : ‖z.1 - y.1‖ < 2 := sphere_dist_lt_two_of_ne_neg z y fun h => by
        have h1 : ⟪z.1, x.1⟫ = 0 := by
          change ⟪‖n‖⁻¹ • n, x.1⟫ = 0; rw [inner_smul_left, hnx, mul_zero]
        have hyz : y.1 = -z.1 := by rw [← neg_eq_iff_eq_neg]; exact h.symm
        rw [hxy, hyz] at h1
        simp only [neg_neg, real_inner_self_eq_norm_sq, sphere_norm z] at h1
        norm_num at h1
      have mkJ : ∀ {a b : Sphere 2}, ‖a.1 - b.1‖ < 2 → Joined a b := fun {a b} hab =>
        ⟨{ toFun := fun t => normalizeSphere ((1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1)
             (convex_combo_ne_zero (sphere_norm a) (sphere_norm b) hab t)
           continuous_toFun := by
             refine Continuous.subtype_mk ?_ _
             have hv : Continuous (fun t : unitInterval => (1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1) :=
               ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
                 (continuous_subtype_val.smul continuous_const)
             exact ((continuous_norm.comp hv).inv₀ (fun t => norm_ne_zero_iff.mpr
               (convex_combo_ne_zero (sphere_norm a) (sphere_norm b) hab t))).smul hv
           source' := Subtype.ext (by simp [normalizeSphere, sphere_norm a])
           target' := Subtype.ext (by simp [normalizeSphere, sphere_norm b]) }⟩
      exact (mkJ hxz).trans (mkJ hzy)
    · have hab := sphere_dist_lt_two_of_ne_neg x y hxy
      exact ⟨{ toFun := fun t => normalizeSphere ((1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1)
                 (convex_combo_ne_zero (sphere_norm x) (sphere_norm y) hab t)
               continuous_toFun := by
                 refine Continuous.subtype_mk ?_ _
                 have hv : Continuous (fun t : unitInterval => (1 - (t : ℝ)) • x.1 +
                   (t : ℝ) • y.1) :=
                   ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
                     (continuous_subtype_val.smul continuous_const)
                 exact ((continuous_norm.comp hv).inv₀ (fun t => norm_ne_zero_iff.mpr
                   (convex_combo_ne_zero (sphere_norm x) (sphere_norm y) hab t))).smul hv
               source' := Subtype.ext (by simp [normalizeSphere, sphere_norm x])
               target' := Subtype.ext (by simp [normalizeSphere, sphere_norm y]) }⟩
  have hloop : ∀ (x₀ : Sphere 2) (γ : Path x₀ x₀), Path.Homotopic γ (Path.refl x₀) := by
    intro x₀ γ
    have huc : UniformContinuous (fun s : unitInterval => (γ s).1) :=
      CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp γ.continuous)
    rw [Metric.uniformContinuous_iff] at huc
    obtain ⟨δ, hδ, hδ_prop⟩ := huc (1 / 2) (by norm_num)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
    have hN : 0 < N := by
      have : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN_gt
      exact Nat.cast_pos.mp this
    have hN_inv : 1 / (N : ℝ) < δ := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      rw [div_lt_iff₀ hNpos]
      have := (div_lt_iff₀ hδ).mp hN_gt
      linarith
    have hstep_dist : ∀ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) →
        ‖(γ s).1 - (γ t).1‖ < 1 / 2 := fun s t hst => by
      have hdist_st : dist s t ≤ 1 / (N : ℝ) := by
        rw [Subtype.dist_eq, Real.dist_eq]; exact hst
      have := hδ_prop (lt_of_le_of_lt hdist_st hN_inv)
      simpa [dist_eq_norm] using this
    let vPL : unitInterval → Euc 3 := plInterp (fun s => (γ s).1) N
    have hvPL_norm : ∀ s : unitInterval, 1 / 2 < ‖vPL s‖ ∧ ‖vPL s‖ ≤ 1 := by
      intro s
      obtain ⟨k₀, hk₀, hs1, hs2⟩ := exists_grid_interval hN s
      change 1 / 2 < ‖plInterp (fun s => (γ s).1) N s‖ ∧ ‖plInterp (fun s => (γ s).1) N s‖ ≤ 1
      rw [plInterp_on_seg (fun s => (γ s).1) hN hk₀ hs1 hs2]
      set α := (N : ℝ) * ((s : ℝ) - (gridPt N k₀ : ℝ))
      have hα0 : 0 ≤ α := mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hs1)
      have hα1 : α ≤ 1 := by
        have hstep := clampPt_sub_gridPt_le hN k₀ s
        rw [clampPt_of_mem N k₀ hs1 hs2, abs_of_nonneg (sub_nonneg.mpr hs1)] at hstep
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
        have hmul : (N : ℝ) * ((s : ℝ) - (gridPt N k₀ : ℝ)) ≤ 1 := by
          rw [← le_div_iff₀' hNpos]; exact hstep
        exact hmul
      have hdiff_le : ‖(γ (gridPt N (k₀ + 1))).1 - (γ (gridPt N k₀)).1‖ < 1 / 2 :=
        hstep_dist _ _ (by
          have h := clampPt_sub_gridPt_le hN k₀ (gridPt N (k₀ + 1))
          rwa [clampPt_of_ge N k₀ le_rfl] at h)
      have hsub : ((1 - α) • (γ (gridPt N k₀)).1 + α • (γ (gridPt N (k₀ + 1))).1) -
          (γ (gridPt N k₀)).1 = α • ((γ (gridPt N (k₀ + 1))).1 - (γ (gridPt N k₀)).1) := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hnear : ‖((1 - α) • (γ (gridPt N k₀)).1 + α • (γ (gridPt N (k₀ + 1))).1) -
          (γ (gridPt N k₀)).1‖ < 1 / 2 := by
        rw [hsub, norm_smul, Real.norm_of_nonneg hα0]
        nlinarith [norm_nonneg ((γ (gridPt N (k₀ + 1))).1 - (γ (gridPt N k₀)).1)]
      constructor
      · have htri := norm_sub_norm_le (γ (gridPt N k₀)).1
          ((1 - α) • (γ (gridPt N k₀)).1 + α • (γ (gridPt N (k₀ + 1))).1)
        rw [norm_sub_rev, sphere_norm] at htri
        linarith
      · calc ‖(1 - α) • (γ (gridPt N k₀)).1 + α • (γ (gridPt N (k₀ + 1))).1‖
            ≤ ‖(1 - α) • (γ (gridPt N k₀)).1‖ + ‖α • (γ (gridPt N (k₀ + 1))).1‖ := norm_add_le _ _
          _ = (1 - α) * 1 + α * 1 := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                  Real.norm_of_nonneg hα0, sphere_norm, sphere_norm]
          _ = 1 := by ring
    have hvPL_ne : ∀ s, vPL s ≠ 0 := fun s => norm_pos_iff.mp (by linarith [(hvPL_norm s).1])
    let γPL : Path x₀ x₀ := {
      toFun := fun s => normalizeSphere (vPL s) (hvPL_ne s)
      continuous_toFun := Continuous.subtype_mk
        (((continuous_norm.comp (continuous_plInterp _ N)).inv₀
          (fun s => norm_ne_zero_iff.mpr (hvPL_ne s))).smul (continuous_plInterp _ N)) _
      source' := Subtype.ext (by
        change ‖vPL 0‖⁻¹ • vPL 0 = x₀.1
        rw [show vPL 0 =
          (γ 0).1 from plInterp_zero _ N, γ.source, sphere_norm x₀, inv_one, one_smul])
      target' := Subtype.ext (by
        change ‖vPL 1‖⁻¹ • vPL 1 = x₀.1
        rw [show vPL 1 =
          (γ 1).1 from plInterp_one _ hN, γ.target, sphere_norm x₀, inv_one, one_smul])
    }
    -- Homotopy `γ ≃ γPL` rel `{0, 1}`
    have hdist_PL : ∀ s : unitInterval, ‖(γ s).1 - (γPL s).1‖ < 2 := by
      intro s
      obtain ⟨k₀, hk₀, hs1, hs2⟩ := exists_grid_interval hN s
      have h1 : ‖(γ s).1 - (γ (gridPt N k₀)).1‖ < 1 / 2 :=
        hstep_dist s (gridPt N k₀) (by
          have h := clampPt_sub_gridPt_le hN k₀ s
          rwa [clampPt_of_mem N k₀ hs1 hs2] at h)
      have h2 : ‖(γ (gridPt N k₀)).1 - vPL s‖ < 1 / 2 := by
        rw [norm_sub_rev]
        change ‖plInterp (fun s => (γ s).1) N s - (γ (gridPt N k₀)).1‖ < 1 / 2
        rw [plInterp_on_seg (fun s => (γ s).1) hN hk₀ hs1 hs2]
        set α := (N : ℝ) * ((s : ℝ) - (gridPt N k₀ : ℝ))
        have hα0 : 0 ≤ α := mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hs1)
        have hα1 : α ≤ 1 := by
          have hstep := clampPt_sub_gridPt_le hN k₀ s
          rw [clampPt_of_mem N k₀ hs1 hs2, abs_of_nonneg (sub_nonneg.mpr hs1)] at hstep
          have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
          have hmul : (N : ℝ) * ((s : ℝ) - (gridPt N k₀ : ℝ)) ≤ 1 := by
            rw [← le_div_iff₀' hNpos]; exact hstep
          exact hmul
        have hdiff_le : ‖(γ (gridPt N (k₀ + 1))).1 - (γ (gridPt N k₀)).1‖ < 1 / 2 :=
          hstep_dist _ _ (by
            have h := clampPt_sub_gridPt_le hN k₀ (gridPt N (k₀ + 1))
            rwa [clampPt_of_ge N k₀ le_rfl] at h)
        have hsub : ((1 - α) • (γ (gridPt N k₀)).1 + α • (γ (gridPt N (k₀ + 1))).1) -
            (γ (gridPt N k₀)).1 = α • ((γ (gridPt N (k₀ + 1))).1 - (γ (gridPt N k₀)).1) := by
          rw [sub_smul, one_smul, smul_sub]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hα0]
        nlinarith [norm_nonneg ((γ (gridPt N (k₀ + 1))).1 - (γ (gridPt N k₀)).1)]
      have h3 : ‖vPL s - (γPL s).1‖ < 1 / 2 := by
        change ‖vPL s - ‖vPL s‖⁻¹ • vPL s‖ < 1 / 2
        have hrew : vPL s - ‖vPL s‖⁻¹ • vPL s = (1 - ‖vPL s‖⁻¹) • vPL s := by
          rw [sub_smul, one_smul]
        rw [hrew, norm_smul, Real.norm_eq_abs]
        have hpos : 0 < ‖vPL s‖ := by linarith [(hvPL_norm s).1]
        have hle1 : ‖vPL s‖ ≤ 1 := (hvPL_norm s).2
        have hinv_ge : 1 ≤ ‖vPL s‖⁻¹ := (one_le_inv₀ hpos).mpr hle1
        rw [abs_of_nonpos (by linarith), neg_sub, sub_mul, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
        linarith [(hvPL_norm s).1]
      calc ‖(γ s).1 - (γPL s).1‖
          ≤ ‖(γ s).1 - (γ (gridPt N k₀)).1‖ + ‖(γ (gridPt N k₀)).1 - vPL s‖ +
              ‖vPL s - (γPL s).1‖ := by
            have := norm_add_le ((γ s).1 - (γ (gridPt N k₀)).1) ((γ (gridPt N k₀)).1 - (γPL s).1)
            have := norm_add_le ((γ (gridPt N k₀)).1 - vPL s) (vPL s - (γPL s).1)
            have heq1 : ((γ s).1 - (γ (gridPt N k₀)).1) + ((γ (gridPt N k₀)).1 - (γPL s).1) =
                (γ s).1 - (γPL s).1 := by abel
            have heq2 : ((γ (gridPt N k₀)).1 - vPL s) + (vPL s - (γPL s).1) =
                (γ (gridPt N k₀)).1 - (γPL s).1 := by abel
            linarith [heq1 ▸ norm_add_le ((γ s).1 - (γ (gridPt N k₀)).1) ((γ (gridPt N k₀)).1 -
              (γPL s).1),
              heq2 ▸ norm_add_le ((γ (gridPt N k₀)).1 - vPL s) (vPL s - (γPL s).1)]
        _ < 2 := by linarith
    have hhom1 : Path.Homotopic γ γPL := ⟨{
      toFun := fun q => normalizeSphere ((1 - (q.1 : ℝ)) • (γ q.2).1 + (q.1 : ℝ) • (γPL q.2).1)
        (convex_combo_ne_zero (sphere_norm (γ q.2)) (sphere_norm (γPL q.2)) (hdist_PL q.2) q.1)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hv : Continuous (fun q : unitInterval × unitInterval =>
            (1 - (q.1 : ℝ)) • (γ q.2).1 + (q.1 : ℝ) • (γPL q.2).1) :=
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))).add
            ((continuous_subtype_val.comp continuous_fst).smul
              (continuous_subtype_val.comp (γPL.continuous.comp continuous_snd)))
        exact ((continuous_norm.comp hv).inv₀ (fun q => norm_ne_zero_iff.mpr
          (convex_combo_ne_zero (sphere_norm (γ q.2)) (sphere_norm (γPL q.2))
            (hdist_PL q.2) q.1))).smul hv
      map_zero_left := fun s => Subtype.ext (by simp [normalizeSphere, sphere_norm (γ s)])
      map_one_left := fun s => Subtype.ext (by simp [normalizeSphere, sphere_norm (γPL s)])
      prop' := fun t s hs => by
        rcases hs with rfl | rfl
        · apply Subtype.ext
          change ‖(1 - (t : ℝ)) • (γ 0).1 + (t : ℝ) • (γPL 0).1‖⁻¹ •
            ((1 - (t : ℝ)) • (γ 0).1 + (t : ℝ) • (γPL 0).1) = (γ 0).1
          rw [γ.source, γPL.source, ← add_smul, sub_add_cancel, one_smul, sphere_norm x₀,
            inv_one, one_smul]
        · apply Subtype.ext
          change ‖(1 - (t : ℝ)) • (γ 1).1 + (t : ℝ) • (γPL 1).1‖⁻¹ •
            ((1 - (t : ℝ)) • (γ 1).1 + (t : ℝ) • (γPL 1).1) = (γ 1).1
          rw [γ.target, γPL.target, ← add_smul, sub_add_cancel, one_smul, sphere_norm x₀,
            inv_one, one_smul]
    }⟩
    -- Find a point `p ∈ Sphere 2` avoiding `γPL` and `x₀`
    have h_orth : ∀ k : Fin N, ∃ n : Euc 3, n ≠ 0 ∧
        ⟪n, (γ (gridPt N k.1)).1⟫ = 0 ∧ ⟪n, (γ (gridPt N (k.1 + 1))).1⟫ = 0 :=
      fun k => exists_nonzero_orth_vec3 _ _
    choose nvec hn_ne hna hnb using h_orth
    obtain ⟨nx, hnx_ne, hnx0, _⟩ := exists_nonzero_orth_vec3 x₀.1 x₀.1
    let polyOf : Euc 3 → Polynomial ℝ :=
      fun n => Polynomial.C (n 0) + Polynomial.C (n 1) * Polynomial.X +
        Polynomial.C (n 2) * Polynomial.X ^ 2
    have hpoly_ne : ∀ n : Euc 3, n ≠ 0 → polyOf n ≠ 0 := by
      intro n hn h0
      apply hn
      ext i
      fin_cases i
      · have := congrArg (fun P => Polynomial.coeff P 0) h0
        simpa [polyOf] using this
      · have := congrArg (fun P => Polynomial.coeff P 1) h0
        simpa [polyOf, Polynomial.coeff_X] using this
      · have := congrArg (fun P => Polynomial.coeff P 2) h0
        simpa [polyOf, Polynomial.coeff_X_pow] using this
    let Q : Polynomial ℝ := polyOf nx * ∏ k : Fin N, polyOf (nvec k)
    have hQ_ne : Q ≠ 0 :=
      mul_ne_zero (hpoly_ne nx hnx_ne)
        (Finset.prod_ne_zero_iff.mpr fun k _ => hpoly_ne (nvec k) (hn_ne k))
    have hex_t : ∃ t : ℝ, Polynomial.eval t Q ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : (Set.univ : Set ℝ) ⊆ (Q.roots.toFinset : Set ℝ) := by
        intro t _
        simp [Polynomial.mem_roots hQ_ne, hall t]
      exact Set.infinite_univ ((Q.roots.toFinset.finite_toSet).subset hsub)
    obtain ⟨t₀, ht₀⟩ := hex_t
    let u₀ : Euc 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, t₀, t₀ ^ 2]
    have hu₀_ne : u₀ ≠ 0 := fun h =>
      (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [u₀] using congrArg (fun v : Euc 3 => v 0) h)
    let p : Sphere 2 := normalizeSphere u₀ hu₀_ne
    have hinner_u₀ : ∀ n : Euc 3, ⟪n, u₀⟫ = Polynomial.eval t₀ (polyOf n) := by
      intro n
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change ∑ i : Fin 3, u₀ i * n i = _
      rw [Fin.sum_univ_three]
      simp [u₀, polyOf]
      ring
    have hpx : p ≠ x₀ := by
      intro h
      have h0 : ⟪nx, p.1⟫ = 0 := by rw [h, hnx0]
      have h1 : ‖u₀‖⁻¹ * ⟪nx, u₀⟫ = 0 := by
        simpa [p, normalizeSphere, inner_smul_right] using h0
      have h2 : ⟪nx, u₀⟫ = 0 :=
        (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hu₀_ne))
      rw [hinner_u₀] at h2
      have : Polynomial.eval t₀ Q = 0 := by simp [Q, h2]
      exact ht₀ this
    have havoid : ∀ s : unitInterval, γPL s ≠ p := by
      intro s hsp
      obtain ⟨k₀, hk₀, hs1, hs2⟩ := exists_grid_interval hN s
      let k : Fin N := ⟨k₀, hk₀⟩
      have hseg : ⟪nvec k, vPL s⟫ = 0 := by
        change ⟪nvec k, plInterp (fun s => (γ s).1) N s⟫ = 0
        rw [plInterp_on_seg (fun s => (γ s).1) hN hk₀ hs1 hs2, inner_add_right,
          inner_smul_right, inner_smul_right, hna k, hnb k]
        simp
      have hp0 : ⟪nvec k, p.1⟫ = 0 := by
        rw [← hsp]
        change ⟪nvec k, ‖vPL s‖⁻¹ • vPL s⟫ = 0
        rw [inner_smul_right, hseg, mul_zero]
      have h1 : ‖u₀‖⁻¹ * ⟪nvec k, u₀⟫ = 0 := by
        simpa [p, normalizeSphere, inner_smul_right] using hp0
      have h2 : ⟪nvec k, u₀⟫ = 0 :=
        (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hu₀_ne))
      rw [hinner_u₀] at h2
      have hprod0 : Polynomial.eval t₀ (∏ j : Fin N, polyOf (nvec j)) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ k) h2
      have : Polynomial.eval t₀ Q = 0 := by
        simp [Q, Polynomial.eval_mul, hprod0]
      exact ht₀ this
    exact hhom1.trans (loop_nullhomotopic_of_avoids_point hpx γPL havoid)
  rw [simply_connected_iff_unique_homotopic]
  refine ⟨⟨northPole 2⟩, fun x y => ?_⟩
  obtain ⟨p₀⟩ := hpc.joined x y
  refine ⟨{
    default := Quotient.mk _ p₀
    uniq := fun q => by
      induction q using Quotient.ind with
      | _ p₁ =>
        apply Quotient.sound
        have h1 : Path.Homotopic (p₁.trans p₀.symm) (Path.refl x) := hloop x (p₁.trans p₀.symm)
        have h2 : Path.Homotopic ((p₁.trans p₀.symm).trans p₀) ((Path.refl x).trans p₀) :=
          h1.hcomp (Path.Homotopic.refl p₀)
        have h3 : Path.Homotopic (p₁.trans (p₀.symm.trans p₀)) ((p₁.trans p₀.symm).trans p₀) :=
          (Path.Homotopic.trans_assoc p₁ p₀.symm p₀).symm
        have h4 : Path.Homotopic (p₁.trans (Path.refl y)) (p₁.trans (p₀.symm.trans p₀)) :=
          (Path.Homotopic.refl p₁).hcomp (Path.Homotopic.symm_trans p₀).symm
        exact ((Path.Homotopic.trans_refl p₁).symm.trans h4).trans
          (h3.trans (h2.trans (Path.Homotopic.refl_trans p₀)))
  }⟩



/-! ### Part B: Path-Space Fibration and Quaternion Hopf Fibration -/

abbrev PathSpace (B : Type) [TopologicalSpace B] (b₀ : B) : Type :=
  { γ : C(unitInterval, B) // γ 0 = b₀ }

def pathEndEval (B : Type) [TopologicalSpace B] (b₀ : B) : C(PathSpace B b₀, B) :=
  ⟨fun γ => γ.1 1, (continuous_eval_const (1 : unitInterval)).comp continuous_subtype_val⟩

lemma isHurewiczFibration_pathEndEval (B : Type) [TopologicalSpace B] (b₀ : B) :
    IsHurewiczFibration (pathEndEval B b₀) := by
  intro Z _ g H hcomp
  let u : unitInterval × unitInterval → ℝ := fun ts => (1 + (ts.1 : ℝ)) * (ts.2 : ℝ)
  let clamp1 : ℝ → unitInterval :=
    fun r => ⟨max 0 (min 1 r), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hclamp1 : Continuous clamp1 :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  let F : (Z × unitInterval) × unitInterval → B := fun p =>
    if u (p.1.2, p.2) ≤ 1 then
      (g p.1.1).1 (clamp1 (u (p.1.2, p.2)))
    else
      H (p.1.1, clamp1 (u (p.1.2, p.2) - 1))
  have hu_cont : Continuous (fun p : (Z × unitInterval) × unitInterval => u (p.1.2, p.2)) :=
    (continuous_const.add (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).mul
      (continuous_subtype_val.comp continuous_snd)
  have hF_cont : Continuous F := by
    refine Continuous.if_le ?_ ?_ hu_cont continuous_const ?_
    · exact continuous_eval.comp
        ((continuous_subtype_val.comp (g.continuous.comp
          (continuous_fst.comp continuous_fst))).prodMk
          (hclamp1.comp hu_cont))
    · exact H.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk (hclamp1.comp (hu_cont.sub continuous_const)))
    · intro p hp
      have hc1 : clamp1 (u (p.1.2, p.2)) = 1 := by
        apply Subtype.ext; change max 0 (min 1 (u (p.1.2, p.2))) = 1; rw [hp]; norm_num
      have hc0 : clamp1 (u (p.1.2, p.2) - 1) = 0 := by
        apply Subtype.ext; change max 0 (min 1 (u (p.1.2, p.2) - 1)) = 0; rw [hp]; norm_num
      rw [hc1, hc0]
      exact hcomp p.1.1
  let Htilde_raw : C(Z × unitInterval, C(unitInterval, B)) :=
    ContinuousMap.curry ⟨F, hF_cont⟩
  have h0 : ∀ q : Z × unitInterval, Htilde_raw q 0 = b₀ := by
    intro q
    change F (q, 0) = b₀
    have hu0 : u (q.2, 0) = 0 := by simp [u]
    have hc0 : clamp1 0 = 0 := by apply Subtype.ext; norm_num [clamp1]
    change (if u (q.2, 0) ≤ 1 then (g q.1).1 (clamp1 (u (q.2, 0)))
      else H (q.1, clamp1 (u (q.2, 0) - 1))) = b₀
    rw [hu0, if_pos (by norm_num), hc0]
    exact (g q.1).2
  refine ⟨⟨fun q => ⟨Htilde_raw q, h0 q⟩, Continuous.subtype_mk Htilde_raw.continuous _⟩, ?_, ?_⟩
  · intro z
    apply Subtype.ext; ext s
    change F ((z, 0), s) = (g z).1 s
    have hu0 : u (0, s) = (s : ℝ) := by simp [u]
    change (if u (0, s) ≤ 1 then (g z).1 (clamp1 (u (0, s)))
      else H (z, clamp1 (u (0, s) - 1))) = (g z).1 s
    rw [hu0, if_pos s.2.2]
    have hcs : clamp1 (s : ℝ) = s := by
      apply Subtype.ext; change max 0 (min 1 (s : ℝ)) = (s : ℝ)
      rw [min_eq_right s.2.2, max_eq_right s.2.1]
    rw [hcs]
  · intro z t
    change F ((z, t), 1) = H (z, t)
    have hu1 : u (t, 1) = 1 + (t : ℝ) := by simp [u]
    change (if u (t, 1) ≤ 1 then (g z).1 (clamp1 (u (t, 1)))
      else H (z, clamp1 (u (t, 1) - 1))) = H (z, t)
    by_cases ht : (t : ℝ) = 0
    · have ht0 : t = 0 := Subtype.ext ht
      have hc1 : clamp1 1 = 1 := by apply Subtype.ext; norm_num [clamp1]
      rw [hu1, ht, add_zero, if_pos le_rfl, hc1, ht0]
      exact hcomp z
    · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht)
      rw [hu1, if_neg (by linarith), add_sub_cancel_left]
      have hct : clamp1 (t : ℝ) = t := by
        apply Subtype.ext; change max 0 (min 1 (t : ℝ)) = (t : ℝ)
        rw [min_eq_right t.2.2, max_eq_right t.2.1]
      rw [hct]

instance contractibleSpace_pathSpace (B : Type) [TopologicalSpace B] (b₀ : B) :
    ContractibleSpace (PathSpace B b₀) := by
  let c₀ : PathSpace B b₀ := ⟨ContinuousMap.const _ b₀, rfl⟩
  let mulI : unitInterval × unitInterval → unitInterval := fun p =>
    ⟨(1 - (p.1 : ℝ)) * (p.2 : ℝ),
      ⟨mul_nonneg (by linarith [p.1.2.2]) p.2.2.1,
       by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]⟩⟩
  have hmulI : Continuous mulI :=
    Continuous.subtype_mk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)) _
  let F : (unitInterval × PathSpace B b₀) × unitInterval → B :=
    fun q => q.1.2.1 (mulI (q.1.1, q.2))
  have hF_cont : Continuous F :=
    continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (hmulI.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  let Hraw := ContinuousMap.curry ⟨F, hF_cont⟩
  have h0 : ∀ q : unitInterval × PathSpace B b₀, Hraw q 0 = b₀ := fun q => by
    change q.2.1 (mulI (q.1, 0)) = b₀
    have : mulI (q.1, 0) = 0 := Subtype.ext (by simp [mulI])
    rw [this]; exact q.2.2
  refine (contractible_iff_id_nullhomotopic (PathSpace B b₀)).mpr ⟨c₀, ⟨{
    toFun := fun q => ⟨Hraw q, h0 q⟩
    continuous_toFun := Continuous.subtype_mk Hraw.continuous _
    map_zero_left := fun γ => by
      apply Subtype.ext; ext s
      change γ.1 (mulI (0, s)) = γ.1 s
      have : mulI (0, s) = s := Subtype.ext (by simp [mulI])
      rw [this]
    map_one_left := fun γ => by
      apply Subtype.ext; ext s
      change γ.1 (mulI (1, s)) = b₀
      have : mulI (1, s) = 0 := Subtype.ext (by simp [mulI])
      rw [this]; exact γ.2
  }⟩⟩

noncomputable def pathEndEvalFiberHomeo (B : Type) [TopologicalSpace B] (b₀ : B) :
    ↥(pathEndEval B b₀ ⁻¹' {b₀}) ≃ₜ BasedLoopSpace B b₀ :=
  { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
    invFun := fun γ => ⟨⟨γ.1, γ.2.1⟩, γ.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) _
    continuous_invFun := Continuous.subtype_mk
      (Continuous.subtype_mk continuous_subtype_val _) _ }

/-! ### Quaternion Hopf Map `Sphere 3 → Sphere 2` and Explicit Quaternion HLP -/

private noncomputable def euc4ToQuat (x : Euc 4) : ℍ :=
  ⟨x 0, x 1, x 2, x 3⟩

private noncomputable def quatToEuc4 (q : ℍ) : Euc 4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![q.re, q.imI, q.imJ, q.imK]

private noncomputable def quatToEuc3 (q : ℍ) : Euc 3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![q.imI, q.imJ, q.imK]

private noncomputable def euc3ToQuat (x : Euc 3) : ℍ :=
  ⟨0, x 0, x 1, x 2⟩

private lemma quat_normSq_eq (q : ℍ) :
    Quaternion.normSq q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  simp [Quaternion.normSq_def']

private lemma norm_euc4ToQuat (x : Euc 4) : ‖euc4ToQuat x‖ = ‖x‖ := by
  have h1 : ‖euc4ToQuat x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, quat_normSq_eq, norm_sq_euc, Fin.sum_univ_four]
    rfl
  nlinarith [norm_nonneg (euc4ToQuat x), norm_nonneg x]

private lemma norm_euc3ToQuat (x : Euc 3) : ‖euc3ToQuat x‖ = ‖x‖ := by
  have h1 : ‖euc3ToQuat x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, quat_normSq_eq, norm_sq_euc, Fin.sum_univ_three]
    simp [euc3ToQuat]
  nlinarith [norm_nonneg (euc3ToQuat x), norm_nonneg x]

private lemma norm_quatToEuc4 (q : ℍ) : ‖quatToEuc4 q‖ = ‖q‖ := by
  have h1 : ‖quatToEuc4 q‖ ^ 2 = ‖q‖ ^ 2 := by
    have hR : ‖q‖ ^ 2 = Quaternion.normSq q := by rw [sq, Quaternion.normSq_eq_norm_mul_self]
    rw [norm_sq_euc, Fin.sum_univ_four, hR, quat_normSq_eq]
    rfl
  nlinarith [norm_nonneg (quatToEuc4 q), norm_nonneg q]

private lemma norm_quatToEuc3_of_re_zero {q : ℍ} (hq : q.re = 0) : ‖quatToEuc3 q‖ = ‖q‖ := by
  have h1 : ‖quatToEuc3 q‖ ^ 2 = ‖q‖ ^ 2 := by
    have hR : ‖q‖ ^ 2 = Quaternion.normSq q := by rw [sq, Quaternion.normSq_eq_norm_mul_self]
    rw [norm_sq_euc, Fin.sum_univ_three, hR, quat_normSq_eq, hq]
    simp [quatToEuc3]
  nlinarith [norm_nonneg (quatToEuc3 q), norm_nonneg q]

private def quatI : ℍ := ⟨0, 1, 0, 0⟩
private def quatJ : ℍ := ⟨0, 0, 1, 0⟩
private def quatK : ℍ := ⟨0, 0, 0, 1⟩

private lemma q_mul_re (a b : ℍ) :
    (a * b).re = a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK := by simp
private lemma q_mul_imI (a b : ℍ) :
    (a * b).imI = a.re * b.imI + a.imI * b.re + a.imJ * b.imK - a.imK * b.imJ := by simp
private lemma q_mul_imJ (a b : ℍ) :
    (a * b).imJ = a.re * b.imJ - a.imI * b.imK + a.imJ * b.re + a.imK * b.imI := by simp
private lemma q_mul_imK (a b : ℍ) :
    (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re := by simp
private lemma q_sub_re (a b : ℍ) : (a - b).re = a.re - b.re := rfl
private lemma q_sub_imI (a b : ℍ) : (a - b).imI = a.imI - b.imI := rfl
private lemma q_sub_imJ (a b : ℍ) : (a - b).imJ = a.imJ - b.imJ := rfl
private lemma q_sub_imK (a b : ℍ) : (a - b).imK = a.imK - b.imK := rfl
private lemma q_add_re (a b : ℍ) : (a + b).re = a.re + b.re := rfl
private lemma q_add_imI (a b : ℍ) : (a + b).imI = a.imI + b.imI := rfl
private lemma q_add_imJ (a b : ℍ) : (a + b).imJ = a.imJ + b.imJ := rfl
private lemma q_add_imK (a b : ℍ) : (a + b).imK = a.imK + b.imK := rfl
private lemma q_star_re (a : ℍ) : (star a).re = a.re := by simp
private lemma q_star_imI (a : ℍ) : (star a).imI = -a.imI := rfl
private lemma q_star_imJ (a : ℍ) : (star a).imJ = -a.imJ := rfl
private lemma q_star_imK (a : ℍ) : (star a).imK = -a.imK := rfl
private lemma q_coe_re (r : ℝ) : ((r : ℍ)).re = r := rfl
private lemma q_coe_imI (r : ℝ) : ((r : ℍ)).imI = 0 := rfl
private lemma q_coe_imJ (r : ℝ) : ((r : ℍ)).imJ = 0 := rfl
private lemma q_coe_imK (r : ℝ) : ((r : ℍ)).imK = 0 := rfl
private lemma q_smul_re (r : ℝ) (a : ℍ) : (r • a).re = r * a.re := rfl

private lemma quat_star_eq_neg {v : ℍ} (hv0 : v.re = 0) : star v = -v := by
  ext <;> simp [hv0]

private lemma quat_sq_eq_neg_one {v : ℍ} (hv0 : v.re = 0) (hv : ‖v‖ = 1) : v * v = -1 := by
  have hst := quat_star_eq_neg hv0
  have h1 : star v * v = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hv, mul_one,
      Quaternion.coe_one]
  rw [hst, neg_mul] at h1
  exact neg_eq_iff_eq_neg.mp h1

private lemma continuous_euc4ToQuat : Continuous euc4ToQuat := by
  have h : euc4ToQuat = fun x : Euc 4 =>
      ((x 0 : ℝ) : ℍ) + ((x 1 : ℝ) : ℍ) * quatI + ((x 2 : ℝ) : ℍ) * quatJ +
        ((x 3 : ℝ) : ℍ) * quatK := by
    funext x; ext <;> simp <;> simp [euc4ToQuat, quatI, quatJ, quatK]
  rw [h]
  have hc : ∀ i : Fin 4, Continuous (fun x : Euc 4 => ((x i : ℝ) : ℍ)) :=
    fun i => Quaternion.continuous_coe.comp (EuclideanSpace.proj i).continuous
  exact (((hc 0).add ((hc 1).mul continuous_const)).add
    ((hc 2).mul continuous_const)).add ((hc 3).mul continuous_const)

private lemma continuous_euc3ToQuat : Continuous euc3ToQuat := by
  have h : euc3ToQuat = fun x : Euc 3 =>
      ((x 0 : ℝ) : ℍ) * quatI + ((x 1 : ℝ) : ℍ) * quatJ +
        ((x 2 : ℝ) : ℍ) * quatK := by
    funext x; ext <;> simp <;> simp [euc3ToQuat, quatI, quatJ, quatK]
  rw [h]
  have hc : ∀ i : Fin 3, Continuous (fun x : Euc 3 => ((x i : ℝ) : ℍ)) :=
    fun i => Quaternion.continuous_coe.comp (EuclideanSpace.proj i).continuous
  exact (((hc 0).mul continuous_const).add ((hc 1).mul continuous_const)).add
    ((hc 2).mul continuous_const)

private lemma continuous_quat_re : Continuous (fun q : ℍ => q.re) := by
  have h : (fun q : ℍ => q.re) = fun q : ℍ => ⟪q, (1 : ℍ)⟫ := by
    funext q; simp [Quaternion.inner_def]
  rw [h]; exact continuous_id.inner continuous_const

private lemma continuous_quat_imI : Continuous (fun q : ℍ => q.imI) := by
  have h : (fun q : ℍ => q.imI) = fun q : ℍ => ⟪q, quatI⟫ := by
    funext q; simp [Quaternion.inner_def]; simp [quatI]
  rw [h]; exact continuous_id.inner continuous_const

private lemma continuous_quat_imJ : Continuous (fun q : ℍ => q.imJ) := by
  have h : (fun q : ℍ => q.imJ) = fun q : ℍ => ⟪q, quatJ⟫ := by
    funext q; simp [Quaternion.inner_def]; simp [quatJ]
  rw [h]; exact continuous_id.inner continuous_const

private lemma continuous_quat_imK : Continuous (fun q : ℍ => q.imK) := by
  have h : (fun q : ℍ => q.imK) = fun q : ℍ => ⟪q, quatK⟫ := by
    funext q; simp [Quaternion.inner_def]; simp [quatK]
  rw [h]; exact continuous_id.inner continuous_const

private lemma continuous_quatToEuc4 : Continuous quatToEuc4 :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
    (continuous_pi fun i => by
      fin_cases i
      · exact continuous_quat_re
      · exact continuous_quat_imI
      · exact continuous_quat_imJ
      · exact continuous_quat_imK)

private lemma continuous_quatToEuc3 : Continuous quatToEuc3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
    (continuous_pi fun i => by
      fin_cases i
      · exact continuous_quat_imI
      · exact continuous_quat_imJ
      · exact continuous_quat_imK)

private lemma hopfQuat_re_zero (q : ℍ) : (q * quatI * star q).re = 0 := by
  simp only [q_mul_re, q_mul_imI, q_mul_imJ, q_mul_imK, q_star_re, q_star_imI,
    q_star_imJ, q_star_imK]
  simp only [quatI]
  ring

private lemma hopfQuat_norm {q : ℍ} (hq : ‖q‖ = 1) : ‖q * quatI * star q‖ = 1 := by
  have hi : ‖quatI‖ = 1 := by
    have : ‖quatI‖ ^ 2 = 1 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, quat_normSq_eq]; norm_num [quatI]
    nlinarith [norm_nonneg quatI]
  rw [norm_mul, norm_mul, hq, hi, Quaternion.norm_star, hq]; norm_num

/-- The Hopf map `Sphere 3 → Sphere 2`, defined via quaternion conjugation `q ↦ q i q̄`. -/
noncomputable def hopfMap : C(Sphere 3, Sphere 2) :=
  ⟨fun x =>
    ⟨quatToEuc3 (euc4ToQuat x.1 * quatI * star (euc4ToQuat x.1)), by
      rw [Metric.mem_sphere, dist_zero_right,
        norm_quatToEuc3_of_re_zero (hopfQuat_re_zero _),
        hopfQuat_norm (by rw [norm_euc4ToQuat, sphere_norm x])]⟩,
    Continuous.subtype_mk
      (continuous_quatToEuc3.comp
        (((continuous_euc4ToQuat.comp continuous_subtype_val).mul continuous_const).mul
          (continuous_star.comp (continuous_euc4ToQuat.comp continuous_subtype_val))))
      (fun x => by
        rw [Metric.mem_sphere, dist_zero_right]
        change ‖quatToEuc3 (euc4ToQuat x.1 * quatI * star (euc4ToQuat x.1))‖ = 1
        rw [norm_quatToEuc3_of_re_zero (hopfQuat_re_zero _),
          hopfQuat_norm (by rw [norm_euc4ToQuat, sphere_norm x])])⟩

/-- Canonical minimal quaternion rotation taking `v` to `w` for imaginary unit `v, w` with `w ≠
-v`. -/
private noncomputable def quatRot (v w : ℍ) : ℍ :=
  ‖(1 : ℍ) - w * v‖⁻¹ • ((1 : ℍ) - w * v)

private lemma quat_one_sub_mul_normSq {v w : ℍ} (hv0 : v.re = 0) (hw0 : w.re = 0)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖(1 : ℍ) - w * v‖ ^ 2 = 4 - ‖w - v‖ ^ 2 := by
  have hvsq : v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = 1 := by
    have := Quaternion.normSq_eq_norm_mul_self v
    rw [quat_normSq_eq, hv0, hv] at this; linarith
  have hwsq : w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 = 1 := by
    have := Quaternion.normSq_eq_norm_mul_self w
    rw [quat_normSq_eq, hw0, hw] at this; linarith
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, sq, ← Quaternion.normSq_eq_norm_mul_self,
    quat_normSq_eq, quat_normSq_eq]
  simp only [q_sub_re, q_sub_imI, q_sub_imJ, q_sub_imK, q_mul_re, q_mul_imI, q_mul_imJ, q_mul_imK,
    hv0, hw0]
  change (1 - (0 * 0 - w.imI * v.imI - w.imJ * v.imJ - w.imK * v.imK)) ^ 2 +
      (0 - (0 * v.imI + w.imI * 0 + w.imJ * v.imK - w.imK * v.imJ)) ^ 2 +
      (0 - (0 * v.imJ - w.imI * v.imK + w.imJ * 0 + w.imK * v.imI)) ^ 2 +
      (0 - (0 * v.imK + w.imI * v.imJ - w.imJ * v.imI + w.imK * 0)) ^ 2 =
    4 - ((0 - 0) ^ 2 + (w.imI - v.imI) ^ 2 + (w.imJ - v.imJ) ^ 2 + (w.imK - v.imK) ^ 2)
  nlinarith [hvsq, hwsq]

private lemma quat_one_sub_mul_conj {v w : ℍ} (hv0 : v.re = 0) (hw0 : w.re = 0)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ((1 : ℍ) - w * v) * v = w * ((1 : ℍ) - w * v) := by
  have hv2 := quat_sq_eq_neg_one hv0 hv
  have hw2 := quat_sq_eq_neg_one hw0 hw
  rw [sub_mul, one_mul, mul_assoc, hv2, mul_neg_one, sub_neg_eq_add,
    mul_sub, mul_one, ← mul_assoc, hw2, neg_one_mul, sub_neg_eq_add, add_comm]

private lemma quatRot_self {v : ℍ} (hv0 : v.re = 0) (hv : ‖v‖ = 1) :
    quatRot v v = 1 := by
  have hvsq : v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = 1 := by
    have := Quaternion.normSq_eq_norm_mul_self v
    rw [quat_normSq_eq, hv0, hv] at this; linarith
  have hvv : (1 : ℍ) - v * v = (2 : ℝ) • (1 : ℍ) := by
    ext <;> simp [hv0] <;> linarith [hvsq]
  simp only [quatRot, hvv, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    norm_one, mul_one, smul_smul]
  norm_num

private lemma quatRot_norm {v w : ℍ} (hv0 : v.re = 0) (hw0 : w.re = 0)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖w - v‖ < 2) :
    ‖quatRot v w‖ = 1 := by
  have hns := quat_one_sub_mul_normSq hv0 hw0 hv hw
  have hpos : 0 < ‖(1 : ℍ) - w * v‖ := by
    nlinarith [norm_nonneg ((1 : ℍ) - w * v), norm_nonneg (w - v)]
  simp only [quatRot, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

private lemma quatRot_conj {v w : ℍ} (hv0 : v.re = 0) (hw0 : w.re = 0)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖w - v‖ < 2) :
    quatRot v w * v * star (quatRot v w) = w := by
  have hnorm := quatRot_norm hv0 hw0 hv hw hd
  have hcomm : quatRot v w * v = w * quatRot v w := by
    simp only [quatRot, smul_mul_assoc, mul_smul_comm, quat_one_sub_mul_conj hv0 hw0 hv hw]
  have hunit : quatRot v w * star (quatRot v w) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hnorm, mul_one,
      Quaternion.coe_one]
  rw [hcomm, mul_assoc, hunit, mul_one]

private lemma quatRot_sub_one_norm_lt {v w : ℍ} (hv0 : v.re = 0) (hw0 : w.re = 0)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hd : ‖w - v‖ < 1 / 4) :
    ‖quatRot v w - 1‖ < 1 / 4 := by
  have hns := quat_one_sub_mul_normSq hv0 hw0 hv hw
  have hd2 : ‖w - v‖ ^ 2 < 1 / 16 := by nlinarith [norm_nonneg (w - v)]
  have hu_pos : 0 < ‖(1 : ℍ) - w * v‖ := by nlinarith [norm_nonneg ((1 : ℍ) - w * v)]
  have hu_gt : 31 / 16 < ‖(1 : ℍ) - w * v‖ := by nlinarith [norm_nonneg ((1 : ℍ) - w * v)]
  have hre : ((1 : ℍ) - w * v).re = ‖(1 : ℍ) - w * v‖ ^ 2 / 2 := by
    have hvsq : v.imI ^ 2 + v.imJ ^ 2 + v.imK ^ 2 = 1 := by
      have := Quaternion.normSq_eq_norm_mul_self v
      rw [quat_normSq_eq, hv0, hv] at this; linarith
    have hwsq : w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 = 1 := by
      have := Quaternion.normSq_eq_norm_mul_self w
      rw [quat_normSq_eq, hw0, hw] at this; linarith
    rw [hns, sq, ← Quaternion.normSq_eq_norm_mul_self, quat_normSq_eq]
    simp only [q_sub_re, q_sub_imI, q_sub_imJ, q_sub_imK, q_mul_re, hv0, hw0]
    change 1 - (0 * 0 - w.imI * v.imI - w.imJ * v.imJ - w.imK * v.imK) =
      (4 - ((0 - 0) ^ 2 + (w.imI - v.imI) ^ 2 + (w.imJ - v.imJ) ^ 2 + (w.imK - v.imK) ^ 2)) / 2
    nlinarith [hvsq, hwsq]
  have hrot_re : (quatRot v w).re = ‖(1 : ℍ) - w * v‖ / 2 := by
    have hsm : (quatRot v w).re = ‖(1 : ℍ) - w * v‖⁻¹ * ((1 : ℍ) - w * v).re :=
      q_smul_re _ _
    rw [hsm, hre]
    field_simp [ne_of_gt hu_pos]
  have hsub_sq : ‖quatRot v w - 1‖ ^ 2 = 2 - 2 * (quatRot v w).re := by
    have hrn := quatRot_norm hv0 hw0 hv hw (by linarith)
    rw [norm_sub_sq_real, hrn, norm_one]
    have hin : ⟪quatRot v w, (1 : ℍ)⟫ = (quatRot v w).re := by simp [Quaternion.inner_def]
    rw [hin]; ring
  rw [hrot_re] at hsub_sq
  have hsq_lt : ‖quatRot v w - 1‖ ^ 2 < 1 / 16 := by linarith
  nlinarith [norm_nonneg (quatRot v w - 1)]

/-- `partialTransport` lifts `H(z, t)` along the `N`-grid using `clampPt` (100% continuous!). -/
private noncomputable def partialTransport {Z : Type} (Hq : Z × unitInterval → ℍ)
    (N : ℕ) (z : Z) (t : unitInterval) : ℕ → ℍ
  | 0 => 1
  | k + 1 =>
    quatRot (Hq (z, gridPt N k)) (Hq (z, clampPt N k t)) * partialTransport Hq N z t k

private noncomputable def totalTransport {Z : Type} (Hq : Z × unitInterval → ℍ)
    (N : ℕ) (z : Z) (t : unitInterval) : ℍ :=
  partialTransport Hq N z t N

private lemma partialTransport_zero {Z : Type} (Hq : Z × unitInterval → ℍ)
    (hre : ∀ q, (Hq q).re = 0) (hnorm : ∀ q, ‖Hq q‖ = 1) (N : ℕ) (z : Z) :
    ∀ k, partialTransport Hq N z 0 k = 1
  | 0 => rfl
  | k + 1 => by
    simp only [partialTransport, clampPt_zero, quatRot_self (hre _) (hnorm _),
      partialTransport_zero Hq hre hnorm N z k, mul_one]

private lemma partialTransport_norm {Z : Type} (Hq : Z × unitInterval → ℍ)
    (hre : ∀ q, (Hq q).re = 0) (hnorm : ∀ q, ‖Hq q‖ = 1) {N : ℕ} (hN : 0 < N) {z : Z}
    (hsmall : ∀ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) → ‖Hq (z, s) - Hq (z, t)‖ < 2)
    (t : unitInterval) : ∀ k, ‖partialTransport Hq N z t k‖ = 1
  | 0 => norm_one
  | k + 1 => by
    simp only [partialTransport, norm_mul,
      quatRot_norm (hre _) (hre _) (hnorm _) (hnorm _)
        (hsmall _ _ (clampPt_sub_gridPt_le hN k t)),
      partialTransport_norm Hq hre hnorm hN hsmall t k, mul_one]

private lemma partialTransport_conj {Z : Type} (Hq : Z × unitInterval → ℍ)
    (hre : ∀ q, (Hq q).re = 0) (hnorm : ∀ q, ‖Hq q‖ = 1) {N : ℕ} (hN : 0 < N) {z : Z}
    (hsmall : ∀ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) → ‖Hq (z, s) - Hq (z, t)‖ < 2)
    (t : unitInterval) :
    ∀ k, partialTransport Hq N z t k * Hq (z, 0) * star (partialTransport Hq N z t k) =
      Hq (z, ⟨min (gridPt N k : ℝ) (t : ℝ),
        ⟨le_min (gridPt N k).2.1 t.2.1, le_trans (min_le_right _ _) t.2.2⟩⟩)
  | 0 => by
    have h0 : (⟨min (gridPt N 0 : ℝ) (t : ℝ),
        ⟨le_min (gridPt N 0).2.1 t.2.1, le_trans (min_le_right _ _) t.2.2⟩⟩ : unitInterval) =
          0 := by
      apply Subtype.ext; simp [gridPt_zero, min_eq_left t.2.1]
    simp [partialTransport, h0]
  | k + 1 => by
    simp only [partialTransport, star_mul]
    set R := quatRot (Hq (z, gridPt N k)) (Hq (z, clampPt N k t))
    set P := partialTransport Hq N z t k
    have hassoc : R * P * Hq (z, 0) * (star P * star R) =
      R * (P * Hq (z, 0) * star P) * star R := by
      simp only [mul_assoc]
    rw [hassoc, partialTransport_conj Hq hre hnorm hN hsmall t k]
    by_cases ht : (t : ℝ) ≤ (gridPt N k : ℝ)
    · have hR1 : R = 1 := by
        show quatRot (Hq (z, gridPt N k)) (Hq (z, clampPt N k t)) = 1
        rw [clampPt_of_le N k ht, quatRot_self (hre _) (hnorm _)]
      rw [hR1, star_one, one_mul, mul_one]
      congr 1; apply Prod.ext; · rfl
      apply Subtype.ext
      change min (gridPt N k : ℝ) (t : ℝ) = min (gridPt N (k + 1) : ℝ) (t : ℝ)
      rw [min_eq_right ht, min_eq_right (le_trans ht (gridPt_mono N (Nat.le_succ k)))]
    · push Not at ht
      have hmin1 : (⟨min (gridPt N k : ℝ) (t : ℝ),
          ⟨le_min (gridPt N k).2.1 t.2.1, le_trans (min_le_right _ _) t.2.2⟩⟩ : unitInterval) =
          gridPt N k := by
        apply Subtype.ext; exact min_eq_left (le_of_lt ht)
      have hmin2 : clampPt N k t = ⟨min (gridPt N (k + 1) : ℝ) (t : ℝ),
          ⟨le_min (gridPt N (k + 1)).2.1 t.2.1, le_trans (min_le_right _ _) t.2.2⟩⟩ := by
        apply Subtype.ext
        change max (gridPt N k : ℝ) (min (gridPt N (k + 1) : ℝ) (t : ℝ)) =
          min (gridPt N (k + 1) : ℝ) (t : ℝ)
        exact max_eq_right (le_min (gridPt_mono N (Nat.le_succ k)) (le_of_lt ht))
      rw [hmin1]
      have hRc : R * Hq (z, gridPt N k) * star R = Hq (z, clampPt N k t) :=
        quatRot_conj (hre _) (hre _) (hnorm _) (hnorm _)
          (hsmall _ _ (clampPt_sub_gridPt_le hN k t))
      rw [hRc, hmin2]

private lemma totalTransport_conj {Z : Type} (Hq : Z × unitInterval → ℍ)
    (hre : ∀ q, (Hq q).re = 0) (hnorm : ∀ q, ‖Hq q‖ = 1) {N : ℕ} (hN : 0 < N) {z : Z}
    (hsmall : ∀ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) → ‖Hq (z, s) - Hq (z, t)‖ < 2)
    (t : unitInterval) :
    totalTransport Hq N z t * Hq (z, 0) * star (totalTransport Hq N z t) = Hq (z, t) := by
  have h := partialTransport_conj Hq hre hnorm hN hsmall t N
  have ht : (⟨min (gridPt N N : ℝ) (t : ℝ),
      ⟨le_min (gridPt N N).2.1 t.2.1, le_trans (min_le_right _ _) t.2.2⟩⟩ : unitInterval) = t := by
    apply Subtype.ext; rw [gridPt_self hN]; exact min_eq_right t.2.2
  simpa [totalTransport, ht] using h

private lemma totalTransport_step_bound {Z : Type} (Hq : Z × unitInterval → ℍ)
    (hre : ∀ q, (Hq q).re = 0) (hnorm : ∀ q, ‖Hq q‖ = 1) {N : ℕ} (hN : 0 < N) {z : Z}
    (hsmall : ∀ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) →
      ‖Hq (z, s) - Hq (z, t)‖ < 1 / 4)
    {k₀ : ℕ} (hk₀ : k₀ < N) {t₀ t₁ : unitInterval}
    (h0a : (gridPt N k₀ : ℝ) ≤ (t₀ : ℝ)) (h0b : (t₀ : ℝ) ≤ (gridPt N (k₀ + 1) : ℝ))
    (h1a : (gridPt N k₀ : ℝ) ≤ (t₁ : ℝ)) (h1b : (t₁ : ℝ) ≤ (gridPt N (k₀ + 1) : ℝ)) :
    ‖totalTransport Hq N z t₁ - totalTransport Hq N z t₀‖ < 1 / 2 := by
  have hsmall2 : ∀ s t : unitInterval, |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ) →
      ‖Hq (z, s) - Hq (z, t)‖ < 2 := fun s t h => lt_trans (hsmall s t h) (by norm_num)
  have hprefix : ∀ k ≤ k₀, partialTransport Hq N z t₁ k = partialTransport Hq N z t₀ k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ j ih =>
      simp only [partialTransport]
      rw [clampPt_of_ge N j (le_trans (gridPt_mono N hk) h1a),
        clampPt_of_ge N j (le_trans (gridPt_mono N hk) h0a), ih (Nat.le_of_succ_le hk)]
  have hsuffix : ∀ k, k₀ + 1 ≤ k →
      partialTransport Hq N z t₁ k = partialTransport Hq N z t₁ (k₀ + 1) ∧
      partialTransport Hq N z t₀ k = partialTransport Hq N z t₀ (k₀ + 1) := by
    intro k hk
    induction k with
    | zero => omega
    | succ j ih =>
      by_cases hj : k₀ + 1 ≤ j
      · obtain ⟨ih1, ih0⟩ := ih hj
        simp only [partialTransport,
          clampPt_of_le N j (le_trans h1b (gridPt_mono N hj)),
          clampPt_of_le N j (le_trans h0b (gridPt_mono N hj)),
          quatRot_self (hre _) (hnorm _), one_mul]
        exact ⟨ih1, ih0⟩
      · have hjeq : j = k₀ := by omega
        subst hjeq
        exact ⟨rfl, rfl⟩
  obtain ⟨hs1, hs0⟩ := hsuffix N hk₀
  rw [totalTransport, totalTransport, hs1, hs0]
  simp only [partialTransport, hprefix k₀ le_rfl, ← sub_mul, norm_mul,
    partialTransport_norm Hq hre hnorm hN hsmall2 t₀ k₀, mul_one]
  have hb1 : ‖quatRot (Hq (z, gridPt N k₀)) (Hq (z, clampPt N k₀ t₁)) - 1‖ < 1 / 4 :=
    quatRot_sub_one_norm_lt (hre _) (hre _) (hnorm _) (hnorm _)
      (hsmall _ _ (clampPt_sub_gridPt_le hN k₀ t₁))
  have hb0 : ‖quatRot (Hq (z, gridPt N k₀)) (Hq (z, clampPt N k₀ t₀)) - 1‖ < 1 / 4 :=
    quatRot_sub_one_norm_lt (hre _) (hre _) (hnorm _) (hnorm _)
      (hsmall _ _ (clampPt_sub_gridPt_le hN k₀ t₀))
  calc ‖quatRot (Hq (z, gridPt N k₀)) (Hq (z, clampPt N k₀ t₁)) -
          quatRot (Hq (z, gridPt N k₀)) (Hq (z, clampPt N k₀ t₀))‖
      = ‖(quatRot (Hq (z, gridPt N k₀)) (Hq (z, clampPt N k₀ t₁)) - 1) -
          (quatRot (Hq (z, gridPt N k₀)) (Hq (z, clampPt N k₀ t₀)) - 1)‖ := by abel_nf
    _ ≤ ‖quatRot (Hq (z, gridPt N k₀)) (Hq (z, clampPt N k₀ t₁)) - 1‖ +
        ‖quatRot (Hq (z, gridPt N k₀)) (Hq (z, clampPt N k₀ t₀)) - 1‖ := norm_sub_le _ _
    _ < 1 / 2 := by linarith

/-- Complex embedding into `ℍ`: `a + b i ↦ ⟨a, b, 0, 0⟩`. -/
private def complexToQuat (w : ℂ) : ℍ := ⟨w.re, w.im, 0, 0⟩
private def quatToComplex (q : ℍ) : ℂ := ⟨q.re, q.imI⟩

private lemma continuous_complexToQuat : Continuous complexToQuat := by
  have h : complexToQuat = fun w : ℂ => ((w.re : ℝ) : ℍ) + ((w.im : ℝ) : ℍ) * quatI := by
    funext w; ext <;> simp <;> simp [complexToQuat, quatI]
  rw [h]
  exact (Quaternion.continuous_coe.comp Complex.continuous_re).add
    ((Quaternion.continuous_coe.comp Complex.continuous_im).mul continuous_const)

private lemma continuous_quatToComplex : Continuous quatToComplex := by
  have h : quatToComplex = fun q : ℍ => (q.re : ℂ) + (q.imI : ℂ) * Complex.I := by
    funext q; apply Complex.ext <;> simp [quatToComplex]
  rw [h]
  exact (Complex.continuous_ofReal.comp continuous_quat_re).add
    ((Complex.continuous_ofReal.comp continuous_quat_imI).mul continuous_const)

private lemma complexToQuat_mul (w₁ w₂ : ℂ) :
    complexToQuat (w₁ * w₂) = complexToQuat w₁ * complexToQuat w₂ := by
  ext
  · simp only [q_mul_re]; simp [complexToQuat]
  · simp only [q_mul_imI]; simp [complexToQuat]
  · simp only [q_mul_imJ]; simp [complexToQuat]
  · simp only [q_mul_imK]; simp [complexToQuat]

private lemma complexToQuat_one : complexToQuat 1 = 1 := by
  ext <;> simp [complexToQuat]

private lemma quat_comm_quatI_of_hopf_eq {q₁ q₂ : ℍ} (h1 : ‖q₁‖ = 1) (h2 : ‖q₂‖ = 1)
    (heq : q₁ * quatI * star q₁ = q₂ * quatI * star q₂) :
    complexToQuat (quatToComplex (star q₁ * q₂)) = star q₁ * q₂ := by
  have hu1 : star q₁ * q₁ = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h1, mul_one,
      Quaternion.coe_one]
  set α := star q₁ * q₂
  have hcomm : α * quatI = quatI * α := by
    have hstep : star q₁ * (q₁ * quatI * star q₁) * q₂ = star q₁ * (q₂ * quatI * star q₂) * q₂ :=
      congrArg (fun x => star q₁ * x * q₂) heq
    have hL : star q₁ * (q₁ * quatI * star q₁) * q₂ = quatI * α := by
      calc star q₁ * (q₁ * quatI * star q₁) * q₂
          = (star q₁ * q₁) * quatI * (star q₁ * q₂) := by simp [mul_assoc]
        _ = quatI * α := by rw [hu1, one_mul]
    have hR : star q₁ * (q₂ * quatI * star q₂) * q₂ = α * quatI := by
      calc star q₁ * (q₂ * quatI * star q₂) * q₂
          = (star q₁ * q₂) * quatI * (star q₂ * q₂) := by simp [mul_assoc]
        _ = α * quatI := by
            have hu2' : star q₂ * q₂ = 1 := by
              rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h2, mul_one,
                Quaternion.coe_one]
            rw [hu2', mul_one]
    rw [hL, hR] at hstep
    exact hstep.symm
  have hj : α.imJ = 0 := by
    have := congrArg (fun q : ℍ => q.imK) hcomm
    simp only [q_mul_imK] at this; simp only [quatI] at this; linarith
  have hk : α.imK = 0 := by
    have := congrArg (fun q : ℍ => q.imJ) hcomm
    simp only [q_mul_imJ] at this; simp only [quatI] at this; linarith
  ext <;> simp [complexToQuat, quatToComplex, hj, hk]

private lemma norm_quatToComplex_of_comm {q : ℍ} (h : complexToQuat (quatToComplex q) = q) :
    ‖quatToComplex q‖ = ‖q‖ := by
  have hj : q.imJ = 0 := by
    have := congrArg (fun x : ℍ => x.imJ) h; simpa [complexToQuat] using this.symm
  have hk : q.imK = 0 := by
    have := congrArg (fun x : ℍ => x.imK) h; simpa [complexToQuat] using this.symm
  have hsq : ‖quatToComplex q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, ← Quaternion.normSq_eq_norm_mul_self,
      quat_normSq_eq, hj, hk]
    simp [quatToComplex]; ring
  nlinarith [norm_nonneg (quatToComplex q), norm_nonneg q]

private lemma complex_exp_arg_of_norm_one {w : ℂ} (hw : ‖w‖ = 1) :
    Complex.exp (Complex.I * (Complex.arg w : ℂ)) = w := by
  have := Complex.norm_mul_exp_arg_mul_I w
  rw [hw, Complex.ofReal_one, one_mul, mul_comm] at this
  exact this

private lemma complex_mul_conj_re_pos {w₀ w₁ : ℂ} (h0 : ‖w₀‖ = 1) (h1 : ‖w₁‖ = 1)
    (hd : ‖w₁ - w₀‖ < 1) : 0 < (w₁ * starRingEnd ℂ w₀).re := by
  have hsq : ‖w₁ - w₀‖ ^ 2 = 2 - 2 * (w₁ * starRingEnd ℂ w₀).re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h0' : w₀.re ^ 2 + w₀.im ^ 2 = 1 := by
      have := Complex.sq_norm w₀; rw [h0, Complex.normSq_apply] at this; linarith
    have h1' : w₁.re ^ 2 + w₁.im ^ 2 = 1 := by
      have := Complex.sq_norm w₁; rw [h1, Complex.normSq_apply] at this; linarith
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [h0', h1']
  nlinarith [norm_nonneg (w₁ - w₀)]

/-- Continuous modulus of continuity `m_N(z) = sup_{|s - t| ≤ 1/N} ‖Hq(z, s) - Hq(z, t)‖`. -/
private noncomputable def modCont {Z : Type} (Hq : Z × unitInterval → ℍ) (N : ℕ) (z : Z) : ℝ :=
  sSup {r : ℝ | ∃ p : {q : unitInterval × unitInterval // |(q.1 : ℝ) - (q.2 : ℝ)| ≤ 1 / (N : ℝ)},
    r = ‖Hq (z, p.1.1) - Hq (z, p.1.2)‖}

private lemma continuous_modCont {Z : Type} [TopologicalSpace Z]
    {Hq : Z × unitInterval → ℍ} (hHq : Continuous Hq) (N : ℕ) :
    Continuous (modCont Hq N) := by
  let K : Set (unitInterval × unitInterval) := {q | |(q.1 : ℝ) - (q.2 : ℝ)| ≤ 1 / (N : ℝ)}
  have hK_closed : IsClosed K :=
    isClosed_le (continuous_abs.comp
      ((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd))) continuous_const
  have hK_compact : IsCompact K := hK_closed.isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  have hK_ne : Nonempty K := ⟨⟨(0, 0), by simp [K]⟩⟩
  let F : Z → K → ℝ := fun z p => ‖Hq (z, p.1.1) - Hq (z, p.1.2)‖
  have hF_cont : Continuous (Function.uncurry F) :=
    continuous_norm.comp
      ((hHq.comp (continuous_fst.prodMk (continuous_fst.comp
        (continuous_subtype_val.comp continuous_snd)))).sub
       (hHq.comp (continuous_fst.prodMk (continuous_snd.comp
         (continuous_subtype_val.comp continuous_snd)))))
  rw [continuous_iff_continuousAt]
  intro z₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  -- By compactness of `K`, find open `U ∋ z₀` such that `|F z p - F z₀ p| < ε / 2` for all `p ∈ K`.
  have hcover : ∀ p : K, ∃ U : Set Z, IsOpen U ∧ z₀ ∈ U ∧
      ∃ V : Set K, IsOpen V ∧ p ∈ V ∧ ∀ z ∈ U, ∀ q ∈ V, |F z q - F z₀ q| < ε / 2 := by
    intro p
    have hcont_at : ContinuousAt (Function.uncurry F) (z₀, p) := hF_cont.continuousAt
    -- Use `nhds_prod_eq` directly:
    have hmem : {x : Z × K | dist (Function.uncurry F x) (F z₀ p) < ε / 4} ∈ nhds (z₀, p) :=
      Metric.ball_mem_nhds _ (by linarith) |> fun hb => hcont_at.preimage_mem_nhds hb
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨U₀, hU₀, V₀, hV₀, hsub⟩ := hmem
    obtain ⟨U, hUsub, hUopen, hzU⟩ := mem_nhds_iff.mp hU₀
    obtain ⟨V, hVsub, hVopen, hpV⟩ := mem_nhds_iff.mp hV₀
    refine ⟨U, hUopen, hzU, V, hVopen, hpV, fun z hz q hq => ?_⟩
    have h1 : |F z q - F z₀ p| < ε / 4 := by
      simpa [Real.dist_eq] using hsub (Set.mk_mem_prod (hUsub hz) (hVsub hq))
    have h2 : |F z₀ q - F z₀ p| < ε / 4 := by
      simpa [Real.dist_eq] using hsub (Set.mk_mem_prod (hUsub hzU) (hVsub hq))
    have htri : |F z q - F z₀ q| ≤ |F z q - F z₀ p| + |F z₀ p - F z₀ q| := by
      simpa [sub_add_sub_cancel] using abs_add_le (F z q - F z₀ p) (F z₀ p - F z₀ q)
    rw [abs_sub_comm (F z₀ p)] at htri
    linarith
  choose U hUopen hzU V hVopen hpV hUV using hcover
  obtain ⟨s, hs⟩ :=
    isCompact_univ.elim_finite_subcover V hVopen (fun p _ => Set.mem_iUnion.mpr ⟨p, hpV p⟩)
  let W : Set Z := ⋂ p ∈ s, U p
  have hWopen : IsOpen W := isOpen_biInter_finset fun p _ => hUopen p
  have hzW : z₀ ∈ W := Set.mem_iInter₂.mpr fun p _ => hzU p
  refine Filter.mem_of_superset (hWopen.mem_nhds hzW) fun z hz => ?_
  have hF_unif : ∀ q : K, |F z q - F z₀ q| < ε / 2 := by
    intro q
    have hq : q ∈ ⋃ p ∈ s, V p := hs (Set.mem_univ q)
    rcases Set.mem_iUnion₂.mp hq with ⟨p, hp, hqV⟩
    exact hUV p z (Set.mem_iInter₂.mp hz p hp) q hqV
  have hbdd : ∀ w : Z, BddAbove (Set.range (F w)) := fun w => by
    have hc : IsCompact (Set.range (F w)) := by
      rw [← Set.image_univ]
      exact isCompact_univ.image (hF_cont.comp (continuous_const.prodMk continuous_id))
    exact hc.bddAbove
  have hmod_eq : ∀ w : Z, modCont Hq N w = sSup (Set.range (F w)) := fun w => by
    unfold modCont; congr 1; ext r; simp [F, K, eq_comm]
  change dist (modCont Hq N z) (modCont Hq N z₀) < ε
  rw [Real.dist_eq, hmod_eq z, hmod_eq z₀]
  have hle1 : sSup (Set.range (F z)) ≤ sSup (Set.range (F z₀)) + ε / 2 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    have h1 := (abs_lt.mp (hF_unif q)).2
    have h2 : F z₀ q ≤ sSup (Set.range (F z₀)) := le_csSup (hbdd z₀) ⟨q, rfl⟩
    linarith
  have hle2 : sSup (Set.range (F z₀)) ≤ sSup (Set.range (F z)) + ε / 2 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨q, rfl⟩
    have h1 := (abs_lt.mp (hF_unif q)).1
    have h2 : F z q ≤ sSup (Set.range (F z)) := le_csSup (hbdd z) ⟨q, rfl⟩
    linarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma modCont_antitone {Z : Type} (Hq : Z × unitInterval → ℍ)
    (hnorm : ∀ q, ‖Hq q‖ = 1) {M N : ℕ} (hM : 0 < M) (hMN : M ≤ N) (z : Z) :
    modCont Hq N z ≤ modCont Hq M z := by
  have hle_inv : 1 / (N : ℝ) ≤ 1 / (M : ℝ) :=
    one_div_le_one_div_of_le (Nat.cast_pos.mpr hM) (Nat.cast_le.mpr hMN)
  unfold modCont
  refine csSup_le ⟨0, ⟨⟨(0, 0), by simp⟩, by simp⟩⟩ ?_
  rintro r ⟨⟨q, hq⟩, rfl⟩
  refine le_csSup ?_ ⟨⟨q, le_trans hq hle_inv⟩, rfl⟩
  refine ⟨2, ?_⟩
  rintro _ ⟨⟨q', _⟩, rfl⟩
  calc ‖Hq (z, q'.1) - Hq (z, q'.2)‖
      ≤ ‖Hq (z, q'.1)‖ + ‖Hq (z, q'.2)‖ := norm_sub_le _ _
    _ = 2 := by rw [hnorm, hnorm]; norm_num

private lemma norm_sub_le_modCont {Z : Type} (Hq : Z × unitInterval → ℍ)
    (hnorm : ∀ q, ‖Hq q‖ = 1) (N : ℕ) (z : Z) {s t : unitInterval}
    (hst : |(s : ℝ) - (t : ℝ)| ≤ 1 / (N : ℝ)) :
    ‖Hq (z, s) - Hq (z, t)‖ ≤ modCont Hq N z := by
  unfold modCont
  refine le_csSup ⟨2, ?_⟩ ⟨⟨(s, t), hst⟩, rfl⟩
  rintro _ ⟨⟨q', _⟩, rfl⟩
  calc ‖Hq (z, q'.1) - Hq (z, q'.2)‖
      ≤ ‖Hq (z, q'.1)‖ + ‖Hq (z, q'.2)‖ := norm_sub_le _ _
    _ = 2 := by rw [hnorm, hnorm]; norm_num

private lemma exists_modCont_lt {Z : Type} [TopologicalSpace Z]
    {Hq : Z × unitInterval → ℍ} (hHq : Continuous Hq) (z : Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ modCont Hq N z < ε := by
  have huc : UniformContinuous (fun s : unitInterval => Hq (z, s)) :=
    CompactSpace.uniformContinuous_of_continuous (hHq.comp (continuous_const.prodMk continuous_id))
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hδ_prop⟩ := huc (ε / 2) (by linarith)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN : 0 < N := Nat.cast_pos.mp (lt_trans (by positivity) hN_gt)
  have hN_inv : 1 / (N : ℝ) < δ := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [div_lt_iff₀ hNpos]
    linarith [(div_lt_iff₀ hδ).mp hN_gt]
  refine ⟨N, hN, ?_⟩
  have hle : modCont Hq N z ≤ ε / 2 := by
    unfold modCont
    refine csSup_le ⟨0, ⟨⟨(0, 0), by simp⟩, by simp⟩⟩ ?_
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    have := hδ_prop (lt_of_le_of_lt (by simpa [Subtype.dist_eq, Real.dist_eq] using hq) hN_inv)
    exact le_of_lt (by simpa [dist_eq_norm] using this)
  linarith

private noncomputable def hopfLN {Z : Type} (gq : Z → ℍ) (Hq : Z × unitInterval → ℍ)
    (N : ℕ) (z : Z) (t : unitInterval) : ℍ :=
  totalTransport Hq N z t * gq z

private noncomputable def hopfAlpha {Z : Type} (gq : Z → ℍ) (Hq : Z × unitInterval → ℍ)
    (N : ℕ) (z : Z) (t : unitInterval) : ℂ :=
  quatToComplex (star (hopfLN gq Hq N z t) * hopfLN gq Hq (N + 1) z t)

private noncomputable def hopfTheta {Z : Type} (gq : Z → ℍ) (Hq : Z × unitInterval → ℍ)
    (N : ℕ) (z : Z) (t : unitInterval) : ℝ :=
  ∑ m ∈ Finset.range (N * (N + 1)),
    Complex.arg (hopfAlpha gq Hq N z (clampPt (N * (N + 1)) m t) *
      starRingEnd ℂ (hopfAlpha gq Hq N z (gridPt (N * (N + 1)) m)))

private noncomputable def hopfBump (r : ℝ) : ℝ := max 0 (min 1 (3 - 16 * r))

private lemma continuous_hopfBump : Continuous hopfBump :=
  continuous_const.max (continuous_const.min (continuous_const.sub
    (continuous_const.mul continuous_id)))

private lemma hopfBump_one {r : ℝ} (hr : r ≤ 1 / 8) : hopfBump r = 1 := by
  simp only [hopfBump, min_eq_left (by linarith : (1 : ℝ) ≤ 3 - 16 * r), max_eq_right zero_le_one]

private lemma hopfBump_zero {r : ℝ} (hr : r ≥ 3 / 16) : hopfBump r = 0 := by
  have h1 : 3 - 16 * r ≤ 0 := by linarith
  simp only [hopfBump, min_eq_right (by linarith : 3 - 16 * r ≤ 1), max_eq_left h1]

private noncomputable def hopfLiftWith {Z : Type} (gq : Z → ℍ) (Hq : Z × unitInterval → ℍ)
    (M : ℕ) (z : Z) (t : unitInterval) : ℍ :=
  hopfLN gq Hq M z t * complexToQuat (Complex.exp
    (-(Complex.I * ((∑ N ∈ Finset.Ico 1 M, hopfBump (modCont Hq N z) *
      hopfTheta gq Hq N z t : ℝ) : ℂ))))

private lemma hopfLN_contOn {Z : Type} [TopologicalSpace Z] {gq : Z → ℍ} {Hq : Z × unitInterval → ℍ}
    (hgq_cont : Continuous gq) (hHq_cont : Continuous Hq)
    (hHq_re : ∀ p, (Hq p).re = 0) (hHq_norm : ∀ p, ‖Hq p‖ = 1) {N : ℕ} (hN : 0 < N) :
    ContinuousOn (fun p : Z × unitInterval => hopfLN gq Hq N p.1 p.2)
      ({z : Z | modCont Hq N z < 1 / 4} ×ˢ Set.univ) := by
  have hpart : ∀ k, ContinuousOn (fun p : Z × unitInterval => partialTransport Hq N p.1 p.2 k)
      ({z : Z | modCont Hq N z < 1 / 4} ×ˢ Set.univ) := by
    intro k
    induction k with
    | zero => exact continuousOn_const
    | succ j ih =>
      refine ContinuousOn.mul ?_ ih
      have hv : Continuous (fun p : Z × unitInterval => Hq (p.1, gridPt N j)) :=
        hHq_cont.comp (continuous_fst.prodMk continuous_const)
      have hw : Continuous (fun p : Z × unitInterval => Hq (p.1, clampPt N j p.2)) :=
        hHq_cont.comp (continuous_fst.prodMk ((continuous_clampPt N j).comp continuous_snd))
      have hu : Continuous (fun p : Z × unitInterval => (1 : ℍ) - Hq (p.1, clampPt N j p.2) *
          Hq (p.1, gridPt N j)) := continuous_const.sub (hw.mul hv)
      change ContinuousOn (fun p : Z × unitInterval =>
        ‖(1 : ℍ) - Hq (p.1, clampPt N j p.2) * Hq (p.1, gridPt N j)‖⁻¹ •
          ((1 : ℍ) - Hq (p.1, clampPt N j p.2) * Hq (p.1, gridPt N j))) _
      refine ContinuousOn.smul (M := ℝ) ?_ hu.continuousOn
      refine (continuous_norm.comp hu).continuousOn.inv₀ fun p hp => ?_
      have hlt : ‖Hq (p.1, clampPt N j p.2) - Hq (p.1, gridPt N j)‖ < 2 := by
        have := norm_sub_le_modCont Hq hHq_norm N p.1 (clampPt_sub_gridPt_le hN j p.2)
        have hp1 : modCont Hq N p.1 < 1 / 4 := hp.1
        linarith
      have hns := quat_one_sub_mul_normSq (hHq_re (p.1, gridPt N j)) (hHq_re (p.1, clampPt N j p.2))
        (hHq_norm (p.1, gridPt N j)) (hHq_norm (p.1, clampPt N j p.2))
      have hpos : 0 < ‖(1 : ℍ) - Hq (p.1, clampPt N j p.2) * Hq (p.1, gridPt N j)‖ := by
        nlinarith [norm_nonneg ((1 : ℍ) - Hq (p.1, clampPt N j p.2) * Hq (p.1, gridPt N j)),
          norm_nonneg (Hq (p.1, clampPt N j p.2) - Hq (p.1, gridPt N j))]
      exact ne_of_gt hpos
  exact (hpart N).mul (hgq_cont.comp continuous_fst).continuousOn

private lemma hopfLN_norm {Z : Type} {gq : Z → ℍ} {Hq : Z × unitInterval → ℍ}
    (hgq_norm : ∀ z, ‖gq z‖ = 1) (hHq_re : ∀ p, (Hq p).re = 0) (hHq_norm : ∀ p, ‖Hq p‖ = 1)
    {N : ℕ} (hN : 0 < N) {z : Z} (hz : modCont Hq N z < 1 / 4) (t : unitInterval) :
    ‖hopfLN gq Hq N z t‖ = 1 := by
  have hsm : ∀ s₁ s₂ : unitInterval, |(s₁ : ℝ) - (s₂ : ℝ)| ≤ 1 / (N : ℝ) →
      ‖Hq (z, s₁) - Hq (z, s₂)‖ < 2 := fun s₁ s₂ h =>
    lt_of_le_of_lt (norm_sub_le_modCont Hq hHq_norm N z h) (by linarith)
  simp only [hopfLN, totalTransport, norm_mul,
    partialTransport_norm Hq hHq_re hHq_norm hN hsm t N, hgq_norm z, mul_one]

private lemma hopfLN_hopf {Z : Type} {gq : Z → ℍ} {Hq : Z × unitInterval → ℍ}
    (hHq_re : ∀ p, (Hq p).re = 0) (hHq_norm : ∀ p, ‖Hq p‖ = 1)
    (hcomp_q : ∀ z, gq z * quatI * star (gq z) = Hq (z, 0))
    {N : ℕ} (hN : 0 < N) {z : Z} (hz : modCont Hq N z < 1 / 4) (t : unitInterval) :
    hopfLN gq Hq N z t * quatI * star (hopfLN gq Hq N z t) = Hq (z, t) := by
  have hsm : ∀ s₁ s₂ : unitInterval, |(s₁ : ℝ) - (s₂ : ℝ)| ≤ 1 / (N : ℝ) →
      ‖Hq (z, s₁) - Hq (z, s₂)‖ < 2 := fun s₁ s₂ h =>
    lt_of_le_of_lt (norm_sub_le_modCont Hq hHq_norm N z h) (by linarith)
  simp only [hopfLN, star_mul]
  calc (totalTransport Hq N z t * gq z) * quatI * (star (gq z) * star (totalTransport Hq N z t))
      = totalTransport Hq N z t * (gq z * quatI * star (gq z)) *
        star (totalTransport Hq N z t) := by
        simp [mul_assoc]
    _ = totalTransport Hq N z t * Hq (z, 0) * star (totalTransport Hq N z t) := by rw [hcomp_q z]
    _ = Hq (z, t) := totalTransport_conj Hq hHq_re hHq_norm hN hsm t

private lemma hopfLN_zero {Z : Type} {gq : Z → ℍ} {Hq : Z × unitInterval → ℍ}
    (hHq_re : ∀ p, (Hq p).re = 0) (hHq_norm : ∀ p, ‖Hq p‖ = 1) (N : ℕ) (z : Z) :
    hopfLN gq Hq N z 0 = gq z := by
  simp [hopfLN, totalTransport, partialTransport_zero Hq hHq_re hHq_norm N z N]

private lemma hopfAlpha_comm {Z : Type} {gq : Z → ℍ} {Hq : Z × unitInterval → ℍ}
    (hgq_norm : ∀ z, ‖gq z‖ = 1) (hHq_re : ∀ p, (Hq p).re = 0) (hHq_norm : ∀ p, ‖Hq p‖ = 1)
    (hcomp_q : ∀ z, gq z * quatI * star (gq z) = Hq (z, 0))
    {N : ℕ} (hN : 0 < N) {z : Z} (hz : modCont Hq N z < 1 / 4) (t : unitInterval) :
    complexToQuat (hopfAlpha gq Hq N z t) =
      star (hopfLN gq Hq N z t) * hopfLN gq Hq (N + 1) z t := by
  have hz1 : modCont Hq (N + 1) z < 1 / 4 :=
    lt_of_le_of_lt (modCont_antitone Hq hHq_norm hN (Nat.le_succ N) z) hz
  exact quat_comm_quatI_of_hopf_eq (hopfLN_norm hgq_norm hHq_re hHq_norm hN hz t)
    (hopfLN_norm hgq_norm hHq_re hHq_norm (Nat.succ_pos N) hz1 t)
    (by rw [hopfLN_hopf hHq_re hHq_norm hcomp_q hN hz t,
      hopfLN_hopf hHq_re hHq_norm hcomp_q (Nat.succ_pos N) hz1 t])

private lemma hopfAlpha_norm {Z : Type} {gq : Z → ℍ} {Hq : Z × unitInterval → ℍ}
    (hgq_norm : ∀ z, ‖gq z‖ = 1) (hHq_re : ∀ p, (Hq p).re = 0) (hHq_norm : ∀ p, ‖Hq p‖ = 1)
    (hcomp_q : ∀ z, gq z * quatI * star (gq z) = Hq (z, 0))
    {N : ℕ} (hN : 0 < N) {z : Z} (hz : modCont Hq N z < 1 / 4) (t : unitInterval) :
    ‖hopfAlpha gq Hq N z t‖ = 1 := by
  have hz1 : modCont Hq (N + 1) z < 1 / 4 :=
    lt_of_le_of_lt (modCont_antitone Hq hHq_norm hN (Nat.le_succ N) z) hz
  change ‖quatToComplex (star (hopfLN gq Hq N z t) * hopfLN gq Hq (N + 1) z t)‖ = 1
  rw [norm_quatToComplex_of_comm (hopfAlpha_comm hgq_norm hHq_re hHq_norm hcomp_q hN hz t),
    norm_mul, Quaternion.norm_star,
    hopfLN_norm hgq_norm hHq_re hHq_norm hN hz t,
    hopfLN_norm hgq_norm hHq_re hHq_norm (Nat.succ_pos N) hz1 t, mul_one]

private lemma hopfAlpha_step_re_pos {Z : Type} {gq : Z → ℍ} {Hq : Z × unitInterval → ℍ}
    (hgq_norm : ∀ z, ‖gq z‖ = 1) (hHq_re : ∀ p, (Hq p).re = 0) (hHq_norm : ∀ p, ‖Hq p‖ = 1)
    (hcomp_q : ∀ z, gq z * quatI * star (gq z) = Hq (z, 0))
    {N : ℕ} (hN : 0 < N) {z : Z} (hz : modCont Hq N z < 1 / 4)
    {m : ℕ} (hm : m < N * (N + 1)) (t : unitInterval) :
    0 < (hopfAlpha gq Hq N z (clampPt (N * (N + 1)) m t) *
          starRingEnd ℂ (hopfAlpha gq Hq N z (gridPt (N * (N + 1)) m))).re := by
  have hz1 : modCont Hq (N + 1) z < 1 / 4 :=
    lt_of_le_of_lt (modCont_antitone Hq hHq_norm hN (Nat.le_succ N) z) hz
  set t₀ := gridPt (N * (N + 1)) m
  set t₁ := clampPt (N * (N + 1)) m t
  have ht0_le : (t₀ : ℝ) ≤ (t₁ : ℝ) := le_max_left _ _
  have ht1_le : (t₁ : ℝ) ≤ (gridPt (N * (N + 1)) (m + 1) : ℝ) :=
    max_le (gridPt_mono _ (Nat.le_succ m)) (min_le_left _ _)
  have hin_div : ∀ {K Q : ℕ}, 0 < K → 0 < Q → m < K * Q →
      ∃ k₀ < K, (gridPt K k₀ : ℝ) ≤ (gridPt (K * Q) m : ℝ) ∧
        (gridPt (K * Q) (m + 1) : ℝ) ≤ (gridPt K (k₀ + 1) : ℝ) := by
    intro K Q hK hQ hmKQ
    refine ⟨m / Q, Nat.div_lt_of_lt_mul (by rwa [mul_comm]), ?_, ?_⟩
    · have h1 : (m / Q) * Q ≤ m := Nat.div_mul_le_self m Q
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
      change min 1 (((m / Q : ℕ) : ℝ) / (K : ℝ)) ≤ min 1 ((m : ℝ) / ((K * Q : ℕ) : ℝ))
      apply min_le_min_left
      rw [Nat.cast_mul, div_le_div_iff₀ hKpos (mul_pos hKpos hQpos)]
      have : (((m / Q) * Q : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h1
      rw [Nat.cast_mul] at this
      nlinarith
    · have h1 : m + 1 ≤ (m / Q + 1) * Q := by
        have := Nat.lt_mul_div_succ m hQ; rw [mul_comm] at this; exact this
      have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
      have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
      change min 1 (((m + 1 : ℕ) : ℝ) / ((K * Q : ℕ) : ℝ)) ≤
        min 1 (((m / Q + 1 : ℕ) : ℝ) / (K : ℝ))
      apply min_le_min_left
      rw [Nat.cast_mul, div_le_div_iff₀ (mul_pos hKpos hQpos) hKpos]
      have : ((m + 1 : ℕ) : ℝ) ≤ (((m / Q + 1) * Q : ℕ) : ℝ) := Nat.cast_le.mpr h1
      rw [Nat.cast_mul] at this
      nlinarith
  obtain ⟨k₀, hk₀, hN_lo, hN_hi⟩ := hin_div hN (Nat.succ_pos N) hm
  obtain ⟨k₁, hk₁, hN1_lo, hN1_hi⟩ :=
    hin_div (Nat.succ_pos N) hN (by rwa [mul_comm] at hm)
  have hN1_lo' : (gridPt (N + 1) k₁ : ℝ) ≤ (t₀ : ℝ) := by
    simpa [t₀, mul_comm N (N + 1)] using hN1_lo
  have hN1_hi' : (gridPt (N * (N + 1)) (m + 1) : ℝ) ≤ (gridPt (N + 1) (k₁ + 1) : ℝ) := by
    simpa [mul_comm N (N + 1)] using hN1_hi
  have hsmN : ∀ s₁ s₂ : unitInterval, |(s₁ : ℝ) - (s₂ : ℝ)| ≤ 1 / (N : ℝ) →
      ‖Hq (z, s₁) - Hq (z, s₂)‖ < 1 / 4 := fun s₁ s₂ h =>
    lt_of_le_of_lt (norm_sub_le_modCont Hq hHq_norm N z h) hz
  have hsmN1 : ∀ s₁ s₂ : unitInterval, |(s₁ : ℝ) - (s₂ : ℝ)| ≤ 1 / ((N + 1 : ℕ) : ℝ) →
      ‖Hq (z, s₁) - Hq (z, s₂)‖ < 1 / 4 := fun s₁ s₂ h =>
    lt_of_le_of_lt (norm_sub_le_modCont Hq hHq_norm (N + 1) z h) hz1
  have hstepN : ‖hopfLN gq Hq N z t₁ - hopfLN gq Hq N z t₀‖ < 1 / 2 := by
    simp only [hopfLN, ← sub_mul, norm_mul, hgq_norm z, mul_one]
    exact totalTransport_step_bound Hq hHq_re hHq_norm hN hsmN hk₀
      hN_lo (le_trans ht0_le (le_trans ht1_le hN_hi)) (le_trans hN_lo ht0_le)
        (le_trans ht1_le hN_hi)
  have hstepN1 : ‖hopfLN gq Hq (N + 1) z t₁ - hopfLN gq Hq (N + 1) z t₀‖ < 1 / 2 := by
    simp only [hopfLN, ← sub_mul, norm_mul, hgq_norm z, mul_one]
    exact totalTransport_step_bound Hq hHq_re hHq_norm (Nat.succ_pos N) hsmN1 hk₁
      hN1_lo' (le_trans ht0_le (le_trans ht1_le hN1_hi'))
      (le_trans hN1_lo' ht0_le) (le_trans ht1_le hN1_hi')
  have hα_diff : ‖hopfAlpha gq Hq N z t₁ - hopfAlpha gq Hq N z t₀‖ < 1 := by
    have hcomm_diff : complexToQuat (hopfAlpha gq Hq N z t₁ - hopfAlpha gq Hq N z t₀) =
        star (hopfLN gq Hq N z t₁) * hopfLN gq Hq (N + 1) z t₁ -
          star (hopfLN gq Hq N z t₀) * hopfLN gq Hq (N + 1) z t₀ := by
      have hsub : complexToQuat (hopfAlpha gq Hq N z t₁ - hopfAlpha gq Hq N z t₀) =
          complexToQuat (hopfAlpha gq Hq N z t₁) - complexToQuat (hopfAlpha gq Hq N z t₀) := by
        ext <;> simp <;> simp [complexToQuat]
      rw [hsub, hopfAlpha_comm hgq_norm hHq_re hHq_norm hcomp_q hN hz t₁,
        hopfAlpha_comm hgq_norm hHq_re hHq_norm hcomp_q hN hz t₀]
    have hnorm_eq : ‖hopfAlpha gq Hq N z t₁ - hopfAlpha gq Hq N z t₀‖ =
        ‖star (hopfLN gq Hq N z t₁) * hopfLN gq Hq (N + 1) z t₁ -
          star (hopfLN gq Hq N z t₀) * hopfLN gq Hq (N + 1) z t₀‖ := by
      rw [← hcomm_diff]
      have hsq : ‖hopfAlpha gq Hq N z t₁ - hopfAlpha gq Hq N z t₀‖ ^ 2 =
          ‖complexToQuat (hopfAlpha gq Hq N z t₁ - hopfAlpha gq Hq N z t₀)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, sq, ← Quaternion.normSq_eq_norm_mul_self,
          quat_normSq_eq]
        simp [complexToQuat]; ring
      nlinarith [norm_nonneg (hopfAlpha gq Hq N z t₁ - hopfAlpha gq Hq N z t₀),
        norm_nonneg (complexToQuat (hopfAlpha gq Hq N z t₁ - hopfAlpha gq Hq N z t₀))]
    rw [hnorm_eq]
    have hsplit : star (hopfLN gq Hq N z t₁) * hopfLN gq Hq (N + 1) z t₁ -
        star (hopfLN gq Hq N z t₀) * hopfLN gq Hq (N + 1) z t₀ =
        star (hopfLN gq Hq N z t₁ - hopfLN gq Hq N z t₀) * hopfLN gq Hq (N + 1) z t₁ +
          star (hopfLN gq Hq N z t₀) * (hopfLN gq Hq (N + 1) z t₁ - hopfLN gq Hq (N + 1) z t₀) := by
      rw [star_sub, sub_mul, mul_sub]; abel
    rw [hsplit]
    have hn1 := hopfLN_norm hgq_norm hHq_re hHq_norm (Nat.succ_pos N) hz1 t₁
    have hn0 := hopfLN_norm hgq_norm hHq_re hHq_norm hN hz t₀
    calc ‖star (hopfLN gq Hq N z t₁ - hopfLN gq Hq N z t₀) * hopfLN gq Hq (N + 1) z t₁ +
            star (hopfLN gq Hq N z t₀) * (hopfLN gq Hq (N + 1) z t₁ - hopfLN gq Hq (N + 1) z t₀)‖
        ≤ ‖star (hopfLN gq Hq N z t₁ - hopfLN gq Hq N z t₀) * hopfLN gq Hq (N + 1) z t₁‖ +
            ‖star (hopfLN gq Hq N z t₀) * (hopfLN gq Hq (N + 1) z t₁ - hopfLN gq Hq (N +
              1) z t₀)‖ :=
          norm_add_le _ _
      _ = ‖hopfLN gq Hq N z t₁ - hopfLN gq Hq N z t₀‖ * 1 +
            1 * ‖hopfLN gq Hq (N + 1) z t₁ - hopfLN gq Hq (N + 1) z t₀‖ := by
          rw [norm_mul (star _), norm_mul (star _), Quaternion.norm_star, Quaternion.norm_star,
            hn1, hn0]
      _ < 1 := by linarith
  exact complex_mul_conj_re_pos (hopfAlpha_norm hgq_norm hHq_re hHq_norm hcomp_q hN hz t₀)
    (hopfAlpha_norm hgq_norm hHq_re hHq_norm hcomp_q hN hz t₁) hα_diff

private lemma hopfTheta_exp {Z : Type} {gq : Z → ℍ} {Hq : Z × unitInterval → ℍ}
    (hgq_norm : ∀ z, ‖gq z‖ = 1) (hHq_re : ∀ p, (Hq p).re = 0) (hHq_norm : ∀ p, ‖Hq p‖ = 1)
    (hcomp_q : ∀ z, gq z * quatI * star (gq z) = Hq (z, 0))
    {N : ℕ} (hN : 0 < N) {z : Z} (hz : modCont Hq N z < 1 / 4) (t : unitInterval) :
    Complex.exp (Complex.I * (hopfTheta gq Hq N z t : ℂ)) = hopfAlpha gq Hq N z t := by
  have hM : 0 < N * (N + 1) := Nat.mul_pos hN (Nat.succ_pos N)
  have hα0 : hopfAlpha gq Hq N z 0 = 1 := by
    have hu : star (gq z) * gq z = 1 := by
      rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hgq_norm z,
        mul_one, Quaternion.coe_one]
    show quatToComplex (star (hopfLN gq Hq N z 0) * hopfLN gq Hq (N + 1) z 0) = 1
    rw [hopfLN_zero hHq_re hHq_norm, hopfLN_zero hHq_re hHq_norm, hu]; rfl
  have hind : ∀ k ≤ N * (N + 1),
      Complex.exp (Complex.I *
        ((∑ m ∈ Finset.range k,
            Complex.arg (hopfAlpha gq Hq N z (clampPt (N * (N + 1)) m t) *
              starRingEnd ℂ (hopfAlpha gq Hq N z (gridPt (N * (N + 1)) m)))) : ℝ)) =
      hopfAlpha gq Hq N z ⟨min (gridPt (N * (N + 1)) k : ℝ) (t : ℝ),
        ⟨le_min (gridPt (N * (N + 1)) k).2.1 t.2.1, le_trans (min_le_right _ _) t.2.2⟩⟩ := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (⟨min (gridPt (N * (N + 1)) 0 : ℝ) (t : ℝ),
          ⟨le_min (gridPt (N * (N + 1)) 0).2.1 t.2.1,
           le_trans (min_le_right _ _) t.2.2⟩⟩ : unitInterval) = 0 := by
        apply Subtype.ext; simp [gridPt_zero, min_eq_left t.2.1]
      simp [h0, hα0]
    | succ j ih =>
      rw [Finset.sum_range_succ, Complex.ofReal_add, mul_add, Complex.exp_add,
        ih (Nat.le_of_succ_le hk)]
      have hnorm_prod : ‖hopfAlpha gq Hq N z (clampPt (N * (N + 1)) j t) *
          starRingEnd ℂ (hopfAlpha gq Hq N z (gridPt (N * (N + 1)) j))‖ = 1 := by
        rw [norm_mul, Complex.norm_conj,
          hopfAlpha_norm hgq_norm hHq_re hHq_norm hcomp_q hN hz _,
          hopfAlpha_norm hgq_norm hHq_re hHq_norm hcomp_q hN hz _, mul_one]
      rw [complex_exp_arg_of_norm_one hnorm_prod]
      by_cases ht : (t : ℝ) ≤ (gridPt (N * (N + 1)) j : ℝ)
      · rw [clampPt_of_le _ j ht]
        have hmul1 : hopfAlpha gq Hq N z (gridPt (N * (N + 1)) j) *
            starRingEnd ℂ (hopfAlpha gq Hq N z (gridPt (N * (N + 1)) j)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
            hopfAlpha_norm hgq_norm hHq_re hHq_norm hcomp_q hN hz _]; simp
        rw [hmul1, mul_one]
        congr 1; apply Subtype.ext
        change min (gridPt (N * (N + 1)) j : ℝ) (t : ℝ) =
          min (gridPt (N * (N + 1)) (j + 1) : ℝ) (t : ℝ)
        rw [min_eq_right ht, min_eq_right (le_trans ht (gridPt_mono _ (Nat.le_succ j)))]
      · push Not at ht
        have hm1 : (⟨min (gridPt (N * (N + 1)) j : ℝ) (t : ℝ),
            ⟨le_min (gridPt (N * (N + 1)) j).2.1 t.2.1,
             le_trans (min_le_right _ _) t.2.2⟩⟩ : unitInterval) = gridPt (N * (N + 1)) j := by
          apply Subtype.ext; exact min_eq_left (le_of_lt ht)
        have hm2 : clampPt (N * (N + 1)) j t = ⟨min (gridPt (N * (N + 1)) (j + 1) : ℝ) (t : ℝ),
            ⟨le_min (gridPt (N * (N + 1)) (j + 1)).2.1 t.2.1,
             le_trans (min_le_right _ _) t.2.2⟩⟩ := by
          apply Subtype.ext
          change max (gridPt (N * (N + 1)) j : ℝ)
            (min (gridPt (N * (N + 1)) (j + 1) : ℝ) (t : ℝ)) =
            min (gridPt (N * (N + 1)) (j + 1) : ℝ) (t : ℝ)
          exact max_eq_right (le_min (gridPt_mono _ (Nat.le_succ j)) (le_of_lt ht))
        rw [hm1, mul_comm (hopfAlpha gq Hq N z (clampPt (N * (N + 1)) j t)), ← mul_assoc]
        have hmul1 : hopfAlpha gq Hq N z (gridPt (N * (N + 1)) j) *
            starRingEnd ℂ (hopfAlpha gq Hq N z (gridPt (N * (N + 1)) j)) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
            hopfAlpha_norm hgq_norm hHq_re hHq_norm hcomp_q hN hz _]; simp
        rw [hmul1, one_mul, hm2]
  have h := hind (N * (N + 1)) le_rfl
  have ht : (⟨min (gridPt (N * (N + 1)) (N * (N + 1)) : ℝ) (t : ℝ),
      ⟨le_min (gridPt (N * (N + 1)) (N * (N + 1))).2.1 t.2.1,
       le_trans (min_le_right _ _) t.2.2⟩⟩ : unitInterval) = t := by
    apply Subtype.ext; rw [gridPt_self hM]; exact min_eq_right t.2.2
  simpa [hopfTheta, ht] using h

private lemma hopfTheta_zero {Z : Type} {gq : Z → ℍ} {Hq : Z × unitInterval → ℍ}
    (hgq_norm : ∀ z, ‖gq z‖ = 1) (hHq_re : ∀ p, (Hq p).re = 0) (hHq_norm : ∀ p, ‖Hq p‖ = 1)
    (hcomp_q : ∀ z, gq z * quatI * star (gq z) = Hq (z, 0))
    {N : ℕ} (hN : 0 < N) {z : Z} (hz : modCont Hq N z < 1 / 4) :
    hopfTheta gq Hq N z 0 = 0 := by
  simp only [hopfTheta]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [clampPt_zero]
  have hmul1 : hopfAlpha gq Hq N z (gridPt (N * (N + 1)) m) *
      starRingEnd ℂ (hopfAlpha gq Hq N z (gridPt (N * (N + 1)) m)) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hopfAlpha_norm hgq_norm hHq_re hHq_norm hcomp_q hN hz _]; simp
  rw [hmul1, Complex.arg_one]

private lemma continuousOn_arg_step {Z : Type} [TopologicalSpace Z]
    (α : Z × unitInterval → ℂ) (S : Set Z) (M m : ℕ)
    (hα : ContinuousOn α (S ×ˢ Set.univ))
    (hre : ∀ p ∈ S ×ˢ (Set.univ : Set unitInterval),
      0 < (α (p.1, clampPt M m p.2) * starRingEnd ℂ (α (p.1, gridPt M m))).re) :
    ContinuousOn (fun p : Z × unitInterval =>
      Complex.arg (α (p.1, clampPt M m p.2) * starRingEnd ℂ (α (p.1, gridPt M m))))
      (S ×ˢ Set.univ) := by
  have h1 : ContinuousOn (fun p : Z × unitInterval => α (p.1, clampPt M m p.2)) (S ×ˢ Set.univ) :=
    hα.comp (continuous_fst.prodMk ((continuous_clampPt M m).comp continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, trivial⟩)
  have h2 : ContinuousOn (fun p : Z × unitInterval => starRingEnd ℂ (α (p.1,
    gridPt M m))) (S ×ˢ Set.univ) :=
    Complex.continuous_conj.comp_continuousOn
      (hα.comp (continuous_fst.prodMk continuous_const).continuousOn (fun p hp => ⟨hp.1, trivial⟩))
  intro p hp
  exact ContinuousAt.comp_continuousWithinAt
    (g := Complex.arg)
    (f := fun q : Z × unitInterval => α (q.1, clampPt M m q.2) *
      starRingEnd ℂ (α (q.1, gridPt M m)))
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr (Or.inl (hre p hp))))
    ((h1.mul h2) p hp)

private lemma continuous_hopfBump_mul_theta {Z : Type} [TopologicalSpace Z]
    {gq : Z → ℍ} {Hq : Z × unitInterval → ℍ}
    (hgq_cont : Continuous gq) (hHq_cont : Continuous Hq)
    (hgq_norm : ∀ z, ‖gq z‖ = 1) (hHq_re : ∀ p, (Hq p).re = 0) (hHq_norm : ∀ p, ‖Hq p‖ = 1)
    (hcomp_q : ∀ z, gq z * quatI * star (gq z) = Hq (z, 0)) {N : ℕ} (hN : 0 < N) :
    Continuous (fun p : Z × unitInterval => hopfBump (modCont Hq N p.1) *
      hopfTheta gq Hq N p.1 p.2) := by
  have hθ_contOn : ContinuousOn (fun p : Z × unitInterval => hopfTheta gq Hq N p.1 p.2)
      ({z : Z | modCont Hq N z < 1 / 4} ×ˢ Set.univ) := by
    have hα_contOn : ContinuousOn (fun p : Z × unitInterval => hopfAlpha gq Hq N p.1 p.2)
        ({z : Z | modCont Hq N z < 1 / 4} ×ˢ Set.univ) := by
      have hsub : {z : Z | modCont Hq N z < 1 / 4} ×ˢ (Set.univ : Set unitInterval) ⊆
          {z : Z | modCont Hq (N + 1) z < 1 / 4} ×ˢ Set.univ := fun p hp =>
        ⟨lt_of_le_of_lt (modCont_antitone Hq hHq_norm hN (Nat.le_succ N) p.1) hp.1, trivial⟩
      exact continuous_quatToComplex.comp_continuousOn
        ((continuous_star.comp_continuousOn
          (hopfLN_contOn hgq_cont hHq_cont hHq_re hHq_norm hN)).mul
          ((hopfLN_contOn hgq_cont hHq_cont hHq_re hHq_norm (Nat.succ_pos N)).mono hsub))
    refine continuousOn_finsetSum _ fun m hm => ?_
    exact continuousOn_arg_step (fun p => hopfAlpha gq Hq N p.1 p.2)
      {z : Z | modCont Hq N z < 1 / 4} (N * (N + 1)) m hα_contOn
      (fun p hp => hopfAlpha_step_re_pos hgq_norm hHq_re hHq_norm hcomp_q hN hp.1
        (Finset.mem_range.mp hm) p.2)
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : modCont Hq N p.1 < 1 / 4
  · have hopen : IsOpen ({z : Z | modCont Hq N z < 1 / 4} ×ˢ (Set.univ : Set unitInterval)) :=
      (isOpen_lt (continuous_modCont hHq_cont N) continuous_const).prod isOpen_univ
    have hθ_at : ContinuousAt (fun q : Z × unitInterval => hopfTheta gq Hq N q.1 q.2) p :=
      hθ_contOn.continuousAt (hopen.mem_nhds ⟨hp, trivial⟩)
    exact ((continuous_hopfBump.comp
      (continuous_modCont hHq_cont N)).comp continuous_fst).continuousAt.mul hθ_at
  · push Not at hp
    have hopen : IsOpen ({z : Z | 3 / 16 < modCont Hq N z} ×ˢ (Set.univ : Set unitInterval)) :=
      (isOpen_lt continuous_const (continuous_modCont hHq_cont N)).prod isOpen_univ
    have hmem : p ∈ {z : Z | 3 / 16 < modCont Hq N z} ×ˢ (Set.univ : Set unitInterval) :=
      ⟨show 3 / 16 < modCont Hq N p.1 by linarith, trivial⟩
    have hev : (fun q : Z × unitInterval => hopfBump (modCont Hq N q.1) *
      hopfTheta gq Hq N q.1 q.2) =ᶠ[nhds p]
        fun _ => 0 :=
      Filter.mem_of_superset (hopen.mem_nhds hmem) fun q hq => by
        simp [hopfBump_zero (le_of_lt hq.1)]
    exact continuousAt_const.congr hev.symm

private lemma hopfLiftWith_step {Z : Type} {gq : Z → ℍ} {Hq : Z × unitInterval → ℍ}
    (hgq_norm : ∀ z, ‖gq z‖ = 1) (hHq_re : ∀ p, (Hq p).re = 0) (hHq_norm : ∀ p, ‖Hq p‖ = 1)
    (hcomp_q : ∀ z, gq z * quatI * star (gq z) = Hq (z, 0))
    {M : ℕ} (hM : 0 < M) {z : Z} (hz : modCont Hq M z < 1 / 8) (t : unitInterval) :
    hopfLiftWith gq Hq (M + 1) z t = hopfLiftWith gq Hq M z t := by
  have hz4 : modCont Hq M z < 1 / 4 := by linarith
  have hψM : hopfBump (modCont Hq M z) = 1 := hopfBump_one (le_of_lt hz)
  have hIco : Finset.Ico 1 (M + 1) = insert M (Finset.Ico 1 M) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnotmem : M ∉ Finset.Ico 1 M := by simp
  have hsum : ∑ N ∈ Finset.Ico 1 (M + 1), hopfBump (modCont Hq N z) * hopfTheta gq Hq N z t =
      hopfTheta gq Hq M z t +
        ∑ N ∈ Finset.Ico 1 M, hopfBump (modCont Hq N z) * hopfTheta gq Hq N z t := by
    rw [hIco, Finset.sum_insert hnotmem, hψM, one_mul]
  have hLN_rel : hopfLN gq Hq (M + 1) z t =
    hopfLN gq Hq M z t * complexToQuat (hopfAlpha gq Hq M z t) := by
    rw [hopfAlpha_comm hgq_norm hHq_re hHq_norm hcomp_q hM hz4 t, ← mul_assoc]
    have hu : hopfLN gq Hq M z t * star (hopfLN gq Hq M z t) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self,
        hopfLN_norm hgq_norm hHq_re hHq_norm hM hz4 t, mul_one, Quaternion.coe_one]
    rw [hu, one_mul]
  simp only [hopfLiftWith, hsum, Complex.ofReal_add, mul_add, neg_add, Complex.exp_add,
    complexToQuat_mul, hLN_rel]
  rw [mul_assoc (hopfLN gq Hq M z t), ← mul_assoc (complexToQuat (hopfAlpha gq Hq M z t)),
    ← complexToQuat_mul, ← hopfTheta_exp hgq_norm hHq_re hHq_norm hcomp_q hM hz4 t,
    ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, complexToQuat_one, one_mul]

/-- Explicit continuous Homotopy Lifting Property of the Hopf fibration `hopfMap : Sphere 3 →
Sphere 2`. -/
lemma isHurewiczFibration_hopfMap : IsHurewiczFibration hopfMap := by
  intro Z _ g H hcomp
  let gq : Z → ℍ := fun z => euc4ToQuat (g z).1
  let Hq : Z × unitInterval → ℍ := fun p => euc3ToQuat (H p).1
  have hgq_cont : Continuous gq :=
    continuous_euc4ToQuat.comp (continuous_subtype_val.comp g.continuous)
  have hHq_cont : Continuous Hq :=
    continuous_euc3ToQuat.comp (continuous_subtype_val.comp H.continuous)
  have hgq_norm : ∀ z, ‖gq z‖ = 1 := fun z => by rw [norm_euc4ToQuat, sphere_norm (g z)]
  have hHq_re : ∀ p, (Hq p).re = 0 := fun _ => rfl
  have hHq_norm : ∀ p, ‖Hq p‖ = 1 := fun p => by rw [norm_euc3ToQuat, sphere_norm (H p)]
  have hcomp_q : ∀ z, gq z * quatI * star (gq z) = Hq (z, 0) := by
    intro z
    have hre := hopfQuat_re_zero (gq z)
    have hval : quatToEuc3 (gq z * quatI * star (gq z)) = (H (z, 0)).1 := by
      simpa [hopfMap, gq] using congrArg Subtype.val (hcomp z)
    ext <;> simp only [Hq, euc3ToQuat, ← hval, quatToEuc3, hre] <;> rfl
  have hlift_indep : ∀ M₁ M₂, 0 < M₁ → M₁ ≤ M₂ → ∀ z, modCont Hq M₁ z < 1 / 8 → ∀ t,
      hopfLiftWith gq Hq M₂ z t = hopfLiftWith gq Hq M₁ z t := by
    intro M₁ M₂ hM₁ hle z hz t
    induction hle with
    | refl => rfl
    | step hstep ih =>
      have hM : 0 < _ := lt_of_lt_of_le hM₁ hstep
      have hz' : modCont Hq _ z < 1 / 8 :=
        lt_of_le_of_lt (modCont_antitone Hq hHq_norm hM₁ hstep z) hz
      rw [hopfLiftWith_step hgq_norm hHq_re hHq_norm hcomp_q hM hz' t, ih]
  have hexM : ∀ z : Z, ∃ M : ℕ, 0 < M ∧ modCont Hq M z < 1 / 8 :=
    fun z => exists_modCont_lt hHq_cont z (by norm_num)
  let chooseM : Z → ℕ := fun z => Classical.choose (hexM z)
  have hchooseM : ∀ z : Z, 0 < chooseM z ∧ modCont Hq (chooseM z) z < 1 / 8 :=
    fun z => Classical.choose_spec (hexM z)
  let Lglobal : Z × unitInterval → ℍ := fun p => hopfLiftWith gq Hq (chooseM p.1) p.1 p.2
  have hLglobal_eq : ∀ {M : ℕ}, 0 < M → ∀ {z : Z}, modCont Hq M z < 1 / 8 → ∀ t,
      Lglobal (z, t) = hopfLiftWith gq Hq M z t := by
    intro M hM z hz t
    rcases le_total M (chooseM z) with hle | hle
    · exact hlift_indep M (chooseM z) hM hle z hz t
    · exact (hlift_indep (chooseM z) M (hchooseM z).1 hle z (hchooseM z).2 t).symm
  have hLglobal_cont : Continuous Lglobal := by
    rw [continuous_iff_continuousAt]
    intro p
    set M := chooseM p.1
    have hM := (hchooseM p.1).1
    have hpM := (hchooseM p.1).2
    have hopen : IsOpen ({z : Z | modCont Hq M z < 1 / 8} ×ˢ (Set.univ : Set unitInterval)) :=
      (isOpen_lt (continuous_modCont hHq_cont M) continuous_const).prod isOpen_univ
    have hev : Lglobal =ᶠ[nhds p] fun q => hopfLiftWith gq Hq M q.1 q.2 :=
      Filter.mem_of_superset (hopen.mem_nhds ⟨hpM, trivial⟩) fun q hq => hLglobal_eq hM hq.1 q.2
    have hcontM : ContinuousAt (fun q : Z × unitInterval => hopfLiftWith gq Hq M q.1 q.2) p := by
      have hopen4 : IsOpen ({z : Z | modCont Hq M z < 1 / 4} ×ˢ (Set.univ : Set unitInterval)) :=
        (isOpen_lt (continuous_modCont hHq_cont M) continuous_const).prod isOpen_univ
      have hpM' : modCont Hq M p.1 < 1 / 8 := hpM
      have hLN_at : ContinuousAt (fun q : Z × unitInterval => hopfLN gq Hq M q.1 q.2) p :=
        (hopfLN_contOn hgq_cont hHq_cont hHq_re hHq_norm hM).continuousAt
          (hopen4.mem_nhds ⟨show modCont Hq M p.1 < 1 / 4 by linarith [hpM'], trivial⟩)
      have hsum_cont : Continuous (fun q : Z × unitInterval =>
          ∑ N ∈ Finset.Ico 1 M, hopfBump (modCont Hq N q.1) * hopfTheta gq Hq N q.1 q.2) :=
        continuous_finsetSum _ fun N hN =>
          continuous_hopfBump_mul_theta hgq_cont hHq_cont hgq_norm hHq_re hHq_norm hcomp_q
            (Finset.mem_Ico.mp hN).1
      have hexp_cont : Continuous (fun q : Z × unitInterval =>
          complexToQuat (Complex.exp (-(Complex.I *
            ((∑ N ∈ Finset.Ico 1 M, hopfBump (modCont Hq N q.1) *
              hopfTheta gq Hq N q.1 q.2 : ℝ) : ℂ))))) :=
        continuous_complexToQuat.comp (Complex.continuous_exp.comp
          (continuous_neg.comp (continuous_const.mul (Complex.continuous_ofReal.comp hsum_cont))))
      exact hLN_at.mul hexp_cont.continuousAt
    exact hcontM.congr hev.symm
  have hLglobal_norm : ∀ p : Z × unitInterval, ‖Lglobal p‖ = 1 := by
    intro p
    set M := chooseM p.1
    have hM := (hchooseM p.1).1
    have hz4 : modCont Hq M p.1 < 1 / 4 := by linarith [(hchooseM p.1).2]
    change ‖hopfLN gq Hq M p.1 p.2 * complexToQuat (Complex.exp _)‖ = 1
    rw [norm_mul, hopfLN_norm hgq_norm hHq_re hHq_norm hM hz4 p.2, one_mul]
    set θ := ∑ N ∈ Finset.Ico 1 M, hopfBump (modCont Hq N p.1) * hopfTheta gq Hq N p.1 p.2
    have hcn : ‖Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 1 := by
      have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; exact Complex.norm_exp_ofReal_mul_I (-θ)
    have hsq : ‖complexToQuat (Complex.exp (-(Complex.I * (θ : ℂ))))‖ ^ 2 = 1 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, quat_normSq_eq]
      have := Complex.sq_norm (Complex.exp (-(Complex.I * (θ : ℂ))))
      rw [hcn, Complex.normSq_apply] at this
      simp [complexToQuat]; linarith
    nlinarith [norm_nonneg (complexToQuat (Complex.exp (-(Complex.I * (θ : ℂ)))))]
  have hLglobal_zero : ∀ z : Z, Lglobal (z, 0) = gq z := by
    intro z
    set M := chooseM z
    have hsum0 : ∑ N ∈ Finset.Ico 1 M, hopfBump (modCont Hq N z) * hopfTheta gq Hq N z 0 = 0 := by
      refine Finset.sum_eq_zero fun N hN => ?_
      have hNpos : 0 < N := (Finset.mem_Ico.mp hN).1
      by_cases hzN : modCont Hq N z < 1 / 4
      · rw [hopfTheta_zero hgq_norm hHq_re hHq_norm hcomp_q hNpos hzN, mul_zero]
      · push Not at hzN
        rw [hopfBump_zero (by linarith), zero_mul]
    change hopfLiftWith gq Hq M z 0 = gq z
    simp [hopfLiftWith, hopfLN_zero hHq_re hHq_norm, hsum0, complexToQuat_one]
  have hLglobal_hopf : ∀ p : Z × unitInterval, Lglobal p * quatI * star (Lglobal p) = Hq p := by
    intro p
    set M := chooseM p.1
    have hM := (hchooseM p.1).1
    have hz4 : modCont Hq M p.1 < 1 / 4 := by linarith [(hchooseM p.1).2]
    set θ := ∑ N ∈ Finset.Ico 1 M, hopfBump (modCont Hq N p.1) * hopfTheta gq Hq N p.1 p.2
    set w := Complex.exp (-(Complex.I * (θ : ℂ)))
    have hcn : ‖w‖ = 1 := by
      have : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [show w = Complex.exp _ from rfl, this]; exact Complex.norm_exp_ofReal_mul_I (-θ)
    have hw_comm : complexToQuat w * quatI * star (complexToQuat w) = quatI := by
      have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
        have := Complex.sq_norm w; rw [hcn, Complex.normSq_apply] at this; linarith
      ext <;> simp only [q_mul_re, q_mul_imI, q_mul_imJ, q_mul_imK, q_star_re, q_star_imI,
        q_star_imJ, q_star_imK] <;> simp only [complexToQuat, quatI] <;> nlinarith [hsq]
    change (hopfLN gq Hq M p.1 p.2 * complexToQuat w) * quatI *
      star (hopfLN gq Hq M p.1 p.2 * complexToQuat w) = Hq p
    rw [star_mul]
    calc (hopfLN gq Hq M p.1 p.2 * complexToQuat w) * quatI *
            (star (complexToQuat w) * star (hopfLN gq Hq M p.1 p.2))
        = hopfLN gq Hq M p.1 p.2 * (complexToQuat w * quatI * star (complexToQuat w)) *
            star (hopfLN gq Hq M p.1 p.2) := by
          simp [mul_assoc]
      _ = hopfLN gq Hq M p.1 p.2 * quatI * star (hopfLN gq Hq M p.1 p.2) := by rw [hw_comm]
      _ = Hq p := hopfLN_hopf hHq_re hHq_norm hcomp_q hM hz4 p.2
  have hLglobal_mem : ∀ p : Z × unitInterval,
    quatToEuc4 (Lglobal p) ∈ Metric.sphere (0 : Euc 4) 1 :=
    fun p => by rw [Metric.mem_sphere, dist_zero_right, norm_quatToEuc4, hLglobal_norm p]
  refine ⟨⟨fun p => ⟨quatToEuc4 (Lglobal p), hLglobal_mem p⟩,
    Continuous.subtype_mk (continuous_quatToEuc4.comp hLglobal_cont) hLglobal_mem⟩, ?_, ?_⟩
  · intro z
    apply Subtype.ext
    change quatToEuc4 (Lglobal (z, 0)) = (g z).1
    rw [hLglobal_zero z]
    ext i; fin_cases i <;> rfl
  · intro z t
    apply Subtype.ext
    have hqeq : euc4ToQuat (quatToEuc4 (Lglobal (z, t))) = Lglobal (z, t) := by
      ext <;> rfl
    change quatToEuc3 (euc4ToQuat (quatToEuc4 (Lglobal (z, t))) * quatI *
      star (euc4ToQuat (quatToEuc4 (Lglobal (z, t))))) = (H (z, t)).1
    rw [hqeq, hLglobal_hopf (z, t)]
    ext i; fin_cases i <;> rfl

private lemma hopfMap_val (x : Sphere 3) :
    (hopfMap x).1 = quatToEuc3 (euc4ToQuat x.1 * quatI * star (euc4ToQuat x.1)) := rfl

/-- The fiber `hopfMap ⁻¹' {northPole 2}` is homeomorphic to `Sphere 1`. -/
noncomputable def hopfFiberHomeoSphere1 :
    ↥(hopfMap ⁻¹' {northPole 2}) ≃ₜ Sphere 1 :=
  let toFun : ↥(hopfMap ⁻¹' {northPole 2}) → Sphere 1 := fun x =>
    ⟨(WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x.1.1 0, x.1.1 1], by
      rw [mem_sphere_iff_sum_sq, Fin.sum_univ_two]
      have hsum := (mem_sphere_iff_sum_sq x.1.1).mp x.1.2
      rw [Fin.sum_univ_four] at hsum
      have h0 : (hopfMap x.1).1 0 = 1 := by
        rw [x.2]; simp [northPole]
      rw [hopfMap_val] at h0
      change (euc4ToQuat x.1.1 * quatI * star (euc4ToQuat x.1.1)).imI = 1 at h0
      simp only [q_mul_imI, q_mul_re, q_mul_imJ, q_mul_imK,
        q_star_re, q_star_imI, q_star_imJ, q_star_imK] at h0
      simp only [euc4ToQuat, quatI] at h0
      change (x.1.1 0) ^ 2 + (x.1.1 1) ^ 2 = 1
      nlinarith [sq_nonneg (x.1.1 2), sq_nonneg (x.1.1 3)]⟩
  let invFun : Sphere 1 → ↥(hopfMap ⁻¹' {northPole 2}) := fun u =>
    ⟨⟨(WithLp.equiv 2 (Fin 4 → ℝ)).symm ![u.1 0, u.1 1, 0, 0], by
      rw [mem_sphere_iff_sum_sq, Fin.sum_univ_four]
      have hu := (mem_sphere_iff_sum_sq u.1).mp u.2
      rw [Fin.sum_univ_two] at hu
      simpa using hu⟩, by
      apply Subtype.ext
      rw [hopfMap_val]
      have hu := (mem_sphere_iff_sum_sq u.1).mp u.2
      rw [Fin.sum_univ_two] at hu
      ext i; fin_cases i
      · change (euc4ToQuat ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![u.1 0, u.1 1, 0, 0]) * quatI *
          star (euc4ToQuat ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![u.1 0, u.1 1, 0, 0]))).imI =
          (northPole 2).1 0
        simp only [q_mul_imI, q_mul_re, q_mul_imJ, q_mul_imK,
          q_star_re, q_star_imI, q_star_imJ, q_star_imK]
        simp only [euc4ToQuat, quatI, northPole, PiLp.single_apply, ↓reduceIte,
          WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [hu]
      · change (euc4ToQuat ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![u.1 0, u.1 1, 0, 0]) * quatI *
          star (euc4ToQuat ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![u.1 0, u.1 1, 0, 0]))).imJ =
          (northPole 2).1 1
        simp only [q_mul_imI, q_mul_re, q_mul_imJ, q_mul_imK,
          q_star_re, q_star_imI, q_star_imJ, q_star_imK]
        simp [euc4ToQuat, quatI, northPole]
      · change (euc4ToQuat ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![u.1 0, u.1 1, 0, 0]) * quatI *
          star (euc4ToQuat ((WithLp.equiv 2 (Fin 4 → ℝ)).symm ![u.1 0, u.1 1, 0, 0]))).imK =
          (northPole 2).1 2
        simp only [q_mul_imI, q_mul_re, q_mul_imJ, q_mul_imK,
          q_star_re, q_star_imI, q_star_imJ, q_star_imK]
        simp [euc4ToQuat, quatI, northPole]⟩
  { toFun := toFun
    invFun := invFun
    left_inv := fun x => by
      apply Subtype.ext; apply Subtype.ext
      have hsum := (mem_sphere_iff_sum_sq x.1.1).mp x.1.2
      rw [Fin.sum_univ_four] at hsum
      have h0 : (hopfMap x.1).1 0 = 1 := by
        rw [x.2]; simp [northPole]
      rw [hopfMap_val] at h0
      change (euc4ToQuat x.1.1 * quatI * star (euc4ToQuat x.1.1)).imI = 1 at h0
      simp only [q_mul_imI, q_mul_re, q_mul_imJ, q_mul_imK,
        q_star_re, q_star_imI, q_star_imJ, q_star_imK] at h0
      simp only [euc4ToQuat, quatI] at h0
      have hx2 : x.1.1 2 = 0 := by nlinarith [sq_nonneg (x.1.1 2), sq_nonneg (x.1.1 3)]
      have hx3 : x.1.1 3 = 0 := by nlinarith [sq_nonneg (x.1.1 2), sq_nonneg (x.1.1 3)]
      ext i; fin_cases i <;> simp [toFun, invFun, hx2, hx3]
    right_inv := fun u => by
      apply Subtype.ext; ext i; fin_cases i <;> rfl
    continuous_toFun :=
      Continuous.subtype_mk
        (show Continuous (fun x : ↥(hopfMap ⁻¹' {northPole 2}) => (toFun x).1) from
          (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
            (continuous_pi fun i => by
              fin_cases i
              · exact (EuclideanSpace.proj 0).continuous.comp
                  (continuous_subtype_val.comp continuous_subtype_val)
              · exact (EuclideanSpace.proj 1).continuous.comp
                  (continuous_subtype_val.comp continuous_subtype_val)))
        (fun x => (toFun x).2)
    continuous_invFun :=
      Continuous.subtype_mk
        (Continuous.subtype_mk
          (show Continuous (fun u : Sphere 1 => (invFun u).1.1) from
            (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
              (continuous_pi fun i => by
                fin_cases i
                · exact (EuclideanSpace.proj 0).continuous.comp continuous_subtype_val
                · exact (EuclideanSpace.proj 1).continuous.comp continuous_subtype_val
                · exact continuous_const
                · exact continuous_const))
          (fun u => (invFun u).1.2))
        (fun u => (invFun u).2) }

/-- The homotopy fiber `Pullback (pathEndEval (Sphere 2) (northPole 2)) hopfMap` is
homotopy equivalent to `Sphere 1`. -/
lemma nonempty_pullback_hopf_homotopyEquiv_sphere1 :
    Nonempty (ContinuousMap.HomotopyEquiv
      (Pullback (pathEndEval (Sphere 2) (northPole 2)) hopfMap) (Sphere 1)) := by
  let b₀ := northPole 2
  let W := Pullback (pathEndEval (Sphere 2) b₀) hopfMap
  let F := ↥(hopfMap ⁻¹' {b₀})
  let g : C(W, Sphere 3) := ⟨fun w => w.1.1, continuous_fst.comp continuous_subtype_val⟩
  let revI : unitInterval → unitInterval :=
    fun t => ⟨1 - (t : ℝ), ⟨by linarith [t.2.2], by linarith [t.2.1]⟩⟩
  have hrevI : Continuous revI :=
    Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  let H : C(W × unitInterval, Sphere 2) :=
    ⟨fun p => p.1.1.2.1 (revI p.2),
      continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_fst))).prodMk
          (hrevI.comp continuous_snd))⟩
  have hcomp : ∀ w : W, hopfMap (g w) = H (w, 0) := fun w => by
    have hr0 : revI 0 = 1 := Subtype.ext (by simp [revI])
    change hopfMap w.1.1 = w.1.2.1 (revI 0)
    rw [hr0]; exact w.2
  obtain ⟨Htilde, hH0, hHlift⟩ := isHurewiczFibration_hopfMap W g H hcomp
  let iota : C(F, W) :=
    ⟨fun x => ⟨(x.1, ⟨ContinuousMap.const _ b₀, rfl⟩), x.2⟩,
      Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _⟩
  have hretr_mem : ∀ w : W, Htilde (w, 1) ∈ hopfMap ⁻¹' {b₀} := fun w => by
    have := hHlift w 1
    have hr1 : revI 1 = 0 := Subtype.ext (by simp [revI])
    change hopfMap (Htilde (w, 1)) = b₀
    rw [this]; change w.1.2.1 (revI 1) = b₀; rw [hr1]; exact w.1.2.2
  let retr : C(W, F) :=
    ⟨fun w => ⟨Htilde (w, 1), hretr_mem w⟩,
      Continuous.subtype_mk (Htilde.continuous.comp
        (continuous_id.prodMk continuous_const)) hretr_mem⟩
  let mulI : unitInterval × unitInterval → unitInterval := fun p =>
    ⟨(1 - (p.1 : ℝ)) * (p.2 : ℝ),
      ⟨mul_nonneg (by linarith [p.1.2.2]) p.2.2.1,
       by nlinarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]⟩⟩
  have hmulI : Continuous mulI :=
    Continuous.subtype_mk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)) _
  let pathShrinkRaw : C(unitInterval × W, C(unitInterval, Sphere 2)) :=
    ContinuousMap.curry ⟨fun q => q.1.2.1.2.1 (mulI (q.1.1, q.2)),
      continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).prodMk
          (hmulI.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))⟩
  have hps0 : ∀ q : unitInterval × W, pathShrinkRaw q 0 = b₀ := fun q => by
    change q.2.1.2.1 (mulI (q.1, 0)) = b₀
    have : mulI (q.1, 0) = 0 := Subtype.ext (by simp [mulI])
    rw [this]; exact q.2.1.2.2
  have hL_eq : ∀ q : unitInterval × W,
      hopfMap (Htilde (q.2, q.1)) = pathEndEval (Sphere 2) b₀ ⟨pathShrinkRaw q, hps0 q⟩ := by
    intro q
    rw [hHlift q.2 q.1]
    change q.2.1.2.1 (revI q.1) = q.2.1.2.1 (mulI (q.1, 1))
    congr 1; apply Subtype.ext; simp [revI, mulI]
  let hWF : ContinuousMap.HomotopyEquiv W F := {
    toFun := retr
    invFun := iota
    left_inv := ⟨ContinuousMap.Homotopy.symm {
      toFun := fun q => ⟨(Htilde (q.2, q.1), ⟨pathShrinkRaw q, hps0 q⟩), hL_eq q⟩
      continuous_toFun := Continuous.subtype_mk
        ((Htilde.continuous.comp (continuous_snd.prodMk continuous_fst)).prodMk
          (Continuous.subtype_mk pathShrinkRaw.continuous _)) _
      map_zero_left := fun w => by
        apply Subtype.ext; apply Prod.ext
        · exact hH0 w
        · apply Subtype.ext; apply ContinuousMap.ext; intro s
          change w.1.2.1 (mulI (0, s)) = w.1.2.1 s
          have : mulI (0, s) = s := Subtype.ext (by simp [mulI])
          rw [this]
      map_one_left := fun w => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Subtype.ext; apply ContinuousMap.ext; intro s
          change w.1.2.1 (mulI (1, s)) = b₀
          have : mulI (1, s) = 0 := Subtype.ext (by simp [mulI])
          rw [this]; exact w.1.2.2
    }⟩
    right_inv := ⟨ContinuousMap.Homotopy.symm {
      toFun := fun q => ⟨Htilde (iota q.2, q.1), by
        have := hHlift (iota q.2) q.1
        change hopfMap (Htilde (iota q.2, q.1)) = b₀
        rw [this]; rfl⟩
      continuous_toFun := Continuous.subtype_mk
        (Htilde.continuous.comp ((iota.continuous.comp continuous_snd).prodMk continuous_fst))
        (fun q => by
          have := hHlift (iota q.2) q.1
          change hopfMap (Htilde (iota q.2, q.1)) = b₀
          rw [this]; rfl)
      map_zero_left := fun x => Subtype.ext (hH0 (iota x))
      map_one_left := fun _ => rfl
    }⟩
  }
  exact ⟨hWF.trans hopfFiberHomeoSphere1.toHomotopyEquiv⟩


/-! ### Section 1: `δ² = 0`, Functoriality, Cup Product Leibniz Rule -/

private lemma succAbove_comp_le {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) (r : Fin (n + 1)) :
    j.succ.succAbove (i.succAbove r) = i.castSucc.succAbove (j.succAbove r) := by
  apply Fin.ext
  have hij : (i : ℕ) ≤ (j : ℕ) := h
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp_all <;> omega

lemma faceMap_comp_le {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) :
    (faceMap (n + 1) j.succ).comp (faceMap n i) =
      (faceMap (n + 1) i.castSucc).comp (faceMap n j) := by
  apply ContinuousMap.ext; intro s
  have h1 := stdSimplex.map_comp_apply i.succAbove j.succ.succAbove s
  have h2 := stdSimplex.map_comp_apply j.succAbove i.castSucc.succAbove s
  have hfn : j.succ.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ j.succAbove :=
    funext (succAbove_comp_le h)
  change stdSimplex.map j.succ.succAbove (stdSimplex.map i.succAbove s) =
    stdSimplex.map i.castSucc.succAbove (stdSimplex.map j.succAbove s)
  rw [h1, h2, hfn]

lemma coboundary_coboundary (X : Type*) [TopologicalSpace X] (k : Type*) [CommRing k]
    (n : ℕ) (α : SingSimplex X n → k) :
    coboundary X k (n + 1) (coboundary X k n α) = 0 := by
  ext σ
  rw [coboundary_apply]
  simp only [Pi.zero_apply]
  have h1 : ∀ a : Fin (n + 3),
      (-1 : k) ^ (a : ℕ) * coboundary X k n α (σ.comp (faceMap (n + 1) a)) =
        ∑ b : Fin (n + 2),
          (-1 : k) ^ ((a : ℕ) + (b : ℕ)) *
            α (σ.comp ((faceMap (n + 1) a).comp (faceMap n b))) := by
    intro a
    rw [coboundary_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc, ← pow_add]; rfl
  simp_rw [h1]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let P : Fin (n + 3) × Fin (n + 2) → Prop := fun p => p.1 ≤ p.2.castSucc
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  have hbij : ∑ p ∈ Finset.univ.filter (fun p => ¬ P p),
      (-1 : k) ^ ((p.1 : ℕ) + (p.2 : ℕ)) *
        α (σ.comp ((faceMap (n + 1) p.1).comp (faceMap n p.2))) =
      -(∑ p ∈ Finset.univ.filter P,
        (-1 : k) ^ ((p.1 : ℕ) + (p.2 : ℕ)) *
          α (σ.comp ((faceMap (n + 1) p.1).comp (faceMap n p.2)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp => (p.2.castSucc, p.1.pred (by
        have hnp : ¬ p.1 ≤ p.2.castSucc := (Finset.mem_filter.mp hp).2
        intro h0; apply hnp; rw [h0]; exact Fin.zero_le _)))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hnp : ¬ p.1 ≤ p.2.castSucc := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hne : p.1 ≠ 0 := fun h0 => hnp (by rw [h0]; exact Fin.zero_le _)
      change (p.2.castSucc : Fin (n + 3)) ≤ (p.1.pred hne).castSucc
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_pred]
      simp only [Fin.le_def, Fin.val_castSucc] at hnp
      omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h2 : p₁.2 = p₂.2 := Fin.castSucc_injective _ (congrArg Prod.fst heq)
      have h1 : p₁.1 = p₂.1 := by
        have hpred := congrArg Prod.snd heq
        have hs := congrArg Fin.succ hpred
        simpa [Fin.succ_pred] using hs
      exact Prod.ext h1 h2
    · intro q hq
      have hPq : (q.1 : ℕ) ≤ (q.2 : ℕ) := by
        simpa [P, Fin.le_def, Fin.val_castSucc] using (Finset.mem_filter.mp hq).2
      let a : Fin (n + 3) := q.2.succ
      let b : Fin (n + 2) := ⟨q.1.1, by omega⟩
      have hmem : (a, b) ∈ Finset.univ.filter (fun p => ¬ P p) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [P, Fin.le_def, Fin.val_castSucc, a, b, Fin.val_succ]
        omega
      refine ⟨(a, b), hmem, ?_⟩
      apply Prod.ext
      · apply Fin.ext; rfl
      · apply Fin.ext; simp [a]
    · intro p hp
      have hnp : ¬ (p.1 : ℕ) ≤ (p.2 : ℕ) := by
        simpa [P, Fin.le_def, Fin.val_castSucc] using (Finset.mem_filter.mp hp).2
      have hp1_ne : p.1 ≠ 0 := fun h0 => hnp (by rw [h0]; exact Nat.zero_le _)
      set j : Fin (n + 2) := p.1.pred hp1_ne
      have hp1_eq : p.1 = j.succ := (Fin.succ_pred p.1 hp1_ne).symm
      have hle : p.2 ≤ j := by
        simp only [Fin.le_def, j, Fin.val_pred]; omega
      rw [hp1_eq, faceMap_comp_le hle]
      have hpow : (-1 : k) ^ ((j.succ : ℕ) + (p.2 : ℕ)) =
          -((-1 : k) ^ ((p.2.castSucc : ℕ) + (j : ℕ))) := by
        simp only [Fin.val_succ, Fin.val_castSucc]
        rw [show j.1 + 1 + p.2.1 = p.2.1 + j.1 + 1 by omega, pow_succ]
        ring
      rw [hpow, neg_mul]
  rw [hbij, add_neg_cancel]

lemma cohomologyMap_id (k : Type*) [CommRing k] (X : Type*) [TopologicalSpace X] (n : ℕ) :
    cohomologyMap k (ContinuousMap.id X) n = LinearMap.id := by
  apply LinearMap.ext; intro x
  induction x using Submodule.Quotient.induction_on with
  | H α => rfl

lemma cohomologyMap_comp (k : Type*) [CommRing k]
    {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) :
    cohomologyMap k (g.comp f) n = (cohomologyMap k f n).comp (cohomologyMap k g n) := by
  apply LinearMap.ext; intro x
  induction x using Submodule.Quotient.induction_on with
  | H α => rfl

lemma cohomologyMk_eq_zero_iff (X : Type*) [TopologicalSpace X] (k : Type*) [CommRing k]
    (n : ℕ) (α : cocycles X k n) :
    cohomologyMk X k n α = 0 ↔ α.1 ∈ coboundaries X k n :=
  Submodule.Quotient.mk_eq_zero _

lemma cohomologyMk_eq_iff (X : Type*) [TopologicalSpace X] (k : Type*) [CommRing k]
    (n : ℕ) (α β : cocycles X k n) :
    cohomologyMk X k n α = cohomologyMk X k n β ↔ α.1 - β.1 ∈ coboundaries X k n := by
  rw [← sub_eq_zero, ← map_sub, cohomologyMk_eq_zero_iff]
  rfl

/-- Pointwise graded Leibniz rule when `α` is an `m`-cocycle (`δ α = 0`):
`δ(α ∪ β) = (-1)^m • (α ∪ δ β)` (note `m + n + 1 = m + (n + 1)` is definitionally equal!). -/
lemma coboundary_cochainCup_of_cocycle_left {X : Type*} [TopologicalSpace X]
    (k : Type*) [CommRing k] (m n : ℕ) (α : cocycles X k m) (β : SingSimplex X n → k) :
    coboundary X k (m + n) (cochainCup k m n α.1 β) =
      ((-1 : k) ^ m) • cochainCup k m (n + 1) α.1 (coboundary X k n β) := by
  ext σ
  simp only [Pi.smul_apply, smul_eq_mul, coboundary_apply, cochainCup]
  -- Write `δ α = 0` on `σ.comp (frontFace_shift)` where `frontFace_shift : Δ^{m+1} → Δ^{m+n+1}`
  have hcastF : m + 2 + n = m + n + 2 := by omega
  have hcastB : (m + 1) + (n + 1) = m + n + 2 := by omega
  let frontShiftFn : Fin (m + 2) → Fin (m + n + 2) := Fin.cast hcastF ∘ Fin.castAdd n
  let backShiftFn : Fin (n + 1) → Fin (m + n + 2) := Fin.cast hcastB ∘ Fin.natAdd (m + 1)
  let frontShift : C(stdSimplex ℝ (Fin (m + 2)), stdSimplex ℝ (Fin (m + n + 2))) :=
    ⟨stdSimplex.map frontShiftFn, stdSimplex.continuous_map _⟩
  let backShift : C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin (m + n + 2))) :=
    ⟨stdSimplex.map backShiftFn, stdSimplex.continuous_map _⟩
  have hα_zero : (∑ i : Fin (m + 2),
      (-1 : k) ^ (i : ℕ) * α.1 ((σ.comp frontShift).comp (faceMap m i))) *
      β (σ.comp backShift) = 0 := by
    have h := congrFun α.2 (σ.comp frontShift)
    rw [coboundary_apply, Pi.zero_apply] at h
    rw [h, zero_mul]
  rw [Fin.sum_univ_castSucc, add_mul] at hα_zero
  have hmid_front : frontShift.comp (faceMap m (Fin.last (m + 1))) = frontFace m (n + 1) := by
    apply ContinuousMap.ext; intro s
    have h1 := stdSimplex.map_comp_apply (Fin.last (m + 1)).succAbove frontShiftFn s
    have hfn : frontShiftFn ∘ (Fin.last (m + 1)).succAbove =
        Fin.cast (Nat.add_right_comm m 1 (n + 1)) ∘ Fin.castAdd (n + 1) := by
      funext r; apply Fin.ext
      simp only [frontShiftFn, Function.comp_apply, Fin.val_cast, Fin.val_castAdd,
        Fin.succAbove_last, Fin.val_castSucc]
    change stdSimplex.map frontShiftFn (stdSimplex.map _ s) = stdSimplex.map _ s
    rw [h1, hfn]
  have hmid_back : backShift = (backFace m (n + 1)).comp (faceMap n 0) := by
    apply ContinuousMap.ext; intro s
    have h1 := stdSimplex.map_comp_apply (0 : Fin (n + 2)).succAbove (Fin.natAdd m) s
    have hfn : Fin.natAdd m ∘ (0 : Fin (n + 2)).succAbove = backShiftFn := by
      funext r; apply Fin.ext
      simp only [backShiftFn, Function.comp_apply, Fin.succAbove_zero, Fin.val_natAdd,
        Fin.val_succ, Fin.val_cast]
      omega
    change stdSimplex.map backShiftFn s = stdSimplex.map _ (stdSimplex.map _ s)
    rw [h1, hfn]
  have hpart1 : ∑ i : Fin (m + 1),
      (-1 : k) ^ (i : ℕ) *
        (α.1 ((σ.comp (faceMap (m + n) (Fin.cast hcastB (Fin.castAdd (n +
          1) i)))).comp (frontFace m n)) *
         β ((σ.comp (faceMap (m + n) (Fin.cast hcastB (Fin.castAdd (n +
           1) i)))).comp (backFace m n))) =
      (∑ i : Fin (m + 1),
        (-1 : k) ^ ((i.castSucc : Fin (m + 2)) : ℕ) *
          α.1 ((σ.comp frontShift).comp (faceMap m i.castSucc))) *
        β (σ.comp backShift) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hf : (faceMap (m + n) (Fin.cast hcastB (Fin.castAdd (n + 1) i))).comp (frontFace m n) =
        frontShift.comp (faceMap m i.castSucc) := by
      apply ContinuousMap.ext; intro s
      have h1 := stdSimplex.map_comp_apply (Fin.cast (Nat.add_right_comm m 1 n) ∘ Fin.castAdd n)
        (Fin.cast hcastB (Fin.castAdd (n + 1) i)).succAbove s
      have h2 := stdSimplex.map_comp_apply i.castSucc.succAbove frontShiftFn s
      have hfn : (Fin.cast hcastB (Fin.castAdd (n + 1) i)).succAbove ∘
            (Fin.cast (Nat.add_right_comm m 1 n) ∘ Fin.castAdd n) =
          frontShiftFn ∘ i.castSucc.succAbove := by
        funext r; apply Fin.ext
        simp only [frontShiftFn, Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_cast,
          Fin.val_castAdd, Fin.val_castSucc]
        split_ifs <;> simp_all
      change stdSimplex.map _ (stdSimplex.map _ s) =
        stdSimplex.map frontShiftFn (stdSimplex.map _ s)
      rw [h1, h2, hfn]
    have hb : (faceMap (m + n) (Fin.cast hcastB (Fin.castAdd (n + 1) i))).comp (backFace m n) =
        backShift := by
      apply ContinuousMap.ext; intro s
      have h1 := stdSimplex.map_comp_apply (Fin.natAdd m)
        (Fin.cast hcastB (Fin.castAdd (n + 1) i)).succAbove s
      have hfn : (Fin.cast hcastB (Fin.castAdd (n + 1) i)).succAbove ∘ Fin.natAdd m =
          backShiftFn := by
        funext r; apply Fin.ext
        simp only [backShiftFn, Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_cast,
          Fin.val_castAdd, Fin.val_castSucc, Fin.val_natAdd]
        split_ifs <;> simp_all <;> omega
      change stdSimplex.map _ (stdSimplex.map _ s) = stdSimplex.map backShiftFn s
      rw [h1, hfn]
    have ha' : (σ.comp (faceMap (m + n) (Fin.cast hcastB (Fin.castAdd (n +
      1) i)))).comp (frontFace m n) =
        (σ.comp frontShift).comp (faceMap m i.castSucc) := by
      change σ.comp ((faceMap (m + n) _).comp (frontFace m n)) = σ.comp (frontShift.comp _); rw [hf]
    have hb' : (σ.comp (faceMap (m + n) (Fin.cast hcastB (Fin.castAdd (n +
      1) i)))).comp (backFace m n) =
        σ.comp backShift := by
      change σ.comp ((faceMap (m + n) _).comp (backFace m n)) = _; rw [hb]
    rw [ha', hb', Fin.val_castSucc, mul_assoc]
  have hpart2 : ∑ j : Fin (n + 1),
      (-1 : k) ^ (m + 1 + (j : ℕ)) *
        (α.1 ((σ.comp (faceMap (m + n) (Fin.cast hcastB (Fin.natAdd (m +
          1) j)))).comp (frontFace m n)) *
         β ((σ.comp (faceMap (m + n) (Fin.cast hcastB (Fin.natAdd (m +
           1) j)))).comp (backFace m n))) =
      (-1 : k) ^ m * (α.1 (σ.comp (frontFace m (n + 1))) *
        ∑ j : Fin (n + 1),
          (-1 : k) ^ ((j.succ : Fin (n + 2)) : ℕ) *
            β ((σ.comp (backFace m (n + 1))).comp (faceMap n j.succ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hf : (faceMap (m + n) (Fin.cast hcastB (Fin.natAdd (m + 1) j))).comp (frontFace m n) =
        frontFace m (n + 1) := by
      apply ContinuousMap.ext; intro s
      have h1 := stdSimplex.map_comp_apply (Fin.cast (Nat.add_right_comm m 1 n) ∘ Fin.castAdd n)
        (Fin.cast hcastB (Fin.natAdd (m + 1) j)).succAbove s
      have hfn : (Fin.cast hcastB (Fin.natAdd (m + 1) j)).succAbove ∘
            (Fin.cast (Nat.add_right_comm m 1 n) ∘ Fin.castAdd n) =
          Fin.cast (Nat.add_right_comm m 1 (n + 1)) ∘ Fin.castAdd (n + 1) := by
        funext r; apply Fin.ext
        simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_cast, Fin.val_castAdd,
          Fin.val_natAdd, Fin.val_castSucc]
        rw [if_pos (by omega), Fin.val_castSucc, Fin.val_cast, Fin.val_castAdd]
      change stdSimplex.map _ (stdSimplex.map _ s) = stdSimplex.map _ s; rw [h1, hfn]
    have hb : (faceMap (m + n) (Fin.cast hcastB (Fin.natAdd (m + 1) j))).comp (backFace m n) =
        (backFace m (n + 1)).comp (faceMap n j.succ) := by
      apply ContinuousMap.ext; intro s
      have h1 := stdSimplex.map_comp_apply (Fin.natAdd m)
        (Fin.cast hcastB (Fin.natAdd (m + 1) j)).succAbove s
      have h2 := stdSimplex.map_comp_apply j.succ.succAbove (Fin.natAdd m) s
      have hfn : (Fin.cast hcastB (Fin.natAdd (m + 1) j)).succAbove ∘ Fin.natAdd m =
          Fin.natAdd m ∘ j.succ.succAbove := by
        funext r; apply Fin.ext
        simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_cast,
          Fin.val_natAdd, Fin.val_succ]
        split_ifs <;> simp_all <;> omega
      change stdSimplex.map _ (stdSimplex.map _ s) = stdSimplex.map _ (stdSimplex.map _ s)
      rw [h1, h2, hfn]
    have ha' : (σ.comp (faceMap (m + n) (Fin.cast hcastB (Fin.natAdd (m +
      1) j)))).comp (frontFace m n) =
        σ.comp (frontFace m (n + 1)) := by
      change σ.comp ((faceMap (m + n) _).comp (frontFace m n)) = _; rw [hf]
    have hb' : (σ.comp (faceMap (m + n) (Fin.cast hcastB (Fin.natAdd (m +
      1) j)))).comp (backFace m n) =
        (σ.comp (backFace m (n + 1))).comp (faceMap n j.succ) := by
      change σ.comp ((faceMap (m + n) _).comp (backFace m n)) =
        σ.comp ((backFace m (n + 1)).comp _); rw [hb]
    rw [ha', hb', Fin.val_succ, show m + 1 + j.1 = m + (j.1 + 1) by omega, pow_add]
    ring
  have hlhs_split : ∑ i : Fin (m + n + 2),
      (-1 : k) ^ (i : ℕ) *
        (α.1 ((σ.comp (faceMap (m + n) i)).comp (frontFace m n)) *
         β ((σ.comp (faceMap (m + n) i)).comp (backFace m n))) =
      (∑ i : Fin (m + 1),
        (-1 : k) ^ (i : ℕ) *
          (α.1 ((σ.comp (faceMap (m + n) (Fin.cast hcastB (Fin.castAdd (n +
            1) i)))).comp (frontFace m n)) *
           β ((σ.comp (faceMap (m + n) (Fin.cast hcastB (Fin.castAdd (n +
             1) i)))).comp (backFace m n)))) +
      (∑ j : Fin (n + 1),
        (-1 : k) ^ (m + 1 + (j : ℕ)) *
          (α.1 ((σ.comp (faceMap (m + n) (Fin.cast hcastB (Fin.natAdd (m +
            1) j)))).comp (frontFace m n)) *
           β ((σ.comp (faceMap (m + n) (Fin.cast hcastB (Fin.natAdd (m +
             1) j)))).comp (backFace m n)))) := by
    let e : Fin ((m + 1) + (n + 1)) ≃ Fin (m + n + 2) := finCongr hcastB
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    rfl
  rw [hlhs_split, hpart1, hpart2]
  conv_rhs => rw [Fin.sum_univ_succ]
  rw [mul_add, mul_add]
  have hmid_eq :
      ((-1 : k) ^ ((Fin.last (m + 1) : Fin (m + 2)) : ℕ) *
        α.1 ((σ.comp frontShift).comp (faceMap m (Fin.last (m + 1))))) *
        β (σ.comp backShift) +
      (-1 : k) ^ m * (α.1 (σ.comp (frontFace m (n + 1))) *
        ((-1 : k) ^ ((0 : Fin (n + 2)) : ℕ) *
          β ((σ.comp (backFace m (n + 1))).comp (faceMap n 0)))) = 0 := by
    have hfa : (σ.comp frontShift).comp (faceMap m (Fin.last (m + 1))) =
        σ.comp (frontFace m (n + 1)) := by
      change σ.comp (frontShift.comp (faceMap m (Fin.last (m + 1)))) = _; rw [hmid_front]
    have hfb : σ.comp backShift = (σ.comp (backFace m (n + 1))).comp (faceMap n 0) := by
      change σ.comp backShift = σ.comp ((backFace m (n + 1)).comp (faceMap n 0)); rw [hmid_back]
    rw [hfa, hfb]
    simp only [Fin.val_last, Fin.val_zero, pow_zero, one_mul, pow_succ]
    ring
  -- `hα_zero` gives `S₁ + M₁ = 0` and `hmid_eq` gives `M₁ + M₂ = 0`, hence `S₁ = M₂`!
  have hS1 : (∑ i : Fin (m + 1),
      (-1 : k) ^ ((i.castSucc : Fin (m + 2)) : ℕ) *
        α.1 ((σ.comp frontShift).comp (faceMap m i.castSucc))) * β (σ.comp backShift) =
      (-1 : k) ^ m * (α.1 (σ.comp (frontFace m (n + 1))) *
        ((-1 : k) ^ ((0 : Fin (n + 2)) : ℕ) *
          β ((σ.comp (backFace m (n + 1))).comp (faceMap n 0)))) := by
    have h1 := eq_neg_of_add_eq_zero_left hα_zero
    have h2 := eq_neg_of_add_eq_zero_left hmid_eq
    rw [h1, h2, neg_neg]
  rw [hS1]

/-- For `n = 0` and a `0`-cocycle `β`: `δ(η ∪ β) = (δ η) ∪ β` (def-eq since `r + 0 + 1 = r + 1 +
0`!). -/
lemma coboundary_cochainCup_zero_right {X : Type*} [TopologicalSpace X]
    (k : Type*) [CommRing k] (r : ℕ) (η : SingSimplex X r → k) (β : cocycles X k 0) :
    coboundary X k (r + 0) (cochainCup k r 0 η β.1) =
      cochainCup k (r + 1) 0 (coboundary X k r η) β.1 := by
  ext σ
  simp only [coboundary_apply, cochainCup, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfront : (faceMap r i).comp (frontFace r 0) = (frontFace (r + 1) 0).comp (faceMap r i) := by
    apply ContinuousMap.ext; intro s
    have h1 := stdSimplex.map_comp_apply (Fin.cast
      (Nat.add_right_comm r 1 0) ∘ Fin.castAdd 0) i.succAbove s
    have h2 := stdSimplex.map_comp_apply i.succAbove (Fin.cast (Nat.add_right_comm (r +
      1) 1 0) ∘ Fin.castAdd 0) s
    have hfn : i.succAbove ∘ (Fin.cast (Nat.add_right_comm r 1 0) ∘ Fin.castAdd 0) =
        (Fin.cast (Nat.add_right_comm (r + 1) 1 0) ∘ Fin.castAdd 0) ∘ i.succAbove := by
      funext t; apply Fin.ext; simp
    change stdSimplex.map _ (stdSimplex.map _ s) = stdSimplex.map _ (stdSimplex.map _ s)
    rw [h1, h2, hfn]
  have hβ_const : β.1 ((σ.comp (faceMap (r + 0) i)).comp (backFace r 0)) =
      β.1 (σ.comp (backFace (r + 1) 0)) := by
    have hp1 : (σ.comp (faceMap r i)).comp (backFace r 0) =
        ContinuousMap.const _ (σ (faceMap r i (backFace r 0 (stdSimplex.vertex 0)))) := by
      apply ContinuousMap.ext; intro t
      exact congrArg (fun u => σ (faceMap r i (backFace r 0 u)))
        (Subsingleton.elim t (stdSimplex.vertex 0))
    have hp2 : σ.comp (backFace (r + 1) 0) =
        ContinuousMap.const _ (σ (backFace (r + 1) 0 (stdSimplex.vertex 0))) := by
      apply ContinuousMap.ext; intro t
      exact congrArg (fun u => σ (backFace (r + 1) 0 u))
        (Subsingleton.elim t (stdSimplex.vertex 0))
    change β.1 ((σ.comp (faceMap r i)).comp (backFace r 0)) = β.1 (σ.comp (backFace (r + 1) 0))
    rw [hp1, hp2]
    have hjoin := (PathConnectedSpace.joined
      (faceMap r i (backFace r 0 (stdSimplex.vertex 0)))
      (backFace (r + 1) 0 (stdSimplex.vertex 0))).map σ.continuous
    -- Use `β.2` along the 1-simplex path!
    obtain ⟨γ⟩ := hjoin
    let τ : SingSimplex X 1 :=
      γ.toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(stdSimplex ℝ (Fin 2),
        unitInterval))
    have hδ := congrFun β.2 τ
    rw [coboundary_apply, Fin.sum_univ_two] at hδ
    have hf0 : τ.comp (faceMap 0 0) =
      ContinuousMap.const _ (σ (backFace (r + 1) 0 (stdSimplex.vertex 0))) := by
      apply ContinuousMap.ext; intro t
      have ht : faceMap 0 0 t = stdSimplex.vertex 1 := by
        have ht0 : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
        rw [ht0]; change stdSimplex.map (0 : Fin 2).succAbove (stdSimplex.vertex 0) = _
        rw [stdSimplex.map_vertex]; rfl
      change γ (stdSimplexHomeomorphUnitInterval (faceMap 0 0 t)) = _
      rw [ht, stdSimplexHomeomorphUnitInterval_one, γ.target]; rfl
    have hf1 : τ.comp (faceMap 0 1) =
      ContinuousMap.const _ (σ (faceMap r i (backFace r 0 (stdSimplex.vertex 0)))) := by
      apply ContinuousMap.ext; intro t
      have ht : faceMap 0 1 t = stdSimplex.vertex 0 := by
        have ht0 : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
        rw [ht0]; change stdSimplex.map (1 : Fin 2).succAbove (stdSimplex.vertex 0) = _
        rw [stdSimplex.map_vertex]; rfl
      change γ (stdSimplexHomeomorphUnitInterval (faceMap 0 1 t)) = _
      rw [ht, stdSimplexHomeomorphUnitInterval_zero, γ.source]; rfl
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, hf0, hf1,
      Pi.zero_apply] at hδ
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hδ)).symm
  have hfa : (σ.comp (faceMap (r + 0) i)).comp (frontFace r 0) =
      (σ.comp (frontFace (r + 1) 0)).comp (faceMap r i) := by
    change σ.comp ((faceMap r i).comp (frontFace r 0)) =
      σ.comp ((frontFace (r + 1) 0).comp (faceMap r i))
    rw [hfront]
  rw [hfa, hβ_const]; ring

/-! ### Section 2: Prism Homotopy Invariance, Contractible Spaces, and `H^0` -/

private noncomputable def prismVertMap (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) : Fin (n + 1) :=
  if h : j.1 ≤ i.1 then ⟨j.1, Nat.lt_of_le_of_lt h i.2⟩
  else ⟨j.1 - 1, by omega⟩

private noncomputable def prismTimeMap (n : ℕ) (i : Fin (n + 1))
    (t : stdSimplex ℝ (Fin (n + 2))) : unitInterval :=
  ⟨∑ j : Fin (n + 2), if i.1 < j.1 then t j else 0,
    ⟨Finset.sum_nonneg fun j _ => by split_ifs; exact stdSimplex.zero_le t j; exact le_rfl,
     by
       calc ∑ j : Fin (n + 2), (if i.1 < j.1 then t j else 0)
           ≤ ∑ j : Fin (n + 2), t j :=
             Finset.sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact stdSimplex.zero_le t j
         _ = 1 := stdSimplex.sum_eq_one t⟩⟩

private noncomputable def prismMap (n : ℕ) (i : Fin (n + 1)) :
    C(stdSimplex ℝ (Fin (n + 2)), stdSimplex ℝ (Fin (n + 1)) × unitInterval) :=
  ⟨fun t => (stdSimplex.map (prismVertMap n i) t, prismTimeMap n i t),
    (stdSimplex.continuous_map _).prodMk
      (Continuous.subtype_mk
        (continuous_finsetSum _ fun j _ => by
          by_cases h : i.1 < j.1
          · simp only [h, ↓reduceIte]
            exact (continuous_apply j).comp continuous_subtype_val
          · simp only [h, ↓reduceIte]; exact continuous_const) _)⟩

private lemma val_prismVertMap (n : ℕ) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (prismVertMap n i j : ℕ) = if j.1 ≤ i.1 then j.1 else j.1 - 1 := by
  unfold prismVertMap; split_ifs <;> rfl

private lemma val_succAbove {n : ℕ} (k : Fin (n + 1)) (r : Fin n) :
    (k.succAbove r : ℕ) = if r.1 < k.1 then r.1 else r.1 + 1 := by
  by_cases h : r.1 < k.1
  · rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h),
      Fin.val_castSucc]
  · rw [if_neg h, Fin.succAbove_of_le_castSucc _ _
      (by simp only [Fin.le_def, Fin.val_castSucc]; omega), Fin.val_succ]

private lemma prismMap_zero_face_zero (n : ℕ) :
    (prismMap n 0).comp (faceMap n 0) =
      ⟨fun t => (t, 1), continuous_id.prodMk continuous_const⟩ := by
  apply ContinuousMap.ext; intro s; apply Prod.ext
  · have h1 := stdSimplex.map_comp_apply (0 : Fin (n + 2)).succAbove (prismVertMap n 0) s
    have hfn : prismVertMap n 0 ∘ (0 : Fin (n + 2)).succAbove = id := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, id_eq, val_prismVertMap, val_succAbove, Fin.val_zero,
        Nat.not_lt_zero, ↓reduceIte]
      split_ifs <;> omega
    change stdSimplex.map _ (stdSimplex.map _ s) = s
    rw [h1, hfn, stdSimplex.map_id_apply]
  · apply Subtype.ext
    change (∑ j : Fin (n + 2), if 0 < j.1 then (stdSimplex.map (0 : Fin (n +
      2)).succAbove s) j else 0) = 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ, Nat.succ_pos,
      ↓reduceIte]
    have h0 : (stdSimplex.map (0 : Fin (n + 2)).succAbove s) 0 = 0 := by
      simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    have hsum := stdSimplex.sum_eq_one (stdSimplex.map (0 : Fin (n + 2)).succAbove s)
    rw [Fin.sum_univ_succ, h0, zero_add] at hsum
    exact hsum

private lemma prismMap_last_face_last (n : ℕ) :
    (prismMap n (Fin.last n)).comp (faceMap n (Fin.last (n + 1))) =
      ⟨fun t => (t, 0), continuous_id.prodMk continuous_const⟩ := by
  apply ContinuousMap.ext; intro s; apply Prod.ext
  · have h1 := stdSimplex.map_comp_apply (Fin.last (n +
      1)).succAbove (prismVertMap n (Fin.last n)) s
    have hfn : prismVertMap n (Fin.last n) ∘ (Fin.last (n + 1)).succAbove = id := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, id_eq, val_prismVertMap, val_succAbove, Fin.val_last]
      split_ifs <;> omega
    change stdSimplex.map _ (stdSimplex.map _ s) = s
    rw [h1, hfn, stdSimplex.map_id_apply]
  · apply Subtype.ext
    change (∑ j : Fin (n + 2), if n < j.1 then (stdSimplex.map (Fin.last (n +
      1)).succAbove s) j else 0) = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h : n < j.1
    · simp only [h, ↓reduceIte, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      refine Finset.sum_eq_zero fun r hr => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.succAbove_last] at hr
      have : r.1 = j.1 := congrArg Fin.val hr
      omega
    · simp [h]

private lemma prismMap_cancel_diag {n : ℕ} (i : Fin n) :
    (prismMap n i.castSucc).comp (faceMap n i.succ.castSucc) =
      (prismMap n i.succ).comp (faceMap n i.succ.castSucc) := by
  apply ContinuousMap.ext; intro s; apply Prod.ext
  · have h1 := stdSimplex.map_comp_apply i.succ.castSucc.succAbove (prismVertMap n i.castSucc) s
    have h2 := stdSimplex.map_comp_apply i.succ.castSucc.succAbove (prismVertMap n i.succ) s
    have hfn : prismVertMap n i.castSucc ∘ i.succ.castSucc.succAbove =
        prismVertMap n i.succ ∘ i.succ.castSucc.succAbove := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, val_prismVertMap, val_succAbove, Fin.val_castSucc,
        Fin.val_succ]
      split_ifs <;> omega
    change stdSimplex.map _ (stdSimplex.map _ s) = stdSimplex.map _ (stdSimplex.map _ s)
    rw [h1, h2, hfn]
  · apply Subtype.ext
    change (∑ j : Fin (n +
      2), if i.1 < j.1 then (stdSimplex.map i.succ.castSucc.succAbove s) j else 0) =
      (∑ j : Fin (n + 2), if i.1 +
        1 < j.1 then (stdSimplex.map i.succ.castSucc.succAbove s) j else 0)
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.1 = i.1 + 1
    · have hzero : (stdSimplex.map i.succ.castSucc.succAbove s) j = 0 := by
        simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
        refine Finset.sum_eq_zero fun r hr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hne : (i.succ.castSucc.succAbove r : ℕ) ≠ i.1 + 1 := by
          simp only [val_succAbove, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> omega
        exact absurd (congrArg Fin.val hr) (by omega)
      rw [if_pos (by omega), if_neg (by omega), hzero]
    · have hiff : (i.1 < j.1) ↔ (i.1 + 1 < j.1) := by omega
      simp [hiff]

private lemma prismMap_face_lt {n : ℕ} {k : Fin (n + 2)} {i : Fin (n + 1)} (h : k.1 ≤ i.1) :
    (prismMap (n + 1) i.succ).comp (faceMap (n + 1) k.castSucc) =
      ((faceMap n k).prodMap (ContinuousMap.id unitInterval)).comp (prismMap n i) := by
  apply ContinuousMap.ext; intro s; apply Prod.ext
  · have h1 := stdSimplex.map_comp_apply k.castSucc.succAbove (prismVertMap (n + 1) i.succ) s
    have h2 := stdSimplex.map_comp_apply (prismVertMap n i) k.succAbove s
    have hfn : prismVertMap (n + 1) i.succ ∘ k.castSucc.succAbove =
        k.succAbove ∘ prismVertMap n i := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, val_prismVertMap, val_succAbove, Fin.val_castSucc,
        Fin.val_succ]
      split_ifs <;> omega
    change stdSimplex.map _ (stdSimplex.map _ s) = stdSimplex.map _ (stdSimplex.map _ s)
    rw [h1, h2, hfn]
  · apply Subtype.ext
    change (∑ j : Fin (n + 3), if i.1 +
      1 < j.1 then (stdSimplex.map k.castSucc.succAbove s) j else 0) =
      ∑ r : Fin (n + 2), if i.1 < r.1 then s r else 0
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hv : (k.castSucc.succAbove p.2 : ℕ) = p.1.1 := congrArg Fin.val hp.2
      simp only [val_succAbove, Fin.val_castSucc] at hv
      split_ifs at hv <;> omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Sigma.ext (by rw [← hp₁.2, ← hp₂.2, heq]) (heq_of_eq heq)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨⟨k.castSucc.succAbove r, r⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      simp only [val_succAbove, Fin.val_castSucc]
      split_ifs <;> omega
    · intro _ _; rfl

private lemma prismMap_face_gt {n : ℕ} {i : Fin (n + 1)} {k : Fin (n + 2)} (h : i.1 < k.1) :
    (prismMap (n + 1) i.castSucc).comp (faceMap (n + 1) k.succ) =
      ((faceMap n k).prodMap (ContinuousMap.id unitInterval)).comp (prismMap n i) := by
  apply ContinuousMap.ext; intro s; apply Prod.ext
  · have h1 := stdSimplex.map_comp_apply k.succ.succAbove (prismVertMap (n + 1) i.castSucc) s
    have h2 := stdSimplex.map_comp_apply (prismVertMap n i) k.succAbove s
    have hfn : prismVertMap (n + 1) i.castSucc ∘ k.succ.succAbove =
        k.succAbove ∘ prismVertMap n i := by
      funext r; apply Fin.ext
      simp only [Function.comp_apply, val_prismVertMap, val_succAbove, Fin.val_castSucc,
        Fin.val_succ]
      split_ifs <;> omega
    change stdSimplex.map _ (stdSimplex.map _ s) = stdSimplex.map _ (stdSimplex.map _ s)
    rw [h1, h2, hfn]
  · apply Subtype.ext
    change (∑ j : Fin (n + 3), if i.1 < j.1 then (stdSimplex.map k.succ.succAbove s) j else 0) =
      ∑ r : Fin (n + 2), if i.1 < r.1 then s r else 0
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hv : (k.succ.succAbove p.2 : ℕ) = p.1.1 := congrArg Fin.val hp.2
      simp only [val_succAbove, Fin.val_succ] at hv
      split_ifs at hv <;> omega
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Sigma.ext (by rw [← hp₁.2, ← hp₂.2, heq]) (heq_of_eq heq)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨⟨k.succ.succAbove r, r⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      simp only [val_succAbove, Fin.val_succ]
      split_ifs <;> omega
    · intro _ _; rfl

/-- The prism cochain homotopy operator `P^n : C^{n+1}(Y; k) → C^n(X; k)`. -/
private noncomputable def prismOp (k : Type*) [CommRing k]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ : C(X, Y)} (H : ContinuousMap.Homotopy f₀ f₁) (n : ℕ)
    (α : SingSimplex Y (n + 1) → k) (σ : SingSimplex X n) : k :=
  ∑ i : Fin (n + 1),
    (-1 : k) ^ (i : ℕ) *
      α (H.toContinuousMap.comp
        ((ContinuousMap.snd.prodMk ContinuousMap.fst).comp
          ((σ.prodMap (ContinuousMap.id unitInterval)).comp (prismMap n i))))

private lemma prismOp_zero_coboundary (k : Type*) [CommRing k]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ : C(X, Y)} (H : ContinuousMap.Homotopy f₀ f₁) (α : SingSimplex Y 0 → k) :
    prismOp k H 0 (coboundary Y k 0 α) =
      cochainPullback k f₁ 0 α - cochainPullback k f₀ 0 α := by
  ext σ
  simp only [prismOp, coboundary_apply, Pi.sub_apply, cochainPullback, LinearMap.funLeft_apply]
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_mul]
  have h0 : (H.toContinuousMap.comp ((ContinuousMap.snd.prodMk ContinuousMap.fst).comp
      ((σ.prodMap (ContinuousMap.id unitInterval)).comp (prismMap 0 0)))).comp (faceMap 0 0) =
      f₁.comp σ := by
    ext s
    change H.toContinuousMap ((prismMap 0 0 (faceMap 0 0 s)).2,
      σ (prismMap 0 0 (faceMap 0 0 s)).1) = f₁ (σ s)
    have hp := congrArg (fun g : C(_, _) => g s) (prismMap_zero_face_zero 0)
    change prismMap 0 0 (faceMap 0 0 s) = (s, 1) at hp
    rw [hp]; exact H.map_one_left (σ s)
  have h1 : (H.toContinuousMap.comp ((ContinuousMap.snd.prodMk ContinuousMap.fst).comp
      ((σ.prodMap (ContinuousMap.id unitInterval)).comp (prismMap 0 0)))).comp (faceMap 0 1) =
      f₀.comp σ := by
    ext s
    change H.toContinuousMap ((prismMap 0 0 (faceMap 0 1 s)).2,
      σ (prismMap 0 0 (faceMap 0 1 s)).1) = f₀ (σ s)
    have hp := congrArg (fun g : C(_, _) => g s) (prismMap_last_face_last 0)
    change prismMap 0 0 (faceMap 0 1 s) = (s, 0) at hp
    rw [hp]; exact H.map_zero_left (σ s)
  rw [h0, h1]; ring

private lemma prismOp_succ_homotopy (k : Type*) [CommRing k]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ : C(X, Y)} (H : ContinuousMap.Homotopy f₀ f₁) (n : ℕ)
    (α : SingSimplex Y (n + 1) → k) :
    coboundary X k n (prismOp k H n α) + prismOp k H (n + 1) (coboundary Y k (n + 1) α) =
      cochainPullback k f₁ (n + 1) α - cochainPullback k f₀ (n + 1) α := by
  ext σ
  simp only [Pi.add_apply, Pi.sub_apply, cochainPullback, LinearMap.funLeft_apply]
  let G : ∀ (i : Fin (n + 2)) (j : Fin (n + 3)), k := fun i j =>
    (-1 : k) ^ ((i : ℕ) + (j : ℕ)) *
      α (H.toContinuousMap.comp ((ContinuousMap.snd.prodMk ContinuousMap.fst).comp
        ((σ.prodMap (ContinuousMap.id unitInterval)).comp
          ((prismMap (n + 1) i).comp (faceMap (n + 1) j)))))
  have hPδ : prismOp k H (n + 1) (coboundary Y k (n + 1) α) σ =
      ∑ p : Fin (n + 2) × Fin (n + 3), G p.1 p.2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product']
    simp only [prismOp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coboundary_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← pow_add]; rfl
  have hδP : coboundary X k n (prismOp k H n α) σ =
      ∑ p : Fin (n + 2) × Fin (n + 1),
        (-1 : k) ^ ((p.1 : ℕ) + (p.2 : ℕ)) *
          α (H.toContinuousMap.comp ((ContinuousMap.snd.prodMk ContinuousMap.fst).comp
            ((σ.prodMap (ContinuousMap.id unitInterval)).comp
              (((faceMap n p.1).prodMap (ContinuousMap.id unitInterval)).comp
                (prismMap n p.2))))) := by
    rw [coboundary_apply]
    conv_rhs => rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [prismOp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← pow_add]; rfl
  -- Partition `Fin (n + 2) × Fin (n + 3)` into:
  -- (A) `j = i.castSucc ∨ j = i.succ` (the telescoping diagonal!)
  -- (B) `j < i.castSucc` (cancels `k ≤ i` in `δP`)
  -- (C) `i.succ < j` (cancels `i < k` in `δP`)
  let Diag : Finset (Fin (n + 2) × Fin (n + 3)) :=
    Finset.univ.filter fun p => p.2 = p.1.castSucc ∨ p.2 = p.1.succ
  let Below : Finset (Fin (n + 2) × Fin (n + 3)) :=
    Finset.univ.filter fun p => p.2 < p.1.castSucc
  let Above : Finset (Fin (n + 2) × Fin (n + 3)) :=
    Finset.univ.filter fun p => p.1.succ < p.2
  have hpart : ∑ p : Fin (n + 2) × Fin (n + 3), G p.1 p.2 =
      (∑ p ∈ Diag, G p.1 p.2) + (∑ p ∈ Below, G p.1 p.2) + (∑ p ∈ Above, G p.1 p.2) := by
    have hdisj1 : Disjoint Diag Below := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Diag, Below, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with h | h <;> simp only [h, Fin.lt_def, Fin.val_castSucc,
        Fin.val_succ] at hp2 <;> omega
    have hdisj2 : Disjoint (Diag ∪ Below) Above := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      simp only [Finset.mem_union, Diag, Below, Above, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp1 hp2
      rcases hp1 with (h | h) | h
      · simp only [h, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hp2; omega
      · simp only [h, Fin.lt_def, Fin.val_succ] at hp2; omega
      · simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h hp2; omega
    have hunion : Diag ∪ Below ∪ Above = Finset.univ := by
      ext p; simp only [Finset.mem_union, Diag, Below, Above, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
      omega
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  -- Evaluate `∑ Diag`: telescopes to `G 0 0 + G (last) (last) = f₁* α σ - f₀* α σ`!
  have hDiag : ∑ p ∈ Diag, G p.1 p.2 = α (f₁.comp σ) - α (f₀.comp σ) := by
    have hdisj : Disjoint (Finset.univ.image fun i : Fin (n + 2) => (i, i.castSucc))
        (Finset.univ.image fun i : Fin (n + 2) => (i, i.succ)) := by
      rw [Finset.disjoint_left]; rintro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨j, _, hj⟩
      have h1 : j = i := congrArg Prod.fst hj
      have h2 := congrArg (fun q : Fin (n + 2) × Fin (n + 3) => q.2.1) hj
      simp only [h1, Fin.val_succ, Fin.val_castSucc] at h2; omega
    have hDeq : Diag = (Finset.univ.image fun i : Fin (n + 2) => (i, i.castSucc)) ∪
        (Finset.univ.image fun i : Fin (n + 2) => (i, i.succ)) := by
      ext p; simp only [Diag, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro (h | h)
        · exact Or.inl ⟨p.1, Prod.ext rfl h.symm⟩
        · exact Or.inr ⟨p.1, Prod.ext rfl h.symm⟩
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · left; cases hi; rfl
        · right; cases hi; rfl
    rw [hDeq, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h),
      Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
    dsimp only
    conv_lhs => arg 1; rw [Fin.sum_univ_succ]
    conv_lhs => arg 2; rw [Fin.sum_univ_castSucc]
    have hpair : ∀ i : Fin (n + 1), G i.succ i.succ.castSucc + G i.castSucc i.castSucc.succ =
      0 := by
      intro i
      simp only [G, show i.castSucc.succ = i.succ.castSucc by apply Fin.ext; simp,
        prismMap_cancel_diag i, Fin.val_succ, Fin.val_castSucc]
      rw [show i.1 + 1 + (i.1 + 1) = (i.1 + (i.1 + 1)) + 1 by omega, pow_succ]
      ring
    have h00 : G 0 (0 : Fin (n + 2)).castSucc = α (f₁.comp σ) := by
      simp only [G, Fin.castSucc_zero, Fin.val_zero, add_zero, pow_zero, one_mul]
      congr 1; ext s
      change H.toContinuousMap ((prismMap (n + 1) 0 (faceMap (n + 1) 0 s)).2,
        σ (prismMap (n + 1) 0 (faceMap (n + 1) 0 s)).1) = f₁ (σ s)
      have hp := congrArg (fun g : C(_, _) => g s) (prismMap_zero_face_zero (n + 1))
      change prismMap (n + 1) 0 (faceMap (n + 1) 0 s) = (s, 1) at hp
      rw [hp]; exact H.map_one_left (σ s)
    have hLL : G (Fin.last (n + 1)) (Fin.last (n + 1)).succ = -α (f₀.comp σ) := by
      simp only [G, Fin.succ_last, Fin.val_last]
      have hpow : (-1 : k) ^ (n + 1 + (n + 2)) = -1 := by
        rw [show n + 1 + (n + 2) = 2 * (n + 1) + 1 by omega, pow_succ, pow_mul]
        norm_num
      rw [hpow, neg_one_mul]
      congr 2; ext s
      change H.toContinuousMap ((prismMap (n + 1) (Fin.last (n + 1)) (faceMap (n +
        1) (Fin.last (n + 2)) s)).2,
        σ (prismMap (n + 1) (Fin.last (n + 1)) (faceMap (n + 1) (Fin.last (n + 2)) s)).1) = f₀ (σ s)
      have hp := congrArg (fun g : C(_, _) => g s) (prismMap_last_face_last (n + 1))
      change prismMap (n + 1) (Fin.last (n + 1)) (faceMap (n + 1) (Fin.last (n + 2)) s) =
        (s, 0) at hp
      rw [hp]; exact H.map_zero_left (σ s)
    have hsum0 : (∑ i : Fin (n + 1), G i.succ i.succ.castSucc) +
        (∑ i : Fin (n + 1), G i.castSucc i.castSucc.succ) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => hpair i
    rw [h00, hLL]
    calc α (f₁.comp σ) + (∑ i : Fin (n + 1), G i.succ i.succ.castSucc) +
          ((∑ i : Fin (n + 1), G i.castSucc i.castSucc.succ) + -α (f₀.comp σ))
        = α (f₁.comp σ) - α (f₀.comp σ) +
            ((∑ i : Fin (n + 1), G i.succ i.succ.castSucc) +
             (∑ i : Fin (n + 1), G i.castSucc i.castSucc.succ)) := by ring
      _ = α (f₁.comp σ) - α (f₀.comp σ) := by rw [hsum0, add_zero]
  -- Cancel `Below + Above` with `δP`!
  let Q : Fin (n + 2) × Fin (n + 1) → Prop := fun p => p.1.1 ≤ p.2.1
  have : DecidablePred Q := inferInstance
  have hBelow : ∑ p ∈ Below, G p.1 p.2 =
      -(∑ p ∈ Finset.univ.filter Q,
        (-1 : k) ^ ((p.1 : ℕ) + (p.2 : ℕ)) *
          α (H.toContinuousMap.comp ((ContinuousMap.snd.prodMk ContinuousMap.fst).comp
            ((σ.prodMap (ContinuousMap.id unitInterval)).comp
              (((faceMap n p.1).prodMap (ContinuousMap.id unitInterval)).comp
                (prismMap n p.2)))))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp => (⟨p.2.1, by
        have hlt := (Finset.mem_filter.mp hp).2
        simp only [Fin.lt_def, Fin.val_castSucc] at hlt; omega⟩,
       p.1.pred (by
        have hlt := (Finset.mem_filter.mp hp).2
        intro h0; rw [h0] at hlt; exact Fin.not_lt_zero _ hlt)))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      simp only [Fin.lt_def, Fin.val_castSucc] at hlt
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Q, Fin.val_pred]; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h2 : p₁.2 = p₂.2 := Fin.ext (congrArg (fun q : Fin (n + 2) × Fin (n + 1) => q.1.1) heq)
      have h1 : p₁.1 = p₂.1 := by
        have hs := congrArg Fin.succ (congrArg Prod.snd heq)
        simpa [Fin.succ_pred] using hs
      exact Prod.ext h1 h2
    · intro q hq
      have hQq : q.1.1 ≤ q.2.1 := (Finset.mem_filter.mp hq).2
      refine ⟨(q.2.succ, q.1.castSucc), ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      · apply Prod.ext <;> apply Fin.ext <;> simp
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      have hp1_ne : p.1 ≠ 0 := fun h0 => by rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
      set i : Fin (n + 1) := p.1.pred hp1_ne
      set r : Fin (n + 2) := ⟨p.2.1, by simp only [Fin.lt_def, Fin.val_castSucc] at hlt; omega⟩
      have hp1_eq : p.1 = i.succ := (Fin.succ_pred p.1 hp1_ne).symm
      have hp2_eq : p.2 = r.castSucc := Fin.ext rfl
      have hrle : r.1 ≤ i.1 := by
        simp only [Fin.lt_def, Fin.val_castSucc] at hlt
        simp only [r, i, Fin.val_pred]; omega
      simp only [G, hp1_eq, hp2_eq, prismMap_face_lt hrle, Fin.val_succ, Fin.val_castSucc]
      rw [show i.1 + 1 + r.1 = (r.1 + i.1) + 1 by omega, pow_succ]
      ring
  have hAbove : ∑ p ∈ Above, G p.1 p.2 =
      -(∑ p ∈ Finset.univ.filter (fun p => ¬ Q p),
        (-1 : k) ^ ((p.1 : ℕ) + (p.2 : ℕ)) *
          α (H.toContinuousMap.comp ((ContinuousMap.snd.prodMk ContinuousMap.fst).comp
            ((σ.prodMap (ContinuousMap.id unitInterval)).comp
              (((faceMap n p.1).prodMap (ContinuousMap.id unitInterval)).comp
                (prismMap n p.2)))))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun p hp => (p.2.pred (by
        have hlt := (Finset.mem_filter.mp hp).2
        intro h0; rw [h0] at hlt; exact Fin.not_lt_zero _ hlt),
       ⟨p.1.1, by
        have hlt := (Finset.mem_filter.mp hp).2
        simp only [Fin.lt_def, Fin.val_succ] at hlt; omega⟩))
      ?_ ?_ ?_ ?_
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      simp only [Fin.lt_def, Fin.val_succ] at hlt
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [Q, Fin.val_pred]; omega
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1 = p₂.1 := Fin.ext (congrArg (fun q : Fin (n + 2) × Fin (n + 1) => q.2.1) heq)
      have h2 : p₁.2 = p₂.2 := by
        have hs := congrArg Fin.succ (congrArg Prod.fst heq)
        simpa [Fin.succ_pred] using hs
      exact Prod.ext h1 h2
    · intro q hq
      have hQq : ¬ q.1.1 ≤ q.2.1 := (Finset.mem_filter.mp hq).2
      refine ⟨(q.2.castSucc, q.1.succ), ?_, ?_⟩
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega
      · apply Prod.ext <;> apply Fin.ext <;> simp
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      have hp2_ne : p.2 ≠ 0 := fun h0 => by rw [h0] at hlt; exact Fin.not_lt_zero _ hlt
      set r : Fin (n + 2) := p.2.pred hp2_ne
      set i : Fin (n + 1) := ⟨p.1.1, by simp only [Fin.lt_def, Fin.val_succ] at hlt; omega⟩
      have hp2_eq : p.2 = r.succ := (Fin.succ_pred p.2 hp2_ne).symm
      have hp1_eq : p.1 = i.castSucc := Fin.ext rfl
      have hilt : i.1 < r.1 := by
        simp only [Fin.lt_def, Fin.val_succ] at hlt
        simp only [r, i, Fin.val_pred]; omega
      simp only [G, hp1_eq, hp2_eq, prismMap_face_gt hilt, Fin.val_succ, Fin.val_castSucc]
      rw [show i.1 + (r.1 + 1) = (r.1 + i.1) + 1 by omega, pow_succ]
      ring
  rw [hPδ, hpart, hDiag, hBelow, hAbove, hδP,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ Q]
  ring

/-- Homotopic continuous maps induce identical maps on singular cohomology. -/
lemma cohomologyMap_eq_of_homotopic (k : Type*) [CommRing k]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f₀ f₁ : C(X, Y)} (h : ContinuousMap.Homotopic f₀ f₁) (n : ℕ) :
    cohomologyMap k f₀ n = cohomologyMap k f₁ n := by
  obtain ⟨H⟩ := h
  apply LinearMap.ext; intro x
  induction x using Submodule.Quotient.induction_on with
  | H α =>
  symm
  change cohomologyMk X k n (cocyclePullback k f₁ n α) =
    cohomologyMk X k n (cocyclePullback k f₀ n α)
  rw [cohomologyMk_eq_iff]
  cases n with
  | zero =>
    have h0 := prismOp_zero_coboundary k H α.1
    rw [α.2] at h0
    have hz : prismOp k H 0 0 = 0 := by ext σ; simp [prismOp]
    rw [hz] at h0
    exact h0.symm
  | succ m =>
    have hs := prismOp_succ_homotopy k H m α.1
    rw [α.2] at hs
    have hz : prismOp k H (m + 1) 0 = 0 := by ext σ; simp [prismOp]
    rw [hz, add_zero] at hs
    exact ⟨prismOp k H m α.1, hs⟩

noncomputable def cohomologyEquivOfHomotopyEquiv (k : Type*) [CommRing k]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    SingCohomology Y k n ≃ₗ[k] SingCohomology X k n :=
  LinearEquiv.ofLinearMap (cohomologyMap k e.toFun n) (cohomologyMap k e.invFun n)
    (by rw [← cohomologyMap_comp, cohomologyMap_eq_of_homotopic k e.left_inv, cohomologyMap_id])
    (by rw [← cohomologyMap_comp, cohomologyMap_eq_of_homotopic k e.right_inv, cohomologyMap_id])

/-- For `PUnit`, positive-degree singular cohomology vanishes. -/
lemma singCohomology_punit_succ (k : Type*) [CommRing k] (n : ℕ) :
    Subsingleton (SingCohomology PUnit k (n + 1)) := by
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H α =>
    induction y using Submodule.Quotient.induction_on with
    | H β =>
      have hzero : ∀ γ : cocycles PUnit k (n + 1), cohomologyMk PUnit k (n + 1) γ = 0 := by
        intro γ
        rw [cohomologyMk_eq_zero_iff]
        have huniq : ∀ m (σ₁ σ₂ : SingSimplex PUnit m), σ₁ = σ₂ := fun m σ₁ σ₂ => by
          apply ContinuousMap.ext; intro t; rfl
        have hsum_alt : ∀ r : ℕ, ∑ i : Fin (r + 1), (-1 : k) ^ (i : ℕ) =
          if Even r then 1 else 0 := by
          intro r
          induction r with
          | zero => simp
          | succ m ih =>
            rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc]; rw [ih]
            by_cases hm : Even m
            · have hodd : ¬ Even (m + 1) := by
                rcases hm with ⟨t, rfl⟩; intro ⟨s, hs⟩; omega
              simp only [hm, ↓reduceIte, hodd, Fin.val_last]
              rcases hm with ⟨t, rfl⟩
              rw [show t + t + 1 = 2 * t + 1 by omega, pow_succ, pow_mul]
              norm_num
            · have hev : Even (m + 1) := by
                rw [Nat.not_even_iff_odd] at hm; rcases hm with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩
              simp only [hm, ↓reduceIte, hev, Fin.val_last, zero_add]
              rcases hev with ⟨t, ht⟩
              rw [ht, show t + t = 2 * t by omega, pow_mul]
              norm_num
        by_cases hn : Even n
        · -- `δ^n` multiplies by `∑_{i < n+2} (-1)^i = 0`? Wait: `Fin (n + 2)` has `r = n + 1`!
          -- When `n` is EVEN, `n + 1` is ODD so `δ^n = 0` and `δ^{n+1} = 1`!
          -- Since `γ ∈ ker δ^{n+1}`, `γ = 0`!
          have hγ0 : γ.1 = 0 := by
            ext σ
            have hδ := congrFun γ.2 (ContinuousMap.const _ PUnit.unit)
            rw [coboundary_apply] at hδ
            have hconst : ∑ i : Fin (n + 3), (-1 : k) ^ (i : ℕ) *
                γ.1 ((ContinuousMap.const _ PUnit.unit).comp (faceMap (n + 1) i)) =
                (∑ i : Fin (n + 3), (-1 : k) ^ (i : ℕ)) * γ.1 σ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [huniq (n + 1) ((ContinuousMap.const _ PUnit.unit).comp (faceMap (n + 1) i)) σ]
            rw [hconst, hsum_alt (n + 2)] at hδ
            have hev2 : Even (n + 2) := by rcases hn with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩
            simpa [hev2] using hδ
          refine ⟨0, ?_⟩
          rw [map_zero, hγ0]
        · -- When `n` is ODD, `n + 1` is EVEN so `δ^n = id`, hence `δ^n (const (γ σ₀)) = γ`!
          let σ₀ : SingSimplex PUnit (n + 1) := ContinuousMap.const _ PUnit.unit
          refine ⟨fun _ => γ.1 σ₀, ?_⟩
          ext σ
          rw [coboundary_apply]
          have hconst : ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) * γ.1 σ₀ =
              (∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ)) * γ.1 σ₀ := by
            rw [Finset.sum_mul]
          rw [hconst, hsum_alt (n + 1)]
          have hev1 : Even (n + 1) := by
            rw [Nat.not_even_iff_odd] at hn; rcases hn with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩
          simp [hev1, huniq (n + 1) σ₀ σ]
      change cohomologyMk PUnit k (n + 1) α = cohomologyMk PUnit k (n + 1) β
      rw [hzero α, hzero β]

lemma singCohomology_contractible_succ (k : Type*) [CommRing k]
    {X : Type*} [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) :
    Subsingleton (SingCohomology X k (n + 1)) := by
  obtain ⟨x₀, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).mp inferInstance
  let e : ContinuousMap.HomotopyEquiv X PUnit.{1} :=
    { toFun := ContinuousMap.const X PUnit.unit
      invFun := ContinuousMap.const PUnit.{1} x₀
      left_inv := ⟨H.symm⟩
      right_inv := by
        have : (ContinuousMap.const X PUnit.unit).comp (ContinuousMap.const PUnit.{1} x₀) =
            ContinuousMap.id PUnit.{1} := by ext ⟨⟩
        rw [this] }
  have : Subsingleton (SingCohomology PUnit.{1} k (n + 1)) := singCohomology_punit_succ k n
  exact (cohomologyEquivOfHomotopyEquiv k e (n + 1)).symm.injective.subsingleton

/-- Evaluation of a 0-cocycle at a point `x : X` (constant on path components!). -/
noncomputable def evalZeroSimplex {X : Type*} [TopologicalSpace X] (x : X) : SingSimplex X 0 :=
  ContinuousMap.const _ x

lemma cocycle_zero_eq_of_joined {X : Type*} [TopologicalSpace X] (k : Type*) [CommRing k]
    (α : cocycles X k 0) {x y : X} (h : Joined x y) :
    α.1 (evalZeroSimplex x) = α.1 (evalZeroSimplex y) := by
  obtain ⟨γ⟩ := h
  let σ : SingSimplex X 1 := γ.toContinuousMap.comp
    ((stdSimplexHomeomorphUnitInterval : C(stdSimplex ℝ (Fin 2), unitInterval)))
  have hδ := congrFun α.2 σ
  rw [coboundary_apply, Fin.sum_univ_two] at hδ
  have hf0 : σ.comp (faceMap 0 0) = evalZeroSimplex y := by
    ext t
    have ht : (faceMap 0 0 t) = stdSimplex.vertex 1 := by
      apply stdSimplex.ext; ext i
      have ht0 : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
      rw [ht0]
      change (stdSimplex.map (0 : Fin 2).succAbove (stdSimplex.vertex 0)) i = _
      rw [stdSimplex.map_vertex]; rfl
    change γ (stdSimplexHomeomorphUnitInterval (faceMap 0 0 t)) = y
    rw [ht, stdSimplexHomeomorphUnitInterval_one, γ.target]
  have hf1 : σ.comp (faceMap 0 1) = evalZeroSimplex x := by
    ext t
    have ht : (faceMap 0 1 t) = stdSimplex.vertex 0 := by
      apply stdSimplex.ext; ext i
      have ht0 : t = stdSimplex.vertex 0 := Subsingleton.elim _ _
      rw [ht0]
      change (stdSimplex.map (1 : Fin 2).succAbove (stdSimplex.vertex 0)) i = _
      rw [stdSimplex.map_vertex]; rfl
    change γ (stdSimplexHomeomorphUnitInterval (faceMap 0 1 t)) = x
    rw [ht, stdSimplexHomeomorphUnitInterval_zero, γ.source]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, hf0, hf1,
    Pi.zero_apply] at hδ
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hδ)).symm

/-- For a path-connected space `X`, `H^0(X; k) ≃ₗ[k] k` via evaluation at any point `x₀`. -/
noncomputable def singCohomologyZeroEquivOfPathConnected {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] (k : Type*) [CommRing k] (x₀ : X) :
    SingCohomology X k 0 ≃ₗ[k] k :=
  let toF : SingCohomology X k 0 →ₗ[k] k :=
    Submodule.liftQ _
      { toFun := fun α => α.1 (evalZeroSimplex x₀)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (fun α hα => by
        have h0 : α.1 = 0 := hα
        simp [h0])
  let invF : k →ₗ[k] SingCohomology X k 0 :=
    { toFun := fun c => cohomologyMk X k 0 ⟨fun _ => c, by
        ext σ; rw [coboundary_apply, Fin.sum_univ_two]; simp⟩
      map_add' := fun c₁ c₂ => by
        rw [← map_add]; congr 1
      map_smul' := fun r c => by
        rw [← map_smul]; congr 1 }
  LinearEquiv.ofLinearMap toF invF
    (by apply LinearMap.ext; intro c; rfl)
    (by
      apply LinearMap.ext; intro x
      induction x using Submodule.Quotient.induction_on with
      | H α =>
      change cohomologyMk X k 0 ⟨fun _ => α.1 (evalZeroSimplex x₀), _⟩ = cohomologyMk X k 0 α
      congr 1; apply Subtype.ext; ext σ
      have hσ : σ = evalZeroSimplex (σ (stdSimplex.vertex 0)) := by
        apply ContinuousMap.ext; intro t
        exact congrArg σ (Subsingleton.elim t (stdSimplex.vertex 0))
      rw [hσ]
      exact cocycle_zero_eq_of_joined k α (PathConnectedSpace.joined x₀ _))

lemma cohomologyMap_zero_eq_of_pathConnected (k : Type*) [CommRing k]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [PathConnectedSpace Y]
    (f₀ f₁ : C(X, Y)) :
    cohomologyMap k f₀ 0 = cohomologyMap k f₁ 0 := by
  apply LinearMap.ext; intro x
  induction x using Submodule.Quotient.induction_on with
  | H α =>
  change cohomologyMk X k 0 (cocyclePullback k f₀ 0 α) =
    cohomologyMk X k 0 (cocyclePullback k f₁ 0 α)
  congr 1; apply Subtype.ext; ext σ
  have h0 : f₀.comp σ = evalZeroSimplex (f₀ (σ (stdSimplex.vertex 0))) := by
    apply ContinuousMap.ext; intro t
    exact congrArg (f₀.comp σ) (Subsingleton.elim t (stdSimplex.vertex 0))
  have h1 : f₁.comp σ = evalZeroSimplex (f₁ (σ (stdSimplex.vertex 0))) := by
    apply ContinuousMap.ext; intro t
    exact congrArg (f₁.comp σ) (Subsingleton.elim t (stdSimplex.vertex 0))
  change α.1 (f₀.comp σ) = α.1 (f₁.comp σ)
  rw [h0, h1]
  exact cocycle_zero_eq_of_joined k α (PathConnectedSpace.joined _ _)

/-- Discrete 2-point space `Bool`: `H^{n+1}(Bool; k) = 0`. -/
lemma singCohomology_bool_succ (k : Type*) [CommRing k] (n : ℕ) :
    Subsingleton (SingCohomology Bool k (n + 1)) := by
  have hconst_simp : ∀ m (σ : SingSimplex Bool m),
      σ = ContinuousMap.const _ (σ (stdSimplex.vertex 0)) := by
    intro m σ
    apply ContinuousMap.ext; intro t
    let b := σ (stdSimplex.vertex 0)
    have hclopen : IsClopen (σ ⁻¹' {b}) :=
      ⟨(isClosed_discrete {b}).preimage σ.continuous, (isOpen_discrete {b}).preimage σ.continuous⟩
    have hne : (σ ⁻¹' {b}).Nonempty := ⟨stdSimplex.vertex 0, rfl⟩
    have huniv : σ ⁻¹' {b} = Set.univ :=
      (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
    have ht : t ∈ σ ⁻¹' {b} := huniv.symm ▸ Set.mem_univ t
    exact ht
  let ιF : C(PUnit.{1}, Bool) := ContinuousMap.const _ false
  let ιT : C(PUnit.{1}, Bool) := ContinuousMap.const _ true
  have : Subsingleton (SingCohomology PUnit.{1} k (n + 1)) := singCohomology_punit_succ k n
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H α =>
    induction y using Submodule.Quotient.induction_on with
    | H β =>
      have hzero : ∀ γ : cocycles Bool k (n + 1), cohomologyMk Bool k (n + 1) γ = 0 := by
        intro γ
        have hF : cohomologyMk PUnit.{1} k (n + 1) (cocyclePullback k ιF (n + 1) γ) = 0 :=
          Subsingleton.elim _ _
        have hT : cohomologyMk PUnit.{1} k (n + 1) (cocyclePullback k ιT (n + 1) γ) = 0 :=
          Subsingleton.elim _ _
        rw [cohomologyMk_eq_zero_iff] at hF hT ⊢
        obtain ⟨ηF, hηF⟩ := hF
        obtain ⟨ηT, hηT⟩ := hT
        refine ⟨fun τ => if τ (stdSimplex.vertex 0) then ηT (ContinuousMap.const _ PUnit.unit)
          else ηF (ContinuousMap.const _ PUnit.unit), ?_⟩
        ext σ
        rw [coboundary_apply]
        have hσ := hconst_simp (n + 1) σ
        cases hb : σ (stdSimplex.vertex 0)
        · have hσF : σ = ιF.comp (ContinuousMap.const _ PUnit.unit) := by
            apply ContinuousMap.ext; intro t; rw [hσ]; simp [ιF, hb]
          have hval := congrFun hηF (ContinuousMap.const _ PUnit.unit)
          rw [coboundary_apply] at hval
          have hfeq : ∀ i : Fin (n + 2), (σ.comp (faceMap n i)) (stdSimplex.vertex 0) = false := by
            intro i; change σ (faceMap n i (stdSimplex.vertex 0)) = false
            rw [hσ]; simp [hb]
          have hsum : ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) *
              (if (σ.comp (faceMap n i)) (stdSimplex.vertex 0) then
                ηT (ContinuousMap.const _ PUnit.unit)
              else ηF (ContinuousMap.const _ PUnit.unit)) =
              ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) * ηF (ContinuousMap.const _ PUnit.unit) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hfeq i]; rfl
          rw [hsum, hσF]
          exact hval
        · have hσT : σ = ιT.comp (ContinuousMap.const _ PUnit.unit) := by
            apply ContinuousMap.ext; intro t; rw [hσ]; simp [ιT, hb]
          have hval := congrFun hηT (ContinuousMap.const _ PUnit.unit)
          rw [coboundary_apply] at hval
          have hfeq : ∀ i : Fin (n + 2), (σ.comp (faceMap n i)) (stdSimplex.vertex 0) = true := by
            intro i; change σ (faceMap n i (stdSimplex.vertex 0)) = true
            rw [hσ]; simp [hb]
          have hsum : ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) *
              (if (σ.comp (faceMap n i)) (stdSimplex.vertex 0) then
                ηT (ContinuousMap.const _ PUnit.unit)
              else ηF (ContinuousMap.const _ PUnit.unit)) =
              ∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) * ηT (ContinuousMap.const _ PUnit.unit) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hfeq i]; rfl
          rw [hsum, hσT]
          exact hval
      change cohomologyMk Bool k (n + 1) α = cohomologyMk Bool k (n + 1) β
      rw [hzero α, hzero β]

noncomputable def singCohomologyBoolZeroEquiv (k : Type*) [CommRing k] :
    SingCohomology Bool k 0 ≃ₗ[k] k × k :=
  let toF : SingCohomology Bool k 0 →ₗ[k] k × k :=
    Submodule.liftQ _
      { toFun := fun α => (α.1 (evalZeroSimplex false), α.1 (evalZeroSimplex true))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (fun α hα => by have h0 : α.1 = 0 := hα; simp [h0])
  let boolCocycle : k × k → cocycles Bool k 0 := fun c =>
    ⟨fun σ => if σ (stdSimplex.vertex 0) then c.2 else c.1, by
          ext σ; rw [coboundary_apply, Fin.sum_univ_two]
          let b := σ (faceMap 0 1 (stdSimplex.vertex 0))
          have hclopen : IsClopen (σ ⁻¹' {b}) :=
            ⟨(isClosed_discrete {b}).preimage σ.continuous,
             (isOpen_discrete {b}).preimage σ.continuous⟩
          have hne : (σ ⁻¹' {b}).Nonempty := ⟨faceMap 0 1 (stdSimplex.vertex 0), rfl⟩
          have huniv : σ ⁻¹' {b} = Set.univ :=
            (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
          have hconst : σ (faceMap 0 0 (stdSimplex.vertex 0)) = b := by
            have hm : faceMap 0 0 (stdSimplex.vertex 0) ∈ σ ⁻¹' {b} := by
              rw [huniv]; exact Set.mem_univ _
            exact hm
          change (-1 : k) ^ 0 * (if σ (faceMap 0 0 (stdSimplex.vertex 0)) then c.2 else c.1) +
            (-1 : k) ^ 1 * (if σ (faceMap 0 1 (stdSimplex.vertex 0)) then c.2 else c.1) = 0
          rw [hconst]; ring⟩
  let invF : k × k →ₗ[k] SingCohomology Bool k 0 :=
    { toFun := fun c => cohomologyMk Bool k 0 (boolCocycle c)
      map_add' := fun c₁ c₂ => by
        rw [← map_add]; congr 1; apply Subtype.ext; funext σ
        change (if σ (stdSimplex.vertex 0) then c₁.2 + c₂.2 else c₁.1 + c₂.1) =
          (if σ (stdSimplex.vertex 0) then c₁.2 else c₁.1) +
          (if σ (stdSimplex.vertex 0) then c₂.2 else c₂.1)
        cases σ (stdSimplex.vertex 0) <;> rfl
      map_smul' := fun r c => by
        rw [← map_smul]; congr 1; apply Subtype.ext; funext σ
        change (if σ (stdSimplex.vertex 0) then r * c.2 else r * c.1) =
          r * (if σ (stdSimplex.vertex 0) then c.2 else c.1)
        cases σ (stdSimplex.vertex 0) <;> rfl }
  have hto_mk : ∀ α : cocycles Bool k 0,
      toF (cohomologyMk Bool k 0 α) = (α.1 (evalZeroSimplex false), α.1 (evalZeroSimplex true)) :=
    fun _ => rfl
  LinearEquiv.ofLinearMap toF invF
    (by
      apply LinearMap.ext; rintro ⟨a, b⟩
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      change toF (cohomologyMk Bool k 0 (boolCocycle (a, b))) = (a, b)
      rw [hto_mk]; rfl)
    (by
      apply LinearMap.ext; intro x
      induction x using Submodule.Quotient.induction_on with
      | H α =>
      change cohomologyMk Bool k 0 (boolCocycle (toF (cohomologyMk Bool k 0 α))) =
        cohomologyMk Bool k 0 α
      rw [hto_mk]
      congr 1; apply Subtype.ext; funext σ
      have hσ : σ = evalZeroSimplex (σ (stdSimplex.vertex 0)) := by
        apply ContinuousMap.ext; intro t
        exact congrArg σ (Subsingleton.elim t (stdSimplex.vertex 0))
      change (if σ (stdSimplex.vertex 0) then α.1 (evalZeroSimplex true)
        else α.1 (evalZeroSimplex false)) = α.1 σ
      cases hb : σ (stdSimplex.vertex 0)
      · rw [hσ, hb]; rfl
      · rw [hσ, hb]; rfl)

/-- `IsSplitSurjectiveGradedRingMap` holds whenever `E` is contractible (split by constant map!). -/
lemma isSplitSurjectiveGradedRingMap_of_contractible (k : Type*) [CommRing k]
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [ContractibleSpace E]
    (p : C(E, B)) :
    IsSplitSurjectiveGradedRingMap k p := by
  obtain ⟨e₀, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic E).mp inferInstance
  let c : C(B, E) := ContinuousMap.const B e₀
  refine ⟨fun n => cohomologyMap k c n, ?_, ?_, ?_⟩
  · intro n x
    have hcomp : ContinuousMap.Homotopic (c.comp p) (ContinuousMap.id E) := ⟨H.symm⟩
    have h := cohomologyMap_eq_of_homotopic k hcomp n
    rw [cohomologyMap_comp, cohomologyMap_id] at h
    exact LinearMap.congr_fun h x
  · intro uE uB huE huB
    change cohomologyMk B k 0 (cocyclePullback k c 0 uE) = cohomologyMk B k 0 uB
    congr 1; apply Subtype.ext; ext σ
    change uE.1 (c.comp σ) = uB.1 σ
    rw [huE, huB]
  · intro m n α β α' β' γ γ' hα' hβ' hγ hγ'
    have hsub : ∀ r, Subsingleton (SingCohomology E k (r + 1)) :=
      fun r => singCohomology_contractible_succ k r
    cases n with
    | zero =>
      cases m with
      | zero =>
        have hαeq : α'.1 = cochainPullback k c 0 α.1 := by
          have := (cohomologyMk_eq_iff B k 0 α' (cocyclePullback k c 0 α)).mp hα'
          exact sub_eq_zero.mp this
        have hβeq : β'.1 = cochainPullback k c 0 β.1 := by
          have := (cohomologyMk_eq_iff B k 0 β' (cocyclePullback k c 0 β)).mp hβ'
          exact sub_eq_zero.mp this
        change cohomologyMk B k 0 (cocyclePullback k c 0 γ) = cohomologyMk B k 0 γ'
        congr 1; apply Subtype.ext; ext σ
        change γ.1 (c.comp σ) = γ'.1 σ
        rw [hγ, hγ', hαeq, hβeq]
        rfl
      | succ r =>
        have : Subsingleton (SingCohomology E k (r + 1)) := hsub r
        have hγ0 : cohomologyMk E k ((r + 1) + 0) γ = 0 := Subsingleton.elim _ _
        have hα0 : cohomologyMk E k (r + 1) α = 0 := Subsingleton.elim _ _
        rw [hγ0, map_zero]
        rw [hα0, map_zero] at hα'
        obtain ⟨η, hη⟩ := (cohomologyMk_eq_zero_iff B k (r + 1) α').mp hα'
        symm
        rw [cohomologyMk_eq_zero_iff, hγ']
        refine ⟨cochainCup k r 0 η β'.1, ?_⟩
        change coboundary B k (r + 0) (cochainCup k r 0 η β'.1) = cochainCup k (r + 1) 0 α'.1 β'.1
        rw [coboundary_cochainCup_zero_right k r η β', hη]
    | succ s =>
      have : Subsingleton (SingCohomology E k (m + s + 1)) := hsub (m + s)
      have : Subsingleton (SingCohomology E k (s + 1)) := hsub s
      have hγ0 : cohomologyMk E k (m + (s + 1)) γ = 0 := Subsingleton.elim _ _
      have hβ0 : cohomologyMk E k (s + 1) β = 0 := Subsingleton.elim _ _
      rw [hγ0, map_zero]
      rw [hβ0, map_zero] at hβ'
      obtain ⟨ζ, hζ⟩ := (cohomologyMk_eq_zero_iff B k (s + 1) β').mp hβ'
      symm
      rw [cohomologyMk_eq_zero_iff, hγ']
      refine ⟨((-1 : k) ^ m) • cochainCup k m s α'.1 ζ, ?_⟩
      rw [map_smul]
      change ((-1 : k) ^ m) • coboundary B k (m + s) (cochainCup k m s α'.1 ζ) =
        cochainCup k m (s + 1) α'.1 β'.1
      rw [coboundary_cochainCup_of_cocycle_left k m s α' ζ, hζ, smul_smul, ← pow_add,
        show m + m = 2 * m by omega, pow_mul]
      norm_num


/-! ### Section 3: Affine Barycentric Subdivision, Small Simplices, and Mayer-Vietoris -/

/-- Singular `n`-chains with `ℤ` coefficients. -/
abbrev SingChain (X : Type*) [TopologicalSpace X] (n : ℕ) : Type _ :=
  SingSimplex X n →₀ ℤ

private noncomputable def finsuppLift {α N : Type*} [AddCommGroup N] (f : α → N) :
    (α →₀ ℤ) →ₗ[ℤ] N :=
  Finsupp.lsum ℤ fun a => LinearMap.toSpanSingleton ℤ N (f a)

private lemma finsuppLift_single {α N : Type*} [AddCommGroup N] (f : α → N) (a : α) (r : ℤ) :
    finsuppLift f (Finsupp.single a r) = r • f a := by
  simp [finsuppLift, LinearMap.toSpanSingleton_apply]

/-- Singular chain boundary map `∂_n : C_{n+1}(X) →ₗ[ℤ] C_n(X)`. -/
noncomputable def chainBoundary (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SingChain X (n + 1) →ₗ[ℤ] SingChain X n :=
  finsuppLift fun σ =>
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
      Finsupp.single (σ.comp (faceMap n i)) (1 : ℤ)

/-- Pushforward of singular chains along a continuous map `f : C(X, Y)`. -/
noncomputable def chainMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) : SingChain X n →ₗ[ℤ] SingChain Y n :=
  finsuppLift fun σ => Finsupp.single (f.comp σ) (1 : ℤ)

/-- Evaluation pairing `⟨α, c⟩` between a `k`-cochain `α` and a `ℤ`-chain `c`. -/
noncomputable def evalCochain {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    {n : ℕ} (α : SingSimplex X n → k) (c : SingChain X n) : k :=
  c.sum fun σ r => (r : k) * α σ

private lemma evalCochain_single {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    {n : ℕ} (α : SingSimplex X n → k) (σ : SingSimplex X n) (r : ℤ) :
    evalCochain α (Finsupp.single σ r) = (r : k) * α σ := by
  simp [evalCochain]

private lemma evalCochain_add {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    {n : ℕ} (α : SingSimplex X n → k) (c₁ c₂ : SingChain X n) :
    evalCochain α (c₁ + c₂) = evalCochain α c₁ + evalCochain α c₂ := by
  unfold evalCochain
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

private lemma evalCochain_sub {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    {n : ℕ} (α : SingSimplex X n → k) (c₁ c₂ : SingChain X n) :
    evalCochain α (c₁ - c₂) = evalCochain α c₁ - evalCochain α c₂ := by
  have := evalCochain_add α (c₁ - c₂) c₂
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

private lemma evalCochain_smul {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    {n : ℕ} (α : SingSimplex X n → k) (r : ℤ) (c : SingChain X n) :
    evalCochain α (r • c) = (r : k) * evalCochain α c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [evalCochain]
  | add c₁ c₂ ih₁ ih₂ =>
    rw [smul_add, evalCochain_add, evalCochain_add, ih₁, ih₂, mul_add]
  | single σ a =>
    rw [Finsupp.smul_single, evalCochain_single, evalCochain_single]
    simp [mul_assoc]

private lemma evalCochain_sum {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    {n : ℕ} {ι : Type*} (s : Finset ι) (α : SingSimplex X n → k) (f : ι → SingChain X n) :
    evalCochain α (∑ i ∈ s, f i) = ∑ i ∈ s, evalCochain α (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalCochain]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, evalCochain_add, ih]

private lemma evalCochain_coboundary {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    (n : ℕ) (α : SingSimplex X n → k) (c : SingChain X (n + 1)) :
    evalCochain (coboundary X k n α) c = evalCochain α (chainBoundary X n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [evalCochain]
  | add c₁ c₂ ih₁ ih₂ =>
    rw [evalCochain_add, map_add, evalCochain_add, ih₁, ih₂]
  | single σ r =>
    rw [evalCochain_single, coboundary_apply, chainBoundary, finsuppLift_single,
      evalCochain_smul, evalCochain_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalCochain_smul, evalCochain_single]
    push_cast; ring

private lemma chainMap_comp_boundary {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (c : SingChain X (n + 1)) :
    chainMap f n (chainBoundary X n c) = chainBoundary Y n (chainMap f (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single σ r =>
    simp only [chainBoundary, chainMap, finsuppLift_single, map_smul, map_sum, one_smul]
    congr 1

private lemma chainMap_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) (n : ℕ) (c : SingChain X n) :
    chainMap (g.comp f) n c = chainMap g n (chainMap f n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single σ r => simp [chainMap, finsuppLift_single]

/-! #### Affine simplices in `Δ^m = stdSimplex ℝ (Fin (m + 1))` -/

abbrev AffSimplex (m n : ℕ) : Type := Fin (n + 1) → stdSimplex ℝ (Fin (m + 1))
abbrev AffChain (m n : ℕ) : Type := AffSimplex m n →₀ ℤ

private noncomputable def affToSing {m n : ℕ} (v : AffSimplex m n) :
    SingSimplex (stdSimplex ℝ (Fin (m + 1))) n :=
  ⟨fun t =>
    ⟨fun r => ∑ j : Fin (n + 1), t j * v j r,
      ⟨fun r => Finset.sum_nonneg fun j _ =>
          mul_nonneg (stdSimplex.zero_le t j) (stdSimplex.zero_le (v j) r),
       by
         rw [Finset.sum_comm]
         have h1 : ∀ j : Fin (n + 1), ∑ r : Fin (m + 1), t j * v j r = t j := fun j => by
           rw [← Finset.mul_sum, stdSimplex.sum_eq_one, mul_one]
         simp_rw [h1]
         exact stdSimplex.sum_eq_one t⟩⟩,
    Continuous.subtype_mk
      (continuous_pi fun r =>
        continuous_finsetSum _ fun j _ =>
          ((continuous_apply j).comp continuous_subtype_val).mul continuous_const) _⟩

private noncomputable def affFace {m n : ℕ} (i : Fin (n + 2)) (v : AffSimplex m (n + 1)) :
    AffSimplex m n :=
  v ∘ i.succAbove

private lemma affToSing_comp_faceMap {m n : ℕ} (i : Fin (n + 2)) (v : AffSimplex m (n + 1)) :
    (affToSing v).comp (faceMap n i) = affToSing (affFace i v) := by
  apply ContinuousMap.ext; intro t
  apply stdSimplex.ext; funext r
  change ∑ j : Fin (n + 2), (stdSimplex.map i.succAbove t) j * v j r =
    ∑ s : Fin (n + 1), t s * v (i.succAbove s) r
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact Sigma.ext (by rw [← hp₁, ← hp₂, heq]) (heq_of_eq heq)
  · intro s _
    refine ⟨⟨i.succAbove s, s⟩, ?_, rfl⟩
    simp
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp]

private lemma affToSing_comp_affToSing {m n p : ℕ} (v : AffSimplex m n) (w : AffSimplex n p) :
    (affToSing v).comp (affToSing w) = affToSing (fun j => affToSing v (w j)) := by
  apply ContinuousMap.ext; intro t
  apply stdSimplex.ext; funext r
  change ∑ i : Fin (n + 1), (∑ j : Fin (p + 1), t j * w j i) * v i r =
    ∑ j : Fin (p + 1), t j * (∑ i : Fin (n + 1), w j i * v i r)
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private lemma affToSing_vertex (n : ℕ) :
    affToSing (stdSimplex.vertex (S := ℝ) (X := Fin (n + 1))) = ContinuousMap.id _ := by
  apply ContinuousMap.ext; intro t
  apply stdSimplex.ext; funext r
  change ∑ j : Fin (n + 1), t j * (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) r = t r
  simp [Pi.single_apply]

private noncomputable def evalAff (m n : ℕ) :
    AffChain m n →ₗ[ℤ] SingChain (stdSimplex ℝ (Fin (m + 1))) n :=
  finsuppLift fun v => Finsupp.single (affToSing v) (1 : ℤ)

private noncomputable def affBoundary (m n : ℕ) : AffChain m (n + 1) →ₗ[ℤ] AffChain m n :=
  finsuppLift fun v =>
    ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (affFace i v) (1 : ℤ)

private lemma evalAff_boundary (m n : ℕ) (c : AffChain m (n + 1)) :
    evalAff m n (affBoundary m n c) =
      chainBoundary (stdSimplex ℝ (Fin (m + 1))) n (evalAff m (n + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single v r =>
    simp only [affBoundary, evalAff, chainBoundary, finsuppLift_single, map_smul, map_sum, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [affToSing_comp_faceMap]

private noncomputable def affAug (m : ℕ) : AffChain m 0 →ₗ[ℤ] ℤ :=
  finsuppLift fun _ => (1 : ℤ)

private lemma affAug_boundary (m : ℕ) (c : AffChain m 1) :
    affAug m (affBoundary m 0 c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single v r =>
    simp [affBoundary, affAug, finsuppLift_single, Fin.sum_univ_two]

private noncomputable def affCone (m n : ℕ) (b : stdSimplex ℝ (Fin (m + 1))) :
    AffChain m n →ₗ[ℤ] AffChain m (n + 1) :=
  finsuppLift fun v => Finsupp.single (Fin.cons b v) (1 : ℤ)

private lemma affBoundary_affCone_zero (m : ℕ) (b : stdSimplex ℝ (Fin (m + 1)))
    (c : AffChain m 0) :
    affBoundary m 0 (affCone m 0 b c) =
      c - (affAug m c) • Finsupp.single (fun _ : Fin 1 => b) (1 : ℤ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂, add_smul]
    abel
  | single v r =>
    simp only [affCone, affBoundary, affAug, finsuppLift_single, map_smul, one_smul,
      smul_eq_mul, mul_one]
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, smul_add, smul_neg]
    have h0 : affFace (0 : Fin 2) (Fin.cons b v) = v := by
      funext j; fin_cases j; rfl
    have h1 : affFace (1 : Fin 2) (Fin.cons b v) = fun _ => b := by
      funext j; fin_cases j; rfl
    rw [h0, h1, Finsupp.smul_single, smul_eq_mul, mul_one, sub_eq_add_neg]

private lemma affBoundary_affCone_succ (m n : ℕ) (b : stdSimplex ℝ (Fin (m + 1)))
    (c : AffChain m (n + 1)) :
    affBoundary m (n + 1) (affCone m (n + 1) b c) =
      c - affCone m n b (affBoundary m n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]; abel
  | single v r =>
    simp only [affCone, affBoundary, finsuppLift_single, map_smul, one_smul, map_sum]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ', neg_one_mul, neg_smul,
      Finset.sum_neg_distrib, smul_add, smul_neg, sub_eq_add_neg]
    have h0 : affFace (0 : Fin (n + 3)) (Fin.cons b v) = v := by
      funext j; simp [affFace, Fin.succAbove_zero]
    have hsum : (∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
        Finsupp.single (affFace j.succ (Fin.cons b v)) (1 : ℤ)) =
        ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          Finsupp.single (Fin.cons b (affFace j v)) (1 : ℤ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : affFace j.succ (Fin.cons b v) = Fin.cons b (affFace j v) := by
        funext s
        refine Fin.cases ?_ ?_ s
        · simp [affFace]
        · intro t
          simp only [affFace, Function.comp_apply, Fin.cons_succ]
          by_cases h : t.castSucc < j
          · rw [Fin.succAbove_of_castSucc_lt j t h,
              Fin.succAbove_of_castSucc_lt j.succ t.succ (by
                simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h ⊢; omega)]
            rfl
          · have hle : j ≤ t.castSucc := not_lt.mp h
            rw [Fin.succAbove_of_le_castSucc j t hle,
              Fin.succAbove_of_le_castSucc j.succ t.succ (by
                simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hle ⊢; omega)]
            rfl
      rw [hj]
    rw [h0, hsum, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma affBoundary_affBoundary (m n : ℕ) (c : AffChain m (n + 2)) :
    affBoundary m n (affBoundary m (n + 1) c) = 0 := by
  have hsucc : ∀ {i j : Fin (n + 2)}, i ≤ j →
      ∀ v : AffSimplex m (n + 2), affFace i (affFace j.succ v) =
        affFace j (affFace i.castSucc v) := by
    intro i j hij v
    funext r
    simp only [affFace, Function.comp_apply]
    congr 1
    apply Fin.ext
    have h : (i : ℕ) ≤ (j : ℕ) := hij
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> simp_all <;> omega
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single v r =>
    simp only [affBoundary, finsuppLift_single, map_smul, map_sum, one_smul]
    suffices h0 : ∑ a : Fin (n + 3),
        ((-1 : ℤ) ^ (a : ℕ)) • (∑ b : Fin (n + 2),
          ((-1 : ℤ) ^ (b : ℕ)) • Finsupp.single (affFace b (affFace a v)) (1 : ℤ)) = 0 by
      rw [h0, smul_zero]
    have h1 : ∀ a : Fin (n + 3),
        ((-1 : ℤ) ^ (a : ℕ)) • (∑ b : Fin (n + 2),
          ((-1 : ℤ) ^ (b : ℕ)) • Finsupp.single (affFace b (affFace a v)) (1 : ℤ)) =
        ∑ b : Fin (n + 2),
          ((-1 : ℤ) ^ ((a : ℕ) + (b : ℕ))) • Finsupp.single (affFace b (affFace a v)) (1 : ℤ) := by
      intro a
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_smul, pow_add]
    simp_rw [h1]
    rw [← Finset.sum_product', Finset.univ_product_univ]
    let P : Fin (n + 3) × Fin (n + 2) → Prop := fun p => p.1 ≤ p.2.castSucc
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
    have hbij : ∑ p ∈ Finset.univ.filter (fun p => ¬ P p),
        ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) •
          Finsupp.single (affFace p.2 (affFace p.1 v)) (1 : ℤ) =
        -(∑ p ∈ Finset.univ.filter P,
          ((-1 : ℤ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) •
            Finsupp.single (affFace p.2 (affFace p.1 v)) (1 : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun p hp => (p.2.castSucc, p.1.pred (by
          have hnp : ¬ p.1 ≤ p.2.castSucc := (Finset.mem_filter.mp hp).2
          intro h0; apply hnp; rw [h0]; exact Fin.zero_le _)))
        ?_ ?_ ?_ ?_
      · intro p hp
        have hnp : ¬ p.1 ≤ p.2.castSucc := (Finset.mem_filter.mp hp).2
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        simp only [P, Fin.le_def, Fin.val_castSucc, Fin.val_pred] at hnp ⊢; omega
      · intro p₁ _ p₂ _ heq
        have h2 : p₁.2 = p₂.2 := Fin.castSucc_injective _ (congrArg Prod.fst heq)
        have h1 : p₁.1 = p₂.1 := by
          have hs := congrArg Fin.succ (congrArg Prod.snd heq)
          simpa [Fin.succ_pred] using hs
        exact Prod.ext h1 h2
      · intro q hq
        have hPq : (q.1 : ℕ) ≤ (q.2 : ℕ) := by
          simpa [P, Fin.le_def, Fin.val_castSucc] using (Finset.mem_filter.mp hq).2
        refine ⟨(q.2.succ, ⟨q.1.1, by omega⟩), ?_, ?_⟩
        · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          simp only [P, Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
        · apply Prod.ext <;> apply Fin.ext <;> simp
      · intro p hp
        have hnp : ¬ (p.1 : ℕ) ≤ (p.2 : ℕ) := by
          simpa [P, Fin.le_def, Fin.val_castSucc] using (Finset.mem_filter.mp hp).2
        have hp1_ne : p.1 ≠ 0 := fun h0 => hnp (by rw [h0]; exact Nat.zero_le _)
        set j : Fin (n + 2) := p.1.pred hp1_ne
        have hp1_eq : p.1 = j.succ := (Fin.succ_pred p.1 hp1_ne).symm
        have hle : p.2 ≤ j := by simp only [Fin.le_def, j, Fin.val_pred]; omega
        rw [hp1_eq, hsucc hle v]
        have hpow : (-1 : ℤ) ^ ((j.succ : ℕ) + (p.2 : ℕ)) =
            -((-1 : ℤ) ^ ((p.2.castSucc : ℕ) + (j : ℕ))) := by
          simp only [Fin.val_succ, Fin.val_castSucc]
          rw [show j.1 + 1 + p.2.1 = p.2.1 + j.1 + 1 by omega, pow_succ]; ring
        rw [hpow, neg_smul]
    rw [hbij, add_neg_cancel]

/-- Barycenter of an affine `n`-simplex in `Δ^m`. -/
private noncomputable def affBarycenter {m n : ℕ} (v : AffSimplex m n) :
    stdSimplex ℝ (Fin (m + 1)) :=
  ⟨fun r => (∑ j : Fin (n + 1), v j r) / ((n + 1 : ℕ) : ℝ),
    ⟨fun r => div_nonneg (Finset.sum_nonneg fun j _ => stdSimplex.zero_le (v j) r) (by positivity),
     by
       rw [← Finset.sum_div, Finset.sum_comm]
       have h1 : ∀ j : Fin (n + 1), ∑ r : Fin (m + 1), v j r = 1 :=
         fun j => stdSimplex.sum_eq_one (v j)
       simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
       exact div_self (by positivity)⟩⟩

/-- Barycentric subdivision on affine chains `AffChain m n →ₗ[ℤ] AffChain m n`. -/
private noncomputable def sdAff (m : ℕ) : ∀ n : ℕ, AffChain m n →ₗ[ℤ] AffChain m n
  | 0 => LinearMap.id
  | n + 1 =>
    finsuppLift fun v =>
      affCone m n (affBarycenter v) (sdAff m n (affBoundary m n (Finsupp.single v 1)))

private lemma affBoundary_sdAff (m : ℕ) :
    ∀ (n : ℕ) (c : AffChain m (n + 1)),
      affBoundary m n (sdAff m (n + 1) c) = sdAff m n (affBoundary m n c)
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | single v r =>
      conv_lhs => rw [sdAff, finsuppLift_single, map_smul, affBoundary_affCone_zero]
      simp only [sdAff, LinearMap.id_apply]
      rw [affAug_boundary, zero_smul, sub_zero, ← map_smul, Finsupp.smul_single, smul_eq_mul,
        mul_one]
  | n + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | single v r =>
      conv_lhs => rw [sdAff, finsuppLift_single, map_smul, affBoundary_affCone_succ]
      rw [affBoundary_sdAff m n, affBoundary_affBoundary, map_zero, map_zero, sub_zero,
        ← map_smul, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Chain homotopy `T_n : AffChain m n →ₗ[ℤ] AffChain m (n + 1)` between `id` and `sdAff`. -/
private noncomputable def TAff (m : ℕ) : ∀ n : ℕ, AffChain m n →ₗ[ℤ] AffChain m (n + 1)
  | 0 => 0
  | n + 1 =>
    finsuppLift fun v =>
      affCone m (n + 1) (affBarycenter v)
        (sdAff m (n + 1) (Finsupp.single v 1) - Finsupp.single v 1 -
          TAff m n (affBoundary m n (Finsupp.single v 1)))

private lemma affBoundary_TAff_zero (m : ℕ) (c : AffChain m 0) :
    affBoundary m 0 (TAff m 0 c) = sdAff m 0 c - c := by
  simp [TAff, sdAff]

private lemma affBoundary_TAff_succ (m : ℕ) :
    ∀ (n : ℕ) (c : AffChain m (n + 1)),
      affBoundary m (n + 1) (TAff m (n + 1) c) + TAff m n (affBoundary m n c) =
        sdAff m (n + 1) c - c
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ ih₁ ih₂ =>
      simp only [map_add]
      calc (affBoundary m 1 (TAff m 1 c₁) + affBoundary m 1 (TAff m 1 c₂)) +
            (TAff m 0 (affBoundary m 0 c₁) + TAff m 0 (affBoundary m 0 c₂))
          = (affBoundary m 1 (TAff m 1 c₁) + TAff m 0 (affBoundary m 0 c₁)) +
            (affBoundary m 1 (TAff m 1 c₂) + TAff m 0 (affBoundary m 0 c₂)) := by abel
        _ = (sdAff m 1 c₁ - c₁) + (sdAff m 1 c₂ - c₂) := by rw [ih₁, ih₂]
        _ = (sdAff m 1 c₁ + sdAff m 1 c₂) - (c₁ + c₂) := by abel
    | single v r =>
      have hbd0 : affBoundary m 0
          (sdAff m 1 (Finsupp.single v 1) - Finsupp.single v 1 -
            TAff m 0 (affBoundary m 0 (Finsupp.single v 1))) = 0 := by
        rw [TAff, LinearMap.zero_apply, sub_zero, map_sub, affBoundary_sdAff m 0, sdAff,
          LinearMap.id_apply, sub_self]
      conv_lhs => arg 1; rw [TAff, finsuppLift_single, map_smul, affBoundary_affCone_succ,
        hbd0, map_zero, sub_zero]
      simp only [TAff, LinearMap.zero_apply, sub_zero, add_zero]
      rw [show Finsupp.single v r = r • Finsupp.single v 1 by rw [Finsupp.smul_single]; simp,
        map_smul, ← smul_sub]
  | n + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ ih₁ ih₂ =>
      simp only [map_add]
      calc (affBoundary m (n + 2) (TAff m (n + 2) c₁) + affBoundary m (n + 2) (TAff m (n + 2) c₂)) +
            (TAff m (n + 1) (affBoundary m (n + 1) c₁) + TAff m (n + 1) (affBoundary m (n + 1) c₂))
          = (affBoundary m (n + 2) (TAff m (n + 2) c₁) + TAff m (n + 1) (affBoundary m (n +
            1) c₁)) +
            (affBoundary m (n + 2) (TAff m (n + 2) c₂) + TAff m (n + 1) (affBoundary m (n +
              1) c₂)) := by abel
        _ = (sdAff m (n + 2) c₁ - c₁) + (sdAff m (n + 2) c₂ - c₂) := by rw [ih₁, ih₂]
        _ = (sdAff m (n + 2) c₁ + sdAff m (n + 2) c₂) - (c₁ + c₂) := by abel
    | single v r =>
      have hbd0 : affBoundary m (n + 1)
          (sdAff m (n + 2) (Finsupp.single v 1) - Finsupp.single v 1 -
            TAff m (n + 1) (affBoundary m (n + 1) (Finsupp.single v 1))) = 0 := by
        rw [map_sub, map_sub, affBoundary_sdAff m (n + 1)]
        have ih := affBoundary_TAff_succ m n (affBoundary m (n + 1) (Finsupp.single v 1))
        rw [affBoundary_affBoundary, map_zero, add_zero] at ih
        rw [ih]; abel
      have hTA : TAff m (n + 2) (Finsupp.single v r) =
          r • affCone m (n + 2) (affBarycenter v)
            (sdAff m (n + 2) (Finsupp.single v 1) - Finsupp.single v 1 -
              TAff m (n + 1) (affBoundary m (n + 1) (Finsupp.single v 1))) := by
        simp [TAff, finsuppLift_single]
      rw [hTA, map_smul, affBoundary_affCone_succ, hbd0, map_zero, sub_zero,
        show Finsupp.single v r = r • Finsupp.single v 1 by rw [Finsupp.smul_single]; simp,
        map_smul, map_smul, map_smul]
      rw [smul_sub, smul_sub]
      abel

/-- Affine map naturality: composing `v : AffSimplex m n` with an affine map `f : Δ^m → Δ^p`. -/
private noncomputable def affMap {m p n : ℕ} (w : AffSimplex p m) :
    AffChain m n →ₗ[ℤ] AffChain p n :=
  finsuppLift fun v => Finsupp.single (fun j => affToSing w (v j)) (1 : ℤ)

private lemma affBarycenter_affToSing {m p n : ℕ} (w : AffSimplex p m) (v : AffSimplex m n) :
    affToSing w (affBarycenter v) = affBarycenter (fun j => affToSing w (v j)) := by
  apply stdSimplex.ext; funext r
  change ∑ i : Fin (m + 1), ((∑ j : Fin (n + 1), v j i) / ((n + 1 : ℕ) : ℝ)) * w i r =
    (∑ j : Fin (n + 1), ∑ i : Fin (m + 1), v j i * w i r) / ((n + 1 : ℕ) : ℝ)
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma affMap_sdAff {m p : ℕ} (w : AffSimplex p m) :
    ∀ (n : ℕ) (c : AffChain m n), affMap w (sdAff m n c) = sdAff p n (affMap w c)
  | 0, c => by simp [sdAff]
  | n + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | single v r =>
      have hcone : ∀ (b : stdSimplex ℝ (Fin (m + 1))) (d : AffChain m n),
          affMap w (affCone m n b d) = affCone p n (affToSing w b) (affMap w d) := by
        intro b d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add d₁ d₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | single u s =>
          simp only [affCone, affMap, finsuppLift_single, map_smul, one_smul]
          congr 1; congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
      have hbd : ∀ (d : AffChain m (n + 1)),
          affMap w (affBoundary m n d) = affBoundary p n (affMap w d) := by
        intro d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add d₁ d₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | single u s =>
          simp only [affBoundary, affMap, finsuppLift_single, map_smul, map_sum, one_smul]
          congr 1
      conv_lhs => rw [sdAff, finsuppLift_single, map_smul]
      rw [hcone, affMap_sdAff w n, hbd, affBarycenter_affToSing]
      conv_rhs => rw [affMap, finsuppLift_single, map_smul, sdAff, finsuppLift_single, one_smul]
      simp [affMap, finsuppLift_single]

private lemma affMap_TAff {m p : ℕ} (w : AffSimplex p m) :
    ∀ (n : ℕ) (c : AffChain m n), affMap w (TAff m n c) = TAff p n (affMap w c)
  | 0, c => by simp [TAff]
  | n + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | single v r =>
      have hcone : ∀ (b : stdSimplex ℝ (Fin (m + 1))) (d : AffChain m (n + 1)),
          affMap w (affCone m (n + 1) b d) = affCone p (n + 1) (affToSing w b) (affMap w d) := by
        intro b d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add d₁ d₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | single u s =>
          simp only [affCone, affMap, finsuppLift_single, map_smul, one_smul]
          congr 1; congr 1; funext j; refine Fin.cases rfl (fun _ => rfl) j
      have hbd : ∀ (d : AffChain m (n + 1)),
          affMap w (affBoundary m n d) = affBoundary p n (affMap w d) := by
        intro d
        induction d using Finsupp.induction_linear with
        | zero => simp
        | add d₁ d₂ ih₁ ih₂ => simp [ih₁, ih₂]
        | single u s =>
          simp only [affBoundary, affMap, finsuppLift_single, map_smul, map_sum, one_smul]
          congr 1
      conv_lhs => rw [TAff, finsuppLift_single, map_smul]
      rw [hcone]
      simp only [map_sub]
      rw [affMap_sdAff, affMap_TAff w n, hbd, affBarycenter_affToSing]
      conv_rhs => rw [affMap, finsuppLift_single, map_smul, TAff, finsuppLift_single, one_smul]
      simp [affMap, finsuppLift_single]

private lemma evalAff_affMap {m p n : ℕ} (w : AffSimplex p m) (c : AffChain m n) :
    evalAff p n (affMap w c) = chainMap (affToSing w) n (evalAff m n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single v r =>
    simp [affMap, evalAff, chainMap, finsuppLift_single, affToSing_comp_affToSing]

/-- Singular barycentric subdivision `sd X n : SingChain X n →ₗ[ℤ] SingChain X n`. -/
noncomputable def sdSing (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SingChain X n →ₗ[ℤ] SingChain X n :=
  finsuppLift fun σ =>
    chainMap σ n (evalAff n n (sdAff n n (Finsupp.single (stdSimplex.vertex) 1)))

/-- Singular subdivision chain homotopy `TSing X n : SingChain X n →ₗ[ℤ] SingChain X (n + 1)`. -/
noncomputable def TSing (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SingChain X n →ₗ[ℤ] SingChain X (n + 1) :=
  finsuppLift fun σ =>
    chainMap σ (n + 1) (evalAff n (n + 1) (TAff n n (Finsupp.single (stdSimplex.vertex) 1)))

private lemma sdSing_natural {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (c : SingChain X n) :
    chainMap f n (sdSing X n c) = sdSing Y n (chainMap f n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single σ r =>
    conv_lhs => rw [sdSing, finsuppLift_single, map_smul, ← chainMap_comp]
    conv_rhs => rw [chainMap, finsuppLift_single, map_smul, sdSing, finsuppLift_single, one_smul]

private lemma TSing_natural {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) (c : SingChain X n) :
    chainMap f (n + 1) (TSing X n c) = TSing Y n (chainMap f n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single σ r =>
    conv_lhs => rw [TSing, finsuppLift_single, map_smul, ← chainMap_comp]
    conv_rhs => rw [chainMap, finsuppLift_single, map_smul, TSing, finsuppLift_single, one_smul]

private lemma sdSing_evalAff {m n : ℕ} (v : AffSimplex m n) :
    sdSing (stdSimplex ℝ (Fin (m + 1))) n (Finsupp.single (affToSing v) 1) =
      evalAff m n (sdAff m n (Finsupp.single v 1)) := by
  simp only [sdSing, finsuppLift_single, one_smul, ← evalAff_affMap, affMap_sdAff]
  congr 2; simp only [affMap, finsuppLift_single, one_smul]
  congr 1; funext j; apply stdSimplex.ext; funext r
  change ∑ i : Fin (n + 1), (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) i * v i r = v j r
  simp [Pi.single_apply]

private lemma TSing_evalAff {m n : ℕ} (v : AffSimplex m n) :
    TSing (stdSimplex ℝ (Fin (m + 1))) n (Finsupp.single (affToSing v) 1) =
      evalAff m (n + 1) (TAff m n (Finsupp.single v 1)) := by
  simp only [TSing, finsuppLift_single, one_smul, ← evalAff_affMap, affMap_TAff]
  congr 2; simp only [affMap, finsuppLift_single, one_smul]
  congr 1; funext j; apply stdSimplex.ext; funext r
  change ∑ i : Fin (n + 1), (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) i * v i r = v j r
  simp [Pi.single_apply]

private lemma chainBoundary_sdSing (X : Type*) [TopologicalSpace X] (n : ℕ)
    (c : SingChain X (n + 1)) :
    chainBoundary X n (sdSing X (n + 1) c) = sdSing X n (chainBoundary X n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | single σ r =>
    rw [show Finsupp.single σ r = r • Finsupp.single σ 1 by rw [Finsupp.smul_single]; simp,
      map_smul, map_smul, map_smul, map_smul]
    congr 1
    conv_lhs => rw [sdSing, finsuppLift_single, one_smul]
    rw [← chainMap_comp_boundary, ← evalAff_boundary, affBoundary_sdAff]
    have hbd : chainBoundary X n (Finsupp.single σ (1 : ℤ)) =
        chainMap σ n (evalAff (n + 1) n (affBoundary (n +
          1) n (Finsupp.single stdSimplex.vertex 1))) := by
      rw [evalAff_boundary, chainMap_comp_boundary]
      simp [evalAff, chainMap, finsuppLift_single, affToSing_vertex]
    rw [hbd, ← sdSing_natural]
    congr 1
    -- Show `evalAff (n + 1) n (sdAff (n + 1) n d) = sdSing _ n (evalAff (n + 1) n d)` for all `d`
    suffices hs : ∀ d : AffChain (n + 1) n,
        evalAff (n + 1) n (sdAff (n + 1) n d) =
          sdSing (stdSimplex ℝ (Fin (n + 2))) n (evalAff (n + 1) n d) by
      exact hs _
    intro d
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add d₁ d₂ ih₁ ih₂ => simp [ih₁, ih₂]
    | single v s =>
      rw [show Finsupp.single v s = s • Finsupp.single v 1 by rw [Finsupp.smul_single]; simp,
        map_smul, map_smul, map_smul, map_smul]
      conv_rhs => rw [evalAff, finsuppLift_single, one_smul]
      rw [sdSing_evalAff]

private lemma chainBoundary_TSing_zero (X : Type*) [TopologicalSpace X] (c : SingChain X 0) :
    chainBoundary X 0 (TSing X 0 c) = sdSing X 0 c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]; abel
  | single σ r =>
    simp [TSing, sdSing, TAff, sdAff, evalAff, chainMap, finsuppLift_single, affToSing_vertex]

private lemma chainBoundary_TSing_succ (X : Type*) [TopologicalSpace X] (n : ℕ)
    (c : SingChain X (n + 1)) :
    chainBoundary X (n + 1) (TSing X (n + 1) c) + TSing X n (chainBoundary X n c) =
      sdSing X (n + 1) c - c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c₁ c₂ ih₁ ih₂ =>
    simp only [map_add]
    calc (chainBoundary X (n + 1) (TSing X (n + 1) c₁) + chainBoundary X (n + 1) (TSing X (n +
      1) c₂)) +
          (TSing X n (chainBoundary X n c₁) + TSing X n (chainBoundary X n c₂))
        = (chainBoundary X (n + 1) (TSing X (n + 1) c₁) + TSing X n (chainBoundary X n c₁)) +
          (chainBoundary X (n + 1) (TSing X (n + 1) c₂) + TSing X n (chainBoundary X n c₂)) := by
            abel
      _ = (sdSing X (n + 1) c₁ - c₁) + (sdSing X (n + 1) c₂ - c₂) := by rw [ih₁, ih₂]
      _ = (sdSing X (n + 1) c₁ + sdSing X (n + 1) c₂) - (c₁ + c₂) := by abel
  | single σ r =>
    rw [show Finsupp.single σ r = r • Finsupp.single σ 1 by rw [Finsupp.smul_single]; simp,
      map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add, ← smul_sub]
    congr 1
    have hbd : chainBoundary X n (Finsupp.single σ (1 : ℤ)) =
        chainMap σ n (evalAff (n + 1) n (affBoundary (n +
          1) n (Finsupp.single stdSimplex.vertex 1))) := by
      rw [evalAff_boundary, chainMap_comp_boundary]
      simp [evalAff, chainMap, finsuppLift_single, affToSing_vertex]
    have hT_eval : ∀ d : AffChain (n + 1) n,
        TSing (stdSimplex ℝ (Fin (n + 2))) n (evalAff (n + 1) n d) =
          evalAff (n + 1) (n + 1) (TAff (n + 1) n d) := by
      intro d
      induction d using Finsupp.induction_linear with
      | zero => simp
      | add d₁ d₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | single v s =>
        rw [show Finsupp.single v s = s • Finsupp.single v 1 by rw [Finsupp.smul_single]; simp,
          map_smul, map_smul, map_smul, map_smul, evalAff, finsuppLift_single, one_smul,
          TSing_evalAff]
    conv_lhs => arg 1; rw [TSing, finsuppLift_single, one_smul]
    conv_rhs => arg 1; rw [sdSing, finsuppLift_single, one_smul]
    rw [hbd, ← TSing_natural, hT_eval, ← chainMap_comp_boundary, ← evalAff_boundary, ← map_add,
      ← map_add, affBoundary_TAff_succ, map_sub, map_sub]
    simp [evalAff, chainMap, finsuppLift_single, affToSing_vertex]

/-! #### Diameter Shrinkage and `sdSupport` (no sign-cancellation issues!) -/

private noncomputable def sdSupport (m : ℕ) : ∀ n : ℕ, AffSimplex m n → Finset (AffSimplex m n)
  | 0, v => {v}
  | n + 1, v =>
    Finset.univ.biUnion fun i : Fin (n + 2) =>
      (sdSupport m n (affFace i v)).image (Fin.cons (affBarycenter v))

private lemma mem_support_sum {ι α : Type*} {s : Finset ι} {f : ι → α →₀ ℤ} {a : α}
    (ha : a ∈ (∑ i ∈ s, f i).support) : ∃ i ∈ s, a ∈ (f i).support := by
  by_contra h
  push Not at h
  have h0 : (∑ i ∈ s, f i) a = 0 := by
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i hi => Finsupp.notMem_support_iff.mp (h i hi)
  exact Finsupp.mem_support_iff.mp ha h0

private lemma mem_support_add {α : Type*} {f g : α →₀ ℤ} {a : α}
    (ha : a ∈ (f + g).support) : a ∈ f.support ∨ a ∈ g.support := by
  by_contra h
  push Not at h
  have h0 : (f + g) a = 0 := by
    rw [Finsupp.add_apply, Finsupp.notMem_support_iff.mp h.1, Finsupp.notMem_support_iff.mp h.2,
      add_zero]
  exact Finsupp.mem_support_iff.mp ha h0

private lemma mem_support_smul {α : Type*} {r : ℤ} {f : α →₀ ℤ} {a : α}
    (ha : a ∈ (r • f).support) : a ∈ f.support := by
  by_contra h
  have h0 : (r • f) a = 0 := by
    rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.mp h, smul_zero]
  exact Finsupp.mem_support_iff.mp ha h0

private lemma mem_support_single {α : Type*} {b : α} {r : ℤ} {a : α}
    (ha : a ∈ (Finsupp.single b r).support) : a = b := by
  by_contra h
  have h0 : Finsupp.single b r a = 0 := Finsupp.single_eq_of_ne h
  exact Finsupp.mem_support_iff.mp ha h0

private lemma affCone_support_subset (m n : ℕ) (b : stdSimplex ℝ (Fin (m + 1))) (d : AffChain m n) :
    ∀ w ∈ (affCone m n b d).support, ∃ u ∈ d.support, w = Fin.cons b u := by
  intro w hw
  have hd : d = ∑ u ∈ d.support, Finsupp.single u (d u) := (Finsupp.sum_single d).symm
  rw [hd, map_sum] at hw
  obtain ⟨u, hu, hwu⟩ := mem_support_sum hw
  simp only [affCone, finsuppLift_single, Finsupp.smul_single] at hwu
  exact ⟨u, hu, mem_support_single hwu⟩

private lemma affLinear_support_subset {m n p : ℕ}
    (F : AffChain m n →ₗ[ℤ] AffChain m p)
    (S : AffSimplex m n → Finset (AffSimplex m p))
    (hF : ∀ v, ∀ w ∈ (F (Finsupp.single v 1)).support, w ∈ S v)
    (c : AffChain m n) :
    ∀ w ∈ (F c).support, ∃ v ∈ c.support, w ∈ S v := by
  intro w hw
  have hc : c = ∑ v ∈ c.support, (c v) • Finsupp.single v (1 : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hc, map_sum] at hw
  obtain ⟨v, hv, hwv⟩ := mem_support_sum hw
  rw [map_smul] at hwv
  exact ⟨v, hv, hF v w (mem_support_smul hwv)⟩

private lemma affBoundary_single_support_subset (m n : ℕ) (v : AffSimplex m (n + 1)) :
    ∀ u ∈ (affBoundary m n (Finsupp.single v 1)).support, ∃ i : Fin (n + 2), u = affFace i v := by
  intro u hu
  simp only [affBoundary, finsuppLift_single, one_smul] at hu
  obtain ⟨i, _, hui⟩ := mem_support_sum hu
  exact ⟨i, mem_support_single (mem_support_smul hui)⟩

private lemma sdAff_support_subset (m : ℕ) :
    ∀ (n : ℕ) (v : AffSimplex m n) (w : AffSimplex m n),
      w ∈ (sdAff m n (Finsupp.single v 1)).support → w ∈ sdSupport m n v
  | 0, v, w, hw => by
    simp only [sdAff, LinearMap.id_apply] at hw
    simp only [sdSupport, Finset.mem_singleton]
    exact mem_support_single hw
  | n + 1, v, w, hw => by
    simp only [sdAff, finsuppLift_single, one_smul] at hw
    obtain ⟨u, hu, rfl⟩ := affCone_support_subset m n (affBarycenter v) _ w hw
    obtain ⟨f, hf, huf⟩ := affLinear_support_subset (sdAff m n) (sdSupport m n)
      (sdAff_support_subset m n) (affBoundary m n (Finsupp.single v 1)) u hu
    obtain ⟨i, rfl⟩ := affBoundary_single_support_subset m n v f hf
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨u, huf, rfl⟩⟩

private noncomputable def affDiam {m n : ℕ} (v : AffSimplex m n) : ℝ :=
  Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
    (fun p : Fin (n + 1) × Fin (n + 1) => dist (v p.1) (v p.2))

private lemma dist_le_affDiam {m n : ℕ} (v : AffSimplex m n) (i j : Fin (n + 1)) :
    dist (v i) (v j) ≤ affDiam v :=
  Finset.le_sup' (f := fun p : Fin (n + 1) × Fin (n + 1) => dist (v p.1) (v p.2))
    (Finset.mem_univ (i, j))

private lemma affDiam_nonneg {m n : ℕ} (v : AffSimplex m n) : 0 ≤ affDiam v :=
  le_trans dist_nonneg (dist_le_affDiam v 0 0)

private lemma affDiam_le_one {m n : ℕ} (v : AffSimplex m n) : affDiam v ≤ 1 := by
  refine Finset.sup'_le _ _ fun p _ => ?_
  rw [Subtype.dist_eq, dist_pi_le_iff zero_le_one]
  intro r
  rw [Real.dist_eq]
  have h1 : 0 ≤ (v p.1).1 r := stdSimplex.zero_le (v p.1) r
  have h2 : 0 ≤ (v p.2).1 r := stdSimplex.zero_le (v p.2) r
  have h3 : (v p.1).1 r ≤ 1 :=
    le_trans (Finset.single_le_sum (fun s _ => stdSimplex.zero_le (v p.1) s) (Finset.mem_univ r))
      (le_of_eq (stdSimplex.sum_eq_one (v p.1)))
  have h4 : (v p.2).1 r ≤ 1 :=
    le_trans (Finset.single_le_sum (fun s _ => stdSimplex.zero_le (v p.2) s) (Finset.mem_univ r))
      (le_of_eq (stdSimplex.sum_eq_one (v p.2)))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma dist_affToSing_le {m n : ℕ} (v : AffSimplex m n) (x : stdSimplex ℝ (Fin (m + 1)))
    {D : ℝ} (hD : 0 ≤ D) (hv : ∀ j, dist (v j) x ≤ D) (t : stdSimplex ℝ (Fin (n + 1))) :
    dist (affToSing v t) x ≤ D := by
  rw [Subtype.dist_eq, dist_pi_le_iff hD]
  intro r
  rw [Real.dist_eq]
  change |(∑ j : Fin (n + 1), t j * v j r) - x r| ≤ D
  have hsub : (∑ j : Fin (n + 1), t j * v j r) - x r =
      ∑ j : Fin (n + 1), t j * (v j r - x r) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]
  rw [hsub]
  calc |∑ j : Fin (n + 1), t j * (v j r - x r)|
      ≤ ∑ j : Fin (n + 1), |t j * (v j r - x r)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin (n + 1), t j * |v j r - x r| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (stdSimplex.zero_le t j)]
    _ ≤ ∑ j : Fin (n + 1), t j * D := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (stdSimplex.zero_le t j)
        have hj := hv j
        rw [Subtype.dist_eq, dist_pi_le_iff hD] at hj
        have hjr := hj r
        rw [Real.dist_eq] at hjr
        exact hjr
    _ = D := by rw [← Finset.sum_mul, stdSimplex.sum_eq_one, one_mul]

private lemma dist_affToSing_self_le {m n : ℕ} (v : AffSimplex m n)
    (t₁ t₂ : stdSimplex ℝ (Fin (n + 1))) :
    dist (affToSing v t₁) (affToSing v t₂) ≤ affDiam v := by
  refine dist_affToSing_le v (affToSing v t₂) (affDiam_nonneg v) (fun j => ?_) t₁
  rw [dist_comm]
  exact dist_affToSing_le v (v j) (affDiam_nonneg v) (fun l => dist_le_affDiam v l j) t₂

private lemma dist_affBarycenter_le {m n : ℕ} (v : AffSimplex m n)
    (x : stdSimplex ℝ (Fin (m + 1))) {D : ℝ} (hD : 0 ≤ D) (hv : ∀ j, dist (v j) x ≤ D) :
    dist (affBarycenter v) x ≤ D := by
  rw [Subtype.dist_eq, dist_pi_le_iff hD]
  intro r
  rw [Real.dist_eq]
  change |(∑ j : Fin (n + 1), v j r) / ((n + 1 : ℕ) : ℝ) - x r| ≤ D
  have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hsub : (∑ j : Fin (n + 1), v j r) / ((n + 1 : ℕ) : ℝ) - x r =
      (∑ j : Fin (n + 1), (v j r - x r)) / ((n + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn)]
  rw [hsub, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  calc |∑ j : Fin (n + 1), (v j r - x r)|
      ≤ ∑ j : Fin (n + 1), |v j r - x r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin (n + 1), D := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hj := hv j
        rw [Subtype.dist_eq, dist_pi_le_iff hD] at hj
        have hjr := hj r
        rw [Real.dist_eq] at hjr
        exact hjr
    _ = D * ((n + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

private lemma dist_affBarycenter_vertex_le {m n : ℕ} (v : AffSimplex m (n + 1)) (j : Fin (n + 2)) :
    dist (affBarycenter v) (v j) ≤ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * affDiam v := by
  have hD : 0 ≤ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * affDiam v :=
    mul_nonneg (by positivity) (affDiam_nonneg v)
  rw [Subtype.dist_eq, dist_pi_le_iff hD]
  intro r
  rw [Real.dist_eq]
  change |(∑ l : Fin (n + 2), v l r) / ((n + 2 : ℕ) : ℝ) - v j r| ≤
    (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * affDiam v
  have hn : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hsub : (∑ l : Fin (n + 2), v l r) / ((n + 2 : ℕ) : ℝ) - v j r =
      (∑ l ∈ Finset.univ.erase j, (v l r - v j r)) / ((n + 2 : ℕ) : ℝ) := by
    have h1 : ∑ l : Fin (n + 2), (v l r - v j r) =
        ∑ l ∈ Finset.univ.erase j, (v l r - v j r) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sub_self, zero_add]
    rw [← h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn)]
  rw [hsub, abs_div, abs_of_pos hn, div_le_iff₀ hn]
  have hcard : (Finset.univ.erase j).card = n + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  calc |∑ l ∈ Finset.univ.erase j, (v l r - v j r)|
      ≤ ∑ l ∈ Finset.univ.erase j, |v l r - v j r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ Finset.univ.erase j, affDiam v := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hl := dist_le_affDiam v l j
        rw [Subtype.dist_eq, dist_pi_le_iff (affDiam_nonneg v)] at hl
        have hlr := hl r
        rw [Real.dist_eq] at hlr
        exact hlr
    _ = ((n + 1 : ℕ) : ℝ) * affDiam v := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * affDiam v * ((n + 2 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hn]

private lemma sdSupport_vertex_dist_le (m : ℕ) :
    ∀ (n : ℕ) (v : AffSimplex m n) {w : AffSimplex m n}, w ∈ sdSupport m n v →
      ∀ (x : stdSimplex ℝ (Fin (m + 1))) {D : ℝ}, 0 ≤ D → (∀ j, dist (v j) x ≤ D) →
        ∀ l, dist (w l) x ≤ D
  | 0, v, w, hw, x, _, _, hv, l => by
    simp only [sdSupport, Finset.mem_singleton] at hw
    subst hw; exact hv l
  | n + 1, v, w, hw, x, D, hD, hv, l => by
    simp only [sdSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hw
    rcases hw with ⟨i, u, hu, rfl⟩
    refine Fin.cases ?_ ?_ l
    · exact dist_affBarycenter_le v x hD hv
    · intro k
      exact sdSupport_vertex_dist_le m n (affFace i v) hu x hD (fun j => hv (i.succAbove j)) k

private lemma sdSupport_affDiam_le (m : ℕ) :
    ∀ (n : ℕ) (v : AffSimplex m n) {w : AffSimplex m n}, w ∈ sdSupport m n v →
      affDiam w ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * affDiam v
  | 0, v, w, hw => by
    simp only [sdSupport, Finset.mem_singleton] at hw
    subst hw
    refine Finset.sup'_le _ _ fun p _ => ?_
    rw [Fin.eq_zero p.1, Fin.eq_zero p.2, dist_self]
    simp
  | n + 1, v, w, hw => by
    simp only [sdSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hw
    rcases hw with ⟨i, u, hu, rfl⟩
    refine Finset.sup'_le _ _ fun p _ => ?_
    rcases p with ⟨a, b⟩
    have hD_nn : 0 ≤ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * affDiam v :=
      mul_nonneg (by positivity) (affDiam_nonneg v)
    have hbv : ∀ j, dist (v j) (affBarycenter v) ≤
        (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * affDiam v := fun j => by
      rw [dist_comm]; exact dist_affBarycenter_vertex_le v j
    refine Fin.cases ?_ ?_ a
    · refine Fin.cases ?_ ?_ b
      · rw [dist_self]; exact hD_nn
      · intro k
        rw [dist_comm]
        exact sdSupport_vertex_dist_le m n (affFace i v) hu (affBarycenter v) hD_nn
          (fun j => hbv (i.succAbove j)) k
    · intro k
      refine Fin.cases ?_ ?_ b
      · exact sdSupport_vertex_dist_le m n (affFace i v) hu (affBarycenter v) hD_nn
          (fun j => hbv (i.succAbove j)) k
      · intro l
        have hih := sdSupport_affDiam_le m n (affFace i v) hu
        have hface : affDiam (affFace i v) ≤ affDiam v :=
          Finset.sup'_le _ _ fun q _ => dist_le_affDiam v (i.succAbove q.1) (i.succAbove q.2)
        have hfrac : (n : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          push_cast; nlinarith
        calc dist (u k) (u l) ≤ affDiam u := dist_le_affDiam u k l
          _ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * affDiam (affFace i v) := hih
          _ ≤ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * affDiam v :=
              mul_le_mul hfrac hface (affDiam_nonneg _) (by positivity)

private noncomputable def sdSupportIter (m n : ℕ) : ℕ → AffSimplex m n → Finset (AffSimplex m n)
  | 0, v => {v}
  | k + 1, v => (sdSupportIter m n k v).biUnion (sdSupport m n)

private lemma sdSupportIter_affDiam_le (m n : ℕ) :
    ∀ (k : ℕ) (v : AffSimplex m n) {w : AffSimplex m n}, w ∈ sdSupportIter m n k v →
      affDiam w ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ k * affDiam v
  | 0, v, w, hw => by
    simp only [sdSupportIter, Finset.mem_singleton] at hw
    subst hw; simp
  | k + 1, v, w, hw => by
    simp only [sdSupportIter, Finset.mem_biUnion] at hw
    rcases hw with ⟨u, hu, hwu⟩
    calc affDiam w ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * affDiam u :=
          sdSupport_affDiam_le m n u hwu
      _ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ k * affDiam v) :=
          mul_le_mul_of_nonneg_left (sdSupportIter_affDiam_le m n k v hu) (by positivity)
      _ = ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (k + 1) * affDiam v := by rw [pow_succ']; ring

private lemma sdSupport_natural {m p : ℕ} (w : AffSimplex p m) :
    ∀ (n : ℕ) (v : AffSimplex m n),
      sdSupport p n (fun j => affToSing w (v j)) =
        (sdSupport m n v).image (fun u j => affToSing w (u j))
  | 0, v => by simp [sdSupport]
  | n + 1, v => by
    ext z
    simp only [sdSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, u', hu', rfl⟩
      have hface : affFace i (fun j => affToSing w (v j)) =
        fun j => affToSing w (affFace i v j) := rfl
      rw [hface, sdSupport_natural w n (affFace i v)] at hu'
      rcases Finset.mem_image.mp hu' with ⟨u, hu, rfl⟩
      refine ⟨Fin.cons (affBarycenter v) u, ⟨i, u, hu, rfl⟩, ?_⟩
      funext j; refine Fin.cases ?_ (fun _ => rfl) j
      exact affBarycenter_affToSing w v
    · rintro ⟨_, ⟨i, u, hu, rfl⟩, rfl⟩
      refine ⟨i, fun j => affToSing w (u j), ?_, ?_⟩
      · have hface : affFace i (fun j => affToSing w (v j)) =
          fun j => affToSing w (affFace i v j) := rfl
        rw [hface, sdSupport_natural w n (affFace i v)]
        exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
      · funext j; refine Fin.cases ?_ (fun _ => rfl) j
        exact (affBarycenter_affToSing w v).symm

private lemma sdSupportIter_natural {m p : ℕ} (w : AffSimplex p m) (n : ℕ) :
    ∀ (k : ℕ) (v : AffSimplex m n),
      sdSupportIter p n k (fun j => affToSing w (v j)) =
        (sdSupportIter m n k v).image (fun u j => affToSing w (u j))
  | 0, v => by simp [sdSupportIter]
  | k + 1, v => by
    ext z
    simp only [sdSupportIter, sdSupportIter_natural w n k v, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, hzu⟩
      rw [sdSupport_natural w n u] at hzu
      rcases Finset.mem_image.mp hzu with ⟨t, ht, rfl⟩
      exact ⟨t, ⟨u, hu, ht⟩, rfl⟩
    · rintro ⟨t, ⟨u, hu, ht⟩, rfl⟩
      refine ⟨fun j => affToSing w (u j), ⟨u, hu, rfl⟩, ?_⟩
      rw [sdSupport_natural w n u]
      exact Finset.mem_image.mpr ⟨t, ht, rfl⟩

private lemma sdSupportIter_face_embed {m n : ℕ} :
    ∀ (k : ℕ) (v : AffSimplex m (n + 1)) (i : Fin (n + 2)) {u : AffSimplex m n},
      u ∈ sdSupportIter m n k (affFace i v) →
        ∃ u' ∈ sdSupportIter m (n + 1) k v, ∃ j : Fin (n + 2), u = affFace j u'
  | 0, v, i, u, hu => by
    simp only [sdSupportIter, Finset.mem_singleton] at hu ⊢
    exact ⟨v, rfl, i, hu⟩
  | k + 1, v, i, u, hu => by
    simp only [sdSupportIter, Finset.mem_biUnion] at hu
    rcases hu with ⟨u₁, hu₁, huu₁⟩
    obtain ⟨u₁', hu₁', j, rfl⟩ := sdSupportIter_face_embed k v i hu₁
    refine ⟨Fin.cons (affBarycenter u₁') u, ?_, 0, ?_⟩
    · simp only [sdSupportIter, Finset.mem_biUnion]
      refine ⟨u₁', hu₁', ?_⟩
      simp only [sdSupport, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨j, u, huu₁, rfl⟩
    · funext r; rfl

private lemma sdSing_iter_support_subset (X : Type*) [TopologicalSpace X] (n : ℕ)
    (σ : SingSimplex X n) :
    ∀ (k : ℕ) (τ : SingSimplex X n),
      τ ∈ (((sdSing X n)^[k]) (Finsupp.single σ 1)).support →
        ∃ w ∈ sdSupportIter n n k stdSimplex.vertex, τ = σ.comp (affToSing w)
  | 0, τ, hτ => by
    have heq := mem_support_single hτ
    subst heq
    refine ⟨stdSimplex.vertex, by simp [sdSupportIter], ?_⟩
    rw [affToSing_vertex]; rfl
  | k + 1, τ, hτ => by
    rw [Function.iterate_succ_apply'] at hτ
    have hstep : ∀ (w : AffSimplex n n) (η : SingSimplex X n),
        η ∈ (sdSing X n (Finsupp.single (σ.comp (affToSing w)) 1)).support →
          ∃ u ∈ sdSupport n n w, η = σ.comp (affToSing u) := by
      intro w η hη
      have h1 : Finsupp.single (σ.comp (affToSing w)) (1 : ℤ) =
          chainMap σ n (Finsupp.single (affToSing w) 1) := by simp [chainMap, finsuppLift_single]
      rw [h1, ← sdSing_natural, sdSing_evalAff] at hη
      set d := sdAff n n (Finsupp.single w 1)
      have hd : d = ∑ u ∈ d.support, (d u) • Finsupp.single u (1 : ℤ) := by
        conv_lhs => rw [← Finsupp.sum_single d]
        refine Finset.sum_congr rfl fun u _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hd, map_sum, map_sum] at hη
      obtain ⟨u, hu, hηu⟩ := mem_support_sum hη
      rw [map_smul, map_smul] at hηu
      have hηu' := mem_support_smul hηu
      simp only [evalAff, chainMap, finsuppLift_single, one_smul] at hηu'
      exact ⟨u, sdAff_support_subset n n w u hu, mem_support_single hηu'⟩
    set c := ((sdSing X n)^[k]) (Finsupp.single σ 1)
    have hc : c = ∑ η ∈ c.support, (c η) • Finsupp.single η (1 : ℤ) := by
      conv_lhs => rw [← Finsupp.sum_single c]
      refine Finset.sum_congr rfl fun η _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hc, map_sum] at hτ
    obtain ⟨η, hη, hτη⟩ := mem_support_sum hτ
    rw [map_smul] at hτη
    obtain ⟨w, hw, rfl⟩ := sdSing_iter_support_subset X n σ k η hη
    obtain ⟨u, hu, rfl⟩ := hstep w τ (mem_support_smul hτη)
    exact ⟨u, by simp only [sdSupportIter, Finset.mem_biUnion]; exact ⟨w, hw, hu⟩, rfl⟩

/-! #### Small Simplices, Hatcher's `D_small` / `ρ_small`, and Mayer-Vietoris -/

private def IsSmallSimplex {X : Type*} [TopologicalSpace X] (U V : Set X) {n : ℕ}
    (σ : SingSimplex X n) : Prop :=
  Set.range σ ⊆ U ∨ Set.range σ ⊆ V

private def IsSmallIter {X : Type*} [TopologicalSpace X] (U V : Set X) (n : ℕ)
    (σ : SingSimplex X n) (k : ℕ) : Prop :=
  ∀ w ∈ sdSupportIter n n k stdSimplex.vertex, IsSmallSimplex U V (σ.comp (affToSing w))

private lemma lebesgue_number_two {M : Type*} [MetricSpace M] [CompactSpace M]
    {A B : Set M} (hA : IsOpen A) (hB : IsOpen B) (hAB : A ∪ B = Set.univ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : M, Metric.ball x δ ⊆ A ∨ Metric.ball x δ ⊆ B := by
  have hpt : ∀ x : M, ∃ r : ℝ, 0 < r ∧ (Metric.ball x (2 * r) ⊆ A ∨ Metric.ball x (2 * r) ⊆ B) := by
    intro x
    have hx : x ∈ A ∪ B := by rw [hAB]; exact Set.mem_univ x
    rcases hx with h | h
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA x h
      exact ⟨ε / 2, by linarith, Or.inl (by simpa [mul_div_cancel₀] using hball)⟩
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB x h
      exact ⟨ε / 2, by linarith, Or.inr (by simpa [mul_div_cancel₀] using hball)⟩
  choose r hr_pos hr_sub using hpt
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x => Metric.ball x (r x))
    (fun _ => Metric.isOpen_ball) (fun x _ => Set.mem_iUnion.mpr ⟨x,
      Metric.mem_ball_self (hr_pos x)⟩)
  by_cases hne : s.Nonempty
  · let δ := s.inf' hne r
    have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun x _ => hr_pos x
    refine ⟨δ, hδ, fun y => ?_⟩
    have hy : y ∈ ⋃ x ∈ s, Metric.ball x (r x) := hs (Set.mem_univ y)
    rcases Set.mem_iUnion₂.mp hy with ⟨x, hxs, hyx⟩
    have hle : δ ≤ r x := Finset.inf'_le r hxs
    have hsub_ball : Metric.ball y δ ⊆ Metric.ball x (2 * r x) := by
      intro z hz
      rw [Metric.mem_ball] at hyx hz ⊢
      calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
        _ < δ + r x := add_lt_add hz hyx
        _ ≤ 2 * r x := by linarith
    rcases hr_sub x with h | h
    · exact Or.inl (hsub_ball.trans h)
    · exact Or.inr (hsub_ball.trans h)
  · refine ⟨1, zero_lt_one, fun y => ?_⟩
    have hy : y ∈ ⋃ x ∈ s, Metric.ball x (r x) := hs (Set.mem_univ y)
    rcases Set.mem_iUnion₂.mp hy with ⟨x, hxs, _⟩
    exact absurd ⟨x, hxs⟩ hne

private lemma exists_isSmallIter {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) (σ : SingSimplex X n) :
    ∃ k : ℕ, IsSmallIter U V n σ k := by
  have hcomp : CompactSpace (stdSimplex ℝ (Fin (n + 1))) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (n + 1)))
  have hcov : σ ⁻¹' U ∪ σ ⁻¹' V = Set.univ := by
    rw [← Set.preimage_union, hUV, Set.preimage_univ]
  obtain ⟨δ, hδ, hleb⟩ :=
    lebesgue_number_two (hU.preimage σ.continuous) (hV.preimage σ.continuous) hcov
  have hlt1 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]; push_cast; linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ hlt1
  refine ⟨k, fun w hw => ?_⟩
  have hdiam : affDiam w < δ := by
    calc affDiam w ≤ ((n : ℝ) / ((n +
      1 : ℕ) : ℝ)) ^ k * affDiam (stdSimplex.vertex : AffSimplex n n) :=
          sdSupportIter_affDiam_le n n k stdSimplex.vertex hw
      _ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ k * 1 :=
          mul_le_mul_of_nonneg_left (affDiam_le_one _) (by positivity)
      _ < δ := by rwa [mul_one]
  let c := affToSing w (stdSimplex.vertex 0)
  have hrange : Set.range (affToSing w) ⊆ Metric.ball c δ := by
    rintro _ ⟨t, rfl⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (dist_affToSing_self_le w t (stdSimplex.vertex 0)) hdiam
  rcases hleb c with h | h
  · left; rintro _ ⟨t, rfl⟩; exact h (hrange ⟨t, rfl⟩)
  · right; rintro _ ⟨t, rfl⟩; exact h (hrange ⟨t, rfl⟩)

private lemma isSmallIter_face {X : Type*} [TopologicalSpace X] {U V : Set X}
    {n : ℕ} {σ : SingSimplex X (n + 1)} {k : ℕ} (h : IsSmallIter U V (n + 1) σ k)
    (i : Fin (n + 2)) :
    IsSmallIter U V n (σ.comp (faceMap n i)) k := by
  intro w hw
  let fv : AffSimplex (n + 1) n := affFace i stdSimplex.vertex
  let u : AffSimplex (n + 1) n := fun j => affToSing fv (w j)
  have hfv_eq : (fun j => affToSing fv (stdSimplex.vertex j)) = fv := by
    funext j; apply stdSimplex.ext; funext r
    change ∑ s : Fin (n + 1), (Pi.single j (1 : ℝ) : Fin (n + 1) → ℝ) s * fv s r = fv j r
    simp [Pi.single_apply]
  have hu : u ∈ sdSupportIter (n + 1) n k fv := by
    rw [← hfv_eq, sdSupportIter_natural fv n k stdSimplex.vertex]
    exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
  obtain ⟨u', hu', j, heq⟩ := sdSupportIter_face_embed k stdSimplex.vertex i hu
  have hcomp_eq : (σ.comp (faceMap n i)).comp (affToSing w) =
    (σ.comp (affToSing u')).comp (faceMap n j) := by
    have hfv : affToSing fv = faceMap n i := by
      rw [← affToSing_comp_faceMap i stdSimplex.vertex, affToSing_vertex]; rfl
    have h1 : (faceMap n i).comp (affToSing w) = affToSing u := by
      rw [← hfv, affToSing_comp_affToSing]
    have h2 : (affToSing u').comp (faceMap n j) = affToSing u := by
      rw [affToSing_comp_faceMap, ← heq]
    apply ContinuousMap.ext; intro t
    change σ (faceMap n i (affToSing w t)) = σ (affToSing u' (faceMap n j t))
    have h1t := congrArg (fun g : C(_, _) => g t) h1
    have h2t := congrArg (fun g : C(_, _) => g t) h2
    exact congrArg σ (h1t.trans h2t.symm)
  have hsmall := h u' hu'
  rcases hsmall with hU | hV
  · left; rw [hcomp_eq]; rintro _ ⟨t, rfl⟩; exact hU ⟨faceMap n j t, rfl⟩
  · right; rw [hcomp_eq]; rintro _ ⟨t, rfl⟩; exact hV ⟨faceMap n j t, rfl⟩

private noncomputable def subdivCount {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) (σ : SingSimplex X n) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_isSmallIter hU hV hUV n σ)

private lemma subdivCount_spec {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) (σ : SingSimplex X n) :
    IsSmallIter U V n σ (subdivCount hU hV hUV n σ) :=
  @Nat.find_spec _ (Classical.decPred _) (exists_isSmallIter hU hV hUV n σ)

private lemma subdivCount_face_le {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) (σ : SingSimplex X (n + 1)) (i : Fin (n + 2)) :
    subdivCount hU hV hUV n (σ.comp (faceMap n i)) ≤ subdivCount hU hV hUV (n + 1) σ :=
  @Nat.find_min' _ (Classical.decPred _) (exists_isSmallIter hU hV hUV n (σ.comp (faceMap n i)))
    _ (isSmallIter_face (subdivCount_spec hU hV hUV (n + 1) σ) i)

private lemma subdivCount_eq_zero_of_isSmall {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {n : ℕ} {σ : SingSimplex X n} (h : IsSmallSimplex U V σ) :
    subdivCount hU hV hUV n σ = 0 := by
  have h0 : IsSmallIter U V n σ 0 := by
    intro w hw
    simp only [sdSupportIter, Finset.mem_singleton] at hw
    subst hw
    have : σ.comp (affToSing stdSimplex.vertex) = σ := by rw [affToSing_vertex]; rfl
    rwa [this]
  exact Nat.eq_zero_of_le_zero
    (@Nat.find_min' _ (Classical.decPred _) (exists_isSmallIter hU hV hUV n σ) 0 h0)

private lemma isSmall_comp {X : Type*} [TopologicalSpace X]
    {U V : Set X} {n m : ℕ} {σ : SingSimplex X n} (h : IsSmallSimplex U V σ)
    (g : C(stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (n + 1)))) :
    IsSmallSimplex U V (σ.comp g) := by
  rcases h with hU | hV
  · left; rintro _ ⟨t, rfl⟩; exact hU ⟨g t, rfl⟩
  · right; rintro _ ⟨t, rfl⟩; exact hV ⟨g t, rfl⟩

private lemma sdSing_preserves_small {X : Type*} [TopologicalSpace X] {U V : Set X}
    {n : ℕ} {c : SingChain X n} (hc : ∀ τ ∈ c.support, IsSmallSimplex U V τ) :
    ∀ η ∈ (sdSing X n c).support, IsSmallSimplex U V η := by
  have hsingle : ∀ σ : SingSimplex X n, IsSmallSimplex U V σ →
      ∀ η ∈ (sdSing X n (Finsupp.single σ 1)).support, IsSmallSimplex U V η := by
    intro σ hσ η hη
    obtain ⟨w, _, rfl⟩ := sdSing_iter_support_subset X n σ 1 η hη
    exact isSmall_comp hσ (affToSing w)
  have hsum : c = ∑ τ ∈ c.support, (c τ) • Finsupp.single τ (1 : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    refine Finset.sum_congr rfl fun τ _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  intro η hη
  rw [hsum, map_sum] at hη
  obtain ⟨τ, hτ, hητ⟩ := mem_support_sum hη
  rw [map_smul] at hητ
  exact hsingle τ (hc τ hτ) η (mem_support_smul hητ)

private lemma TSing_preserves_small {X : Type*} [TopologicalSpace X] {U V : Set X}
    {n : ℕ} {c : SingChain X n} (hc : ∀ τ ∈ c.support, IsSmallSimplex U V τ) :
    ∀ η ∈ (TSing X n c).support, IsSmallSimplex U V η := by
  have hsingle : ∀ σ : SingSimplex X n, IsSmallSimplex U V σ →
      ∀ η ∈ (TSing X n (Finsupp.single σ 1)).support, IsSmallSimplex U V η := by
    intro σ hσ η hη
    simp only [TSing, finsuppLift_single, one_smul] at hη
    set d := TAff n n (Finsupp.single stdSimplex.vertex 1)
    have hd : d = ∑ u ∈ d.support, (d u) • Finsupp.single u (1 : ℤ) := by
      conv_lhs => rw [← Finsupp.sum_single d]
      refine Finset.sum_congr rfl fun u _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hd, map_sum, map_sum] at hη
    obtain ⟨u, _, hηu⟩ := mem_support_sum hη
    rw [map_smul, map_smul] at hηu
    have hηu' := mem_support_smul hηu
    simp only [evalAff, chainMap, finsuppLift_single, one_smul] at hηu'
    have heq := mem_support_single hηu'
    subst heq
    exact isSmall_comp hσ (affToSing u)
  have hsum : c = ∑ τ ∈ c.support, (c τ) • Finsupp.single τ (1 : ℤ) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    refine Finset.sum_congr rfl fun τ _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  intro η hη
  rw [hsum, map_sum] at hη
  obtain ⟨τ, hτ, hητ⟩ := mem_support_sum hη
  rw [map_smul] at hητ
  exact hsingle τ (hc τ hτ) η (mem_support_smul hητ)

private lemma sdSing_iter_ge_small {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {n : ℕ} (σ : SingSimplex X n) {j : ℕ} (hj : subdivCount hU hV hUV n σ ≤ j) :
    ∀ τ ∈ (((sdSing X n)^[j]) (Finsupp.single σ 1)).support, IsSmallSimplex U V τ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  induction r with
  | zero =>
    intro τ hτ
    obtain ⟨w, hw, rfl⟩ := sdSing_iter_support_subset X n σ _ τ hτ
    exact subdivCount_spec hU hV hUV n σ w hw
  | succ r ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact sdSing_preserves_small (ih (Nat.le_add_right _ _))

/-- Hatcher's small-simplex chain homotopy `D_small`. -/
private noncomputable def D_small {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) :
    SingChain X n →ₗ[ℤ] SingChain X (n + 1) :=
  finsuppLift fun σ =>
    ∑ j ∈ Finset.range (subdivCount hU hV hUV n σ),
      TSing X n (((sdSing X n)^[j]) (Finsupp.single σ 1))

private noncomputable def rho_small {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∀ n : ℕ, SingChain X n →ₗ[ℤ] SingChain X n
  | 0 => LinearMap.id
  | n + 1 =>
    LinearMap.id +
      (chainBoundary X (n + 1)).comp (D_small hU hV hUV (n + 1)) +
      (D_small hU hV hUV n).comp (chainBoundary X n)

private lemma chainBoundary_sdSing_iter (X : Type*) [TopologicalSpace X] (n : ℕ) :
    ∀ (j : ℕ) (c : SingChain X (n + 1)),
      chainBoundary X n (((sdSing X (n + 1))^[j]) c) = ((sdSing X n)^[j]) (chainBoundary X n c)
  | 0, _ => rfl
  | j + 1, c => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', chainBoundary_sdSing,
      chainBoundary_sdSing_iter X n j c]

private lemma chainBoundary_chainBoundary (X : Type*) [TopologicalSpace X] (n : ℕ)
    (c : SingChain X (n + 2)) :
    chainBoundary X n (chainBoundary X (n + 1) c) = 0 := by
  have h1 : ∀ α : SingSimplex X n → ℤ, evalCochain α (chainBoundary X n (chainBoundary X (n +
    1) c)) = 0 := by
    intro α
    rw [← evalCochain_coboundary, ← evalCochain_coboundary]
    have hδδ : coboundary X ℤ (n + 1) (coboundary X ℤ n α) = 0 := by
      -- Prove via dual of `affBoundary_affBoundary`!
      ext σ
      have h2 := evalCochain_coboundary (k := ℤ) (n + 1) (coboundary X ℤ n α) (Finsupp.single σ 1)
      rw [evalCochain_single, Int.cast_one, one_mul, evalCochain_coboundary] at h2
      rw [h2]
      have hbd1 : chainBoundary X (n + 1) (Finsupp.single σ 1) =
          chainMap σ (n + 1) (evalAff (n + 2) (n + 1) (affBoundary (n + 2) (n + 1)
            (Finsupp.single stdSimplex.vertex 1))) := by
        rw [evalAff_boundary, chainMap_comp_boundary]
        simp [evalAff, chainMap, finsuppLift_single, affToSing_vertex]
      rw [hbd1, ← chainMap_comp_boundary, ← evalAff_boundary, affBoundary_affBoundary,
        map_zero, map_zero, show evalCochain α 0 = 0 from by simp [evalCochain]]
      rfl
    rw [hδδ]; simp [evalCochain]
  classical
  ext σ
  have := h1 (fun τ => if τ = σ then 1 else 0)
  rw [show evalCochain (fun τ => if τ = σ then (1 : ℤ) else 0)
      (chainBoundary X n (chainBoundary X (n + 1) c)) =
      (chainBoundary X n (chainBoundary X (n + 1) c)) σ by
    unfold evalCochain
    rw [Finsupp.sum]
    by_cases hmem : σ ∈ (chainBoundary X n (chainBoundary X (n + 1) c)).support
    · rw [Finset.sum_eq_single σ]
      · simp
      · intro τ _ hne; simp [hne]
      · intro h; exact absurd hmem h
    · rw [Finsupp.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun τ hτ => ?_
      have hne : τ ≠ σ := fun h => hmem (h ▸ hτ)
      simp [hne]] at this
  exact this

private lemma chainBoundary_rho_small {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∀ (n : ℕ) (c : SingChain X (n + 1)),
      chainBoundary X n (rho_small hU hV hUV (n + 1) c) =
        rho_small hU hV hUV n (chainBoundary X n c)
  | 0, c => by
    simp only [rho_small, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      map_add, chainBoundary_chainBoundary, add_zero]
    have hD0 : D_small hU hV hUV 0 = 0 := by
      apply LinearMap.ext; intro c
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add c₁ c₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | single σ r =>
        simp only [D_small, finsuppLift_single, LinearMap.zero_apply]
        have hz : ∑ j ∈ Finset.range (subdivCount hU hV hUV 0 σ),
            TSing X 0 (((sdSing X 0)^[j]) (Finsupp.single σ 1)) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            induction (((sdSing X 0)^[j]) (Finsupp.single σ 1)) using Finsupp.induction_linear with
            | zero => simp
            | add a b iha ihb => simp [iha, ihb]
            | single _ _ => simp [TSing, TAff, finsuppLift_single]
        rw [hz, smul_zero]
    rw [hD0, LinearMap.zero_apply, map_zero, add_zero]
  | n + 1, c => by
    simp only [rho_small, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
      map_add, chainBoundary_chainBoundary, add_zero, map_zero]

private lemma rho_small_of_isSmall {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∀ (n : ℕ) (σ : SingSimplex X n), IsSmallSimplex U V σ →
      rho_small hU hV hUV n (Finsupp.single σ 1) = Finsupp.single σ 1
  | 0, _, _ => rfl
  | n + 1, σ, hσ => by
    have hm : subdivCount hU hV hUV (n + 1) σ = 0 := subdivCount_eq_zero_of_isSmall hU hV hUV hσ
    have hD1 : D_small hU hV hUV (n + 1) (Finsupp.single σ 1) = 0 := by
      simp [D_small, finsuppLift_single, hm]
    have hD0 : D_small hU hV hUV n (chainBoundary X n (Finsupp.single σ 1)) = 0 := by
      simp only [chainBoundary, finsuppLift_single, one_smul, map_sum, map_smul]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hmi : subdivCount hU hV hUV n (σ.comp (faceMap n i)) = 0 :=
        Nat.eq_zero_of_le_zero (hm ▸ subdivCount_face_le hU hV hUV n σ i)
      simp [D_small, finsuppLift_single, hmi]
    simp [rho_small, hD1, hD0]

private lemma rho_small_support_small {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) :
    ∀ (n : ℕ) (σ : SingSimplex X n) (τ : SingSimplex X n),
      τ ∈ (rho_small hU hV hUV n (Finsupp.single σ 1)).support → IsSmallSimplex U V τ
  | 0, σ, τ, hτ => by
    have heq := mem_support_single hτ
    subst heq
    have hx : τ (stdSimplex.vertex 0) ∈ U ∪ V := by rw [hUV]; exact Set.mem_univ _
    rcases hx with h | h
    · left; rintro _ ⟨t, rfl⟩; rwa [Subsingleton.elim t (stdSimplex.vertex 0)]
    · right; rintro _ ⟨t, rfl⟩; rwa [Subsingleton.elim t (stdSimplex.vertex 0)]
  | n + 1, σ, τ, hτ => by
    let m := subdivCount hU hV hUV (n + 1) σ
    have htelesc :
        chainBoundary X (n + 1) (D_small hU hV hUV (n + 1) (Finsupp.single σ 1)) +
          ∑ j ∈ Finset.range m,
            TSing X n (((sdSing X n)^[j]) (chainBoundary X n (Finsupp.single σ 1))) =
        ((sdSing X (n + 1))^[m]) (Finsupp.single σ 1) - Finsupp.single σ 1 := by
      rw [D_small, finsuppLift_single, one_smul, map_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ j : ℕ,
          chainBoundary X (n + 1) (TSing X (n + 1) (((sdSing X (n +
            1))^[j]) (Finsupp.single σ 1))) +
            TSing X n (((sdSing X n)^[j]) (chainBoundary X n (Finsupp.single σ 1))) =
          ((sdSing X (n + 1))^[j + 1]) (Finsupp.single σ 1) -
            ((sdSing X (n + 1))^[j]) (Finsupp.single σ 1) := fun j => by
        rw [← chainBoundary_sdSing_iter, chainBoundary_TSing_succ, Function.iterate_succ_apply']
      calc ∑ j ∈ Finset.range m,
              (chainBoundary X (n + 1) (TSing X (n + 1) (((sdSing X (n +
                1))^[j]) (Finsupp.single σ 1))) +
                TSing X n (((sdSing X n)^[j]) (chainBoundary X n (Finsupp.single σ 1))))
          = ∑ j ∈ Finset.range m,
              (((sdSing X (n + 1))^[j + 1]) (Finsupp.single σ 1) -
                ((sdSing X (n + 1))^[j]) (Finsupp.single σ 1)) :=
            Finset.sum_congr rfl fun j _ => hterm j
        _ = ((sdSing X (n + 1))^[m]) (Finsupp.single σ 1) - Finsupp.single σ 1 :=
            Finset.sum_range_sub (fun j => ((sdSing X (n + 1))^[j]) (Finsupp.single σ 1)) m
    have hdecomp : rho_small hU hV hUV (n + 1) (Finsupp.single σ 1) =
        ((sdSing X (n + 1))^[m]) (Finsupp.single σ 1) -
          ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
            ∑ j ∈ Finset.Ico (subdivCount hU hV hUV n (σ.comp (faceMap n i))) m,
              TSing X n (((sdSing X n)^[j]) (Finsupp.single (σ.comp (faceMap n i)) 1)) := by
      have hrem : D_small hU hV hUV n (chainBoundary X n (Finsupp.single σ 1)) -
          ∑ j ∈ Finset.range m,
            TSing X n (((sdSing X n)^[j]) (chainBoundary X n (Finsupp.single σ 1))) =
          -(∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
            ∑ j ∈ Finset.Ico (subdivCount hU hV hUV n (σ.comp (faceMap n i))) m,
              TSing X n (((sdSing X n)^[j]) (Finsupp.single (σ.comp (faceMap n i)) 1))) := by
        have hsd_bd : ∀ j, ((sdSing X n)^[j]) (chainBoundary X n (Finsupp.single σ 1)) =
            ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
              ((sdSing X n)^[j]) (Finsupp.single (σ.comp (faceMap n i)) 1) := by
          intro j
          induction j with
          | zero => simp [chainBoundary, finsuppLift_single]
          | succ j ih =>
            rw [Function.iterate_succ_apply', ih, map_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [map_smul, Function.iterate_succ_apply']
        simp_rw [hsd_bd, map_sum, map_smul]
        rw [Finset.sum_comm]
        simp only [chainBoundary, D_small, finsuppLift_single, one_smul, map_sum, map_smul]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.smul_sum, ← smul_sub, ← smul_neg]
        congr 1
        have hle := subdivCount_face_le hU hV hUV n σ i
        have hsplit := Finset.sum_range_add_sum_Ico
          (fun j => TSing X n (((sdSing X n)^[j]) (Finsupp.single (σ.comp (faceMap n i)) 1))) hle
        rw [← hsplit]; abel
      have h1 : rho_small hU hV hUV (n + 1) (Finsupp.single σ 1) =
          (Finsupp.single σ 1 +
            chainBoundary X (n + 1) (D_small hU hV hUV (n + 1) (Finsupp.single σ 1)) +
            ∑ j ∈ Finset.range m,
              TSing X n (((sdSing X n)^[j]) (chainBoundary X n (Finsupp.single σ 1)))) +
          (D_small hU hV hUV n (chainBoundary X n (Finsupp.single σ 1)) -
            ∑ j ∈ Finset.range m,
              TSing X n (((sdSing X n)^[j]) (chainBoundary X n (Finsupp.single σ 1)))) := by
        simp only [rho_small, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply]
        abel
      rw [h1, add_assoc (Finsupp.single σ 1), htelesc, add_sub_cancel, hrem, sub_eq_add_neg]
    rw [hdecomp, sub_eq_add_neg] at hτ
    rcases mem_support_add hτ with h1 | h2
    · exact sdSing_iter_ge_small hU hV hUV σ le_rfl τ h1
    · rw [Finsupp.support_neg] at h2
      obtain ⟨i, _, hi⟩ := mem_support_sum h2
      obtain ⟨j, hj, hjτ⟩ := mem_support_sum (mem_support_smul hi)
      exact TSing_preserves_small
        (sdSing_iter_ge_small hU hV hUV (σ.comp (faceMap n i)) (Finset.mem_Ico.mp hj).1) τ hjτ

private noncomputable def rhoStar {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) (α : SingSimplex X n → k) : SingSimplex X n → k :=
  fun σ => evalCochain α (rho_small hU hV hUV n (Finsupp.single σ 1))

private noncomputable def DStar {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) (α : SingSimplex X (n + 1) → k) : SingSimplex X n → k :=
  fun σ => evalCochain α (D_small hU hV hUV n (Finsupp.single σ 1))

private lemma rhoStar_congr_small {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {n : ℕ} {α₁ α₂ : SingSimplex X n → k}
    (h : ∀ σ, IsSmallSimplex U V σ → α₁ σ = α₂ σ) :
    rhoStar hU hV hUV n α₁ = rhoStar hU hV hUV n α₂ := by
  funext σ
  simp only [rhoStar, evalCochain, Finsupp.sum]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [h τ (rho_small_support_small hU hV hUV n σ τ hτ)]

private lemma rhoStar_apply_of_isSmall {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    {n : ℕ} (α : SingSimplex X n → k) {σ : SingSimplex X n} (hσ : IsSmallSimplex U V σ) :
    rhoStar hU hV hUV n α σ = α σ := by
  simp [rhoStar, rho_small_of_isSmall hU hV hUV n σ hσ, evalCochain_single]

private lemma coboundary_rhoStar {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) (α : SingSimplex X n → k) :
    coboundary X k n (rhoStar hU hV hUV n α) = rhoStar hU hV hUV (n + 1) (coboundary X k n α) := by
  funext σ
  have h1 : coboundary X k n (rhoStar hU hV hUV n α) σ =
      evalCochain (rhoStar hU hV hUV n α) (chainBoundary X n (Finsupp.single σ 1)) := by
    rw [← evalCochain_coboundary, evalCochain_single, Int.cast_one, one_mul]
  have h2 : ∀ c : SingChain X n,
      evalCochain (rhoStar hU hV hUV n α) c = evalCochain α (rho_small hU hV hUV n c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp [evalCochain]
    | add c₁ c₂ ih₁ ih₂ => rw [evalCochain_add, map_add, evalCochain_add, ih₁, ih₂]
    | single τ r =>
      rw [evalCochain_single, rhoStar,
        show Finsupp.single τ r = r • Finsupp.single τ 1 by rw [Finsupp.smul_single]; simp,
        map_smul, evalCochain_smul]
  rw [h1, h2, ← chainBoundary_rho_small, ← evalCochain_coboundary]; rfl

private lemma rhoStar_sub_id_succ {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (n : ℕ) (α : SingSimplex X (n + 1) → k) :
    rhoStar hU hV hUV (n + 1) α - α =
      coboundary X k n (DStar hU hV hUV n α) + DStar hU hV hUV (n + 1) (coboundary X k (n +
        1) α) := by
  funext σ
  simp only [Pi.sub_apply, Pi.add_apply, rhoStar, rho_small, LinearMap.add_apply,
    LinearMap.id_apply,
    LinearMap.comp_apply, evalCochain_add, evalCochain_single, Int.cast_one, one_mul]
  have hD : ∀ c : SingChain X n,
      evalCochain (DStar hU hV hUV n α) c = evalCochain α (D_small hU hV hUV n c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp [evalCochain]
    | add c₁ c₂ ih₁ ih₂ => rw [evalCochain_add, map_add, evalCochain_add, ih₁, ih₂]
    | single τ r =>
      rw [evalCochain_single, DStar,
        show Finsupp.single τ r = r • Finsupp.single τ 1 by rw [Finsupp.smul_single]; simp,
        map_smul, evalCochain_smul]
  have h1 : coboundary X k n (DStar hU hV hUV n α) σ =
      evalCochain α (D_small hU hV hUV n (chainBoundary X n (Finsupp.single σ 1))) := by
    rw [← hD, ← evalCochain_coboundary, evalCochain_single, Int.cast_one, one_mul]
  have h2 : DStar hU hV hUV (n + 1) (coboundary X k (n + 1) α) σ =
      evalCochain α (chainBoundary X (n + 1) (D_small hU hV hUV (n + 1) (Finsupp.single σ 1))) := by
    rw [DStar, evalCochain_coboundary]
  rw [h1, h2]; ring

/-! #### Explicit Linear Mayer-Vietoris Connecting Map `mvDelta` -/

private noncomputable def inclU {X : Type*} [TopologicalSpace X] (U : Set X) : C(↥U, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private noncomputable def inclUV_left {X : Type*} [TopologicalSpace X] (U V : Set X) :
    C(↥(U ∩ V), ↥U) :=
  ⟨fun x => ⟨x.1, x.2.1⟩, Continuous.subtype_mk continuous_subtype_val _⟩

private noncomputable def inclUV_right {X : Type*} [TopologicalSpace X] (U V : Set X) :
    C(↥(U ∩ V), ↥V) :=
  ⟨fun x => ⟨x.1, x.2.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩

private noncomputable def liftSimplex {X : Type*} [TopologicalSpace X] {S : Set X} {n : ℕ}
    (σ : SingSimplex X n) (h : Set.range σ ⊆ S) : SingSimplex ↥S n :=
  ⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, Continuous.subtype_mk σ.continuous _⟩

private noncomputable def extU {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    (U V : Set X) (n : ℕ) (α : SingSimplex ↥(U ∩ V) n → k) : SingSimplex ↥U n → k :=
  fun σ =>
    @dite _ (Set.range ((inclU U).comp σ) ⊆ V) (Classical.propDecidable _)
      (fun h => α (liftSimplex ((inclU U).comp σ) (fun _ ⟨t, ht⟩ => ⟨ht ▸ (σ t).2, h ⟨t, ht⟩⟩)))
      (fun _ => 0)

private lemma extU_restrict {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    (U V : Set X) (n : ℕ) (α : SingSimplex ↥(U ∩ V) n → k) :
    cochainPullback k (inclUV_left U V) n (extU U V n α) = α := by
  classical
  funext τ
  have h : Set.range ((inclU U).comp ((inclUV_left U V).comp τ)) ⊆ V := by
    rintro _ ⟨t, rfl⟩; exact (τ t).2.2
  simp only [cochainPullback, LinearMap.funLeft_apply, extU, dif_pos h]
  rfl

private noncomputable def glueSmall {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    (U V : Set X) (n : ℕ) (φU : SingSimplex ↥U n → k) (φV : SingSimplex ↥V n → k) :
    SingSimplex X n → k :=
  fun σ =>
    @dite _ (Set.range σ ⊆ U) (Classical.propDecidable _)
      (fun hU => φU (liftSimplex σ hU))
      (fun _ => @dite _ (Set.range σ ⊆ V) (Classical.propDecidable _)
        (fun hV => φV (liftSimplex σ hV))
        (fun _ => 0))

private lemma glueSmall_apply_U {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    (U V : Set X) {n : ℕ} (φU : SingSimplex ↥U n → k) (φV : SingSimplex ↥V n → k)
    {σ : SingSimplex X n} (hU : Set.range σ ⊆ U) :
    glueSmall U V n φU φV σ = φU (liftSimplex σ hU) := by
  classical simp [glueSmall, dif_pos hU]

private lemma glueSmall_apply_V {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    (U V : Set X) {n : ℕ} {φU : SingSimplex ↥U n → k} {φV : SingSimplex ↥V n → k}
    (hagree : cochainPullback k (inclUV_left U V) n φU = cochainPullback k (inclUV_right U V) n φV)
    {σ : SingSimplex X n} (hV : Set.range σ ⊆ V) :
    glueSmall U V n φU φV σ = φV (liftSimplex σ hV) := by
  classical
  by_cases hU : Set.range σ ⊆ U
  · simp only [glueSmall, dif_pos hU]
    let τ : SingSimplex ↥(U ∩ V) n := liftSimplex σ (fun x hx => ⟨hU hx, hV hx⟩)
    have h1 : liftSimplex σ hU = (inclUV_left U V).comp τ := by ext t; rfl
    have h2 : liftSimplex σ hV = (inclUV_right U V).comp τ := by ext t; rfl
    rw [h1, h2]
    exact congrFun hagree τ
  · simp [glueSmall, dif_neg hU, dif_pos hV]

private lemma coboundary_glueSmall_small {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    (U V : Set X) {n : ℕ} {φU : SingSimplex ↥U n → k} {φV : SingSimplex ↥V n → k}
    (hagree : cochainPullback k (inclUV_left U V) n φU = cochainPullback k (inclUV_right U V) n φV)
    {σ : SingSimplex X (n + 1)} (hσ : IsSmallSimplex U V σ) :
    coboundary X k n (glueSmall U V n φU φV) σ =
      glueSmall U V (n + 1) (coboundary ↥U k n φU) (coboundary ↥V k n φV) σ := by
  rcases hσ with hU | hV
  · rw [coboundary_apply, glueSmall_apply_U U V _ _ hU, coboundary_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Set.range (σ.comp (faceMap n i)) ⊆ U := by
      rintro _ ⟨t, rfl⟩; exact hU ⟨faceMap n i t, rfl⟩
    rw [glueSmall_apply_U U V _ _ hi]; rfl
  · have hagree' : cochainPullback k (inclUV_left U V) (n + 1) (coboundary ↥U k n φU) =
        cochainPullback k (inclUV_right U V) (n + 1) (coboundary ↥V k n φV) := by
      rw [← coboundary_cochainPullback, ← coboundary_cochainPullback, hagree]
    rw [coboundary_apply, glueSmall_apply_V U V hagree' hV, coboundary_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : Set.range (σ.comp (faceMap n i)) ⊆ V := by
      rintro _ ⟨t, rfl⟩; exact hV ⟨faceMap n i t, rfl⟩
    rw [glueSmall_apply_V U V hagree hi]; rfl

private lemma cohomologyMk_eq_zero_iff_mv {X : Type*} [TopologicalSpace X] {k : Type*} [CommRing k]
    (n : ℕ) (α : cocycles X k (n + 1)) :
    cohomologyMk X k (n + 1) α = 0 ↔ ∃ β : SingSimplex X n → k, coboundary X k n β = α.1 := by
  change Submodule.Quotient.mk α = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

private noncomputable def mvDeltaCocycle {X : Type*} [TopologicalSpace X] (k : Type*) [CommRing k]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (m : ℕ)
    (α : cocycles ↥(U ∩ V) k m) : cocycles X k (m + 1) :=
  ⟨rhoStar hU hV hUV (m + 1) (glueSmall U V (m + 1) (coboundary ↥U k m (extU U V m α.1)) 0), by
    have hagree : cochainPullback k (inclUV_left U V) (m + 1) (coboundary ↥U k m (extU U V m α.1)) =
        cochainPullback k (inclUV_right U V) (m + 1) (0 : SingSimplex ↥V (m + 1) → k) := by
      rw [← coboundary_cochainPullback, extU_restrict, α.2, map_zero]
    change coboundary X k (m + 1)
      (rhoStar hU hV hUV (m + 1) (glueSmall U V (m + 1) (coboundary ↥U k m (extU U V m α.1)) 0)) = 0
    rw [coboundary_rhoStar]
    have hzero : ∀ σ, IsSmallSimplex U V σ →
        coboundary X k (m + 1) (glueSmall U V (m + 1) (coboundary ↥U k m (extU U V m α.1)) 0) σ =
          0 := by
      intro σ hσ
      rw [coboundary_glueSmall_small U V hagree hσ]
      have hδδ : coboundary ↥U k (m + 1) (coboundary ↥U k m (extU U V m α.1)) = 0 := by
        ext τ
        have h1 := evalCochain_coboundary (k := k) (m + 1) (coboundary ↥U k m (extU U V m α.1))
          (Finsupp.single τ 1)
        rw [evalCochain_single, Int.cast_one, one_mul, evalCochain_coboundary,
          chainBoundary_chainBoundary] at h1
        simpa [evalCochain] using h1
      rw [hδδ, map_zero]
      classical simp [glueSmall]
    rw [rhoStar_congr_small hU hV hUV hzero]
    funext σ; simp [rhoStar, evalCochain]⟩

private noncomputable def mvDelta {X : Type*} [TopologicalSpace X] (k : Type*) [CommRing k]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (m : ℕ) :
    SingCohomology ↥(U ∩ V) k m →ₗ[k] SingCohomology X k (m + 1) :=
  Submodule.liftQ _
    { toFun := fun α => cohomologyMk X k (m + 1) (mvDeltaCocycle k hU hV hUV m α)
      map_add' := fun α₁ α₂ => by
        rw [← map_add]; congr 1; apply Subtype.ext; funext σ
        have hadd : glueSmall U V (m + 1) (coboundary ↥U k m (extU U V m (α₁.1 + α₂.1))) 0 =
            glueSmall U V (m + 1) (coboundary ↥U k m (extU U V m α₁.1)) 0 +
            glueSmall U V (m + 1) (coboundary ↥U k m (extU U V m α₂.1)) 0 := by
          classical
          funext τ
          have hext : extU U V m (α₁.1 + α₂.1) = extU U V m α₁.1 + extU U V m α₂.1 := by
            funext η; simp only [extU, Pi.add_apply]; split_ifs <;> simp
          rw [hext, map_add]
          simp only [glueSmall, Pi.add_apply]; split_ifs <;> simp
        change evalCochain (glueSmall U V (m + 1) (coboundary ↥U k m (extU U V m (α₁.1 +
          α₂.1))) 0) _ =
          evalCochain (glueSmall U V (m + 1) (coboundary ↥U k m (extU U V m α₁.1)) 0) _ +
          evalCochain (glueSmall U V (m + 1) (coboundary ↥U k m (extU U V m α₂.1)) 0) _
        rw [hadd]
        simp only [evalCochain, Finsupp.sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r α => by
        simp only [RingHom.id_apply]
        rw [← map_smul]; congr 1; apply Subtype.ext; funext σ
        have hsmul : glueSmall U V (m + 1) (coboundary ↥U k m (extU U V m (r • α.1))) 0 =
            r • glueSmall U V (m + 1) (coboundary ↥U k m (extU U V m α.1)) 0 := by
          classical
          funext τ
          have hext : extU U V m (r • α.1) = r • extU U V m α.1 := by
            funext η; simp only [extU, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
          rw [hext, map_smul]
          simp only [glueSmall, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
        change evalCochain (glueSmall U V (m + 1) (coboundary ↥U k m (extU U V m (r • α.1))) 0) _ =
          r * evalCochain (glueSmall U V (m + 1) (coboundary ↥U k m (extU U V m α.1)) 0) _
        rw [hsmul]
        simp only [evalCochain, Finsupp.sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by ring }
    (fun α hα => by
      cases m with
      | zero =>
        have h0 : α.1 = 0 := hα
        have hα0 : α = 0 := Subtype.ext h0
        rw [hα0]; change cohomologyMk X k 1 (mvDeltaCocycle k hU hV hUV 0 0) = 0
        have : mvDeltaCocycle k hU hV hUV 0 0 = 0 := by
          apply Subtype.ext; funext σ
          have hz : glueSmall U V 1 (coboundary ↥U k 0 (extU U V 0 0)) 0 = 0 := by
            classical funext τ
            have he0 : extU U V 0 (0 : SingSimplex ↥(U ∩ V) 0 → k) = 0 := by
              funext η; simp [extU]
            rw [he0, map_zero]; simp [glueSmall]
          change evalCochain (glueSmall U V 1 (coboundary ↥U k 0 (extU U V 0 0)) 0) _ = 0
          rw [hz]; simp [evalCochain]
        rw [this, map_zero]
      | succ r =>
        obtain ⟨β, hβ⟩ := hα
        change cohomologyMk X k (r + 2) (mvDeltaCocycle k hU hV hUV (r + 1) α) = 0
        rw [cohomologyMk_eq_zero_iff_mv]
        let ψU : SingSimplex ↥U (r + 1) → k :=
          extU U V (r + 1) α.1 - coboundary ↥U k r (extU U V r β)
        have hagree : cochainPullback k (inclUV_left U V) (r + 1) ψU =
            cochainPullback k (inclUV_right U V) (r + 1) (0 : SingSimplex ↥V (r + 1) → k) := by
          have hβ' : coboundary ↥(U ∩ V) k r β = α.1 := hβ
          simp only [ψU, map_sub, extU_restrict, ← coboundary_cochainPullback, hβ', sub_self,
            map_zero]
        refine ⟨rhoStar hU hV hUV (r + 1) (glueSmall U V (r + 1) ψU 0), ?_⟩
        rw [coboundary_rhoStar]
        refine rhoStar_congr_small hU hV hUV fun σ hσ => ?_
        rw [coboundary_glueSmall_small U V hagree hσ]
        have hδψ : coboundary ↥U k (r + 1) ψU = coboundary ↥U k (r + 1) (extU U V (r + 1) α.1) := by
          simp only [ψU, map_sub]
          have hδδ : coboundary ↥U k (r + 1) (coboundary ↥U k r (extU U V r β)) = 0 := by
            ext τ
            have h1 := evalCochain_coboundary (k := k) (r + 1) (coboundary ↥U k r (extU U V r β))
              (Finsupp.single τ 1)
            rw [evalCochain_single, Int.cast_one, one_mul, evalCochain_coboundary,
              chainBoundary_chainBoundary] at h1
            simpa [evalCochain] using h1
          rw [hδδ, sub_zero]
        rw [hδψ, map_zero])

lemma mvDelta_surjective {X : Type*} [TopologicalSpace X] (k : Type*) [CommRing k]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (m : ℕ)
    (hHU : Subsingleton (SingCohomology ↥U k (m + 1)))
    (hHV : Subsingleton (SingCohomology ↥V k (m + 1))) :
    Function.Surjective (mvDelta k hU hV hUV m) := by
  intro x
  induction x using Submodule.Quotient.induction_on with
  | H ω =>
    have hωU : cohomologyMk ↥U k (m + 1) (cocyclePullback k (inclU U) (m + 1) ω) = 0 :=
      Subsingleton.elim _ _
    have hωV : cohomologyMk ↥V k (m + 1) (cocyclePullback k (inclU V) (m + 1) ω) = 0 :=
      Subsingleton.elim _ _
    rw [cohomologyMk_eq_zero_iff_mv] at hωU hωV
    obtain ⟨ηU, hηU⟩ := hωU
    obtain ⟨ηV, hηV⟩ := hωV
    let α : cocycles ↥(U ∩ V) k m :=
      ⟨cochainPullback k (inclUV_left U V) m ηU - cochainPullback k (inclUV_right U V) m ηV, by
        show coboundary ↥(U ∩ V) k m _ = 0
        rw [map_sub, coboundary_cochainPullback, coboundary_cochainPullback, hηU, hηV]
        change cochainPullback k (inclUV_left U V) (m + 1) (cochainPullback k (inclU U) (m +
          1) ω.1) -
          cochainPullback k (inclUV_right U V) (m + 1) (cochainPullback k (inclU V) (m + 1) ω.1) = 0
        have heq : (inclU U).comp (inclUV_left U V) = (inclU V).comp (inclUV_right U V) := rfl
        funext τ
        simp only [cochainPullback, LinearMap.funLeft_apply, Pi.sub_apply]
        have hcomp : (inclU U).comp ((inclUV_left U V).comp τ) =
            (inclU V).comp ((inclUV_right U V).comp τ) := rfl
        rw [hcomp, sub_self]; rfl⟩
    refine ⟨cohomologyMk ↥(U ∩ V) k m α, ?_⟩
    change cohomologyMk X k (m + 1) (mvDeltaCocycle k hU hV hUV m α) = cohomologyMk X k (m + 1) ω
    rw [← sub_eq_zero, ← map_sub, cohomologyMk_eq_zero_iff_mv]
    let ζU : SingSimplex ↥U m → k := ηU - extU U V m α.1
    have hagree : cochainPullback k (inclUV_left U V) m ζU =
        cochainPullback k (inclUV_right U V) m ηV := by
      simp only [ζU, map_sub, extU_restrict, α]; abel
    refine ⟨DStar hU hV hUV m ω.1 - rhoStar hU hV hUV m (glueSmall U V m ζU ηV), ?_⟩
    rw [map_sub, coboundary_rhoStar]
    have hhom := rhoStar_sub_id_succ hU hV hUV m ω.1
    rw [ω.2] at hhom
    have hD0 : DStar hU hV hUV (m + 1) (0 : SingSimplex X (m + 2) → k) = 0 := by
      funext τ; simp [DStar, evalCochain]
    rw [hD0, add_zero] at hhom
    have hdiff : rhoStar hU hV hUV (m + 1) (coboundary X k m (glueSmall U V m ζU ηV)) =
        rhoStar hU hV hUV (m + 1) ω.1 - (mvDeltaCocycle k hU hV hUV m α).1 := by
      have h1 : ∀ σ, IsSmallSimplex U V σ →
          coboundary X k m (glueSmall U V m ζU ηV) σ =
            ω.1 σ - glueSmall U V (m + 1) (coboundary ↥U k m (extU U V m α.1)) 0 σ := by
        intro σ hσ
        rw [coboundary_glueSmall_small U V hagree hσ]
        rcases hσ with hσU | hσV
        · rw [glueSmall_apply_U U V _ _ hσU, glueSmall_apply_U U V _ _ hσU]
          simp only [ζU, map_sub, Pi.sub_apply, hηU]; rfl
        · have hagree' : cochainPullback k (inclUV_left U V) (m + 1) (coboundary ↥U k m ζU) =
              cochainPullback k (inclUV_right U V) (m + 1) (coboundary ↥V k m ηV) := by
            rw [← coboundary_cochainPullback, ← coboundary_cochainPullback, hagree]
          have hagree0 : cochainPullback k (inclUV_left U V) (m +
            1) (coboundary ↥U k m (extU U V m α.1)) =
              cochainPullback k (inclUV_right U V) (m + 1) (0 : SingSimplex ↥V (m + 1) → k) := by
            rw [← coboundary_cochainPullback, extU_restrict, α.2, map_zero]
          rw [glueSmall_apply_V U V hagree' hσV, glueSmall_apply_V U V hagree0 hσV, hηV]
          change ω.1 ((inclU V).comp (liftSimplex σ hσV)) = ω.1 σ - 0
          rw [sub_zero]; rfl
      rw [rhoStar_congr_small hU hV hUV h1]
      funext σ
      change evalCochain (ω.1 - _) _ = evalCochain ω.1 _ - evalCochain _ _
      simp only [evalCochain, Finsupp.sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hdiff, ← hhom]
    change (rhoStar hU hV hUV (m + 1) ω.1 - ω.1) -
      (rhoStar hU hV hUV (m + 1) ω.1 - (mvDeltaCocycle k hU hV hUV m α).1) =
      (mvDeltaCocycle k hU hV hUV m α).1 - ω.1
    abel

lemma mvDelta_injective_succ {X : Type*} [TopologicalSpace X] (k : Type*) [CommRing k]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (r : ℕ)
    (hHU : Subsingleton (SingCohomology ↥U k (r + 1)))
    (hHV : Subsingleton (SingCohomology ↥V k (r + 1))) :
    Function.Injective (mvDelta k hU hV hUV (r + 1)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | H α =>
    change cohomologyMk X k (r + 2) (mvDeltaCocycle k hU hV hUV (r + 1) α) = 0 at hx
    rw [cohomologyMk_eq_zero_iff_mv] at hx
    obtain ⟨β, hβ⟩ := hx
    let cU : cocycles ↥U k (r + 1) :=
      ⟨extU U V (r + 1) α.1 - cochainPullback k (inclU U) (r + 1) β, by
        show coboundary ↥U k (r + 1) _ = 0
        rw [map_sub, coboundary_cochainPullback, hβ]
        funext σ
        have hsm : IsSmallSimplex U V ((inclU U).comp σ) :=
          Or.inl (by rintro _ ⟨t, rfl⟩; exact (σ t).2)
        change coboundary ↥U k (r + 1) (extU U V (r + 1) α.1) σ -
          rhoStar hU hV hUV (r + 2) _ ((inclU U).comp σ) = 0
        rw [rhoStar_apply_of_isSmall hU hV hUV _ hsm,
          glueSmall_apply_U U V _ _ (by rintro _ ⟨t, rfl⟩; exact (σ t).2)]
        have hl : liftSimplex ((inclU U).comp σ) (by rintro _ ⟨t, rfl⟩; exact (σ t).2) = σ := by
          ext t; rfl
        rw [hl, sub_self]⟩
    let cV : cocycles ↥V k (r + 1) :=
      ⟨-(cochainPullback k (inclU V) (r + 1) β), by
        show coboundary ↥V k (r + 1) _ = 0
        rw [map_neg, coboundary_cochainPullback, hβ]
        funext σ
        have hsm : IsSmallSimplex U V ((inclU V).comp σ) :=
          Or.inr (by rintro _ ⟨t, rfl⟩; exact (σ t).2)
        have hagree0 : cochainPullback k (inclUV_left U V) (r + 2)
            (coboundary ↥U k (r + 1) (extU U V (r + 1) α.1)) =
            cochainPullback k (inclUV_right U V) (r + 2) (0 : SingSimplex ↥V (r + 2) → k) := by
          rw [← coboundary_cochainPullback, extU_restrict, α.2, map_zero]
        change -(rhoStar hU hV hUV (r + 2) _ ((inclU V).comp σ)) = 0
        rw [rhoStar_apply_of_isSmall hU hV hUV _ hsm,
          glueSmall_apply_V U V hagree0 (by rintro _ ⟨t, rfl⟩; exact (σ t).2)]
        simp⟩
    have hcU0 : cohomologyMk ↥U k (r + 1) cU = 0 := Subsingleton.elim _ _
    have hcV0 : cohomologyMk ↥V k (r + 1) cV = 0 := Subsingleton.elim _ _
    rw [cohomologyMk_eq_zero_iff_mv] at hcU0 hcV0
    obtain ⟨ξU, hξU⟩ := hcU0
    obtain ⟨ξV, hξV⟩ := hcV0
    change cohomologyMk ↥(U ∩ V) k (r + 1) α = 0
    rw [cohomologyMk_eq_zero_iff_mv]
    refine ⟨cochainPullback k (inclUV_left U V) r ξU -
      cochainPullback k (inclUV_right U V) r ξV, ?_⟩
    rw [map_sub, coboundary_cochainPullback, coboundary_cochainPullback, hξU, hξV]
    simp only [cU, cV, map_sub, map_neg, extU_restrict]
    funext τ
    simp only [cochainPullback, LinearMap.funLeft_apply, Pi.sub_apply, Pi.neg_apply]
    have heq : (inclU U).comp ((inclUV_left U V).comp τ) =
      (inclU V).comp ((inclUV_right U V).comp τ) := rfl
    rw [heq]; abel

noncomputable def mvEquivSucc {X : Type*} [TopologicalSpace X] (k : Type*) [CommRing k]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (r : ℕ)
    (hHU1 : Subsingleton (SingCohomology ↥U k (r + 1)))
    (hHV1 : Subsingleton (SingCohomology ↥V k (r + 1)))
    (hHU2 : Subsingleton (SingCohomology ↥U k (r + 2)))
    (hHV2 : Subsingleton (SingCohomology ↥V k (r + 2))) :
    SingCohomology ↥(U ∩ V) k (r + 1) ≃ₗ[k] SingCohomology X k (r + 2) :=
  LinearEquiv.ofBijective (mvDelta k hU hV hUV (r + 1))
    ⟨mvDelta_injective_succ k hU hV hUV r hHU1 hHV1,
     mvDelta_surjective k hU hV hUV (r + 1) hHU2 hHV2⟩

lemma mvDelta_zero_eq_zero_of_const {X : Type*} [TopologicalSpace X] (k : Type*) [CommRing k]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (α : cocycles ↥(U ∩ V) k 0) (c : k) (hconst : ∀ σ, α.1 σ = c) :
    mvDelta k hU hV hUV 0 (cohomologyMk ↥(U ∩ V) k 0 α) = 0 := by
  change cohomologyMk X k 1 (mvDeltaCocycle k hU hV hUV 0 α) = 0
  rw [cohomologyMk_eq_zero_iff_mv]
  let ψU : SingSimplex ↥U 0 → k := extU U V 0 α.1 - fun _ => c
  have hagree : cochainPullback k (inclUV_left U V) 0 ψU =
      cochainPullback k (inclUV_right U V) 0 (0 : SingSimplex ↥V 0 → k) := by
    funext τ
    change extU U V 0 α.1 ((inclUV_left U V).comp τ) - c = 0
    have h1 := congrFun (extU_restrict U V 0 α.1) τ
    simp only [cochainPullback, LinearMap.funLeft_apply] at h1
    rw [h1, hconst τ, sub_self]
  refine ⟨rhoStar hU hV hUV 0 (glueSmall U V 0 ψU 0), ?_⟩
  rw [coboundary_rhoStar]
  refine rhoStar_congr_small hU hV hUV fun σ hσ => ?_
  rw [coboundary_glueSmall_small U V hagree hσ]
  have hδc : coboundary ↥U k 0 (fun _ => c) = 0 := by
    funext τ; rw [coboundary_apply, Fin.sum_univ_two]; simp
  have hδψ : coboundary ↥U k 0 ψU = coboundary ↥U k 0 (extU U V 0 α.1) := by
    simp only [ψU, map_sub, hδc, sub_zero]
  rw [hδψ, map_zero]

lemma mvDelta_zero_eq_zero_imp_const {X : Type*} [TopologicalSpace X] (k : Type*) [CommRing k]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
    (hUconst : ∀ (c : cocycles ↥U k 0) (σ τ : SingSimplex ↥U 0), c.1 σ = c.1 τ)
    (hVconst : ∀ (c : cocycles ↥V k 0) (σ τ : SingSimplex ↥V 0), c.1 σ = c.1 τ)
    (α : cocycles ↥(U ∩ V) k 0)
    (h0 : mvDelta k hU hV hUV 0 (cohomologyMk ↥(U ∩ V) k 0 α) = 0) :
    ∀ σ τ : SingSimplex ↥(U ∩ V) 0, α.1 σ = α.1 τ := by
  change cohomologyMk X k 1 (mvDeltaCocycle k hU hV hUV 0 α) = 0 at h0
  rw [cohomologyMk_eq_zero_iff_mv] at h0
  obtain ⟨β, hβ⟩ := h0
  let cU : cocycles ↥U k 0 :=
    ⟨extU U V 0 α.1 - cochainPullback k (inclU U) 0 β, by
      show coboundary ↥U k 0 _ = 0
      rw [map_sub, coboundary_cochainPullback, hβ]
      funext σ
      have hsm : IsSmallSimplex U V ((inclU U).comp σ) :=
        Or.inl (by rintro _ ⟨t, rfl⟩; exact (σ t).2)
      change coboundary ↥U k 0 (extU U V 0 α.1) σ -
        rhoStar hU hV hUV 1 _ ((inclU U).comp σ) = 0
      rw [rhoStar_apply_of_isSmall hU hV hUV _ hsm,
        glueSmall_apply_U U V _ _ (by rintro _ ⟨t, rfl⟩; exact (σ t).2)]
      have hl : liftSimplex ((inclU U).comp σ) (by rintro _ ⟨t, rfl⟩; exact (σ t).2) = σ := by
        ext t; rfl
      rw [hl, sub_self]⟩
  let cV : cocycles ↥V k 0 :=
    ⟨-(cochainPullback k (inclU V) 0 β), by
      show coboundary ↥V k 0 _ = 0
      rw [map_neg, coboundary_cochainPullback, hβ]
      funext σ
      have hsm : IsSmallSimplex U V ((inclU V).comp σ) :=
        Or.inr (by rintro _ ⟨t, rfl⟩; exact (σ t).2)
      have hagree0 : cochainPullback k (inclUV_left U V) 1
          (coboundary ↥U k 0 (extU U V 0 α.1)) =
          cochainPullback k (inclUV_right U V) 1 (0 : SingSimplex ↥V 1 → k) := by
        rw [← coboundary_cochainPullback, extU_restrict, α.2, map_zero]
      change -(rhoStar hU hV hUV 1 _ ((inclU V).comp σ)) = 0
      rw [rhoStar_apply_of_isSmall hU hV hUV _ hsm,
        glueSmall_apply_V U V hagree0 (by rintro _ ⟨t, rfl⟩; exact (σ t).2)]
      simp⟩
  intro σ τ
  have hrel : ∀ η : SingSimplex ↥(U ∩ V) 0,
      α.1 η = cU.1 ((inclUV_left U V).comp η) - cV.1 ((inclUV_right U V).comp η) := by
    intro η
    have h1 := congrFun (extU_restrict U V 0 α.1) η
    simp only [cochainPullback, LinearMap.funLeft_apply] at h1
    change α.1 η =
      (extU U V 0 α.1 ((inclUV_left U V).comp η) - β ((inclU U).comp ((inclUV_left U V).comp η))) -
      (-(β ((inclU V).comp ((inclUV_right U V).comp η))))
    have heq : (inclU U).comp ((inclUV_left U V).comp η) =
      (inclU V).comp ((inclUV_right U V).comp η) := rfl
    rw [h1, heq]; abel
  rw [hrel σ, hrel τ, hUconst cU _ ((inclUV_left U V).comp τ),
    hVconst cV _ ((inclUV_right U V).comp τ)]


/-! ### Section 4: Sphere Cohomology Ladder and Final Counterexample Assembly -/

private lemma pathConnectedSpace_of_contractible {X : Type*} [TopologicalSpace X]
    [ContractibleSpace X] : PathConnectedSpace X := by
  obtain ⟨x₀, ⟨H⟩⟩ := (contractible_iff_id_nullhomotopic X).mp inferInstance
  refine ⟨⟨x₀⟩, fun x y => ?_⟩
  have hjoin : ∀ z : X, Joined z x₀ := fun z =>
    ⟨{ toFun := fun t => H (t, z)
       continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
       source' := H.map_zero_left z
       target' := H.map_one_left z }⟩
  exact (hjoin x).trans (hjoin y).symm

private lemma pathConnectedSpace_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (h : ContinuousMap.HomotopyEquiv X Y) [PathConnectedSpace Y] :
    PathConnectedSpace X := by
  obtain ⟨y₀⟩ := PathConnectedSpace.nonempty (X := Y)
  obtain ⟨H⟩ := h.left_inv
  refine ⟨⟨h.invFun y₀⟩, fun x₁ x₂ => ?_⟩
  have h1 : Joined (h.invFun (h.toFun x₁)) x₁ :=
    ⟨{ toFun := fun t => H (t, x₁)
       continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
       source' := H.map_zero_left x₁
       target' := H.map_one_left x₁ }⟩
  have h2 : Joined (h.invFun (h.toFun x₂)) x₂ :=
    ⟨{ toFun := fun t => H (t, x₂)
       continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
       source' := H.map_zero_left x₂
       target' := H.map_one_left x₂ }⟩
  have h12 : Joined (h.invFun (h.toFun x₁)) (h.invFun (h.toFun x₂)) :=
    (PathConnectedSpace.joined (h.toFun x₁) (h.toFun x₂)).map h.invFun.continuous
  exact h1.symm.trans (h12.trans h2)

private lemma pathConnectedSpace_sphere_succ (d : ℕ) : PathConnectedSpace (Sphere (d + 1)) := by
  have : ContractibleSpace (sphereUpper (d + 1)) := contractible_sphereUpper (d + 1)
  have : ContractibleSpace (sphereLower (d + 1)) := contractible_sphereLower (d + 1)
  have : PathConnectedSpace (sphereUpper (d + 1)) := pathConnectedSpace_of_contractible
  have : PathConnectedSpace (sphereLower (d + 1)) := pathConnectedSpace_of_contractible
  let i1 : Fin (d + 2) := ⟨1, by omega⟩
  have hi10 : i1 ≠ 0 := fun h => by
    have hval := congrArg Fin.val h
    simp [i1] at hval
  let z₀ : Sphere (d + 1) :=
    ⟨EuclideanSpace.single i1 (1 : ℝ),
      (mem_sphere_iff_sum_sq _).mpr (by
        rw [Finset.sum_eq_single i1]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ i1) h)⟩
  have hzU : z₀ ∈ sphereUpper (d + 1) := by
    change -1 / 2 < (EuclideanSpace.single i1 (1 : ℝ)) 0
    simp [hi10.symm]; norm_num
  have hzL : z₀ ∈ sphereLower (d + 1) := by
    change (EuclideanSpace.single i1 (1 : ℝ)) 0 < 1 / 2
    simp [hi10.symm]
  have hjoin : ∀ x : Sphere (d + 1), Joined x z₀ := fun x => by
    have hx : x ∈ sphereUpper (d + 1) ∪ sphereLower (d + 1) := by
      rw [sphereUpper_union_sphereLower (d + 1)]; exact Set.mem_univ x
    rcases hx with hU | hL
    · exact (PathConnectedSpace.joined (⟨x, hU⟩ : sphereUpper (d + 1)) ⟨z₀, hzU⟩).map
        continuous_subtype_val
    · exact (PathConnectedSpace.joined (⟨x, hL⟩ : sphereLower (d + 1)) ⟨z₀, hzL⟩).map
        continuous_subtype_val
  exact ⟨⟨z₀⟩, fun x y => (hjoin x).trans (hjoin y).symm⟩

private lemma sphere0_coord_eq (x : Sphere 0) : x.1 0 = 1 ∨ x.1 0 = -1 := by
  have h := (mem_sphere_iff_sum_sq x.1).mp x.2
  rw [Fin.sum_univ_one] at h
  exact sq_eq_one_iff.mp h

private noncomputable def sphere0HomeoBool : Sphere 0 ≃ₜ Bool :=
  let toFun : Sphere 0 → Bool := fun x => @decide (0 ≤ x.1 0) (Classical.propDecidable _)
  let invFun : Bool → Sphere 0 := fun b => if b then northPole 0 else southPole 0
  { toFun := toFun
    invFun := invFun
    left_inv := fun x => by
      rcases sphere0_coord_eq x with h | h
      · apply Subtype.ext; ext i; rw [Fin.eq_zero i]
        have ht : toFun x = true := decide_eq_true (by linarith)
        rw [ht]; simp [invFun, northPole, h]
      · apply Subtype.ext; ext i; rw [Fin.eq_zero i]
        have hf : toFun x = false := decide_eq_false (by linarith)
        rw [hf]; simp [invFun, southPole, h]
    right_inv := fun b => by
      cases b
      · exact decide_eq_false (by simp [invFun, southPole])
      · exact decide_eq_true (by simp [invFun, northPole])
    continuous_toFun := by
      rw [continuous_def]
      intro s _
      have hEq : toFun ⁻¹' s = ⋃ (b : Bool) (_ : b ∈ s), toFun ⁻¹' {b} := by
        ext x; simp
      rw [hEq]
      refine isOpen_biUnion fun b _ => ?_
      cases b
      · have hpre : toFun ⁻¹' {false} = sphereLower 0 := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, toFun, decide_eq_false_iff_not,
            sphereLower, Set.mem_ofPred_eq]
          rcases sphere0_coord_eq x with h | h <;> rw [h] <;> norm_num
        rw [hpre]; exact isOpen_sphereLower 0
      · have hpre : toFun ⁻¹' {true} = sphereUpper 0 := by
          ext x
          simp only [Set.mem_preimage, Set.mem_singleton_iff, toFun, decide_eq_true_eq,
            sphereUpper, Set.mem_ofPred_eq]
          rcases sphere0_coord_eq x with h | h <;> rw [h] <;> norm_num
        rw [hpre]; exact isOpen_sphereUpper 0
    continuous_invFun := continuous_of_discreteTopology }

private noncomputable def homotopyEquivOfHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : ContinuousMap.HomotopyEquiv X Y :=
  { toFun := ⟨e, e.continuous⟩
    invFun := ⟨e.symm, e.symm.continuous⟩
    left_inv := by
      have h : (⟨e.symm, e.symm.continuous⟩ : C(Y, X)).comp ⟨e, e.continuous⟩ =
          ContinuousMap.id X := by
        ext x; exact e.left_inv x
      rw [h]
    right_inv := by
      have h : (⟨e, e.continuous⟩ : C(X, Y)).comp ⟨e.symm, e.symm.continuous⟩ =
          ContinuousMap.id Y := by
        ext y; exact e.right_inv y
      rw [h] }

private lemma singCohomology_sphere0_succ (k : Type*) [CommRing k] (n : ℕ) :
    Subsingleton (SingCohomology (Sphere 0) k (n + 1)) := by
  have := singCohomology_bool_succ k n
  let e := cohomologyEquivOfHomotopyEquiv k (homotopyEquivOfHomeomorph sphere0HomeoBool) (n + 1)
  exact ⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩

private lemma singCohomology_sphere_succ_succ_of_prev (k : Type*) [CommRing k] (d r : ℕ)
    (hprev : Subsingleton (SingCohomology (Sphere d) k (r + 1))) :
    Subsingleton (SingCohomology (Sphere (d + 1)) k (r + 2)) := by
  have : ContractibleSpace (sphereUpper (d + 1)) := contractible_sphereUpper (d + 1)
  have : ContractibleSpace (sphereLower (d + 1)) := contractible_sphereLower (d + 1)
  obtain ⟨hInter⟩ := nonempty_sphereInterHomotopyEquiv d
  let e1 := cohomologyEquivOfHomotopyEquiv k hInter (r + 1)
  let e2 := mvEquivSucc k (isOpen_sphereUpper (d + 1)) (isOpen_sphereLower (d + 1))
    (sphereUpper_union_sphereLower (d + 1)) r
    (singCohomology_contractible_succ k r) (singCohomology_contractible_succ k r)
    (singCohomology_contractible_succ k (r + 1)) (singCohomology_contractible_succ k (r + 1))
  let e := e1.trans e2
  exact ⟨fun a b => e.symm.injective (hprev.elim _ _)⟩

private lemma nontrivial_sphere_succ_succ_of_prev (k : Type*) [CommRing k] (d r : ℕ)
    (hprev : Nontrivial (SingCohomology (Sphere d) k (r + 1))) :
    Nontrivial (SingCohomology (Sphere (d + 1)) k (r + 2)) := by
  have : ContractibleSpace (sphereUpper (d + 1)) := contractible_sphereUpper (d + 1)
  have : ContractibleSpace (sphereLower (d + 1)) := contractible_sphereLower (d + 1)
  obtain ⟨hInter⟩ := nonempty_sphereInterHomotopyEquiv d
  let e1 := cohomologyEquivOfHomotopyEquiv k hInter (r + 1)
  let e2 := mvEquivSucc k (isOpen_sphereUpper (d + 1)) (isOpen_sphereLower (d + 1))
    (sphereUpper_union_sphereLower (d + 1)) r
    (singCohomology_contractible_succ k r) (singCohomology_contractible_succ k r)
    (singCohomology_contractible_succ k (r + 1)) (singCohomology_contractible_succ k (r + 1))
  let e := e1.trans e2
  obtain ⟨a, b, hab⟩ := hprev.exists_pair_ne
  exact ⟨⟨e a, e b, fun h => hab (e.injective h)⟩⟩

private lemma singCohomology_sphere_one_of_pathConnected_prev (k : Type*) [CommRing k] (d : ℕ)
    [PathConnectedSpace (Sphere d)] :
    Subsingleton (SingCohomology (Sphere (d + 1)) k 1) := by
  have : ContractibleSpace (sphereUpper (d + 1)) := contractible_sphereUpper (d + 1)
  have : ContractibleSpace (sphereLower (d + 1)) := contractible_sphereLower (d + 1)
  obtain ⟨hInter⟩ := nonempty_sphereInterHomotopyEquiv d
  have : PathConnectedSpace ↥(sphereUpper (d + 1) ∩ sphereLower (d + 1)) :=
    pathConnectedSpace_of_homotopyEquiv hInter
  have hsurj := mvDelta_surjective k (isOpen_sphereUpper (d + 1)) (isOpen_sphereLower (d + 1))
    (sphereUpper_union_sphereLower (d + 1)) 0
    (singCohomology_contractible_succ k 0) (singCohomology_contractible_succ k 0)
  have hzero : ∀ x : SingCohomology (Sphere (d + 1)) k 1, x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := hsurj x
    induction y using Submodule.Quotient.induction_on with
    | H α =>
      obtain ⟨p₀⟩ := PathConnectedSpace.nonempty
        (X := ↥(sphereUpper (d + 1) ∩ sphereLower (d + 1)))
      have hconst : ∀ σ : SingSimplex ↥(sphereUpper (d + 1) ∩ sphereLower (d + 1)) 0,
          α.1 σ = α.1 (evalZeroSimplex p₀) := by
        intro σ
        have hσ : σ = evalZeroSimplex (σ (stdSimplex.vertex 0)) := by
          apply ContinuousMap.ext; intro t
          exact congrArg σ (Subsingleton.elim t (stdSimplex.vertex 0))
        rw [hσ]
        exact cocycle_zero_eq_of_joined k α (PathConnectedSpace.joined _ p₀)
      exact mvDelta_zero_eq_zero_of_const k (isOpen_sphereUpper (d + 1))
        (isOpen_sphereLower (d + 1)) (sphereUpper_union_sphereLower (d + 1)) α _ hconst
  exact ⟨fun a b => by rw [hzero a, hzero b]⟩

private lemma nontrivial_singCohomology_sphere1_one (k : Type*) [CommRing k] [Nontrivial k] :
    Nontrivial (SingCohomology (Sphere 1) k 1) := by
  have : ContractibleSpace (sphereUpper 1) := contractible_sphereUpper 1
  have : ContractibleSpace (sphereLower 1) := contractible_sphereLower 1
  have : PathConnectedSpace (sphereUpper 1) := pathConnectedSpace_of_contractible
  have : PathConnectedSpace (sphereLower 1) := pathConnectedSpace_of_contractible
  obtain ⟨hInter⟩ := nonempty_sphereInterHomotopyEquiv 0
  let hBool := hInter.trans (homotopyEquivOfHomeomorph sphere0HomeoBool)
  obtain ⟨HR⟩ := hBool.right_inv
  have hgf : ∀ b : Bool, hBool.toFun (hBool.invFun b) = b := by
    intro b
    let γ : C(unitInterval, Bool) :=
      ⟨fun t => HR (t, b), HR.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hclopen : IsClopen (γ ⁻¹' {γ 0}) :=
      ⟨(isClosed_discrete {γ 0}).preimage γ.continuous,
       (isOpen_discrete {γ 0}).preimage γ.continuous⟩
    have hne : (γ ⁻¹' {γ 0}).Nonempty := ⟨0, rfl⟩
    have huniv : γ ⁻¹' {γ 0} = Set.univ := (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
    have h1 : γ 1 = γ 0 := by
      have hm : (1 : unitInterval) ∈ γ ⁻¹' {γ 0} := by rw [huniv]; exact Set.mem_univ _
      exact hm
    have h0' : γ 0 = hBool.toFun (hBool.invFun b) := HR.map_zero_left b
    have h1' : γ 1 = b := HR.map_one_left b
    rw [← h0', ← h1, h1']
  let β : cocycles Bool k 0 :=
    ⟨fun σ => if σ (stdSimplex.vertex 0) then (1 : k) else 0, by
      show coboundary Bool k 0 _ = 0
      funext σ
      rw [coboundary_apply, Fin.sum_univ_two]
      let γ : C(unitInterval, Bool) :=
        σ.comp ⟨stdSimplexHomeomorphUnitInterval.symm,
          stdSimplexHomeomorphUnitInterval.symm.continuous⟩
      have hclopen : IsClopen (γ ⁻¹' {γ 0}) :=
        ⟨(isClosed_discrete {γ 0}).preimage γ.continuous,
         (isOpen_discrete {γ 0}).preimage γ.continuous⟩
      have hne : (γ ⁻¹' {γ 0}).Nonempty := ⟨0, rfl⟩
      have huniv : γ ⁻¹' {γ 0} = Set.univ := (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
      have hσ_const : ∀ s : stdSimplex ℝ (Fin 2), σ s = γ 0 := fun s => by
        have hm : stdSimplexHomeomorphUnitInterval s ∈ γ ⁻¹' {γ 0} := by
          rw [huniv]; exact Set.mem_univ _
        simpa [γ] using hm
      change (-1 : k) ^ 0 * (if σ (faceMap 0 0 (stdSimplex.vertex 0)) then (1 : k) else 0) +
        (-1 : k) ^ 1 * (if σ (faceMap 0 1 (stdSimplex.vertex 0)) then (1 : k) else 0) = 0
      rw [hσ_const, hσ_const]; ring⟩
  let α : cocycles ↥(sphereUpper 1 ∩ sphereLower 1) k 0 := cocyclePullback k hBool.toFun 0 β
  have hUconst : ∀ (c : cocycles (sphereUpper 1) k 0) (σ τ : SingSimplex (sphereUpper 1) 0),
      c.1 σ = c.1 τ := fun c σ τ => by
    have hσ : σ = evalZeroSimplex (σ (stdSimplex.vertex 0)) := by
      apply ContinuousMap.ext; intro t
      exact congrArg σ (Subsingleton.elim t (stdSimplex.vertex 0))
    have hτ : τ = evalZeroSimplex (τ (stdSimplex.vertex 0)) := by
      apply ContinuousMap.ext; intro t
      exact congrArg τ (Subsingleton.elim t (stdSimplex.vertex 0))
    rw [hσ, hτ]; exact cocycle_zero_eq_of_joined k c (PathConnectedSpace.joined _ _)
  have hVconst : ∀ (c : cocycles (sphereLower 1) k 0) (σ τ : SingSimplex (sphereLower 1) 0),
      c.1 σ = c.1 τ := fun c σ τ => by
    have hσ : σ = evalZeroSimplex (σ (stdSimplex.vertex 0)) := by
      apply ContinuousMap.ext; intro t
      exact congrArg σ (Subsingleton.elim t (stdSimplex.vertex 0))
    have hτ : τ = evalZeroSimplex (τ (stdSimplex.vertex 0)) := by
      apply ContinuousMap.ext; intro t
      exact congrArg τ (Subsingleton.elim t (stdSimplex.vertex 0))
    rw [hσ, hτ]; exact cocycle_zero_eq_of_joined k c (PathConnectedSpace.joined _ _)
  have hne : mvDelta k (isOpen_sphereUpper 1) (isOpen_sphereLower 1)
      (sphereUpper_union_sphereLower 1) 0
      (cohomologyMk ↥(sphereUpper 1 ∩ sphereLower 1) k 0 α) ≠ 0 := by
    intro h0
    have hconst := mvDelta_zero_eq_zero_imp_const k (isOpen_sphereUpper 1) (isOpen_sphereLower 1)
      (sphereUpper_union_sphereLower 1) hUconst hVconst α h0
    have hFT := hconst (evalZeroSimplex (hBool.invFun false)) (evalZeroSimplex (hBool.invFun true))
    change (if hBool.toFun (hBool.invFun false) then (1 : k) else 0) =
      (if hBool.toFun (hBool.invFun true) then (1 : k) else 0) at hFT
    rw [hgf false, hgf true] at hFT
    simp only [Bool.false_eq_true, ↓reduceIte] at hFT
    exact zero_ne_one hFT
  exact ⟨⟨_, 0, hne⟩⟩

private lemma singCohomology_sphere1_ge_two (k : Type*) [CommRing k] (r : ℕ) :
    Subsingleton (SingCohomology (Sphere 1) k (r + 2)) :=
  singCohomology_sphere_succ_succ_of_prev k 0 r (singCohomology_sphere0_succ k r)

private lemma singCohomology_sphere2_one (k : Type*) [CommRing k] :
    Subsingleton (SingCohomology (Sphere 2) k 1) := by
  have : PathConnectedSpace (Sphere 1) := pathConnectedSpace_sphere_succ 0
  exact singCohomology_sphere_one_of_pathConnected_prev k 1

private lemma nontrivial_singCohomology_sphere2_two (k : Type*) [CommRing k] [Nontrivial k] :
    Nontrivial (SingCohomology (Sphere 2) k 2) :=
  nontrivial_sphere_succ_succ_of_prev k 1 0 (nontrivial_singCohomology_sphere1_one k)

private lemma singCohomology_sphere2_ge_three (k : Type*) [CommRing k] (r : ℕ) :
    Subsingleton (SingCohomology (Sphere 2) k (r + 3)) :=
  singCohomology_sphere_succ_succ_of_prev k 1 (r + 1) (singCohomology_sphere1_ge_two k r)

private lemma singCohomology_sphere3_one (k : Type*) [CommRing k] :
    Subsingleton (SingCohomology (Sphere 3) k 1) := by
  have : PathConnectedSpace (Sphere 2) := pathConnectedSpace_sphere_succ 1
  exact singCohomology_sphere_one_of_pathConnected_prev k 2

private lemma singCohomology_sphere3_two (k : Type*) [CommRing k] :
    Subsingleton (SingCohomology (Sphere 3) k 2) :=
  singCohomology_sphere_succ_succ_of_prev k 2 0 (singCohomology_sphere2_one k)

private lemma nontrivial_singCohomology_sphere3_three (k : Type*) [CommRing k] [Nontrivial k] :
    Nontrivial (SingCohomology (Sphere 3) k 3) :=
  nontrivial_sphere_succ_succ_of_prev k 2 1 (nontrivial_singCohomology_sphere2_two k)

end MO169027

open MO169027 OMA.S_mo_169027

/-- Disproof of MathOverflow 169027 using `B = S^2`, `E = P_{x_0} S^2`, `A = S^3`,
`f₀ = const_{x_0}`, and `f₁ = hopfMap`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_169027.main) := by
  rintro ⟨k, hk, hmain⟩
  let : Field k := hk
  let b₀ : Sphere 2 := northPole 2
  let p : C(PathSpace (Sphere 2) b₀, Sphere 2) := pathEndEval (Sphere 2) b₀
  let f₀ : C(Sphere 3, Sphere 2) := ContinuousMap.const (Sphere 3) b₀
  let f₁ : C(Sphere 3, Sphere 2) := hopfMap
  have hfib : IsHurewiczFibration p := isHurewiczFibration_pathEndEval (Sphere 2) b₀
  have hsc : SimplyConnectedSpace (Sphere 2) := simplyConnectedSpace_sphere2
  have hcwB : IsFiniteCWComplex (Sphere 2) := isFiniteCWComplex_sphere 2
  have hcwA : IsFiniteCWComplex (Sphere 3) := isFiniteCWComplex_sphere 3
  have hhtE : HasFiniteComplexHomotopyType (PathSpace (Sphere 2) b₀) :=
    hasFiniteComplexHomotopyType_of_contractible
  have hloop : ∃ b : Sphere 2, Nonempty (↥(p ⁻¹' {b}) ≃ₜ BasedLoopSpace (Sphere 2) b) :=
    ⟨b₀, ⟨pathEndEvalFiberHomeo (Sphere 2) b₀⟩⟩
  have hsplit : IsSplitSurjectiveGradedRingMap k p :=
    isSplitSurjectiveGradedRingMap_of_contractible k p
  have hf_eq : ∀ n : ℕ, cohomologyMap k f₀ n = cohomologyMap k f₁ n := by
    intro n
    match n with
    | 0 =>
      have : PathConnectedSpace (Sphere 2) := pathConnectedSpace_sphere_succ 1
      exact cohomologyMap_zero_eq_of_pathConnected k f₀ f₁
    | 1 =>
      have := singCohomology_sphere3_one k
      exact LinearMap.ext fun _ => Subsingleton.elim _ _
    | 2 =>
      have := singCohomology_sphere3_two k
      exact LinearMap.ext fun _ => Subsingleton.elim _ _
    | r + 3 =>
      have := singCohomology_sphere2_ge_three k r
      exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  have hq1_zero : ∀ n : ℕ, 0 < n → cohomologyMap k (pullbackProj p f₁) n = 0 := by
    intro n hn
    match n with
    | 0 => omega
    | 1 =>
      have := singCohomology_sphere3_one k
      exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero]; rfl
    | r + 2 =>
      obtain ⟨hW1⟩ := nonempty_pullback_hopf_homotopyEquiv_sphere1
      have := singCohomology_sphere1_ge_two k r
      let eW1 := cohomologyEquivOfHomotopyEquiv k hW1 (r + 2)
      have : Subsingleton (SingCohomology (Pullback p f₁) k (r + 2)) :=
        ⟨fun a b => eW1.symm.injective (Subsingleton.elim _ _)⟩
      exact LinearMap.ext fun _ => Subsingleton.elim _ _
  let s₀ : C(Sphere 3, Pullback p f₀) :=
    ⟨fun a => ⟨(a, ⟨ContinuousMap.const _ b₀, rfl⟩), rfl⟩,
      Continuous.subtype_mk (continuous_id.prodMk continuous_const) (fun _ => rfl)⟩
  have hsec : (pullbackProj p f₀).comp s₀ = ContinuousMap.id (Sphere 3) := rfl
  have hsec_cohom : (cohomologyMap k s₀ 3).comp (cohomologyMap k (pullbackProj p f₀) 3) =
      LinearMap.id := by
    rw [← cohomologyMap_comp, hsec, cohomologyMap_id]
  obtain ⟨x, y, hxy⟩ := (nontrivial_singCohomology_sphere3_three k).exists_pair_ne
  let z : SingCohomology (Sphere 3) k 3 := x - y
  have hz_ne : z ≠ 0 := sub_ne_zero.mpr hxy
  have hq0_z_ne : cohomologyMap k (pullbackProj p f₀) 3 z ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun hsec_cohom z
    simp only [LinearMap.comp_apply, LinearMap.id_apply, h0, map_zero] at h1
    exact hz_ne h1.symm
  rcases hmain with hQ1 | hQ2
  · have hiff := hQ1 p f₀ f₁ hfib hsc hcwB hcwA hhtE hloop hsplit hf_eq
    have hq0_zero := hiff.mpr hq1_zero 3 (by omega)
    exact hq0_z_ne (by rw [hq0_zero]; rfl)
  · have hker := hQ2 p f₀ f₁ hfib hsc hcwB hcwA hhtE hloop hsplit hf_eq 3
    have hz_in_1 : z ∈ LinearMap.ker (cohomologyMap k (pullbackProj p f₁) 3) := by
      rw [LinearMap.mem_ker, hq1_zero 3 (by omega)]; rfl
    rw [← hker, LinearMap.mem_ker] at hz_in_1
    exact hq0_z_ne hz_in_1
