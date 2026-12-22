import OMAStatements.S_mo_491312
import Mathlib

namespace OMA.W3006.H491312
open OMA.S_mo_491312
open scoped ContDiff

noncomputable def circ (t : ℝ) : Vec 2 := ![Real.cos t, Real.sin t]

noncomputable def seg1 : Segment base base :=
  ⟨circ, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext i
      fin_cases i <;> simp [circ, base]
    · funext i
      fin_cases i <;> simp [circ, base, finish]
    · intro t _
      simp [pairing, circ, Fin.sum_univ_two, ← sq, Real.cos_sq_add_sin_sq]
    · intro i
      fin_cases i
      · simpa [circ] using (Real.contDiff_cos (n := ∞)).contDiffOn (s := Set.Icc 0 finish)
      · simpa [circ] using (Real.contDiff_sin (n := ∞)).contDiffOn (s := Set.Icc 0 finish)⟩

theorem seg1_val (t : ℝ) : seg1.val t = ![Real.cos t, Real.sin t] := rfl

theorem seg1_parallel (v : Vec 2) (hv : v 0 = 0) : SegmentParallel seg1 v v := by
  refine ⟨fun t => ![-(v 1) * Real.sin t, v 1 * Real.cos t], ?_, ?_, ?_, ?_, ?_⟩
  · funext i
    fin_cases i <;> simp [hv]
  · funext i
    fin_cases i <;> simp [hv, finish]
  · intro t _
    simp only [pairing, seg1_val, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      fun_prop
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      fun_prop
  · intro t _
    refine ⟨-(v 1), fun i => ?_⟩
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, seg1_val]
      exact (Real.hasDerivAt_sin t).const_mul (-(v 1))
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, seg1_val]
      exact ((Real.hasDerivAt_cos t).const_mul (v 1)).congr_deriv (by ring)

noncomputable def γ1 : Path 2 base base := .cons seg1 (.nil base)
noncomputable def γ2 : Path 2 base base := .cons seg1 (.cons seg1 (.nil base))

theorem tangent_base (v : tangent base) : v.val 0 = 0 := by
  have h : pairing base.val v.val = 0 := v.property
  simpa [pairing, base, Fin.sum_univ_two] using h

theorem transport1 : IsTransport γ1 (1 : Aut base) := by
  intro v
  exact ⟨v.val, seg1_parallel v.val (tangent_base v), rfl⟩

theorem transport2 : IsTransport γ2 (1 : Aut base) := by
  intro v
  exact ⟨v.val, seg1_parallel v.val (tangent_base v), v.val,
    seg1_parallel v.val (tangent_base v), rfl⟩

noncomputable def latSeg : Segment (latitude base) (latitude base) :=
  mapSegment latitudeCoeffs seg1

theorem latc (t : ℝ) : latSeg.val t = ![radius * Real.cos t, radius * Real.sin t, 1 / 2] := by
  funext i
  fin_cases i <;> simp [latSeg, mapSegment, embedVec, seg1_val, latitudeCoeffs]

theorem lat_parallel {v w : Vec 3} (h : SegmentParallel latSeg v w) : w = -v := by
  obtain ⟨V, hV0, hVf, htan, hcont, hder⟩ := h
  have hr : radius ^ 2 = 3 / 4 := by
    rw [radius, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have htan' : ∀ t ∈ Set.Icc 0 finish,
      radius * Real.cos t * V t 0 + radius * Real.sin t * V t 1 + 1 / 2 * V t 2 = 0 := by
    intro t ht
    have h1 := htan t ht
    simp only [pairing, latc, Fin.sum_univ_succ, Fin.sum_univ_zero] at h1
    simpa [add_assoc] using h1
  have hc0 : ContinuousOn (fun t => V t 0) (Set.Icc 0 finish) := hcont 0
  have hc1 : ContinuousOn (fun t => V t 1) (Set.Icc 0 finish) := hcont 1
  have hc2 : ContinuousOn (fun t => V t 2) (Set.Icc 0 finish) := hcont 2
  have hfin : (0 : ℝ) < finish := by
    unfold finish
    positivity
  have hderivs : ∀ t ∈ Set.Ioo 0 finish,
      HasDerivAt (fun u => (-Real.sin u * V u 0 + Real.cos u * V u 1) * Real.cos (u / 2) -
        (-(1 / 2) * Real.cos u * V u 0 - (1 / 2) * Real.sin u * V u 1 + radius * V u 2) *
          Real.sin (u / 2)) 0 t ∧
      HasDerivAt (fun u => (-Real.sin u * V u 0 + Real.cos u * V u 1) * Real.sin (u / 2) +
        (-(1 / 2) * Real.cos u * V u 0 - (1 / 2) * Real.sin u * V u 1 + radius * V u 2) *
          Real.cos (u / 2)) 0 t := by
    intro t ht
    obtain ⟨a, ha⟩ := hder t ht
    have h0 : HasDerivAt (fun u => V u 0) (a * (radius * Real.cos t)) t := by
      have := ha 0
      rw [latc] at this
      exact this
    have h1 : HasDerivAt (fun u => V u 1) (a * (radius * Real.sin t)) t := by
      have := ha 1
      rw [latc] at this
      exact this
    have h2 : HasDerivAt (fun u => V u 2) (a * (1 / 2)) t := by
      have := ha 2
      rw [latc] at this
      exact this
    have T := htan' t (Set.Ioo_subset_Icc_self ht)
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    have hα : HasDerivAt (fun u => -Real.sin u * V u 0 + Real.cos u * V u 1)
        (-Real.cos t * V t 0 - Real.sin t * V t 1) t :=
      ((hs.neg.mul h0).add (hc.mul h1)).congr_deriv (by simp only [Pi.neg_apply]; ring)
    have hβ : HasDerivAt
        (fun u => -(1 / 2) * Real.cos u * V u 0 - (1 / 2) * Real.sin u * V u 1 + radius * V u 2)
        ((1 / 2) * Real.sin t * V t 0 - (1 / 2) * Real.cos t * V t 1 +
          (a * radius / 2) * (1 - Real.cos t ^ 2 - Real.sin t ^ 2)) t :=
      ((((hc.const_mul (-(1 / 2 : ℝ))).mul h0).sub ((hs.const_mul (1 / 2 : ℝ)).mul h1)).add
        (h2.const_mul radius)).congr_deriv (by ring)
    have hC := ((hasDerivAt_id' t).div_const 2).cos
    have hS := ((hasDerivAt_id' t).div_const 2).sin
    have hpy := Real.sin_sq_add_cos_sq t
    constructor
    · refine ((hα.mul hC).sub (hβ.mul hS)).congr_deriv ?_
      linear_combination (Real.cos (t / 2) * (Real.cos t * V t 0 + Real.sin t * V t 1)) * hr
        - (Real.cos (t / 2) * radius) * T
        + (Real.sin (t / 2) * a * radius / 2) * hpy
    · refine ((hα.mul hS).add (hβ.mul hC)).congr_deriv ?_
      linear_combination (Real.sin (t / 2) * (Real.cos t * V t 0 + Real.sin t * V t 1)) * hr
        - (Real.sin (t / 2) * radius) * T
        - (Real.cos (t / 2) * a * radius / 2) * hpy
  have hUc : ContinuousOn (fun u => (-Real.sin u * V u 0 + Real.cos u * V u 1) * Real.cos (u / 2) -
        (-(1 / 2) * Real.cos u * V u 0 - (1 / 2) * Real.sin u * V u 1 + radius * V u 2) *
          Real.sin (u / 2)) (Set.Icc 0 finish) := by fun_prop
  have hWc : ContinuousOn (fun u => (-Real.sin u * V u 0 + Real.cos u * V u 1) * Real.sin (u / 2) +
        (-(1 / 2) * Real.cos u * V u 0 - (1 / 2) * Real.sin u * V u 1 + radius * V u 2) *
          Real.cos (u / 2)) (Set.Icc 0 finish) := by fun_prop
  have hconst : ∀ F : ℝ → ℝ, ContinuousOn F (Set.Icc 0 finish) →
      (∀ t ∈ Set.Ioo 0 finish, HasDerivAt F 0 t) → F finish = F 0 := by
    intro F hFc hFd
    obtain ⟨c, _, hc'⟩ := exists_hasDerivAt_eq_slope F (fun _ => (0 : ℝ)) hfin hFc hFd
    have hne : finish - 0 ≠ 0 := by linarith
    rw [eq_div_iff hne, zero_mul] at hc'
    linarith
  have eU := hconst _ hUc (fun t ht => (hderivs t ht).1)
  have eW := hconst _ hWc (fun t ht => (hderivs t ht).2)
  have T0 := htan' 0 (Set.left_mem_Icc.2 hfin.le)
  have Tf := htan' finish (Set.right_mem_Icc.2 hfin.le)
  have hπ : finish / 2 = Real.pi := by unfold finish; ring
  have hcf : Real.cos finish = 1 := by unfold finish; exact Real.cos_two_pi
  have hsf : Real.sin finish = 0 := by unfold finish; exact Real.sin_two_pi
  simp only [hπ, zero_div, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, hV0, hVf,
    hcf, hsf] at eU eW T0 Tf
  ring_nf at eU eW T0 Tf
  have h0 : w 0 = -v 0 := by
    linear_combination (1 / 2) * eW + radius * Tf + radius * T0 - (w 0 + v 0) * hr
  funext i
  fin_cases i
  · simpa using h0
  · simp only [Fin.mk_one, Fin.isValue, Pi.neg_apply]
    linear_combination -eU
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.neg_apply]
    linear_combination 2 * Tf + 2 * T0 - 2 * radius * h0

theorem part1 : ¬ ∃ f : Holonomy base → Holonomy (latitude base),
    ∀ (γ : Path 2 base base) (A : Holonomy base), IsTransport γ A.val →
      IsTransport (mapPath latitudeCoeffs γ) (f A).val := by
  rintro ⟨f, hf⟩
  have h1 := hf γ1 1 transport1
  have h2 := hf γ2 1 transport2
  have hx : pairing (latitude base).val ![0, 1, 0] = 0 := by
    change pairing (embedVec latitudeCoeffs base.val) ![0, 1, 0] = 0
    simp [pairing, embedVec, base, Fin.sum_univ_succ]
  let x : tangent (latitude base) := ⟨![0, 1, 0], hx⟩
  obtain ⟨u, hu, hu'⟩ := h1 x
  obtain ⟨u1, hu1, u2, hu2, hu2'⟩ := h2 x
  have e1 : u = -x.val := lat_parallel hu
  have e2 : u1 = -x.val := lat_parallel hu1
  have e3 : u2 = -u1 := lat_parallel hu2
  have hu'' : u = ((f 1).val x).val := hu'
  have hu2'' : u2 = ((f 1).val x).val := hu2'
  have h3 : u2 = x.val := by rw [e3, e2, neg_neg]
  have key : x.val = -x.val := h3.symm.trans (hu2''.trans (hu''.symm.trans e1))
  have := congrFun key 1
  simp [x] at this
  norm_num at this

theorem init_mem (p : Sphere 3) (x : tangent (equator p)) :
    pairing p.val (Fin.init x.val) = 0 := by
  have h : pairing (equator p).val x.val = 0 := x.property
  change pairing (embedVec equatorCoeffs p.val) x.val = 0 at h
  simp only [pairing, embedVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last] at h
  simp only [pairing, Fin.init]
  simpa [equatorCoeffs, Fin.sum_univ_three] using h

def initT (p : Sphere 3) (x : tangent (equator p)) : tangent p :=
  ⟨Fin.init x.val, init_mem p x⟩

def E (p : Sphere 3) : tangent (equator p) ≃ₗ[ℝ] tangent p × ℝ where
  toFun x := (initT p x, x.val (Fin.last 3))
  invFun y := equatorTangent p y.1 y.2
  map_add' x y := by
    ext i
    · rfl
    · rfl
  map_smul' c x := by
    ext i
    · rfl
    · rfl
  left_inv x := by
    apply Subtype.ext
    exact Fin.snoc_init_self x.val
  right_inv y := by
    ext i
    · simp [initT, equatorTangent]
    · change Fin.snoc (α := fun _ => ℝ) (y.1.val) y.2 (Fin.last 3) = y.2
      exact Fin.snoc_last (α := fun _ => ℝ) _ _

noncomputable def Φ (p : Sphere 3) (A : Aut p) : Aut (equator p) :=
  (E p).trans ((A.prodCongr (LinearEquiv.refl ℝ ℝ)).trans (E p).symm)

theorem Φ_apply (p : Sphere 3) (A : Aut p) (v : tangent p) (z : ℝ) :
    Φ p A (equatorTangent p v z) = equatorTangent p (A v) z := by
  change Φ p A ((E p).symm (v, z)) = (E p).symm (A v, z)
  simp [Φ]

theorem Φ_mul (p : Sphere 3) (A B : Aut p) : Φ p (A * B) = Φ p A * Φ p B := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨⟨v, z⟩, rfl⟩ : ∃ y, (E p).symm y = x := ⟨E p x, (E p).symm_apply_apply x⟩
  change Φ p (A * B) (equatorTangent p v z) = Φ p A (Φ p B (equatorTangent p v z))
  rw [Φ_apply, Φ_apply, Φ_apply]
  rfl

noncomputable def ΦHom (p : Sphere 3) : Aut p →* Aut (equator p) :=
  MonoidHom.mk' (Φ p) (Φ_mul p)

theorem mapSegment_val {n : ℕ} (d : EmbeddingCoeffs) {q r : Sphere n} (s : Segment q r) (t : ℝ) :
    (mapSegment d s).val t = embedVec d (s.val t) := rfl

theorem seg_lift {q r : Sphere 3} (s : Segment q r) (v w : Vec 3) (z : ℝ)
    (h : SegmentParallel s v w) :
    SegmentParallel (mapSegment equatorCoeffs s) (Fin.snoc v z) (Fin.snoc w z) := by
  obtain ⟨V, hV0, hVf, htan, hcont, hder⟩ := h
  refine ⟨fun t => Fin.snoc (V t) z, by simp [hV0], by simp [hVf], ?_, ?_, ?_⟩
  · intro t ht
    have := htan t ht
    simp only [pairing, mapSegment_val, embedVec, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last]
    simpa [equatorCoeffs, pairing, Fin.sum_univ_three] using this
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact continuousOn_const
    · simp only [Fin.snoc_castSucc]
      exact hcont j
  · intro t ht
    obtain ⟨a, ha⟩ := hder t ht
    refine ⟨a, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, mapSegment_val, embedVec]
      simpa [equatorCoeffs] using hasDerivAt_const t z
    · simp only [Fin.snoc_castSucc, mapSegment_val, embedVec]
      simpa [equatorCoeffs] using ha j

theorem path_lift {q r : Sphere 3} (γ : Path 3 q r) :
    ∀ (v w : Vec 3) (z : ℝ), Parallel γ v w →
      Parallel (mapPath equatorCoeffs γ) (Fin.snoc v z) (Fin.snoc w z) := by
  induction γ with
  | nil p =>
    intro v w z h
    change v = w at h
    subst h
    exact rfl
  | cons s tail ih =>
    intro v w z h
    obtain ⟨u, hs, ht⟩ := h
    exact ⟨Fin.snoc u z, seg_lift s v u z hs, ih u w z ht⟩

theorem transport_lift (p : Sphere 3) (γ : Path 3 p p) (A : Aut p) (hA : IsTransport γ A) :
    IsTransport (mapPath equatorCoeffs γ) (Φ p A) := by
  intro x
  obtain ⟨⟨v, z⟩, rfl⟩ : ∃ y, (E p).symm y = x := ⟨E p x, (E p).symm_apply_apply x⟩
  change Parallel (mapPath equatorCoeffs γ) (equatorTangent p v z).val
    (Φ p A (equatorTangent p v z)).val
  rw [Φ_apply]
  exact path_lift γ v.val (A v).val z (hA v)

theorem part2 : ∀ p : Sphere 3, ∃ f : Holonomy p →* Holonomy (equator p),
      (∀ (A : Holonomy p) (v : tangent p) (z : ℝ),
        (f A).val (equatorTangent p v z) = equatorTangent p (A.val v) z) ∧
      ∀ (γ : Path 3 p p) (A : Holonomy p), IsTransport γ A.val →
        IsTransport (mapPath equatorCoeffs γ) (f A).val := by
  intro p
  have hle : Holonomy p ≤ (Holonomy (equator p)).comap (ΦHom p) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro B ⟨γ, hγ⟩
    exact Subgroup.subset_closure ⟨mapPath equatorCoeffs γ, transport_lift p γ B hγ⟩
  let f : Holonomy p →* Holonomy (equator p) :=
    ((ΦHom p).comp (Holonomy p).subtype).codRestrict _ (fun A => hle A.2)
  exact ⟨f, fun A v z => Φ_apply p A.val v z, fun γ A hA => transport_lift p γ A.val hA⟩

end OMA.W3006.H491312

theorem OMA.solution : type_of% @OMA.S_mo_491312.main :=
  ⟨OMA.W3006.H491312.part1, OMA.W3006.H491312.part2⟩
