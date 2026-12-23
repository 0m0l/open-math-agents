import OMAReductions.R_opg_slice_ribbon_problem_0_R1

/-!
A three-dimensional disk diagram and a planar separation problem.

The diagram records the two sheets of each double curve in the parameter
disk. One sheet follows a proper arc, the other lies in a compact set in
the interior. The planar problem asks for an open map that places these
sets at different radii. Openness excludes interior maxima even at branch
points. Using half the sum of one and the squared planar radius as the
squared spatial radius keeps the lift away from the origin, so radial
projection recovers the diagram and detects its tangent vectors.
-/

namespace OMA.R_opg_slice_ribbon_problem_0_R1_H2_R2

open OMA.S_opg_slice_ribbon_problem_0
open Function Metric Set
open scoped ContDiff

private lemma no_peak (v : Euclidean 2 → Euclidean 2)
    (hop : ∀ U ⊆ ball (0 : Euclidean 2) 1, IsOpen U → IsOpen (v '' U))
    (x : Euclidean 2) (hx : x ∈ ball (0 : Euclidean 2) 1) :
    ¬ IsLocalMax (fun y => ‖v y‖ ^ 2) x := by
  intro hm
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp hm
  let U := ball x r ∩ ball (0 : Euclidean 2) 1
  have sub : v '' U ⊆ closedBall 0 ‖v x‖ := by
    rintro _ ⟨y, hy, rfl⟩
    have le : ‖v y‖ ^ 2 ≤ ‖v x‖ ^ 2 := h hy.1
    exact mem_closedBall_zero_iff.mpr (by nlinarith [norm_nonneg (v x)])
  have ho := hop U inter_subset_right (isOpen_ball.inter isOpen_ball)
  have hin := interior_maximal sub ho (show v x ∈ v '' U from
    ⟨x, ⟨mem_ball_self hr, hx⟩, rfl⟩)
  rw [interior_closedBall', mem_ball_zero_iff] at hin
  exact lt_irrefl _ hin

private lemma disk_bound (q : Euclidean 2 → ℝ) (hq : Continuous q)
    (hb : ∀ x ∈ BoundaryCircle, q x = 1)
    (hm : ∀ x ∈ ball (0 : Euclidean 2) 1, ¬ IsLocalMax q x) :
    ∀ x ∈ UnitDisk, q x ≤ 1 ∧ (q x = 1 ↔ x ∈ BoundaryCircle) := by
  have peak (x : Euclidean 2) (hx : x ∈ UnitDisk) (h : IsMaxOn q UnitDisk x) :
      x ∈ BoundaryCircle := by
    rcases (mem_closedBall_zero_iff.mp hx).lt_or_eq with hi | he
    · have hi' := mem_ball_zero_iff.mpr hi
      exact (hm x hi' (h.isLocalMax
        (Filter.mem_of_superset (isOpen_ball.mem_nhds hi') ball_subset_closedBall))).elim
    exact mem_sphere_zero_iff_norm.mpr he
  obtain ⟨p, hp, hmax⟩ := (isCompact_closedBall (0 : Euclidean 2) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ hq.continuousOn
  have bound : ∀ x ∈ UnitDisk, q x ≤ 1 :=
    fun _ hx => (hmax hx).trans_eq (hb p (peak p hp hmax))
  exact fun x hx => ⟨bound x hx,
    fun he => peak x hx (fun y hy => (bound y hy).trans_eq he.symm), hb x⟩

/-- Differentiating the radial projection gives a left factor of the
diagram differential, including on the boundary of the parameter disk. -/
private lemma lift_immersion (g u : Euclidean 2 → Euclidean 4)
    (hg : ContDiff ℝ ∞ g) (hne : ∀ x, ‖g x‖ ≠ 0)
    (proj : ∀ x, ‖g x‖⁻¹ • g x = u x)
    (x : Euclidean 2) (hi : Injective (fderiv ℝ u x)) :
    Injective (fderiv ℝ g x) := by
  let p : Euclidean 4 → Euclidean 4 := fun z => ‖z‖⁻¹ • z
  have eq : p ∘ g = u := funext proj
  have hd : DifferentiableAt ℝ p (g x) := by
    have h : DifferentiableAt ℝ (fun z : Euclidean 4 => ‖z‖) (g x) :=
      differentiableAt_id.norm ℝ (norm_ne_zero_iff.mp (hne x))
    exact (h.inv (hne x)).smul differentiableAt_id
  rw [← eq, fderiv_comp x hd (hg.differentiable (by simp) x)] at hi
  exact fun a b hab => hi (congrArg (fderiv ℝ p (g x)) hab)

private lemma rescale (q : Euclidean 2 → ℝ) (hq : ContDiff ℝ ∞ q)
    (x : Euclidean 2) :
    let h := fun y => (1 / 2 : ℝ) • (q y + 1)
    (fderiv ℝ h x = 0 → fderiv ℝ q x = 0) ∧
    (Injective (fderiv ℝ (fderiv ℝ q) x) → Injective (fderiv ℝ (fderiv ℝ h) x)) := by
  intro h
  have he : fderiv ℝ h = (1 / 2 : ℝ) • fderiv ℝ q := by
    funext y
    exact (((hq.differentiable (by simp) y).hasFDerivAt.add_const 1).const_smul
      (1 / 2 : ℝ)).fderiv
  rw [he]
  constructor
  · intro hz
    exact (smul_eq_zero.mp (show (1 / 2 : ℝ) • fderiv ℝ q x = 0 from hz)).resolve_left
      (by norm_num)
  · intro hi
    have hd : DifferentiableAt ℝ (fderiv ℝ q) x :=
      (hq.contDiffAt.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
    rw [(hd.hasFDerivAt.const_smul (1 / 2 : ℝ)).fderiv]
    exact fun _ _ e => hi (smul_right_injective _ (by norm_num : (1/2 : ℝ) ≠ 0) e)

/-- Find an immersed spanning disk in the unit three-sphere with all
coincidences between the compact inner sheet and the proper arcs. -/
def H1 : Prop :=
  ∀ K : Set (Euclidean 4),
    (¬ ∃ ι : Euclidean 2 →ₗᵢ[ℝ] Euclidean 4, (fun x => ι x) '' BoundaryCircle = K) →
    (∃ f : Euclidean 2 → Euclidean 4, IsSliceDisk f ∧ f '' BoundaryCircle = K ∧
      ∀ x ∈ ball (0 : Euclidean 2) 1, fderiv ℝ (radialHeight f) x = 0 →
        Injective (fderiv ℝ (fderiv ℝ (radialHeight f)) x)) →
    ∃ (u : Euclidean 2 → Euclidean 4) (A : Set (Euclidean 2))
      (n : ℕ) (a : Fin n → ℝ → Euclidean 2),
      let B := ⋃ i, a i '' Icc 0 1
      ContDiff ℝ ∞ u ∧ (∀ x, ‖u x‖ = 1) ∧ u '' BoundaryCircle = K ∧
      (∀ x ∈ UnitDisk, Injective (fderiv ℝ u x)) ∧
      IsCompact A ∧ A ⊆ ball 0 1 ∧ Disjoint A B ∧
      (∀ i, ContDiff ℝ ∞ (a i) ∧ InjOn (a i) (Icc 0 1) ∧
        a i 0 ∈ BoundaryCircle ∧ a i 1 ∈ BoundaryCircle ∧
        MapsTo (a i) (Ioo 0 1) (ball 0 1)) ∧
      Pairwise (fun i j => Disjoint (a i '' Icc 0 1) (a j '' Icc 0 1)) ∧
      ∀ x ∈ UnitDisk, ∀ y ∈ UnitDisk, x ≠ y → u x = u y →
        (x ∈ A ∧ y ∈ B) ∨ (y ∈ A ∧ x ∈ B)

/-- Planar separation by an open map with regular boundary and
nondegenerate critical points of its squared norm. -/
def H2 : Prop :=
  ∀ (A : Set (Euclidean 2)) (n : ℕ) (a : Fin n → ℝ → Euclidean 2),
    let B := ⋃ i, a i '' Icc 0 1
    IsCompact A → A ⊆ ball 0 1 → Disjoint A B →
    (∀ i, ContDiff ℝ ∞ (a i) ∧ InjOn (a i) (Icc 0 1) ∧
      a i 0 ∈ BoundaryCircle ∧ a i 1 ∈ BoundaryCircle ∧
      MapsTo (a i) (Ioo 0 1) (ball 0 1)) →
    Pairwise (fun i j => Disjoint (a i '' Icc 0 1) (a j '' Icc 0 1)) →
    ∃ v : Euclidean 2 → Euclidean 2, let q := fun x => ‖v x‖ ^ 2
      ContDiff ℝ ∞ v ∧
      (∀ U ⊆ ball (0 : Euclidean 2) 1, IsOpen U → IsOpen (v '' U)) ∧
      (∀ x ∈ BoundaryCircle, q x = 1 ∧ fderiv ℝ q x ≠ 0) ∧
      (∀ x ∈ ball (0 : Euclidean 2) 1, fderiv ℝ q x = 0 →
        Injective (fderiv ℝ (fderiv ℝ q) x)) ∧
      ∀ x ∈ A, ∀ y ∈ B, q x < q y

theorem main : H1 → H2 → OMA.R_opg_slice_ribbon_problem_0_R1.H2 := by
  intro diagram separate K hK hf
  obtain ⟨u, A, n, a, hu, unit, boundary, imm, hA, hi, disj, arcs, pairs, fibers⟩ :=
    diagram K hK hf
  obtain ⟨v, hv, hop, hb, hcrit, sep⟩ := separate A n a hA hi disj arcs pairs
  let q := fun x => ‖v x‖ ^ 2
  have hq : ContDiff ℝ ∞ q := hv.norm_sq ℝ
  have bounds := disk_bound q hq.continuous (fun x hx => (hb x hx).1) (no_peak v hop)
  let h := fun x => (1 / 2 : ℝ) • (q x + 1)
  have pos (x) : 0 < h x := by
    dsimp [h, q, smul_eq_mul]
    positivity
  have smooth : ContDiff ℝ ∞ h := by
    change ContDiff ℝ ∞ (fun x => (1/2 : ℝ) * (q x + 1))
    exact contDiff_const.mul (hq.add contDiff_const)
  let g := fun x => Real.sqrt (h x) • u x
  have hg : ContDiff ℝ ∞ g := (smooth.sqrt fun x => (pos x).ne').smul hu
  have len (x) : ‖g x‖ = Real.sqrt (h x) := by
    unfold g
    rw [norm_smul, unit, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have height : radialHeight g = h := by
    funext x
    rw [radialHeight, len, Real.sq_sqrt (pos x).le]
  have nz (x) : ‖g x‖ ≠ 0 := by rw [len]; exact (Real.sqrt_pos.mpr (pos x)).ne'
  have proj (x) : ‖g x‖⁻¹ • g x = u x := by
    rw [len]
    change _ • (Real.sqrt (h x) • u x) = _
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (pos x)).ne', one_smul]
  have inj : InjOn g UnitDisk := by
    intro x hx y hy e
    by_contra ne
    have eu : u x = u y := by rw [← proj x, ← proj y, e]
    have eq : h x = h y := by rw [← height, radialHeight, radialHeight, e]
    change (1/2 : ℝ) * (q x + 1) = 1/2 * (q y + 1) at eq
    rcases fibers x hx y hy ne eu with ⟨ax, by'⟩ | ⟨ay, bx⟩
    · have hs : q x < q y := sep x ax y by'
      linarith
    · have hs : q y < q x := sep y ay x bx
      linarith
  have rim (x) (hx : x ∈ BoundaryCircle) : h x = 1 := by
    change (1/2 : ℝ) * (q x + 1) = 1
    rw [show q x = 1 from (hb x hx).1]
    norm_num
  refine ⟨g, ⟨hg, inj, ?_⟩, ?_, ?_⟩
  · intro x hx
    have sq : ‖g x‖ ^ 2 = (1/2 : ℝ) * (q x + 1) := congrFun height x
    obtain ⟨le, iff⟩ := bounds x hx
    refine ⟨lift_immersion g u hg nz proj x (imm x hx), by nlinarith, ⟨?_, ?_⟩, ?_⟩
    · intro e
      exact iff.mp (by rw [e] at sq; linarith)
    · intro bx
      rw [len, rim x bx, Real.sqrt_one]
    · intro bx
      rw [height]
      exact fun dz => (hb x bx).2 ((rescale q hq x).1 dz)
  · rw [← boundary]
    apply Set.image_congr
    intro x hx
    change Real.sqrt (h x) • u x = u x
    rw [rim x hx, Real.sqrt_one, one_smul]
  · unfold IsRibbonPosition
    rw [height]
    intro x hx dz
    obtain ⟨zero, hess⟩ := rescale q hq x
    refine ⟨hess (hcrit x hx (zero dz)), fun peak => no_peak v hop x hx ?_⟩
    filter_upwards [peak] with y hy
    change (1/2 : ℝ) * (q y + 1) ≤ 1/2 * (q x + 1) at hy
    change q y ≤ q x
    linarith

end OMA.R_opg_slice_ribbon_problem_0_R1_H2_R2
