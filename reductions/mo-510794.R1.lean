import OMAStatements.S_mo_510794

/- Reduction credited to @bigdegenenergy. -/

namespace OMA.R_mo_510794_R1

open S_mo_510794
open scoped ContDiff

/-- Differential calculation for the two inverse stereographic charts cut off at
horizontal radius `r`. The chart scale is `a` and the sign chooses the side. -/
def H1 : Prop :=
  ∀ (r a z e : ℝ), 0 < r → 0 < a → (e = 1 ∨ e = -1) →
    let u : E2 → E3 := fun p =>
      let s := p 0 ^ 2 + p 1 ^ 2
      let d := 1 + a ^ 2 * s
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![r * (1 + a ^ 2) * p 0 / d, r * (1 + a ^ 2) * p 1 / d,
          z + e * (r * a * (1 - s) / d)]
    ContDiff ℝ ∞ u ∧
      (∀ p ∈ D2, Function.Injective (fderiv ℝ u p)) ∧
      (∀ p ∈ D2, absMeanCurv u p = 2 * a / (r * (1 + a ^ 2)))

/-- The second-image problem for traces other than horizontal latitude circles. -/
def H2 : Prop :=
  ∀ (H : ℝ) (γ : ℝ → E3) (u : E2 → E3),
    0 < H → IsImmersedSphereCurve γ → IsCMCDisk H γ u →
    (¬ ∃ (r z : ℝ), 0 < r ∧ Set.range γ =
      {q : E3 | q 2 = z ∧ q 0 ^ 2 + q 1 ^ 2 = r ^ 2}) →
    ∃ v : E2 → E3, IsCMCDisk H γ v ∧ u '' D2 ≠ v '' D2

/-- The vertical flux obstruction for disks spanning horizontal circles. -/
def H3 : Prop :=
  ∀ (H r z : ℝ) (γ : ℝ → E3) (u : E2 → E3),
    0 < H → 0 < r → IsImmersedSphereCurve γ → IsCMCDisk H γ u →
    Set.range γ = {q : E3 | q 2 = z ∧ q 0 ^ 2 + q 1 ^ 2 = r ^ 2} → H * r ≤ 1

section

private theorem disk_coords (p : E2) :
    p ∈ D2 ↔ p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
  have h : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [D2, Metric.mem_closedBall, dist_zero_right, ← h]
  constructor <;> intro hp <;> nlinarith [norm_nonneg p]

private theorem circle_coords (p : E2) :
    p ∈ S1 ↔ p 0 ^ 2 + p 1 ^ 2 = 1 := by
  have h : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [S1, Metric.mem_sphere, dist_zero_right, ← h]
  constructor <;> intro hp <;> nlinarith [norm_nonneg p]

private theorem scale_exists (H r : ℝ) (hH : 0 < H) (hr : 0 < r) (h : H * r ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ 2 * a / (r * (1 + a ^ 2)) = H := by
  let x := H * r
  have hx : 0 < x := mul_pos hH hr
  have hxx : 0 ≤ 1 - x ^ 2 := by
    have h' : x ≤ 1 := h
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 1 + x by positivity)]
  let t := Real.sqrt (1 - x ^ 2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht' : t ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hxx
  have hd : 0 < 1 + t := by positivity
  let a := x / (1 + t)
  have ha : 0 < a := div_pos hx hd
  have he : 2 * a = x * (1 + a ^ 2) := by
    dsimp only [a]
    field_simp
    linear_combination -ht'
  refine ⟨a, ha, (div_eq_iff (show r * (1 + a ^ 2) ≠ 0 by positivity)).2 ?_⟩
  rw [he]
  dsimp only [x]
  ring

private theorem circular_disks (caps : H1) (H r z : ℝ) (γ : ℝ → E3)
    (hH : 0 < H) (hr : 0 < r) (hHr : H * r ≤ 1)
    (hc : Set.range γ = {q : E3 | q 2 = z ∧ q 0 ^ 2 + q 1 ^ 2 = r ^ 2}) :
    ∃ v w : E2 → E3, IsCMCDisk H γ v ∧ IsCMCDisk H γ w ∧ v '' D2 ≠ w '' D2 := by
  obtain ⟨a, ha, hcurv⟩ := scale_exists H r hH hr hHr
  let u (e : ℝ) (p : E2) : E3 :=
    let s := p 0 ^ 2 + p 1 ^ 2
    let d := 1 + a ^ 2 * s
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![r * (1 + a ^ 2) * p 0 / d, r * (1 + a ^ 2) * p 1 / d,
        z + e * (r * a * (1 - s) / d)]
  have u₂ (e : ℝ) (p : E2) :
      u e p 2 = z + e * (r * a * (1 - (p 0 ^ 2 + p 1 ^ 2)) /
        (1 + a ^ 2 * (p 0 ^ 2 + p 1 ^ 2))) := rfl
  have boundary_coords (e : ℝ) (p : E2) (hp : p ∈ S1) :
      u e p 0 = r * p 0 ∧ u e p 1 = r * p 1 ∧ u e p 2 = z := by
    have hs := (circle_coords p).1 hp
    have hd : 1 + a ^ 2 ≠ 0 := by positivity
    change (_ / (1 + a ^ 2 * (p 0 ^ 2 + p 1 ^ 2)) = _) ∧
      (_ / (1 + a ^ 2 * (p 0 ^ 2 + p 1 ^ 2)) = _) ∧ _
    rw [u₂, hs]
    simp only [mul_one, sub_self, mul_zero, zero_div, add_zero, and_true]
    constructor <;> apply (div_eq_iff hd).2 <;> ring
  have boundary (e : ℝ) : u e '' S1 = Set.range γ := by
    rw [hc]
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      rcases boundary_coords e p hp with ⟨h0, h1, h2⟩
      change u e p 2 = z ∧ u e p 0 ^ 2 + u e p 1 ^ 2 = r ^ 2
      refine ⟨h2, ?_⟩
      rw [h0, h1]
      linear_combination r ^ 2 * (circle_coords p).1 hp
    · intro hq
      change q 2 = z ∧ q 0 ^ 2 + q 1 ^ 2 = r ^ 2 at hq
      let p : E2 := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![q 0 / r, q 1 / r]
      have hp : p ∈ S1 := by
        apply (circle_coords p).2
        change (q 0 / r) ^ 2 + (q 1 / r) ^ 2 = 1
        field_simp
        exact hq.2
      rcases boundary_coords e p hp with ⟨h0, h1, h2⟩
      refine ⟨p, hp, ?_⟩
      apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
      funext i
      fin_cases i
      · change u e p 0 = q 0
        rw [h0]
        change r * (q 0 / r) = q 0
        field_simp
      · change u e p 1 = q 1
        rw [h1]
        change r * (q 1 / r) = q 1
        field_simp
      · change u e p 2 = q 2
        exact h2.trans hq.1.symm
  have cmc (e : ℝ) (he : e = 1 ∨ e = -1) : IsCMCDisk H γ (u e) := by
    have hcap : ContDiff ℝ ∞ (u e) ∧
        (∀ p ∈ D2, Function.Injective (fderiv ℝ (u e) p)) ∧
        (∀ p ∈ D2, absMeanCurv (u e) p = 2 * a / (r * (1 + a ^ 2))) :=
      caps r a z e hr ha he
    refine ⟨⟨Set.univ, isOpen_univ, Set.subset_univ _, hcap.1.contDiffOn⟩,
      hcap.2.1, ?_, boundary e⟩
    intro p hp
    exact (hcap.2.2 p hp).trans hcurv
  refine ⟨u 1, u (-1), cmc 1 (Or.inl rfl), cmc (-1) (Or.inr rfl), ?_⟩
  have h0 : (0 : E2) ∈ D2 := by simp [D2]
  have hplus : z < u 1 0 2 := by
    rw [u₂]
    simpa using (mul_pos hr ha : 0 < r * a)
  have hminus (p : E2) (hp : p ∈ D2) : u (-1) p 2 ≤ z := by
    have hs := (disk_coords p).1 hp
    have ht : 0 ≤ r * a * (1 - (p 0 ^ 2 + p 1 ^ 2)) /
        (1 + a ^ 2 * (p 0 ^ 2 + p 1 ^ 2)) :=
      div_nonneg (mul_nonneg (mul_nonneg hr.le ha.le) (sub_nonneg.mpr hs)) (by positivity)
    rw [u₂]
    linarith
  intro himg
  have hm : u 1 0 ∈ u (-1) '' D2 := himg ▸ Set.mem_image_of_mem (u 1) h0
  obtain ⟨p, hp, he⟩ := hm
  exact (not_le_of_gt hplus) (he ▸ hminus p hp)

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_510794.main := by
  intro caps general flux H γ u hH hγ hu
  by_cases hc : ∃ (r z : ℝ), 0 < r ∧ Set.range γ =
    {q : E3 | q 2 = z ∧ q 0 ^ 2 + q 1 ^ 2 = r ^ 2}
  · obtain ⟨r, z, hr, htrace⟩ := hc
    have hHr := flux H r z γ u hH hr hγ hu htrace
    obtain ⟨v, w, hv, hw, hd⟩ := circular_disks caps H r z γ hH hr hHr htrace
    by_cases he : u '' D2 = v '' D2
    · exact ⟨w, hw, fun h => hd (he.symm.trans h)⟩
    · exact ⟨v, hv, he⟩
  · exact general H γ u hH hγ hu hc

end OMA.R_mo_510794_R1
