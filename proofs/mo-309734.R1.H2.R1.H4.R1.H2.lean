import OMAReductions.R_mo_309734_R1_H2_R1_H4_R1
import Mathlib

/-!
Transverse faces: a retraction `F` that is close to a linear projection `P` near a fixed point `o` has a fixed point in
an `(N - n)`-simplex `τ` if and only if `τ` meets the plane `o + range P`.

A segment in `τ` parallel to a vector `v` ends on a proper face, which is far from the fixed points of `F`. Hence `v` makes
a definite angle with `range P` (`transverse`), and `v ↦ v - P v` is a bijection from the directions of `τ` onto `ker P`
with a bounded inverse (`solve_equation`). From a fixed point one reaches the plane by solving a linear equation, and from
a point of the plane one reaches a fixed point through the contraction principle. The solutions stay in `τ`, because the
way out of `τ` leads through a proper face.
-/

-- Credit: @nlhoahiep

open scoped Manifold ContDiff Topology
open Set Function Metric Geometry
open OMA.R_mo_309734_R1_H2_R1_H4_R1

/-- From a point of a simplex, a segment parallel to the simplex either stays in it or meets a proper face. -/
theorem exit_face {V : Type*} [AddCommGroup V] [Module ℝ V] (τ : Finset V) {q v : V}
    (hq : q ∈ convexHull ℝ (τ : Set V)) (hv : v ∈ vectorSpan ℝ (τ : Set V)) (hv0 : v ≠ 0) :
    ∃ s : ℝ, 0 ≤ s ∧ (1 ≤ s → q + v ∈ convexHull ℝ (τ : Set V)) ∧
      ∃ σ ⊂ τ, σ.Nonempty ∧ q + s • v ∈ convexHull ℝ (σ : Set V) := by
  classical
  have hne : τ.Nonempty := Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨q, hq⟩)
  obtain ⟨a, ha0, ha1, haq⟩ := (mem_hull_iff τ q).1 hq
  obtain ⟨c, hc, d, hd, l, hl⟩ := vectorSpan_eq_diff τ hne hv
  obtain ⟨α, -, hα1, hαc⟩ := (mem_hull_iff τ c).1 hc
  obtain ⟨β, -, hβ1, hβd⟩ := (mem_hull_iff τ d).1 hd
  let u : V → ℝ := fun w => l * (α w - β w)
  have hu1 : ∑ w ∈ τ, u w = 0 := by
    simp only [u]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hα1, hβ1, sub_self, mul_zero]
  have huv : ∑ w ∈ τ, u w • w = v := by
    simp only [u, mul_smul, sub_smul]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, hαc, hβd, hl]
  have hneg : ∃ w ∈ τ, u w < 0 := by
    by_contra! hpos
    refine hv0 ?_
    rw [← huv]
    exact Finset.sum_eq_zero fun w hw => by
      rw [(Finset.sum_eq_zero_iff_of_nonneg hpos).1 hu1 w hw, zero_smul]
  obtain ⟨s, hs, h1, w, hw, -, h2⟩ := first_zero τ a u ha0 hneg
  have e1 : ∑ w ∈ τ, (a w + s * u w) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hu1, ha1, mul_zero, add_zero]
  have e2 : ∑ w ∈ τ, (a w + s * u w) • w = q + s • v := by
    simp only [add_smul, mul_smul]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, huv, haq]
  have h3 := mem_hull_erase τ _ h1 e1 hw h2
  rw [e2] at h3
  refine ⟨s, hs, fun hs1 => ?_, τ.erase w, Finset.erase_ssubset hw,
    Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, h3⟩), h3⟩
  have h4 := convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset w τ)) h3
  have hs0 : 0 < s := by linarith
  have h5 := (convex_convexHull ℝ (τ : Set V)) hq h4 (a := 1 - 1 / s) (b := 1 / s)
    (by rw [sub_nonneg, div_le_one hs0]; exact hs1) (by positivity) (by ring)
  have h6 : (1 - 1 / s) • q + (1 / s) • (q + s • v) = q + v := by
    rw [smul_add, smul_smul, one_div_mul_cancel hs0.ne', one_smul, sub_smul, one_smul]; abel
  rwa [h6] at h5

/-- A direction parallel to the simplex makes a definite angle with the plane. -/
theorem transverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (P : V →L[ℝ] V) (F : V → V)
    (o : V) {b ρ k : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hk0 : 0 ≤ k) (hk : k ≤ ρ / 16)
    (hPP : ∀ v, P (P v) = P v) (hFo : F o = o) (hFF : ∀ x, F (F x) = F x)
    (hest : ∀ x ∈ closedBall o (2 * b), ∀ y ∈ closedBall o (2 * b),
      ‖F x - F y - P (x - y)‖ ≤ k * ‖x - y‖)
    (τ : Finset V) (hτ : (τ : Set V) ⊆ closedBall o b)
    (hav : ∀ s ⊂ τ, s.Nonempty → ∀ x ∈ convexHull ℝ (s : Set V), ∀ y, F y = y → ρ * b ≤ dist x y)
    {q : V} (hq : q ∈ convexHull ℝ (τ : Set V)) (hqT : ‖(q - o) - P (q - o)‖ ≤ k * b)
    {v : V} (hv : v ∈ vectorSpan ℝ (τ : Set V)) : ρ / 8 * ‖v‖ ≤ ‖v - P v‖ := by
  by_contra! hlt
  have hv0 : v ≠ 0 := by rintro rfl; simp at hlt
  obtain ⟨s, hs, -, σ, hσ, hσne, hz⟩ := exit_face τ hq hv hv0
  have hball : convexHull ℝ (τ : Set V) ⊆ closedBall o b := convexHull_min hτ (convex_closedBall _ _)
  set z := q + s • v with hzd
  have hzb := mem_closedBall.1 (hball (convexHull_mono (Finset.coe_subset.2 hσ.1) hz))
  have hqb := mem_closedBall.1 (hball hq)
  have h1 : s * ‖v‖ ≤ 2 * b := by
    have : z - q = s • v := by rw [hzd]; abel
    rw [← Real.norm_of_nonneg hs, ← norm_smul, ← this, ← dist_eq_norm]
    linarith [dist_triangle_right z q o]
  set y := o + P (z - o) with hy
  have hyo : y - o = P (z - o) := by rw [hy]; abel
  have hkb : k * b ≤ ρ / 16 * b := by gcongr
  have hρb : ρ * b ≤ 1 * b := by gcongr
  have hρb0 : 0 < ρ * b := by positivity
  have h2 : dist z y ≤ 5 / 16 * (ρ * b) := by
    have e1 : z - y = ((q - o) - P (q - o)) + s • (v - P v) := by
      have e2 : z - o = (q - o) + s • v := by rw [hzd]; abel
      have e3 : z - y = (z - o) - P (z - o) := by rw [hy]; abel
      rw [e3, e2, map_add, map_smul, smul_sub]; abel
    rw [dist_eq_norm, e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hs]
    have e4 : s * ‖v - P v‖ ≤ s * (ρ / 8 * ‖v‖) := by gcongr
    have e5 : ρ / 8 * (s * ‖v‖) ≤ ρ / 8 * (2 * b) := by gcongr
    linarith
  have h3 : dist y o ≤ 2 * b := by
    have := dist_triangle y z o
    rw [dist_comm y z] at this
    linarith
  have h4 := hest y h3 o (mem_closedBall_self (by positivity))
  have h5 : F y - F o - P (y - o) = F y - y := by
    rw [hFo, hyo, hPP, ← hyo]; abel
  rw [h5, ← dist_eq_norm, ← dist_eq_norm] at h4
  have h6 : k * dist y o ≤ ρ / 16 * (2 * b) := by gcongr
  have h7 := hav σ hσ hσne z hz (F y) (hFF y)
  have h8 := dist_triangle z y (F y)
  rw [dist_comm y (F y)] at h8
  linarith

/-- A linear injection between spaces of the same dimension: the equation `v - P v = w` can be solved in `D`. -/
theorem solve_equation {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (P : V →ₗ[ℝ] V) (hPP : ∀ v, P (P v) = P v) (D : Submodule ℝ V)
    (hD : Module.finrank ℝ D + Module.finrank ℝ (LinearMap.range P) = Module.finrank ℝ V)
    (hinj : ∀ v ∈ D, v - P v = 0 → v = 0) (w : V) (hw : P w = 0) : ∃ v ∈ D, v - P v = w := by
  let A : D →ₗ[ℝ] LinearMap.ker P :=
    ((LinearMap.id - P) ∘ₗ D.subtype).codRestrict (LinearMap.ker P) fun v => by
      rw [LinearMap.mem_ker]
      show P ((v : V) - P v) = 0
      rw [map_sub, hPP, sub_self]
  have h1 : Module.finrank ℝ D = Module.finrank ℝ (LinearMap.ker P) := by
    have := LinearMap.finrank_range_add_finrank_ker P
    omega
  have h2 : Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact Subtype.ext (hinj v v.2 (congrArg Subtype.val hv))
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h1).1 h2 ⟨w, hw⟩
  exact ⟨v, v.2, congrArg Subtype.val hv⟩

/-- The step `H2` for one simplex, with explicit constants. -/
theorem transverse_faces {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (P : V →L[ℝ] V) (F : V → V) (o : V) {b ρ κ l : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hκ0 : 0 < κ) (hκ : κ ≤ ρ ^ 2 / 64) (hl : 1 ≤ l) (hP : ∀ v, ‖P v‖ ≤ l * ‖v‖)
    (hPP : ∀ v, P (P v) = P v) (hFo : F o = o) (hFF : ∀ x, F (F x) = F x)
    (hest : ∀ x ∈ closedBall o (2 * b), ∀ y ∈ closedBall o (2 * b),
      ‖F x - F y - P (x - y)‖ ≤ κ / l ^ 4 * ‖x - y‖)
    (τ : Finset V) (hτ : (τ : Set V) ⊆ closedBall o b)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (τ : Set V)) +
      Module.finrank ℝ (LinearMap.range (P : V →ₗ[ℝ] V)) = Module.finrank ℝ V)
    (hav : ∀ s ⊂ τ, s.Nonempty → ∀ x ∈ convexHull ℝ (s : Set V), ∀ y, F y = y → ρ * b ≤ dist x y) :
    (∀ x ∈ convexHull ℝ (τ : Set V), F x = x → ∃ y ∈ convexHull ℝ (τ : Set V),
      y - o ∈ LinearMap.range (P : V →ₗ[ℝ] V) ∧ dist x y ≤ 32 * κ / (ρ * l ^ 3) * b) ∧
    ∀ y ∈ convexHull ℝ (τ : Set V), y - o ∈ LinearMap.range (P : V →ₗ[ℝ] V) →
      ∃ x ∈ convexHull ℝ (τ : Set V), F x = x ∧ dist x y ≤ 32 * κ / (ρ * l ^ 3) * b := by
  have hl0 : 0 < l := by linarith
  obtain ⟨k, hkd⟩ : ∃ k, k = κ / l ^ 4 := ⟨_, rfl⟩
  rw [← hkd] at hest
  have hk0 : 0 < k := by rw [hkd]; positivity
  have hkκ : k ≤ κ := by rw [hkd]; exact div_le_self hκ0.le (one_le_pow₀ hl)
  have hρ2 : ρ ^ 2 ≤ ρ := by rw [sq]; exact mul_le_of_le_one_left hρ.le hρ1
  -- the radius
  obtain ⟨m, hm⟩ : ∃ m, m = 32 * κ / (ρ * l ^ 3) := ⟨_, rfl⟩
  rw [← hm]
  have hm0 : 0 < m := by rw [hm]; positivity
  have hmk : ρ * m = 32 * (l * k) := by rw [hm, hkd]; field_simp
  have hlm : l * m ≤ ρ / 2 := by
    have e1 : l * m = 32 * κ / (ρ * l ^ 2) := by rw [hm]; field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    have e2 : 1 ≤ l ^ 2 := one_le_pow₀ hl
    calc 32 * κ ≤ ρ ^ 2 / 2 * 1 := by linarith
      _ ≤ ρ ^ 2 / 2 * l ^ 2 := by gcongr
      _ = _ := by ring
  have hmρ : m ≤ ρ / 2 := (le_mul_of_one_le_left hm0.le hl).trans hlm
  have hlk : k ≤ l * k := le_mul_of_one_le_left hk0.le hl
  have hball : convexHull ℝ (τ : Set V) ⊆ closedBall o b := convexHull_min hτ (convex_closedBall _ _)
  have hbig : closedBall o b ⊆ closedBall o (2 * b) := closedBall_subset_closedBall (by linarith)
  have hoo : o ∈ closedBall o (2 * b) := mem_closedBall_self (by positivity)
  have hmb : m * b ≤ ρ / 2 * b := by gcongr
  have hρb : 0 < ρ * b := by positivity
  have htr : ∀ q ∈ convexHull ℝ (τ : Set V), ‖(q - o) - P (q - o)‖ ≤ k * b →
      ∀ v ∈ vectorSpan ℝ (τ : Set V), ρ / 8 * ‖v‖ ≤ ‖v - P v‖ := fun q hq hqT v hv =>
    transverse P F o hb hρ hρ1 hk0.le (by linarith) hPP hFo hFF hest τ hτ hav hq hqT hv
  have hsol : ∀ q ∈ convexHull ℝ (τ : Set V), ‖(q - o) - P (q - o)‖ ≤ k * b →
      ∀ w, P w = 0 → ∃ v ∈ vectorSpan ℝ (τ : Set V), v - P v = w := fun q hq hqT w hw =>
    solve_equation (P : V →ₗ[ℝ] V) hPP _ hdim (fun v hv h0 => by
      have h1 := htr q hq hqT v hv
      have h2 : v - P v = 0 := h0
      rw [h2, norm_zero] at h1
      exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right h1 (by positivity))) w hw
  constructor
  · intro x hx hFx
    have hxb := hball hx
    have h1 : ‖(x - o) - P (x - o)‖ ≤ k * b := by
      have h2 := hest x (hbig hxb) o hoo
      rw [hFx, hFo, ← dist_eq_norm x o] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left (mem_closedBall.1 hxb) hk0.le)
    obtain ⟨v, hv, hvw⟩ := hsol x hx h1 (-((x - o) - P (x - o)))
      (by rw [map_neg, map_sub, hPP, sub_self, neg_zero])
    have h2 := htr x hx h1 v hv
    rw [hvw, norm_neg] at h2
    have h3 : ‖v‖ ≤ m * b := by
      have e1 : ρ * ‖v‖ ≤ ρ * (m * b) := by
        have e2 : ρ * (m * b) = 32 * (l * k) * b := by rw [← hmk]; ring
        have e3 : k * b ≤ l * k * b := by gcongr
        have e4 : 0 < k * b := by positivity
        rw [e2]; linarith
      exact le_of_mul_le_mul_left e1 hρ
    refine ⟨x + v, ?_, ⟨x + v - o, ?_⟩, ?_⟩
    · rcases eq_or_ne v 0 with rfl | hv0
      · rwa [add_zero]
      obtain ⟨s, hs, hs1, σ, hσ, hσne, hz⟩ := exit_face τ hx hv hv0
      refine hs1 ?_
      by_contra! hlt
      have h4 := hav σ hσ hσne _ hz x hFx
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs] at h4
      have h5 : s * ‖v‖ ≤ 1 * ‖v‖ := by gcongr
      linarith
    · show P (x + v - o) = x + v - o
      have e1 : x + v - o = (x - o) + v := by abel
      have e2 : v = -((x - o) - P (x - o)) + P v := by rw [← hvw]; abel
      rw [e1, map_add]
      conv_rhs => rw [e2]
      abel
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg]; exact h3
  · intro q hq hqW
    have hqb := hball hq
    have hPq : P (q - o) = q - o := by
      obtain ⟨u, hu⟩ := hqW
      have hu' : P u = q - o := hu
      rw [← hu', hPP]
    have h1 : ‖(q - o) - P (q - o)‖ ≤ k * b := by
      rw [hPq, sub_self, norm_zero]; positivity
    have hS : ∀ w, ∃ v, P w = 0 → v ∈ vectorSpan ℝ (τ : Set V) ∧ v - P v = w := fun w => by
      by_cases hw : P w = 0
      · obtain ⟨v, hv⟩ := hsol q hq h1 w hw
        exact ⟨v, fun _ => hv⟩
      · exact ⟨0, fun h => absurd h hw⟩
    choose S hS using hS
    -- the right-hand side of the equation
    let w : V → V := fun v => P (q - F (q + v)) - (q - F (q + v))
    have hw : ∀ v, P (w v) = 0 := fun v => by
      show P (P (q - F (q + v)) - (q - F (q + v))) = 0
      rw [map_sub, hPP, sub_self]
    have hIP : ∀ u, ‖P u - u‖ ≤ 2 * l * ‖u‖ := fun u => by
      have e1 := norm_sub_le (P u) u
      have e2 : 1 * ‖u‖ ≤ l * ‖u‖ := by gcongr
      linarith [hP u]
    have hin : ∀ v, ‖v‖ ≤ m * b → q + v ∈ closedBall o (2 * b) := fun v hv => by
      rw [mem_closedBall] at hqb ⊢
      have e1 := dist_triangle (q + v) q o
      rw [dist_eq_norm (q + v) q, add_sub_cancel_left] at e1
      have e2 : ρ / 2 * b ≤ 1 * b := by gcongr; linarith
      linarith
    have hcon : ∀ v v', ‖v‖ ≤ m * b → ‖v'‖ ≤ m * b → ‖w v - w v'‖ ≤ 2 * (l * k) * ‖v - v'‖ := by
      intro v v' hv hv'
      have e1 := hest _ (hin v hv) _ (hin v' hv')
      rw [add_sub_add_left_eq_sub] at e1
      have e2 : w v - w v' = -(P (F (q + v) - F (q + v') - P (v - v')) -
          (F (q + v) - F (q + v') - P (v - v'))) := by
        show (P (q - F (q + v)) - (q - F (q + v))) - (P (q - F (q + v')) - (q - F (q + v'))) = _
        have e3 := hPP (v - v')
        simp only [map_sub] at e3 ⊢
        rw [e3]
        abel
      rw [e2, norm_neg]
      calc _ ≤ 2 * l * ‖F (q + v) - F (q + v') - P (v - v')‖ := hIP _
        _ ≤ 2 * l * (k * ‖v - v'‖) := by gcongr
        _ = _ := by ring
    have hSn : ∀ v v', ρ / 8 * ‖S (w v) - S (w v')‖ ≤ ‖w v - w v'‖ := fun v v' => by
      obtain ⟨a1, a2⟩ := hS _ (hw v)
      obtain ⟨b1, b2⟩ := hS _ (hw v')
      have e1 := htr q hq h1 _ (Submodule.sub_mem _ a1 b1)
      have e2 : S (w v) - S (w v') - P (S (w v) - S (w v')) = w v - w v' := by
        conv_rhs => rw [← a2, ← b2]
        rw [map_sub]; abel
      rwa [e2] at e1
    have hw0 : ‖w 0‖ ≤ 2 * (l * k) * b := by
      have e1 := hest q (hbig hqb) o hoo
      rw [hFo, hPq] at e1
      have e2 : F q - o - (q - o) = -(q - F q) := by abel
      rw [e2, norm_neg, ← dist_eq_norm q o] at e1
      show ‖P (q - F (q + 0)) - (q - F (q + 0))‖ ≤ _
      rw [add_zero]
      calc _ ≤ 2 * l * ‖q - F q‖ := hIP _
        _ ≤ 2 * l * (k * b) := by
          gcongr
          exact e1.trans (mul_le_mul_of_nonneg_left (mem_closedBall.1 hqb) hk0.le)
        _ = _ := by ring
    obtain ⟨v, hvm, hfix⟩ := fixed_point_ball (fun v => S (w v)) (ρ := m * b) (by positivity) (by
        obtain ⟨a1, a2⟩ := hS _ (hw 0)
        have e1 := htr q hq h1 _ a1
        rw [a2] at e1
        have e2 : ρ * ‖S (w 0)‖ ≤ ρ * (m * b / 2) := by
          have e3 : ρ * (m * b / 2) = 16 * (l * k) * b := by
            calc _ = ρ * m * b / 2 := by ring
              _ = _ := by rw [hmk]; ring
          rw [e3]; linarith
        exact le_of_mul_le_mul_left e2 hρ) (by
      intro v v' hv hv'
      have e1 := (hSn v v').trans (hcon v v' hv hv')
      have e2 : ρ * ‖S (w v) - S (w v')‖ ≤ ρ * (1 / 2 * ‖v - v'‖) := by
        have e3 : 16 * (l * k) * ‖v - v'‖ ≤ ρ * (1 / 2) * ‖v - v'‖ := by
          have e4 : ρ * m ≤ ρ * 1 := mul_le_mul_of_nonneg_left (by linarith) hρ.le
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        linarith
      exact le_of_mul_le_mul_left e2 hρ)
    obtain ⟨hvD, hveq⟩ := hS _ (hw v)
    have hfix' : S (w v) = v := hfix
    rw [hfix'] at hvD hveq
    -- the solution is a fixed point of `F`
    set z := q + v with hz
    have hPz : P (z - F z) = z - F z := by
      have e1 : v - P v = P (q - F z) - (q - F z) := hveq
      have e2 : z - F z = v + (q - F z) := by rw [hz]; abel
      have e3 : v = P v + (P (q - F z) - (q - F z)) := by rw [← e1]; abel
      rw [e2, map_add]
      conv_rhs => rw [e3]
      abel
    have hzb := hin v hvm
    have hFzb : F z ∈ closedBall o (2 * b) := by
      have e1 := hest z hzb o hoo
      rw [hFo] at e1
      have e2 : F z - o = (F z - o - P (z - o)) + ((q - o) + P v) := by
        have : z - o = (q - o) + v := by rw [hz]; abel
        rw [this, map_add, hPq]; abel
      rw [mem_closedBall, dist_eq_norm, e2]
      rw [mem_closedBall, dist_eq_norm] at hqb hzb
      have e3 : k * ‖z - o‖ ≤ k * (2 * b) := by gcongr
      have e4 : ‖P v‖ ≤ l * m * b := by
        calc _ ≤ l * ‖v‖ := hP v
          _ ≤ l * (m * b) := by gcongr
          _ = _ := by ring
      have e5 : l * m * b ≤ 1 / 2 * b := by gcongr; linarith
      have e6 : k * b ≤ 1 / 64 * b := by gcongr; linarith
      have e7 := norm_add_le (F z - o - P (z - o)) ((q - o) + P v)
      have e8 := norm_add_le (q - o) (P v)
      linarith
    have hFz : F z = z := by
      have e1 := hest z hzb (F z) hFzb
      rw [hFF, sub_self, zero_sub, norm_neg, hPz] at e1
      have e2 : k * ‖z - F z‖ ≤ 1 / 2 * ‖z - F z‖ := by gcongr; linarith
      exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))).symm
    refine ⟨z, ?_, hFz, ?_⟩
    · rcases eq_or_ne v 0 with h0 | hv0
      · rw [hz, h0, add_zero]; exact hq
      obtain ⟨s, hs, hs1, σ, hσ, hσne, hy⟩ := exit_face τ hq hvD hv0
      refine hs1 ?_
      by_contra! hlt
      have h4 := hav σ hσ hσne _ hy z hFz
      have h5 : q + s • v - z = (s - 1) • v := by rw [hz]; module
      rw [dist_eq_norm, h5, norm_smul, Real.norm_of_nonpos (by linarith)] at h4
      have h6 : -(s - 1) * ‖v‖ ≤ 1 * ‖v‖ := by gcongr; linarith
      linarith
    · rw [dist_eq_norm, hz, add_sub_cancel_left]; exact hvm

theorem OMA.solution : OMA.R_mo_309734_R1_H2_R1_H4_R1.H2 := by
  intro n N ρ ε hρ hε
  have hρ' : 0 < min ρ 1 := lt_min hρ one_pos
  refine ⟨min ((min ρ 1) ^ 2 / 64) ((min ρ 1) * ε / 32), by positivity, ?_⟩
  intro l b P F o hl hb hP hPP hrk hFo hFF hest τ hτc hind hτb hav
  have hl0 : 0 < l := by linarith
  have hnN : n ≤ N := by
    have h1 := Submodule.finrank_le (LinearMap.range (P : (EuclideanSpace ℝ (Fin N)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin N))))
    rw [hrk] at h1
    simpa using h1
  have hdim : Module.finrank ℝ (vectorSpan ℝ (τ : Set (EuclideanSpace ℝ (Fin N)))) = N - n := by
    have h1 := hind.finrank_vectorSpan (n := N - n) (by rw [Fintype.card_coe]; omega)
    rwa [Subtype.range_coe_subtype, Finset.setOfPred_mem] at h1
  have hmain := transverse_faces P F o hb hρ' (min_le_right _ _) (by positivity) (min_le_left _ _) hl hP
    hPP hFo hFF hest τ hτb (by rw [hdim, hrk, finrank_euclideanSpace_fin]; omega)
    (fun s hs hsne x hx y hy =>
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le).trans (hav s hs hsne x hx y hy))
  have hle : 32 * min ((min ρ 1) ^ 2 / 64) ((min ρ 1) * ε / 32) / (min ρ 1 * l ^ 3) * b
      ≤ ε / l ^ 3 * b := by
    have h1 : 32 * min ((min ρ 1) ^ 2 / 64) ((min ρ 1) * ε / 32) ≤ min ρ 1 * ε := by
      linarith [min_le_right ((min ρ 1) ^ 2 / 64) ((min ρ 1) * ε / 32)]
    have h2 : min ρ 1 * ε / (min ρ 1 * l ^ 3) = ε / l ^ 3 := by field_simp
    rw [← h2]
    gcongr
  refine ⟨fun x hx hFx => ?_, fun y hy hyW => ?_⟩
  · obtain ⟨y, h1, h2, h3⟩ := hmain.1 x hx hFx
    exact ⟨y, h1, h2, h3.trans hle⟩
  · obtain ⟨x, h1, h2, h3⟩ := hmain.2 y hy hyW
    exact ⟨x, h1, h2, h3.trans hle⟩
