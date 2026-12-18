import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R2_H1_R1
import Mathlib

/-!
Proof of `Erdos101.erdos_101.R2.H1.R4.H2.R3.H1.R2.H1.R1.H2`:
extracting a dense subset `U ⊆ T` (via Cauchy–Schwarz around a high-degree vertex `y₀ ∈ V1`)
and transporting local `k = 4` consistent nonzero weights `w : V → ℝˣ` along length-≤2 paths
so the dual functional `r ↦ ∑ u, w u * r u` separates every `Pi.single v 1` from the span.
-/

-- Credit: @longvvy

namespace Erdos101WeightTransportProof

open EuclideanGeometry
open scoped Classical

/-- If `z ∈ line[ℝ, x, y]` and `x, y, z` are pairwise distinct, there exists a unique `α ∈ ℝ`
with `α ≠ 0`, `α ≠ 1`, and `z = (1 - α) • x + α • y`. -/
private lemma exists_affine_coeff {x y z : ℝ²}
    (hxz : x ≠ z) (hyz : y ≠ z) (hz : z ∈ line[ℝ, x, y]) :
    ∃ α : ℝ, α ≠ 0 ∧ α ≠ 1 ∧ z = (1 - α) • x + α • y := by
  have hmem : z -ᵥ x ∈ (line[ℝ, x, y]).direction :=
    AffineSubspace.vsub_mem_direction hz (left_mem_affineSpan_pair ℝ x y)
  rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨β, hβ⟩
  -- hβ : β • (x -ᵥ y) = z -ᵥ x, so z = x + (-β) • (y - x) = (1 + β) • x + (-β) • y
  let α : ℝ := -β
  have hz_eq : z = (1 - α) • x + α • y := by
    have h1 : z - x = β • (x - y) := by simpa [vsub_eq_sub] using hβ.symm
    have h2 : z = x + β • (x - y) := eq_add_of_sub_eq' h1
    rw [h2]
    dsimp only [α]
    rw [sub_neg_eq_add, add_smul, one_smul, smul_sub, neg_smul]
    abel
  refine ⟨α, ?_, ?_, hz_eq⟩
  · intro h0
    rw [h0, sub_zero, one_smul, zero_smul, add_zero] at hz_eq
    exact hxz hz_eq.symm
  · intro h1
    rw [h1, sub_self, zero_smul, one_smul, zero_add] at hz_eq
    exact hyz hz_eq.symm

/-- Existence of a linear functional `L : ℝ² →ₗ[ℝ] ℝ` with `L v = 1` for any nonzero `v : ℝ²`. -/
private lemma exists_dual_eq_one {v : ℝ²} (hv : v ≠ 0) :
    ∃ L : ℝ² →ₗ[ℝ] ℝ, L v = 1 := by
  have hcoord : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    ext i
    fin_cases i
    · exact hall.1
    · exact hall.2
  rcases hcoord with h0 | h1
  · refine ⟨{ toFun := fun x => (v 0)⁻¹ * x 0
              map_add' := fun x y => by simp [mul_add]
              map_smul' := fun c x => by simp [smul_eq_mul]; ring }, ?_⟩
    exact inv_mul_cancel₀ h0
  · refine ⟨{ toFun := fun x => (v 1)⁻¹ * x 1
              map_add' := fun x y => by simp [mul_add]
              map_smul' := fun c x => by simp [smul_eq_mul]; ring }, ?_⟩
    exact inv_mul_cancel₀ h1

/-- For a collinear triple `(x, y, z)` with `z = (1 - α) • x + α • y` (`x ≠ y`, `α ≠ 0`, `α ≠ 1`),
the edge weight equations for `wx, wy, wz : ℝ` hold iff `wy = (α / (1 - α)) * wx` and
`wz = (1 / (1 - α)) * wx`. -/
private lemma weight_eq_iff {x y z : ℝ²} {α wx wy wz : ℝ}
    (hxy : x ≠ y) (hα1 : α ≠ 1) (hz : z = (1 - α) • x + α • y) :
    (∀ (L : ℝ² →ₗ[ℝ] ℝ) (t : ℝ), wx * (L x + t) + wy * (L y + t) = wz * (L z + t)) ↔
      (wy = (α / (1 - α)) * wx ∧ wz = (1 / (1 - α)) * wx) := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  constructor
  · intro h
    have hsum : wx + wy = wz := by
      simpa using h 0 1
    obtain ⟨L, hL⟩ := exists_dual_eq_one (sub_ne_zero.mpr hxy.symm)
    have hLval := h L (-L x)
    have hLx : L x + -L x = 0 := by ring
    have hLy : L y + -L x = 1 := by
      have : L (y - x) = L y - L x := map_sub L y x
      linarith
    have hLz : L z + -L x = α := by
      have h1 : L z = (1 - α) * L x + α * L y := by
        rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have h2 : L y - L x = 1 := by linarith
      linear_combination h1 + α * h2
    rw [hLx, hLy, hLz] at hLval
    have hwy : wy = α * wz := by linarith
    have hwx : wx = (1 - α) * wz := by linarith
    have hwz : wz = (1 / (1 - α)) * wx := by
      rw [hwx]
      field_simp [h1α]
    have hwy' : wy = (α / (1 - α)) * wx := by
      rw [hwy, hwz]
      field_simp [h1α]
    exact ⟨hwy', hwz⟩
  · rintro ⟨hwy, hwz⟩ L t
    have hLz : L z = (1 - α) * L x + α * L y := by
      rw [hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hwy, hwz, hLz]
    field_simp [h1α]
    ring

/-- If a global nonzero weight `w : V → ℝˣ` satisfies every edge of `U`, then no standard basis
vector `Pi.single v 1` lies in the span of the edge-generated linear forms. -/
private lemma single_not_mem_span_of_weights {V : Finset ℝ²} {U : Finset (V × V × V)}
    (w : V → ℝˣ)
    (hw : ∀ e ∈ U, ∀ (L : ℝ² →ₗ[ℝ] ℝ) (t : ℝ),
      (w e.1 : ℝ) * (L e.1.val + t) +
        (w e.2.1 : ℝ) * (L e.2.1.val + t) =
        (w e.2.2 : ℝ) * (L e.2.2.val + t)) :
    ∀ v : V, Pi.single v (1 : ℝ) ∉ Submodule.span ℝ
      {r : V → ℝ | ∃ e ∈ U, ∃ L : ℝ² →ₗ[ℝ] ℝ, ∃ t : ℝ,
        r = Pi.single e.1 (L e.1.val + t) +
          Pi.single e.2.1 (L e.2.1.val + t) -
          Pi.single e.2.2 (L e.2.2.val + t)} := by
  let φ : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun r => ∑ u : V, (w u : ℝ) * r u
      map_add' := fun r₁ r₂ => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c r => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring }
  have hφ_single : ∀ (u : V) (a : ℝ), φ (Pi.single u a) = (w u : ℝ) * a := by
    intro u a
    dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single u]
    · simp
    · intro x _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ u) h
  have hker : Submodule.span ℝ
      {r : V → ℝ | ∃ e ∈ U, ∃ L : ℝ² →ₗ[ℝ] ℝ, ∃ t : ℝ,
        r = Pi.single e.1 (L e.1.val + t) +
          Pi.single e.2.1 (L e.2.1.val + t) -
          Pi.single e.2.2 (L e.2.2.val + t)} ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro r ⟨e, he, L, t, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
      hφ_single, hφ_single, hφ_single]
    linarith [hw e he L t]
  intro v hv
  have h0 : φ (Pi.single v (1 : ℝ)) = 0 := LinearMap.mem_ker.mp (hker hv)
  rw [hφ_single, mul_one] at h0
  exact (w v).ne_zero h0

end Erdos101WeightTransportProof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R3_H1_R2_H1_R1.H2 := by
  classical
  open EuclideanGeometry Erdos101WeightTransportProof in
  intro ρ hρ
  refine ⟨ρ ^ 2, sq_pos_of_pos hρ, 4, ?_⟩
  intro V V0 V1 V2 _hV0 _hV1 _hV2 h01 h02 h12 T hTcard hTinj hTgeom hlocal
  by_cases hVempty : V = ∅
  · subst hVempty
    refine ⟨∅, Finset.empty_subset _, by simp, fun v => Finset.notMem_empty v.1 v.2 |>.elim⟩
  have hVpos : 0 < V.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hVempty)
  -- Helper: distinctness of vertices of any edge e ∈ T
  have hedge_ne : ∀ e ∈ T,
      (e.1 : ℝ²) ≠ e.2.1 ∧ (e.1 : ℝ²) ≠ e.2.2 ∧ (e.2.1 : ℝ²) ≠ e.2.2 := by
    intro e he
    rcases hTgeom e he with ⟨h0, h1, h2, _⟩
    exact ⟨fun h => Finset.disjoint_left.mp h01 h0 (h ▸ h1),
      fun h => Finset.disjoint_left.mp h02 h0 (h ▸ h2),
      fun h => Finset.disjoint_left.mp h12 h1 (h ▸ h2)⟩
  -- For each e ∈ T, extract its rigid affine coefficient α(e)
  have hα_ex : ∀ e ∈ T, ∃ α : ℝ, α ≠ 0 ∧ α ≠ 1 ∧
      (e.2.2 : ℝ²) = (1 - α) • (e.1 : ℝ²) + α • (e.2.1 : ℝ²) := by
    intro e he
    rcases hedge_ne e he with ⟨_, hxz, hyz⟩
    exact exists_affine_coeff hxz hyz (hTgeom e he).2.2.2
  let αOf (e : V × V × V) : ℝ := if h : e ∈ T then (hα_ex e h).choose else 2
  have hα_spec : ∀ e ∈ T, αOf e ≠ 0 ∧ αOf e ≠ 1 ∧
      (e.2.2 : ℝ²) = (1 - αOf e) • (e.1 : ℝ²) + αOf e • (e.2.1 : ℝ²) := by
    intro e he
    simpa only [αOf, dif_pos he] using (hα_ex e he).choose_spec
  let ryx (e : V × V × V) : ℝˣ :=
    if h : e ∈ T then
      Units.mk0 (αOf e / (1 - αOf e))
        (div_ne_zero (hα_spec e h).1 (sub_ne_zero.mpr (hα_spec e h).2.1.symm))
    else 1
  let rzx (e : V × V × V) : ℝˣ :=
    if h : e ∈ T then
      Units.mk0 (1 / (1 - αOf e))
        (div_ne_zero one_ne_zero (sub_ne_zero.mpr (hα_spec e h).2.1.symm))
    else 1
  have hryx_val : ∀ e ∈ T, (ryx e : ℝ) = αOf e / (1 - αOf e) := fun e he => by
    simp [ryx, dif_pos he]
  have hrzx_val : ∀ e ∈ T, (rzx e : ℝ) = 1 / (1 - αOf e) := fun e he => by
    simp [rzx, dif_pos he]
  have hweight_iff : ∀ e ∈ T, ∀ w : V → ℝˣ,
      (∀ (L : ℝ² →ₗ[ℝ] ℝ) (t : ℝ),
        (w e.1 : ℝ) * (L e.1.val + t) + (w e.2.1 : ℝ) * (L e.2.1.val + t) =
          (w e.2.2 : ℝ) * (L e.2.2.val + t)) ↔
        (w e.2.1 = ryx e * w e.1 ∧ w e.2.2 = rzx e * w e.1) := by
    intro e he w
    have h := weight_eq_iff (wx := (w e.1 : ℝ)) (wy := (w e.2.1 : ℝ)) (wz := (w e.2.2 : ℝ))
      (hedge_ne e he).1 (hα_spec e he).2.1 (hα_spec e he).2.2
    rw [h]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Units.ext (by rw [Units.val_mul, hryx_val e he]; exact h1),
        Units.ext (by rw [Units.val_mul, hrzx_val e he]; exact h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [← hryx_val e he, ← Units.val_mul]; exact congrArg Units.val h1,
        by rw [← hrzx_val e he, ← Units.val_mul]; exact congrArg Units.val h2⟩
  -- Step 1: Pick root y₀ : V by Cauchy–Schwarz so U(y₀) has ≥ ρ^2 * |V|^2 edges
  let deg0 (x : V) : ℕ := (T.filter fun e => e.1 = x).card
  let Uof (y₀ : V) : Finset (V × V × V) :=
    T.filter fun e => ∃ e₀ ∈ T, e₀.1 = e.1 ∧ e₀.2.1 = y₀
  have hpair_inj : ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁.1 = e₂.1 → e₁.2.1 = e₂.2.1 → e₁ = e₂ := by
    intro e₁ h1 e₂ h2 hx hy
    exact hTinj h1 h2 (by dsimp only; rw [hx, hy])
  have hsum_deg0 : ∑ x : V, deg0 x = T.card := by
    have h1 : ∀ x : V, deg0 x = ∑ e ∈ T, if e.1 = x then 1 else 0 := fun x => by
      simp only [deg0, Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp
  have hsum_U : ∑ y₀ : V, (Uof y₀).card = ∑ x : V, (deg0 x) ^ 2 := by
    have h1 : ∀ y₀ : V, (Uof y₀).card =
        ∑ e ∈ T, if ∃ e₀ ∈ T, e₀.1 = e.1 ∧ e₀.2.1 = y₀ then 1 else 0 := fun y₀ => by
      simp only [Uof, Finset.card_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hinner : ∀ e ∈ T,
        (∑ y₀ : V, if ∃ e₀ ∈ T, e₀.1 = e.1 ∧ e₀.2.1 = y₀ then (1 : ℕ) else 0) = deg0 e.1 := by
      intro e _
      have hset : (Finset.univ.filter fun y₀ : V => ∃ e₀ ∈ T, e₀.1 = e.1 ∧ e₀.2.1 = y₀) =
          (T.filter fun e₀ => e₀.1 = e.1).image (fun e₀ => e₀.2.1) := by
        ext y₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨e₀, he₀, hx, hy⟩; exact ⟨e₀, ⟨he₀, hx⟩, hy⟩
        · rintro ⟨e₀, ⟨he₀, hx⟩, hy⟩; exact ⟨e₀, he₀, hx, hy⟩
      have hinj_y : Set.InjOn (fun e₀ : V × V × V => e₀.2.1)
          ((T.filter fun e₀ => e₀.1 = e.1) : Set (V × V × V)) := by
        intro e₁ h1 e₂ h2 hy
        exact hpair_inj e₁ (Finset.mem_filter.mp h1).1 e₂ (Finset.mem_filter.mp h2).1
          ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hy
      rw [← Finset.card_filter, hset, Finset.card_image_of_injOn hinj_y]
    rw [Finset.sum_congr rfl hinner]
    have hgroup : ∑ e ∈ T, deg0 e.1 = ∑ x : V, ∑ e ∈ T, if e.1 = x then deg0 x else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single e.1]
      · simp
      · intro x _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hgroup]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
  -- Cauchy–Schwarz: (T.card)^2 ≤ V.card * ∑ x, (deg0 x)^2
  have hcs : (T.card : ℝ) ^ 2 ≤ (V.card : ℝ) * ∑ y₀ : V, ((Uof y₀).card : ℝ) := by
    have hcs0 : (∑ x : V, (deg0 x : ℝ)) ^ 2 ≤
        (∑ _x : V, (1 : ℝ) ^ 2) * (∑ x : V, (deg0 x : ℝ) ^ 2) := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : V => (1 : ℝ)) (fun x => (deg0 x : ℝ))
    have hsum1 : (∑ _x : V, (1 : ℝ) ^ 2) = (V.card : ℝ) := by simp
    have hsum_deg0_r : (∑ x : V, (deg0 x : ℝ)) = (T.card : ℝ) := by exact_mod_cast hsum_deg0
    have hsum_U_r : (∑ y₀ : V, ((Uof y₀).card : ℝ)) = (∑ x : V, (deg0 x : ℝ) ^ 2) := by
      exact_mod_cast hsum_U
    rw [hsum1, hsum_deg0_r, ← hsum_U_r] at hcs0
    exact hcs0
  -- Pigeonhole: pick y₀ : V with (Uof y₀).card ≥ ρ^2 * V.card^2
  have hex_y₀ : ∃ y₀ : V, ρ ^ 2 * (V.card : ℝ) ^ 2 ≤ ((Uof y₀).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hnonempty : (Finset.univ : Finset V).Nonempty := by
      rcases Finset.card_pos.mp hVpos with ⟨v, hv⟩
      exact ⟨⟨v, hv⟩, Finset.mem_univ _⟩
    have hlt : ∑ y₀ : V, ((Uof y₀).card : ℝ) < ∑ _y₀ : V, (ρ ^ 2 * (V.card : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hnonempty fun y₀ _ => hall y₀
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at hlt
    have hTsq : ρ ^ 2 * (V.card : ℝ) ^ 4 ≤ (T.card : ℝ) ^ 2 := by
      have h1 : (ρ * (V.card : ℝ) ^ 2) ^ 2 ≤ (T.card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hTcard 2
      linarith [show (ρ * (V.card : ℝ) ^ 2) ^ 2 = ρ ^ 2 * (V.card : ℝ) ^ 4 by ring]
    have hVpos_r : (0 : ℝ) < (V.card : ℝ) := by exact_mod_cast hVpos
    have hmul_lt : (V.card : ℝ) * ∑ y₀ : V, ((Uof y₀).card : ℝ) <
        (V.card : ℝ) * ((V.card : ℝ) * (ρ ^ 2 * (V.card : ℝ) ^ 2)) :=
      mul_lt_mul_of_pos_left hlt hVpos_r
    have : (V.card : ℝ) * ((V.card : ℝ) * (ρ ^ 2 * (V.card : ℝ) ^ 2)) =
        ρ ^ 2 * (V.card : ℝ) ^ 4 := by ring
    linarith
  rcases hex_y₀ with ⟨y₀, hUcard⟩
  let U := Uof y₀
  have hUsub : U ⊆ T := Finset.filter_subset _ _
  -- Step 2: Construct consistent global weights w : V → ℝˣ on U using local k = 4 consistency
  have hX₀_ex : ∀ x : V, (∃ e₀ ∈ T, e₀.1 = x ∧ e₀.2.1 = y₀) →
      ∃ e₀ ∈ T, e₀.1 = x ∧ e₀.2.1 = y₀ := fun _ h => h
  let e₀Of (x : V) : V × V × V :=
    if h : ∃ e₀ ∈ T, e₀.1 = x ∧ e₀.2.1 = y₀ then h.choose else (x, y₀, x)
  have he₀_spec : ∀ x : V, (∃ e₀ ∈ T, e₀.1 = x ∧ e₀.2.1 = y₀) →
      e₀Of x ∈ T ∧ (e₀Of x).1 = x ∧ (e₀Of x).2.1 = y₀ := fun x hx => by
    simpa only [e₀Of, dif_pos hx] using hx.choose_spec
  let w0 (x : V) : ℝˣ := (ryx (e₀Of x))⁻¹
  let e1Of (y : V) : V × V × V :=
    if h : ∃ e ∈ U, e.2.1 = y then h.choose else (y, y, y)
  let e2Of (z : V) : V × V × V :=
    if h : ∃ e ∈ U, e.2.2 = z then h.choose else (z, z, z)
  let w (v : V) : ℝˣ :=
    if (v : ℝ²) ∈ V0 then w0 v
    else if (v : ℝ²) ∈ V1 then ryx (e1Of v) * w0 (e1Of v).1
    else if (v : ℝ²) ∈ V2 then rzx (e2Of v) * w0 (e2Of v).1
    else 1
  have hw_V0 : ∀ v : V, (v : ℝ²) ∈ V0 → w v = w0 v := fun v hv => by
    simp [w, hv]
  have hw_V1 : ∀ v : V, (v : ℝ²) ∈ V1 → w v = ryx (e1Of v) * w0 (e1Of v).1 := fun v hv => by
    have h0 : (v : ℝ²) ∉ V0 := Finset.disjoint_right.mp h01 hv
    simp [w, h0, hv]
  have hw_V2 : ∀ v : V, (v : ℝ²) ∈ V2 → w v = rzx (e2Of v) * w0 (e2Of v).1 := fun v hv => by
    have h0 : (v : ℝ²) ∉ V0 := Finset.disjoint_right.mp h02 hv
    have h1 : (v : ℝ²) ∉ V1 := Finset.disjoint_right.mp h12 hv
    simp [w, h0, h1, hv]
  -- Core consistency lemma: any two edges e₁, e₂ ∈ U sharing y (or z) agree on the transported weight
  have hcons_y : ∀ e₁ ∈ U, ∀ e₂ ∈ U, e₁.2.1 = e₂.2.1 →
      ryx e₁ * w0 e₁.1 = ryx e₂ * w0 e₂.1 := by
    intro e₁ h1 e₂ h2 hyeq
    have h1T : e₁ ∈ T := hUsub h1
    have h2T : e₂ ∈ T := hUsub h2
    have hx₁ : ∃ e₀ ∈ T, e₀.1 = e₁.1 ∧ e₀.2.1 = y₀ := (Finset.mem_filter.mp h1).2
    have hx₂ : ∃ e₀ ∈ T, e₀.1 = e₂.1 ∧ e₀.2.1 = y₀ := (Finset.mem_filter.mp h2).2
    have he₀1 := he₀_spec e₁.1 hx₁
    have he₀2 := he₀_spec e₂.1 hx₂
    let W : Finset (V × V × V) := {e₀Of e₁.1, e₁, e₀Of e₂.1, e₂}
    have hWsub : W ⊆ T := by
      intro e he
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact he₀1.1
      · exact h1T
      · exact he₀2.1
      · exact h2T
    have hWcard : W.card ≤ 4 := by
      exact (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans (by simp)
    obtain ⟨w', hw'⟩ := hlocal W hWsub hWcard
    have hc1 := ((hweight_iff (e₀Of e₁.1) he₀1.1 w').mp (hw' _ (by simp [W]))).1
    have hc2 := ((hweight_iff (e₀Of e₂.1) he₀2.1 w').mp (hw' _ (by simp [W]))).1
    have hd1 := ((hweight_iff e₁ h1T w').mp (hw' _ (by simp [W]))).1
    have hd2 := ((hweight_iff e₂ h2T w').mp (hw' _ (by simp [W]))).1
    rw [he₀1.2.1, he₀1.2.2] at hc1
    rw [he₀2.2.1, he₀2.2.2] at hc2
    have hw'1 : w' e₁.1 = w0 e₁.1 * w' y₀ := by
      dsimp only [w0]; rw [hc1, inv_mul_cancel_left]
    have hw'2 : w' e₂.1 = w0 e₂.1 * w' y₀ := by
      dsimp only [w0]; rw [hc2, inv_mul_cancel_left]
    have heq : (ryx e₁ * w0 e₁.1) * w' y₀ = (ryx e₂ * w0 e₂.1) * w' y₀ := by
      calc (ryx e₁ * w0 e₁.1) * w' y₀
          = ryx e₁ * (w0 e₁.1 * w' y₀) := by rw [mul_assoc]
        _ = ryx e₁ * w' e₁.1 := by rw [← hw'1]
        _ = w' e₁.2.1 := hd1.symm
        _ = w' e₂.2.1 := by rw [hyeq]
        _ = ryx e₂ * w' e₂.1 := hd2
        _ = ryx e₂ * (w0 e₂.1 * w' y₀) := by rw [hw'2]
        _ = (ryx e₂ * w0 e₂.1) * w' y₀ := by rw [mul_assoc]
    exact mul_right_cancel heq
  have hcons_z : ∀ e₁ ∈ U, ∀ e₂ ∈ U, e₁.2.2 = e₂.2.2 →
      rzx e₁ * w0 e₁.1 = rzx e₂ * w0 e₂.1 := by
    intro e₁ h1 e₂ h2 hzeq
    have h1T : e₁ ∈ T := hUsub h1
    have h2T : e₂ ∈ T := hUsub h2
    have hx₁ : ∃ e₀ ∈ T, e₀.1 = e₁.1 ∧ e₀.2.1 = y₀ := (Finset.mem_filter.mp h1).2
    have hx₂ : ∃ e₀ ∈ T, e₀.1 = e₂.1 ∧ e₀.2.1 = y₀ := (Finset.mem_filter.mp h2).2
    have he₀1 := he₀_spec e₁.1 hx₁
    have he₀2 := he₀_spec e₂.1 hx₂
    let W : Finset (V × V × V) := {e₀Of e₁.1, e₁, e₀Of e₂.1, e₂}
    have hWsub : W ⊆ T := by
      intro e he
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact he₀1.1
      · exact h1T
      · exact he₀2.1
      · exact h2T
    have hWcard : W.card ≤ 4 := by
      exact (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans <| Nat.succ_le_succ <|
        (Finset.card_insert_le _ _).trans (by simp)
    obtain ⟨w', hw'⟩ := hlocal W hWsub hWcard
    have hc1 := ((hweight_iff (e₀Of e₁.1) he₀1.1 w').mp (hw' _ (by simp [W]))).1
    have hc2 := ((hweight_iff (e₀Of e₂.1) he₀2.1 w').mp (hw' _ (by simp [W]))).1
    have hd1 := ((hweight_iff e₁ h1T w').mp (hw' _ (by simp [W]))).2
    have hd2 := ((hweight_iff e₂ h2T w').mp (hw' _ (by simp [W]))).2
    rw [he₀1.2.1, he₀1.2.2] at hc1
    rw [he₀2.2.1, he₀2.2.2] at hc2
    have hw'1 : w' e₁.1 = w0 e₁.1 * w' y₀ := by
      dsimp only [w0]; rw [hc1, inv_mul_cancel_left]
    have hw'2 : w' e₂.1 = w0 e₂.1 * w' y₀ := by
      dsimp only [w0]; rw [hc2, inv_mul_cancel_left]
    have heq : (rzx e₁ * w0 e₁.1) * w' y₀ = (rzx e₂ * w0 e₂.1) * w' y₀ := by
      calc (rzx e₁ * w0 e₁.1) * w' y₀
          = rzx e₁ * (w0 e₁.1 * w' y₀) := by rw [mul_assoc]
        _ = rzx e₁ * w' e₁.1 := by rw [← hw'1]
        _ = w' e₁.2.2 := hd1.symm
        _ = w' e₂.2.2 := by rw [hzeq]
        _ = rzx e₂ * w' e₂.1 := hd2
        _ = rzx e₂ * (w0 e₂.1 * w' y₀) := by rw [hw'2]
        _ = (rzx e₂ * w0 e₂.1) * w' y₀ := by rw [mul_assoc]
    exact mul_right_cancel heq
  -- Verify global weight w satisfies every edge e ∈ U
  have hw_global : ∀ e ∈ U, ∀ (L : ℝ² →ₗ[ℝ] ℝ) (t : ℝ),
      (w e.1 : ℝ) * (L e.1.val + t) + (w e.2.1 : ℝ) * (L e.2.1.val + t) =
        (w e.2.2 : ℝ) * (L e.2.2.val + t) := by
    intro e he
    have heT : e ∈ T := hUsub he
    rcases hTgeom e heT with ⟨h0, h1, h2, _⟩
    rw [hweight_iff e heT w]
    rw [hw_V0 e.1 h0, hw_V1 e.2.1 h1, hw_V2 e.2.2 h2]
    have hex1 : ∃ e' ∈ U, e'.2.1 = e.2.1 := ⟨e, he, rfl⟩
    have hex2 : ∃ e' ∈ U, e'.2.2 = e.2.2 := ⟨e, he, rfl⟩
    have he1_mem : e1Of e.2.1 ∈ U ∧ (e1Of e.2.1).2.1 = e.2.1 := by
      simpa only [e1Of, dif_pos hex1] using hex1.choose_spec
    have he2_mem : e2Of e.2.2 ∈ U ∧ (e2Of e.2.2).2.2 = e.2.2 := by
      simpa only [e2Of, dif_pos hex2] using hex2.choose_spec
    exact ⟨hcons_y (e1Of e.2.1) he1_mem.1 e he he1_mem.2,
      hcons_z (e2Of e.2.2) he2_mem.1 e he he2_mem.2⟩
  exact ⟨U, hUsub, hUcard, single_not_mem_span_of_weights w hw_global⟩
