import OMAReductions.R_isospectral_two_point_planar_crystals_are_congruent_R1
import Mathlib

open OMA.S_isospectral_two_point_planar_crystals_are_congruent

/- Recover a reduced generating pair from the first occupied radii left after
removing the origin, then all multiples of the first generator, then both
axes. Their lengths and the length of their sum determine the isometry.
This argument does not require equal covolumes. -/
namespace Rigid

def generates (b : Module.Basis (Fin 2) ℝ Plane) (u v : Plane) : Prop :=
  ∀ p : Plane, p ∈ lattice b ↔ ∃ i j : ℤ, p = i • u + j • v

structure Reduced (b : Module.Basis (Fin 2) ℝ Plane) where
  u : Plane
  v : Plane
  gen : generates b u v
  pos : 0 < ‖u‖
  ord : ‖u‖ ≤ ‖v‖
  neg : inner ℝ u v ≤ 0
  angle : -2 * inner ℝ u v ≤ ‖u‖ ^ 2

variable {b c : Module.Basis (Fin 2) ℝ Plane} {u v : Plane}

def axis (u : Plane) := Set.range (fun k : ℤ => k • u)

def layer (b : Module.Basis (Fin 2) ℝ Plane) (r : ℝ) :=
  {x ∈ lattice b | ‖x‖ = r}

def mask (L : Reduced b) (k : ℕ) : Set Plane :=
  if k = 0 then {0} else if k = 1 then axis L.u else axis L.u ∪ axis L.v

noncomputable def radius (L : Reduced b) (k : ℕ) : ℝ :=
  if k = 0 then ‖L.u‖ else if k = 1 then ‖L.v‖ else ‖L.u + L.v‖

private theorem initial_pair (b : Module.Basis (Fin 2) ℝ Plane) :
    generates b (b 0) (b 1) := by
  have hr : Set.range b = {b 0, b 1} := by
    ext p
    simp [Fin.exists_fin_two, eq_comm]
  intro p
  change p ∈ Submodule.span ℤ (Set.range b) ↔ _
  rw [hr, Submodule.mem_span_pair]
  exact exists_congr fun _ => exists_congr fun _ => eq_comm

private theorem first_nonzero (h : generates b u v) : u ≠ 0 := by
  rintro rfl
  have hmem (i : Fin 2) : b i ∈ lattice b := Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨_, i, hi⟩ := (h (b 0)).mp (hmem 0)
  obtain ⟨_, j, hj⟩ := (h (b 1)).mp (hmem 1)
  simp only [smul_zero, zero_add] at hi hj
  have he : j • b 0 = i • b 1 := by rw [hi, hj, smul_comm]
  have hz : j = 0 := by
    have he' := congrArg (fun p => b.repr p 0) he
    simpa [Module.Basis.repr_self_apply] using he'
  exact b.ne_zero 1 (by rw [hj, hz, zero_smul])

private theorem pair_min (b : Module.Basis (Fin 2) ℝ Plane) :
    ∃ u v, generates b u v ∧
      ∀ x y, generates b x y → ‖u‖^2 + ‖v‖^2 ≤ ‖x‖^2 + ‖y‖^2 := by
  let cost (p : Plane × Plane) := ‖p.1‖^2 + ‖p.2‖^2
  let R := cost (b 0, b 1)
  let S := {p : Plane × Plane | generates b p.1 p.2 ∧ cost p ≤ R}
  let T := Metric.closedBall (0 : Plane) (R + 1) ∩ lattice b
  have hT : T.Finite := ZSpan.setFinite_inter b Metric.isBounded_closedBall
  have hS : S.Finite := by
    apply (hT.prod hT).subset
    rintro ⟨x, y⟩ ⟨hg, hc⟩
    change ‖x‖^2 + ‖y‖^2 ≤ R at hc
    change x ∈ T ∧ y ∈ T
    refine ⟨⟨?_, (hg x).mpr ⟨1, 0, by simp⟩⟩, ⟨?_, (hg y).mpr ⟨0, 1, by simp⟩⟩⟩
    all_goals
      rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith [sq_nonneg (‖x‖-1), sq_nonneg (‖y‖-1), sq_nonneg ‖x‖, sq_nonneg ‖y‖]
  obtain ⟨⟨u, v⟩, ⟨hg, hR⟩, hmin⟩ := Set.exists_min_image S cost hS
    ⟨(b 0, b 1), initial_pair b, le_rfl⟩
  refine ⟨u, v, hg, ?_⟩
  intro x y hxy
  rcases le_total (cost (x, y)) R with h|h
  · exact hmin (x, y) ⟨hxy, h⟩
  · exact hR.trans h

private theorem shear_pair (h : generates b u v) : generates b u (u+v) := by
  intro p
  rw [h]
  constructor
  · rintro ⟨i, j, rfl⟩
    exact ⟨i-j, j, by rw [sub_smul, smul_add]; abel⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨i+j, j, by rw [add_smul, smul_add]; abel⟩

theorem basis_exists : ∀ b : Module.Basis (Fin 2) ℝ Plane, Nonempty (Reduced b) := by
  intro b
  obtain ⟨u, v, hg, hmin⟩ := pair_min b
  obtain ⟨x, y, hxy, hord, he⟩ : ∃ x y, generates b x y ∧ ‖x‖ ≤ ‖y‖ ∧
      ‖x‖^2 + ‖y‖^2 = ‖u‖^2 + ‖v‖^2 := by
    rcases le_total ‖u‖ ‖v‖ with h|h
    · exact ⟨u, v, hg, h, rfl⟩
    refine ⟨v, u, ?_, h, add_comm _ _⟩
    intro p
    rw [hg]
    constructor <;> rintro ⟨i, j, rfl⟩ <;> exact ⟨j, i, add_comm _ _⟩
  obtain ⟨z, hxz, hn, hneg⟩ : ∃ z, generates b x z ∧ ‖z‖ = ‖y‖ ∧ inner ℝ x z ≤ 0 := by
    rcases le_total (inner ℝ x y) 0 with h|h
    · exact ⟨y, hxy, rfl, h⟩
    refine ⟨-y, ?_, norm_neg _, by rw [inner_neg_right]; exact neg_nonpos.mpr h⟩
    intro p
    rw [hxy]
    constructor <;> rintro ⟨i, j, rfl⟩ <;> exact ⟨i, -j, by simp⟩
  refine ⟨⟨x, z, hxz, norm_pos_iff.mpr (first_nonzero hxz), hord.trans_eq hn.symm, hneg, ?_⟩⟩
  have hs := hmin x (x+z) (shear_pair hxz)
  rw [norm_add_sq_real, hn] at hs
  linarith only [hs, he]

/-- The first three minima after removing the origin, the first axis and both axes. -/
theorem minimum_bound : ∀ (L : Reduced b) (i j : ℤ),
  (i ≠ 0 → ‖L.u‖ ≤ ‖i • L.u + j • L.v‖) ∧
  (j ≠ 0 → ‖L.v‖ ≤ ‖i • L.u + j • L.v‖) ∧
  (i ≠ 0 → j ≠ 0 → ‖L.u + L.v‖ ≤ ‖i • L.u + j • L.v‖) := by
  intro L i j
  have abs_one (k : ℤ) (hk : k ≠ 0) : 1 ≤ |(k : ℝ)| := by
    exact_mod_cast Int.one_le_abs hk
  have axis_bound (x : Plane) (k : ℤ) (hk : k ≠ 0) : ‖x‖ ≤ ‖k • x‖ := by
    rw [norm_zsmul ℝ, Real.norm_eq_abs]
    exact le_mul_of_one_le_left (norm_nonneg _) (abs_one k hk)
  by_cases hi : i = 0
  · subst i
    simpa using axis_bound L.v j
  by_cases hj : j = 0
  · subst j
    simpa using axis_bound L.u i
  have hv : ‖L.v‖ ≤ ‖L.u + L.v‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real]
    linarith only [L.angle]
  have hboth : ‖L.u + L.v‖ ≤ ‖i • L.u + j • L.v‖ := by
    have hu : 0 ≤ ‖L.u‖^2 + inner ℝ L.u L.v := by
      linarith only [L.angle, L.neg]
    have hv' : 0 ≤ ‖L.v‖^2 + inner ℝ L.u L.v := by
      linarith only [hu, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr L.ord]
    have hsq (k : ℤ) (hk : k ≠ 0) : 0 ≤ (k : ℝ)^2 - 1 :=
      sub_nonneg.mpr ((one_le_sq_iff_one_le_abs _).mpr (abs_one k hk))
    -- The squared excess splits into three nonnegative terms, even for opposite signs.
    have hsum := add_nonneg
      (add_nonneg (mul_nonneg hu (hsq i hi)) (mul_nonneg hv' (hsq j hj)))
      (mul_nonneg (neg_nonneg.mpr L.neg) (sq_nonneg ((i : ℝ) - (j : ℝ))))
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    apply sub_nonneg.mp
    simp only [← Int.cast_smul_eq_zsmul ℝ, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right]
    convert hsum using 1
    ring
  exact ⟨fun _ => L.ord.trans (hv.trans hboth), fun _ => hv.trans hboth, fun _ _ => hboth⟩

/- First align the short generators by reflection. Polarisation then shows
that the reflection aligning the second generators fixes the first. -/
set_option maxHeartbeats 700000 in
open Submodule in
theorem matching : ∀ (L : Reduced b) (M : Reduced c),
  ‖L.u‖ = ‖M.u‖ → ‖L.v‖ = ‖M.v‖ → ‖L.u + L.v‖ = ‖M.u + M.v‖ →
  ∃ f : Plane ≃ₗᵢ[ℝ] Plane, f '' lattice b = lattice c := by
  intro L M hu hv huv
  let g : Plane ≃ₗᵢ[ℝ] Plane := reflection (ℝ ∙ (L.u - M.u))ᗮ
  have hgu : g L.u = M.u := reflection_sub hu
  have hgv : ‖g L.v‖ = ‖M.v‖ := (g.norm_map L.v).trans hv
  have hadd : ‖M.u + g L.v‖ ^ 2 = ‖M.u + M.v‖ ^ 2 := by
    rw [← hgu, ← map_add, g.norm_map, huv, hgu]
  rw [norm_add_sq_real, norm_add_sq_real, hgv] at hadd
  let k : Plane ≃ₗᵢ[ℝ] Plane := reflection (ℝ ∙ (g L.v - M.v))ᗮ
  have hku : k M.u = M.u := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left, inner_sub_right]
    linarith only [hadd]
  let f := g.trans k
  have hfu : f L.u = M.u := by
    change k (g L.u) = M.u
    rw [hgu, hku]
  have hfv : f L.v = M.v := by
    change k (g L.v) = M.v
    exact reflection_sub hgv
  have hmap (i j : ℤ) : f (i • L.u + j • L.v) = i • M.u + j • M.v := by
    rw [map_add, map_zsmul, map_zsmul, hfu, hfv]
  refine ⟨f, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, j, rfl⟩ := (L.gen x).mp hx
    exact (M.gen _).mpr ⟨i, j, hmap i j⟩
  · intro y hy
    obtain ⟨i, j, rfl⟩ := (M.gen y).mp hy
    exact ⟨_, (L.gen _).mpr ⟨i, j, rfl⟩, hmap i j⟩

theorem unique_zero (L : Reduced b) (i j : ℤ) (h : i • L.u + j • L.v = 0) :
    i = 0 ∧ j = 0 := by
  have hm := minimum_bound L i j
  rw [h, norm_zero] at hm
  exact ⟨Classical.byContradiction fun hi => (not_le.mpr L.pos) (hm.1 hi),
    Classical.byContradiction fun hj => (not_le.mpr (L.pos.trans_le L.ord)) (hm.2.1 hj)⟩

/- The two masks use the same integer pairs. Counting pairs avoids counting the
origin twice when both axes are present. -/
set_option maxHeartbeats 600000 in
theorem mask_count :
    ∀ (L : Reduced b) (M : Reduced c) (k : ℕ) (r : ℝ),
  (∀ j < k, radius L j = radius M j) →
  (layer b r ∩ mask L k).ncard = (layer c r ∩ mask M k).ncard := by
  intro L M k r hr
  let S : Set (ℤ × ℤ) := {p | (p.1 = 0 ∧ p.2 = 0) ∨
    (0 < k ∧ p.2 = 0) ∨ (1 < k ∧ p.1 = 0)}
  let F (u v : Plane) (p : ℤ × ℤ) := p.1 • u + p.2 • v
  have count {d : Module.Basis (Fin 2) ℝ Plane} (N : Reduced d) :
      (layer d r ∩ mask N k).ncard = {p ∈ S | ‖F N.u N.v p‖ = r}.ncard := by
    have inj : Function.Injective (F N.u N.v) := by
      rintro ⟨i, j⟩ ⟨a, b'⟩ he
      change i • N.u + j • N.v = a • N.u + b' • N.v at he
      obtain ⟨hu, hv⟩ := unique_zero N (i-a) (j-b') (by
        rw [sub_smul, sub_smul, sub_add_sub_comm, he, sub_self])
      exact Prod.ext (sub_eq_zero.mp hu) (sub_eq_zero.mp hv)
    rw [← Set.ncard_image_of_injective _ inj]
    apply congrArg Set.ncard
    ext x
    constructor
    · rintro ⟨⟨_, hn⟩, hm⟩
      have witness : ∃ p ∈ S, F N.u N.v p = x := by
        unfold mask at hm
        split at hm
        · exact ⟨(0, 0), Or.inl ⟨rfl, rfl⟩, by simpa [F] using (Set.mem_singleton_iff.mp hm).symm⟩
        · split at hm
          · obtain ⟨i, hi⟩ := hm
            exact ⟨(i, 0), Or.inr (Or.inl ⟨by omega, rfl⟩), by simpa [F] using hi⟩
          · rcases hm with ⟨i, hi⟩ | ⟨j, hj⟩
            · exact ⟨(i, 0), Or.inr (Or.inl ⟨by omega, rfl⟩), by simpa [F] using hi⟩
            · exact ⟨(0, j), Or.inr (Or.inr ⟨by omega, rfl⟩), by simpa [F] using hj⟩
      obtain ⟨p, hp, hpx⟩ := witness
      exact ⟨p, ⟨hp, by rw [hpx]; exact hn⟩, hpx⟩
    · rintro ⟨⟨i, j⟩, ⟨hp, hn⟩, rfl⟩
      refine ⟨⟨(N.gen _).mpr ⟨i, j, rfl⟩, hn⟩, ?_⟩
      change (i = 0 ∧ j = 0) ∨ (0 < k ∧ j = 0) ∨ (1 < k ∧ i = 0) at hp
      change i • N.u + j • N.v ∈ mask N k
      unfold mask
      split
      · obtain ⟨hi, hj⟩ : i = 0 ∧ j = 0 := by omega
        simp [hi, hj]
      · split
        · have hj : j = 0 := by omega
          exact ⟨i, by simp [hj]⟩
        · rcases (show j = 0 ∨ i = 0 by omega) with hj|hi
          · exact Or.inl ⟨i, by simp [hj]⟩
          · exact Or.inr ⟨j, by simp [hi]⟩
  rw [count L, count M]
  apply congrArg Set.ncard
  ext p
  change (p ∈ S ∧ ‖F L.u L.v p‖ = r) ↔ (p ∈ S ∧ ‖F M.u M.v p‖ = r)
  refine and_congr_right fun hp => ?_
  change (p.1 = 0 ∧ p.2 = 0) ∨ (0 < k ∧ p.2 = 0) ∨ (1 < k ∧ p.1 = 0) at hp
  have he : ‖F L.u L.v p‖ = ‖F M.u M.v p‖ := by
    rcases hp with ⟨hi, hj⟩ | ⟨hk, hj⟩ | ⟨hk, hi⟩
    · simp [F, hi, hj]
    · have hu : ‖L.u‖ = ‖M.u‖ := by simpa [radius] using hr 0 hk
      simp only [F, hj, zero_smul, add_zero, norm_zsmul ℝ, hu]
    · have hv : ‖L.v‖ = ‖M.v‖ := by simpa [radius] using hr 1 hk
      simp only [F, hi, zero_smul, zero_add, norm_zsmul ℝ, hv]
  rw [he]

theorem finite_layer (b : Module.Basis (Fin 2) ℝ Plane) (r : ℝ) : (layer b r).Finite := by
  apply (ZSpan.setFinite_inter b (Metric.isBounded_closedBall (x := (0 : Plane)) (r := r))).subset
  rintro x ⟨hx, hr⟩
  exact ⟨by rw [Metric.mem_closedBall, dist_zero_right, hr], hx⟩

theorem realised (L : Reduced b) (k : ℕ) :
    (layer b (radius L k) \ mask L k).Nonempty := by
  have inj := unique_zero L
  rcases k with _|_|k
  · refine ⟨L.u, ⟨(L.gen _).mpr ⟨1, 0, by simp⟩, rfl⟩, ?_⟩
    exact (norm_pos_iff.mp L.pos)
  · refine ⟨L.v, ⟨(L.gen _).mpr ⟨0, 1, by simp⟩, rfl⟩, ?_⟩
    change L.v ∉ axis L.u
    rintro ⟨i, hi⟩
    have h := (inj i (-1) (by simp [hi])).2
    omega
  · refine ⟨L.u+L.v, ⟨(L.gen _).mpr ⟨1, 1, by simp⟩, rfl⟩, ?_⟩
    change L.u + L.v ∉ axis L.u ∪ axis L.v
    rintro (⟨i, hi⟩|⟨j, hj⟩)
    · change i • L.u = L.u + L.v at hi
      have h := (inj (1-i) 1 (by rw [sub_smul, one_smul, one_smul, hi]; abel)).2
      omega
    · change j • L.v = L.u + L.v at hj
      have h := (inj 1 (1-j) (by rw [sub_smul, one_smul, one_smul, hj]; abel)).1
      omega

theorem minimal (L : Reduced b) (k : ℕ) (r : ℝ)
    (h : (layer b r \ mask L k).Nonempty) : radius L k ≤ r := by
  obtain ⟨x, ⟨hx, rfl⟩, hnot⟩ := h
  obtain ⟨i, j, rfl⟩ := (L.gen x).mp hx
  obtain ⟨hu, hv, hw⟩ := minimum_bound L i j
  rcases k with _|_|k
  · change ‖L.u‖ ≤ _
    by_cases hi : i = 0
    · apply L.ord.trans (hv _)
      intro hj
      exact hnot (by simp [hi, hj, mask])
    exact hu hi
  · change ‖L.v‖ ≤ _
    apply hv
    intro hj
    exact hnot (show i • L.u+j • L.v ∈ axis L.u from ⟨i, by simp [hj]⟩)
  · change i • L.u + j • L.v ∉ axis L.u ∪ axis L.v at hnot
    exact hw (fun hi => hnot (Or.inr ⟨j, by simp [hi]⟩))
      (fun hj => hnot (Or.inl ⟨i, by simp [hj]⟩))

theorem step (L : Reduced b) (M : Reduced c) (k : ℕ)
    (h : ∀ r, (layer b r).ncard = (layer c r).ncard)
    (prior : ∀ j < k, radius L j = radius M j) :
    radius L k ≤ radius M k := by
  let r := radius M k
  have fb := finite_layer b r
  have fc := finite_layer c r
  have hm := mask_count L M k r prior
  have hL := Set.ncard_inter_add_ncard_sdiff_eq_ncard (layer b r) (mask L k) fb
  have hM := Set.ncard_inter_add_ncard_sdiff_eq_ncard (layer c r) (mask M k) fc
  have hp : 0 < (layer c r \ mask M k).ncard := (Set.ncard_pos fc.sdiff).mpr (realised M k)
  apply minimal L k r
  apply (Set.ncard_pos fb.sdiff).mp
  have := h r
  omega

theorem unshifted (b c : Module.Basis (Fin 2) ℝ Plane)
    (h : ∀ r, (layer b r).ncard = (layer c r).ncard) :
    ∃ f : Plane ≃ₗᵢ[ℝ] Plane, f '' lattice b = lattice c := by
  obtain ⟨L⟩ := basis_exists b
  obtain ⟨M⟩ := basis_exists c
  have he : ∀ k, radius L k = radius M k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      exact le_antisymm (step L M k h ih)
        (step M L k (fun r => (h r).symm) (fun j hj => (ih j hj).symm))
  exact matching L M (he 0) (he 1) (he 2)

end Rigid

theorem OMA.solution : OMA.R_isospectral_two_point_planar_crystals_are_congruent_R1.H1 := by
  intro b c _ h
  exact Rigid.unshifted b c h
