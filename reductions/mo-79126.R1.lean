import OMAStatements.S_mo_79126

/- Credit: @bigdegenenergy
Use the Euclidean product metric, not the default max product metric.
The quantitative step is to lift the displacement, rather than the map itself.
The complementary step excludes precisely the rectangular, isometry-homotopic case. -/

namespace OMA.R_mo_79126_R1

open OMA.S_mo_79126
open scoped NNReal Topology unitInterval

/-- Quantitative displacement lifting in the identity homotopy class. -/
def H1 : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → ∀ L : ℝ≥0,
    let X := WithLp 2 (AddCircle a × AddCircle b)
    ∀ F : C(X, X), LipschitzWith L F → F.Homotopic (ContinuousMap.id X) →
      ∃ u : C(X, WithLp 2 (ℝ × ℝ)), LipschitzWith (L + 1) u ∧
        ∀ x, WithLp.toLp 2 ((↑(u x).fst : AddCircle a),
          (↑(u x).snd : AddCircle b)) = F x - x

/-- The open remainder, with the original metric and homotopy assumptions. -/
def H2 : Prop :=
  ∀ D ε : ℝ, 0 < D → 0 < ε → ∀ L : ℝ≥0, ∃ B : ℝ≥0,
    ∀ (S T : Type) [MetricSpace S] [MetricSpace T],
      BoundedSurface S D ε → BoundedSurface T D ε →
      ∀ f : C(S, T), LipschitzWith L f →
        (∃ g : C(S, T), Topology.IsEmbedding g ∧ f.Homotopic g) →
        (¬ ∃ (a b : ℝ), 0 < a ∧ 0 < b ∧
          Nonempty (S ≃ᵢ WithLp 2 (AddCircle a × AddCircle b)) ∧
          ∃ j : S ≃ᵢ T, f.Homotopic ⟨j, j.isometry.continuous⟩) →
        ∃ g : C(S, T), Topology.IsEmbedding g ∧ ∃ H : f.Homotopy g,
          ∀ p : S, eVariationOn (fun t : I => H (t, p)) Set.univ ≤ B

section

private theorem circle_projection_dist (a x y : ℝ) :
    dist (↑x : AddCircle a) (↑y : AddCircle a) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm

private theorem projection_lipschitz (a b : ℝ) :
    LipschitzWith 1 (fun v : WithLp 2 (ℝ × ℝ) =>
      WithLp.toLp 2 ((↑v.fst : AddCircle a), (↑v.snd : AddCircle b))) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2]
  exact Real.sqrt_le_sqrt (add_le_add
    (pow_le_pow_left₀ dist_nonneg (circle_projection_dist a _ _) 2)
    (pow_le_pow_left₀ dist_nonneg (circle_projection_dist b _ _) 2))

private theorem interval_variation {Y : Type} [MetricSpace Y] {K : ℝ≥0} {w : ℝ → Y}
    (hw : LipschitzWith K w) : eVariationOn (fun t : I => w t) Set.univ ≤ K := by
  have hv := hw.lipschitzOnWith.comp_eVariationOn_le
    (g := id) (s := Set.Icc (0 : ℝ) 1) (t := Set.univ) (Set.mapsTo_univ _ _)
  simp only [Function.comp_id, eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at hv
  exact (eVariationOn.comp_le_of_monotoneOn w (fun t : I => (t : ℝ))
    (fun _ _ _ _ h => h) (fun t _ => t.property)).trans hv

theorem main : H1 → H2 → type_of% @OMA.S_mo_79126.main := by
  classical
  intro lift remaining D ε hD hε L
  obtain ⟨B, hB⟩ := remaining D ε hD hε L
  let K : ℝ≥0 := (L + 1) * D.toNNReal
  refine ⟨max K B, ?_⟩
  intro S T _ _ hS hT f hf hg
  by_cases hex : ∃ (a b : ℝ), 0 < a ∧ 0 < b ∧
      Nonempty (S ≃ᵢ WithLp 2 (AddCircle a × AddCircle b)) ∧
      ∃ j : S ≃ᵢ T, f.Homotopic ⟨j, j.isometry.continuous⟩
  · obtain ⟨a, b, ha, hb, ⟨e⟩, j, hj⟩ := hex
    let X := WithLp 2 (AddCircle a × AddCircle b)
    let V := WithLp 2 (ℝ × ℝ)
    let k : X ≃ᵢ T := e.symm.trans j
    let q : V → X := fun v => WithLp.toLp 2 ((↑v.fst : AddCircle a), (↑v.snd : AddCircle b))
    have hq : LipschitzWith 1 q := projection_lipschitz a b
    let A : C(X, S) := ⟨e.symm, e.symm.isometry.continuous⟩
    let J : C(S, T) := ⟨j, j.isometry.continuous⟩
    let Q : C(T, X) := ⟨k.symm, k.symm.isometry.continuous⟩
    let F : C(X, X) := Q.comp (f.comp A)
    have hF : LipschitzWith L F := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (k.symm (f (e.symm x))) (k.symm (f (e.symm y))) ≤ _
      rw [k.symm.isometry.dist_eq, ← e.symm.isometry.dist_eq x y]
      exact hf.dist_le_mul _ _
    have hFid : F.Homotopic (ContinuousMap.id X) := by
      have hj' : f.Homotopic J := hj
      have hh := (ContinuousMap.Homotopic.refl Q).comp
        (hj'.comp (ContinuousMap.Homotopic.refl A))
      have hid : Q.comp (J.comp A) = ContinuousMap.id X := by
        apply ContinuousMap.ext
        intro x
        exact k.symm_apply_apply x
      rw [hid] at hh
      exact hh
    obtain ⟨u, hu, hqu⟩ := lift a b ha hb L F hF hFid
    let c := u 0
    let g : C(S, T) := ⟨fun p => k (e p + q c),
      k.isometry.continuous.comp (e.isometry.continuous.add continuous_const)⟩
    have hg' : Isometry g := by
      apply Isometry.of_dist_eq
      intro x y
      change dist (k (e x + q c)) (k (e y + q c)) = _
      rw [k.isometry.dist_eq, dist_add_right, e.isometry.dist_eq]
    let w : ℝ × S → T := fun z => k (e z.2 + q (c + (1 - z.1) • (u (e z.2) - c)))
    have hw : Continuous w := by
      exact k.isometry.continuous.comp ((e.isometry.continuous.comp continuous_snd).add
        (hq.continuous.comp (continuous_const.add ((continuous_const.sub continuous_fst).smul
          ((u.continuous.comp (e.isometry.continuous.comp continuous_snd)).sub continuous_const)))))
    let H : f.Homotopy g :=
      { toContinuousMap := ⟨fun z => w ((z.1 : ℝ), z.2), hw.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩
        map_zero_left := by
          intro p
          change k (e p + q (c + (1 - (0 : ℝ)) • (u (e p) - c))) = f p
          rw [sub_zero, one_smul, add_comm c, sub_add_cancel]
          have h := hqu (e p)
          change q (u (e p)) = F (e p) - e p at h
          rw [h, add_comm, sub_add_cancel]
          change k (k.symm (f (e.symm (e p)))) = f p
          simp
        map_one_left := by
          intro p
          change k (e p + q (c + (1 - (1 : ℝ)) • (u (e p) - c))) = k (e p + q c)
          rw [sub_self, zero_smul, add_zero] }
    refine ⟨g, hg'.isEmbedding, H, fun p => ?_⟩
    have hsize : ‖u (e p) - c‖ ≤ (K : ℝ) := by
      haveI := hS.1.1
      have hd : dist (e p) (0 : X) ≤ D := by
        rw [← e.apply_symm_apply (0 : X), e.isometry.dist_eq]
        exact (Metric.dist_le_diam_of_mem (isCompact_univ : IsCompact (Set.univ : Set S)).isBounded
          (Set.mem_univ _) (Set.mem_univ _)).trans hS.2.1
      rw [← dist_eq_norm]
      exact (hu.dist_le_mul _ _).trans (by
        simpa [K, Real.toNNReal_of_nonneg hD.le] using
          mul_le_mul_of_nonneg_left hd (show 0 ≤ ((L + 1 : ℝ≥0) : ℝ) from NNReal.zero_le_coe))
    have htrack : LipschitzWith K (fun t : ℝ => w (t, p)) := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      change dist (k (e p + q (c + (1 - s) • (u (e p) - c))))
        (k (e p + q (c + (1 - t) • (u (e p) - c)))) ≤ _
      rw [k.isometry.dist_eq, dist_add_left]
      apply (hq.dist_le_mul _ _).trans
      rw [NNReal.coe_one, one_mul, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul,
        show 1 - s - (1 - t) = t - s by ring, Real.norm_eq_abs, abs_sub_comm t s, ← Real.dist_eq]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hsize (dist_nonneg : 0 ≤ dist s t)
    exact (interval_variation htrack).trans (by exact_mod_cast le_max_left K B)
  · obtain ⟨g, hge, H, hH⟩ := hB S T hS hT f hf hg hex
    exact ⟨g, hge, H, fun p => (hH p).trans (by exact_mod_cast le_max_right K B)⟩

end

end OMA.R_mo_79126_R1
