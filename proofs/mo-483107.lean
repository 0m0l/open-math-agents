/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @chalu72 (upstream commit 207b58704db2022abd04bbb659111097aa31023f).
Proof from @apullin (PR #186015, commit 3d60d8cc6d4ac42015dbb6beda60bfb55f771421).
Source: https://github.com/apullin/open-math-agents/blob/3d60d8cc6d4ac42015dbb6beda60bfb55f771421/proofs/mo-483107.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_mo_483107

/-!
An everywhere differentiable eikonal strict contraction.

The gradient game and perturbation method are adapted from R. Deville and
E. Matheron, Infinite games, Banach space geometry and the Eikonal equation,
Proc. Lond. Math. Soc. 95 (2007), 49–68, doi:10.1112/plms/pdm005.
Perturbations successively preserve the derivatives on a growing family of
closed null sets. For the target, these sets exhaust the rational coordinate
hyperplanes, which meet the interior of every nonconstant segment.
-/

noncomputable section

open Set Filter Topology Metric

open scoped RealInnerProductSpace

namespace EikonalCraft

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private structure Core (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  s : Set E
  closed : IsClosed s
  convex : Convex ℝ s
  bound : s ⊆ closedBall 0 2

private def Core.full : Core E := ⟨_, isClosed_closedBall, convex_closedBall _ _, Subset.rfl⟩

private def Core.empty : Core E := ⟨∅, isClosed_empty, convex_empty, empty_subset _⟩

private theorem Core.compact (C : Core E) : IsCompact C.s :=
  (isCompact_closedBall _ _).of_isClosed_subset C.closed C.bound

private def Core.above (K : Core E) := {C : Core E // K.s ⊆ C.s}

private def Core.narrow (C C' : Core E) (ε : ℝ) :=
  ∀ x ∈ C.s \ C'.s, ∀ y ∈ C.s \ C'.s, dist x y < ε

private def Core.room (C C' : Core E) (r : ℝ) :=
  ∃ x ∈ C.s, ∀ y ∈ C'.s, r ≤ dist x y

omit [FiniteDimensional ℝ E] in
private lemma norm_bound (C : Core E) {x : E} (hx : x ∈ C.s) : ‖x‖ ≤ 2 := by
  simpa [mem_closedBall, dist_zero_right] using C.bound hx

-- Adding a small positive quadratic to a separating functional gives
-- narrow caps of uniformly positive depth as long as C still contains x.
private theorem cap_exists (K : Core E) {x : E} (hx : x ∉ K.s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ C : Core E, K.s ⊆ C.s → x ∈ C.s →
      ∃ D : Core E, K.s ⊆ D.s ∧ D.s ⊆ C.s ∧ C.narrow D ε ∧ C.room D r := by
  obtain ⟨L, b, hbK, hbx⟩ := geometric_hahn_banach_closed_point K.convex K.closed hx
  let g := L x - b
  have hg : 0 < g := sub_pos.mpr hbx
  let c := g / 16
  have hc : 0 < c := by dsimp [c]; positivity
  let t := min (g / 4) (c * (ε / 4)^2)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  let r := t / (‖L‖ + 4 * c + 1)
  have hr : 0 < r := by positivity
  refine ⟨r, hr, fun C hKC hxC => ?_⟩
  let F (y : E) := L y + c * ‖y‖ ^ 2
  have hF : Continuous F := by dsimp [F]; fun_prop
  obtain ⟨z, hzC, hz⟩ := C.compact.exists_isMaxOn ⟨x, hxC⟩ hF.continuousOn
  let A : E →L[ℝ] ℝ := L + (2 * c) • (innerSL ℝ z)
  have hFsub (y : E) : F y = F z + A (y - z) + c * ‖y - z‖^2 := by
    have hnorm : ‖y‖^2 = ‖z‖^2 + 2 * ⟪z, y - z⟫ + ‖y - z‖^2 := by
      conv_lhs => rw [show y = z + (y - z) by abel]
      rw [norm_add_sq_real]
    have hA : A (y - z) = L y - L z + (2 * c) * ⟪z, y - z⟫ := by
      simp only [A, add_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul]
      rw [L.map_sub]
    dsimp only [F]
    rw [hA]
    nth_rw 1 [hnorm]
    ring
  have hb (y : E) (hy : y ∈ K.s) : F y ≤ F z - t := by
    have hL := hbK y hy
    have hyb := norm_bound K hy
    have hs : ‖y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg y]
    have hs' := mul_le_mul_of_nonneg_left hs hc.le
    have ht' : t ≤ g / 4 := min_le_left _ _
    have hxz : L x ≤ F z := (le_add_of_nonneg_right (by positivity : 0 ≤ c * ‖x‖^2)).trans (hz hxC)
    change L y + c * ‖y‖ ^ 2 ≤ F z - t
    dsimp [c] at hs' ⊢
    dsimp [g] at ht' hs'
    linarith
  let D : Core E :=
    ⟨C.s ∩ {y | A y ≤ A z - t},
      C.closed.inter (isClosed_le A.continuous continuous_const),
      C.convex.inter (convex_halfSpace_le A.toLinearMap.isLinear _),
      fun _ h => C.bound h.1⟩
  refine ⟨D, fun y hy => ⟨hKC hy, ?_⟩, inter_subset_left, ?_, ?_⟩
  · have hh := hb y hy
    rw [hFsub y, map_sub] at hh
    have : 0 ≤ c * ‖y - z‖^2 := by positivity
    change A y ≤ A z - t
    linarith
  · have near (y : E) (hy : y ∈ C.s \ D.s) : dist y z ≤ ε / 4 := by
      have h1 : F y ≤ F z := hz hy.1
      rw [hFsub y, map_sub] at h1
      have h2 : A z - t < A y := lt_of_not_ge (fun h => hy.2 ⟨hy.1, h⟩)
      have h3 : c * ‖y - z‖ ^ 2 ≤ c * (ε / 4)^2 :=
        (by linarith : c * ‖y - z‖ ^ 2 ≤ t).trans (min_le_right _ _)
      rw [dist_eq_norm]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (le_of_mul_le_mul_left h3 hc)
    intro u hu v hv
    have h1 := near u hu
    have h2 := near v hv
    have h3 := dist_triangle_right u v z
    linarith
  · refine ⟨z, hzC, fun y hy => ?_⟩
    have h1 : t ≤ A (z - y) := by
      have h : A y ≤ A z - t := hy.2
      rw [map_sub]
      linarith
    have h2 : t ≤ ‖A‖ * ‖z - y‖ := h1.trans ((le_abs_self _).trans (A.le_opNorm _))
    have hA : ‖A‖ ≤ ‖L‖ + 4 * c + 1 := by
      have h3 : ‖innerSL ℝ z‖ ≤ 2 := by
        rw [show ‖innerSL ℝ z‖ = ‖z‖ from (InnerProductSpace.toDual ℝ E).norm_map z]
        exact norm_bound C hzC
      have h4 := norm_add_le L ((2 * c) • innerSL ℝ z)
      rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * c)] at h4
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * c)
      dsimp [A]
      linarith
    rw [dist_eq_norm]
    exact (div_le_iff₀ (by positivity)).2 (by
      calc
        t ≤ ‖A‖ * ‖z - y‖ := h2
        _ ≤ ‖z - y‖ * (‖L‖ + 4 * c + 1) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hA (norm_nonneg _))

private def mesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

private theorem mesh_antitone : Antitone mesh := by
  intro a b hab
  have h : (a : ℝ) ≤ b := by exact_mod_cast hab
  unfold mesh
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem mesh_zero : Tendsto mesh atTop (𝓝 0) := by
  unfold mesh
  simpa only [Function.comp_def, one_div] using
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop) :
      Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0))

-- Cut at the largest available scale in the mesh. Compactness then shows
-- that repeated cuts eventually remove each point outside K.
omit [FiniteDimensional ℝ E] in
private theorem nextCore (K : Core E) (ε : ℝ) (C : K.above) :
    ∃ D : K.above, D.val.s ⊆ C.val.s ∧ C.val.narrow D.val ε ∧
      ∀ j, (∃ D' : K.above, D'.val.s ⊆ C.val.s ∧ C.val.narrow D'.val ε ∧
        C.val.room D'.val (mesh j)) → C.val.room D.val (mesh j) := by
  classical
  let P j := ∃ D : K.above, D.val.s ⊆ C.val.s ∧ C.val.narrow D.val ε ∧ C.val.room D.val (mesh j)
  by_cases h : ∃ j, P j
  · obtain ⟨D, hDC, hDn, hDr⟩ := Nat.find_spec h
    refine ⟨D, hDC, hDn, fun j hj => ?_⟩
    obtain ⟨x, hx, hx'⟩ := hDr
    exact ⟨x, hx, fun y hy => (mesh_antitone (Nat.find_min' h hj)).trans (hx' y hy)⟩
  · exact ⟨C, Subset.rfl, fun x hx => (hx.2 hx.1).elim, fun j hj => (h ⟨j, hj⟩).elim⟩

private def coreSeq (K : Core E) (ε : ℝ) (L : K.above) : ℕ → K.above
  | 0 => L
  | n+1 => (nextCore K ε (coreSeq K ε L n)).choose

omit [FiniteDimensional ℝ E] in
private theorem coreSeq_spec (K : Core E) (ε : ℝ) (L : K.above) (n : ℕ) :
    let C := (coreSeq K ε L n).val
    let D := (coreSeq K ε L (n+1)).val
    D.s ⊆ C.s ∧ C.narrow D ε ∧ ∀ j, (∃ D' : K.above,
      D'.val.s ⊆ C.s ∧ C.narrow D'.val ε ∧ C.room D'.val (mesh j)) → C.room D (mesh j) :=
  (nextCore K ε (coreSeq K ε L n)).choose_spec

omit [FiniteDimensional ℝ E] in
private theorem coreSeq_antitone (K : Core E) (ε : ℝ) (L : K.above) :
    Antitone (fun n => (coreSeq K ε L n).val.s) :=
  antitone_nat_of_succ_le fun n => (coreSeq_spec K ε L n).1

private theorem coreSeq_exhaust (K : Core E) {ε : ℝ} (hε : 0 < ε) (L : K.above)
    {x : E} (hx : x ∉ K.s) : ∃ n, x ∉ (coreSeq K ε L (n+1)).val.s := by
  by_contra! hf
  have hAll (n : ℕ) : x ∈ (coreSeq K ε L n).val.s :=
    coreSeq_antitone K ε L (Nat.le_succ n) (hf n)
  obtain ⟨r, hr, hc⟩ := cap_exists K hx hε
  obtain ⟨k, hk⟩ := ((tendsto_order.1 mesh_zero).2 r hr).exists
  have hnear (n : ℕ) := (coreSeq_spec K ε L n).2.2 k (by
    obtain ⟨D, hKD, hDC, hDn, z, hz, hz'⟩ :=
      hc (coreSeq K ε L n).val (coreSeq K ε L n).property (hAll n)
    exact ⟨⟨D, hKD⟩, hDC, hDn, z, hz, fun y hy => hk.le.trans (hz' y hy)⟩)
  choose w hw hwsep using hnear
  obtain ⟨a, ha, kf, hkf, hlim⟩ :=
    (isCompact_closedBall (0 : E) 2).tendsto_subseq
      (fun n => (coreSeq K ε L n).val.bound (hw n))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (mesh k) (mesh_pos k)
  exact (not_lt_of_ge (hwsep (kf N) (w (kf (N+1)))
    (coreSeq_antitone K ε L (hkf (Nat.lt_succ_self N)) (hw (kf (N+1))))))
    (hN N le_rfl (N+1) (Nat.le_succ N))


private structure Region (x : E) where
  out : Core E
  inn : Core E
  sub : inn.s ⊆ out.s
  mem_out : x ∈ out.s
  not_mem_in : x ∉ inn.s

private def Region.rank {x : E} (R : Region x) {ε : ℝ} (hε : 0 < ε) : ℕ := by
  classical
  exact Nat.find (coreSeq_exhaust R.inn hε ⟨R.out, R.sub⟩ R.not_mem_in)

private theorem Region.rank_spec {x : E} (R : Region x) {ε : ℝ} (hε : 0 < ε) :
    x ∉ (coreSeq R.inn ε ⟨R.out, R.sub⟩ (R.rank hε + 1)).val.s := by
  classical
  exact Nat.find_spec (coreSeq_exhaust R.inn hε ⟨R.out, R.sub⟩ R.not_mem_in)

private def Region.refine {x : E} (R : Region x) {ε : ℝ} (hε : 0 < ε) : Region x := by
  classical
  let L : R.inn.above := ⟨R.out, R.sub⟩
  let i := R.rank hε
  let C := (coreSeq R.inn ε L i).val
  let D := (coreSeq R.inn ε L (i+1)).val
  refine ⟨C, D, (coreSeq_spec R.inn ε L i).1, ?_, R.rank_spec hε⟩
  by_cases h : i = 0
  · simpa [C, h, coreSeq, L] using R.mem_out
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h
    change x ∈ (coreSeq R.inn ε L i).val.s
    rw [hj]
    by_contra hn
    have := Nat.find_min' (coreSeq_exhaust R.inn hε L R.not_mem_in) hn
    change i ≤ j at this
    omega

private theorem Region.narrow_refine {x : E} (R : Region x) {ε : ℝ} (hε : 0 < ε) :
    (R.refine hε).out.narrow (R.refine hε).inn ε :=
  (coreSeq_spec R.inn ε ⟨R.out, R.sub⟩ (R.rank hε)).2.1

private theorem Region.inn_subset_refine {x : E} (R : Region x) {ε : ℝ} (hε : 0 < ε) :
    R.inn.s ⊆ (R.refine hε).inn.s :=
  (coreSeq R.inn ε ⟨R.out, R.sub⟩ (R.rank hε+1)).property

private abbrev GameBall (E : Type*) [NormedAddCommGroup E] := closedBall (0 : E) 2

private def region (x : GameBall E) : ℕ → Region x.val
  | 0 => ⟨Core.full, Core.empty, empty_subset _, x.property, notMem_empty _⟩
  | n+1 => (region x n).refine (mesh_pos n)

private theorem region_in_mono (x : GameBall E) : Monotone fun n => (region x n).inn.s :=
  monotone_nat_of_le_succ fun n => (region x n).inn_subset_refine (mesh_pos n)

private theorem region_narrow (x : GameBall E) (n : ℕ) :
    (region x (n+1)).out.narrow (region x (n+1)).inn (mesh n) :=
  (region x n).narrow_refine (mesh_pos n)

private theorem separate (n : ℕ) (x : GameBall E) :
    ∃ L : E →L[ℝ] ℝ, ∀ y, L y = L x.val → y ∉ (region x n).inn.s := by
  obtain ⟨L, u, h1, h2⟩ := geometric_hahn_banach_closed_point (region x n).inn.convex
    (region x n).inn.closed (region x n).not_mem_in
  exact ⟨L, fun y hy hym => (not_lt_of_ge (h2.le.trans_eq hy.symm)) (h1 y hym)⟩

private def moderator (n : ℕ) (x : GameBall E) : E →L[ℝ] ℝ := (separate n x).choose

private theorem moderator_protects {n k : ℕ} (hk : k ≤ n) (x y : GameBall E)
    (h : moderator n x y.val = moderator n x x.val) :
    y.val ∉ (region x k).inn.s :=
  fun hy => (separate n x).choose_spec _ h (region_in_mono x hk hy)

-- A decreasing sequence of natural numbers is eventually constant.
private lemma stabilize {f : ℕ → ℕ} {N : ℕ} (h : ∀ i ≥ N, f (i+1) ≤ f i) :
    ∃ M, N ≤ M ∧ ∀ i ≥ M, f i = f M := by
  classical
  let P j := ∃ i ≥ N, f i = j
  have hP : ∃ j, P j := ⟨f N, N, le_rfl, rfl⟩
  obtain ⟨M, hM, hfM⟩ := Nat.find_spec hP
  refine ⟨M, hM, fun i hi => le_antisymm ?_ ?_⟩
  · have hMono : Antitone (fun j : ℕ => f (M+j)) :=
      antitone_nat_of_succ_le fun j => by simpa [Nat.add_assoc] using h (M+j) (by omega)
    simpa [Nat.add_sub_of_le hi] using hMono (show 0 ≤ i-M by omega)
  · rw [hfM]
    exact Nat.find_min' hP ⟨i, hM.trans hi, rfl⟩

omit [FiniteDimensional ℝ E] in
private theorem coreSeq_congr {K K' L L' : Core E} (eK : K = K') (eL : L = L')
    {h : K.s ⊆ L.s} {h' : K'.s ⊆ L'.s} (r : ℝ) (n : ℕ) :
    (coreSeq K r ⟨L, h⟩ n).val = (coreSeq K' r ⟨L', h'⟩ n).val := by
  subst_vars
  rfl

private theorem moderated_states (a : ℕ → GameBall E)
    (ha : ∀ n, moderator n (a n) (a (n+1)).val = moderator n (a n) (a n).val) :
    ∀ k, ∃ M, ∀ i ≥ M, (region (a i) k).out = (region (a M) k).out ∧
      (region (a i) k).inn = (region (a M) k).inn := by
  classical
  intro k
  induction k with
  | zero => exact ⟨0, fun _ _ => ⟨rfl, rfl⟩⟩
  | succ k ih =>
    obtain ⟨N, hN⟩ := ih
    let rank (i : ℕ) := (region (a i) k).rank (mesh_pos k)
    have hcore (i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) (p : ℕ) :
        (coreSeq (region (a i) k).inn (mesh k)
          ⟨(region (a i) k).out, (region (a i) k).sub⟩ p).val =
        (coreSeq (region (a j) k).inn (mesh k)
          ⟨(region (a j) k).out, (region (a j) k).sub⟩ p).val := by
      exact coreSeq_congr ((hN i hi).2.trans (hN j hj).2.symm)
        ((hN i hi).1.trans (hN j hj).1.symm) _ _
    have hstep (i : ℕ) (hi : max N (k+1) ≤ i) : rank (i+1) ≤ rank i := by
      have hnot := moderator_protects (le_of_max_le_right hi) (a i) (a (i+1)) (ha i)
      have heq := hcore (i+1) i (by omega) (by omega) (rank i + 1)
      exact Nat.find_min' (coreSeq_exhaust (region (a (i+1)) k).inn (mesh_pos k)
        ⟨(region (a (i+1)) k).out, (region (a (i+1)) k).sub⟩
        (region (a (i+1)) k).not_mem_in) (by
          rw [heq]
          exact hnot)
    obtain ⟨M, hM, hconst⟩ := stabilize hstep
    refine ⟨M, fun i hi => ?_⟩
    have h := hconst i hi
    constructor
    · change (coreSeq (region (a i) k).inn (mesh k) _ (rank i)).val =
        (coreSeq (region (a M) k).inn (mesh k) _ (rank M)).val
      rw [h]
      exact hcore i M (by omega) (by omega) _
    · change (coreSeq (region (a i) k).inn (mesh k) _ (rank i+1)).val =
        (coreSeq (region (a M) k).inn (mesh k) _ (rank M+1)).val
      rw [h]
      exact hcore i M (by omega) (by omega) _

theorem gradient_game :
    ∃ M : ℕ → GameBall E → (E →L[ℝ] ℝ), ∀ a : ℕ → GameBall E,
      (∀ n, M n (a n) (a (n+1)).val = M n (a n) (a n).val) →
      CauchySeq (fun n => (a n).val) := by
  refine ⟨moderator, fun a ha => Metric.cauchySeq_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨k, hk⟩ := ((tendsto_order.1 mesh_zero).2 ε hε).exists
  obtain ⟨N, hN⟩ := moderated_states a ha (k+1)
  refine ⟨N, fun i hi j hj => ?_⟩
  have hmem (i : ℕ) (hi : N ≤ i) :
      (a i).val ∈ (region (a N) (k+1)).out.s \ (region (a N) (k+1)).inn.s := by
    rw [← (hN i hi).1, ← (hN i hi).2]
    exact ⟨(region (a i) (k+1)).mem_out, (region (a i) (k+1)).not_mem_in⟩
  exact (region_narrow (a N) k _ (hmem i hi) _ (hmem j hj)).trans hk

end EikonalCraft


noncomputable section
open Set Filter Topology Metric Asymptotics

namespace EikonalCraft

private theorem telescope {X : Type*} [MetricSpace X] {u : ℕ → X} {a : ℕ → ℝ}
    (h : ∀ n, dist (u (n+1)) (u n) ≤ a n - a (n+1)) :
    ∀ n m, n ≤ m → dist (u m) (u n) ≤ a n - a m := by
  intro n m hnm
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have hh := dist_triangle (u (m+1)) (u m) (u n)
    linarith [h m]

private theorem telescope_limit {X : Type*} [MetricSpace X] [CompleteSpace X]
    {u : ℕ → X} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ n, dist (u (n+1)) (u n) ≤ a n - a (n+1)) :
    ∃ x, Tendsto u atTop (𝓝 x) ∧ ∀ n, dist x (u n) ≤ a n := by
  have hanti : Antitone a :=
    antitone_nat_of_succ_le fun n => by linarith [h n, dist_nonneg (x := u (n+1)) (y := u n)]
  have hpos (n : ℕ) : 0 ≤ a n := le_of_tendsto ha (eventually_atTop.mpr
    ⟨n, fun i hi => hanti hi⟩)
  have hC : CauchySeq u := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n, hn⟩ := ((tendsto_order.1 ha).2 ε hε).exists
    exact ⟨n, fun m hm => lt_of_le_of_lt (by linarith [telescope h n m hm, hpos m]) hn⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hC
  refine ⟨x, hx, fun n => ?_⟩
  apply le_of_tendsto ((continuous_id.dist continuous_const).tendsto x |>.comp hx)
  exact (eventually_ge_atTop n).mono fun m hm => by
    change dist (u m) (u n) ≤ a n
    linarith [telescope h n m hm, hpos m]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem affine_err {f : E → ℝ} {x y : E} (hf : Differentiable ℝ f)
    {r ε : ℝ} (hxy : dist y x ≤ r)
    (h : ∀ z, dist z x ≤ r → ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ ε) :
    ‖f y - f x - (fderiv ℝ f x) (y - x)‖ ≤ ε * ‖y - x‖ := by
  let A := fderiv ℝ f x
  let g : E → ℝ := fun z => f z - A z
  have hg : Differentiable ℝ g := hf.sub A.differentiable
  have hD : ∀ z, fderiv ℝ g z = fderiv ℝ f z - A := fun z =>
    ((hf z).hasFDerivAt.sub A.hasFDerivAt).fderiv
  have hxx : x ∈ closedBall x r := by simpa using dist_nonneg.trans hxy
  have H := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hg z) (fun z hz => by rw [hD]; exact h z hz) hxx hxy
  rw [show f y - f x - A (y - x) = g y - g x by dsimp [g]; rw [map_sub]; ring]
  exact H

-- Bracket the distance by two successive radii. Use the Taylor
-- estimate at the larger radius and bound the value tail at the smaller one.
private theorem limit_is_derivative
    (u : ℕ → E → ℝ) (f : E → ℝ) (D : E → E →L[ℝ] ℝ) (r q b : ℕ → ℝ)
    (hrP : ∀ n, 0 < r n) (hrAnti : Antitone r) (hr : Tendsto r atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, Differentiable ℝ (u n))
    (hf : ∀ n x, ‖f x - u n x‖ ≤ 2 * q n * r n)
    (hD : ∀ x, Tendsto (fun n => fderiv ℝ (u n) x) atTop (𝓝 (D x)))
    (hOsc : ∀ n x y, dist y x ≤ r n →
      ‖fderiv ℝ (u n) y - fderiv ℝ (u n) x‖ ≤ q n)
    (hStep : ∀ n x y, ‖(u (n+1) y - u n y) - (u (n+1) x - u n x)‖ ≤ b n * ‖y - x‖) :
    ∀ x, HasFDerivAt f (D x) x := by
  classical
  intro x
  rw [hasFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  have hqsmall := (tendsto_order.1 hq).2 _ (by linarith : 0 < ε / 8)
  have hbsmall := (tendsto_order.1 hb).2 _ (by linarith : 0 < ε / 8)
  have hDsmall := (Metric.tendsto_nhds.1 (hD x)) _ (by linarith : 0 < ε / 8)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hqsmall.and (hbsmall.and hDsmall))
  filter_upwards [ball_mem_nhds x (hrP N)] with y hy
  by_cases he : y = x
  · simp [he]
  have hpos : 0 < dist y x := dist_pos.mpr he
  have hex : ∃ k, r k < dist y x := ((tendsto_order.1 hr).2 _ hpos).exists
  let k := Nat.find hex
  have hk : r k < dist y x := Nat.find_spec hex
  have hNk : N < k := by
    by_contra! hh
    exact (not_lt_of_ge (hy.le.trans (hrAnti hh))) hk
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hnN : N ≤ n := by omega
  have hnr : dist y x ≤ r n := by
    by_contra! hn'
    have h := Nat.find_min' hex hn'
    change k ≤ n at h
    omega
  have hn'r : r (n+1) ≤ ‖y - x‖ := by
    rw [dist_eq_norm, hn] at hk
    exact hk.le
  have hdif := affine_err (hu n) hnr (hOsc n x)
  have hjump := hStep n x y
  have hfy := hf (n+1) y
  have hfx := hf (n+1) x
  have hgrad := (fderiv ℝ (u n) x - D x).le_opNorm (y-x)
  have hgrad' : ‖(fderiv ℝ (u n) x - D x) (y - x)‖ ≤ ε / 8 * ‖y - x‖ :=
    hgrad.trans (mul_le_mul_of_nonneg_right (by
      rw [← dist_eq_norm]
      exact (hN n hnN).2.2.le) (norm_nonneg _))
  have htail (z : E) : ‖f z - u (n+1) z‖ ≤ ε / 4 * ‖y - x‖ :=
    (hf (n+1) z).trans <| by
      apply mul_le_mul (by linarith [(hN (n+1) (by omega)).1]) hn'r
        (hrP (n+1)).le (by positivity)
  have hrepr :
      f y - f x - (D x) (y-x) =
      ((f y - u (n+1) y) - (f x - u (n+1) x)) +
      ((u (n+1) y - u n y) - (u (n+1) x - u n x)) +
      (u n y - u n x - (fderiv ℝ (u n) x) (y - x)) +
      (fderiv ℝ (u n) x - D x) (y-x) := by
    rw [sub_apply]
    ring
  rw [hrepr]
  have hh := norm_add_le
    (((f y - u (n+1) y) - (f x - u (n+1) x)) +
      ((u (n+1) y - u n y) - (u (n+1) x - u n x)) +
      (u n y - u n x - (fderiv ℝ (u n) x) (y - x)))
    ((fderiv ℝ (u n) x - D x) (y-x))
  have hh1 := norm_add_le
    (((f y - u (n+1) y) - (f x - u (n+1) x)) +
      ((u (n+1) y - u n y) - (u (n+1) x - u n x)))
    (u n y - u n x - (fderiv ℝ (u n) x) (y - x))
  have hh2 := norm_add_le
    ((f y - u (n+1) y) - (f x - u (n+1) x))
    ((u (n+1) y - u n y) - (u (n+1) x - u n x))
  have hh3 := norm_sub_le (f y - u (n+1) y) (f x - u (n+1) x)
  linarith [htail y, htail x, hgrad',
    hjump.trans (mul_le_mul_of_nonneg_right (hN n hnN).2.1.le (norm_nonneg _)),
    hdif.trans (mul_le_mul_of_nonneg_right (hN n hnN).1.le (norm_nonneg _)),
    mul_nonneg hε.le (norm_nonneg (y-x))]

end EikonalCraft


noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace Gradient Manifold

namespace EikonalCraft

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem unit_in_ker (L : E →L[ℝ] ℝ) (hd : 2 ≤ Module.finrank ℝ E) :
    ∃ v : E, ‖v‖ = 1 ∧ L v = 0 := by
  have hv : ∃ v : E, v ≠ 0 ∧ L v = 0 := by
    by_cases hL : L = 0
    · obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank ℝ E by omega)
      exact ⟨v, hv, by simp [hL]⟩
    · have hL' : L.toLinearMap ≠ 0 := by
        intro he
        apply hL
        ext x
        exact congrArg (fun f : E →ₗ[ℝ] ℝ => f x) he
      have h := Module.Dual.finrank_ker_add_one_of_ne_zero hL'
      obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
        (show 0 < Module.finrank ℝ (LinearMap.ker L.toLinearMap) by omega)
      exact ⟨v.val, fun he => hv (Subtype.ext he), v.property⟩
  obtain ⟨v, hv, hvL⟩ := hv
  have hp := norm_pos_iff.mpr hv
  exact ⟨‖v‖⁻¹ • v, by rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne'],
    by simp [hvL]⟩

private def Flat {Y : Type*} (g : E → Y) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, g y = g x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem flat_iff {Y : Type*} (g : E → Y) (x : E) :
    Flat g x ↔ x ∈ ⋃ a, interior (g ⁻¹' {a}) := by
  simp only [Flat, mem_iUnion, mem_interior_iff_mem_nhds]
  constructor
  · exact fun h => ⟨g x, h⟩
  · rintro ⟨a, ha⟩
    have h : x ∈ g ⁻¹' {a} := mem_of_mem_nhds ha
    change g x = a at h
    rwa [h]

-- Choose a shift for the quantization grid so every threshold level is null.
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem quantize {μ : Measure E} [SFinite μ] {g : E → ℝ}
    (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : E → ℝ, (∀ x, g x = 0 → a x = 0) ∧ (∀ x, ‖a x - g x‖ ≤ δ) ∧ ∀ᵐ x ∂μ, Flat a x := by
  classical
  let At : Set ℝ := {t | 0 < μ {x | g x = t}}
  have hAt : At.Countable := Measure.countable_meas_level_set_pos hg.measurable
  let Bad : Set ℝ := ⋃ k : ℤ, (fun t : ℝ => (k : ℝ) - t / δ) '' At
  have hBad : Bad.Countable := countable_iUnion fun _ => hAt.image _
  have hbl : ∃ a : ℝ, a ∈ Ioo 0 1 ∧ a ∉ Bad := by
    by_contra! h
    have hnull : volume (Ioo (0 : ℝ) 1) = 0 := measure_mono_null h (hBad.measure_zero volume)
    norm_num [Real.volume_Ioo] at hnull
  obtain ⟨α, hα, hα'⟩ := hbl
  let z (x : E) := g x / δ + α
  let q (x : E) := δ * (⌊z x⌋ : ℝ)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro x hx
    have hh : ⌊α⌋ = 0 := Int.floor_eq_iff.mpr (by simpa using ⟨hα.1.le, hα.2⟩)
    simp [q, z, hx, hh]
  · intro x
    have hl := Int.floor_le (z x)
    have hu := Int.lt_floor_add_one (z x)
    have hgz : g x = δ * (z x - α) := by dsimp [z]; field_simp; ring
    rw [Real.norm_eq_abs, abs_le, hgz]
    change -δ ≤ δ * (⌊z x⌋ : ℝ) - δ * (z x - α) ∧
      δ * (⌊z x⌋ : ℝ) - δ * (z x - α) ≤ δ
    constructor
    · nlinarith [mul_lt_mul_of_pos_left hu hδ, mul_pos hδ hα.1]
    · nlinarith [mul_le_mul_of_nonneg_left hl hδ.le, mul_lt_mul_of_pos_left hα.2 hδ]
  · have hevery : ∀ᵐ x ∂μ, ∀ k : ℤ, z x ≠ k := by
      rw [ae_all_iff]
      intro k
      have ha : δ * ((k : ℝ) - α) ∉ At := by
        intro ha
        apply hα'
        apply mem_iUnion.mpr
        refine ⟨k, _, ha, ?_⟩
        field_simp
        ring
      apply ae_iff.mpr
      push Not
      apply measure_mono_null _ (nonpos_iff_eq_zero.mp (not_lt.mp ha))
      intro x hx
      change z x = k at hx
      change g x = δ * ((k : ℝ) - α)
      dsimp [z] at hx
      field_simp at hx
      linarith
    filter_upwards [hevery] with x hx
    have hLt : (⌊z x⌋ : ℝ) < z x := lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hx _))
    have H : ∀ᶠ y in 𝓝 x, z y ∈ Ioo (⌊z x⌋ : ℝ) ((⌊z x⌋ : ℝ) + 1) :=
      (show Continuous z by dsimp [z]; fun_prop).continuousAt
        (isOpen_Ioo.mem_nhds ⟨hLt, Int.lt_floor_add_one _⟩)
    filter_upwards [H] with y hy
    have hh : ⌊z y⌋ = ⌊z x⌋ := Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩
    simp [q, hh]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_gradient (f : E → ℝ) (x : E) :
    ‖∇ f x‖ = ‖fderiv ℝ f x‖ := (InnerProductSpace.toDual ℝ E).symm.norm_map _

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_sub_norm (f : E → ℝ) (x v : E) :
    ‖∇ f x - v‖ = ‖fderiv ℝ f x - innerSL ℝ v‖ := by
  rw [← (InnerProductSpace.toDual ℝ E).norm_map, map_sub, toDual_gradient]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem norm_fderiv_bound {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := (hf.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hfc.fderiv ℝ)
  exact ⟨B, (norm_nonneg (fderiv ℝ f 0)).trans (hB 0), hB⟩

omit [MeasurableSpace E] [BorelSpace E] in
private theorem cutoff {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {R : ℝ} (hBound : U ⊆ closedBall 0 R) :
    ∃ ψ : E → ℝ, ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ (∀ x, ψ x ∈ Icc 0 1) ∧
      (∀ x ∉ U, ψ x = 0) ∧ ∀ x ∈ K, ψ x = 1 := by
  obtain ⟨ψ, hz, ho, h01⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (modelWithCornersSelf ℝ E) (n := 1)
      hU.isClosed_compl hK.isClosed (disjoint_left.mpr fun _ hx hk => hx (hKU hk))
  have hsupport : Function.support ψ ⊆ U := fun x hx => by
    by_contra h
    exact hx (hz h)
  refine ⟨ψ, ψ.contMDiff.contDiff, ?_, h01, fun x hx => hz hx, fun x hx => ho hx⟩
  exact (isCompact_closedBall (0 : E) R).of_isClosed_subset isClosed_closure
    (closure_minimal (hsupport.trans hBound) isClosed_closedBall)

private def prim (b : Bool) (s : ℝ) : ℝ := if b then Real.sin s else Real.cos s

private def osc (b : Bool) (s : ℝ) : ℝ := if b then Real.cos s else -Real.sin s

private theorem prim_deriv (b : Bool) (s : ℝ) : HasDerivAt (prim b) (osc b s) s := by
  cases b
  · exact Real.hasDerivAt_cos s
  · exact Real.hasDerivAt_sin s

private theorem prim_smooth (b : Bool) : ContDiff ℝ 1 (prim b) := by
  cases b
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin

private theorem prim_bound (b : Bool) (s : ℝ) : ‖prim b s‖ ≤ 1 := by
  cases b <;> simp [prim, Real.norm_eq_abs, Real.abs_cos_le_one, Real.abs_sin_le_one]

private theorem osc_bound (b : Bool) (s : ℝ) : ‖osc b s‖ ≤ 1 := by
  cases b <;> simp [osc, Real.norm_eq_abs, Real.abs_cos_le_one, Real.abs_sin_le_one]

private theorem osc_large (s : ℝ) : 1 / 2 ≤ ‖osc true s‖ ∨ (1 : ℝ) / 2 ≤ ‖osc false s‖ := by
  by_contra! hc
  simp only [osc, if_true, Bool.false_eq_true, if_false, Real.norm_eq_abs, abs_neg] at hc
  have h1 : Real.cos s ^ 2 < (1 / 2 : ℝ)^2 :=
    (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).2 hc.1 |>.trans_eq' (sq_abs _)
  have h2 : Real.sin s ^ 2 < (1 / 2 : ℝ)^2 :=
    (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).2 hc.2 |>.trans_eq' (sq_abs _)
  linarith [Real.sin_sq_add_cos_sq s]

private structure Wave (μ : Measure E) (U K : Set E) (v : E) (c η δ : ℝ) where
  u : Bool → E → ℝ
  a : Bool → E → ℝ
  smooth : ∀ b, ContDiff ℝ 1 (u b)
  zero_off : ∀ b x, x ∉ U → u b x = 0
  grad_zero_off : ∀ b x, x ∉ U → ∇ (u b) x = 0
  bound : ∀ b x, ‖u b x‖ ≤ η
  close : ∀ b x, ‖∇ (u b) x - a b x • v‖ ≤ δ
  grad_bound : ∀ b x, ‖∇ (u b) x‖ ≤ 2*c
  large : ∀ x ∈ K, c/2 ≤ ‖∇ (u true) x‖ ∨ c/2 ≤ ‖∇ (u false) x‖
  a_zero_off : ∀ b x, x ∉ U → a b x = 0
  a_flat : ∀ b, ∀ᵐ x ∂μ, Flat (a b) x

-- Sine and cosine give two smooth waves; on K at least one derivative
-- is large. This avoids estimating the distribution of phases.
private theorem wave_exists {μ : Measure E} [SFinite μ] {U K : Set E} {v : E}
    {c η δ R : ℝ} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hBound : U ⊆ closedBall 0 R) (hv : ‖v‖ = 1) (hc : 0 < c)
    (hη : 0 < η) (hδ : 0 < δ) : Nonempty (Wave μ U K v c η δ) := by
  classical
  obtain ⟨ψ, hψ, hψsupp, hψ01, hψz, hψo⟩ := cutoff hU hK hKU hBound
  obtain ⟨B, hB, hB'⟩ := norm_fderiv_bound hψ hψsupp
  let d := min (δ / 2) c
  have hd : 0 < d := lt_min (by positivity) hc
  obtain ⟨m, hm⟩ := exists_gt (max (c / η) (c * B / d))
  have hm1 : c / η < m := (le_max_left _ _).trans_lt hm
  have hm2 : c * B / d < m := (le_max_right _ _).trans_lt hm
  have hmp : 0 < m := (div_pos hc hη).trans hm1
  have hsmall : c / m ≤ η := (div_le_iff₀ hmp).2 (by have := (div_lt_iff₀ hη).1 hm1; linarith)
  have herr : c / m * B ≤ d := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hmp).2 (by have := (div_lt_iff₀ hd).1 hm2; linarith)
  let L := innerSL ℝ v
  let v0 (b : Bool) (x : E) := (c/m) * prim b (m * L x)
  let u (b : Bool) (x : E) := ψ x * v0 b x
  let s (b : Bool) (x : E) := ψ x * (c * osc b (m * L x))
  have hv0 (b : Bool) : ContDiff ℝ 1 (v0 b) := by
    exact contDiff_const.mul ((prim_smooth b).comp
      (show ContDiff ℝ 1 (fun x : E => m * L x) by fun_prop))
  have hu (b : Bool) : ContDiff ℝ 1 (u b) := hψ.mul (hv0 b)
  have hs (b : Bool) : Continuous (s b) := by
    cases b <;> simp only [s, osc, if_true, Bool.false_eq_true, if_false] <;> fun_prop
  have hL : ‖L‖ = 1 := (innerSL_apply_norm ℝ v).trans hv
  have hv0small (b : Bool) (x : E) : ‖v0 b x‖ ≤ c / m := by
    change ‖(c / m) * prim b (m * L x)‖ ≤ c / m
    rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ c / m)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (prim_bound b (m * L x))
      (by positivity : 0 ≤ c / m)
  have hψnorm (x : E) : ‖ψ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hψ01 x).1]
    exact (hψ01 x).2
  have hsbound (b : Bool) (x : E) : ‖s b x‖ ≤ c := by
    calc
      ‖s b x‖ = ‖ψ x‖ * (c * ‖osc b (m * L x)‖) := by
        simp only [s, norm_mul, Real.norm_of_nonneg hc.le]
      _ ≤ 1 * (c * 1) := mul_le_mul (hψnorm x)
        (mul_le_mul_of_nonneg_left (osc_bound b _) hc.le) (by positivity) (by positivity)
      _ = c := by ring
  have hEq (b : Bool) (x : E) :
      fderiv ℝ (u b) x = s b x • L + v0 b x • fderiv ℝ ψ x := by
    have hmx := L.hasFDerivAt (x := x) |>.const_mul m
    have hsin := (prim_deriv b (m * L x)).comp_hasFDerivAt x hmx
    have hraw := ((hψ.differentiable one_ne_zero x).hasFDerivAt.mul
      (hsin.const_mul (c / m))).fderiv
    change fderiv ℝ (u b) x =
      ψ x • ((c / m) • (osc b (m * L x) • (m • L))) +
        v0 b x • fderiv ℝ ψ x at hraw
    rw [hraw]
    congr 1
    simp only [smul_smul, s]
    congr 1
    field_simp
  have hgrad (b : Bool) (x : E) : ‖∇ (u b) x - s b x • v‖ ≤ d := by
    rw [gradient_sub_norm, hEq]
    have he : innerSL ℝ (s b x • v) = s b x • L := by
      ext y
      simp [L, innerSL_apply_apply]
    rw [he, add_sub_cancel_left, norm_smul]
    exact (mul_le_mul (hv0small b x) (hB' x) (norm_nonneg _) (by positivity)).trans herr
  have hmin (x : E) (hx : ψ x = 0) : fderiv ℝ ψ x = 0 := by
    apply IsLocalMin.fderiv_eq_zero
    apply IsMinOn.isLocalMin (s := univ) _ univ_mem
    intro y hy
    exact hx.le.trans (hψ01 y).1
  have hmax (x : E) (hx : ψ x = 1) : fderiv ℝ ψ x = 0 := by
    apply IsLocalMax.fderiv_eq_zero
    apply IsMaxOn.isLocalMax (s := univ) _ univ_mem
    intro y hy
    exact (hψ01 y).2.trans hx.ge
  have hzero (b : Bool) (x : E) (hx : x ∉ U) : s b x = 0 := by simp [s, hψz x hx]
  choose a ha0 haClose haFlat using fun b => quantize (μ := μ) (hs b) (show 0 < δ/2 by positivity)
  refine ⟨⟨u, a, hu, ?_, ?_, ?_, ?_, ?_, ?_, ?_, haFlat⟩⟩
  · intro b x hx
    simp [u, hψz x hx]
  · intro b x hx
    have hld := hEq b x
    rw [hzero b x hx, hmin x (hψz x hx)] at hld
    simp [gradient, hld]
  · intro b x
    change ‖ψ x * v0 b x‖ ≤ η
    rw [norm_mul]
    exact (mul_le_mul (hψnorm x) (hv0small b x) (norm_nonneg _) zero_le_one).trans
      (by simpa using hsmall)
  · intro b x
    have h := norm_sub_le (∇ (u b) x - s b x • v) (a b x • v - s b x • v)
    rw [sub_sub_sub_cancel_right, ← sub_smul, norm_smul, hv, mul_one] at h
    linarith [hgrad b x, haClose b x, min_le_left (δ/2) c]
  · intro b x
    have h := norm_add_le (∇ (u b) x - s b x • v) (s b x • v)
    rw [sub_add_cancel, norm_smul, hv, mul_one] at h
    linarith [hgrad b x, hsbound b x, min_le_right (δ/2) c]
  · intro x hx
    have hcalc (b : Bool) : ‖∇ (u b) x‖ = c * ‖osc b (m * L x)‖ := by
      rw [norm_gradient, hEq, hmax x (hψo x hx), smul_zero, add_zero, norm_smul, hL,
        mul_one]
      change ‖ψ x * (c * osc b (m * L x))‖ = _
      rw [hψo x hx, one_mul, norm_mul, Real.norm_of_nonneg hc.le]
    rcases osc_large (m * L x) with h | h
    · exact Or.inl (by rw [hcalc]; nlinarith [mul_le_mul_of_nonneg_left h hc.le])
    · exact Or.inr (by rw [hcalc]; nlinarith [mul_le_mul_of_nonneg_left h hc.le])
  · exact fun b x hx => ha0 b x (hzero b x hx)

end EikonalCraft

open scoped BigOperators Gradient
open MeasureTheory.Measure

namespace EikonalCraft

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_gradient_of {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    Continuous (∇ u) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hu.continuous_fderiv one_ne_zero)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_add_at {u w : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    ∇ (u + w) x = ∇ u x + ∇ w x := by
  simp only [gradient, fderiv_add hu hw, map_add]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_sum_at {ι : Type*} {J : Finset ι} {g : ι → E → ℝ} {x : E}
    (hg : ∀ i ∈ J, DifferentiableAt ℝ (g i) x) :
    ∇ (fun y => ∑ i ∈ J, g i y) x = ∑ i ∈ J, ∇ (g i) x := by
  have hd := (HasFDerivAt.fun_sum fun i hi => (hg i hi).hasFDerivAt).fderiv
  simp only [gradient, hd, _root_.map_sum]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem compact_support_of_zero_off {u : E → ℝ} {s : Set E} {R : ℝ}
    (hB : s ⊆ closedBall 0 R) (hu : ∀ x ∉ s, u x = 0) :
    HasCompactSupport u :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal (fun x hx => hB (by by_contra hh; exact hx (hu x hh))) isClosed_closedBall)

private structure Change (μ ν : Measure E) (p : E → E →L[ℝ] ℝ) (S T : Set E) (c η δ : ℝ) where
  u : E → ℝ
  v : E → E
  smooth : ContDiff ℝ 1 u
  compact : HasCompactSupport u
  grad_zero_off : ∀ x ∉ S, ∇ u x = 0
  bound : ∀ x, ‖u x‖ ≤ η
  grad_bound : ∀ x, ‖∇ u x‖ ≤ 2 * c
  close : ∀ x, ‖∇ u x - v x‖ ≤ δ
  tangent : ∀ x, p x (v x) = 0
  flat : ∀ᵐ x ∂μ, Flat v x
  gain : ν.real T ≤ 4 * ν.real {x | c/2 ≤ ‖∇ u x‖}

private theorem change_exists {μ ν : Measure E} [SFinite μ] [IsFiniteMeasure ν]
    [InnerRegularCompactLTTop ν] (hd : 2 ≤ Module.finrank ℝ E)
    {σ : E → E} {A : E → E →L[ℝ] ℝ} (hFlat : ∀ᵐ x ∂μ, Flat σ x)
    (hν : ν ≪ μ) {S T : Set E} (hS : IsOpen S) (hST : ∀ᵐ x ∂ν, x ∈ T → x ∈ S)
    {R c η δ : ℝ} (hBound : S ⊆ closedBall 0 R)
    (hc : 0 < c) (hη : 0 < η) (hδ : 0 < δ) :
    Nonempty (Change μ ν (fun x => A (σ x)) S T c η δ) := by
  classical
  let U (a : E) := S ∩ interior (σ ⁻¹' {a})
  have hU (a : E) : IsOpen (U a) := hS.inter isOpen_interior
  have hUs (a : E) : U a ⊆ S := inter_subset_left
  have hUeq {a x : E} (hx : x ∈ U a) : σ x = a := by
    have h : x ∈ σ ⁻¹' {a} := interior_subset hx.2
    exact h
  let V := ⋃ a, U a
  have hV : IsOpen V := isOpen_iUnion hU
  have hTV : ν T ≤ ν V := by
    apply measure_mono_ae
    filter_upwards [hST, hν.ae_le hFlat] with x hx hx' hxT
    obtain ⟨a, ha⟩ := mem_iUnion.mp ((flat_iff σ x).mp hx')
    exact mem_iUnion.mpr ⟨a, hx hxT, ha⟩
  by_cases hV0 : ν V = 0
  · have hT0 : ν T = 0 := nonpos_iff_eq_zero.mp (by simpa [hV0] using hTV)
    exact ⟨⟨0, 0, contDiff_const, HasCompactSupport.zero, by simp [gradient],
      fun x => by simpa using hη.le, fun x => by simp [gradient]; positivity,
      fun x => by simpa [gradient] using hδ.le, by simp, ae_of_all _ fun _ => by simp [Flat],
      by simp [Measure.real, hT0]⟩⟩
  obtain ⟨K, hKV, hK, hKh⟩ := hV.measurableSet.exists_lt_isCompact_of_ne_top
    (measure_ne_top _ _) (ENNReal.half_lt_self hV0 (measure_ne_top _ _))
  obtain ⟨J, hKJ⟩ := hK.elim_finite_subcover U hU hKV
  let K' (a : E) := K ∩ (⋃ j ∈ J.erase a, U j)ᶜ
  have hKc (a : E) : IsCompact (K' a) :=
    hK.inter_right (isOpen_iUnion (fun j => isOpen_iUnion fun _ => hU j)).isClosed_compl
  have hKa {x a : E} (hx : x ∈ K' a) : x ∈ U a := by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hKJ hx.1)
    by_cases hja : j = a
    · rwa [← hja]
    · exact (hx.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hja, hj⟩, hxj⟩)).elim
  have hKpart {x a : E} (hx : x ∈ K) (hxa : x ∈ U a) : x ∈ K' a :=
    ⟨hx, fun he => by
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp he
      exact (Finset.mem_erase.mp hj).1 ((hUeq hxj).symm.trans (hUeq hxa))⟩
  choose v hv hvL using fun a => unit_in_ker (A a) hd
  let w (a : E) : Wave μ (U a) (K' a) (v a) c η δ :=
    Classical.choice (wave_exists (hU a) (hKc a) (fun _ hx => hKa hx)
      ((hUs a).trans hBound) (hv a) hc hη hδ)
  let F (b : Bool) (x : E) := ∑ a ∈ J, (w a).u b x
  let G (b : Bool) (x : E) := ∑ a ∈ J, (w a).a b x • v a
  have hF (b : Bool) : ContDiff ℝ 1 (F b) := ContDiff.sum fun a _ => (w a).smooth b
  have hdF (b : Bool) (x : E) : ∇ (F b) x = ∑ a ∈ J, ∇ ((w a).u b) x :=
    gradient_sum_at fun a _ => ((w a).smooth b).differentiable one_ne_zero x
  have hz (b : Bool) {x : E} (hx : ∀ a ∈ J, x ∉ U a) :
      F b x = 0 ∧ ∇ (F b) x = 0 ∧ G b x = 0 := by
    refine ⟨Finset.sum_eq_zero fun a ha => (w a).zero_off b x (hx a ha), ?_, ?_⟩
    · rw [hdF]
      exact Finset.sum_eq_zero fun a ha => (w a).grad_zero_off b x (hx a ha)
    · exact Finset.sum_eq_zero fun a ha => by simp [(w a).a_zero_off b x (hx a ha)]
  have hp (b : Bool) {x a : E} (ha : a ∈ J) (hx : x ∈ U a) :
      F b x = (w a).u b x ∧ ∇ (F b) x = ∇ ((w a).u b) x ∧
        G b x = (w a).a b x • v a := by
    have hex (j : E) (hj : j ≠ a) : x ∉ U j :=
      fun he => hj ((hUeq he).symm.trans (hUeq hx))
    refine ⟨Finset.sum_eq_single_of_mem a ha fun j _ hj => (w j).zero_off b x (hex j hj),
      ?_, ?_⟩
    · rw [hdF]
      exact Finset.sum_eq_single_of_mem a ha fun j _ hj => (w j).grad_zero_off b x (hex j hj)
    · exact Finset.sum_eq_single_of_mem a ha fun j _ hj => by simp [(w j).a_zero_off b x (hex j hj)]
  have hgood : K ⊆ {x | c/2 ≤ ‖∇ (F true) x‖} ∪ {x | c/2 ≤ ‖∇ (F false) x‖} := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hKJ hx)
    rcases (w a).large x (hKpart hx hxa) with h | h
    · refine Or.inl ?_
      change c / 2 ≤ ‖∇ (F true) x‖
      simpa only [(hp true ha hxa).2.1] using h
    · refine Or.inr ?_
      change c / 2 ≤ ‖∇ (F false) x‖
      simpa only [(hp false ha hxa).2.1] using h
  have hB : ∃ b : Bool, ν.real T ≤ 4 * ν.real {x | c/2 ≤ ‖∇ (F b) x‖} := by
    let P (b : Bool) := {x | c/2 ≤ ‖∇ (F b) x‖}
    have hm := (measure_mono hgood).trans (measure_union_le (μ := ν) (P true) (P false))
    have hm' : ν.real K ≤ ν.real (P true) + ν.real (P false) := by
      unfold Measure.real
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      exact ENNReal.toReal_mono (by simp) hm
    have hT : ν.real T ≤ ν.real V := ENNReal.toReal_mono (measure_ne_top _ _) hTV
    have hK' : ν.real V / 2 ≤ ν.real K := by
      unfold Measure.real
      simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using
        ENNReal.toReal_mono (measure_ne_top _ _) hKh.le
    by_contra! h
    linarith [h true, h false]
  obtain ⟨b, hb⟩ := hB
  have hoff (x : E) (hx : x ∉ S) := hz b (x := x) (fun a _ ha => hx (hUs a ha))
  have hall (x : E) :
      ‖F b x‖ ≤ η ∧ ‖∇ (F b) x‖ ≤ 2*c ∧ ‖∇ (F b) x - G b x‖ ≤ δ ∧ A (σ x) (G b x) = 0 := by
    by_cases h : ∃ a ∈ J, x ∈ U a
    · obtain ⟨a, ha, hxa⟩ := h
      obtain ⟨hF', hD', hG'⟩ := hp b ha hxa
      rw [hF', hD', hG', hUeq hxa, map_smul, hvL a, smul_zero]
      exact ⟨(w a).bound b x, (w a).grad_bound b x, (w a).close b x, rfl⟩
    · push Not at h
      obtain ⟨hF', hD', hG'⟩ := hz b h
      simp [hF', hD', hG', hη.le, hδ.le, hc.le]
  refine ⟨⟨F b, G b, hF b, compact_support_of_zero_off hBound (fun x hx => (hoff x hx).1),
    fun x hx => (hoff x hx).2.1, fun x => (hall x).1, fun x => (hall x).2.1,
    fun x => (hall x).2.2.1, fun x => (hall x).2.2.2, ?_, hb⟩⟩
  have hflat : ∀ᵐ x ∂μ, ∀ a ∈ J, Flat ((w a).a b) x :=
    (ae_all_iff (ι := J)).mpr (fun a => (w a.val).a_flat b) |>.mono fun _ h a ha => h ⟨a, ha⟩
  filter_upwards [hflat] with x hx
  have hh : ∀ᶠ y in 𝓝 x, ∀ a ∈ J, (w a).a b y = (w a).a b x :=
    (eventually_all (ι := J)).mpr (fun a => hx a.val a.property) |>.mono fun _ h a ha => h ⟨a, ha⟩
  filter_upwards [hh] with y hy
  exact Finset.sum_congr rfl fun a ha => by rw [hy a ha]

end EikonalCraft

namespace EikonalCraft

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem mesh_strict (n : ℕ) : mesh (n+1) < mesh n := by
  unfold mesh
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  linarith

private def gainSize (k : ℕ) : ℝ := mesh k / 8

private theorem gainSize_pos (k : ℕ) : 0 < gainSize k := by
  unfold gainSize
  linarith [mesh_pos k]

private def testMeasure (μ : Measure E) (k : ℕ) :=
  μ.restrict (closedBall 0 ((k : ℝ)+1))

private instance testMeasure_finite (μ : Measure E) [IsLocallyFiniteMeasure μ] (k : ℕ) :
    IsFiniteMeasure (testMeasure μ k) :=
  isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne

private def badSet (k : ℕ) (f : E → ℝ) : Set E :=
  {x | ‖∇ f x‖ < 1 - 2 * gainSize k}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem bad_open (k : ℕ) {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    IsOpen (badSet k f) := isOpen_lt (continuous_gradient_of hf).norm continuous_const

private def Violates (μ : Measure E) (f : E → ℝ) (k : ℕ) :=
  mesh k < (testMeasure μ k).real (badSet k f)

private def trigger (μ : Measure E) (f : E → ℝ) : Option ℕ := by
  classical
  exact if h : ∃ k, Violates μ f k then some (Nat.find h) else none

omit [BorelSpace E] in
private theorem trigger_spec (μ : Measure E) (f : E → ℝ) {k : ℕ}
    (hk : trigger μ f = some k) : Violates μ f k := by
  classical
  unfold trigger at hk
  split at hk
  · exact (Option.some.inj hk) ▸ Nat.find_spec ‹_›
  · simp at hk

omit [BorelSpace E] in
private theorem trigger_min {μ : Measure E} {f : E → ℝ} {k : ℕ} (hk : Violates μ f k) :
    ∃ j ≤ k, trigger μ f = some j := by
  classical
  have h : ∃ k, Violates μ f k := ⟨k, hk⟩
  exact ⟨Nat.find h, Nat.find_min' h hk, by simp [trigger, h]⟩

private def amplitude (μ : Measure E) (f : E → ℝ) : ℝ :=
  ((trigger μ f).map gainSize).getD 0

private structure State (μ : Measure E) (n : ℕ) where
  f : E → ℝ
  σ : E → E
  smooth : ContDiff ℝ 1 f
  compact : HasCompactSupport f
  subunit : ∀ x, ‖∇ f x‖ < 1
  flat : ∀ᵐ x ∂μ, Flat σ x
  error : ∀ x, ‖∇ f x - σ x‖ ≤ 1 - mesh n
  radius : ℝ
  rad_pos : 0 < radius
  osc : ∀ x y, dist y x ≤ radius → ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ mesh n

omit [MeasurableSpace E] [BorelSpace E] in
private theorem gradient_zero : ∇ (0 : E → ℝ) = 0 := by
  ext1 x
  simp [gradient]

private def initial (μ : Measure E) : State μ 0 where
  f := 0
  σ := 0
  smooth := contDiff_const
  compact := HasCompactSupport.zero
  subunit := fun _ => by simp [gradient_zero]
  flat := ae_of_all _ fun _ => by simp [Flat]
  error := fun _ => by simp [gradient_zero, mesh]
  radius := 1
  rad_pos := one_pos
  osc := fun _ _ _ => by simp [mesh]

private def State.point {μ : Measure E} {n : ℕ} (p : State μ n) (x : E) : GameBall E :=
  ⟨p.σ x, by
    rw [mem_closedBall, dist_zero_right]
    have h := norm_sub_le (∇ p.f x) (∇ p.f x - p.σ x)
    rw [sub_sub_cancel] at h
    linarith [p.subunit x, p.error x, mesh_pos n]⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem radius_exists {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ t, 0 < t ∧ t ≤ r/2 ∧ ∀ x y, dist y x ≤ t →
      ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ ε := by
  have hu := (hfc.fderiv ℝ).uniformContinuous_of_continuous (hf.continuous_fderiv one_ne_zero)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨min (r/2) (δ/2), lt_min (by positivity) (by positivity), min_le_left _ _, ?_⟩
  intro x y hxy
  rw [← dist_eq_norm]
  exact (h (hxy.trans_lt ((min_le_right _ _).trans_lt (by linarith)))).le

private abbrev Game (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ℕ → GameBall E → (E →L[ℝ] ℝ)

private def State.direction {μ : Measure E} {n : ℕ} (_p : State μ n) (M : Game E) (z : E) :
    E →L[ℝ] ℝ := by
  classical
  exact if h : z ∈ GameBall E then M n ⟨z, h⟩ else 0

omit [BorelSpace E] in
private theorem State.direction_at {μ : Measure E} {n : ℕ} (p : State μ n) (M : Game E) (x : E) :
    p.direction M (p.σ x) = M n (p.point x) := by
  unfold State.direction
  rw [dif_pos (show p.σ x ∈ GameBall E from (p.point x).property)]
  rfl

private structure Next {μ : Measure E} {n : ℕ} (M : Game E) (B : Set E) (p : State μ n) where
  q : State μ (n+1)
  shrink : q.radius ≤ p.radius/2
  value : ∀ x, ‖q.f x - p.f x‖ ≤ p.radius * mesh n
  diff : ∀ x, ‖∇ q.f x - ∇ p.f x‖ ≤ 2 * amplitude μ p.f
  errorDiff : ∀ x, ‖(∇ q.f x - q.σ x) - (∇ p.f x - p.σ x)‖ ≤ mesh n - mesh (n+1)
  game : ∀ x, M n (p.point x) (q.point x).val = M n (p.point x) (p.point x).val
  lock : ∀ x ∈ B, ∇ q.f x = ∇ p.f x
  gain : ∀ k, trigger μ p.f = some k →
    (testMeasure μ k).real (badSet k p.f) ≤
      4 * (testMeasure μ k).real {x | gainSize k / 2 ≤ ‖∇ q.f x - ∇ p.f x‖}

private theorem next_exists {μ : Measure E} [SFinite μ] [IsLocallyFiniteMeasure μ]
    [InnerRegularCompactLTTop μ]
    (hd : 2 ≤ Module.finrank ℝ E) {n : ℕ} (M : Game E) {B : Set E}
    (hB : IsClosed B) (hBnull : μ B = 0) (p : State μ n) : Nonempty (Next M B p) := by
  classical
  have lift (u : E → ℝ) (v : E → E) (hu : ContDiff ℝ 1 u) (hcu : HasCompactSupport u)
      (ht : ∀ x, p.direction M (p.σ x) (v x) = 0)
      (hv : ∀ᵐ x ∂μ, Flat v x)
      (hb : ∀ x, ‖u x‖ ≤ p.radius * mesh n)
      (hgu : ∀ x, ‖∇ u x‖ ≤ 2 * amplitude μ p.f)
      (he : ∀ x, ‖∇ u x - v x‖ ≤ mesh n - mesh (n+1))
      (hball : ∀ x, ‖∇ (p.f + u) x‖ < 1)
      (hlock : ∀ x ∈ B, ∇ u x = 0)
      (hgain : ∀ k, trigger μ p.f = some k →
        (testMeasure μ k).real (badSet k p.f) ≤
          4 * (testMeasure μ k).real {x | gainSize k / 2 ≤ ‖∇ u x‖}) :
      Nonempty (Next M B p) := by
    have hf := p.smooth.add hu
    have hfc := p.compact.add hcu
    obtain ⟨r, hr, hr', hro⟩ := radius_exists hf hfc p.rad_pos (mesh_pos (n+1))
    have hgrad (x : E) : ∇ (p.f + u) x = ∇ p.f x + ∇ u x :=
      gradient_add_at (p.smooth.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x)
    have hErr (x : E) : (∇ (p.f + u) x - (p.σ + v) x) - (∇ p.f x - p.σ x) = ∇ u x - v x := by
      rw [hgrad]
      change (∇ p.f x + ∇ u x - (p.σ x + v x)) - (∇ p.f x - p.σ x) = _
      abel
    have hflat : ∀ᵐ x ∂μ, Flat (p.σ + v) x := by
      filter_upwards [p.flat, hv] with x hx hx'
      filter_upwards [hx, hx'] with y hy hy'
      change p.σ y + v y = p.σ x + v x
      rw [hy, hy']
    have hgradDiff (x : E) : ∇ (p.f+u) x - ∇ p.f x = ∇ u x := by rw [hgrad]; abel
    let q : State μ (n+1) :=
      ⟨p.f+u, p.σ+v, hf, hfc, hball, hflat, fun x => by
        calc
          ‖∇ (p.f+u) x - (p.σ+v) x‖ = ‖(∇ p.f x - p.σ x) + (∇ u x - v x)‖ := by
            rw [← hErr x, add_sub_cancel]
          _ ≤ ‖∇ p.f x - p.σ x‖ + ‖∇ u x - v x‖ := norm_add_le _ _
          _ ≤ 1 - mesh (n+1) := by linarith [p.error x, he x], r, hr, hro⟩
    refine ⟨⟨q, hr', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro x
      change ‖p.f x + u x - p.f x‖ ≤ _
      simpa only [add_sub_cancel_left] using hb x
    · intro x
      change ‖∇ (p.f+u) x - ∇ p.f x‖ ≤ _
      rw [hgradDiff]
      exact hgu x
    · intro x
      change ‖(∇ (p.f + u) x - (p.σ + v) x) - (∇ p.f x - p.σ x)‖ ≤ _
      rw [hErr]
      exact he x
    · intro x
      change M n (p.point x) (p.σ x + v x) = M n (p.point x) (p.σ x)
      have h := ht x
      rw [p.direction_at M x] at h
      rw [map_add, h, add_zero]
    · intro x hx
      change ∇ (p.f + u) x = ∇ p.f x
      rw [hgrad, hlock x hx, add_zero]
    · intro k hk
      change (testMeasure μ k).real (badSet k p.f) ≤
        4 * (testMeasure μ k).real {x | gainSize k / 2 ≤ ‖∇ (p.f+u) x - ∇ p.f x‖}
      simpa only [hgradDiff] using hgain k hk
  cases hh : trigger μ p.f with
  | none =>
    exact lift 0 0 contDiff_const HasCompactSupport.zero (by simp)
      (ae_of_all _ fun _ => by simp [Flat]) (fun x => by simpa using mul_nonneg p.rad_pos.le (mesh_pos n).le)
      (by simp [amplitude, hh, gradient_zero]) (fun x => by simpa [gradient_zero] using (mesh_strict n).le |> sub_nonneg.mpr)
      (by simpa using p.subunit) (by simp [gradient_zero]) (by simp [hh])
  | some k =>
    let S := badSet k p.f ∩ Bᶜ ∩ ball 0 ((k : ℝ)+2)
    have hS : IsOpen S := ((bad_open k p.smooth).inter hB.isOpen_compl).inter isOpen_ball
    let ν := testMeasure μ k
    have hν : ν ≪ μ := absolutelyContinuous_of_le restrict_le_self
    have hST : ∀ᵐ x ∂ν, x ∈ badSet k p.f → x ∈ S := by
      have hNB : ∀ᵐ x ∂ν, x ∉ B := hν.ae_le (ae_iff.mpr (by simpa using hBnull))
      filter_upwards [hNB, ae_restrict_mem measurableSet_closedBall] with x h1 h2 hx
      exact ⟨⟨hx, h1⟩, mem_ball.mpr ((mem_closedBall.mp h2).trans_lt (by linarith))⟩
    obtain ⟨w⟩ := change_exists (μ := μ) (ν := ν) hd p.flat hν hS hST
      (fun _ h => ball_subset_closedBall h.2) (gainSize_pos k) (mul_pos p.rad_pos (mesh_pos n))
      (sub_pos.mpr (mesh_strict n)) (A := p.direction M)
    have hgu : ∀ x, ‖∇ w.u x‖ ≤ 2 * amplitude μ p.f := by
      simpa [amplitude, hh] using w.grad_bound
    have hball (x : E) : ‖∇ (p.f + w.u) x‖ < 1 := by
      rw [gradient_add_at (p.smooth.differentiable one_ne_zero x) (w.smooth.differentiable one_ne_zero x)]
      by_cases hx : x ∈ S
      · have hbad : ‖∇ p.f x‖ < 1 - 2 * gainSize k := hx.1.1
        exact (norm_add_le _ _).trans_lt (by linarith [w.grad_bound x])
      · rw [w.grad_zero_off x hx, add_zero]
        exact p.subunit x
    refine lift w.u w.v w.smooth w.compact w.tangent w.flat w.bound hgu w.close hball
      (fun x hx => w.grad_zero_off x (fun h => h.1.2 hx)) (fun j hj => ?_)
    have he := Option.some.inj (hj.symm.trans hh)
    subst j
    exact w.gain

end EikonalCraft

namespace EikonalCraft

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem ae_limit_unit {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {F : ℕ → E → ℝ} {g : E → E} (hsmooth : ∀ n, ContDiff ℝ 1 (F n))
    (hG : ∀ x, Tendsto (fun n => ∇ (F n) x) atTop (𝓝 (g x)))
    (hbound : ∀ x, ‖g x‖ ≤ 1)
    (hQuota : ∀ k, ∀ᶠ n in atTop, (testMeasure μ k).real (badSet k (F n)) ≤ mesh k) :
    ∀ᵐ x ∂μ, ‖g x‖ = 1 := by
  have hμmono {l k : ℕ} (hlk : l ≤ k) : testMeasure μ l ≤ testMeasure μ k := by
    unfold testMeasure
    apply restrict_mono _ le_rfl
    apply closedBall_subset_closedBall
    have : (l : ℝ) ≤ k := by exact_mod_cast hlk
    linarith
  have hrestrict (l : ℕ) : ∀ᵐ x ∂testMeasure μ l, ‖g x‖ = 1 := by
    let ν := testMeasure μ l
    have hm : TendstoInMeasure ν (fun n => ∇ (F n)) atTop g :=
      tendstoInMeasure_of_tendsto_ae (fun n => (continuous_gradient_of (hsmooth n)).aestronglyMeasurable)
        (ae_of_all _ hG)
    have hcap (j : ℕ) : ν {x | ‖g x‖ < 1 - mesh j} = 0 := by
      let T := {x | ‖g x‖ < 1 - mesh j}
      let V (n : ℕ) := {x | mesh j / 2 ≤ ‖∇ (F n) x - g x‖}
      have hV : Tendsto (fun n => ν.real (V n)) atTop (𝓝 0) :=
        (tendstoInMeasure_iff_measureReal_norm.mp hm) _ (half_pos (mesh_pos j))
      have hAll : ∀ᶠ k in atTop, ν.real T ≤ mesh k := by
        filter_upwards [eventually_ge_atTop l, eventually_ge_atTop j] with k hkl hkj
        have hck : 2 * gainSize k ≤ mesh j / 2 := by
          unfold gainSize
          have := mesh_antitone hkj
          linarith [mesh_pos k]
        have hinc (n : ℕ) : T ⊆ badSet k (F n) ∪ V n := by
          intro x hx
          by_cases h : x ∈ V n
          · exact Or.inr h
          · apply Or.inl
            have h' : ‖∇ (F n) x - g x‖ < mesh j / 2 := lt_of_not_ge h
            have hnorm := norm_add_le (∇ (F n) x - g x) (g x)
            rw [sub_add_cancel] at hnorm
            change ‖∇ (F n) x‖ < 1 - 2 * gainSize k
            have hT : ‖g x‖ < 1 - mesh j := hx
            linarith
        have hlim : Tendsto (fun n => mesh k + ν.real (V n)) atTop (𝓝 (mesh k)) := by
          simpa using hV.const_add (mesh k)
        apply ge_of_tendsto hlim
        filter_upwards [hQuota k] with n hn
        calc
          ν.real T ≤ ν.real (badSet k (F n) ∪ V n) := measureReal_mono (hinc n)
          _ ≤ ν.real (badSet k (F n)) + ν.real (V n) := measureReal_union_le _ _
          _ ≤ (testMeasure μ k).real (badSet k (F n)) + ν.real (V n) := by
            exact add_le_add (ENNReal.toReal_mono (measure_ne_top _ _) (hμmono hkl _)) le_rfl
          _ ≤ mesh k + ν.real (V n) := by linarith
      apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
      exact le_antisymm (ge_of_tendsto mesh_zero hAll) ENNReal.toReal_nonneg
    have hlow : ∀ᵐ x ∂ν, ∀ j, 1 - mesh j ≤ ‖g x‖ :=
      ae_all_iff.mpr fun j => ae_iff.mpr (by simpa only [not_le] using hcap j)
    filter_upwards [hlow] with x hx
    apply le_antisymm (hbound x)
    by_contra! h
    obtain ⟨j, hj⟩ := ((tendsto_order.1 mesh_zero).2 (1 - ‖g x‖) (sub_pos.mpr h)).exists
    linarith [hx j]
  have hall : ∀ᵐ x ∂μ, ∀ l : ℕ, x ∈ closedBall 0 ((l : ℝ)+1) → ‖g x‖ = 1 :=
    ae_all_iff.mpr fun l => (ae_restrict_iff' measurableSet_closedBall).mp (hrestrict l)
  filter_upwards [hall] with x hx
  obtain ⟨l, hl⟩ := exists_nat_gt ‖x‖
  exact hx l (by rw [mem_closedBall, dist_zero_right]; linarith)

private theorem make_eikonal {μ : Measure E} [SFinite μ] [IsLocallyFiniteMeasure μ]
    [InnerRegularCompactLTTop μ]
    (hd : 2 ≤ Module.finrank ℝ E)
    {B : ℕ → Set E} (hBmono : Monotone B) (hBclosed : ∀ n, IsClosed (B n)) (hBnull : ∀ n, μ (B n) = 0) :
    ∃ f : E → ℝ, Differentiable ℝ f ∧ (∀ᵐ x ∂μ, ‖fderiv ℝ f x‖ = 1) ∧
      LipschitzWith 1 f ∧ ∀ x ∈ ⋃ n, B n, ‖fderiv ℝ f x‖ < 1 := by
  classical
  obtain ⟨M, hGame⟩ := gradient_game (E := E)
  let C (n : ℕ) (p : State μ n) : Next M (B n) p :=
    Classical.choice (next_exists hd M (hBclosed n) (hBnull n) p)
  let seq (n : ℕ) : State μ n := Nat.rec (initial μ) (fun n p => (C n p).q) n
  let edge (n : ℕ) := C n (seq n)
  let F (n : ℕ) := (seq n).f
  let r (n : ℕ) := (seq n).radius
  let b (n : ℕ) := 2 * amplitude μ (F n)
  have hFs (n : ℕ) : ContDiff ℝ 1 (F n) := (seq n).smooth
  have hrp (n : ℕ) : 0 < r n := (seq n).rad_pos
  have hrstep (n : ℕ) : r (n+1) ≤ r n / 2 := (edge n).shrink
  have hranti : Antitone r :=
    antitone_nat_of_succ_le fun n => by linarith [hrstep n, hrp n]
  have hrbound (n : ℕ) : r n ≤ (1 / 2 : ℝ)^n := by
    induction n with
    | zero => simp [r, seq, initial]
    | succ n ih =>
      rw [pow_succ]
      linarith [hrstep n]
  have hr : Tendsto r atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) (fun n => (hrp n).le) hrbound
  have hGL (x : E) : ∃ z, Tendsto (fun n => ∇ (F n) x) atTop (𝓝 z) := by
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
      (hGame (fun n => (seq n).point x) (fun n => (edge n).game x))
    change Tendsto (fun n => (seq n).σ x) atTop (𝓝 a) at ha
    obtain ⟨e, he, _⟩ := telescope_limit (u := fun n => ∇ (F n) x - (seq n).σ x) mesh_zero (by
      intro n
      rw [dist_eq_norm]
      exact (edge n).errorDiff x)
    exact ⟨a+e, (ha.add he).congr fun n => add_sub_cancel _ _⟩
  choose g hG using hGL
  have hgB (x : E) : ‖g x‖ ≤ 1 := le_of_tendsto (hG x).norm
    (Eventually.of_forall fun n => ((seq n).subunit x).le)
  have hjump (x : E) : Tendsto (fun n => ∇ (F (n+1)) x - ∇ (F n) x) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (((hG x).comp (tendsto_add_atTop_nat 1)).sub (hG x))
  -- Fix a test scale. If it is triggered infinitely often, a positive
  -- amount of the measure sees a fixed size jump, contrary to convergence.
  have hnot (k : ℕ) : ∀ᶠ n in atTop, trigger μ (F n) ≠ some k := by
    let ν := testMeasure μ k
    have hM : TendstoInMeasure ν (fun n x => ∇ (F (n+1)) x - ∇ (F n) x) atTop (0 : E → E) :=
      tendstoInMeasure_of_tendsto_ae
        (fun n => ((continuous_gradient_of (hFs (n+1))).sub
          (continuous_gradient_of (hFs n))).aestronglyMeasurable)
        (ae_of_all _ hjump)
    have hM' : Tendsto (fun n => ν.real {x | gainSize k / 2 ≤ ‖∇ (F (n+1)) x - ∇ (F n) x‖})
        atTop (𝓝 0) := by
      simpa only [Pi.zero_apply, sub_zero] using
        (tendstoInMeasure_iff_measureReal_norm.mp hM) _ (half_pos (gainSize_pos k))
    filter_upwards [(tendsto_order.1 hM').2 (mesh k / 4) (by linarith [mesh_pos k])] with n hn h
    have h1 : mesh k < ν.real (badSet k (F n)) := trigger_spec μ (F n) h
    have h2 := (edge n).gain k h
    change ν.real (badSet k (F n)) ≤
      4 * ν.real {x | gainSize k / 2 ≤ ‖∇ (F (n+1)) x - ∇ (F n) x‖} at h2
    linarith
  have hnotLe (k : ℕ) : ∀ᶠ n in atTop, ∀ j ≤ k, trigger μ (F n) ≠ some j := by
    induction k with
    | zero =>
      filter_upwards [hnot 0] with n hn j hj
      simpa [Nat.eq_zero_of_le_zero hj] using hn
    | succ k ih =>
      filter_upwards [ih, hnot (k+1)] with n hn hn' j hj
      by_cases hj' : j ≤ k
      · exact hn j hj'
      · have : j = k+1 := by omega
        simpa only [this] using hn'
  have hQuota (k : ℕ) : ∀ᶠ n in atTop, (testMeasure μ k).real (badSet k (F n)) ≤ mesh k := by
    filter_upwards [hnotLe k] with n hn
    by_contra! h
    obtain ⟨j, hj, ht⟩ := trigger_min (show Violates μ (F n) k from h)
    exact hn j hj ht
  have hb : Tendsto b atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k, hk⟩ := ((tendsto_order.1 mesh_zero).2 ε hε).exists
    filter_upwards [hnotLe k] with n hn
    cases he : trigger μ (F n) with
    | none => simpa [b, amplitude, he] using hε
    | some j =>
      have hj : k ≤ j := by
        by_contra! h
        exact hn j h.le he
      have hq := mesh_antitone hj
      have hp := mesh_pos j
      rw [dist_zero_right]
      have heq : b n = mesh j / 4 := by simp [b, amplitude, he, gainSize]; ring
      rw [heq, Real.norm_of_nonneg (by positivity)]
      linarith
  have hAe := ae_limit_unit hFs hG hgB hQuota
  have hF (x : E) : ∃ y, Tendsto (fun n => F n x) atTop (𝓝 y) ∧
      ∀ n, ‖y - F n x‖ ≤ 2 * mesh n * r n := by
    let a (n : ℕ) := 2 * mesh n * r n
    have ha : Tendsto a atTop (𝓝 0) := by simpa [a] using (mesh_zero.const_mul 2).mul hr
    obtain ⟨y, hy, hy'⟩ := telescope_limit (u := fun n => F n x) ha (by
      intro n
      rw [dist_eq_norm]
      have hval : ‖F (n+1) x - F n x‖ ≤ r n * mesh n := (edge n).value x
      have hB : mesh (n+1) * r (n+1) ≤ mesh n * (r n / 2) :=
        mul_le_mul (mesh_antitone (Nat.le_succ n)) (hrstep n) (hrp (n+1)).le (mesh_pos n).le
      exact hval.trans (by
        dsimp [a]
        linarith only [hB]))
    exact ⟨y, hy, fun n => by simpa only [dist_eq_norm] using hy' n⟩
  choose f hf hfClose using hF
  let D : E → E →L[ℝ] ℝ := fun x => (InnerProductSpace.toDual ℝ E) (g x)
  have hD (x : E) : Tendsto (fun n => fderiv ℝ (F n) x) atTop (𝓝 (D x)) := by
    simpa only [D, Function.comp_def, toDual_gradient] using
      ((InnerProductSpace.toDual ℝ E).continuous.tendsto (g x)).comp (hG x)
  have hStep (n : ℕ) (x y : E) :
      ‖(F (n+1) y - F n y) - (F (n+1) x - F n x)‖ ≤ b n * ‖y-x‖ := by
    let U := F (n+1) - F n
    have h1 := (hFs (n+1)).differentiable one_ne_zero
    have h0 := (hFs n).differentiable one_ne_zero
    have hU : Differentiable ℝ U := h1.sub h0
    have hUB (z : E) : ‖fderiv ℝ U z‖ ≤ b n := by
      rw [fderiv_sub (h1 z) (h0 z)]
      have h := (InnerProductSpace.toDual ℝ E).symm.norm_map (fderiv ℝ (F (n+1)) z - fderiv ℝ (F n) z)
      rw [map_sub] at h
      rw [← h]
      exact (edge n).diff z
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hU z)
      (fun z _ => hUB z) (mem_univ x) (mem_univ y)
  have hDer := limit_is_derivative F f D r mesh b hrp hranti hr mesh_zero hb
    (fun n => (hFs n).differentiable one_ne_zero) (fun n x => hfClose x n) hD
    (fun n => (seq n).osc) hStep
  have hnorm (x : E) : ‖fderiv ℝ f x‖ = ‖g x‖ := by
    rw [(hDer x).fderiv]
    exact (InnerProductSpace.toDual ℝ E).norm_map _
  have hdif : Differentiable ℝ f := fun x => (hDer x).differentiableAt
  refine ⟨f, hdif, hAe.mono (fun x hx => (hnorm x).trans hx), ?_, ?_⟩
  · apply lipschitzWith_of_nnnorm_fderiv_le hdif
    intro x
    exact_mod_cast (hnorm x ▸ hgB x : ‖fderiv ℝ f x‖ ≤ 1)
  · intro x hx
    obtain ⟨N, hxN⟩ := mem_iUnion.mp hx
    have hlock (n : ℕ) (hn : N ≤ n) : ∇ (F n) x = ∇ (F N) x := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih => exact ((edge n).lock x (hBmono hn hxN)).trans ih
    have hlim : Tendsto (fun n => ∇ (F n) x) atTop (𝓝 (∇ (F N) x)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn => (hlock n hn).symm)
    rw [hnorm, tendsto_nhds_unique (hG x) hlim]
    exact (seq N).subunit x

end EikonalCraft


open Set Filter MeasureTheory Topology

namespace EikonalCraft

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem strict_of_segment (f : E → ℝ) (hf : Differentiable ℝ f) (hl : LipschitzWith 1 f)
    (hs : ∀ x y : E, x ≠ y → ∃ t : ℝ, t ∈ Ioo (0 : ℝ) 1 ∧
      ‖fderiv ℝ f (x + t • (y - x))‖ < 1) :
    ∀ x y, x ≠ y → |f x - f y| < dist x y := by
  have hordered (x y : E) (hxy : x ≠ y) (hval : f x ≤ f y) :
      f y - f x < dist x y := by
    let d := dist x y
    let z (s : ℝ) := x + s • (y - x)
    have hd : 0 < d := dist_pos.mpr hxy
    have hz0 : z 0 = x := by simp [z]
    have hz1 : z 1 = y := by simp [z]
    have hdist (s t : ℝ) : dist (z s) (z t) = |s - t| * d := by
      have hsub : z s - z t = (s - t) • (y - x) := by
        dsimp [z]
        rw [sub_smul]
        abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm y x]
    have hbound (s t : ℝ) : f (z s) - f (z t) ≤ |s - t| * d := by
      have h := hl.dist_le_mul (z s) (z t)
      rw [Real.dist_eq, hdist] at h
      exact (le_abs_self _).trans (by simpa using h)
    by_contra! hc
    have haff (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : f (z s) = f x + s * d := by
      have h1 := hbound s 0
      have h2 := hbound 1 s
      rw [hz0, sub_zero, abs_of_pos hs.1] at h1
      rw [hz1, abs_of_pos (sub_pos.mpr hs.2)] at h2
      change d ≤ f y - f x at hc
      linarith
    obtain ⟨t, ht, ht'⟩ := hs x y hxy
    have hder : HasDerivAt z (y - x) t := by
      simpa [z] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hcomp := (hf (z t)).hasFDerivAt.comp_hasDerivAt t hder
    have hlin : HasDerivAt (f ∘ z) d t := by
      have hh : HasDerivAt (fun s : ℝ => f x + s * d) d t := by
        simpa using ((hasDerivAt_id t).mul_const d).const_add (f x)
      apply hh.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs'
      exact haff s hs'
    have heq : fderiv ℝ f (z t) (y - x) = d := hcomp.deriv.symm.trans hlin.deriv
    have hle := (fderiv ℝ f (z t)).le_opNorm (y - x)
    rw [heq, Real.norm_of_nonneg hd.le, ← dist_eq_norm, dist_comm y x] at hle
    exact (not_lt_of_ge hle) (by simpa only [one_mul] using mul_lt_mul_of_pos_right ht' hd)
  intro x y hxy
  by_cases h : f x ≤ f y
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact hordered x y hxy h
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h)), dist_comm]
    exact hordered y x hxy.symm (le_of_not_ge h)

theorem finite_coord_barriers {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) (hl : LipschitzWith 1 f)
    (hb : ∀ (x : EuclideanSpace ℝ (Fin n)), (∃ (i : Fin n) (r : ℚ), x i = r) →
       ‖fderiv ℝ f x‖ < 1) :
    ∀ x y : EuclideanSpace ℝ (Fin n), x ≠ y → |f x - f y| < dist x y := by
  apply strict_of_segment f hf hl
  intro x y hxy
  have h : ∃ i : Fin n, x i ≠ y i := by
    by_contra! h
    exact hxy (PiLp.ext h)
  obtain ⟨i, hi⟩ := h
  have hs (t : ℝ) : (x + t • (y - x)) i = x i + t * (y i - x i) := rfl
  rcases lt_or_gt_of_ne hi with hlt | hlt
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hlt
    have hden : 0 < y i - x i := sub_pos.mpr hlt
    let t : ℝ := (q - x i) / (y i - x i)
    refine ⟨t, ⟨div_pos (sub_pos.mpr hq) hden, (div_lt_one hden).mpr (by linarith)⟩, hb _ ?_⟩
    exact ⟨i, q, by rw [hs]; dsimp [t]; rw [div_mul_cancel₀ _ hden.ne']; ring⟩
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hlt
    have hden : 0 < x i - y i := sub_pos.mpr hlt
    let t : ℝ := (x i - q) / (x i - y i)
    refine ⟨t, ⟨div_pos (sub_pos.mpr hq') hden, (div_lt_one hden).mpr (by linarith)⟩, hb _ ?_⟩
    refine ⟨i, q, ?_⟩
    rw [hs, ← neg_sub (x i) (y i), mul_neg]
    dsimp [t]
    rw [div_mul_cancel₀ _ hden.ne']
    ring

end EikonalCraft

namespace EikonalCraft

private def accumulating {X : Type*} (H : ℕ → Set X) : ℕ → Set X
  | 0 => H 0
  | k+1 => accumulating H k ∪ H (k+1)

private theorem accumulating_mono {X : Type*} {H : ℕ → Set X} :
    Monotone (accumulating H) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

private theorem accumulating_contains {X : Type*} {H : ℕ → Set X} (j : ℕ) :
    H j ⊆ accumulating H j := by
  cases j
  · exact Subset.rfl
  · exact subset_union_right

private theorem rational_coord_null {n : ℕ} (i : Fin n) (t : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin n) | x i = t} = 0 := by
  have h : MeasurableSet {x : Fin n → ℝ | x i = t} :=
    (isClosed_eq (continuous_apply i) continuous_const).measurableSet
  exact ((PiLp.volume_preserving_ofLp (Fin n)).measure_preimage h.nullMeasurableSet).trans
    (Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i t)

end EikonalCraft

-- Problem: mo-483107
-- Credit: @apullin
theorem OMA.solution : type_of% @OMA.S_mo_483107.main := by
  classical
  intro n hn
  let E := EuclideanSpace ℝ (Fin n)
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin n × ℚ)
  let H (j : ℕ) : Set E := {x | x ((e j).1) = ((e j).2 : ℝ)}
  have hH (j : ℕ) : IsClosed (H j) :=
    isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) (e j).1) continuous_const
  have hH0 (j : ℕ) : (volume : Measure E) (H j) = 0 :=
    EikonalCraft.rational_coord_null _ _
  let B := EikonalCraft.accumulating H
  have hB (j : ℕ) : IsClosed (B j) := by
    induction j with
    | zero => exact hH 0
    | succ j ih => exact ih.union (hH (j+1))
  have hB0 (j : ℕ) : volume (B j) = 0 := by
    induction j with
    | zero => exact hH0 0
    | succ j ih => exact measure_union_null ih (hH0 (j+1))
  have hd : 2 ≤ Module.finrank ℝ E := by simpa [E, finrank_euclideanSpace] using hn
  obtain ⟨f, hf, hAe, hl, hbarrier⟩ := EikonalCraft.make_eikonal (μ := volume) hd
    (B := B) EikonalCraft.accumulating_mono hB hB0
  refine ⟨f, hf, hAe, EikonalCraft.finite_coord_barriers hf hl ?_⟩
  intro x hx
  obtain ⟨i,r,hir⟩ := hx
  obtain ⟨j,hj⟩ := he (i,r)
  have hxH : x ∈ H j := by
    change x ((e j).1) = ((e j).2 : ℝ)
    simpa only [hj] using hir
  exact hbarrier x (mem_iUnion.mpr ⟨j, EikonalCraft.accumulating_contains j hxH⟩)

