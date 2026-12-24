import OMAStatements.S_mo_463476

-- Problem: Nested convex hulls in Hadamard manifold
-- Upstream: formal-conjectures statements/mo-463476.lean:0 (declaration OMA.S_mo_463476.main)
-- Credit: @alinamuliak (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target.

-- ===== Part A: local Riemannian geometry in a chart (copied) =====
-- Everything in the namespace Hilbert5H1 below (coordinate metric, Christoffel symbols, geodesic
-- flow on a Banach space of paths, exponential and logarithm maps, Gauss lemma, the formula
-- dist = gnorm of log on a normal ball) is copied, with the universe of the manifold generalized
-- and the private modifiers dropped, from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8a0cedc3133701002d32a67f4a1b81446f3124f/proofs/Hilbert5.hilbert_smith_conjecture.variants.riemannian.R1.H1.lean#L14-L2649 (via LTS Wiki)
-- Credit: @mattdorman

noncomputable section

namespace Hilbert5H1

open Metric Set Filter Topology BoundedContinuousFunction intervalIntegral
open scoped RealInnerProductSpace Classical

abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/- ### Part 1: Coordinate `LocalMetric`, Christoffel symbols, and Levi-Civita compatibility -/

structure LocalMetric (n : ℕ) where
  a₀ : Euc n
  r₁ : ℝ
  hr₁ : 0 < r₁
  g : Euc n → Fin n → Fin n → ℝ
  hg_smooth : ∀ i j, ContDiffOn ℝ 3 (fun y => g y i j) (ball a₀ r₁)
  hg_symm : ∀ y ∈ ball a₀ r₁, ∀ i j, g y i j = g y j i
  hg_pos : ∀ y ∈ ball a₀ r₁, ∀ v : Euc n, v ≠ 0 →
    0 < ∑ i, ∑ j, g y i j * v.ofLp i * v.ofLp j

namespace LocalMetric

variable {n : ℕ} (M : LocalMetric n)

def e (i : Fin n) : Euc n := EuclideanSpace.single i (1 : ℝ)

def inner (y u v : Euc n) : ℝ :=
  ∑ i, ∑ j, M.g y i j * u.ofLp i * v.ofLp j

lemma inner_symm {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (u v : Euc n) :
    M.inner y u v = M.inner y v u := by
  simp only [inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [M.hg_symm y hy i j]; ring

lemma inner_pos {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) {v : Euc n} (hv : v ≠ 0) :
    0 < M.inner y v v := M.hg_pos y hy v hv

lemma inner_nonneg {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (v : Euc n) :
    0 ≤ M.inner y v v := by
  by_cases hv : v = 0
  · subst hv; simp [inner]
  · exact (M.inner_pos hy hv).le

lemma inner_add_left (y u₁ u₂ v : Euc n) :
    M.inner y (u₁ + u₂) v = M.inner y u₁ v + M.inner y u₂ v := by
  simp only [inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.add_apply]; ring

lemma inner_add_right (y u v₁ v₂ : Euc n) :
    M.inner y u (v₁ + v₂) = M.inner y u v₁ + M.inner y u v₂ := by
  simp only [inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.add_apply]; ring

lemma inner_smul_left (y : Euc n) (c : ℝ) (u v : Euc n) :
    M.inner y (c • u) v = c * M.inner y u v := by
  simp only [inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

lemma inner_smul_right (y : Euc n) (c : ℝ) (u v : Euc n) :
    M.inner y u (c • v) = c * M.inner y u v := by
  simp only [inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

lemma inner_sub_left (y u₁ u₂ v : Euc n) :
    M.inner y (u₁ - u₂) v = M.inner y u₁ v - M.inner y u₂ v := by
  rw [sub_eq_add_neg, M.inner_add_left, ← neg_one_smul ℝ u₂, M.inner_smul_left]; ring

lemma inner_sub_right (y u v₁ v₂ : Euc n) :
    M.inner y u (v₁ - v₂) = M.inner y u v₁ - M.inner y u v₂ := by
  rw [sub_eq_add_neg, M.inner_add_right, ← neg_one_smul ℝ v₂, M.inner_smul_right]; ring

lemma inner_neg_left (y u v : Euc n) : M.inner y (-u) v = -M.inner y u v := by
  rw [← neg_one_smul ℝ u, M.inner_smul_left]; ring

lemma inner_neg_right (y u v : Euc n) : M.inner y u (-v) = -M.inner y u v := by
  rw [← neg_one_smul ℝ v, M.inner_smul_right]; ring

lemma inner_zero_left (y v : Euc n) : M.inner y 0 v = 0 := by simp [inner]
lemma inner_zero_right (y u : Euc n) : M.inner y u 0 = 0 := by simp [inner]

lemma inner_sum_left {ι : Type*} (s : Finset ι) (y : Euc n) (f : ι → Euc n) (v : Euc n) :
    M.inner y (∑ k ∈ s, f k) v = ∑ k ∈ s, M.inner y (f k) v := by
  induction s using Finset.induction_on with
  | empty => simp [M.inner_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, M.inner_add_left, ih, Finset.sum_insert ha]

lemma inner_cauchy_schwarz {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (u v : Euc n) :
    (M.inner y u v) ^ 2 ≤ M.inner y u u * M.inner y v v := by
  by_cases hu : M.inner y u u = 0
  · have hu0 : u = 0 := by
      by_contra hne; linarith [M.inner_pos hy hne]
    subst hu0; simp [inner]
  · have hpos : 0 < M.inner y u u := lt_of_le_of_ne (M.inner_nonneg hy u) (Ne.symm hu)
    let c : ℝ := M.inner y u v / M.inner y u u
    have h0 := M.inner_nonneg hy (v - c • u)
    rw [M.inner_sub_left, M.inner_sub_right, M.inner_sub_right, M.inner_smul_left,
      M.inner_smul_right, M.inner_smul_left, M.inner_smul_right, M.inner_symm hy v u] at h0
    have hkey : M.inner y v v - c * M.inner y u v - (c * M.inner y u v - c * (c * M.inner y u u)) =
        (M.inner y u u * M.inner y v v - (M.inner y u v) ^ 2) / M.inner y u u := by
      simp only [c]; field_simp [hpos.ne']; ring
    rw [hkey, div_nonneg_iff] at h0
    rcases h0 with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

def gnorm (y v : Euc n) : ℝ := Real.sqrt (M.inner y v v)

lemma gnorm_nonneg (y v : Euc n) : 0 ≤ M.gnorm y v := Real.sqrt_nonneg _

lemma gnorm_sq {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (v : Euc n) :
    (M.gnorm y v) ^ 2 = M.inner y v v :=
  Real.sq_sqrt (M.inner_nonneg hy v)

lemma gnorm_zero (y : Euc n) : M.gnorm y 0 = 0 := by simp [gnorm, inner]

lemma inner_le_gnorm_mul {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (u v : Euc n) :
    |M.inner y u v| ≤ M.gnorm y u * M.gnorm y v := by
  have hsq : |M.inner y u v| ^ 2 ≤ (M.gnorm y u * M.gnorm y v) ^ 2 := by
    rw [sq_abs, mul_pow, M.gnorm_sq hy, M.gnorm_sq hy]
    exact M.inner_cauchy_schwarz hy u v
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (M.gnorm_nonneg _ _) (M.gnorm_nonneg _ _))).mp hsq

lemma exists_metric_bounds (hn : 0 < n) {r₂ : ℝ} (hr₂ : 0 < r₂) (hr₂_lt : r₂ < M.r₁) :
    ∃ m_g > 0, ∃ M_g > 0, ∃ L_g ≥ 0,
      (∀ y ∈ closedBall M.a₀ r₂, ∀ v : Euc n,
        m_g * ‖v‖ ≤ M.gnorm y v ∧ M.gnorm y v ≤ M_g * ‖v‖) ∧
      (∀ y₁ ∈ closedBall M.a₀ r₂, ∀ y₂ ∈ closedBall M.a₀ r₂, ∀ u v : Euc n,
        |M.inner y₁ u v - M.inner y₂ u v| ≤ L_g * ‖y₁ - y₂‖ * ‖u‖ * ‖v‖) := by
  have hsub : closedBall M.a₀ r₂ ⊆ ball M.a₀ M.r₁ := Metric.closedBall_subset_ball hr₂_lt
  have hK : IsCompact (closedBall M.a₀ r₂ ×ˢ sphere (0 : Euc n) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hne : (closedBall M.a₀ r₂ ×ˢ sphere (0 : Euc n) 1).Nonempty := by
    refine ⟨(M.a₀, e ⟨0, hn⟩), mem_closedBall_self hr₂.le, ?_⟩
    simp [e]
  have hcont : ContinuousOn (fun p : Euc n × Euc n => M.inner p.1 p.2 p.2)
      (closedBall M.a₀ r₂ ×ˢ sphere (0 : Euc n) 1) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    have hg : ContinuousOn (fun p : Euc n × Euc n => M.g p.1 i j) (closedBall M.a₀ r₂ ×ˢ sphere (0 : Euc n) 1) :=
      (M.hg_smooth i j).continuousOn.comp continuousOn_fst fun p hp => hsub hp.1
    have hvi : ContinuousOn (fun p : Euc n × Euc n => p.2.ofLp i) (closedBall M.a₀ r₂ ×ˢ sphere (0 : Euc n) 1) :=
      ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
    have hvj : ContinuousOn (fun p : Euc n × Euc n => p.2.ofLp j) (closedBall M.a₀ r₂ ×ˢ sphere (0 : Euc n) 1) :=
      ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
    exact (hg.mul hvi).mul hvj
  obtain ⟨p_min, hp_min_mem, hp_min⟩ := hK.exists_isMinOn hne hcont
  obtain ⟨p_max, hp_max_mem, hp_max⟩ := hK.exists_isMaxOn hne hcont
  have hmin_pos : 0 < M.inner p_min.1 p_min.2 p_min.2 := by
    have hv0 : p_min.2 ≠ 0 := by
      intro h0; have h1 : ‖p_min.2‖ = 1 := by simpa [mem_sphere] using hp_min_mem.2
      rw [h0, norm_zero] at h1; norm_num at h1
    exact M.inner_pos (hsub hp_min_mem.1) hv0
  have hmax_pos : 0 < M.inner p_max.1 p_max.2 p_max.2 := lt_of_lt_of_le hmin_pos (hp_max hp_min_mem)
  let m_g : ℝ := Real.sqrt (M.inner p_min.1 p_min.2 p_min.2)
  let M_g : ℝ := Real.sqrt (M.inner p_max.1 p_max.2 p_max.2)
  have hm_pos : 0 < m_g := Real.sqrt_pos.mpr hmin_pos
  have hM_pos : 0 < M_g := Real.sqrt_pos.mpr hmax_pos
  have hbounds : ∀ y ∈ closedBall M.a₀ r₂, ∀ v : Euc n,
      m_g * ‖v‖ ≤ M.gnorm y v ∧ M.gnorm y v ≤ M_g * ‖v‖ := by
    intro y hy v
    by_cases hv : v = 0
    · subst hv; simp [gnorm, inner]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Euc n := ‖v‖⁻¹ • v
      have hu_sph : u ∈ sphere (0 : Euc n) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hnv.ne']
      have hscale : M.inner y v v = ‖v‖ ^ 2 * M.inner y u u := by
        have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']
        conv_lhs => rw [hv_eq]
        rw [M.inner_smul_left, M.inner_smul_right]; ring
      have hlo : m_g ^ 2 ≤ M.inner y u u := by
        dsimp only [m_g]; rw [Real.sq_sqrt hmin_pos.le]
        exact isMinOn_iff.mp hp_min (y, u) ⟨hy, hu_sph⟩
      have hhi : M.inner y u u ≤ M_g ^ 2 := by
        dsimp only [M_g]; rw [Real.sq_sqrt hmax_pos.le]
        exact isMaxOn_iff.mp hp_max (y, u) ⟨hy, hu_sph⟩
      constructor
      · have hsq : (m_g * ‖v‖) ^ 2 ≤ (M.gnorm y v) ^ 2 := by
          rw [M.gnorm_sq (hsub hy), hscale, mul_pow, mul_comm (m_g ^ 2)]
          exact mul_le_mul_of_nonneg_left hlo (sq_nonneg ‖v‖)
        exact (sq_le_sq₀ (mul_nonneg hm_pos.le hnv.le) (M.gnorm_nonneg _ _)).mp hsq
      · have hsq : (M.gnorm y v) ^ 2 ≤ (M_g * ‖v‖) ^ 2 := by
          rw [M.gnorm_sq (hsub hy), hscale, mul_pow, mul_comm (M_g ^ 2)]
          exact mul_le_mul_of_nonneg_left hhi (sq_nonneg ‖v‖)
        exact (sq_le_sq₀ (M.gnorm_nonneg _ _) (mul_nonneg hM_pos.le hnv.le)).mp hsq
  -- Lipschitz bound on `g` over compact convex `closedBall M.a₀ r₂`
  have hlip_ij : ∀ i j : Fin n, ∃ L ≥ 0, ∀ y₁ ∈ closedBall M.a₀ r₂, ∀ y₂ ∈ closedBall M.a₀ r₂,
      |M.g y₁ i j - M.g y₂ i j| ≤ L * ‖y₁ - y₂‖ := by
    intro i j
    have hfd_cont : ContinuousOn (fun y => ‖fderiv ℝ (fun z => M.g z i j) y‖) (closedBall M.a₀ r₂) := by
      have hfd : ContDiffOn ℝ 2 (fun y => fderivWithin ℝ (fun z => M.g z i j) (ball M.a₀ M.r₁) y)
          (ball M.a₀ M.r₁) :=
        (M.hg_smooth i j).fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)
      have hcongr : ContinuousOn (fun y => fderiv ℝ (fun z => M.g z i j) y) (closedBall M.a₀ r₂) :=
        (hfd.congr fun y hy => (fderivWithin_of_isOpen isOpen_ball hy).symm).continuousOn.mono hsub
      exact continuous_norm.comp_continuousOn hcongr
    obtain ⟨y_m, hy_m, hmax_fd⟩ := (isCompact_closedBall M.a₀ r₂).exists_isMaxOn
      ⟨M.a₀, mem_closedBall_self hr₂.le⟩ hfd_cont
    refine ⟨‖fderiv ℝ (fun z => M.g z i j) y_m‖, norm_nonneg _, fun y₁ hy₁ y₂ hy₂ => ?_⟩
    have hderiv : ∀ y ∈ closedBall M.a₀ r₂,
        HasFDerivWithinAt (fun z => M.g z i j) (fderiv ℝ (fun z => M.g z i j) y) (closedBall M.a₀ r₂) y :=
      fun y hy =>
        (((M.hg_smooth i j).contDiffAt (isOpen_ball.mem_nhds (hsub hy))).differentiableAt (by decide)).hasFDerivAt.hasFDerivWithinAt
    have hbd : ∀ y ∈ closedBall M.a₀ r₂, ‖fderiv ℝ (fun z => M.g z i j) y‖ ≤ ‖fderiv ℝ (fun z => M.g z i j) y_m‖ :=
      fun y hy => hmax_fd hy
    simpa [Real.norm_eq_abs] using
      (convex_closedBall M.a₀ r₂).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbd hy₂ hy₁
  choose Lij hLij_nn hLij_bd using hlip_ij
  let L_g : ℝ := ∑ i : Fin n, ∑ j : Fin n, Lij i j
  have hLg_nn : 0 ≤ L_g := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hLij_nn i j
  refine ⟨m_g, hm_pos, M_g, hM_pos, L_g, hLg_nn, hbounds, fun y₁ hy₁ y₂ hy₂ u v => ?_⟩
  have hdiff : M.inner y₁ u v - M.inner y₂ u v =
      ∑ i, ∑ j, (M.g y₁ i j - M.g y₂ i j) * u.ofLp i * v.ofLp j := by
    simp only [inner, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ i, ∑ j, (M.g y₁ i j - M.g y₂ i j) * u.ofLp i * v.ofLp j|
      ≤ ∑ i, |∑ j, (M.g y₁ i j - M.g y₂ i j) * u.ofLp i * v.ofLp j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |(M.g y₁ i j - M.g y₂ i j) * u.ofLp i * v.ofLp j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, (Lij i j * ‖y₁ - y₂‖) * ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have hui : |u.ofLp i| ≤ ‖u‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
        have hvj : |v.ofLp j| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
        exact mul_le_mul (mul_le_mul (hLij_bd i j y₁ hy₁ y₂ hy₂) hui (abs_nonneg _)
          (mul_nonneg (hLij_nn i j) (norm_nonneg _))) hvj (abs_nonneg _)
          (mul_nonneg (mul_nonneg (hLij_nn i j) (norm_nonneg _)) (norm_nonneg _))
    _ = L_g * ‖y₁ - y₂‖ * ‖u‖ * ‖v‖ := by
        simp only [L_g, Finset.sum_mul]

def mat (y : Euc n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of (M.g y)

lemma mat_det_ne_zero {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) :
    (M.mat y).det ≠ 0 := by
  intro hdet
  have hker : ∃ v : Fin n → ℝ, v ≠ 0 ∧ (M.mat y).mulVec v = 0 := by
    by_contra h
    push Not at h
    have hinj : Function.Injective (Matrix.toLin' (M.mat y)) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      by_contra hv0
      exact h v hv0 hv
    have hbij : Function.Bijective (Matrix.toLin' (M.mat y)) :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let hlin := LinearEquiv.ofBijective _ hbij
    have hcomp : (Matrix.toLin' (M.mat y)).comp hlin.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => hlin.apply_symm_apply v
    have h1 := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, LinearMap.det_id, LinearMap.det_toLin', hdet, zero_mul] at h1
    exact zero_ne_one h1
  rcases hker with ⟨v, hv0, hmul⟩
  let u : Euc n := WithLp.toLp 2 v
  have hu0 : u ≠ 0 := fun h => hv0 (congrArg WithLp.ofLp h)
  have hpos := M.inner_pos hy hu0
  have hzero : M.inner y u u = 0 := by
    change ∑ i, ∑ j, M.g y i j * v i * v j = 0
    have h1 : ∀ i, ∑ j, M.g y i j * v j = 0 := fun i => congrFun hmul i
    calc ∑ i, ∑ j, M.g y i j * v i * v j
        = ∑ i, v i * (∑ j, M.g y i j * v j) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [h1]
  linarith

def matInv (y : Euc n) : Matrix (Fin n) (Fin n) ℝ := (M.mat y)⁻¹

lemma mat_mul_inv {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (i j : Fin n) :
    ∑ k, M.g y i k * M.matInv y k j = if i = j then 1 else 0 := by
  have h := Matrix.mul_nonsing_inv (M.mat y) (M.mat_det_ne_zero hy).isUnit
  have hij := congrFun (congrFun h i) j
  simpa [Matrix.mul_apply, mat, matInv, Matrix.one_apply] using hij

lemma contDiffOn_finset_prod {ι : Type*} {s : Finset ι} {k : ℕ}
    {f : ι → Euc n → ℝ} {S : Set (Euc n)}
    (hf : ∀ i ∈ s, ContDiffOn ℝ k (f i) S) :
    ContDiffOn ℝ k (fun y => ∏ i ∈ s, f i y) S := by
  induction s using Finset.induction_on with
  | empty => simpa using contDiffOn_const
  | insert a s ha ih =>
    have heq : (fun y => ∏ i ∈ insert a s, f i y) = fun y => f a y * ∏ i ∈ s, f i y := by
      ext y; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma det_contDiffOn {k : ℕ} (A : Euc n → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, ContDiffOn ℝ k (fun y => A y i j) (ball M.a₀ M.r₁)) :
    ContDiffOn ℝ k (fun y => (A y).det) (ball M.a₀ M.r₁) := by
  have heq : (fun y => (A y).det) = fun y => ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, A y (σ i) i := by
    ext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.mul contDiffOn_const ?_
  exact contDiffOn_finset_prod fun i _ => hA (σ i) i

lemma matInv_contDiffOn (l k : Fin n) :
    ContDiffOn ℝ 3 (fun y => M.matInv y l k) (ball M.a₀ M.r₁) := by
  have hdet : ContDiffOn ℝ 3 (fun y => (M.mat y).det) (ball M.a₀ M.r₁) :=
    M.det_contDiffOn M.mat M.hg_smooth
  have hadj : ContDiffOn ℝ 3 (fun y => (M.mat y).adjugate l k) (ball M.a₀ M.r₁) := by
    have heq : (fun y => (M.mat y).adjugate l k) =
        fun y => ((M.mat y).updateRow k (Pi.single l (1 : ℝ))).det := by
      ext y; exact Matrix.adjugate_apply (M.mat y) l k
    rw [heq]
    refine M.det_contDiffOn _ fun i j => ?_
    by_cases hik : i = k
    · subst hik; simp [Matrix.updateRow_self]; exact contDiffOn_const
    · simp [Matrix.updateRow_ne hik]; exact M.hg_smooth i j
  have hinv_eq : (fun y => M.matInv y l k) = fun y => (M.mat y).det⁻¹ * (M.mat y).adjugate l k := by
    ext y; simp [matInv, Matrix.inv_def]
  rw [hinv_eq]
  exact (hdet.inv fun y hy => M.mat_det_ne_zero hy).mul hadj

def dg (y : Euc n) (k i j : Fin n) : ℝ :=
  fderiv ℝ (fun z => M.g z i j) y (e k)

lemma dg_contDiffOn (k i j : Fin n) :
    ContDiffOn ℝ 2 (fun y => M.dg y k i j) (ball M.a₀ M.r₁) := by
  have hfd : ContDiffOn ℝ 2 (fun y => fderivWithin ℝ (fun z => M.g z i j) (ball M.a₀ M.r₁) y)
      (ball M.a₀ M.r₁) :=
    (M.hg_smooth i j).fderivWithin isOpen_ball.uniqueDiffOn (by norm_num)
  have hcongr : ContDiffOn ℝ 2 (fun y => fderiv ℝ (fun z => M.g z i j) y) (ball M.a₀ M.r₁) :=
    hfd.congr fun y hy => (fderivWithin_of_isOpen isOpen_ball hy).symm
  exact (ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp_contDiffOn hcongr

lemma dg_symm {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (k i j : Fin n) :
    M.dg y k i j = M.dg y k j i := by
  have heq : (fun z => M.g z i j) =ᶠ[𝓝 y] (fun z => M.g z j i) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz using M.hg_symm z hz i j
  simp only [dg, heq.fderiv_eq]

lemma fderiv_g_apply {y : Euc n} (i j : Fin n) (u : Euc n) :
    fderiv ℝ (fun z => M.g z i j) y u = ∑ k, M.dg y k i j * u.ofLp k := by
  have hu : u = ∑ k, u.ofLp k • e k := by
    ext m; simp [e, Pi.single_apply]
  conv_lhs => rw [hu]
  simp only [map_sum, map_smul, smul_eq_mul, dg, mul_comm]

def Γ (y : Euc n) (l i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ k, M.matInv y l k * (M.dg y i j k + M.dg y j i k - M.dg y k i j)

lemma Γ_symm {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (l i j : Fin n) :
    M.Γ y l i j = M.Γ y l j i := by
  simp only [Γ]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [M.dg_symm hy k i j]; ring

lemma Γ_contDiffOn (l i j : Fin n) :
    ContDiffOn ℝ 2 (fun y => M.Γ y l i j) (ball M.a₀ M.r₁) := by
  refine ContDiffOn.mul contDiffOn_const (ContDiffOn.sum fun k _ => ContDiffOn.mul ?_ ?_)
  · exact (M.matInv_contDiffOn l k).of_le (by norm_num)
  · exact ((M.dg_contDiffOn i j k).add (M.dg_contDiffOn j i k)).sub (M.dg_contDiffOn k i j)

def ΓVec (y u v : Euc n) : Euc n :=
  WithLp.toLp 2 (fun l => ∑ i, ∑ j, M.Γ y l i j * u.ofLp i * v.ofLp j)

lemma ΓVec_symm {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (u v : Euc n) :
    M.ΓVec y u v = M.ΓVec y v u := by
  ext l
  simp only [ΓVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [M.Γ_symm hy l i j]; ring

lemma ΓVec_smul (y : Euc n) (c : ℝ) (u v : Euc n) :
    M.ΓVec y (c • u) (c • v) = (c * c) • M.ΓVec y u v := by
  ext l
  simp only [ΓVec, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma ΓVec_neg (y u v : Euc n) : M.ΓVec y (-u) (-v) = M.ΓVec y u v := by
  rw [← neg_one_smul ℝ u, ← neg_one_smul ℝ v, M.ΓVec_smul]; simp

lemma inner_ΓVec {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (u v w : Euc n) :
    M.inner y (M.ΓVec y u v) w =
      (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ m, (M.dg y i j m + M.dg y j i m - M.dg y m i j) *
        u.ofLp i * v.ofLp j * w.ofLp m := by
  simp only [inner, ΓVec]
  have h1 : ∀ m, ∑ l, M.g y l m * (∑ i, ∑ j, M.Γ y l i j * u.ofLp i * v.ofLp j) =
      (1 / 2 : ℝ) * ∑ i, ∑ j, (M.dg y i j m + M.dg y j i m - M.dg y m i j) *
        u.ofLp i * v.ofLp j := by
    intro m
    calc ∑ l, M.g y l m * (∑ i, ∑ j, M.Γ y l i j * u.ofLp i * v.ofLp j)
        = ∑ i, ∑ j, (∑ l, M.g y l m * M.Γ y l i j) * u.ofLp i * v.ofLp j := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
      _ = (1 / 2 : ℝ) * ∑ i, ∑ j, (M.dg y i j m + M.dg y j i m - M.dg y m i j) *
            u.ofLp i * v.ofLp j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hcol : ∑ l, M.g y l m * M.Γ y l i j =
                (1 / 2 : ℝ) * (M.dg y i j m + M.dg y j i m - M.dg y m i j) := by
              simp only [Γ]
              calc ∑ l, M.g y l m * ((1 / 2 : ℝ) * ∑ k, M.matInv y l k *
                      (M.dg y i j k + M.dg y j i k - M.dg y k i j))
                  = (1 / 2 : ℝ) * ∑ k, (∑ l, M.g y m l * M.matInv y l k) *
                      (M.dg y i j k + M.dg y j i k - M.dg y k i j) := by
                        simp_rw [Finset.mul_sum, Finset.sum_mul]
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun k _ => ?_
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun l _ => ?_
                        rw [M.hg_symm y hy l m]; ring
                _ = (1 / 2 : ℝ) * (M.dg y i j m + M.dg y j i m - M.dg y m i j) := by
                      congr 1; simp_rw [M.mat_mul_inv hy]; simp
            rw [hcol]; ring
  calc ∑ l, ∑ m, M.g y l m * (∑ i, ∑ j, M.Γ y l i j * u.ofLp i * v.ofLp j) * w.ofLp m
      = ∑ m, (∑ l, M.g y l m * (∑ i, ∑ j, M.Γ y l i j * u.ofLp i * v.ofLp j)) * w.ofLp m := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
    _ = ∑ m, ((1 / 2 : ℝ) * ∑ i, ∑ j, (M.dg y i j m + M.dg y j i m - M.dg y m i j) *
          u.ofLp i * v.ofLp j) * w.ofLp m := by
          refine Finset.sum_congr rfl fun m _ => by rw [h1 m]
    _ = (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ m, (M.dg y i j m + M.dg y j i m - M.dg y m i j) *
          u.ofLp i * v.ofLp j * w.ofLp m := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring

lemma dG_eq_ΓVec {y : Euc n} (hy : y ∈ ball M.a₀ M.r₁) (u v w : Euc n) :
    ∑ i, ∑ j, (fderiv ℝ (fun z => M.g z i j) y u) * v.ofLp i * w.ofLp j =
      M.inner y (M.ΓVec y u v) w + M.inner y v (M.ΓVec y u w) := by
  rw [M.inner_symm hy v (M.ΓVec y u w), M.inner_ΓVec hy u v w, M.inner_ΓVec hy u w v]
  have hswap : ∑ i, ∑ j, ∑ m, (M.dg y i j m + M.dg y j i m - M.dg y m i j) *
        u.ofLp i * w.ofLp j * v.ofLp m =
      ∑ i, ∑ j, ∑ m, (M.dg y i m j + M.dg y m i j - M.dg y j i m) *
        u.ofLp i * v.ofLp j * w.ofLp m := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => by ring
  rw [hswap]
  have hrhs : (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ m, (M.dg y i j m + M.dg y j i m - M.dg y m i j) *
        u.ofLp i * v.ofLp j * w.ofLp m +
      (1 / 2 : ℝ) * ∑ i, ∑ j, ∑ m, (M.dg y i m j + M.dg y m i j - M.dg y j i m) *
        u.ofLp i * v.ofLp j * w.ofLp m =
      ∑ i, ∑ j, ∑ m, M.dg y i j m * u.ofLp i * v.ofLp j * w.ofLp m := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [M.dg_symm hy i m j]; ring
  rw [hrhs]
  simp_rw [M.fderiv_g_apply, Finset.sum_mul]
  calc ∑ i, ∑ j, ∑ k, M.dg y k i j * u.ofLp k * v.ofLp i * w.ofLp j
      = ∑ i, ∑ k, ∑ j, M.dg y k i j * u.ofLp k * v.ofLp i * w.ofLp j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, M.dg y k i j * u.ofLp k * v.ofLp i * w.ofLp j :=
          Finset.sum_comm

/-- Levi-Civita metric compatibility along any differentiable curve `(γ, u, v)`. -/
lemma hasDerivAt_inner {γ u v : ℝ → Euc n} {t : ℝ} {γ' u' v' : Euc n}
    (hγm : γ t ∈ ball M.a₀ M.r₁)
    (hγ : HasDerivAt γ γ' t) (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => M.inner (γ s) (u s) (v s))
      (M.inner (γ t) (u' + M.ΓVec (γ t) γ' (u t)) (v t) +
       M.inner (γ t) (u t) (v' + M.ΓVec (γ t) γ' (v t))) t := by
  have hcoord : ∀ i : Fin n, HasDerivAt (fun s => (u s).ofLp i) (u'.ofLp i) t :=
    fun i => by simpa [Function.comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hu
  have hcoordv : ∀ j : Fin n, HasDerivAt (fun s => (v s).ofLp j) (v'.ofLp j) t :=
    fun j => by simpa [Function.comp_def] using (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt t hv
  have hterm : ∀ i j : Fin n,
      HasDerivAt (fun s => M.g (γ s) i j * (u s).ofLp i * (v s).ofLp j)
        ((fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j +
          M.g (γ t) i j * u'.ofLp i * (v t).ofLp j +
          M.g (γ t) i j * (u t).ofLp i * v'.ofLp j) t := by
    intro i j
    have hg_diff : HasFDerivAt (fun z => M.g z i j) (fderiv ℝ (fun z => M.g z i j) (γ t)) (γ t) :=
      ((M.hg_smooth i j).contDiffAt (isOpen_ball.mem_nhds hγm)).differentiableAt (by decide)
        |>.hasFDerivAt
    have hg_t : HasDerivAt (fun s => M.g (γ s) i j) (fderiv ℝ (fun z => M.g z i j) (γ t) γ') t :=
      hg_diff.comp_hasDerivAt t hγ
    have hprod := (hg_t.mul (hcoord i)).mul (hcoordv j)
    have hval : ((fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i +
        M.g (γ t) i j * u'.ofLp i) * (v t).ofLp j +
        M.g (γ t) i j * (u t).ofLp i * v'.ofLp j =
      (fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j +
        M.g (γ t) i j * u'.ofLp i * (v t).ofLp j +
        M.g (γ t) i j * (u t).ofLp i * v'.ofLp j := by ring
    exact hval ▸ hprod
  have hsum : HasDerivAt (fun s => M.inner (γ s) (u s) (v s))
      (∑ i, ∑ j, ((fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j +
          M.g (γ t) i j * u'.ofLp i * (v t).ofLp j +
          M.g (γ t) i j * (u t).ofLp i * v'.ofLp j)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hterm i j
  convert hsum using 1
  rw [M.inner_add_left, M.inner_add_right]
  have hsplit : ∑ i, ∑ j, ((fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j +
        M.g (γ t) i j * u'.ofLp i * (v t).ofLp j +
        M.g (γ t) i j * (u t).ofLp i * v'.ofLp j) =
      (∑ i, ∑ j, (fderiv ℝ (fun z => M.g z i j) (γ t) γ') * (u t).ofLp i * (v t).ofLp j) +
      M.inner (γ t) u' (v t) + M.inner (γ t) (u t) v' := by
    simp only [inner, ← Finset.sum_add_distrib]
  rw [hsplit, M.dG_eq_ΓVec hγm γ' (u t) (v t)]
  ring

end LocalMetric

/- ### Part 2: Geodesic ODE via Inverse Function Theorem on `I01 →ᵇ (Euc n × Euc n)` -/

section GeodesicFlow

variable {n : ℕ}

abbrev I01 := Set.Icc (0 : ℝ) 1
abbrev PathOne (n : ℕ) := I01 →ᵇ Euc n
abbrev PathPair (n : ℕ) := I01 →ᵇ (Euc n × Euc n)

def proj01 (t : ℝ) : I01 := Set.projIcc 0 1 zero_le_one t

lemma continuous_proj01 : Continuous proj01 :=
  continuous_projIcc (h := zero_le_one)

def intFun (f : PathOne n) (t : ℝ) : Euc n :=
  ∫ s in (0 : ℝ)..t, f (proj01 s)

lemma intFun_hasDerivAt (f : PathOne n) (t : ℝ) :
    HasDerivAt (intFun f) (f (proj01 t)) t := by
  have hc : Continuous (fun s : ℝ => f (proj01 s)) := f.continuous.comp continuous_proj01
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

def intOp : PathOne n →L[ℝ] PathOne n :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        mkOfCompact ⟨fun t => intFun f t.1,
          (continuous_iff_continuousAt.mpr fun s => (intFun_hasDerivAt f s).continuousAt).comp
            continuous_subtype_val⟩
      map_add' := fun f g => BoundedContinuousFunction.ext fun t => by
        have hf : Continuous (fun s : ℝ => f (proj01 s)) := f.continuous.comp continuous_proj01
        have hg : Continuous (fun s : ℝ => g (proj01 s)) := g.continuous.comp continuous_proj01
        exact intervalIntegral.integral_add (hf.intervalIntegrable 0 t.1) (hg.intervalIntegrable 0 t.1)
      map_smul' := fun c f => BoundedContinuousFunction.ext fun t => by
        exact intervalIntegral.integral_smul c (fun s : ℝ => f (proj01 s)) }
    1 (fun f => by
      change ‖mkOfCompact (⟨fun t : I01 => intFun f t.1, _⟩ : C(I01, Euc n))‖ ≤ 1 * ‖f‖
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro t
      have hle : ∀ s ∈ Set.uIoc (0 : ℝ) t.1, ‖f (proj01 s)‖ ≤ ‖f‖ :=
        fun s _ => BoundedContinuousFunction.norm_coe_le_norm f (proj01 s)
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hle
      have h2 : |t.1 - 0| ≤ 1 := by
        rw [sub_zero, abs_of_nonneg t.2.1]; exact t.2.2
      calc ‖intFun f t.1‖ ≤ ‖f‖ * |t.1 - 0| := h1
        _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg f)
        _ = ‖f‖ := mul_one _)

lemma intOp_apply (f : PathOne n) (t : I01) :
    intOp f t = intFun f t.1 := rfl

lemma intOp_apply_zero (f : PathOne n) :
    intOp f ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by
  simp [intOp_apply, intFun]

def proj1L : PathPair n →L[ℝ] PathOne n :=
  LinearMap.mkContinuous
    { toFun := fun z => mkOfCompact ⟨fun t => (z t).1, continuous_fst.comp z.continuous⟩
      map_add' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
    1 (fun z => by
      change ‖mkOfCompact (⟨fun t : I01 => (z t).1, _⟩ : C(I01, Euc n))‖ ≤ 1 * ‖z‖
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg z)]
      intro t
      exact (norm_fst_le (z t)).trans (BoundedContinuousFunction.norm_coe_le_norm z t))

def proj2L : PathPair n →L[ℝ] PathOne n :=
  LinearMap.mkContinuous
    { toFun := fun z => mkOfCompact ⟨fun t => (z t).2, continuous_snd.comp z.continuous⟩
      map_add' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
    1 (fun z => by
      change ‖mkOfCompact (⟨fun t : I01 => (z t).2, _⟩ : C(I01, Euc n))‖ ≤ 1 * ‖z‖
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg z)]
      intro t
      exact (norm_snd_le (z t)).trans (BoundedContinuousFunction.norm_coe_le_norm z t))

def pairL : PathOne n × PathOne n →L[ℝ] PathPair n :=
  LinearMap.mkContinuous
    { toFun := fun p => mkOfCompact ⟨fun t => (p.1 t, p.2 t), p.1.continuous.prodMk p.2.continuous⟩
      map_add' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
    1 (fun p => by
      change ‖mkOfCompact (⟨fun t : I01 => (p.1 t, p.2 t), _⟩ : C(I01, Euc n × Euc n))‖ ≤ 1 * ‖p‖
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg p)]
      intro t
      exact max_le ((BoundedContinuousFunction.norm_coe_le_norm p.1 t).trans (le_max_left _ _))
        ((BoundedContinuousFunction.norm_coe_le_norm p.2 t).trans (le_max_right _ _)))

def constPairL : Euc n × Euc n →L[ℝ] PathPair n :=
  LinearMap.mkContinuous
    { toFun := fun p => BoundedContinuousFunction.const I01 p
      map_add' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl
      map_smul' := fun _ _ => BoundedContinuousFunction.ext fun _ => rfl }
    1 (fun p => by
      change ‖BoundedContinuousFunction.const I01 p‖ ≤ 1 * ‖p‖
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg p)]
      intro _; exact le_rfl)

def evalAtL (t : I01) : PathPair n →L[ℝ] Euc n × Euc n :=
  LinearMap.mkContinuous
    { toFun := fun z => z t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun z => by rw [one_mul]; exact BoundedContinuousFunction.norm_coe_le_norm z t)

def dpsi0Equiv : PathPair n ≃L[ℝ] PathPair n :=
  { toLinearEquiv :=
      { toFun := fun h => pairL (proj1L h - intOp (proj2L h), proj2L h)
        invFun := fun h => pairL (proj1L h + intOp (proj2L h), proj2L h)
        map_add' := fun h₁ h₂ => BoundedContinuousFunction.ext fun t => by
          apply Prod.ext
          · change (h₁ t).1 + (h₂ t).1 - intOp (proj2L h₁ + proj2L h₂) t =
              ((h₁ t).1 - intOp (proj2L h₁) t) + ((h₂ t).1 - intOp (proj2L h₂) t)
            rw [map_add]; simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]; abel
          · rfl
        map_smul' := fun c h => BoundedContinuousFunction.ext fun t => by
          apply Prod.ext
          · change c • (h t).1 - intOp (c • proj2L h) t = c • ((h t).1 - intOp (proj2L h) t)
            rw [map_smul]; simp only [BoundedContinuousFunction.coe_smul, smul_sub]
          · rfl
        left_inv := fun h => BoundedContinuousFunction.ext fun t => by
          apply Prod.ext
          · change (h t).1 - intOp (proj2L h) t + intOp (proj2L h) t = (h t).1
            abel
          · rfl
        right_inv := fun h => BoundedContinuousFunction.ext fun t => by
          apply Prod.ext
          · change (h t).1 + intOp (proj2L h) t - intOp (proj2L h) t = (h t).1
            abel
          · rfl }
    continuous_toFun :=
      (pairL.comp ((proj1L - intOp.comp proj2L).prod proj2L)).continuous
    continuous_invFun :=
      (pairL.comp ((proj1L + intOp.comp proj2L).prod proj2L)).continuous }

namespace LocalMetric

variable (M : LocalMetric n)

def quadF (x : Euc n × Euc n) : Euc n := M.ΓVec x.1 x.2 x.2

lemma quadF_contDiffOn : ContDiffOn ℝ 2 M.quadF (ball M.a₀ M.r₁ ×ˢ univ) := by
  have hpi : ContDiffOn ℝ 2 (fun x : Euc n × Euc n =>
      fun l : Fin n => ∑ i, ∑ j, M.Γ x.1 l i j * x.2.ofLp i * x.2.ofLp j) (ball M.a₀ M.r₁ ×ˢ univ) := by
    rw [contDiffOn_pi]
    intro l
    refine ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_
    have hΓ : ContDiffOn ℝ 2 (fun x : Euc n × Euc n => M.Γ x.1 l i j) (ball M.a₀ M.r₁ ×ˢ univ) :=
      (M.Γ_contDiffOn l i j).comp contDiffOn_fst (fun x hx => hx.1)
    have hvi : ContDiffOn ℝ 2 (fun x : Euc n × Euc n => x.2.ofLp i) (ball M.a₀ M.r₁ ×ˢ univ) := by
      let piL : Euc n →L[ℝ] ℝ := EuclideanSpace.proj i
      exact (piL.contDiff.comp contDiff_snd).contDiffOn
    have hvj : ContDiffOn ℝ 2 (fun x : Euc n × Euc n => x.2.ofLp j) (ball M.a₀ M.r₁ ×ˢ univ) := by
      let pjL : Euc n →L[ℝ] ℝ := EuclideanSpace.proj j
      exact (pjL.contDiff.comp contDiff_snd).contDiffOn
    exact (hΓ.mul hvi).mul hvj
  exact ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv.contDiff).comp_contDiffOn hpi

def dquadF (x : Euc n × Euc n) : (Euc n × Euc n) →L[ℝ] Euc n :=
  fderiv ℝ M.quadF x

lemma dquadF_continuousOn : ContinuousOn M.dquadF (ball M.a₀ M.r₁ ×ˢ univ) := by
  have hopen : IsOpen (ball M.a₀ M.r₁ ×ˢ (univ : Set (Euc n))) := isOpen_ball.prod isOpen_univ
  have hfd : ContDiffOn ℝ 1 (fun x => fderivWithin ℝ M.quadF (ball M.a₀ M.r₁ ×ˢ univ) x)
      (ball M.a₀ M.r₁ ×ˢ univ) :=
    M.quadF_contDiffOn.fderivWithin hopen.uniqueDiffOn (by norm_num)
  have hcongr : ContDiffOn ℝ 1 M.dquadF (ball M.a₀ M.r₁ ×ˢ univ) :=
    hfd.congr fun x hx => (fderivWithin_of_isOpen hopen hx).symm
  exact hcongr.continuousOn

lemma dquadF_zero (p : Euc n) (hp : p ∈ ball M.a₀ M.r₁) :
    M.dquadF (p, 0) = 0 := by
  have hdist : 0 < M.r₁ - dist p M.a₀ := sub_pos.mpr hp
  set ρ : ℝ := (M.r₁ - dist p M.a₀) / 2 with hρ_def
  have hρ : 0 < ρ := half_pos hdist
  have hKsub : closedBall p ρ ⊆ ball M.a₀ M.r₁ := fun y hy => by
    show dist y M.a₀ < M.r₁
    have h1 : dist y p ≤ ρ := hy
    linarith [dist_triangle y p M.a₀, hρ_def]
  have hΓ_bd : ∀ l i j : Fin n, ∃ C ≥ 0, ∀ y ∈ closedBall p ρ, |M.Γ y l i j| ≤ C := by
    intro l i j
    have hc : ContinuousOn (fun y => |M.Γ y l i j|) (closedBall p ρ) :=
      continuous_abs.comp_continuousOn ((M.Γ_contDiffOn l i j).continuousOn.mono hKsub)
    obtain ⟨y₀, _, hmax⟩ := (isCompact_closedBall p ρ).exists_isMaxOn ⟨p, mem_closedBall_self hρ.le⟩ hc
    exact ⟨|M.Γ y₀ l i j|, abs_nonneg _, fun y hy => hmax hy⟩
  choose CΓ hCΓ_nn hCΓ_bd using hΓ_bd
  let K : ℝ := ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n, CΓ l i j
  have hK_nn : 0 ≤ K :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hCΓ_nn l i j
  have hquad_le : ∀ y ∈ closedBall p ρ, ∀ w : Euc n, ‖M.quadF (y, w)‖ ≤ K * ‖w‖ ^ 2 := by
    intro y hy w
    have hcoord : ∀ l : Fin n, |(M.quadF (y, w)).ofLp l| ≤ (∑ i, ∑ j, CΓ l i j) * ‖w‖ ^ 2 := by
      intro l
      change |∑ i, ∑ j, M.Γ y l i j * w.ofLp i * w.ofLp j| ≤ _
      calc |∑ i, ∑ j, M.Γ y l i j * w.ofLp i * w.ofLp j|
          ≤ ∑ i, |∑ j, M.Γ y l i j * w.ofLp i * w.ofLp j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, |M.Γ y l i j * w.ofLp i * w.ofLp j| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i, ∑ j, CΓ l i j * ‖w‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, sq]
            have hwi : |w.ofLp i| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i
            have hwj : |w.ofLp j| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w j
            have h1 := mul_le_mul (hCΓ_bd l i j y hy) hwi (abs_nonneg _) (hCΓ_nn l i j)
            have h2 := mul_le_mul h1 hwj (abs_nonneg _) (mul_nonneg (hCΓ_nn l i j) (norm_nonneg _))
            linarith
        _ = (∑ i, ∑ j, CΓ l i j) * ‖w‖ ^ 2 := by simp only [Finset.sum_mul]
    have hvec_exp : M.quadF (y, w) = ∑ l : Fin n, (M.quadF (y, w)).ofLp l • e l := by
      ext m; simp [e, Pi.single_apply]
    calc ‖M.quadF (y, w)‖
        = ‖∑ l : Fin n, (M.quadF (y, w)).ofLp l • e l‖ := congrArg norm hvec_exp
      _ ≤ ∑ l : Fin n, ‖(M.quadF (y, w)).ofLp l • e l‖ := norm_sum_le _ _
      _ = ∑ l : Fin n, |(M.quadF (y, w)).ofLp l| := by simp [e, norm_smul]
      _ ≤ ∑ l : Fin n, (∑ i, ∑ j, CΓ l i j) * ‖w‖ ^ 2 := Finset.sum_le_sum fun l _ => hcoord l
      _ = K * ‖w‖ ^ 2 := by simp only [K, Finset.sum_mul]
  have hfd0 : HasFDerivAt M.quadF (0 : (Euc n × Euc n) →L[ℝ] Euc n) (p, 0) := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    let δ : ℝ := min ρ (c / (K + 1))
    have hδ : 0 < δ := lt_min hρ (div_pos hc (by linarith))
    filter_upwards [ball_mem_nhds (p, (0 : Euc n)) hδ] with x hx
    have hx1 : x.1 ∈ closedBall p ρ := by
      have h1 : dist x.1 p ≤ dist x (p, (0 : Euc n)) := by
        simpa [dist_eq_norm] using norm_fst_le (x - (p, (0 : Euc n)))
      exact h1.trans (hx.le.trans (min_le_left _ _))
    have hx2 : ‖x.2‖ ≤ ‖x - (p, (0 : Euc n))‖ := by
      simpa using norm_snd_le (x - (p, (0 : Euc n)))
    have hx_norm : ‖x - (p, (0 : Euc n))‖ ≤ c / (K + 1) := by
      simpa [dist_eq_norm] using hx.le.trans (min_le_right _ _)
    have hq0 : M.quadF (p, 0) = 0 := by ext l; simp [quadF, ΓVec]
    rw [hq0, sub_zero, zero_apply, sub_zero]
    calc ‖M.quadF x‖
        ≤ K * ‖x.2‖ ^ 2 := hquad_le x.1 hx1 x.2
      _ ≤ K * ‖x - (p, (0 : Euc n))‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx2 2) hK_nn
      _ = (K * ‖x - (p, (0 : Euc n))‖) * ‖x - (p, (0 : Euc n))‖ := by ring
      _ ≤ c * ‖x - (p, (0 : Euc n))‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc K * ‖x - (p, (0 : Euc n))‖
              ≤ K * (c / (K + 1)) := mul_le_mul_of_nonneg_left hx_norm hK_nn
            _ ≤ (K + 1) * (c / (K + 1)) := mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc.le (by linarith))
            _ = c := mul_div_cancel₀ c (by linarith)
  exact hfd0.fderiv

def U_V : Set (PathPair n) := {z | ∀ t : I01, (z t).1 ∈ ball M.a₀ M.r₁}

lemma isOpen_U_V : IsOpen M.U_V := by
  rw [Metric.isOpen_iff]
  intro z hz
  have hcomp : IsCompact (Set.univ : Set I01) := isCompact_univ
  have hcont : ContinuousOn (fun t : I01 => M.r₁ - dist (z t).1 M.a₀) univ :=
    (continuous_const.sub ((continuous_fst.comp z.continuous).dist continuous_const)).continuousOn
  obtain ⟨t₀, _, ht₀⟩ := hcomp.exists_isMinOn ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, trivial⟩ hcont
  have hpos : 0 < M.r₁ - dist (z t₀).1 M.a₀ := sub_pos.mpr (hz t₀)
  refine ⟨M.r₁ - dist (z t₀).1 M.a₀, hpos, fun w hw t => ?_⟩
  have h1 : dist (w t).1 (z t).1 < M.r₁ - dist (z t₀).1 M.a₀ :=
    calc dist (w t).1 (z t).1 ≤ dist (w t) (z t) := by
            simpa [dist_eq_norm] using norm_fst_le (w t - z t)
      _ ≤ dist w z := BoundedContinuousFunction.dist_coe_le_dist t
      _ < M.r₁ - dist (z t₀).1 M.a₀ := hw
  have h2 : M.r₁ - dist (z t₀).1 M.a₀ ≤ M.r₁ - dist (z t).1 M.a₀ := ht₀ trivial
  have htri : dist (w t).1 M.a₀ ≤ dist (w t).1 (z t).1 + dist (z t).1 M.a₀ := dist_triangle _ _ _
  show dist (w t).1 M.a₀ < M.r₁
  linarith

def quadOp (z : PathPair n) : PathOne n :=
  if h : Continuous (fun t : I01 => M.quadF (z t)) then mkOfCompact ⟨_, h⟩ else 0

lemma quadOp_apply {z : PathPair n} (hz : z ∈ M.U_V) (t : I01) :
    M.quadOp z t = M.quadF (z t) := by
  have hc : Continuous (fun s : I01 => M.quadF (z s)) :=
    M.quadF_contDiffOn.continuousOn.comp_continuous z.continuous fun s => ⟨hz s, trivial⟩
  simp [quadOp, hc]

def dquadOp (z : PathPair n) : PathPair n →L[ℝ] PathOne n :=
  if h : Continuous (fun t : I01 => M.dquadF (z t)) then
    let C : ℝ := ‖mkOfCompact (⟨fun t : I01 => M.dquadF (z t), h⟩ : C(I01, (Euc n × Euc n) →L[ℝ] Euc n))‖
    LinearMap.mkContinuous
      { toFun := fun u =>
          mkOfCompact ⟨fun t => M.dquadF (z t) (u t), h.clm_apply u.continuous⟩
        map_add' := fun u₁ u₂ => BoundedContinuousFunction.ext fun t => map_add (M.dquadF (z t)) (u₁ t) (u₂ t)
        map_smul' := fun c u => BoundedContinuousFunction.ext fun t => map_smul (M.dquadF (z t)) c (u t) }
      C (fun u => by
        change ‖mkOfCompact (⟨fun t : I01 => M.dquadF (z t) (u t), _⟩ : C(I01, Euc n))‖ ≤ C * ‖u‖
        have hC0 : 0 ≤ C := norm_nonneg (mkOfCompact (⟨fun s : I01 => M.dquadF (z s), h⟩ : C(I01, _)))
        refine (BoundedContinuousFunction.norm_le (mul_nonneg hC0 (norm_nonneg u))).mpr ?_
        intro t
        have h1 : ‖M.dquadF (z t)‖ ≤ C :=
          BoundedContinuousFunction.norm_coe_le_norm
            (mkOfCompact (⟨fun s : I01 => M.dquadF (z s), h⟩ : C(I01, _))) t
        calc ‖M.dquadF (z t) (u t)‖ ≤ ‖M.dquadF (z t)‖ * ‖u t‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * ‖u‖ := mul_le_mul h1 (BoundedContinuousFunction.norm_coe_le_norm u t) (norm_nonneg _) hC0)
  else 0

lemma dquadOp_apply {z : PathPair n} (hz : z ∈ M.U_V) (u : PathPair n) (t : I01) :
    M.dquadOp z u t = M.dquadF (z t) (u t) := by
  have hc : Continuous (fun s : I01 => M.dquadF (z s)) :=
    M.dquadF_continuousOn.comp_continuous z.continuous fun s => ⟨hz s, trivial⟩
  simp [dquadOp, hc]

lemma exists_compact_box {z : PathPair n} (hz : z ∈ M.U_V) :
    ∃ ρ > 0, ∃ R > 0,
      let K : Set (Euc n × Euc n) := closedBall M.a₀ (M.r₁ - ρ) ×ˢ closedBall 0 (R + ρ)
      IsCompact K ∧ K ⊆ ball M.a₀ M.r₁ ×ˢ univ ∧ ∀ t : I01, closedBall (z t) ρ ⊆ K := by
  have hcomp : IsCompact (Set.univ : Set I01) := isCompact_univ
  have hcont1 : ContinuousOn (fun t : I01 => M.r₁ - dist (z t).1 M.a₀) univ :=
    (continuous_const.sub ((continuous_fst.comp z.continuous).dist continuous_const)).continuousOn
  obtain ⟨t₀, _, ht₀⟩ := hcomp.exists_isMinOn ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, trivial⟩ hcont1
  set ρ : ℝ := (M.r₁ - dist (z t₀).1 M.a₀) / 3 with hρ_def
  have hρ : 0 < ρ := by
    have hpos : 0 < M.r₁ - dist (z t₀).1 M.a₀ := sub_pos.mpr (hz t₀)
    linarith [hρ_def]
  set R : ℝ := ‖z‖ + 1 with hR_def
  have hR : 0 < R := by linarith [norm_nonneg z, hR_def]
  refine ⟨ρ, hρ, R, hR, (isCompact_closedBall _ _).prod (isCompact_closedBall _ _), ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, _⟩
    refine ⟨?_, trivial⟩
    have hx' : dist x M.a₀ ≤ M.r₁ - ρ := hx
    show dist x M.a₀ < M.r₁
    linarith
  · intro t ⟨x, y⟩ hxy
    have hxy' : dist (x, y) (z t) ≤ ρ := hxy
    have hx1 : dist x (z t).1 ≤ ρ :=
      (by simpa [dist_eq_norm] using norm_fst_le ((x, y) - z t) : dist x (z t).1 ≤ dist (x, y) (z t)).trans hxy'
    have hy1 : dist y (z t).2 ≤ ρ :=
      (by simpa [dist_eq_norm] using norm_snd_le ((x, y) - z t) : dist y (z t).2 ≤ dist (x, y) (z t)).trans hxy'
    refine ⟨?_, ?_⟩
    · show dist x M.a₀ ≤ M.r₁ - ρ
      have hmin : M.r₁ - dist (z t₀).1 M.a₀ ≤ M.r₁ - dist (z t).1 M.a₀ := ht₀ trivial
      have htri := dist_triangle x (z t).1 M.a₀
      linarith
    · show dist y 0 ≤ R + ρ
      have hz2 : dist (z t).2 0 ≤ R := by
        rw [dist_zero_right]
        exact ((norm_snd_le (z t)).trans (BoundedContinuousFunction.norm_coe_le_norm z t)).trans (by linarith)
      linarith [dist_triangle y (z t).2 0]

lemma quadOp_hasStrictFDerivAt {z : PathPair n} (hz : z ∈ M.U_V) :
    HasStrictFDerivAt M.quadOp (M.dquadOp z) z := by
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨ρ, hρ, R, _, hKcomp, hKsub, hKball⟩ := M.exists_compact_box hz
  let K : Set (Euc n × Euc n) := closedBall M.a₀ (M.r₁ - ρ) ×ˢ closedBall 0 (R + ρ)
  have huc : UniformContinuousOn M.dquadF K :=
    hKcomp.uniformContinuousOn_of_continuous (M.dquadF_continuousOn.mono hKsub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := huc ε hε
  let δ : ℝ := min ρ δ₁
  have hδ : 0 < δ := lt_min hρ hδ₁
  have hmem : (ball z δ ×ˢ ball z δ) ∈ 𝓝 (z, z) :=
    (isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hδ, mem_ball_self hδ⟩
  filter_upwards [hmem] with ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩
  have hz₁U : z₁ ∈ M.U_V := fun t => by
    have h1 : z₁ t ∈ closedBall (z t) ρ :=
      mem_closedBall.mpr ((BoundedContinuousFunction.dist_coe_le_dist t).trans (hz₁.le.trans (min_le_left _ _)))
    exact (hKsub (hKball t h1)).1
  have hz₂U : z₂ ∈ M.U_V := fun t => by
    have h2 : z₂ t ∈ closedBall (z t) ρ :=
      mem_closedBall.mpr ((BoundedContinuousFunction.dist_coe_le_dist t).trans (hz₂.le.trans (min_le_left _ _)))
    exact (hKsub (hKball t h2)).1
  rw [BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))]
  intro t
  simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, M.quadOp_apply hz₁U, M.quadOp_apply hz₂U,
    M.dquadOp_apply hz]
  let g : (Euc n × Euc n) → Euc n := fun x => M.quadF x - M.dquadF (z t) x
  have hopen : IsOpen (ball M.a₀ M.r₁ ×ˢ (univ : Set (Euc n))) := isOpen_ball.prod isOpen_univ
  have hg_deriv : ∀ x ∈ ball (z t) δ, HasFDerivWithinAt g (M.dquadF x - M.dquadF (z t)) (ball (z t) δ) x := by
    intro x hx
    have hxK : x ∈ K := hKball t (mem_closedBall.mpr (hx.le.trans (min_le_left _ _)))
    have hq : HasFDerivAt M.quadF (M.dquadF x) x :=
      ((M.quadF_contDiffOn.contDiffAt (hopen.mem_nhds (hKsub hxK))).differentiableAt (by decide)).hasFDerivAt
    exact (hq.sub (M.dquadF (z t)).hasFDerivAt).hasFDerivWithinAt
  have hg_bound : ∀ x ∈ ball (z t) δ, ‖M.dquadF x - M.dquadF (z t)‖ ≤ ε := by
    intro x hx
    have hxK : x ∈ K := hKball t (mem_closedBall.mpr (hx.le.trans (min_le_left _ _)))
    have hzK : z t ∈ K := hKball t (mem_closedBall_self hρ.le)
    have hd : dist x (z t) < δ₁ := lt_of_lt_of_le hx (min_le_right _ _)
    simpa [dist_eq_norm] using (hδ₁_spec x hxK (z t) hzK hd).le
  have hz₁t : z₁ t ∈ ball (z t) δ := (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hz₁
  have hz₂t : z₂ t ∈ ball (z t) δ := (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt hz₂
  have hmvt := (convex_ball (z t) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hg_deriv hg_bound hz₂t hz₁t
  have hge : g (z₁ t) - g (z₂ t) = M.quadF (z₁ t) - M.quadF (z₂ t) - M.dquadF (z t) (z₁ t - z₂ t) := by
    simp only [g, map_sub]; abel
  rw [hge] at hmvt
  calc ‖M.quadF (z₁ t) - M.quadF (z₂ t) - M.dquadF (z t) ((z₁ - z₂) t)‖
      ≤ ε * ‖z₁ t - z₂ t‖ := hmvt
    _ ≤ ε * ‖z₁ - z₂‖ := mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm (z₁ - z₂) t) hε.le

lemma dquadOp_norm_sub_lt {z : PathPair n} (hz : z ∈ M.U_V) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ w ∈ M.U_V, dist w z < δ → ‖M.dquadOp w - M.dquadOp z‖ < ε := by
  obtain ⟨ρ, hρ, R, _, hKcomp, hKsub, hKball⟩ := M.exists_compact_box hz
  let K : Set (Euc n × Euc n) := closedBall M.a₀ (M.r₁ - ρ) ×ˢ closedBall 0 (R + ρ)
  have huc : UniformContinuousOn M.dquadF K :=
    hKcomp.uniformContinuousOn_of_continuous (M.dquadF_continuousOn.mono hKsub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨min ρ δ₁, lt_min hρ hδ₁, fun w hw hwd => ?_⟩
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun u => ?_) (half_lt_self hε)
  refine (BoundedContinuousFunction.norm_le (mul_nonneg (half_pos hε).le (norm_nonneg u))).mpr ?_
  intro t
  simp only [_root_.sub_apply, BoundedContinuousFunction.coe_sub, Pi.sub_apply,
    M.dquadOp_apply hw, M.dquadOp_apply hz]
  have hwt : dist (w t) (z t) < δ₁ := (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt (lt_of_lt_of_le hwd (min_le_right _ _))
  have hwK : w t ∈ K := hKball t (mem_closedBall.mpr ((BoundedContinuousFunction.dist_coe_le_dist t).trans (hwd.le.trans (min_le_left _ _))))
  have hzK : z t ∈ K := hKball t (mem_closedBall_self hρ.le)
  have hd : ‖M.dquadF (w t) - M.dquadF (z t)‖ ≤ ε / 2 := by
    simpa [dist_eq_norm] using (hδ₁_spec (w t) hwK (z t) hzK hwt).le
  calc ‖M.dquadF (w t) (u t) - M.dquadF (z t) (u t)‖
      = ‖(M.dquadF (w t) - M.dquadF (z t)) (u t)‖ := rfl
    _ ≤ ‖M.dquadF (w t) - M.dquadF (z t)‖ * ‖u t‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (ε / 2) * ‖u‖ := mul_le_mul hd (BoundedContinuousFunction.norm_coe_le_norm u t) (norm_nonneg _) (half_pos hε).le

def psi (z : PathPair n) : PathPair n :=
  pairL (proj1L z - intOp (proj2L z), proj2L z + intOp (M.quadOp z))

def dpsi (z : PathPair n) : PathPair n →L[ℝ] PathPair n :=
  pairL.comp ((proj1L - intOp.comp proj2L).prod (proj2L + intOp.comp (M.dquadOp z)))

lemma psi_hasStrictFDerivAt {z : PathPair n} (hz : z ∈ M.U_V) :
    HasStrictFDerivAt M.psi (M.dpsi z) z := by
  have h1 : HasStrictFDerivAt (fun w => proj1L w - intOp (proj2L w)) (proj1L - intOp.comp proj2L) z :=
    (proj1L - intOp.comp proj2L).hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun w => proj2L w + intOp (M.quadOp w))
      (proj2L + intOp.comp (M.dquadOp z)) z :=
    proj2L.hasStrictFDerivAt.add (intOp.hasStrictFDerivAt.comp z (M.quadOp_hasStrictFDerivAt hz))
  exact pairL.hasStrictFDerivAt.comp z (h1.prodMk h2)

def z₀ : PathPair n := constPairL (M.a₀, 0)

lemma z₀_mem_U_V : M.z₀ ∈ M.U_V := fun _ => mem_ball_self M.hr₁

lemma dpsi_z₀_eq : M.dpsi M.z₀ = (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n) := by
  have hd0 : M.dquadOp M.z₀ = 0 := by
    ext u s l
    have h1 : M.dquadOp M.z₀ u s = M.dquadF (M.z₀ s) (u s) := M.dquadOp_apply M.z₀_mem_U_V u s
    have h2 : M.z₀ s = (M.a₀, 0) := rfl
    rw [h1, h2, M.dquadF_zero M.a₀ (mem_ball_self M.hr₁)]
    rfl
  apply ContinuousLinearMap.ext
  intro h
  apply BoundedContinuousFunction.ext
  intro t
  apply Prod.ext
  · rfl
  · change (h t).2 + intOp (M.dquadOp M.z₀ h) t = (h t).2
    rw [hd0]; simp

lemma dpsi_norm_sub_le {w z : PathPair n} :
    ‖M.dpsi w - M.dpsi z‖ ≤ ‖M.dquadOp w - M.dquadOp z‖ := by
  have hnonneg : 0 ≤ ‖M.dquadOp w - M.dquadOp z‖ := ContinuousLinearMap.opNorm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun h => ?_
  refine (BoundedContinuousFunction.norm_le (mul_nonneg hnonneg (norm_nonneg h))).mpr fun t => ?_
  have h1 : ((M.dpsi w - M.dpsi z) h t).1 = 0 := by
    change ((h t).1 - intOp (proj2L h) t) - ((h t).1 - intOp (proj2L h) t) = 0
    exact sub_self _
  have h2 : ((M.dpsi w - M.dpsi z) h t).2 = intOp ((M.dquadOp w - M.dquadOp z) h) t := by
    change ((h t).2 + intOp (M.dquadOp w h) t) - ((h t).2 + intOp (M.dquadOp z h) t) = _
    rw [_root_.sub_apply, map_sub]
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
    abel
  have hnorm2 : ‖intOp ((M.dquadOp w - M.dquadOp z) h) t‖ ≤ ‖M.dquadOp w - M.dquadOp z‖ * ‖h‖ := by
    calc ‖intOp ((M.dquadOp w - M.dquadOp z) h) t‖
        ≤ ‖intOp ((M.dquadOp w - M.dquadOp z) h)‖ := BoundedContinuousFunction.norm_coe_le_norm _ t
      _ ≤ ‖intOp (n := n)‖ * ‖(M.dquadOp w - M.dquadOp z) h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * (‖M.dquadOp w - M.dquadOp z‖ * ‖h‖) := by
          have hint : ‖intOp (n := n)‖ ≤ 1 := by
            refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
            rw [one_mul]
            refine (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun s => ?_
            have hle : ∀ u ∈ Set.uIoc (0 : ℝ) s.1, ‖f (proj01 u)‖ ≤ ‖f‖ :=
              fun u _ => BoundedContinuousFunction.norm_coe_le_norm f (proj01 u)
            calc ‖intFun f s.1‖ ≤ ‖f‖ * |s.1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hle
              _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left (by rw [sub_zero, abs_of_nonneg s.2.1]; exact s.2.2) (norm_nonneg f)
              _ = ‖f‖ := mul_one _
          exact mul_le_mul hint (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
      _ = ‖M.dquadOp w - M.dquadOp z‖ * ‖h‖ := one_mul _
  exact max_le (by rw [h1, norm_zero]; positivity) (by rw [h2]; exact hnorm2)

lemma psi_z₀ : M.psi M.z₀ = M.z₀ := by
  apply BoundedContinuousFunction.ext
  intro t
  have hq : M.quadOp M.z₀ = 0 := by
    apply BoundedContinuousFunction.ext
    intro s
    rw [M.quadOp_apply M.z₀_mem_U_V]
    ext l
    simp [quadF, ΓVec, z₀, constPairL]
  apply Prod.ext
  · change M.a₀ - intFun (proj2L M.z₀) t.1 = M.a₀
    have h0 : intFun (proj2L M.z₀) t.1 = 0 := by
      simp [intFun, proj2L, z₀, constPairL]
    rw [h0, sub_zero]
  · change (0 : Euc n) + intOp (M.quadOp M.z₀) t = 0
    rw [hq]; simp

lemma psi_hasStrictFDerivAt_z₀ :
    HasStrictFDerivAt M.psi (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n) M.z₀ := by
  rw [← M.dpsi_z₀_eq]; exact M.psi_hasStrictFDerivAt M.z₀_mem_U_V

def psiHomeo : OpenPartialHomeomorph (PathPair n) (PathPair n) :=
  M.psi_hasStrictFDerivAt_z₀.toOpenPartialHomeomorph M.psi

def geod (p v : Euc n) : PathPair n :=
  M.psiHomeo.symm (constPairL (p, v))

def exp (p v : Euc n) : Euc n :=
  (M.geod p v ⟨1, right_mem_Icc.mpr zero_le_one⟩).1

def scalePath (z : PathPair n) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : PathPair n :=
  mkOfCompact ⟨fun t =>
    ((z ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩).1,
     s • (z ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩).2),
    by
      have hs_map : Continuous (fun t : I01 =>
          (⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩ : I01)) :=
        Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _
      exact (continuous_fst.comp (z.continuous.comp hs_map)).prodMk
        ((continuous_snd.comp (z.continuous.comp hs_map)).const_smul s)⟩

def revPath (z : PathPair n) : PathPair n :=
  mkOfCompact ⟨fun t =>
    ((z ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩).1,
     -(z ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩).2),
    by
      have hr_map : Continuous (fun t : I01 =>
          (⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩ : I01)) :=
        Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
      exact (continuous_fst.comp (z.continuous.comp hr_map)).prodMk
        ((continuous_snd.comp (z.continuous.comp hr_map)).neg)⟩

lemma exists_geod_radius :
    ∃ r_g > 0,
      ∀ p ∈ ball M.a₀ r_g, ∀ v ∈ ball (0 : Euc n) r_g,
        constPairL (p, v) ∈ M.psiHomeo.target ∧
        M.geod p v ∈ M.U_V ∧
        (∃ L : PathPair n ≃L[ℝ] PathPair n,
          (L : PathPair n →L[ℝ] PathPair n) = M.dpsi (M.geod p v) ∧
          HasStrictFDerivAt M.psiHomeo.symm (L.symm : PathPair n →L[ℝ] PathPair n) (constPairL (p, v))) ∧
        (∀ s (hs : s ∈ Icc (0 : ℝ) 1), scalePath (M.geod p v) s hs ∈ M.psiHomeo.source) ∧
        revPath (M.geod p v) ∈ M.psiHomeo.source := by
  have hz₀_src : M.z₀ ∈ M.psiHomeo.source := M.psi_hasStrictFDerivAt_z₀.mem_toOpenPartialHomeomorph_source
  have hz₀_tgt : M.z₀ ∈ M.psiHomeo.target := by
    rw [← M.psi_z₀]; exact M.psi_hasStrictFDerivAt_z₀.image_mem_toOpenPartialHomeomorph_target
  let L0inv : PathPair n →L[ℝ] PathPair n := dpsi0Equiv (n := n).symm
  have hL0inv_pos : 0 < ‖L0inv‖ + 1 := by linarith [ContinuousLinearMap.opNorm_nonneg L0inv]
  let ε_u : ℝ := (‖L0inv‖ + 1)⁻¹
  have hε_u : 0 < ε_u := inv_pos.mpr hL0inv_pos
  obtain ⟨δ_u, hδ_u, hδ_u_spec⟩ := M.dquadOp_norm_sub_lt M.z₀_mem_U_V hε_u
  obtain ⟨δ_src, hδ_src, hδ_src_sub⟩ := Metric.isOpen_iff.mp (M.psiHomeo.open_source.inter M.isOpen_U_V) M.z₀ ⟨hz₀_src, M.z₀_mem_U_V⟩
  let δ : ℝ := min δ_src δ_u
  have hδ : 0 < δ := lt_min hδ_src hδ_u
  have hδ_good : ∀ z ∈ ball M.z₀ δ, z ∈ M.psiHomeo.source ∧ z ∈ M.U_V ∧ IsUnit (M.dpsi z) := by
    intro z hz
    have h1 := hδ_src_sub (Metric.ball_subset_ball (min_le_left _ _) hz)
    have h2 : dist z M.z₀ < δ_u := lt_of_lt_of_le hz (min_le_right _ _)
    have hnorm : ‖M.dpsi z - M.dpsi M.z₀‖ < ε_u := M.dpsi_norm_sub_le.trans_lt (hδ_u_spec z h1.2 h2)
    have hunit : IsUnit (M.dpsi z) := by
      have hprod_lt : ‖L0inv * (M.dpsi M.z₀ - M.dpsi z)‖ < 1 := by
        have hrev : ‖M.dpsi M.z₀ - M.dpsi z‖ = ‖M.dpsi z - M.dpsi M.z₀‖ := by
          rw [show M.dpsi M.z₀ - M.dpsi z = -(M.dpsi z - M.dpsi M.z₀) by abel,
            ContinuousLinearMap.opNorm_neg]
        calc ‖L0inv * (M.dpsi M.z₀ - M.dpsi z)‖
            ≤ ‖L0inv‖ * ‖M.dpsi M.z₀ - M.dpsi z‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ = ‖L0inv‖ * ‖M.dpsi z - M.dpsi M.z₀‖ := by rw [hrev]
          _ ≤ ‖L0inv‖ * ε_u := mul_le_mul_of_nonneg_left hnorm.le (ContinuousLinearMap.opNorm_nonneg _)
          _ < (‖L0inv‖ + 1) * ε_u := mul_lt_mul_of_pos_right (lt_add_one ‖L0inv‖) hε_u
          _ = 1 := mul_inv_cancel₀ hL0inv_pos.ne'
      have hu1 : IsUnit (1 - L0inv * (M.dpsi M.z₀ - M.dpsi z)) :=
        (Units.oneSub (L0inv * (M.dpsi M.z₀ - M.dpsi z)) hprod_lt).isUnit
      have hL0inv_mul : L0inv * M.dpsi M.z₀ = 1 := by
        rw [M.dpsi_z₀_eq]; exact ContinuousLinearMap.ext fun h => dpsi0Equiv.symm_apply_apply h
      have heq1 : 1 - L0inv * (M.dpsi M.z₀ - M.dpsi z) = L0inv * M.dpsi z := by
        refine ContinuousLinearMap.ext fun h => ?_
        have h1' : (L0inv * M.dpsi M.z₀) h = h := congrArg (fun f : PathPair n →L[ℝ] PathPair n => f h) hL0inv_mul
        change h - L0inv (M.dpsi M.z₀ h - M.dpsi z h) = L0inv (M.dpsi z h)
        rw [map_sub]
        have h2' : L0inv (M.dpsi M.z₀ h) = h := h1'
        rw [h2']; abel
      rw [heq1] at hu1
      have hL0u : IsUnit (M.dpsi M.z₀) := by
        rw [M.dpsi_z₀_eq]
        exact ⟨⟨(dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n), L0inv,
          ContinuousLinearMap.ext fun h => dpsi0Equiv.apply_symm_apply h,
          ContinuousLinearMap.ext fun h => dpsi0Equiv.symm_apply_apply h⟩, rfl⟩
      have heq2 : M.dpsi M.z₀ * (L0inv * M.dpsi z) = M.dpsi z := by
        rw [← mul_assoc, show M.dpsi M.z₀ * L0inv = 1 by
          rw [M.dpsi_z₀_eq]; exact ContinuousLinearMap.ext fun h => dpsi0Equiv.apply_symm_apply h, one_mul]
      rw [← heq2]
      exact hL0u.mul hu1
    exact ⟨h1.1, h1.2, hunit⟩
  have hcont_symm : ContinuousAt M.psiHomeo.symm M.z₀ := M.psiHomeo.continuousAt_symm hz₀_tgt
  have hsymm_z₀ : M.psiHomeo.symm M.z₀ = M.z₀ := by
    have h1 := M.psiHomeo.left_inv hz₀_src
    have h2 : M.psiHomeo M.z₀ = M.z₀ := by change M.psi M.z₀ = M.z₀; exact M.psi_z₀
    rwa [h2] at h1
  have hpre : M.psiHomeo.target ∩ M.psiHomeo.symm ⁻¹' (ball M.z₀ (δ / 2)) ∈ 𝓝 M.z₀ :=
    Filter.inter_mem (M.psiHomeo.open_target.mem_nhds hz₀_tgt)
      (hcont_symm.preimage_mem_nhds (by rw [hsymm_z₀]; exact ball_mem_nhds _ (half_pos hδ)))
  have hpre2 : constPairL ⁻¹' (M.psiHomeo.target ∩ M.psiHomeo.symm ⁻¹' (ball M.z₀ (δ / 2))) ∈ 𝓝 (M.a₀, (0 : Euc n)) :=
    constPairL.continuous.continuousAt.preimage_mem_nhds hpre
  obtain ⟨r_g, hr_g, hrg_sub⟩ := Metric.mem_nhds_iff.mp hpre2
  refine ⟨r_g, hr_g, fun p hp v hv => ?_⟩
  have hpv : (p, v) ∈ ball (M.a₀, (0 : Euc n)) r_g := by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp hv
  have hmem := hrg_sub hpv
  have htgt : constPairL (p, v) ∈ M.psiHomeo.target := hmem.1
  have hgeod_ball2 : M.geod p v ∈ ball M.z₀ (δ / 2) := hmem.2
  have hgeod_ball : M.geod p v ∈ ball M.z₀ δ := Metric.ball_subset_ball (half_le_self hδ.le) hgeod_ball2
  have hgeod_good := hδ_good (M.geod p v) hgeod_ball
  refine ⟨htgt, hgeod_good.2.1, ?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hgeod_good.2.2
    let L : PathPair n ≃L[ℝ] PathPair n :=
      { toLinearEquiv :=
          { toFun := u.val
            invFun := u.inv
            map_add' := map_add _
            map_smul' := map_smul _
            left_inv := fun h => congrArg (fun f : PathPair n →L[ℝ] PathPair n => f h) u.inv_val
            right_inv := fun h => congrArg (fun f : PathPair n →L[ℝ] PathPair n => f h) u.val_inv }
        continuous_toFun := u.val.continuous
        continuous_invFun := u.inv.continuous }
    have hL : (L : PathPair n →L[ℝ] PathPair n) = M.dpsi (M.geod p v) :=
      ContinuousLinearMap.ext fun h => congrArg (fun f : PathPair n →L[ℝ] PathPair n => f h) hu
    refine ⟨L, hL, ?_⟩
    have hfd : HasStrictFDerivAt M.psi (L : PathPair n →L[ℝ] PathPair n) (M.geod p v) := by
      rw [hL]; exact M.psi_hasStrictFDerivAt hgeod_good.2.1
    exact M.psiHomeo.hasStrictFDerivAt_symm htgt hfd
  · intro s hs
    apply (hδ_good _ _).1
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖M.geod p v - M.z₀‖ < δ / 2 := by simpa [dist_eq_norm] using hgeod_ball2
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hδ).le).mpr fun t => ?_) (half_lt_self hδ)
    let st : I01 := ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩
    have hst : ‖M.geod p v st - M.z₀ st‖ ≤ δ / 2 :=
      ((BoundedContinuousFunction.norm_coe_le_norm (M.geod p v - M.z₀) st).trans_lt hnorm).le
    have h1 : ‖(M.geod p v st).1 - M.a₀‖ ≤ δ / 2 := (norm_fst_le (M.geod p v st - M.z₀ st)).trans hst
    have h2 : ‖s • (M.geod p v st).2 - 0‖ ≤ δ / 2 := by
      rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      calc s * ‖(M.geod p v st).2‖ ≤ 1 * ‖(M.geod p v st).2‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
        _ = ‖(M.geod p v st).2 - 0‖ := by simp
        _ ≤ δ / 2 := (norm_snd_le (M.geod p v st - M.z₀ st)).trans hst
    exact max_le h1 h2
  · apply (hδ_good _ _).1
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖M.geod p v - M.z₀‖ < δ / 2 := by simpa [dist_eq_norm] using hgeod_ball2
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hδ).le).mpr fun t => ?_) (half_lt_self hδ)
    let rt : I01 := ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩
    have hrt : ‖M.geod p v rt - M.z₀ rt‖ ≤ δ / 2 :=
      ((BoundedContinuousFunction.norm_coe_le_norm (M.geod p v - M.z₀) rt).trans_lt hnorm).le
    have h1 : ‖(M.geod p v rt).1 - M.a₀‖ ≤ δ / 2 := (norm_fst_le (M.geod p v rt - M.z₀ rt)).trans hrt
    have h2 : ‖-(M.geod p v rt).2 - 0‖ ≤ δ / 2 := by
      rw [sub_zero, norm_neg]
      simpa [z₀, constPairL] using (norm_snd_le (M.geod p v rt - M.z₀ rt)).trans hrt
    exact max_le h1 h2

/- ### Part 2B: Geodesic ODE, constant speed, homogeneity, reversal, and Gauss's Lemma -/

def γExt (p v : Euc n) (t : ℝ) : Euc n :=
  p + intFun (proj2L (M.geod p v)) t

def ξExt (p v : Euc n) (t : ℝ) : Euc n :=
  v - intFun (M.quadOp (M.geod p v)) t

lemma geod_eq_ext {p v : Euc n} (htgt : constPairL (p, v) ∈ M.psiHomeo.target) (t : I01) :
    (M.geod p v t).1 = M.γExt p v t.1 ∧ (M.geod p v t).2 = M.ξExt p v t.1 := by
  have hpsi : M.psi (M.geod p v) = constPairL (p, v) := M.psiHomeo.right_inv htgt
  have ht := congrArg (fun z : PathPair n => z t) hpsi
  have h1 : (M.geod p v t).1 - intFun (proj2L (M.geod p v)) t.1 = p := congrArg Prod.fst ht
  have h2 : (M.geod p v t).2 + intFun (M.quadOp (M.geod p v)) t.1 = v := congrArg Prod.snd ht
  exact ⟨by simp only [γExt]; exact eq_add_of_sub_eq h1,
    by simp only [ξExt]; exact eq_sub_of_add_eq h2⟩

lemma γExt_zero (p v : Euc n) : M.γExt p v 0 = p := by simp [γExt, intFun]
lemma ξExt_zero (p v : Euc n) : M.ξExt p v 0 = v := by simp [ξExt, intFun]

lemma γExt_one {p v : Euc n} (htgt : constPairL (p, v) ∈ M.psiHomeo.target) :
    M.γExt p v 1 = M.exp p v :=
  (M.geod_eq_ext htgt ⟨1, right_mem_Icc.mpr zero_le_one⟩).1.symm

lemma γExt_hasDerivAt {p v : Euc n} (htgt : constPairL (p, v) ∈ M.psiHomeo.target)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (M.γExt p v) (M.ξExt p v t) t := by
  have h := (hasDerivAt_const t p).add (intFun_hasDerivAt (proj2L (M.geod p v)) t)
  have hval : (0 : Euc n) + proj2L (M.geod p v) (proj01 t) = M.ξExt p v t := by
    rw [zero_add]
    have hproj : proj01 t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
    rw [hproj]
    exact (M.geod_eq_ext htgt ⟨t, ht⟩).2
  exact hval ▸ h

lemma ξExt_hasDerivAt {p v : Euc n} (htgt : constPairL (p, v) ∈ M.psiHomeo.target)
    (hU : M.geod p v ∈ M.U_V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (M.ξExt p v) (-M.ΓVec (M.γExt p v t) (M.ξExt p v t) (M.ξExt p v t)) t := by
  have h := (hasDerivAt_const t v).sub (intFun_hasDerivAt (M.quadOp (M.geod p v)) t)
  have hval : (0 : Euc n) - M.quadOp (M.geod p v) (proj01 t) =
      -M.ΓVec (M.γExt p v t) (M.ξExt p v t) (M.ξExt p v t) := by
    rw [zero_sub]
    have hproj : proj01 t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
    rw [hproj, M.quadOp_apply hU ⟨t, ht⟩]
    have he := M.geod_eq_ext htgt ⟨t, ht⟩
    simp only [quadF, he.1, he.2]
  exact hval ▸ h

lemma geod_const_speed {p v : Euc n} (htgt : constPairL (p, v) ∈ M.psiHomeo.target)
    (hU : M.geod p v ∈ M.U_V) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    M.inner (M.γExt p v t) (M.ξExt p v t) (M.ξExt p v t) = M.inner p v v := by
  let f : ℝ → ℝ := fun s => M.inner (M.γExt p v s) (M.ξExt p v s) (M.ξExt p v s)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt f 0 s := by
    intro s hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
    have hγm : M.γExt p v s ∈ ball M.a₀ M.r₁ := by
      rw [← (M.geod_eq_ext htgt ⟨s, hs01⟩).1]; exact hU ⟨s, hs01⟩
    have h1 := M.hasDerivAt_inner hγm (M.γExt_hasDerivAt htgt hs01)
      (M.ξExt_hasDerivAt htgt hU hs01) (M.ξExt_hasDerivAt htgt hU hs01)
    have h0 : M.inner (M.γExt p v s)
        (-M.ΓVec (M.γExt p v s) (M.ξExt p v s) (M.ξExt p v s) +
          M.ΓVec (M.γExt p v s) (M.ξExt p v s) (M.ξExt p v s)) (M.ξExt p v s) +
        M.inner (M.γExt p v s) (M.ξExt p v s)
        (-M.ΓVec (M.γExt p v s) (M.ξExt p v s) (M.ξExt p v s) +
          M.ΓVec (M.γExt p v s) (M.ξExt p v s) (M.ξExt p v s)) = 0 := by
      rw [neg_add_cancel, M.inner_zero_left, M.inner_zero_right, add_zero]
    exact h0 ▸ h1
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  have hf0 : f 0 = M.inner p v v := by simp only [f, M.γExt_zero, M.ξExt_zero]
  linarith

lemma geod_homog {p v : Euc n} (htgt : constPairL (p, v) ∈ M.psiHomeo.target)
    (hU : M.geod p v ∈ M.U_V) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hsrc : scalePath (M.geod p v) s hs ∈ M.psiHomeo.source) :
    M.exp p (s • v) = M.γExt p v s := by
  let z_s : PathPair n := scalePath (M.geod p v) s hs
  have hz_U : z_s ∈ M.U_V := fun t =>
    hU ⟨s * t.1, ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩⟩
  have hpsi_zs : M.psi z_s = constPairL (p, s • v) := by
    apply BoundedContinuousFunction.ext
    intro t
    have hst : s * t.1 ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 t.2.1, mul_le_one₀ hs.2 t.2.1 t.2.2⟩
    let st : I01 := ⟨s * t.1, hst⟩
    have hgeod_st := M.geod_eq_ext htgt st
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · apply Prod.ext
      · change (M.geod p v ⟨0 * t.1, _⟩).1 - intFun (proj2L z_s) t.1 = p
        have h0 : intFun (proj2L z_s) t.1 = 0 := by simp [intFun, proj2L, z_s, scalePath]
        have hst0 : (⟨0 * t.1, hst⟩ : I01) = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by ext; simp
        rw [h0, sub_zero, hst0, (M.geod_eq_ext htgt _).1, M.γExt_zero]
      · change (0 : ℝ) • (M.geod p v ⟨0 * t.1, _⟩).2 + intFun (M.quadOp z_s) t.1 = (0 : ℝ) • v
        have hq0 : ∀ u : I01, M.quadOp z_s u = 0 := fun u => by
          rw [M.quadOp_apply hz_U u]
          change M.ΓVec (z_s u).1 ((0 : ℝ) • _) ((0 : ℝ) • _) = 0
          rw [M.ΓVec_smul]; simp
        simp [intFun, hq0]
    · apply Prod.ext
      · change (M.geod p v st).1 - intFun (proj2L z_s) t.1 = p
        have hint1 : intFun (proj2L z_s) t.1 = intFun (proj2L (M.geod p v)) (s * t.1) := by
          simp only [intFun]
          have hcongr : ∫ u in (0 : ℝ)..t.1, (proj2L z_s) (proj01 u) =
              ∫ u in (0 : ℝ)..t.1, s • (proj2L (M.geod p v)) (proj01 (s * u)) := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            have hu01 : u ∈ Icc (0 : ℝ) 1 := by
              rw [Set.uIcc_of_le t.2.1] at hu; exact ⟨hu.1, hu.2.trans t.2.2⟩
            have hsu : s * u ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 hu01.1, mul_le_one₀ hs.2 hu01.1 hu01.2⟩
            have hpsu : proj01 (s * u) = ⟨s * (proj01 u).1,
                ⟨mul_nonneg hs.1 (proj01 u).2.1, mul_le_one₀ hs.2 (proj01 u).2.1 (proj01 u).2.2⟩⟩ := by
              apply Subtype.ext
              simp only [proj01, Set.projIcc_of_mem zero_le_one hsu, Set.projIcc_of_mem zero_le_one hu01]
            change s • (M.geod p v _).2 = s • (M.geod p v (proj01 (s * u))).2
            rw [hpsu]
          rw [hcongr, intervalIntegral.integral_smul,
            intervalIntegral.integral_comp_mul_left (fun y => proj2L (M.geod p v) (proj01 y)) hs_pos.ne']
          rw [mul_zero, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
        rw [hint1, hgeod_st.1, γExt]; abel
      · change s • (M.geod p v st).2 + intFun (M.quadOp z_s) t.1 = s • v
        have hint2 : intFun (M.quadOp z_s) t.1 = s • intFun (M.quadOp (M.geod p v)) (s * t.1) := by
          simp only [intFun]
          have hcongr : ∫ u in (0 : ℝ)..t.1, M.quadOp z_s (proj01 u) =
              ∫ u in (0 : ℝ)..t.1, (s * s) • M.quadOp (M.geod p v) (proj01 (s * u)) := by
            refine intervalIntegral.integral_congr fun u hu => ?_
            have hu01 : u ∈ Icc (0 : ℝ) 1 := by
              rw [Set.uIcc_of_le t.2.1] at hu; exact ⟨hu.1, hu.2.trans t.2.2⟩
            have hsu : s * u ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hs.1 hu01.1, mul_le_one₀ hs.2 hu01.1 hu01.2⟩
            have hpsu : proj01 (s * u) = ⟨s * (proj01 u).1,
                ⟨mul_nonneg hs.1 (proj01 u).2.1, mul_le_one₀ hs.2 (proj01 u).2.1 (proj01 u).2.2⟩⟩ := by
              apply Subtype.ext
              simp only [proj01, Set.projIcc_of_mem zero_le_one hsu, Set.projIcc_of_mem zero_le_one hu01]
            rw [M.quadOp_apply hz_U, M.quadOp_apply hU, hpsu]
            change M.ΓVec _ (s • _) (s • _) = (s * s) • M.ΓVec _ _ _
            exact M.ΓVec_smul _ s _ _
          rw [hcongr, intervalIntegral.integral_smul,
            intervalIntegral.integral_comp_mul_left (fun y => M.quadOp (M.geod p v) (proj01 y)) hs_pos.ne']
          rw [mul_zero, smul_smul, show (s * s) * s⁻¹ = s by field_simp [hs_pos.ne']]
        rw [hint2, hgeod_st.2, ξExt, smul_sub]; abel
  have hleft : M.psiHomeo.symm (M.psiHomeo z_s) = z_s := M.psiHomeo.left_inv hsrc
  have hgeod_eq : M.geod p (s • v) = z_s := by
    change M.psiHomeo.symm (constPairL (p, s • v)) = z_s
    rw [← hpsi_zs]; exact hleft
  have h1 := congrArg (fun z : PathPair n => (z ⟨1, right_mem_Icc.mpr zero_le_one⟩).1) hgeod_eq
  change M.exp p (s • v) = (M.geod p v ⟨s * 1, _⟩).1 at h1
  rw [h1, (M.geod_eq_ext htgt _).1]
  change M.γExt p v (s * 1) = M.γExt p v s
  rw [mul_one]

/-- Geodesic reversal: reversing `geod p v` yields `geod (exp p v) (-ξExt p v 1)`. -/
lemma geod_reverse {p v : Euc n} (htgt : constPairL (p, v) ∈ M.psiHomeo.target)
    (hU : M.geod p v ∈ M.U_V) (hrev_src : revPath (M.geod p v) ∈ M.psiHomeo.source) :
    let q := M.exp p v
    let w := M.ξExt p v 1
    M.geod q (-w) = revPath (M.geod p v) ∧
    M.exp q (-w) = p ∧
    M.ξExt q (-w) 1 = -v := by
  intro q w
  let z_r : PathPair n := revPath (M.geod p v)
  have hzr_U : z_r ∈ M.U_V := fun t =>
    hU ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩
  have hpsi_zr : M.psi z_r = constPairL (q, -w) := by
    apply BoundedContinuousFunction.ext
    intro t
    let rt : I01 := ⟨1 - t.1, ⟨sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩⟩
    have hgeod_rt := M.geod_eq_ext htgt rt
    have hgeod_1 := M.geod_eq_ext htgt ⟨1, right_mem_Icc.mpr zero_le_one⟩
    have hc1 : Continuous (fun s : ℝ => (proj2L (M.geod p v)) (proj01 s)) :=
      (proj2L (M.geod p v)).continuous.comp continuous_proj01
    have hc2 : Continuous (fun s : ℝ => M.quadOp (M.geod p v) (proj01 s)) :=
      (M.quadOp (M.geod p v)).continuous.comp continuous_proj01
    apply Prod.ext
    · change (M.geod p v rt).1 - intFun (proj2L z_r) t.1 = q
      have hint1 : intFun (proj2L z_r) t.1 =
          -(intFun (proj2L (M.geod p v)) 1 - intFun (proj2L (M.geod p v)) (1 - t.1)) := by
        simp only [intFun]
        have hcongr : ∫ u in (0 : ℝ)..t.1, (proj2L z_r) (proj01 u) =
            ∫ u in (0 : ℝ)..t.1, -((proj2L (M.geod p v)) (proj01 (1 - u))) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          have hu01 : u ∈ Icc (0 : ℝ) 1 := by
            rw [Set.uIcc_of_le t.2.1] at hu; exact ⟨hu.1, hu.2.trans t.2.2⟩
          have h1u : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu01.2, sub_le_self 1 hu01.1⟩
          have hpu : proj01 (1 - u) = ⟨1 - (proj01 u).1,
              ⟨sub_nonneg.mpr (proj01 u).2.2, sub_le_self 1 (proj01 u).2.1⟩⟩ := by
            apply Subtype.ext
            simp only [proj01, Set.projIcc_of_mem zero_le_one h1u, Set.projIcc_of_mem zero_le_one hu01]
          change -(M.geod p v _).2 = -(M.geod p v (proj01 (1 - u))).2
          rw [hpu]
        rw [hcongr, intervalIntegral.integral_neg,
          intervalIntegral.integral_comp_sub_left (fun y => proj2L (M.geod p v) (proj01 y)) (1 : ℝ)]
        rw [sub_zero]
        congr 1
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hc1.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 - t.1))
          (hc1.intervalIntegrable (μ := MeasureTheory.volume) (1 - t.1) 1)
        rw [← hadd]; abel
      rw [hint1, hgeod_rt.1, show q = M.γExt p v 1 from (M.γExt_one htgt).symm]
      simp only [γExt]; abel
    · change -(M.geod p v rt).2 + intFun (M.quadOp z_r) t.1 = -w
      have hint2 : intFun (M.quadOp z_r) t.1 =
          intFun (M.quadOp (M.geod p v)) 1 - intFun (M.quadOp (M.geod p v)) (1 - t.1) := by
        simp only [intFun]
        have hcongr : ∫ u in (0 : ℝ)..t.1, M.quadOp z_r (proj01 u) =
            ∫ u in (0 : ℝ)..t.1, M.quadOp (M.geod p v) (proj01 (1 - u)) := by
          refine intervalIntegral.integral_congr fun u hu => ?_
          have hu01 : u ∈ Icc (0 : ℝ) 1 := by
            rw [Set.uIcc_of_le t.2.1] at hu; exact ⟨hu.1, hu.2.trans t.2.2⟩
          have h1u : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu01.2, sub_le_self 1 hu01.1⟩
          have hpu : proj01 (1 - u) = ⟨1 - (proj01 u).1,
              ⟨sub_nonneg.mpr (proj01 u).2.2, sub_le_self 1 (proj01 u).2.1⟩⟩ := by
            apply Subtype.ext
            simp only [proj01, Set.projIcc_of_mem zero_le_one h1u, Set.projIcc_of_mem zero_le_one hu01]
          rw [M.quadOp_apply hzr_U, M.quadOp_apply hU, hpu]
          change M.ΓVec _ (-(M.geod p v _).2) (-(M.geod p v _).2) = M.ΓVec _ _ _
          exact M.ΓVec_neg _ _ _
        rw [hcongr,
          intervalIntegral.integral_comp_sub_left (fun y => M.quadOp (M.geod p v) (proj01 y)) (1 : ℝ)]
        rw [sub_zero]
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hc2.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 - t.1))
          (hc2.intervalIntegrable (μ := MeasureTheory.volume) (1 - t.1) 1)
        rw [← hadd]; abel
      rw [hint2, hgeod_rt.2]
      simp only [w, ξExt]; abel
  have hgeod_eq : M.geod q (-w) = z_r := by
    change M.psiHomeo.symm (constPairL (q, -w)) = z_r
    rw [← hpsi_zr]
    exact M.psiHomeo.left_inv hrev_src
  have htgt_q : constPairL (q, -w) ∈ M.psiHomeo.target := by
    rw [← hpsi_zr]; exact M.psiHomeo.map_source hrev_src
  have hexp_q : M.exp q (-w) = p := by
    have h1 := congrArg (fun z : PathPair n => (z ⟨1, right_mem_Icc.mpr zero_le_one⟩).1) hgeod_eq
    have h0 : (⟨1 - (1 : ℝ), ⟨sub_nonneg.mpr le_rfl, sub_le_self 1 zero_le_one⟩⟩ : I01) =
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by ext; simp
    change M.exp q (-w) = (M.geod p v ⟨1 - (1 : ℝ), ⟨sub_nonneg.mpr le_rfl, sub_le_self 1 zero_le_one⟩⟩).1 at h1
    rw [h1, h0, (M.geod_eq_ext htgt _).1, M.γExt_zero]
  have hξ_q : M.ξExt q (-w) 1 = -v := by
    have h1 := congrArg (fun z : PathPair n => (z ⟨1, right_mem_Icc.mpr zero_le_one⟩).2) hgeod_eq
    rw [(M.geod_eq_ext htgt_q ⟨1, right_mem_Icc.mpr zero_le_one⟩).2] at h1
    have h0 : (⟨1 - (1 : ℝ), ⟨sub_nonneg.mpr le_rfl, sub_le_self 1 zero_le_one⟩⟩ : I01) =
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by ext; simp
    change M.ξExt q (-w) 1 = -(M.geod p v ⟨1 - (1 : ℝ), ⟨sub_nonneg.mpr le_rfl, sub_le_self 1 zero_le_one⟩⟩).2 at h1
    rw [h1, h0, (M.geod_eq_ext htgt _).2, M.ξExt_zero]
  exact ⟨hgeod_eq, hexp_q, hξ_q⟩

lemma gauss_lemma {r_g : ℝ}
    (hrg : ∀ p ∈ ball M.a₀ r_g, ∀ v ∈ ball (0 : Euc n) r_g,
      constPairL (p, v) ∈ M.psiHomeo.target ∧
      M.geod p v ∈ M.U_V ∧
      (∃ L : PathPair n ≃L[ℝ] PathPair n,
        (L : PathPair n →L[ℝ] PathPair n) = M.dpsi (M.geod p v) ∧
        HasStrictFDerivAt M.psiHomeo.symm (L.symm : PathPair n →L[ℝ] PathPair n) (constPairL (p, v))) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), scalePath (M.geod p v) s hs ∈ M.psiHomeo.source) ∧
      revPath (M.geod p v) ∈ M.psiHomeo.source)
    {p v : Euc n} (hp : p ∈ ball M.a₀ r_g) (hv : v ∈ ball (0 : Euc n) r_g) (w : Euc n) :
    HasStrictFDerivAt (M.exp p) (fderiv ℝ (M.exp p) v) v ∧
    fderiv ℝ (M.exp p) v v = M.ξExt p v 1 ∧
    M.inner (M.exp p v) (fderiv ℝ (M.exp p) v v) (fderiv ℝ (M.exp p) v w) = M.inner p v w := by
  obtain ⟨htgt, hU, ⟨L, _, hL⟩, hhom, _⟩ := hrg p hp v hv
  let inR : Euc n →L[ℝ] PathPair n := constPairL.comp (ContinuousLinearMap.inr ℝ (Euc n) (Euc n))
  have hgeod_fd : HasStrictFDerivAt (fun u => M.geod p u) ((L.symm : PathPair n →L[ℝ] PathPair n).comp inR) v := by
    have haff : HasStrictFDerivAt (fun u : Euc n => constPairL (p, u)) inR v := by
      have heq : (fun u : Euc n => constPairL (p, u)) = fun u => constPairL (p, 0) + inR u := by
        funext u; apply BoundedContinuousFunction.ext; intro t; simp [inR, constPairL]
      rw [heq]
      have hsum := (hasStrictFDerivAt_const (constPairL (p, 0)) v).add inR.hasStrictFDerivAt
      rwa [zero_add] at hsum
    exact hL.comp v haff
  let Dgeod : Euc n →L[ℝ] PathPair n := (L.symm : PathPair n →L[ℝ] PathPair n).comp inR
  let eval1Fst : PathPair n →L[ℝ] Euc n :=
    (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp (evalAtL ⟨1, right_mem_Icc.mpr zero_le_one⟩)
  have hexp_fd : HasStrictFDerivAt (M.exp p) (eval1Fst.comp Dgeod) v :=
    eval1Fst.hasStrictFDerivAt.comp v hgeod_fd
  have hDexp_eq : fderiv ℝ (M.exp p) v = eval1Fst.comp Dgeod := hexp_fd.hasFDerivAt.fderiv
  have hexp_sfd : HasStrictFDerivAt (M.exp p) (fderiv ℝ (M.exp p) v) v := hDexp_eq ▸ hexp_fd
  have hrad : fderiv ℝ (M.exp p) v v = M.ξExt p v 1 := by
    have h1 : HasDerivWithinAt (fun s : ℝ => M.exp p (s • v)) (fderiv ℝ (M.exp p) v v) (Icc 0 1) 1 := by
      have hsmul : HasDerivAt (fun s : ℝ => s • v) v 1 := by
        have h := (hasDerivAt_id (1 : ℝ)).smul_const v; rwa [one_smul] at h
      have hf1 : HasFDerivAt (M.exp p) (fderiv ℝ (M.exp p) v) ((1 : ℝ) • v) := by
        rw [one_smul]; exact hexp_sfd.hasFDerivAt
      exact (hf1.comp_hasDerivAt 1 hsmul).hasDerivWithinAt
    have h2 : HasDerivWithinAt (M.γExt p v) (M.ξExt p v 1) (Icc 0 1) 1 :=
      (M.γExt_hasDerivAt htgt (right_mem_Icc.mpr zero_le_one)).hasDerivWithinAt
    have h2' : HasDerivWithinAt (fun s : ℝ => M.exp p (s • v)) (M.ξExt p v 1) (Icc 0 1) 1 :=
      h2.congr (fun s hs => M.geod_homog htgt hU hs (hhom s hs))
        (M.geod_homog htgt hU (right_mem_Icc.mpr zero_le_one) (hhom 1 (right_mem_Icc.mpr zero_le_one)))
    exact (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one)).eq_deriv _ h1 h2'
  refine ⟨hexp_sfd, hrad, ?_⟩
  rw [hrad]
  let Jpair : PathPair n := Dgeod w
  let Jext (t : ℝ) : Euc n := intFun (proj2L Jpair) t
  let J'ext (t : ℝ) : Euc n := (Jpair (proj01 t)).2
  have hJ_int : ∀ t : I01, (Jpair t).1 = Jext t.1 := by
    intro t
    have hEv : (fun u => proj1L (M.geod p u) - intOp (proj2L (M.geod p u))) =ᶠ[𝓝 v]
        (fun _ => BoundedContinuousFunction.const I01 p) := by
      filter_upwards [isOpen_ball.mem_nhds hv] with u hu
      have hu_tgt := (hrg p hp u hu).1
      apply BoundedContinuousFunction.ext
      intro s
      have he := (M.geod_eq_ext hu_tgt s).1
      change (M.geod p u s).1 - intFun (proj2L (M.geod p u)) s.1 = p
      rw [he, γExt]; abel
    have hd1 : HasFDerivAt (fun u => proj1L (M.geod p u) - intOp (proj2L (M.geod p u)))
        ((proj1L - intOp.comp proj2L).comp Dgeod) v :=
      (proj1L - intOp.comp proj2L).hasFDerivAt.comp v hgeod_fd.hasFDerivAt
    have hd2 : HasFDerivAt (fun u => proj1L (M.geod p u) - intOp (proj2L (M.geod p u)))
        (0 : Euc n →L[ℝ] PathOne n) v :=
      (hasFDerivAt_const _ v).congr_of_eventuallyEq hEv
    have h0 := congrArg (fun L : Euc n →L[ℝ] PathOne n => L w t) (hd1.unique hd2)
    change (Jpair t).1 - intFun (proj2L Jpair) t.1 = 0 at h0
    exact sub_eq_zero.mp h0
  have hJext_hasDerivAt : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Jext (J'ext t) t := fun t _ =>
    intFun_hasDerivAt (proj2L Jpair) t
  have hkey : ∀ t ∈ Icc (0 : ℝ) 1,
      M.inner (M.γExt p v t) (M.ξExt p v t) (J'ext t + M.ΓVec (M.γExt p v t) (M.ξExt p v t) (Jext t)) =
        M.inner p v w := by
    intro t ht
    let tI : I01 := ⟨t, ht⟩
    have hline : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
      have h := (hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).smul_const w)
      rwa [one_smul, zero_add] at h
    have hcurve : HasDerivAt (fun s : ℝ => M.geod p (v + s • w)) Jpair 0 := by
      have hgv : HasFDerivAt (fun u => M.geod p u) Dgeod (v + (0 : ℝ) • w) := by
        rw [zero_smul, add_zero]; exact hgeod_fd.hasFDerivAt
      exact hgv.comp_hasDerivAt 0 hline
    let γs : ℝ → Euc n := fun s => (M.geod p (v + s • w) tI).1
    let ξs : ℝ → Euc n := fun s => (M.geod p (v + s • w) tI).2
    have hγs : HasDerivAt γs (Jext t) 0 := by
      have h := ((ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp (evalAtL tI)).hasFDerivAt.comp_hasDerivAt 0 hcurve
      exact (hJ_int tI) ▸ h
    have hξs : HasDerivAt ξs (J'ext t) 0 := by
      have h := ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp (evalAtL tI)).hasFDerivAt.comp_hasDerivAt 0 hcurve
      have hpt : proj01 t = tI := Set.projIcc_of_mem zero_le_one ht
      have hjeq : (Jpair tI).2 = J'ext t := by simp only [J'ext, hpt]
      exact hjeq ▸ h
    have hγ0 : γs 0 ∈ ball M.a₀ M.r₁ := by
      change (M.geod p (v + (0 : ℝ) • w) tI).1 ∈ ball M.a₀ M.r₁
      rw [zero_smul, add_zero]; exact hU tI
    have hd_lhs := M.hasDerivAt_inner (γ := γs) (u := ξs) (v := ξs) hγ0 hγs hξs hξs
    have hev : (fun s : ℝ => M.inner (γs s) (ξs s) (ξs s)) =ᶠ[𝓝 (0 : ℝ)]
        (fun s : ℝ => M.inner p (v + s • w) (v + s • w)) := by
      have h0mem : (fun s : ℝ => v + s • w) ⁻¹' ball (0 : Euc n) r_g ∈ 𝓝 (0 : ℝ) :=
        hline.continuousAt.preimage_mem_nhds (by rw [zero_smul, add_zero]; exact isOpen_ball.mem_nhds hv)
      filter_upwards [h0mem] with s hs_ball
      have hstgt := (hrg p hp (v + s • w) hs_ball).1
      have hsU := (hrg p hp (v + s • w) hs_ball).2.1
      have he := M.geod_eq_ext hstgt tI
      change M.inner (M.geod p (v + s • w) tI).1 (M.geod p (v + s • w) tI).2 (M.geod p (v + s • w) tI).2 = _
      rw [he.1, he.2]
      exact M.geod_const_speed hstgt hsU ht
    have hd_rhs : HasDerivAt (fun s : ℝ => M.inner p (v + s • w) (v + s • w)) (2 * M.inner p v w) 0 := by
      have hpm : p ∈ ball M.a₀ M.r₁ := by
        have h0 := hU ⟨0, left_mem_Icc.mpr zero_le_one⟩
        rwa [(M.geod_eq_ext htgt ⟨0, left_mem_Icc.mpr zero_le_one⟩).1, M.γExt_zero] at h0
      have hpoly : (fun s : ℝ => M.inner p (v + s • w) (v + s • w)) =
          fun s => M.inner p v v + s * (2 * M.inner p v w) + s ^ 2 * M.inner p w w := by
        ext s
        rw [M.inner_add_left, M.inner_add_right, M.inner_add_right, M.inner_smul_left,
          M.inner_smul_right, M.inner_smul_left, M.inner_smul_right, M.inner_symm hpm w v]
        ring
      rw [hpoly]
      have h1 := ((hasDerivAt_const (0 : ℝ) (M.inner p v v)).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (2 * M.inner p v w))).add
        (((hasDerivAt_pow 2 (0 : ℝ))).mul_const (M.inner p w w))
      exact h1.congr_deriv (by norm_num)
    have heq := (hd_lhs.congr_of_eventuallyEq hev.symm).unique hd_rhs
    have he0 := M.geod_eq_ext htgt tI
    simp only [γs, ξs, zero_smul, add_zero, he0.1, he0.2] at heq
    have hγm : M.γExt p v t ∈ ball M.a₀ M.r₁ := by rw [← he0.1]; exact hU tI
    rw [M.inner_symm hγm (J'ext t + M.ΓVec (M.γExt p v t) (Jext t) (M.ξExt p v t)) (M.ξExt p v t),
      M.ΓVec_symm hγm (Jext t) (M.ξExt p v t)] at heq
    linarith
  let hfun : ℝ → ℝ := fun t => M.inner (M.γExt p v t) (M.ξExt p v t) (Jext t) - t * M.inner p v w
  have hfun_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt hfun 0 t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hγm : M.γExt p v t ∈ ball M.a₀ M.r₁ := by
      rw [← (M.geod_eq_ext htgt ⟨t, ht⟩).1]; exact hU ⟨t, ht⟩
    have h1 := M.hasDerivAt_inner hγm (M.γExt_hasDerivAt htgt ht)
      (M.ξExt_hasDerivAt htgt hU ht) (hJext_hasDerivAt t ht)
    have h2 := h1.sub ((hasDerivAt_id t).mul_const (M.inner p v w))
    have h0 : M.inner (M.γExt p v t)
        (-M.ΓVec (M.γExt p v t) (M.ξExt p v t) (M.ξExt p v t) +
          M.ΓVec (M.γExt p v t) (M.ξExt p v t) (M.ξExt p v t)) (Jext t) +
        M.inner (M.γExt p v t) (M.ξExt p v t)
          (J'ext t + M.ΓVec (M.γExt p v t) (M.ξExt p v t) (Jext t)) -
        1 * M.inner p v w = 0 := by
      rw [neg_add_cancel, M.inner_zero_left, zero_add, one_mul, hkey t ht, sub_self]
    exact h0 ▸ h2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hfun_deriv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hint
  have hh0 : hfun 0 = 0 := by simp [hfun, Jext, intFun, M.inner_zero_right]
  have hh1 : hfun 1 = M.inner (M.exp p v) (M.ξExt p v 1) (fderiv ℝ (M.exp p) v w) - M.inner p v w := by
    simp only [hfun, one_mul, M.γExt_one htgt]
    congr 2
    rw [← hJ_int ⟨1, right_mem_Icc.mpr zero_le_one⟩, hDexp_eq]
    rfl
  linarith

/- ### Part 2C: Joint Exponential Diffeomorphism `E(p, v) = (p, exp p v)` and `log p q` -/

def EMap (x : Euc n × Euc n) : Euc n × Euc n := (x.1, M.exp x.1 x.2)

def eEquiv : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n) :=
  { toLinearEquiv :=
      { toFun := fun x => (x.1, x.1 + x.2)
        invFun := fun x => (x.1, x.2 - x.1)
        map_add' := fun x y => by ext <;> simp [add_comm, add_left_comm]
        map_smul' := fun c x => by ext <;> simp [smul_add]
        left_inv := fun x => by ext <;> simp
        right_inv := fun x => by ext <;> simp }
    continuous_toFun := continuous_fst.prodMk (continuous_fst.add continuous_snd)
    continuous_invFun := continuous_fst.prodMk (continuous_snd.sub continuous_fst) }

lemma EMap_hasStrictFDerivAt_zero :
    HasStrictFDerivAt M.EMap (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (M.a₀, 0) := by
  have hz₀_src : M.z₀ ∈ M.psiHomeo.source := M.psi_hasStrictFDerivAt_z₀.mem_toOpenPartialHomeomorph_source
  have hz₀_tgt : M.z₀ ∈ M.psiHomeo.target := by
    rw [← M.psi_z₀]; exact M.psi_hasStrictFDerivAt_z₀.image_mem_toOpenPartialHomeomorph_target
  have hsymm_z₀ : M.psiHomeo.symm M.z₀ = M.z₀ := by
    have h1 := M.psiHomeo.left_inv hz₀_src
    have h2 : M.psiHomeo M.z₀ = M.z₀ := M.psi_z₀
    rwa [h2] at h1
  have hpsi_at : HasStrictFDerivAt M.psi (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n) (M.psiHomeo.symm M.z₀) := by
    rw [hsymm_z₀]; exact M.psi_hasStrictFDerivAt_z₀
  have hsymm_fd : HasStrictFDerivAt M.psiHomeo.symm (dpsi0Equiv (n := n).symm : PathPair n →L[ℝ] PathPair n) M.z₀ :=
    M.psiHomeo.hasStrictFDerivAt_symm hz₀_tgt hpsi_at
  have hgeod_fd : HasStrictFDerivAt (fun x : Euc n × Euc n => M.geod x.1 x.2)
      ((dpsi0Equiv (n := n).symm : PathPair n →L[ℝ] PathPair n).comp constPairL) (M.a₀, 0) :=
    hsymm_fd.comp (M.a₀, 0) constPairL.hasStrictFDerivAt
  let eval1Fst : PathPair n →L[ℝ] Euc n :=
    (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp (evalAtL ⟨1, right_mem_Icc.mpr zero_le_one⟩)
  have hexp_fd : HasStrictFDerivAt (fun x : Euc n × Euc n => M.exp x.1 x.2)
      (eval1Fst.comp ((dpsi0Equiv (n := n).symm : PathPair n →L[ℝ] PathPair n).comp constPairL)) (M.a₀, 0) :=
    eval1Fst.hasStrictFDerivAt.comp (M.a₀, 0) hgeod_fd
  have hE_fd := (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasStrictFDerivAt.prodMk hexp_fd
  have hL_eq : (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).prod
      (eval1Fst.comp ((dpsi0Equiv (n := n).symm : PathPair n →L[ℝ] PathPair n).comp constPairL)) =
      (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) := by
    refine ContinuousLinearMap.ext fun x => Prod.ext rfl ?_
    change x.1 + intFun (proj2L (constPairL x)) 1 = x.1 + x.2
    have hint : intFun (proj2L (constPairL x)) 1 = x.2 := by
      simp [intFun, proj2L, constPairL]
    rw [hint]
  rw [hL_eq] at hE_fd
  exact hE_fd

def EHomeo : OpenPartialHomeomorph (Euc n × Euc n) (Euc n × Euc n) :=
  M.EMap_hasStrictFDerivAt_zero.toOpenPartialHomeomorph M.EMap

def log (p q : Euc n) : Euc n := (M.EHomeo.symm (p, q)).2

lemma EMap_zero : M.EMap (M.a₀, 0) = (M.a₀, M.a₀) := by
  have hz₀_src : M.z₀ ∈ M.psiHomeo.source := M.psi_hasStrictFDerivAt_z₀.mem_toOpenPartialHomeomorph_source
  have hgeod0 : M.geod M.a₀ 0 = M.z₀ := by
    change M.psiHomeo.symm M.z₀ = M.z₀
    have h1 := M.psiHomeo.left_inv hz₀_src
    have h2 : M.psiHomeo M.z₀ = M.z₀ := M.psi_z₀
    rwa [h2] at h1
  refine Prod.ext rfl ?_
  change (M.geod M.a₀ 0 ⟨1, right_mem_Icc.mpr zero_le_one⟩).1 = M.a₀
  rw [hgeod0]; rfl

lemma EHomeo_symm_hasStrictFDerivAt_diag :
    HasStrictFDerivAt M.EHomeo.symm (eEquiv (n := n).symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (M.a₀, M.a₀) := by
  have htgt : (M.a₀, M.a₀) ∈ M.EHomeo.target := by
    rw [← M.EMap_zero]; exact M.EMap_hasStrictFDerivAt_zero.image_mem_toOpenPartialHomeomorph_target
  have hsymm0 : M.EHomeo.symm (M.a₀, M.a₀) = (M.a₀, 0) := by
    have hsrc : (M.a₀, (0 : Euc n)) ∈ M.EHomeo.source :=
      M.EMap_hasStrictFDerivAt_zero.mem_toOpenPartialHomeomorph_source
    have h1 := M.EHomeo.left_inv hsrc
    have h2 : M.EHomeo (M.a₀, 0) = (M.a₀, M.a₀) := M.EMap_zero
    rwa [h2] at h1
  have hfd : HasStrictFDerivAt M.EMap (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))
      (M.EHomeo.symm (M.a₀, M.a₀)) := by
    rw [hsymm0]; exact M.EMap_hasStrictFDerivAt_zero
  exact M.EHomeo.hasStrictFDerivAt_symm htgt hfd

lemma log_hasStrictFDerivAt_diag :
    HasStrictFDerivAt (fun x : Euc n × Euc n => M.log x.1 x.2)
      (ContinuousLinearMap.snd ℝ (Euc n) (Euc n) - ContinuousLinearMap.fst ℝ (Euc n) (Euc n))
      (M.a₀, M.a₀) := by
  have h := (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasStrictFDerivAt.comp (M.a₀, M.a₀)
    M.EHomeo_symm_hasStrictFDerivAt_diag
  have hL : (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp (eEquiv (n := n).symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) =
      ContinuousLinearMap.snd ℝ (Euc n) (Euc n) - ContinuousLinearMap.fst ℝ (Euc n) (Euc n) :=
    ContinuousLinearMap.ext fun _ => rfl
  rw [hL] at h
  exact h

set_option maxHeartbeats 800000 in
/-- Uniform normal-coordinate neighborhood package around `M.a₀` (for `0 < n`). -/
lemma exists_normal_package (hn : 0 < n) :
    ∃ (r_g r_m r_e r_n ρ_0 m_g M_g L_g : ℝ),
      0 < r_g ∧ 0 < r_m ∧ 0 < r_e ∧ 0 < r_n ∧ 0 < ρ_0 ∧ 0 < m_g ∧ 0 < M_g ∧ 0 ≤ L_g ∧
      r_m < M.r₁ ∧ r_n ≤ r_e ∧ r_e ≤ r_m ∧ r_m ≤ r_g ∧
      (∀ y ∈ closedBall M.a₀ r_m, ∀ v : Euc n,
        m_g * ‖v‖ ≤ M.gnorm y v ∧ M.gnorm y v ≤ M_g * ‖v‖) ∧
      (∀ y₁ ∈ closedBall M.a₀ r_m, ∀ y₂ ∈ closedBall M.a₀ r_m, ∀ u v : Euc n,
        |M.inner y₁ u v - M.inner y₂ u v| ≤ L_g * ‖y₁ - y₂‖ * ‖u‖ * ‖v‖) ∧
      (∀ p ∈ ball M.a₀ r_g, ∀ v ∈ ball (0 : Euc n) r_g,
        constPairL (p, v) ∈ M.psiHomeo.target ∧
        M.geod p v ∈ M.U_V ∧
        (∃ L : PathPair n ≃L[ℝ] PathPair n,
          (L : PathPair n →L[ℝ] PathPair n) = M.dpsi (M.geod p v) ∧
          HasStrictFDerivAt M.psiHomeo.symm (L.symm : PathPair n →L[ℝ] PathPair n) (constPairL (p, v))) ∧
        (∀ s (hs : s ∈ Icc (0 : ℝ) 1), scalePath (M.geod p v) s hs ∈ M.psiHomeo.source) ∧
        revPath (M.geod p v) ∈ M.psiHomeo.source) ∧
      (∀ p ∈ ball M.a₀ r_e, ∀ v ∈ ball (0 : Euc n) r_e,
        (p, v) ∈ M.EHomeo.source ∧
        ∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
          HasStrictFDerivAt M.EMap (LE : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, v)) ∧
      (∀ p ∈ ball M.a₀ r_n, ∀ v : Euc n, M.gnorm p v < ρ_0 →
        v ∈ ball (0 : Euc n) r_e ∧
        M.exp p v ∈ ball M.a₀ r_m ∧
        (p, M.exp p v) ∈ M.EHomeo.target ∧
        M.log p (M.exp p v) = v ∧
        (∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
          HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, M.exp p v)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, M.γExt p v t ∈ ball M.a₀ r_m) ∧
      (∀ p ∈ ball M.a₀ r_n, ∀ q ∈ ball M.a₀ r_n,
        (p, q) ∈ M.EHomeo.target ∧
        M.log p q ∈ ball (0 : Euc n) r_e ∧
        M.gnorm p (M.log p q) < ρ_0 / 2 ∧
        M.exp p (M.log p q) = q ∧
        M.ξExt q (M.log q p) 1 = -M.log p q ∧
        ∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
          HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, q)) := by
  obtain ⟨r_g, hr_g, hrg⟩ := M.exists_geod_radius
  let r_m : ℝ := min (M.r₁ / 2) r_g
  have hr_m : 0 < r_m := lt_min (half_pos M.hr₁) hr_g
  have hrm_lt : r_m < M.r₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self M.hr₁)
  have hrm_rg : r_m ≤ r_g := min_le_right _ _
  obtain ⟨m_g, hm_g, M_g, hM_g, L_g, hL_g, hmbd, hmlip⟩ :=
    M.exists_metric_bounds hn hr_m hrm_lt
  have hE0_src : (M.a₀, (0 : Euc n)) ∈ M.EHomeo.source :=
    M.EMap_hasStrictFDerivAt_zero.mem_toOpenPartialHomeomorph_source
  obtain ⟨r_esrc, hr_esrc, hresrc_sub⟩ := Metric.isOpen_iff.mp M.EHomeo.open_source (M.a₀, 0) hE0_src
  let E0inv : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n) := eEquiv (n := n).symm
  let L0inv : PathPair n →L[ℝ] PathPair n := dpsi0Equiv (n := n).symm
  have hL0inv_nn : 0 ≤ ‖L0inv‖ := ContinuousLinearMap.opNorm_nonneg _
  have hE0inv_nn : 0 ≤ ‖E0inv‖ := ContinuousLinearMap.opNorm_nonneg _
  let ε_d : ℝ := min ((2 * (‖L0inv‖ + 1))⁻¹) ((4 * (‖L0inv‖ + 1) ^ 2 * (‖E0inv‖ + 1))⁻¹)
  have hε_d : 0 < ε_d := lt_min (inv_pos.mpr (by positivity)) (inv_pos.mpr (by positivity))
  obtain ⟨δ_d, hδ_d, hδ_d_spec⟩ := M.dquadOp_norm_sub_lt M.z₀_mem_U_V hε_d
  have hgeod_cont : ContinuousAt (fun x : Euc n × Euc n => M.geod x.1 x.2) (M.a₀, 0) := by
    have hz₀_tgt : constPairL (M.a₀, (0 : Euc n)) ∈ M.psiHomeo.target := by
      change M.z₀ ∈ M.psiHomeo.target
      rw [← M.psi_z₀]; exact M.psi_hasStrictFDerivAt_z₀.image_mem_toOpenPartialHomeomorph_target
    exact ContinuousAt.comp (g := M.psiHomeo.symm) (f := constPairL)
      (M.psiHomeo.continuousAt_symm hz₀_tgt) constPairL.continuous.continuousAt
  have hgeod0 : M.geod M.a₀ 0 = M.z₀ := by
    have h1 := M.psiHomeo.left_inv M.psi_hasStrictFDerivAt_z₀.mem_toOpenPartialHomeomorph_source
    have h2 : M.psiHomeo M.z₀ = M.z₀ := M.psi_z₀
    change M.psiHomeo.symm M.z₀ = M.z₀; rwa [h2] at h1
  obtain ⟨r_ed, hr_ed, hred_sub⟩ := Metric.continuousAt_iff.mp hgeod_cont δ_d hδ_d
  let r_e : ℝ := min (min r_m r_esrc) r_ed
  have hr_e : 0 < r_e := lt_min (lt_min hr_m hr_esrc) hr_ed
  have hre_rm : r_e ≤ r_m := (min_le_left _ _).trans (min_le_left _ _)
  have hre_rg : r_e ≤ r_g := hre_rm.trans hrm_rg
  have hE_inv : ∀ p ∈ ball M.a₀ r_e, ∀ v ∈ ball (0 : Euc n) r_e,
      (p, v) ∈ M.EHomeo.source ∧
      ∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.EMap (LE : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, v) := by
    intro p hp v hv
    have hpv_re : (p, v) ∈ ball (M.a₀, (0 : Euc n)) r_e := by
      rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp hv
    have hsrc : (p, v) ∈ M.EHomeo.source :=
      hresrc_sub (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hpv_re)
    have hp_rg : p ∈ ball M.a₀ r_g := Metric.ball_subset_ball hre_rg hp
    have hv_rg : v ∈ ball (0 : Euc n) r_g := Metric.ball_subset_ball hre_rg hv
    obtain ⟨_, hU, ⟨L, hL_eq, hL_fd⟩, _, _⟩ := hrg p hp_rg v hv_rg
    let eval1Fst : PathPair n →L[ℝ] Euc n :=
      (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).comp (evalAtL ⟨1, right_mem_Icc.mpr zero_le_one⟩)
    let DE : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n) :=
      (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).prod
        (eval1Fst.comp ((L.symm : PathPair n →L[ℝ] PathPair n).comp constPairL))
    have hDE_fd : HasStrictFDerivAt M.EMap DE (p, v) := by
      have hgeod_fd : HasStrictFDerivAt (fun x : Euc n × Euc n => M.geod x.1 x.2)
          ((L.symm : PathPair n →L[ℝ] PathPair n).comp constPairL) (p, v) :=
        hL_fd.comp (p, v) constPairL.hasStrictFDerivAt
      exact (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasStrictFDerivAt.prodMk
        (eval1Fst.hasStrictFDerivAt.comp (p, v) hgeod_fd)
    -- Show `‖DE - eEquiv‖ < ‖E0inv‖⁻¹` so `DE` is a unit
    have hdist_z : dist (M.geod p v) M.z₀ < δ_d := by
      have hpv_lt : dist (p, v) (M.a₀, (0 : Euc n)) < r_ed := by
        rw [Prod.dist_eq]
        exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hp) (min_le_right (min r_m r_esrc) r_ed))
          (lt_of_lt_of_le (Metric.mem_ball.mp hv) (min_le_right (min r_m r_esrc) r_ed))
      have h1 := @hred_sub (p, v) hpv_lt
      dsimp only at h1
      rwa [hgeod0] at h1
    have hdpsi_lt : ‖M.dpsi (M.geod p v) - M.dpsi M.z₀‖ < ε_d :=
      M.dpsi_norm_sub_le.trans_lt (hδ_d_spec (M.geod p v) hU hdist_z)
    have hL_diff : ‖(L : PathPair n →L[ℝ] PathPair n) - (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n)‖ < ε_d := by
      rwa [hL_eq, ← M.dpsi_z₀_eq]
    have hLinv_norm : ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ ≤ 2 * (‖L0inv‖ + 1) := by
      have hsub_id : (L.symm : PathPair n →L[ℝ] PathPair n) =
          L0inv - (L.symm : PathPair n →L[ℝ] PathPair n) * ((L : PathPair n →L[ℝ] PathPair n) - (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n)) * L0inv := by
        refine ContinuousLinearMap.ext fun h => ?_
        change L.symm h = dpsi0Equiv.symm h - L.symm (L (dpsi0Equiv.symm h) - dpsi0Equiv (dpsi0Equiv.symm h))
        rw [map_sub, L.symm_apply_apply, dpsi0Equiv.apply_symm_apply]; abel
      have hle1 : ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ ≤
          ‖L0inv‖ + ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ * (ε_d * ‖L0inv‖) := by
        calc ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖
            ≤ ‖L0inv‖ + ‖(L.symm : PathPair n →L[ℝ] PathPair n) * ((L : PathPair n →L[ℝ] PathPair n) - (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n)) * L0inv‖ := by
              conv_lhs => rw [hsub_id]
              exact norm_sub_le L0inv _
          _ ≤ ‖L0inv‖ + ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ * ‖(L : PathPair n →L[ℝ] PathPair n) - (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n)‖ * ‖L0inv‖ := by
              gcongr
              exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) hL0inv_nn)
          _ ≤ ‖L0inv‖ + ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ * (ε_d * ‖L0inv‖) := by
              rw [← mul_assoc]
              gcongr
      have heps_half : ε_d * ‖L0inv‖ ≤ 1 / 2 := by
        calc ε_d * ‖L0inv‖ ≤ (2 * (‖L0inv‖ + 1))⁻¹ * (‖L0inv‖ + 1) :=
              mul_le_mul (min_le_left _ _) (by linarith) hL0inv_nn (by positivity)
          _ = 1 / 2 := by field_simp [show (‖L0inv‖ + 1 : ℝ) ≠ 0 by linarith]
      have h2 : ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ * (ε_d * ‖L0inv‖) ≤
          ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ * (1 / 2) :=
        mul_le_mul_of_nonneg_left heps_half (ContinuousLinearMap.opNorm_nonneg _)
      linarith
    have hLinv_diff : ‖(L.symm : PathPair n →L[ℝ] PathPair n) - L0inv‖ ≤
        2 * (‖L0inv‖ + 1) ^ 2 * ε_d := by
      have hid : (L.symm : PathPair n →L[ℝ] PathPair n) - L0inv =
          -((L.symm : PathPair n →L[ℝ] PathPair n) * ((L : PathPair n →L[ℝ] PathPair n) - (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n)) * L0inv) := by
        refine ContinuousLinearMap.ext fun h => ?_
        change L.symm h - dpsi0Equiv.symm h = -(L.symm (L (dpsi0Equiv.symm h) - dpsi0Equiv (dpsi0Equiv.symm h)))
        rw [map_sub, L.symm_apply_apply, dpsi0Equiv.apply_symm_apply]; abel
      rw [hid, ContinuousLinearMap.opNorm_neg]
      calc ‖(L.symm : PathPair n →L[ℝ] PathPair n) * ((L : PathPair n →L[ℝ] PathPair n) - (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n)) * L0inv‖
          ≤ ‖(L.symm : PathPair n →L[ℝ] PathPair n)‖ * ‖(L : PathPair n →L[ℝ] PathPair n) - (dpsi0Equiv (n := n) : PathPair n →L[ℝ] PathPair n)‖ * ‖L0inv‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) hL0inv_nn)
        _ ≤ (2 * (‖L0inv‖ + 1)) * ε_d * (‖L0inv‖ + 1) := by
            refine mul_le_mul (mul_le_mul hLinv_norm hL_diff.le (ContinuousLinearMap.opNorm_nonneg _) (by positivity))
              (by linarith) hL0inv_nn (by positivity)
        _ = 2 * (‖L0inv‖ + 1) ^ 2 * ε_d := by ring
    have hDE_diff : ‖DE - (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))‖ ≤
        2 * (‖L0inv‖ + 1) ^ 2 * ε_d := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
      have h1 : ((DE - (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))) x).1 = 0 := sub_self _
      have h2 : ((DE - (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))) x).2 =
          ((((L.symm : PathPair n →L[ℝ] PathPair n) - L0inv) (constPairL x)) ⟨1, right_mem_Icc.mpr zero_le_one⟩).1 := by
        change (L.symm (constPairL x) ⟨1, _⟩).1 - (x.1 + x.2) =
          (L.symm (constPairL x) ⟨1, _⟩).1 - (L0inv (constPairL x) ⟨1, _⟩).1
        congr 1
        change x.1 + x.2 = x.1 + intFun (proj2L (constPairL x)) 1
        simp [intFun, proj2L, constPairL]
      have hnorm2 : ‖(((L.symm : PathPair n →L[ℝ] PathPair n) - L0inv) (constPairL x) ⟨1, right_mem_Icc.mpr zero_le_one⟩).1‖ ≤
          2 * (‖L0inv‖ + 1) ^ 2 * ε_d * ‖x‖ := by
        calc ‖(((L.symm : PathPair n →L[ℝ] PathPair n) - L0inv) (constPairL x) ⟨1, right_mem_Icc.mpr zero_le_one⟩).1‖
            ≤ ‖((L.symm : PathPair n →L[ℝ] PathPair n) - L0inv) (constPairL x) ⟨1, right_mem_Icc.mpr zero_le_one⟩‖ :=
              norm_fst_le _
          _ ≤ ‖((L.symm : PathPair n →L[ℝ] PathPair n) - L0inv) (constPairL x)‖ :=
              BoundedContinuousFunction.norm_coe_le_norm _ _
          _ ≤ ‖(L.symm : PathPair n →L[ℝ] PathPair n) - L0inv‖ * ‖constPairL x‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (2 * (‖L0inv‖ + 1) ^ 2 * ε_d) * ‖x‖ := by
              have hc : ‖constPairL x‖ ≤ ‖x‖ := by
                refine (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr fun _ => le_rfl
              exact mul_le_mul hLinv_diff hc (norm_nonneg _) (by positivity)
      exact max_le (by rw [h1, norm_zero]; positivity) (by rw [h2]; exact hnorm2)
    have hprod_lt : ‖E0inv * ((eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE)‖ < 1 := by
      have hrev : ‖(eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE‖ =
          ‖DE - (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))‖ := by
        rw [show (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE =
          -(DE - (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))) by abel,
          ContinuousLinearMap.opNorm_neg]
      calc ‖E0inv * ((eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE)‖
          ≤ ‖E0inv‖ * ‖(eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ = ‖E0inv‖ * ‖DE - (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))‖ := by rw [hrev]
        _ ≤ ‖E0inv‖ * (2 * (‖L0inv‖ + 1) ^ 2 * ε_d) := mul_le_mul_of_nonneg_left hDE_diff hE0inv_nn
        _ < (‖E0inv‖ + 1) * (2 * (‖L0inv‖ + 1) ^ 2 * ε_d) := by
            have : 0 < 2 * (‖L0inv‖ + 1) ^ 2 * ε_d := by positivity
            linarith
        _ ≤ (‖E0inv‖ + 1) * (2 * (‖L0inv‖ + 1) ^ 2 * (4 * (‖L0inv‖ + 1) ^ 2 * (‖E0inv‖ + 1))⁻¹) := by
            gcongr; exact min_le_right _ _
        _ = 1 / 2 := by
            have h1 : (‖L0inv‖ + 1 : ℝ) ≠ 0 := by linarith
            have h2 : (‖E0inv‖ + 1 : ℝ) ≠ 0 := by linarith
            field_simp [h1, h2]; ring
        _ < 1 := by norm_num
    have hu1 : IsUnit (1 - E0inv * ((eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE)) :=
      (Units.oneSub _ hprod_lt).isUnit
    have heq1 : 1 - E0inv * ((eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) - DE) = E0inv * DE := by
      refine ContinuousLinearMap.ext fun x => ?_
      change x - eEquiv.symm (eEquiv x - DE x) = eEquiv.symm (DE x)
      rw [map_sub, eEquiv.symm_apply_apply]; abel
    rw [heq1] at hu1
    have hE0u : IsUnit (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) :=
      ⟨⟨(eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)), E0inv,
        ContinuousLinearMap.ext fun h => eEquiv.apply_symm_apply h,
        ContinuousLinearMap.ext fun h => eEquiv.symm_apply_apply h⟩, rfl⟩
    have hDE_unit : IsUnit DE := by
      have heq2 : (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) * (E0inv * DE) = DE := by
        rw [← mul_assoc, show (eEquiv (n := n) : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) * E0inv = 1 by
          exact ContinuousLinearMap.ext fun h => eEquiv.apply_symm_apply h, one_mul]
      rw [← heq2]; exact hE0u.mul hu1
    obtain ⟨u, hu⟩ := hDE_unit
    let LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n) :=
      { toLinearEquiv :=
          { toFun := u.val
            invFun := u.inv
            map_add' := map_add _
            map_smul' := map_smul _
            left_inv := fun h => congrArg (fun f : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n) => f h) u.inv_val
            right_inv := fun h => congrArg (fun f : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n) => f h) u.val_inv }
        continuous_toFun := u.val.continuous
        continuous_invFun := u.inv.continuous }
    refine ⟨hsrc, LE, ?_⟩
    have hLE : (LE : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) = DE :=
      ContinuousLinearMap.ext fun h => congrArg (fun f : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n) => f h) hu
    rw [hLE]; exact hDE_fd
  obtain ⟨r_b, hr_b, hrb_sub⟩ := Metric.continuousAt_iff.mp hgeod_cont r_m hr_m
  let r_v : ℝ := min r_e r_b
  have hr_v : 0 < r_v := lt_min hr_e hr_b
  let ρ_0 : ℝ := m_g * r_v
  have hρ_0 : 0 < ρ_0 := mul_pos hm_g hr_v
  have hE0_tgt : (M.a₀, M.a₀) ∈ M.EHomeo.target := by
    rw [← M.EMap_zero]; exact M.EMap_hasStrictFDerivAt_zero.image_mem_toOpenPartialHomeomorph_target
  have hsymm_cont : ContinuousAt M.EHomeo.symm (M.a₀, M.a₀) := M.EHomeo.continuousAt_symm hE0_tgt
  have hsymm0 : M.EHomeo.symm (M.a₀, M.a₀) = (M.a₀, 0) := by
    have h1 := M.EHomeo.left_inv hE0_src
    have h2 : M.EHomeo (M.a₀, 0) = (M.a₀, M.a₀) := M.EMap_zero
    rwa [h2] at h1
  let r_l : ℝ := min r_v (ρ_0 / (2 * M_g))
  have hr_l : 0 < r_l := lt_min hr_v (div_pos hρ_0 (by positivity))
  have hpre_E : M.EHomeo.target ∩ M.EHomeo.symm ⁻¹' (ball (M.a₀, (0 : Euc n)) r_l) ∈ 𝓝 (M.a₀, M.a₀) :=
    Filter.inter_mem (M.EHomeo.open_target.mem_nhds hE0_tgt)
      (hsymm_cont.preimage_mem_nhds (by rw [hsymm0]; exact ball_mem_nhds _ hr_l))
  obtain ⟨r_n0, hr_n0, hrn0_sub⟩ := Metric.mem_nhds_iff.mp hpre_E
  let r_n : ℝ := min r_v r_n0
  have hr_n : 0 < r_n := lt_min hr_v hr_n0
  have hrn_rv : r_n ≤ r_v := min_le_left _ _
  have hrn_re : r_n ≤ r_e := hrn_rv.trans (min_le_left _ _)
  have hrn_rm : r_n ≤ r_m := hrn_re.trans hre_rm
  have hball_exp : ∀ p ∈ ball M.a₀ r_n, ∀ v : Euc n, M.gnorm p v < ρ_0 →
      v ∈ ball (0 : Euc n) r_e ∧
      M.exp p v ∈ ball M.a₀ r_m ∧
      (p, M.exp p v) ∈ M.EHomeo.target ∧
      M.log p (M.exp p v) = v ∧
      (∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, M.exp p v)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, M.γExt p v t ∈ ball M.a₀ r_m := by
    intro p hp v hgn
    have hp_rm : p ∈ closedBall M.a₀ r_m :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball hrn_rm hp)
    have hnv_lt : ‖v‖ < r_v := by
      have h1 := (hmbd p hp_rm v).1
      have h2 : m_g * ‖v‖ < m_g * r_v := lt_of_le_of_lt h1 hgn
      exact (mul_lt_mul_iff_right₀ hm_g).mp h2
    have hv_rv : v ∈ ball (0 : Euc n) r_v := by simpa [Metric.mem_ball] using hnv_lt
    have hv_re : v ∈ ball (0 : Euc n) r_e := Metric.ball_subset_ball (min_le_left _ _) hv_rv
    have hp_re : p ∈ ball M.a₀ r_e := Metric.ball_subset_ball hrn_re hp
    obtain ⟨hsrc, LE, hLE⟩ := hE_inv p hp_re v hv_re
    have hpv_rb : (p, v) ∈ ball (M.a₀, (0 : Euc n)) r_b := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.ball_subset_ball (hrn_rv.trans (min_le_right _ _)) hp)
        (Metric.ball_subset_ball (min_le_right _ _) hv_rv)
    have hgeod_rm : dist (M.geod p v) M.z₀ < r_m := by
      have h1 := @hrb_sub (p, v) (Metric.mem_ball.mp hpv_rb)
      dsimp only at h1
      rwa [hgeod0] at h1
    have htgt_geod := (hrg p (Metric.ball_subset_ball hre_rg hp_re) v (Metric.ball_subset_ball hre_rg hv_re)).1
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, M.γExt p v t ∈ ball M.a₀ r_m := fun t ht => by
      have h1 := (M.geod_eq_ext htgt_geod ⟨t, ht⟩).1
      rw [← h1]
      show dist (M.geod p v ⟨t, ht⟩).1 M.a₀ < r_m
      calc dist (M.geod p v ⟨t, ht⟩).1 M.a₀
          ≤ dist (M.geod p v ⟨t, ht⟩) (M.z₀ ⟨t, ht⟩) := by
            simpa [dist_eq_norm, z₀, constPairL] using norm_fst_le (M.geod p v ⟨t, ht⟩ - M.z₀ ⟨t, ht⟩)
        _ ≤ dist (M.geod p v) M.z₀ := BoundedContinuousFunction.dist_coe_le_dist _
        _ < r_m := hgeod_rm
    have hexp_ball : M.exp p v ∈ ball M.a₀ r_m := by
      rw [← M.γExt_one htgt_geod]; exact hγ_ball 1 (right_mem_Icc.mpr zero_le_one)
    have htgt_E : (p, M.exp p v) ∈ M.EHomeo.target := M.EHomeo.map_source hsrc
    have hleft_E : M.EHomeo.symm (p, M.exp p v) = (p, v) := M.EHomeo.left_inv hsrc
    have hlog_eq : M.log p (M.exp p v) = v := congrArg Prod.snd hleft_E
    have hsymm_fd : HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, M.exp p v) := by
      have hfd' : HasStrictFDerivAt M.EMap (LE : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))
          (M.EHomeo.symm (p, M.exp p v)) := by rw [hleft_E]; exact hLE
      exact M.EHomeo.hasStrictFDerivAt_symm htgt_E hfd'
    exact ⟨hv_re, hexp_ball, htgt_E, hlog_eq, ⟨LE, hsymm_fd⟩, hγ_ball⟩
  refine ⟨r_g, r_m, r_e, r_n, ρ_0, m_g, M_g, L_g,
    hr_g, hr_m, hr_e, hr_n, hρ_0, hm_g, hM_g, hL_g,
    hrm_lt, hrn_re, hre_rm, hrm_rg, hmbd, hmlip, hrg, hE_inv, hball_exp, ?_⟩
  intro p hp q hq
  have hpq_rn0 : (p, q) ∈ ball (M.a₀, M.a₀) r_n0 := by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.ball_subset_ball (min_le_right _ _) hp) (Metric.ball_subset_ball (min_le_right _ _) hq)
  obtain ⟨htgt_E, hsymm_ball⟩ := hrn0_sub hpq_rn0
  have hsymm_fst : (M.EHomeo.symm (p, q)).1 = p := by
    have h1 := M.EHomeo.right_inv htgt_E
    exact congrArg Prod.fst h1
  have hexp_log : M.exp p (M.log p q) = q := by
    have h1 := M.EHomeo.right_inv htgt_E
    have h2 : M.EHomeo.symm (p, q) = (p, M.log p q) := Prod.ext hsymm_fst rfl
    rw [h2] at h1
    exact congrArg Prod.snd h1
  have hlog_rl : M.log p q ∈ ball (0 : Euc n) r_l := by
    have h1 : dist (M.EHomeo.symm (p, q)).2 (0 : Euc n) < r_l :=
      (by simpa [dist_eq_norm] using norm_snd_le (M.EHomeo.symm (p, q) - (M.a₀, (0 : Euc n))) :
        dist (M.EHomeo.symm (p, q)).2 0 ≤ dist (M.EHomeo.symm (p, q)) (M.a₀, 0)).trans_lt hsymm_ball
    exact h1
  have hlog_re : M.log p q ∈ ball (0 : Euc n) r_e :=
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hlog_rl
  have hgn_half : M.gnorm p (M.log p q) < ρ_0 / 2 := by
    have hp_rm : p ∈ closedBall M.a₀ r_m :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball hrn_rm hp)
    have hnorm_lt : ‖M.log p q‖ < ρ_0 / (2 * M_g) := by
      have h1 : dist (M.log p q) 0 < ρ_0 / (2 * M_g) := Metric.ball_subset_ball (min_le_right _ _) hlog_rl
      simpa [dist_zero_right] using h1
    calc M.gnorm p (M.log p q) ≤ M_g * ‖M.log p q‖ := (hmbd p hp_rm _).2
      _ < M_g * (ρ_0 / (2 * M_g)) := mul_lt_mul_of_pos_left hnorm_lt hM_g
      _ = ρ_0 / 2 := by field_simp [hM_g.ne']
  -- Symmetrically, `M.ξExt q (M.log q p) 1 = -M.log p q` via geodesic reversal
  have hrev_eq : M.ξExt q (M.log q p) 1 = -M.log p q := by
    have hp_rg : p ∈ ball M.a₀ r_g := Metric.ball_subset_ball (hrn_rm.trans hrm_rg) hp
    have hv_rg : M.log p q ∈ ball (0 : Euc n) r_g := Metric.ball_subset_ball hre_rg hlog_re
    obtain ⟨htgt_g, hU_g, _, _, hrev_src⟩ := hrg p hp_rg (M.log p q) hv_rg
    obtain ⟨_, hexp_rev, hξ_rev⟩ := M.geod_reverse htgt_g hU_g hrev_src
    rw [hexp_log] at hexp_rev hξ_rev
    set w : Euc n := M.ξExt p (M.log p q) 1
    have hgn_w : M.gnorm q (-w) < ρ_0 := by
      have hcs := M.geod_const_speed htgt_g hU_g (right_mem_Icc.mpr zero_le_one)
      rw [M.γExt_one htgt_g, hexp_log] at hcs
      have hgn_eq : M.gnorm q (-w) = M.gnorm p (M.log p q) := by
        simp only [gnorm, M.inner_neg_left, M.inner_neg_right, neg_neg, w, hcs]
      rw [hgn_eq]
      linarith
    have hlog_qp : M.log q p = -w := by
      have h1 := (hball_exp q hq (-w) hgn_w).2.2.2.1
      rwa [hexp_rev] at h1
    rw [hlog_qp]
    exact hξ_rev
  obtain ⟨_, _, _, _, hsymm_fd, _⟩ := hball_exp p hp (M.log p q) (by linarith)
  rw [hexp_log] at hsymm_fd
  exact ⟨htgt_E, hlog_re, hgn_half, hexp_log, hrev_eq, hsymm_fd⟩

end LocalMetric
end GeodesicFlow

end Hilbert5H1

-- Section 2: H1_M2_RiemannianDist.lean
namespace Hilbert5H1

open Metric Set Filter Topology MeasureTheory Manifold intervalIntegral
open scoped Manifold ContDiff Bundle ENNReal RealInnerProductSpace Classical

section PullbackMetric

/-- Pull back a smooth Riemannian bundle on `chartAt (Euc n) x₀` into coordinate components `g`. -/
lemma pullback_metric_exists {n : ℕ} {X : Type*} [MetricSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
    [hRB : Bundle.RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
    [hCRB : IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (fun x : X => TangentSpace (𝓡 n) x)]
    (x₀ : X) :
    let φ := chartAt (Euc n) x₀
    let a₀ := φ x₀
    let g : Euc n → Fin n → Fin n → ℝ := fun y i j =>
      ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) (LocalMetric.e i),
       (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) (LocalMetric.e j)⟫
    ∃ r₁ > 0, ball a₀ r₁ ⊆ φ.target ∧
      (∀ i j, ContDiffOn ℝ 3 (fun y => g y i j) (ball a₀ r₁)) ∧
      (∀ y ∈ ball a₀ r₁, ∀ i j, g y i j = g y j i) ∧
      (∀ y ∈ ball a₀ r₁, ∀ u v : Euc n,
        ∑ i, ∑ j, g y i j * u.ofLp i * v.ofLp j =
          ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) u,
           (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) v⟫) ∧
      (∀ y ∈ ball a₀ r₁, ∀ v : Euc n, v ≠ 0 →
        0 < ∑ i, ∑ j, g y i j * v.ofLp i * v.ofLp j) := by
  intro φ a₀ g
  obtain ⟨gX, hgX_mdiff, hgX_inner⟩ := hCRB.exists_contMDiff
  have hX := (contMDiffAt_hom_bundle _ (x₀ := x₀)).mp (hgX_mdiff x₀)
  let T := trivializationAt (Euc n →L[ℝ] ℝ) (fun b => TangentSpace (𝓡 n) b →L[ℝ] ℝ) x₀
  let Gchart : X → Euc n →L[ℝ] Euc n →L[ℝ] ℝ := fun x =>
    ContinuousLinearMap.inCoordinates (Euc n) (TangentSpace (𝓡 n))
      (Euc n →L[ℝ] ℝ) (fun b => TangentSpace (𝓡 n) b →L[ℝ] ℝ) x₀ x x₀ x (gX x)
  have hGchart_md : ContMDiffAt (𝓡 n) 𝓘(ℝ, Euc n →L[ℝ] Euc n →L[ℝ] ℝ) ∞ Gchart x₀ := hX.2
  have hGchart_val : ∀ x ∈ φ.source, ∀ u v : Euc n,
      Gchart x u v =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x v⟫ := by
    intro x hx u v
    have hbx : x ∈ T.baseSet := by
      change x ∈ φ.source ∩ Set.univ
      exact ⟨hx, trivial⟩
    have hL : (T.continuousLinearMapAt ℝ x
        ((gX x) ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u))) v =
        (gX x) ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u)
          ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x v) := by
      rw [Bundle.Trivialization.continuousLinearMapAt_apply,
        Bundle.Trivialization.coe_linearMapAt_of_mem _ hbx]
      change (ContinuousLinearMap.inCoordinates (Euc n) (TangentSpace (𝓡 n)) ℝ (Bundle.Trivial X ℝ)
        x₀ x x₀ x ((gX x) ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u))) v = _
      simp [ContinuousLinearMap.inCoordinates]
    have hGeq : Gchart x u v =
        (T.continuousLinearMapAt ℝ x
          ((gX x) ((trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ x u))) v := by
      simp [Gchart, ContinuousLinearMap.inCoordinates, T]
    rw [hGeq, hL, ← hgX_inner]
  have hcomp_cd : ContDiffAt ℝ 3 (fun y : Euc n => Gchart (φ.symm y)) a₀ := by
    have hle : (3 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
      change ((3 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top
    have h1 : ContMDiffAt (𝓡 n) 𝓘(ℝ, Euc n →L[ℝ] Euc n →L[ℝ] ℝ) 3 Gchart x₀ := hGchart_md.of_le hle
    have h2 : ContMDiffAt (𝓡 n) (𝓡 n) 3 φ.symm a₀ := by
      have ha₀ : a₀ ∈ (extChartAt (𝓡 n) x₀).target := mem_extChartAt_target x₀
      have hOn := contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := (∞ : WithTop ℕ∞)) x₀ a₀ ha₀
      have hmem : (extChartAt (𝓡 n) x₀).target ∈ 𝓝 a₀ := by
        simpa [extChartAt_target] using φ.open_target.mem_nhds (mem_chart_target (Euc n) x₀)
      exact (hOn.contMDiffAt hmem).of_le hle
    have h3 : ContMDiffAt (𝓡 n) 𝓘(ℝ, Euc n →L[ℝ] Euc n →L[ℝ] ℝ) 3 (Gchart ∘ φ.symm) a₀ := by
      have hsymm : φ.symm a₀ = x₀ := φ.left_inv (mem_chart_source (Euc n) x₀)
      exact (hsymm ▸ h1).comp a₀ h2
    exact contMDiffAt_iff_contDiffAt.mp h3
  obtain ⟨u, hu_nhds, hu_cd⟩ := hcomp_cd.contDiffOn le_rfl (by simp)
  have hmem : u ∩ φ.target ∈ 𝓝 a₀ :=
    Filter.inter_mem hu_nhds (φ.open_target.mem_nhds (mem_chart_target (Euc n) x₀))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hmem
  have hr₁_tgt : ball a₀ r₁ ⊆ φ.target := fun y hy => (hr₁_sub hy).2
  have hr₁_u : ball a₀ r₁ ⊆ u := fun y hy => (hr₁_sub hy).1
  have hinner_eq : ∀ y ∈ ball a₀ r₁, ∀ u v : Euc n,
      ∑ i, ∑ j, g y i j * u.ofLp i * v.ofLp j =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) v⟫ := by
    intro y hy u v
    have hu_exp : u = ∑ i, u.ofLp i • LocalMetric.e i := by ext m; simp [LocalMetric.e, Pi.single_apply]
    have hv_exp : v = ∑ j, v.ofLp j • LocalMetric.e j := by ext m; simp [LocalMetric.e, Pi.single_apply]
    conv_rhs => rw [hu_exp, hv_exp]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, g]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨r₁, hr₁, hr₁_tgt, ?_, ?_, hinner_eq, ?_⟩
  · intro i j
    have heval : ContDiffOn ℝ 3 (fun y => Gchart (φ.symm y) (LocalMetric.e i) (LocalMetric.e j)) (ball a₀ r₁) :=
      ((hu_cd.mono hr₁_u).clm_apply contDiffOn_const).clm_apply contDiffOn_const
    refine heval.congr fun y hy => ?_
    exact (hGchart_val (φ.symm y) (φ.map_target (hr₁_tgt hy)) (LocalMetric.e i) (LocalMetric.e j)).symm
  · intro y _ i j; exact real_inner_comm _ _
  · intro y hy v hv
    rw [hinner_eq y hy v v]
    have hsrc : φ.symm y ∈ φ.source := φ.map_target (hr₁_tgt hy)
    have hne : (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm y) v ≠ 0 := by
      intro h0
      have hinv := (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).continuousLinearMapAt_symmL
        (R := ℝ) (by simpa [TangentBundle.trivializationAt_baseSet] using hsrc) v
      rw [h0, map_zero] at hinv
      exact hv hinv.symm
    exact real_inner_self_pos.mpr hne

/-- Tangent-vector norm of `φ.symm ∘ η` in the Riemannian metric equals `M.gnorm`. -/
lemma chart_curve_enorm_eq {n : ℕ} {X : Type*} [MetricSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
    [Bundle.RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
    (x₀ : X) (M : LocalMetric n)
    (_hMa : M.a₀ = chartAt (Euc n) x₀ x₀)
    (htgt : ball M.a₀ M.r₁ ⊆ (chartAt (Euc n) x₀).target)
    (hinner : ∀ y ∈ ball M.a₀ M.r₁, ∀ u v : Euc n,
      M.inner y u v =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) v⟫)
    {a b : ℝ} (hab : a < b) {η : ℝ → Euc n}
    (hη_cd : ContDiffOn ℝ 1 η (Icc a b))
    (hη_ball : ∀ t ∈ Icc a b, η t ∈ ball M.a₀ M.r₁)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) ((chartAt (Euc n) x₀).symm ∘ η) (Icc a b) t 1‖ₑ =
      ENNReal.ofReal (M.gnorm (η t) (derivWithin η (Icc a b) t)) := by
  let φ := chartAt (Euc n) x₀
  have hηt : η t ∈ ball M.a₀ M.r₁ := hη_ball t ht
  have hηt_tgt : η t ∈ (extChartAt (𝓡 n) x₀).target := by
    simpa [extChartAt_target] using htgt hηt
  have hsrc : φ.symm (η t) ∈ φ.source := φ.map_target (htgt hηt)
  have hcomp : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) ((extChartAt (𝓡 n) x₀).symm ∘ η) (Icc a b) t =
      (mfderivWithin (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x₀).symm (range (𝓡 n)) (η t)) ∘L
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) η (Icc a b) t) := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm hηt_tgt
    · rw [mdifferentiableWithinAt_iff_differentiableWithinAt]
      exact hη_cd.differentiableOn one_ne_zero t ht
    · intro s _; simp
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc hab t ht
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (φ.symm ∘ η) (Icc a b) t 1 =
      (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm (η t)) (derivWithin η (Icc a b) t) := by
    have hcomp1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) ((extChartAt (𝓡 n) x₀).symm ∘ η) (Icc a b) t 1 =
        (mfderivWithin (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) x₀).symm (range (𝓡 n)) (η t))
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) η (Icc a b) t 1) := by
      rw [hcomp, ContinuousLinearMap.comp_apply]
    change mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) ((extChartAt (𝓡 n) x₀).symm ∘ η) (Icc a b) t 1 = _
    rw [hcomp1]
    have hη1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) η (Icc a b) t 1 = derivWithin η (Icc a b) t := by
      rw [mfderivWithin_eq_fderivWithin, ← fderivWithin_derivWithin]; rfl
    rw [hη1]
    have hsymm_eq := TangentBundle.symmL_trivializationAt (I := 𝓡 n) (x₀ := x₀) (x := φ.symm (η t)) hsrc
    have hleft : extChartAt (𝓡 n) x₀ (φ.symm (η t)) = η t := by
      change φ (φ.symm (η t)) = η t; exact φ.right_inv (htgt hηt)
    rw [hleft] at hsymm_eq
    exact (congrArg (fun L : Euc n →L[ℝ] TangentSpace (𝓡 n) (φ.symm (η t)) =>
      L (derivWithin η (Icc a b) t)) hsymm_eq).symm
  rw [h1]
  have hnorm : ‖(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ (φ.symm (η t))
      (derivWithin η (Icc a b) t)‖ = M.gnorm (η t) (derivWithin η (Icc a b) t) := by
    rw [norm_eq_sqrt_real_inner, ← hinner (η t) hηt _ _]; rfl
  rw [← ofReal_norm, hnorm]

/-- Normal-ball Riemannian distance equals `M.gnorm p (M.log p q)` on `ball M.a₀ r_n`. -/
lemma dist_eq_gnorm_log {n : ℕ} (_hn : 0 < n) {X : Type*} [MetricSpace X]
    [ChartedSpace (Euc n) X] [IsManifold (𝓡 n) ∞ X]
    [Bundle.RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (fun x : X => TangentSpace (𝓡 n) x)]
    [hRM : IsRiemannianManifold (𝓡 n) X]
    (x₀ : X) (M : LocalMetric n)
    (hMa : M.a₀ = chartAt (Euc n) x₀ x₀)
    (htgt : ball M.a₀ M.r₁ ⊆ (chartAt (Euc n) x₀).target)
    (hinner : ∀ y ∈ ball M.a₀ M.r₁, ∀ u v : Euc n,
      M.inner y u v =
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) u,
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) v⟫)
    {r_g r_m r_e r_n ρ_0 m_g M_g : ℝ}
    (hr_g : 0 < r_g) (_hr_m : 0 < r_m) (_hr_e : 0 < r_e) (_hr_n : 0 < r_n) (hρ_0 : 0 < ρ_0)
    (hrm_lt : r_m < M.r₁) (hrn_re : r_n ≤ r_e) (hre_rm : r_e ≤ r_m) (hrm_rg : r_m ≤ r_g)
    (hm_g : 0 < m_g)
    (hmbd : ∀ y ∈ closedBall M.a₀ r_m, ∀ w : Euc n, m_g * ‖w‖ ≤ M.gnorm y w ∧ M.gnorm y w ≤ M_g * ‖w‖)
    (hrg : ∀ p ∈ ball M.a₀ r_g, ∀ v ∈ ball (0 : Euc n) r_g,
      constPairL (p, v) ∈ M.psiHomeo.target ∧
      M.geod p v ∈ M.U_V ∧
      (∃ L : PathPair n ≃L[ℝ] PathPair n,
        (L : PathPair n →L[ℝ] PathPair n) = M.dpsi (M.geod p v) ∧
        HasStrictFDerivAt M.psiHomeo.symm (L.symm : PathPair n →L[ℝ] PathPair n) (constPairL (p, v))) ∧
      (∀ s (hs : s ∈ Icc (0 : ℝ) 1), LocalMetric.scalePath (M.geod p v) s hs ∈ M.psiHomeo.source) ∧
      LocalMetric.revPath (M.geod p v) ∈ M.psiHomeo.source)
    (hball_exp : ∀ p ∈ ball M.a₀ r_n, ∀ v : Euc n, M.gnorm p v < ρ_0 →
      v ∈ ball (0 : Euc n) r_e ∧
      M.exp p v ∈ ball M.a₀ r_m ∧
      (p, M.exp p v) ∈ M.EHomeo.target ∧
      M.log p (M.exp p v) = v ∧
      (∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, M.exp p v)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, M.γExt p v t ∈ ball M.a₀ r_m)
    (hball_log : ∀ p ∈ ball M.a₀ r_n, ∀ q ∈ ball M.a₀ r_n,
      (p, q) ∈ M.EHomeo.target ∧
      M.log p q ∈ ball (0 : Euc n) r_e ∧
      M.gnorm p (M.log p q) < ρ_0 / 2 ∧
      M.exp p (M.log p q) = q ∧
      M.ξExt q (M.log q p) 1 = -M.log p q ∧
      ∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
        HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, q))
    {p q : Euc n} (hp : p ∈ ball M.a₀ r_n) (hq : q ∈ ball M.a₀ r_n) :
    dist ((chartAt (Euc n) x₀).symm p) ((chartAt (Euc n) x₀).symm q) = M.gnorm p (M.log p q) := by
  let φ := chartAt (Euc n) x₀
  obtain ⟨htgt_pq, hlog_re, hgn_half, hexp_log, _, _⟩ := hball_log p hp q hq
  set v : Euc n := M.log p q
  have hp_rm : p ∈ ball M.a₀ r_m := Metric.ball_subset_ball (hrn_re.trans hre_rm) hp
  have hp_r1 : p ∈ ball M.a₀ M.r₁ := Metric.ball_subset_ball hrm_lt.le hp_rm
  have hp_rg : p ∈ ball M.a₀ r_g := Metric.ball_subset_ball hrm_rg hp_rm
  have hv_rg : v ∈ ball (0 : Euc n) r_g := Metric.ball_subset_ball (hre_rm.trans hrm_rg) hlog_re
  obtain ⟨htgt_g, hU_g, _, _, _⟩ := hrg p hp_rg v hv_rg
  -- Part 1: Upper bound `dist (φ.symm p) (φ.symm q) ≤ M.gnorm p v` via the geodesic `φ.symm ∘ γExt p v`
  have hupper : dist (φ.symm p) (φ.symm q) ≤ M.gnorm p v := by
    have hγ_cd : ContDiffOn ℝ 1 (M.γExt p v) (Icc 0 1) := by
      rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
      refine ⟨fun t ht => (M.γExt_hasDerivAt htgt_g ht).differentiableAt.differentiableWithinAt, ?_⟩
      have heq : EqOn (derivWithin (M.γExt p v) (Icc 0 1)) (M.ξExt p v) (Icc 0 1) := fun t ht =>
        (M.γExt_hasDerivAt htgt_g ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      have hξ_cont : ContinuousOn (M.ξExt p v) (Icc 0 1) := by
        have hc : Continuous (M.ξExt p v) :=
          continuous_const.sub (continuous_iff_continuousAt.mpr fun s =>
            (intFun_hasDerivAt (M.quadOp (M.geod p v)) s).continuousAt)
        exact hc.continuousOn
      exact hξ_cont.congr heq
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, M.γExt p v t ∈ ball M.a₀ M.r₁ := fun t ht =>
      Metric.ball_subset_ball hrm_lt.le ((hball_exp p hp v (by linarith)).2.2.2.2.2 t ht)
    have hcmd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 (φ.symm ∘ M.γExt p v) (Icc 0 1) := by
      refine (contMDiffOn_extChartAt_symm (I := 𝓡 n) x₀).comp
        (contMDiffOn_iff_contDiffOn.mpr hγ_cd) fun t ht => ?_
      simpa [extChartAt_target] using htgt (hγ_ball t ht)
    have hed : edist (φ.symm p) (φ.symm q) ≤ pathELength (𝓡 n) (φ.symm ∘ M.γExt p v) 0 1 := by
      rw [hRM.out]
      exact riemannianEDist_le_pathELength hcmd
        (by simp [M.γExt_zero]) (by simp [M.γExt_one htgt_g, hexp_log]) zero_le_one
    have hlen : pathELength (𝓡 n) (φ.symm ∘ M.γExt p v) 0 1 = ENNReal.ofReal (M.gnorm p v) := by
      rw [pathELength_eq_lintegral_mfderivWithin_Icc]
      have hcongr : ∀ t ∈ Icc (0 : ℝ) 1,
          ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (φ.symm ∘ M.γExt p v) (Icc 0 1) t 1‖ₑ =
            ENNReal.ofReal (M.gnorm p v) := fun t ht => by
        rw [chart_curve_enorm_eq x₀ M hMa htgt hinner zero_lt_one hγ_cd hγ_ball ht]
        have hder : derivWithin (M.γExt p v) (Icc 0 1) t = M.ξExt p v t :=
          (M.γExt_hasDerivAt htgt_g ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
        rw [hder]
        congr 1
        simp only [LocalMetric.gnorm, M.geod_const_speed htgt_g hU_g ht]
      rw [setLIntegral_congr_fun measurableSet_Icc hcongr, lintegral_const, Measure.restrict_apply_univ,
        Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    rw [hlen, edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (M.gnorm_nonneg _ _)).mp hed
  -- Part 2: Lower bound `M.gnorm p v ≤ dist (φ.symm p) (φ.symm q)` via regularized Gauss Lemma
  have hlower : M.gnorm p v ≤ dist (φ.symm p) (φ.symm q) := by
    by_contra hlt
    push Not at hlt
    let L' : ℝ := (dist (φ.symm p) (φ.symm q) + M.gnorm p v) / 2
    have hL'_gt : dist (φ.symm p) (φ.symm q) < L' := by dsimp [L']; linarith
    have hL'_lt : L' < M.gnorm p v := by dsimp [L']; linarith
    have hL'_pos : 0 < L' := lt_of_le_of_lt dist_nonneg hL'_gt
    have hed_lt : riemannianEDist (𝓡 n) (φ.symm p) (φ.symm q) < ENNReal.ofReal L' := by
      rw [← hRM.out, edist_dist]
      exact ENNReal.ofReal_lt_ofReal_iff hL'_pos |>.mpr hL'_gt
    obtain ⟨γ, hγ0, hγ1, hγ_cmd_glob, hγ_len, -, -⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt hed_lt zero_lt_one
    have hγ_cmd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 γ (Icc 0 1) := hγ_cmd_glob.contMDiffOn
    -- Define the normal ball `V_p = exp p '' {w | M.gnorm p w < ρ_0}` in coordinates and `W_p = φ.symm '' V_p` in `X`
    let V_p : Set (Euc n) := M.exp p '' {w : Euc n | M.gnorm p w < ρ_0}
    let W_p : Set X := φ.symm '' V_p
    have hVp_sub : V_p ⊆ ball M.a₀ r_m := by
      rintro y ⟨w, hw, rfl⟩; exact (hball_exp p hp w hw).2.1
    have hVp_open : IsOpen V_p := by
      rw [isOpen_iff_mem_nhds]
      rintro y ⟨w, hw, rfl⟩
      obtain ⟨_, _, htgt_y, hlog_y, _, _⟩ := hball_exp p hp w hw
      have hcont_log : ContinuousAt (fun z : Euc n => M.gnorm p (M.log p z)) (M.exp p w) := by
        have h1 : ContinuousAt (fun z : Euc n => M.log p z) (M.exp p w) :=
          continuous_snd.continuousAt.comp
            ((M.EHomeo.continuousAt_symm htgt_y).comp (continuousAt_const.prodMk continuousAt_id))
        have h2 : Continuous (fun u : Euc n => M.gnorm p u) := by
          refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
          exact (continuous_const.mul (EuclideanSpace.proj i).continuous).mul (EuclideanSpace.proj j).continuous
        exact h2.continuousAt.comp h1
      have hnhds1 : (fun z : Euc n => (p, z)) ⁻¹' M.EHomeo.target ∈ 𝓝 (M.exp p w) :=
        (continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds (M.EHomeo.open_target.mem_nhds htgt_y)
      have hnhds2 : (fun z : Euc n => M.gnorm p (M.log p z)) ⁻¹' Iio ρ_0 ∈ 𝓝 (M.exp p w) :=
        hcont_log.preimage_mem_nhds (isOpen_Iio.mem_nhds (by rwa [hlog_y]))
      filter_upwards [Filter.inter_mem hnhds1 hnhds2] with z ⟨hz_tgt, hz_gn⟩
      have hfst : (M.EHomeo.symm (p, z)).1 = p := congrArg Prod.fst (M.EHomeo.right_inv hz_tgt)
      have hexp_z : M.exp p (M.log p z) = z := by
        have h1 := M.EHomeo.right_inv hz_tgt
        have h2 : M.EHomeo.symm (p, z) = (p, M.log p z) := Prod.ext hfst rfl
        rw [h2] at h1
        exact congrArg Prod.snd h1
      exact ⟨M.log p z, hz_gn, hexp_z⟩
    have hWp_open : IsOpen W_p := by
      have hsub_tgt : V_p ⊆ φ.target := hVp_sub.trans ((Metric.ball_subset_ball hrm_lt.le).trans htgt)
      have heq : W_p = φ.source ∩ φ ⁻¹' V_p := by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨φ.map_target (hsub_tgt hy), by simpa [φ.right_inv (hsub_tgt hy)] using hy⟩
        · rintro ⟨hx, hφx⟩
          exact ⟨φ x, hφx, φ.left_inv hx⟩
      rw [heq]
      exact φ.continuousOn_toFun.isOpen_inter_preimage φ.open_source hVp_open
    -- Key radial-speed bound on any `[0, b] ⊆ [0, 1]` where `γ(t) ∈ W_p` for all `t ∈ [0, b]`!
    have hradial_bound : ∀ b ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc (0 : ℝ) b, γ t ∈ W_p) →
        M.gnorm p (M.log p (φ (γ b))) ≤ L' := by
      intro b hb hγ_in
      rcases hb.1.eq_or_lt with rfl | hb_pos
      · have hφ0 : φ (γ 0) = p := by rw [hγ0]; exact φ.right_inv (htgt hp_r1)
        have hlog_pp : M.log p p = 0 := by
          have h1 := (hball_exp p hp 0 (by simpa [M.gnorm_zero] using hρ_0)).2.2.2.1
          have h0 : M.exp p 0 = p := by
            have htgt0 := (hrg p hp_rg 0 (mem_ball_self hr_g)).1
            have hU0 := (hrg p hp_rg 0 (mem_ball_self hr_g)).2.1
            have hhom := M.geod_homog htgt0 hU0 (left_mem_Icc.mpr zero_le_one)
              ((hrg p hp_rg 0 (mem_ball_self hr_g)).2.2.2.1 0 (left_mem_Icc.mpr zero_le_one))
            simpa [M.γExt_zero] using hhom
          rwa [h0] at h1
        rw [hφ0, hlog_pp, M.gnorm_zero]; exact hL'_pos.le
      let η : ℝ → Euc n := φ ∘ γ
      have hη_in_Vp : ∀ t ∈ Icc (0 : ℝ) b, η t ∈ V_p := fun t ht => by
        obtain ⟨y, hy, hxy⟩ := hγ_in t ht
        have hy_tgt : y ∈ φ.target := htgt (Metric.ball_subset_ball hrm_lt.le (hVp_sub hy))
        change φ (γ t) ∈ V_p; rw [← hxy, φ.right_inv hy_tgt]; exact hy
      have hη_ball : ∀ t ∈ Icc (0 : ℝ) b, η t ∈ ball M.a₀ M.r₁ := fun t ht =>
        Metric.ball_subset_ball hrm_lt.le (hVp_sub (hη_in_Vp t ht))
      have hγ_src : ∀ t ∈ Icc (0 : ℝ) b, γ t ∈ φ.source := fun t ht => by
        obtain ⟨y, hy, hxy⟩ := hγ_in t ht
        rw [← hxy]; exact φ.map_target (htgt (Metric.ball_subset_ball hrm_lt.le (hVp_sub hy)))
      have hη_cd : ContDiffOn ℝ 1 η (Icc 0 b) := by
        rw [← contMDiffOn_iff_contDiffOn]
        exact (contMDiffOn_extChartAt (I := 𝓡 n) (x := x₀)).comp
          (hγ_cmd.mono (Icc_subset_Icc_right hb.2)) fun t ht => by simpa [extChartAt_source] using hγ_src t ht
      let u : ℝ → Euc n := fun t => M.log p (η t)
      have hu_prop : ∀ t ∈ Icc (0 : ℝ) b, M.gnorm p (u t) < ρ_0 ∧ M.exp p (u t) = η t ∧
          (∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
            HasStrictFDerivAt M.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, η t)) := by
        intro t ht
        obtain ⟨w, hw, hwy⟩ := hη_in_Vp t ht
        obtain ⟨_, _, _, hlog_w, hsymm_w, _⟩ := hball_exp p hp w hw
        have huw : u t = w := by simp only [u, ← hwy, hlog_w]
        rw [huw]; exact ⟨hw, hwy, by rwa [hwy] at hsymm_w⟩
      -- Show `u` has derivative within `Icc 0 b` at every `t ∈ Icc 0 b` and satisfies `fderiv (exp p) (u t) (u' t) = η' t`
      have hu_deriv : ∀ t ∈ Icc (0 : ℝ) b, ∃ u' : Euc n,
          HasDerivWithinAt u u' (Icc 0 b) t ∧
          fderiv ℝ (M.exp p) (u t) u' = derivWithin η (Icc 0 b) t := by
        intro t ht
        obtain ⟨hu_gn, hu_exp, LE, hLE⟩ := hu_prop t ht
        have hη_d : HasDerivWithinAt η (derivWithin η (Icc 0 b) t) (Icc 0 b) t :=
          (hη_cd.differentiableOn one_ne_zero t ht).hasDerivWithinAt
        have hpair_d : HasDerivWithinAt (fun s => (p, η s)) ((0 : Euc n), derivWithin η (Icc 0 b) t) (Icc 0 b) t :=
          (hasDerivWithinAt_const t (Icc 0 b) p).prodMk hη_d
        have hlog_fd : HasFDerivAt (fun y : Euc n => M.log p y)
            ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
              ((LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
                (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)))) (η t) := by
          have h1 := hLE.hasFDerivAt.comp (η t)
            ((hasFDerivAt_const p (η t)).prodMk (hasFDerivAt_id (η t)))
          have h2 := (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasFDerivAt.comp (η t) h1
          have hL : ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
              ((LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
                ((0 : Euc n →L[ℝ] Euc n).prod (ContinuousLinearMap.id ℝ (Euc n))))) =
              ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
                ((LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
                  (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)))) :=
            ContinuousLinearMap.ext fun _ => rfl
          rwa [hL] at h2
        let u' : Euc n := (LE.symm (0, derivWithin η (Icc 0 b) t)).2
        have hud : HasDerivWithinAt u u' (Icc 0 b) t := hlog_fd.comp_hasDerivWithinAt t hη_d
        refine ⟨u', hud, ?_⟩
        have hu_re : u t ∈ ball (0 : Euc n) r_e := (hball_exp p hp (u t) hu_gn).1
        have hu_rg : u t ∈ ball (0 : Euc n) r_g := Metric.ball_subset_ball (hre_rm.trans hrm_rg) hu_re
        have hexp_fd : HasFDerivAt (M.exp p) (fderiv ℝ (M.exp p) (u t)) (u t) :=
          (M.gauss_lemma hrg hp_rg hu_rg u').1.hasFDerivAt
        have hcomp_d : HasDerivWithinAt (fun s => M.exp p (u s)) (fderiv ℝ (M.exp p) (u t) u') (Icc 0 b) t :=
          hexp_fd.comp_hasDerivWithinAt t hud
        have hcomp_eq : HasDerivWithinAt η (fderiv ℝ (M.exp p) (u t) u') (Icc 0 b) t :=
          hcomp_d.congr (fun s hs => (hu_prop s hs).2.1.symm) (hu_exp.symm)
        exact (uniqueDiffOn_Icc hb_pos t ht).eq_deriv _ hcomp_eq hη_d
      -- Regularized radial function `ρ_ε(t) = √(M.inner p (u t) (u t) + ε^2)` for any `ε > 0`
      suffices hε_bd : ∀ ε > 0, M.gnorm p (u b) ≤ L' + ε by
        by_contra hgt; push Not at hgt
        change L' < M.gnorm p (u b) at hgt
        have h1 := hε_bd ((M.gnorm p (u b) - L') / 2) (by linarith)
        linarith
      intro ε hε
      let fε : ℝ → ℝ := fun t => Real.sqrt (M.inner p (u t) (u t) + ε ^ 2)
      -- Show `fε b - fε 0 ≤ ∫ t in (0 : ℝ)..b, M.gnorm (η t) (derivWithin η (Icc 0 b) t)`
      have hfε_deriv : ∀ t ∈ Icc (0 : ℝ) b, ∃ d : ℝ,
          HasDerivWithinAt fε d (Icc 0 b) t ∧ d ≤ M.gnorm (η t) (derivWithin η (Icc 0 b) t) := by
        intro t ht
        obtain ⟨u', hu', hexp_u'⟩ := hu_deriv t ht
        obtain ⟨hu_gn, hu_exp, _⟩ := hu_prop t ht
        have hu_re : u t ∈ ball (0 : Euc n) r_e := (hball_exp p hp (u t) hu_gn).1
        have hu_rg : u t ∈ ball (0 : Euc n) r_g := Metric.ball_subset_ball (hre_rm.trans hrm_rg) hu_re
        obtain ⟨_, hrad, hgauss⟩ := M.gauss_lemma hrg hp_rg hu_rg u'
        -- Derivative of `s ↦ M.inner p (u s) (u s) + ε^2` is `2 * M.inner p (u t) u'`
        have hinner_d : HasDerivWithinAt (fun s => M.inner p (u s) (u s) + ε ^ 2)
            (2 * M.inner p (u t) u') (Icc 0 b) t := by
          have hcoord : ∀ i : Fin n, HasDerivWithinAt (fun s => (u s).ofLp i) (u'.ofLp i) (Icc 0 b) t :=
            fun i => (EuclideanSpace.proj i : Euc n →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hu'
          have hsum : HasDerivWithinAt (fun s => M.inner p (u s) (u s))
              (∑ i, ∑ j, (M.g p i j * u'.ofLp i * (u t).ofLp j + M.g p i j * (u t).ofLp i * u'.ofLp j))
              (Icc 0 b) t := by
            refine HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ => ?_
            have h1 := ((hasDerivWithinAt_const t (Icc 0 b) (M.g p i j)).fun_mul (hcoord i)).fun_mul (hcoord j)
            refine h1.congr_deriv ?_; ring
          have hval : ∑ i, ∑ j, (M.g p i j * u'.ofLp i * (u t).ofLp j + M.g p i j * (u t).ofLp i * u'.ofLp j) =
              2 * M.inner p (u t) u' := by
            have h1 : ∑ i, ∑ j, (M.g p i j * u'.ofLp i * (u t).ofLp j + M.g p i j * (u t).ofLp i * u'.ofLp j) =
                M.inner p u' (u t) + M.inner p (u t) u' := by
              simp only [LocalMetric.inner, ← Finset.sum_add_distrib]
            rw [h1, M.inner_symm hp_r1 u' (u t)]; ring
          rw [hval] at hsum
          exact hsum.add_const (ε ^ 2)
        have hpos_arg : 0 < M.inner p (u t) (u t) + ε ^ 2 := by
          linarith [M.inner_nonneg hp_r1 (u t), sq_pos_of_pos hε]
        have hsqrt_d : HasDerivWithinAt fε ((2 * M.inner p (u t) u') / (2 * fε t)) (Icc 0 b) t :=
          hinner_d.sqrt hpos_arg.ne'
        refine ⟨(2 * M.inner p (u t) u') / (2 * fε t), hsqrt_d, ?_⟩
        -- Bound by Gauss's Lemma + Cauchy-Schwarz + constant speed!
        have hfε_pos : 0 < fε t := Real.sqrt_pos.mpr hpos_arg
        have hgn_le_fε : M.gnorm p (u t) ≤ fε t :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
        have hinner_eq_g : M.inner p (u t) u' =
            M.inner (η t) (M.ξExt p (u t) 1) (derivWithin η (Icc 0 b) t) := by
          rw [← hgauss, hrad, hu_exp, hexp_u']
        have hcs : M.inner p (u t) u' ≤ M.gnorm p (u t) * M.gnorm (η t) (derivWithin η (Icc 0 b) t) := by
          rw [hinner_eq_g]
          have h1 := (le_abs_self _).trans (M.inner_le_gnorm_mul (hη_ball t ht)
            (M.ξExt p (u t) 1) (derivWithin η (Icc 0 b) t))
          obtain ⟨htgt_u, hU_u, _, _, _⟩ := hrg p hp_rg (u t) hu_rg
          have hcs_u := M.geod_const_speed htgt_u hU_u (right_mem_Icc.mpr zero_le_one)
          rw [M.γExt_one htgt_u, hu_exp] at hcs_u
          have hgn_ξ : M.gnorm (η t) (M.ξExt p (u t) 1) = M.gnorm p (u t) := by
            simp only [LocalMetric.gnorm, hcs_u]
          rwa [hgn_ξ] at h1
        rw [div_le_iff₀ (by positivity : 0 < 2 * fε t)]
        calc 2 * M.inner p (u t) u'
            ≤ 2 * (M.gnorm p (u t) * M.gnorm (η t) (derivWithin η (Icc 0 b) t)) := by linarith
          _ ≤ 2 * (fε t * M.gnorm (η t) (derivWithin η (Icc 0 b) t)) := by
              gcongr; exact M.gnorm_nonneg _ _
          _ = M.gnorm (η t) (derivWithin η (Icc 0 b) t) * (2 * fε t) := by ring
      -- Integrate via `g(t) := ∫ s in 0..t, M.gnorm (η s) (derivWithin η (Icc 0 b) s)` and `monotoneOn_of_deriv_nonneg`!
      let spd : ℝ → ℝ := fun t => M.gnorm (η t) (derivWithin η (Icc 0 b) t)
      have hspd_cont : ContinuousOn spd (Icc 0 b) := by
        have hη'_cont : ContinuousOn (derivWithin η (Icc 0 b)) (Icc 0 b) :=
          ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hb_pos)).mp hη_cd).2
        refine Real.continuous_sqrt.comp_continuousOn ?_
        refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
        have hg_c : ContinuousOn (fun t => M.g (η t) i j) (Icc 0 b) :=
          (M.hg_smooth i j).continuousOn.comp hη_cd.continuousOn hη_ball
        have hvi : ContinuousOn (fun t => (derivWithin η (Icc 0 b) t).ofLp i) (Icc 0 b) :=
          (EuclideanSpace.proj i).continuous.comp_continuousOn hη'_cont
        have hvj : ContinuousOn (fun t => (derivWithin η (Icc 0 b) t).ofLp j) (Icc 0 b) :=
          (EuclideanSpace.proj j).continuous.comp_continuousOn hη'_cont
        exact (hg_c.mul hvi).mul hvj
      let spdExt : ℝ → ℝ := fun t => spd (Set.projIcc 0 b hb_pos.le t : ℝ)
      have hspdExt_cont : Continuous spdExt :=
        hspd_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t =>
          (Set.projIcc 0 b hb_pos.le t).2
      let G : ℝ → ℝ := fun t => (∫ s in (0 : ℝ)..t, spdExt s) - fε t
      have hG_mono : MonotoneOn G (Icc 0 b) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 b)
        · have h1 : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, spdExt s) (Icc 0 b) :=
            (continuous_iff_continuousAt.mpr fun t =>
              (intervalIntegral.integral_hasDerivAt_right (hspdExt_cont.intervalIntegrable 0 t)
                (hspdExt_cont.stronglyMeasurableAtFilter _ _) hspdExt_cont.continuousAt).continuousAt).continuousOn
          have h2 : ContinuousOn fε (Icc 0 b) := fun t ht =>
            let ⟨_, hd, _⟩ := hfε_deriv t ht; hd.continuousWithinAt
          exact h1.sub h2
        · intro t ht
          rw [interior_Icc] at ht
          have htI : t ∈ Icc (0 : ℝ) b := ⟨ht.1.le, ht.2.le⟩
          obtain ⟨d, hd, _⟩ := hfε_deriv t htI
          have hG_d : HasDerivAt G (spdExt t - d) t := by
            have h1 := intervalIntegral.integral_hasDerivAt_right (hspdExt_cont.intervalIntegrable 0 t)
              (hspdExt_cont.stronglyMeasurableAtFilter _ _) hspdExt_cont.continuousAt
            exact h1.sub ((hd.mono Ioo_subset_Icc_self).hasDerivAt (isOpen_Ioo.mem_nhds ht))
          exact hG_d.differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have htI : t ∈ Icc (0 : ℝ) b := ⟨ht.1.le, ht.2.le⟩
          obtain ⟨d, hd, hd_le⟩ := hfε_deriv t htI
          have hG_d : HasDerivAt G (spdExt t - d) t := by
            have h1 := intervalIntegral.integral_hasDerivAt_right (hspdExt_cont.intervalIntegrable 0 t)
              (hspdExt_cont.stronglyMeasurableAtFilter _ _) hspdExt_cont.continuousAt
            exact h1.sub ((hd.mono Ioo_subset_Icc_self).hasDerivAt (isOpen_Ioo.mem_nhds ht))
          rw [hG_d.deriv]
          have hproj : spdExt t = spd t := by simp [spdExt, Set.projIcc_of_mem hb_pos.le htI]
          rw [hproj]; linarith
      have hG0b : G 0 ≤ G b := hG_mono (left_mem_Icc.mpr hb_pos.le) (right_mem_Icc.mpr hb_pos.le) hb_pos.le
      have hG0 : G 0 = -ε := by
        have hφ0 : φ (γ 0) = p := by rw [hγ0]; exact φ.right_inv (htgt hp_r1)
        have hu0 : u 0 = 0 := by
          change M.log p (φ (γ 0)) = 0; rw [hφ0]
          have h1 := (hball_exp p hp 0 (by simpa [M.gnorm_zero] using hρ_0)).2.2.2.1
          have h0 : M.exp p 0 = p := by
            have htgt0 := (hrg p hp_rg 0 (mem_ball_self hr_g)).1
            have hU0 := (hrg p hp_rg 0 (mem_ball_self hr_g)).2.1
            have hhom := M.geod_homog htgt0 hU0 (left_mem_Icc.mpr zero_le_one)
              ((hrg p hp_rg 0 (mem_ball_self hr_g)).2.2.2.1 0 (left_mem_Icc.mpr zero_le_one))
            simpa [M.γExt_zero] using hhom
          rwa [h0] at h1
        simp [G, fε, hu0, M.inner_zero_left, Real.sqrt_sq hε.le]
      -- Connect `∫ s in 0..b, spdExt s` to `pathELength (𝓡 n) γ 0 b ≤ pathELength (𝓡 n) γ 0 1 < ofReal L'`
      have hint_le_L' : ∫ s in (0 : ℝ)..b, spdExt s ≤ L' := by
        have hofReal : ENNReal.ofReal (∫ s in (0 : ℝ)..b, spdExt s) = pathELength (𝓡 n) γ 0 b := by
          have hcongr_γ : pathELength (𝓡 n) γ 0 b = pathELength (𝓡 n) (φ.symm ∘ η) 0 b := by
            refine pathELength_congr fun t ht => ?_
            exact (φ.left_inv (hγ_src t ht)).symm
          rw [hcongr_γ, pathELength_eq_lintegral_mfderivWithin_Icc]
          have h1 : ∀ t ∈ Icc (0 : ℝ) b,
              ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) (φ.symm ∘ η) (Icc 0 b) t 1‖ₑ =
                ENNReal.ofReal (spdExt t) := fun t ht => by
            rw [chart_curve_enorm_eq x₀ M hMa htgt hinner hb_pos hη_cd hη_ball ht]
            simp [spdExt, spd, Set.projIcc_of_mem hb_pos.le ht]
          rw [setLIntegral_congr_fun measurableSet_Icc h1,
            ← ofReal_integral_eq_lintegral_ofReal (hspdExt_cont.integrableOn_Icc)
              (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => by
                simp only [spdExt, spd, Set.projIcc_of_mem hb_pos.le ht]; exact M.gnorm_nonneg _ _),
            MeasureTheory.integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hb_pos.le]
        have hle_e : ENNReal.ofReal (∫ s in (0 : ℝ)..b, spdExt s) ≤ ENNReal.ofReal L' := by
          rw [hofReal]
          exact (pathELength_mono le_rfl hb.2).trans hγ_len.le
        exact (ENNReal.ofReal_le_ofReal_iff hL'_pos.le).mp hle_e
      have hgn_le_fε : M.gnorm p (u b) ≤ fε b := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      dsimp [G] at hG0b
      linarith
    -- Step 2A: Show `∀ t ∈ Icc 0 1, γ t ∈ K_p ⊆ W_p` via `IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset`!
    have hL'_lt_ρ : L' < ρ_0 := by linarith
    let B_L' : Set (Euc n) := {w : Euc n | M.gnorm p w ≤ L'}
    have hBL'_comp : IsCompact B_L' := by
      have hsub : B_L' ⊆ closedBall (0 : Euc n) (L' / m_g) := fun w hw => by
        rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hm_g, mul_comm]
        exact (hmbd p (Metric.ball_subset_closedBall hp_rm) w).1.trans hw
      have hclosed : IsClosed B_L' := by
        have hc : Continuous (fun w : Euc n => M.gnorm p w) := by
          refine Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
          exact (continuous_const.mul (EuclideanSpace.proj i).continuous).mul (EuclideanSpace.proj j).continuous
        exact isClosed_Iic.preimage hc
      exact (isCompact_closedBall (0 : Euc n) (L' / m_g)).of_isClosed_subset hclosed hsub
    let K_p : Set X := φ.symm '' (M.exp p '' B_L')
    have hKp_sub_Wp : K_p ⊆ W_p := by
      rintro x ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨M.exp p w, ⟨w, lt_of_le_of_lt hw hL'_lt_ρ, rfl⟩, rfl⟩
    have hKp_closed : IsClosed K_p := by
      have hexp_cont : ContinuousOn (M.exp p) B_L' := fun w hw => by
        have hw_ρ : M.gnorm p w < ρ_0 := lt_of_le_of_lt hw hL'_lt_ρ
        have hw_re : w ∈ ball (0 : Euc n) r_e := (hball_exp p hp w hw_ρ).1
        have hw_rg : w ∈ ball (0 : Euc n) r_g := Metric.ball_subset_ball (hre_rm.trans hrm_rg) hw_re
        exact (M.gauss_lemma hrg hp_rg hw_rg 0).1.continuousAt.continuousWithinAt
      have hφs_cont : ContinuousOn φ.symm (M.exp p '' B_L') :=
        φ.continuousOn_invFun.mono fun y hy => by
          obtain ⟨w, hw, rfl⟩ := hy
          exact htgt (Metric.ball_subset_ball hrm_lt.le (hball_exp p hp w (lt_of_le_of_lt hw hL'_lt_ρ)).2.1)
      exact ((hBL'_comp.image_of_continuousOn hexp_cont).image_of_continuousOn hφs_cont).isClosed
    let A : Set ℝ := γ ⁻¹' K_p
    have h0_mem : 0 ∈ A := by
      show γ 0 ∈ K_p
      rw [hγ0]
      have h0 : M.exp p 0 = p := by
        have htgt0 := (hrg p hp_rg 0 (mem_ball_self hr_g)).1
        have hU0 := (hrg p hp_rg 0 (mem_ball_self hr_g)).2.1
        have hhom := M.geod_homog htgt0 hU0 (left_mem_Icc.mpr zero_le_one)
          ((hrg p hp_rg 0 (mem_ball_self hr_g)).2.2.2.1 0 (left_mem_Icc.mpr zero_le_one))
        simpa [M.γExt_zero] using hhom
      exact ⟨p, ⟨0, by simp [B_L', M.gnorm_zero, hL'_pos.le], h0⟩, rfl⟩
    have hA_closed : IsClosed (A ∩ Icc 0 1) :=
      (hKp_closed.preimage hγ_cmd_glob.continuous).inter isClosed_Icc
    have hIcc_sub_A : Icc (0 : ℝ) 1 ⊆ A := by
      apply hA_closed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset h0_mem
      intro t₁ ht₁ ht₁_mem
      have hγt₁_W : γ t₁ ∈ W_p := hKp_sub_Wp (ht₁_mem (right_mem_Icc.mpr ht₁.1))
      have hnhds : γ ⁻¹' W_p ∈ 𝓝 t₁ :=
        hγ_cmd_glob.continuous.continuousAt.preimage_mem_nhds (hWp_open.mem_nhds hγt₁_W)
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
      have hmem_gt : Ioo t₁ (min 1 (t₁ + δ)) ∈ 𝓝[>] t₁ :=
        Ioo_mem_nhdsGT (lt_min ht₁.2 (by linarith))
      filter_upwards [hmem_gt] with b hb
      have hb01 : b ∈ Icc (0 : ℝ) 1 := ⟨ht₁.1.trans hb.1.le, hb.2.le.trans (min_le_left _ _)⟩
      have hγ_in_b : ∀ t ∈ Icc (0 : ℝ) b, γ t ∈ W_p := fun t ht => by
        by_cases hle : t ≤ t₁
        · exact hKp_sub_Wp (ht₁_mem ⟨ht.1, hle⟩)
        · push Not at hle
          have hdist : dist t t₁ < δ := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            have hb_lt : b < t₁ + δ := lt_of_lt_of_le hb.2 (min_le_right _ _)
            linarith [ht.2]
          exact hδ_sub hdist
      have hgn_le := hradial_bound b hb01 hγ_in_b
      -- Since `γ b ∈ W_p` and `M.gnorm p (M.log p (φ (γ b))) ≤ L'`, we get `γ b ∈ K_p`!
      obtain ⟨y, ⟨w, hw, rfl⟩, hxy⟩ := hγ_in_b b (right_mem_Icc.mpr hb01.1)
      have hy_tgt : M.exp p w ∈ φ.target := htgt (Metric.ball_subset_ball hrm_lt.le (hball_exp p hp w hw).2.1)
      have hφb : φ (γ b) = M.exp p w := by rw [← hxy, φ.right_inv hy_tgt]
      have hlog_b : M.log p (φ (γ b)) = w := by rw [hφb]; exact (hball_exp p hp w hw).2.2.2.1
      rw [hlog_b] at hgn_le
      exact ⟨M.exp p w, ⟨w, hgn_le, rfl⟩, hxy⟩
    -- Step 2B: Apply `hradial_bound` at `b = 1`!
    have hγ_all_in : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ W_p := fun t ht => hKp_sub_Wp (hIcc_sub_A ht)
    have hb1 := hradial_bound 1 (right_mem_Icc.mpr zero_le_one) hγ_all_in
    have hφ1 : φ (γ 1) = q := by
      rw [hγ1]; exact φ.right_inv (htgt (Metric.ball_subset_ball hrm_lt.le (Metric.ball_subset_ball (hrn_re.trans hre_rm) hq)))
    rw [hφ1] at hb1
    linarith
  exact le_antisymm hupper hlower

end PullbackMetric

end Hilbert5H1

end

-- ===== Part B: metric reduction of the target to two local leaves =====

namespace OMA.W_mo_463476

open OMA.S_mo_463476 Manifold Bundle Set Metric
open scoped Manifold Bundle ContDiff Topology ENNReal

section Barrier

-- The lemmas bisect, split_move, of_midpoints, radius_control and hull_convex are copied from
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c2045a802f10cab810f4fb196477d745a632befd/reductions/mo-463476.R1.lean (via LTS Wiki)
-- Credit: @para1lel
-- The lemmas propagate_loc and barrier_loc further down adapt propagate and barrier of the same file.

variable {M : Type*} [MetricSpace M]

lemma bisect (h : HasNPCMidpoints M) (P : M → M → Prop)
    (x y : M) (hxy : P x y)
    (step : ∀ p q, P p q → ∀ m, dist p m = dist p q / 2 → dist m q = dist p q / 2 →
      (∀ z, dist z m ^ 2 ≤ (dist z p ^ 2 + dist z q ^ 2) / 2 - dist p q ^ 2 / 4) →
      P p m ∨ P m q) (δ : ℝ) (hδ : 0 < δ) : ∃ p q, P p q ∧ dist p q < δ := by
  have aux (n : ℕ) : ∃ p q, P p q ∧ dist p q = (1/2 : ℝ)^n * dist x y := by
    induction n with
    | zero => exact ⟨x, y, hxy, by simp⟩
    | succ n ih =>
      obtain ⟨p, q, hp, he⟩ := ih
      obtain ⟨m, hm, hm', hm''⟩ := h p q
      rcases step p q hp m hm hm' hm'' with hl | hr
      · exact ⟨p, m, hl, by rw [hm, he, pow_succ]; ring⟩
      · exact ⟨m, q, hr, by rw [hm', he, pow_succ]; ring⟩
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with d | d
  · exact ⟨x, y, hxy, d.symm.trans_lt hδ⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ d) (show (1/2 : ℝ) < 1 by norm_num)
  obtain ⟨p, q, hp, he⟩ := aux n
  exact ⟨p, q, hp, he.trans_lt ((lt_div_iff₀ d).mp hn)⟩

-- Split movement of a midpoint into a strict first budget and a weak second one.
lemma split_move (h : HasNPCMidpoints M) (x z : M) (A B : ℝ)
    (hA : 0 < A) (hB : 0 ≤ B) (hclose : dist x z < A + B) :
    ∃ u, dist x u < A ∧ dist u z ≤ B := by
  let P (p q : M) := dist x p < A ∧ dist q z ≤ B ∧
    dist x p + dist p q + dist q z ≤ dist x z
  have init : P x z := by simpa [P] using And.intro hA hB
  have step : ∀ p q, P p q → ∀ m, dist p m = dist p q / 2 → dist m q = dist p q / 2 →
      (∀ t, dist t m ^ 2 ≤ (dist t p ^ 2 + dist t q ^ 2) / 2 - dist p q ^ 2 / 4) →
      P p m ∨ P m q := by
    rintro p q ⟨hp,hq,hpq⟩ m he hf _
    have h₁ := dist_triangle x p m
    have h₂ := dist_triangle m q z
    by_cases hxm : dist x m < A
    · exact Or.inr ⟨hxm, hq, by linarith⟩
    exact Or.inl ⟨hp, by linarith, by linarith⟩
  obtain ⟨p,q,⟨hp,hq,hpq⟩,hs⟩ := bisect h P x z init step _ (sub_pos.mpr hclose)
  by_cases hq' : dist x q < A
  · exact ⟨q,hq',hq⟩
  exact ⟨p,hp,by linarith [dist_triangle x p q, dist_triangle p q z]⟩

-- A closed set containing its CAT(0) midpoints contains every point
-- of equality in the triangle inequality.
lemma of_midpoints (h : HasNPCMidpoints M) {S : Set M} (hc : IsClosed S)
    (hm : ∀ p ∈ S, ∀ q ∈ S, ∀ m, dist p m = dist p q / 2 → dist m q = dist p q / 2 →
      (∀ z, dist z m ^ 2 ≤ (dist z p ^ 2 + dist z q ^ 2) / 2 - dist p q ^ 2 / 4) →
      m ∈ S) : IsGeodesicallyConvex S := by
  intro x hx y hy z hz
  let P (p q : M) := p ∈ S ∧ q ∈ S ∧ dist p z + dist z q = dist p q
  have step : ∀ p q, P p q → ∀ m, dist p m = dist p q / 2 → dist m q = dist p q / 2 →
      (∀ t, dist t m ^ 2 ≤ (dist t p ^ 2 + dist t q ^ 2) / 2 - dist p q ^ 2 / 4) →
      P p m ∨ P m q := by
    rintro p q ⟨hp,hq,hpq⟩ m he hf hg
    have hu := hm p hp q hq m he hf hg
    have ht := hg z
    rw [dist_comm z p, ← hpq] at ht
    rcases le_total (dist p z) (dist z q) with hl | hr
    · have h₁ : dist z m ≤ (dist z q - dist p z) / 2 :=
        (sq_le_sq₀ dist_nonneg (by linarith)).mp (by linarith)
      exact Or.inl ⟨hp,hu,by linarith [dist_triangle p z m]⟩
    · have h₁ : dist z m ≤ (dist p z - dist z q) / 2 :=
        (sq_le_sq₀ dist_nonneg (by linarith)).mp (by linarith)
      exact Or.inr ⟨hu,hq,by linarith [dist_triangle m z q, dist_comm z m]⟩
  apply hc.closure_subset
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨p,q,⟨hp,_,hpq⟩,hs⟩ := bisect h P x y ⟨hx,hy,hz⟩ step δ hδ
  exact ⟨p,hp,by linarith [dist_comm z p, dist_nonneg (x := z) (y := q)]⟩

-- We normalize the exponential at the outer boundary. Scaling ε down
-- makes the radius function 2-Lipschitz there.
lemma radius_control (o : M) (R A ε : ℝ) (hR : 0 < R) (hA : 0 < A)
    (hε : 0 < ε) (hsmall : ε * (A * R) ≤ 1) :
    ∃ r : M → ℝ, Continuous r ∧ (∀ p, 0 < r p) ∧
      (∀ p, dist p o ≤ R → r p ≤ ε) ∧
      (∀ p q, dist p o ≤ R → dist q o ≤ R → r q - r p ≤ 2 * dist p q) ∧
      ∀ p q m, dist o m ^ 2 ≤ (dist o p ^ 2 + dist o q ^ 2) / 2 - dist p q ^ 2 / 4 →
        Real.exp (A / 4 * dist p q ^ 2) * r m ≤ (r p + r q) / 2 := by
  let E (p : M) := A * (dist p o ^ 2 - R ^ 2)
  let r (p : M) := ε * Real.exp (E p)
  have pos (p) : 0 < r p := mul_pos hε (Real.exp_pos _)
  have bound (p) (hp : dist p o ≤ R) : r p ≤ ε := by
    have hneg : E p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA.le
      (sub_nonpos.mpr (pow_le_pow_left₀ dist_nonneg hp 2))
    exact mul_le_of_le_one_right hε.le (Real.exp_le_one_iff.mpr hneg)
  refine ⟨r, by unfold r E; fun_prop, pos, bound, ?_, ?_⟩
  · intro p q hp hq
    have exp : r q * (E p - E q + 1) ≤ r p := by
      apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (pos q).le).trans
      unfold r
      rw [mul_assoc, ← Real.exp_add, add_sub_cancel]
    have hdiff : E q - E p ≤ 2 * (A * R) * dist p q := by
      calc
        E q - E p = A * ((dist q o - dist p o) * (dist q o + dist p o)) := by unfold E; ring
        _ ≤ A * (dist p q * (2 * R)) := by
          apply mul_le_mul_of_nonneg_left _ hA.le
          exact mul_le_mul (by linarith [dist_triangle q p o, dist_comm p q])
            (by linarith) (by positivity) dist_nonneg
        _ = _ := by ring
    calc
      r q - r p ≤ r q * (E q - E p) := by linarith
      _ ≤ ε * (2 * (A * R) * dist p q) := by
        exact (mul_le_mul_of_nonneg_left hdiff (pos q).le).trans
          (mul_le_mul_of_nonneg_right (bound _ hq) (by positivity))
      _ = 2 * dist p q * (ε * (A * R)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsmall
  · intro p q m hm
    rw [dist_comm o p, dist_comm o q, dist_comm o m] at hm
    have hle : A / 4 * dist p q ^ 2 + E m ≤ (E p + E q) / 2 := by
      unfold E
      linarith [mul_le_mul_of_nonneg_left hm hA.le]
    have am : Real.exp ((E p + E q) / 2) ≤ (Real.exp (E p) + Real.exp (E q)) / 2 := by
      apply (sq_le_sq₀ (Real.exp_pos _).le (by positivity)).mp
      rw [sq, ← Real.exp_add, add_halves, Real.exp_add]
      linarith [sq_nonneg (Real.exp (E p) - Real.exp (E q))]
    unfold r
    rw [mul_left_comm, ← Real.exp_add]
    calc
      _ ≤ ε * ((Real.exp (E p) + Real.exp (E q)) / 2) :=
        mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr hle).trans am) hε.le
      _ = _ := by ring

lemma hull_convex (F : Set M) : IsGeodesicallyConvex (geodesicHull F) := by
  intro a ha b hb z hz
  exact mem_sInter.mpr fun V hV => hV.2 a (mem_sInter.mp ha V hV) b (mem_sInter.mp hb V hV) z hz


-- ===== New in this file: segments of a CAT(0) space and a localized barrier =====

lemma npc_of_mid (h : HasNPCMidpoints M) (p q m : M)
    (hpm : dist p m = dist p q / 2) (hmq : dist m q = dist p q / 2) (z : M) :
    dist z m ^ 2 ≤ (dist z p ^ 2 + dist z q ^ 2) / 2 - dist p q ^ 2 / 4 := by
  obtain ⟨m', h1, h2, h3⟩ := h p q
  have hm := h3 m
  rw [dist_comm m p, hpm, hmq] at hm
  have e : ((dist p q / 2) ^ 2 + (dist p q / 2) ^ 2) / 2 - dist p q ^ 2 / 4 = 0 := by ring
  have h0 : dist m m' ^ 2 ≤ 0 := by linarith
  have h00 : dist m m' = 0 :=
    (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h0 (sq_nonneg _))
  rw [dist_eq_zero.mp h00]
  exact h3 z

lemma seg_dist (h : HasNPCMidpoints M) {x y p p' : M}
    (hp : dist x p + dist p y = dist x y) (hp' : dist x p' + dist p' y = dist x y) :
    dist p p' = |dist x p - dist x p'| := by
  refine le_antisymm ?_ (by rw [dist_comm x p, dist_comm x p']; exact abs_dist_sub_le p p' x)
  by_contra hc
  rw [not_le] at hc
  obtain ⟨m, h1, h2, h3⟩ := h p p'
  have hx := h3 x
  have hy := h3 y
  have e2 : (dist x p - dist x p') ^ 2 < dist p p' ^ 2 := by
    calc (dist x p - dist x p') ^ 2 = |dist x p - dist x p'| ^ 2 := (sq_abs _).symm
      _ < dist p p' ^ 2 := pow_lt_pow_left₀ hc (abs_nonneg _) two_ne_zero
  have hpy : dist y p = dist x y - dist x p := by rw [dist_comm]; linarith
  have hpy' : dist y p' = dist x y - dist x p' := by rw [dist_comm]; linarith
  rw [hpy, hpy'] at hy
  have a0 := dist_nonneg (x := x) (y := p)
  have a0' := dist_nonneg (x := x) (y := p')
  have b0 := dist_nonneg (x := p) (y := y)
  have b0' := dist_nonneg (x := p') (y := y)
  have k1 : dist x m < (dist x p + dist x p') / 2 := by
    by_contra hk
    rw [not_lt] at hk
    have hsq := pow_le_pow_left₀ (by positivity) hk 2
    have key : ((dist x p + dist x p') / 2) ^ 2
        = (dist x p ^ 2 + dist x p' ^ 2) / 2 - (dist x p - dist x p') ^ 2 / 4 := by ring
    linarith
  have k2 : dist y m < dist x y - (dist x p + dist x p') / 2 := by
    by_contra hk
    rw [not_lt] at hk
    have hsq := pow_le_pow_left₀ (by linarith) hk 2
    have key : (dist x y - (dist x p + dist x p') / 2) ^ 2
        = ((dist x y - dist x p) ^ 2 + (dist x y - dist x p') ^ 2) / 2
          - (dist x p - dist x p') ^ 2 / 4 := by ring
    linarith
  linarith [dist_triangle x m y, dist_comm y m]

lemma exists_approx (h : HasNPCMidpoints M) (x y : M) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ dist x y)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ p, dist x p + dist p y = dist x y ∧ |dist x p - t| < δ := by
  let P (p q : M) := dist x p + dist p y = dist x y ∧ dist x q + dist q y = dist x y ∧
    dist x p ≤ t ∧ t ≤ dist x q ∧ dist x q - dist x p = dist p q
  have init : P x y := ⟨by simp, by simp, by simpa using ht0, ht, by simp⟩
  have step : ∀ p q, P p q → ∀ m, dist p m = dist p q / 2 → dist m q = dist p q / 2 →
      (∀ z, dist z m ^ 2 ≤ (dist z p ^ 2 + dist z q ^ 2) / 2 - dist p q ^ 2 / 4) →
      P p m ∨ P m q := by
    rintro p q ⟨hp, hq, hpt, htq, hpq⟩ m he hf _
    have h₁ := dist_triangle x p m
    have h₂ := dist_triangle m q y
    have h₃ := dist_triangle x m y
    have e1 : dist x m = dist x p + dist p q / 2 := by linarith
    have e2 : dist m y = dist p q / 2 + dist q y := by linarith
    by_cases htm : t ≤ dist x m
    · exact Or.inl ⟨hp, by linarith, hpt, htm, by linarith⟩
    · exact Or.inr ⟨by linarith, hq, by linarith, htq, by linarith⟩
  obtain ⟨p, q, ⟨hp, hq, hpt, htq, hpq⟩, hs⟩ := bisect h P x y init step δ hδ
  exact ⟨p, hp, by rw [abs_lt]; constructor <;> linarith⟩

lemma exists_between [CompleteSpace M] (h : HasNPCMidpoints M) (x y : M) (t : ℝ)
    (ht0 : 0 ≤ t) (ht : t ≤ dist x y) :
    ∃ w, dist x w + dist w y = dist x y ∧ dist x w = t := by
  have key : ∀ n : ℕ, ∃ p, dist x p + dist p y = dist x y ∧
      |dist x p - t| < 1 / ((n : ℝ) + 1) :=
    fun n => exists_approx h x y t ht0 ht _ (by positivity)
  choose p hp hpt using key
  have mono : ∀ {N n : ℕ}, N ≤ n → 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    intro N n hn
    apply one_div_le_one_div_of_le (by positivity)
    have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hc : CauchySeq p := by
    refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) ?_ ?_
    · intro n m N hn hm
      rw [seg_dist h (hp n) (hp m)]
      have h1 := abs_lt.mp (hpt n)
      have h2 := abs_lt.mp (hpt m)
      have hn' := mono hn
      have hm' := mono hm
      rw [abs_le]
      constructor <;> linarith
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simpa using this
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  have l1 : Filter.Tendsto (fun n => dist x (p n)) Filter.atTop (𝓝 (dist x w)) :=
    tendsto_const_nhds.dist hw
  have l2 : Filter.Tendsto (fun n => dist (p n) y) Filter.atTop (𝓝 (dist w y)) :=
    hw.dist tendsto_const_nhds
  have l3 : Filter.Tendsto (fun n => dist x (p n)) Filter.atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact (hpt n).trans_le ((mono hn).trans hN.le)
  have e : dist x w = t := tendsto_nhds_unique l1 l3
  refine ⟨w, ?_, e⟩
  have l4 := l1.add l2
  have l5 : (fun n => dist x (p n) + dist (p n) y) = fun _ => dist x y := funext hp
  rw [l5] at l4
  exact (tendsto_nhds_unique l4 tendsto_const_nhds).symm ▸ rfl

lemma closedBall_convex (h : HasNPCMidpoints M) (o : M) (R : ℝ) (hR : 0 < R) :
    IsGeodesicallyConvex (closedBall o R) := by
  apply of_midpoints h isClosed_closedBall
  intro x hx y hy m he hf' hg
  rw [mem_closedBall] at hx hy ⊢
  have ht := hg o
  rw [dist_comm o m, dist_comm o x, dist_comm o y] at ht
  exact (sq_le_sq₀ dist_nonneg hR.le).mp (by
    linarith [sq_nonneg (dist x y), pow_le_pow_left₀ dist_nonneg hx 2,
      pow_le_pow_left₀ dist_nonneg hy 2])

lemma seg_compact [CompleteSpace M] (h : HasNPCMidpoints M) (x y : M) :
    IsCompact {p : M | dist x p + dist p y = dist x y} := by
  classical
  let γ : ℝ → M := fun t => if ht : 0 ≤ t ∧ t ≤ dist x y then
    Classical.choose (exists_between h x y t ht.1 ht.2) else x
  have hγ : ∀ t, 0 ≤ t → t ≤ dist x y →
      dist x (γ t) + dist (γ t) y = dist x y ∧ dist x (γ t) = t := by
    intro t h0 h1
    have e : γ t = Classical.choose (exists_between h x y t h0 h1) := dif_pos ⟨h0, h1⟩
    rw [e]
    exact Classical.choose_spec (exists_between h x y t h0 h1)
  have hcont : ContinuousOn γ (Icc 0 (dist x y)) := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε, hε, fun a ha hab => ?_⟩
    rw [seg_dist h (hγ a ha.1 ha.2).1 (hγ b hb.1 hb.2).1, (hγ a ha.1 ha.2).2,
      (hγ b hb.1 hb.2).2]
    rwa [Real.dist_eq] at hab
  have himg : {p : M | dist x p + dist p y = dist x y} = γ '' Icc 0 (dist x y) := by
    ext p
    constructor
    · intro hp
      have hp' : dist x p + dist p y = dist x y := hp
      have hp0 : dist x p ≤ dist x y := by
        have := dist_nonneg (x := p) (y := y)
        linarith
      refine ⟨dist x p, ⟨dist_nonneg, hp0⟩, ?_⟩
      have e := seg_dist h (hγ _ dist_nonneg hp0).1 hp'
      rw [(hγ _ dist_nonneg hp0).2, sub_self, abs_zero] at e
      exact dist_eq_zero.mp e
    · rintro ⟨t, ht, rfl⟩
      exact (hγ t ht.1 ht.2).1
  rw [himg]
  exact isCompact_Icc.image_of_continuousOn hcont

lemma propagate_loc (h : HasNPCMidpoints M) (o : M) (R C₁ C₂ ρ : ℝ)
    (h₁ : ∀ x y m u : M, dist x o ≤ R → dist y o ≤ R → dist x y ≤ ρ →
      dist x m = dist x y / 2 → dist m y = dist x y / 2 → dist m u ≤ 1 →
      ∃ a b : M, dist a b = dist x y ∧ dist a u = dist a b / 2 ∧
        dist u b = dist a b / 2 ∧
        dist a x ≤ Real.exp (C₁ * dist x y ^ 2) * dist m u ∧
        dist b y ≤ Real.exp (C₁ * dist x y ^ 2) * dist m u)
    (h₂ : ∀ a b u z : M, dist a o ≤ R + 1 → dist b o ≤ R + 1 → dist a b ≤ ρ →
      dist a u = dist a b / 2 → dist u b = dist a b / 2 → dist u z ≤ dist a b →
      ∃ c : M, dist a z = dist a c / 2 ∧ dist z c = dist a c / 2 ∧
        dist c b ≤ 2 * Real.exp (C₂ * dist a b ^ 2) * dist u z)
    (C : ℝ) (hC : 0 < C) (hC₁ : C₁ ≤ C) (hC₂ : C₂ ≤ C)
    {V : Set M} (hv : IsGeodesicallyConvex V)
    (x y m : M) (hx : dist x o ≤ R) (hy : dist y o ≤ R) (hρ : dist x y ≤ ρ)
    (he : dist x m = dist x y / 2) (hf : dist m y = dist x y / 2)
    (s t r : ℝ) (hs : 0 < s) (ht : s ≤ t) (hs' : s ≤ 1) (hd : t - s ≤ 2 * dist x y)
    (hr : Real.exp (C * dist x y ^ 2) * r ≤ (s + t) / 2)
    (hx' : ball x s ⊆ V) (hy' : ball y t ⊆ V) : ball m r ⊆ V := by
  intro z hz
  let L := Real.exp (C * dist x y ^ 2)
  have hL : 1 ≤ L := Real.one_le_exp_iff.mpr (by positivity)
  have hL' : 0 < L := Real.exp_pos _
  have near : dist m z < s / L + (t - s) / (2 * L) := by
    have h : L * dist m z < (s + t) / 2 :=
      (mul_lt_mul_of_pos_left ((dist_comm _ _).trans_lt (mem_ball.mp hz)) hL').trans_le hr
    field_simp
    linarith
  obtain ⟨u, hu, huz⟩ := split_move h m z (s / L) ((t - s) / (2 * L))
    (div_pos hs hL') (div_nonneg (sub_nonneg.mpr ht) (by positivity)) near
  have hu₁ : dist m u ≤ 1 := hu.le.trans (div_le_self hs.le hL |>.trans hs')
  have h₃ : Real.exp (C₁ * dist x y ^ 2) * dist m u < s := by
    have hh : Real.exp (C₁ * dist x y ^ 2) ≤ L :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC₁ (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_right hh dist_nonneg).trans_lt ((mul_comm _ _).trans_lt
      ((lt_div_iff₀ hL').mp hu))
  obtain ⟨a, b, hab, hau, hub, ha, hb⟩ := h₁ x y m u hx hy hρ he hf hu₁
  have ha' := ha.trans_lt h₃
  have hb' := hb.trans_lt h₃
  have hau' : dist a o ≤ R + 1 := by linarith [dist_triangle a x o]
  have hbu' : dist b o ≤ R + 1 := by linarith [dist_triangle b y o]
  have hud : dist u z ≤ dist a b := by
    rw [hab]
    refine huz.trans ((div_le_iff₀ (by positivity : (0:ℝ) < 2 * L)).mpr ?_)
    nlinarith [dist_nonneg (x := x) (y := y)]
  obtain ⟨c, haz, hzc, hc⟩ := h₂ a b u z hau' hbu' (hab.le.trans hρ) hau hub hud
  rw [hab] at hc
  have hcb : dist c b ≤ t - s := by
    have hh : Real.exp (C₂ * dist x y ^ 2) ≤ L :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC₂ (sq_nonneg _))
    refine hc.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh zero_le_two)
      dist_nonneg).trans ?_)
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : (0:ℝ) < 2 * L)).mp huz
  have hcy : dist c y < t := by linarith [dist_triangle c b y]
  exact hv a (hx' ha') c (hy' hcy) z (by linarith)

-- Chaining the local translation in the size of the displacement of the midpoint.
lemma chain_translate [CompleteSpace M] (h : HasNPCMidpoints M) (o : M) (R C ρ : ℝ)
    (hρ1 : ρ ≤ 1)
    (h₁ : ∀ x y m u : M, dist x o ≤ R + 2 → dist y o ≤ R + 2 → dist x y ≤ ρ →
      dist x m = dist x y / 2 → dist m y = dist x y / 2 → dist m u ≤ dist x y →
      ∃ a b : M, dist a b = dist x y ∧ dist a u = dist a b / 2 ∧
        dist u b = dist a b / 2 ∧
        dist a x ≤ Real.exp (C * dist x y ^ 2) * dist m u ∧
        dist b y ≤ Real.exp (C * dist x y ^ 2) * dist m u) :
    ∀ x y m u : M, dist x o ≤ R → dist y o ≤ R → dist x y ≤ ρ →
      dist x m = dist x y / 2 → dist m y = dist x y / 2 → dist m u ≤ 1 →
      ∃ a b : M, dist a b = dist x y ∧ dist a u = dist a b / 2 ∧
        dist u b = dist a b / 2 ∧
        dist a x ≤ Real.exp (C * dist x y ^ 2) * dist m u ∧
        dist b y ≤ Real.exp (C * dist x y ^ 2) * dist m u := by
  have aux : ∀ N : ℕ, ∀ x y m u : M, dist x y ≤ ρ →
      dist x m = dist x y / 2 → dist m y = dist x y / 2 →
      dist m o + dist m u ≤ R + 3 / 2 → dist m u ≤ N * dist x y →
      ∃ a b : M, dist a b = dist x y ∧ dist a u = dist a b / 2 ∧
        dist u b = dist a b / 2 ∧
        dist a x ≤ Real.exp (C * dist x y ^ 2) * dist m u ∧
        dist b y ≤ Real.exp (C * dist x y ^ 2) * dist m u := by
    intro N
    induction N with
    | zero =>
      intro x y m u hρ he hf hb hN
      have hmu : dist m u = 0 := le_antisymm (by simpa using hN) dist_nonneg
      have hum : u = m := (dist_eq_zero.mp hmu).symm
      subst hum
      exact ⟨x, y, rfl, he, hf, by simp, by simp⟩
    | succ N ih =>
      intro x y m u hρ he hf hb hN
      have dxy := dist_nonneg (x := x) (y := y)
      have dmu := dist_nonneg (x := m) (y := u)
      have hxo : dist x o ≤ R + 2 := by
        have := dist_triangle x m o
        linarith
      have hyo : dist y o ≤ R + 2 := by
        have := dist_triangle y m o
        rw [dist_comm y m] at this
        linarith
      by_cases hsmall : dist m u ≤ dist x y
      · exact h₁ x y m u hxo hyo hρ he hf hsmall
      · rw [not_le] at hsmall
        obtain ⟨u', hu'b, hu'⟩ := exists_between h m u (dist m u - dist x y)
          (by linarith) (by linarith)
        have hu'u : dist u' u = dist x y := by linarith
        have hcast : ((N + 1 : ℕ) : ℝ) * dist x y = N * dist x y + dist x y := by
          push_cast; ring
        obtain ⟨a', b', hab', hau', hub', ha', hb'⟩ := ih x y m u' hρ he hf
          (by linarith) (by linarith)
        have t2 := dist_triangle u' m o
        rw [dist_comm u' m] at t2
        have ha'o : dist a' o ≤ R + 2 := by
          have t1 := dist_triangle a' u' o
          linarith
        have hb'o : dist b' o ≤ R + 2 := by
          have t1 := dist_triangle b' u' o
          rw [dist_comm b' u'] at t1
          linarith
        obtain ⟨a, b, hab, hau, hub, ha, hb''⟩ := h₁ a' b' u' u ha'o hb'o (hab'.le.trans hρ)
          hau' hub' (by rw [hab', hu'u])
        rw [hab'] at hab ha hb''
        refine ⟨a, b, hab, hau, hub, ?_, ?_⟩
        · calc dist a x ≤ dist a a' + dist a' x := dist_triangle _ _ _
            _ ≤ Real.exp (C * dist x y ^ 2) * dist u' u
                + Real.exp (C * dist x y ^ 2) * dist m u' := add_le_add ha ha'
            _ = Real.exp (C * dist x y ^ 2) * dist m u := by
              rw [← mul_add, add_comm, hu'b]
        · calc dist b y ≤ dist b b' + dist b' y := dist_triangle _ _ _
            _ ≤ Real.exp (C * dist x y ^ 2) * dist u' u
                + Real.exp (C * dist x y ^ 2) * dist m u' := add_le_add hb'' hb'
            _ = Real.exp (C * dist x y ^ 2) * dist m u := by
              rw [← mul_add, add_comm, hu'b]
  intro x y m u hx hy hρ he hf hu
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with d0 | dpos
  · have hxy : x = y := dist_eq_zero.mp d0.symm
    have hxm : x = m := by
      apply dist_eq_zero.mp
      rw [he, ← d0]
      simp
    subst hxy
    subst hxm
    exact ⟨u, u, by simp, by simp, by simp, by simp [dist_comm], by simp [dist_comm]⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (1 / dist x y)
    refine aux N x y m u hρ he hf ?_ ?_
    · have := dist_triangle m x o
      rw [dist_comm m x, he] at this
      linarith
    · calc dist m u ≤ 1 := hu
        _ = (1 / dist x y) * dist x y := by field_simp
        _ ≤ N * dist x y := mul_le_mul_of_nonneg_right hN dpos.le

lemma ball_sub_of_le_infDist {V : Set M} {p : M} {τ : ℝ} (hle : τ ≤ Metric.infDist p Vᶜ) :
    ball p τ ⊆ V := by
  intro z hz
  by_contra hzV
  have hd := Metric.infDist_le_dist_of_mem (x := p) (show z ∈ Vᶜ from hzV)
  rw [mem_ball'] at hz
  linarith

lemma le_infDist_of_ball_sub {V : Set M} {p : M} {τ : ℝ} (hne : (Vᶜ).Nonempty)
    (hsub : ball p τ ⊆ V) : τ ≤ Metric.infDist p Vᶜ := by
  rw [Metric.le_infDist hne]
  intro z hz
  by_contra hlt
  rw [not_le] at hlt
  exact hz (hsub (mem_ball'.mpr hlt))

-- The barrier, using the two geometric inputs only for segments of length at most ρ.
-- The global step is a minimum argument along the segment, which is compact.
lemma barrier_loc [CompleteSpace M] (h : HasNPCMidpoints M) (o : M) (R C₁ C₂ ρ : ℝ)
    (hR : 0 < R) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hρ : 0 < ρ)
    (h₁ : ∀ x y m u : M, dist x o ≤ R → dist y o ≤ R → dist x y ≤ ρ →
      dist x m = dist x y / 2 → dist m y = dist x y / 2 → dist m u ≤ 1 →
      ∃ a b : M, dist a b = dist x y ∧ dist a u = dist a b / 2 ∧
        dist u b = dist a b / 2 ∧
        dist a x ≤ Real.exp (C₁ * dist x y ^ 2) * dist m u ∧
        dist b y ≤ Real.exp (C₁ * dist x y ^ 2) * dist m u)
    (h₂ : ∀ a b u z : M, dist a o ≤ R + 1 → dist b o ≤ R + 1 → dist a b ≤ ρ →
      dist a u = dist a b / 2 → dist u b = dist a b / 2 → dist u z ≤ dist a b →
      ∃ c : M, dist a z = dist a c / 2 ∧ dist z c = dist a c / 2 ∧
        dist c b ≤ 2 * Real.exp (C₂ * dist a b ^ 2) * dist u z)
    (F W : Set M) (hf : F.Finite) (hw : F ⊆ interior W)
    (hr : ∀ x ∈ F, dist x o ≤ R) :
    closure (geodesicHull F) ⊆ interior (geodesicHull W) := by
  obtain ⟨δ, hδ, hh⟩ := hf.isCompact.exists_thickening_subset_open isOpen_interior hw
  let V := geodesicHull W
  have hVc : IsGeodesicallyConvex V := hull_convex W
  have hwv : W ⊆ V := fun _ h => mem_sInter.mpr fun _ h' => h'.1 h
  by_cases hne : (Vᶜ).Nonempty
  swap
  · have hVu : V = univ := by
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
      exact hne
    change closure (geodesicHull F) ⊆ interior V
    rw [hVu, interior_univ]
    exact subset_univ _
  let C := C₁ + C₂
  let A := 4 * (C + 1)
  have hC : 0 < C := by unfold C; positivity
  have hA : 0 < A := by unfold A; positivity
  have hA4 : A / 4 = C + 1 := by unfold A; ring
  let ε := min (min δ 1) (1 / (A * R))
  have hε : 0 < ε := by unfold ε; positivity
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hε' : ε ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hsmall : ε * (A * R) ≤ 1 := (le_div_iff₀ (mul_pos hA hR)).mp (min_le_right _ _)
  obtain ⟨r, hcont, hpos, hbound, hdiff, hmid⟩ := radius_control o R A ε hR hA hε hsmall
  let ψ : M → ℝ := fun p => Metric.infDist p Vᶜ / r p
  have hψc : Continuous ψ :=
    (Metric.continuous_infDist_pt _).div hcont (fun p => (hpos p).ne')
  let S := {p : M | dist p o ≤ R ∧ 1 ≤ ψ p}
  have sc : IsClosed S :=
    IsClosed.inter (isClosed_le (continuous_id.dist continuous_const) continuous_const)
      (isClosed_le continuous_const hψc)
  have ball_of : ∀ p (μ : ℝ), μ ≤ ψ p → ball p (μ * r p) ⊆ V := by
    intro p μ hμ
    exact ball_sub_of_le_infDist ((le_div_iff₀ (hpos p)).mp hμ)
  have of_ball : ∀ p (τ : ℝ), ball p τ ⊆ V → τ / r p ≤ ψ p := by
    intro p τ hsub
    exact div_le_div_of_nonneg_right (le_infDist_of_ball_sub hne hsub) (hpos p).le
  have fs : F ⊆ S := by
    intro p hp
    refine ⟨hr p hp, ?_⟩
    have hb : ball p (r p) ⊆ V := fun z hz => hwv (interior_subset (hh
      (mem_thickening_iff.mpr ⟨p, hp,
        (mem_ball.mp hz).trans_le ((hbound p (hr p hp)).trans hεδ)⟩)))
    have hq := of_ball p (r p) hb
    rwa [div_self (hpos p).ne'] at hq
  have sv : S ⊆ interior V := fun p hp => mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨r p, hpos p, by simpa using ball_of p 1 hp.2⟩)
  refine (closure_minimal (sInter_subset_of_mem (S := {U : Set M | F ⊆ U ∧ IsGeodesicallyConvex U})
    (show S ∈ {U : Set M | F ⊆ U ∧ IsGeodesicallyConvex U} from ⟨fs, ?_⟩)) sc).trans sv
  intro x hx y hy z hz
  have hcb := closedBall_convex h o R hR
  have hzR : dist z o ≤ R :=
    mem_closedBall.mp (hcb x (mem_closedBall.mpr hx.1) y (mem_closedBall.mpr hy.1) z hz)
  refine ⟨hzR, ?_⟩
  let I := {p : M | dist x p + dist p y = dist x y}
  have hI : IsCompact I := seg_compact h x y
  have hxI : x ∈ I := by simp [I]
  have hzI : z ∈ I := hz
  have hIR : ∀ p ∈ I, dist p o ≤ R := fun p hp =>
    mem_closedBall.mp (hcb x (mem_closedBall.mpr hx.1) y (mem_closedBall.mpr hy.1) p hp)
  have hxV : x ∈ V := ball_of x 1 hx.2 (mem_ball_self (by simpa using hpos x))
  have hyV : y ∈ V := ball_of y 1 hy.2 (mem_ball_self (by simpa using hpos y))
  have hIV : ∀ p ∈ I, p ∈ V := fun p hp => hVc x hxV y hyV p hp
  have nb : ∀ p ∈ I, p ≠ x → p ≠ y → ∃ s : ℝ, 0 < s ∧ 2 * s ≤ ρ ∧ ∃ p₁ ∈ I, ∃ p₂ ∈ I,
      dist x p₁ = dist x p - s ∧ dist x p₂ = dist x p + s ∧
      dist p₁ p = s ∧ dist p p₂ = s ∧ dist p₁ p₂ = 2 * s := by
    intro p hp hpx hpy
    have hp' : dist x p + dist p y = dist x y := hp
    have a0 : 0 < dist x p := dist_pos.mpr (Ne.symm hpx)
    have b0 : 0 < dist p y := dist_pos.mpr hpy
    let s := min (min (dist x p) (dist p y)) (ρ / 2)
    have hs : 0 < s := lt_min (lt_min a0 b0) (by linarith)
    have hs1 : s ≤ dist x p := (min_le_left _ _).trans (min_le_left _ _)
    have hs2 : s ≤ dist p y := (min_le_left _ _).trans (min_le_right _ _)
    have hs3 : s ≤ ρ / 2 := min_le_right _ _
    obtain ⟨p₁, hp₁, e₁⟩ := exists_between h x y (dist x p - s) (by linarith) (by linarith)
    obtain ⟨p₂, hp₂, e₂⟩ := exists_between h x y (dist x p + s) (by linarith) (by linarith)
    refine ⟨s, hs, by linarith, p₁, hp₁, p₂, hp₂, e₁, e₂, ?_, ?_, ?_⟩
    · rw [seg_dist h hp₁ hp', e₁, abs_of_nonpos (by linarith)]
      ring
    · rw [seg_dist h hp' hp₂, e₂, abs_of_nonpos (by linarith)]
      ring
    · rw [seg_dist h hp₁ hp₂, e₁, e₂, abs_of_nonpos (by linarith)]
      ring
  -- Step 1: the depth ratio is positive on the whole segment.
  have hpos' : ∀ p ∈ I, 0 < ψ p := by
    by_contra hcon
    simp only [not_forall, not_lt] at hcon
    obtain ⟨p₀, hp₀I, hp₀⟩ := hcon
    let Z := I ∩ {p | ψ p ≤ 0}
    have hZ : IsCompact Z := hI.inter_right (isClosed_le hψc continuous_const)
    obtain ⟨q, hqZ, hqmin⟩ := hZ.exists_isMinOn (f := fun p => dist x p) ⟨p₀, hp₀I, hp₀⟩
      (continuous_const.dist continuous_id).continuousOn
    have hq0 : ψ q ≤ 0 := hqZ.2
    have hqx : q ≠ x := by
      intro e
      rw [e] at hq0
      linarith [hx.2]
    have hqy : q ≠ y := by
      intro e
      rw [e] at hq0
      linarith [hy.2]
    obtain ⟨s, hs, hsρ, p₁, hp₁, p₂, hp₂, e₁, e₂, d₁, d₂, d₁₂⟩ := nb q hqZ.1 hqx hqy
    have hp₁pos : 0 < ψ p₁ := by
      by_contra hc
      rw [not_lt] at hc
      have hle : dist x q ≤ dist x p₁ := isMinOn_iff.mp hqmin p₁ ⟨hp₁, hc⟩
      linarith
    let σ := Metric.infDist p₁ Vᶜ
    have hσ : 0 < σ := (div_pos_iff_of_pos_right (hpos p₁)).mp hp₁pos
    have hb₁ : ball p₁ σ ⊆ V := ball_sub_of_le_infDist le_rfl
    have hd21 : dist p₂ p₁ = 2 * s := by rw [dist_comm]; exact d₁₂
    let E := 2 * Real.exp (C₂ * dist p₂ p₁ ^ 2)
    have hE : 0 < E := by unfold E; positivity
    let τ := min (2 * s) (σ / E)
    have hτ : 0 < τ := lt_min (by linarith) (div_pos hσ hE)
    have hbq : ball q τ ⊆ V := by
      intro w hw
      rw [mem_ball'] at hw
      obtain ⟨c, hc1, hc2, hc3⟩ := h₂ p₂ p₁ q w (by linarith [hIR p₂ hp₂])
        (by linarith [hIR p₁ hp₁]) (by rw [hd21]; exact hsρ)
        (by rw [hd21, dist_comm, d₂]; ring) (by rw [hd21, dist_comm, d₁]; ring)
        (by rw [hd21]; exact hw.le.trans (min_le_left _ _))
      have hcV : c ∈ V := hb₁ (by
        rw [mem_ball]
        calc dist c p₁ ≤ E * dist q w := hc3
          _ < E * (σ / E) := mul_lt_mul_of_pos_left (hw.trans_le (min_le_right _ _)) hE
          _ = σ := by field_simp)
      exact hVc p₂ (hIV p₂ hp₂) c hcV w (by linarith)
    have hfin := of_ball q τ hbq
    have hqpos : 0 < ψ q := lt_of_lt_of_le (div_pos hτ (hpos q)) hfin
    linarith
  -- Step 2: the minimum of the depth ratio over the segment is at least 1.
  obtain ⟨q, hqI, hqmin⟩ := hI.exists_isMinOn ⟨x, hxI⟩ hψc.continuousOn
  have hmin : ∀ p ∈ I, ψ q ≤ ψ p := fun p hp => isMinOn_iff.mp hqmin p hp
  suffices hq1 : 1 ≤ ψ q from hq1.trans (hmin z hzI)
  by_contra hlt
  rw [not_le] at hlt
  have hqx : q ≠ x := by
    intro e
    rw [e] at hlt
    linarith [hx.2]
  have hqy : q ≠ y := by
    intro e
    rw [e] at hlt
    linarith [hy.2]
  obtain ⟨s, hs, hsρ, p₁, hp₁, p₂, hp₂, e₁, e₂, d₁, d₂, d₁₂⟩ := nb q hqI hqx hqy
  have hμ : 0 < ψ q := hpos' q hqI
  have hμ1 : ψ q ≤ 1 := hlt.le
  have hm1 : dist p₁ q = dist p₁ p₂ / 2 := by rw [d₁, d₁₂]; ring
  have hm2 : dist q p₂ = dist p₁ p₂ / 2 := by rw [d₂, d₁₂]; ring
  have hmidq := hmid p₁ p₂ q (npc_of_mid h p₁ p₂ q hm1 hm2 o)
  rw [hA4] at hmidq
  have prop := propagate_loc h o R C₁ C₂ ρ h₁ h₂ C hC (le_add_of_nonneg_right hC₂.le)
    (le_add_of_nonneg_left hC₁.le) hVc
  have hb₁ : ball p₁ (ψ q * r p₁) ⊆ V := ball_of p₁ (ψ q) (hmin p₁ hp₁)
  have hb₂ : ball p₂ (ψ q * r p₂) ⊆ V := ball_of p₂ (ψ q) (hmin p₂ hp₂)
  have hr1 : r p₁ ≤ 1 := (hbound p₁ (hIR p₁ hp₁)).trans hε'
  have hr2 : r p₂ ≤ 1 := (hbound p₂ (hIR p₂ hp₂)).trans hε'
  have hr' : Real.exp (C * dist p₁ p₂ ^ 2) * (ψ q * (Real.exp (dist p₁ p₂ ^ 2) * r q))
      ≤ (ψ q * r p₁ + ψ q * r p₂) / 2 := by
    have e : Real.exp (C * dist p₁ p₂ ^ 2) * (ψ q * (Real.exp (dist p₁ p₂ ^ 2) * r q))
        = ψ q * (Real.exp ((C + 1) * dist p₁ p₂ ^ 2) * r q) := by
      rw [show (C + 1) * dist p₁ p₂ ^ 2 = C * dist p₁ p₂ ^ 2 + dist p₁ p₂ ^ 2 by ring,
        Real.exp_add]
      ring
    rw [e]
    have k := mul_le_mul_of_nonneg_left hmidq hμ.le
    linarith
  have hbq : ball q (ψ q * (Real.exp (dist p₁ p₂ ^ 2) * r q)) ⊆ V := by
    rcases le_total (r p₁) (r p₂) with h12 | h21
    · have k := mul_le_mul_of_nonneg_right hμ1 (sub_nonneg.mpr h12)
      have k' := hdiff p₁ p₂ (hIR p₁ hp₁) (hIR p₂ hp₂)
      exact prop p₁ p₂ q (hIR p₁ hp₁) (hIR p₂ hp₂) (by rw [d₁₂]; exact hsρ) hm1 hm2
        (ψ q * r p₁) (ψ q * r p₂) _ (mul_pos hμ (hpos p₁))
        (mul_le_mul_of_nonneg_left h12 hμ.le)
        ((mul_le_of_le_one_right hμ.le hr1).trans hμ1) (by linarith) hr' hb₁ hb₂
    · have k := mul_le_mul_of_nonneg_right hμ1 (sub_nonneg.mpr h21)
      have k' := hdiff p₂ p₁ (hIR p₂ hp₂) (hIR p₁ hp₁)
      have hm1' : dist p₂ q = dist p₂ p₁ / 2 := by
        rw [dist_comm p₂ q, dist_comm p₂ p₁]; exact hm2
      have hm2' : dist q p₁ = dist p₂ p₁ / 2 := by
        rw [dist_comm q p₁, dist_comm p₂ p₁]; exact hm1
      refine prop p₂ p₁ q (hIR p₂ hp₂) (hIR p₁ hp₁) (by rw [dist_comm, d₁₂]; exact hsρ)
        hm1' hm2' (ψ q * r p₂) (ψ q * r p₁) _ (mul_pos hμ (hpos p₂))
        (mul_le_mul_of_nonneg_left h21 hμ.le)
        ((mul_le_of_le_one_right hμ.le hr2).trans hμ1) (by linarith) ?_ hb₂ hb₁
      rw [dist_comm p₂ p₁]
      linarith
  have hfin := of_ball q _ hbq
  have hrq := (hpos q).ne'
  have e : ψ q * (Real.exp (dist p₁ p₂ ^ 2) * r q) / r q
      = ψ q * Real.exp (dist p₁ p₂ ^ 2) := by
    field_simp
  rw [e] at hfin
  have hexp : 1 < Real.exp (dist p₁ p₂ ^ 2) :=
    Real.one_lt_exp_iff.mpr (by rw [d₁₂]; exact pow_pos (by linarith) 2)
  have hgt := lt_mul_of_one_lt_right hμ hexp
  linarith

-- ===== Closed balls are compact (metric Hopf-Rinow), and pointwise-to-uniform =====

lemma ball_step [CompleteSpace M] (h : HasNPCMidpoints M) (o x : M) (r δ : ℝ) (hr : 0 ≤ r)
    (hδ : 0 ≤ δ) (hx : dist o x ≤ r + δ) : ∃ w, dist o w ≤ r ∧ dist w x ≤ δ := by
  by_cases hc : dist o x ≤ r
  · exact ⟨x, hc, by simpa using hδ⟩
  · rw [not_le] at hc
    obtain ⟨w, hw, hwr⟩ := exists_between h o x r hr hc.le
    exact ⟨w, hwr.le, by linarith⟩

lemma closedBall_compact [CompleteSpace M] [WeaklyLocallyCompactSpace M]
    (h : HasNPCMidpoints M) (o : M) (R : ℝ) : IsCompact (closedBall o R) := by
  by_contra hnc
  let S : Set ℝ := {r | 0 ≤ r ∧ IsCompact (closedBall o r)}
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, by rw [closedBall_zero]; exact isCompact_singleton⟩
  have down : ∀ r ∈ S, ∀ r', r' ≤ r → IsCompact (closedBall o r') := fun r hr r' hle =>
    hr.2.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hle)
  have hbdd : BddAbove S := ⟨R, fun r hr => by
    by_contra hc
    rw [not_le] at hc
    exact hnc (down r hr R hc.le)⟩
  have hs0 : 0 ≤ sSup S := le_csSup hbdd h0
  have hsS : IsCompact (closedBall o (sSup S)) := by
    refine isCompact_iff_totallyBounded_isComplete.2 ⟨?_, isClosed_closedBall.isComplete⟩
    rw [Metric.totallyBounded_iff]
    intro ε hε
    by_cases hsε : sSup S < ε / 2
    · refine ⟨{o}, finite_singleton o, fun x hx => ?_⟩
      rw [mem_closedBall] at hx
      refine mem_iUnion₂.mpr ⟨o, rfl, ?_⟩
      rw [mem_ball]
      linarith
    · rw [not_lt] at hsε
      obtain ⟨r, hrS, hr⟩ := exists_lt_of_lt_csSup ⟨0, h0⟩
        (show sSup S - ε / 2 < sSup S by linarith)
      have hK := down r hrS (sSup S - ε / 2) hr.le
      obtain ⟨t, htf, ht⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded (ε / 2) (by linarith)
      refine ⟨t, htf, fun x hx => ?_⟩
      rw [mem_closedBall, dist_comm] at hx
      obtain ⟨w, hw1, hw2⟩ := ball_step h o x (sSup S - ε / 2) (ε / 2) (by linarith)
        (by linarith) (by linarith)
      have hw : w ∈ closedBall o (sSup S - ε / 2) := by
        rw [mem_closedBall, dist_comm]; exact hw1
      obtain ⟨y, hy, hwy⟩ := mem_iUnion₂.mp (ht hw)
      refine mem_iUnion₂.mpr ⟨y, hy, ?_⟩
      rw [mem_ball] at hwy ⊢
      linarith [dist_triangle x w y, dist_comm x w]
  obtain ⟨K', hK', hsub⟩ := exists_compact_superset hsS
  obtain ⟨δ, hδ, hth⟩ := hsS.exists_cthickening_subset_open isOpen_interior hsub
  have hbig : IsCompact (closedBall o (sSup S + δ)) := by
    refine hK'.of_isClosed_subset isClosed_closedBall (fun x hx => interior_subset (hth ?_))
    rw [mem_closedBall, dist_comm] at hx
    obtain ⟨w, hw1, hw2⟩ := ball_step h o x (sSup S) δ hs0 hδ.le hx
    refine Metric.mem_cthickening_of_dist_le x w δ _ ?_ (by rw [dist_comm]; exact hw2)
    rw [mem_closedBall, dist_comm]; exact hw1
  have hle : sSup S + δ ≤ sSup S := le_csSup hbdd ⟨by linarith, hbig⟩
  linarith

lemma uniformize {K : Set M} (hK : IsCompact K) (P : ℝ → ℝ → M → Prop)
    (mono : ∀ C C' ρ ρ' x, C ≤ C' → ρ' ≤ ρ → P C ρ x → P C' ρ' x)
    (loc : ∀ p : M, ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ x, dist x p ≤ ρ → P C ρ x) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ x ∈ K, P C ρ x := by
  refine hK.induction_on (p := fun s => ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ x ∈ s, P C ρ x)
    ⟨1, 1, one_pos, one_pos, fun x hx => absurd hx (notMem_empty x)⟩ ?_ ?_ ?_
  · rintro s t hst ⟨C, ρ, hC, hρ, ht⟩
    exact ⟨C, ρ, hC, hρ, fun x hx => ht x (hst hx)⟩
  · rintro s t ⟨C, ρ, hC, hρ, hs⟩ ⟨C', ρ', hC', hρ', ht⟩
    refine ⟨max C C', min ρ ρ', lt_max_of_lt_left hC, lt_min hρ hρ', fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact mono _ _ _ _ x (le_max_left _ _) (min_le_left _ _) (hs x hx)
    · exact mono _ _ _ _ x (le_max_right _ _) (min_le_right _ _) (ht x hx)
  · intro p _
    obtain ⟨C, ρ, hC, hρ, hp⟩ := loc p
    exact ⟨closedBall p ρ, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds p hρ),
      C, ρ, hC, hρ, fun x hx => hp x (mem_closedBall.mp hx)⟩

-- The local translation property at a point `x`, with constants `C` and `ρ`.
def PTrans (C ρ : ℝ) (x : M) : Prop :=
  ∀ y m u : M, dist x y ≤ ρ → dist x m = dist x y / 2 → dist m y = dist x y / 2 →
    dist m u ≤ dist x y →
    ∃ a b : M, dist a b = dist x y ∧ dist a u = dist a b / 2 ∧ dist u b = dist a b / 2 ∧
      dist a x ≤ Real.exp (C * dist x y ^ 2) * dist m u ∧
      dist b y ≤ Real.exp (C * dist x y ^ 2) * dist m u

-- The local doubling property at a point `a`, with constants `C` and `ρ`.
def PDouble (C ρ : ℝ) (a : M) : Prop :=
  ∀ b u z : M, dist a b ≤ ρ → dist a u = dist a b / 2 → dist u b = dist a b / 2 →
    dist u z ≤ dist a b →
    ∃ c : M, dist a z = dist a c / 2 ∧ dist z c = dist a c / 2 ∧
      dist c b ≤ 2 * Real.exp (C * dist a b ^ 2) * dist u z

-- The estimate half of the local doubling property: the doubled point is given.
def PDoubleEst (C ρ : ℝ) (a : M) : Prop :=
  ∀ b u z c : M, dist a b ≤ ρ → dist a u = dist a b / 2 → dist u b = dist a b / 2 →
    dist u z ≤ dist a b → dist a z = dist a c / 2 → dist z c = dist a c / 2 →
    dist c b ≤ 2 * Real.exp (C * dist a b ^ 2) * dist u z

lemma PTrans_mono (C C' ρ ρ' : ℝ) (x : M) (hC : C ≤ C') (hρ : ρ' ≤ ρ) (h : PTrans C ρ x) :
    PTrans C' ρ' x := by
  intro y m u hd h1 h2 h3
  obtain ⟨a, b, e1, e2, e3, e4, e5⟩ := h y m u (hd.trans hρ) h1 h2 h3
  have hexp : Real.exp (C * dist x y ^ 2) ≤ Real.exp (C' * dist x y ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  exact ⟨a, b, e1, e2, e3, e4.trans (mul_le_mul_of_nonneg_right hexp dist_nonneg),
    e5.trans (mul_le_mul_of_nonneg_right hexp dist_nonneg)⟩

lemma PDouble_mono (C C' ρ ρ' : ℝ) (a : M) (hC : C ≤ C') (hρ : ρ' ≤ ρ) (h : PDouble C ρ a) :
    PDouble C' ρ' a := by
  intro b u z hd h1 h2 h3
  obtain ⟨c, e1, e2, e3⟩ := h b u z (hd.trans hρ) h1 h2 h3
  have hexp : Real.exp (C * dist a b ^ 2) ≤ Real.exp (C' * dist a b ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  refine ⟨c, e1, e2, e3.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)⟩
  exact mul_le_mul_of_nonneg_left hexp zero_le_two

end Barrier

-- ===== Part C: normal charts of a Riemannian manifold, geodesic arcs, geodesic extension =====

section ChartGeometry

open Hilbert5H1 Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace Classical

-- A chart at `x₀` together with the coordinate metric and the uniform normal neighbourhood
-- constants of `Hilbert5H1.LocalMetric.exists_normal_package`.
structure NChart (n : ℕ) {X : Type*} [MetricSpace X] [ChartedSpace (Euc n) X]
    [IsManifold (𝓡 n) ∞ X] [Bundle.RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
    (x₀ : X) where
  LM : LocalMetric n
  r_g : ℝ
  r_m : ℝ
  r_e : ℝ
  r_n : ℝ
  ρ_0 : ℝ
  m_g : ℝ
  M_g : ℝ
  L_g : ℝ
  hr_g : 0 < r_g
  hr_m : 0 < r_m
  hr_e : 0 < r_e
  hr_n : 0 < r_n
  hρ_0 : 0 < ρ_0
  hm_g : 0 < m_g
  hM_g : 0 < M_g
  hL_g : 0 ≤ L_g
  hrm_lt : r_m < LM.r₁
  hrn_re : r_n ≤ r_e
  hre_rm : r_e ≤ r_m
  hrm_rg : r_m ≤ r_g
  hMa : LM.a₀ = chartAt (Euc n) x₀ x₀
  htgt : ball LM.a₀ LM.r₁ ⊆ (chartAt (Euc n) x₀).target
  hinner : ∀ y ∈ ball LM.a₀ LM.r₁, ∀ u v : Euc n,
    LM.inner y u v =
      ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) u,
       (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ ((chartAt (Euc n) x₀).symm y) v⟫
  hmbd : ∀ y ∈ closedBall LM.a₀ r_m, ∀ v : Euc n,
    m_g * ‖v‖ ≤ LM.gnorm y v ∧ LM.gnorm y v ≤ M_g * ‖v‖
  hmlip : ∀ y₁ ∈ closedBall LM.a₀ r_m, ∀ y₂ ∈ closedBall LM.a₀ r_m, ∀ u v : Euc n,
    |LM.inner y₁ u v - LM.inner y₂ u v| ≤ L_g * ‖y₁ - y₂‖ * ‖u‖ * ‖v‖
  hrg : ∀ p ∈ ball LM.a₀ r_g, ∀ v ∈ ball (0 : Euc n) r_g,
    constPairL (p, v) ∈ LM.psiHomeo.target ∧
    LM.geod p v ∈ LM.U_V ∧
    (∃ L : PathPair n ≃L[ℝ] PathPair n,
      (L : PathPair n →L[ℝ] PathPair n) = LM.dpsi (LM.geod p v) ∧
      HasStrictFDerivAt LM.psiHomeo.symm (L.symm : PathPair n →L[ℝ] PathPair n)
        (constPairL (p, v))) ∧
    (∀ s (hs : s ∈ Icc (0 : ℝ) 1), LocalMetric.scalePath (LM.geod p v) s hs ∈ LM.psiHomeo.source) ∧
    LocalMetric.revPath (LM.geod p v) ∈ LM.psiHomeo.source
  hball_exp : ∀ p ∈ ball LM.a₀ r_n, ∀ v : Euc n, LM.gnorm p v < ρ_0 →
    v ∈ ball (0 : Euc n) r_e ∧
    LM.exp p v ∈ ball LM.a₀ r_m ∧
    (p, LM.exp p v) ∈ LM.EHomeo.target ∧
    LM.log p (LM.exp p v) = v ∧
    (∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
      HasStrictFDerivAt LM.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n))
        (p, LM.exp p v)) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, LM.γExt p v t ∈ ball LM.a₀ r_m
  hball_log : ∀ p ∈ ball LM.a₀ r_n, ∀ q ∈ ball LM.a₀ r_n,
    (p, q) ∈ LM.EHomeo.target ∧
    LM.log p q ∈ ball (0 : Euc n) r_e ∧
    LM.gnorm p (LM.log p q) < ρ_0 / 2 ∧
    LM.exp p (LM.log p q) = q ∧
    LM.ξExt q (LM.log q p) 1 = -LM.log p q ∧
    ∃ LE : (Euc n × Euc n) ≃L[ℝ] (Euc n × Euc n),
      HasStrictFDerivAt LM.EHomeo.symm (LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)) (p, q)

lemma exists_nchart {n : ℕ} (hn : 0 < n) {X : Type*} [MetricSpace X] [ChartedSpace (Euc n) X]
    [IsManifold (𝓡 n) ∞ X] [Bundle.RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (fun x : X => TangentSpace (𝓡 n) x)]
    (x₀ : X) : Nonempty (NChart n x₀) := by
  obtain ⟨r₁, hr₁, hr₁_tgt, hg_sm, hg_symm, hinner_eq, hg_pos⟩ :=
    pullback_metric_exists (n := n) x₀
  let M : LocalMetric n :=
    { a₀ := chartAt (Euc n) x₀ x₀
      r₁ := r₁
      hr₁ := hr₁
      g := fun y i j =>
        ⟪(trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ
            ((chartAt (Euc n) x₀).symm y) (LocalMetric.e i),
         (trivializationAt (Euc n) (TangentSpace (𝓡 n)) x₀).symmL ℝ
            ((chartAt (Euc n) x₀).symm y) (LocalMetric.e j)⟫
      hg_smooth := hg_sm
      hg_symm := hg_symm
      hg_pos := hg_pos }
  obtain ⟨r_g, r_m, r_e, r_n, ρ_0, m_g, M_g, L_g,
    hr_g, hr_m, hr_e, hr_n, hρ_0, hm_g, hM_g, hL_g,
    hrm_lt, hrn_re, hre_rm, hrm_rg, hmbd, hmlip, hrg, _, hball_exp, hball_log⟩ :=
    M.exists_normal_package hn
  exact ⟨{ LM := M, r_g := r_g, r_m := r_m, r_e := r_e, r_n := r_n, ρ_0 := ρ_0, m_g := m_g,
           M_g := M_g, L_g := L_g, hr_g := hr_g, hr_m := hr_m, hr_e := hr_e, hr_n := hr_n,
           hρ_0 := hρ_0, hm_g := hm_g, hM_g := hM_g, hL_g := hL_g, hrm_lt := hrm_lt,
           hrn_re := hrn_re, hre_rm := hre_rm, hrm_rg := hrm_rg, hMa := rfl, htgt := hr₁_tgt,
           hinner := hinner_eq, hmbd := hmbd, hmlip := hmlip, hrg := hrg,
           hball_exp := hball_exp, hball_log := hball_log }⟩

lemma gnorm_smul {n : ℕ} (LM : LocalMetric n) (y : Euc n) (c : ℝ) (v : Euc n) :
    LM.gnorm y (c • v) = |c| * LM.gnorm y v := by
  simp only [LocalMetric.gnorm]
  rw [LM.inner_smul_left, LM.inner_smul_right, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c),
    Real.sqrt_mul_self_eq_abs]

variable {n : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Euc n) X]
  [IsManifold (𝓡 n) ∞ X] [Bundle.RiemannianBundle (fun x : X => TangentSpace (𝓡 n) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Euc n) (fun x : X => TangentSpace (𝓡 n) x)]
  [hRM : IsRiemannianManifold (𝓡 n) X] {x₀ : X}

lemma NChart.ball_rn_sub (N : NChart n x₀) : ball N.LM.a₀ N.r_n ⊆ ball N.LM.a₀ N.LM.r₁ :=
  Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_lt.le)

lemma NChart.dist_eq (N : NChart n x₀) (hn : 0 < n) {p q : Euc n}
    (hp : p ∈ ball N.LM.a₀ N.r_n) (hq : q ∈ ball N.LM.a₀ N.r_n) :
    dist ((chartAt (Euc n) x₀).symm p) ((chartAt (Euc n) x₀).symm q)
      = N.LM.gnorm p (N.LM.log p q) :=
  dist_eq_gnorm_log hn x₀ N.LM N.hMa N.htgt N.hinner N.hr_g N.hr_m N.hr_e N.hr_n N.hρ_0
    N.hrm_lt N.hrn_re N.hre_rm N.hrm_rg N.hm_g N.hmbd N.hrg N.hball_exp N.hball_log hp hq

-- Length bound: a C^1 chart curve of g-speed at most B joins points at distance at most B.
lemma NChart.dist_le_of_curve (N : NChart n x₀) {η : ℝ → Euc n} {B : ℝ}
    (hη : ContDiffOn ℝ 1 η (Icc 0 1))
    (hball : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ ball N.LM.a₀ N.LM.r₁)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, N.LM.gnorm (η t) (derivWithin η (Icc 0 1) t) ≤ B) :
    dist ((chartAt (Euc n) x₀).symm (η 0)) ((chartAt (Euc n) x₀).symm (η 1)) ≤ B := by
  have hB0 : 0 ≤ B :=
    (N.LM.gnorm_nonneg _ _).trans (hB 0 (left_mem_Icc.mpr zero_le_one))
  have hcmd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 ((chartAt (Euc n) x₀).symm ∘ η) (Icc 0 1) := by
    refine (contMDiffOn_extChartAt_symm (I := 𝓡 n) x₀).comp
      (contMDiffOn_iff_contDiffOn.mpr hη) fun t ht => ?_
    simpa [extChartAt_target] using N.htgt (hball t ht)
  have hed : edist ((chartAt (Euc n) x₀).symm (η 0)) ((chartAt (Euc n) x₀).symm (η 1))
      ≤ pathELength (𝓡 n) ((chartAt (Euc n) x₀).symm ∘ η) 0 1 := by
    rw [hRM.out]
    exact riemannianEDist_le_pathELength hcmd rfl rfl zero_le_one
  have hlen : pathELength (𝓡 n) ((chartAt (Euc n) x₀).symm ∘ η) 0 1 ≤ ENNReal.ofReal B := by
    rw [pathELength_eq_lintegral_mfderivWithin_Icc]
    have hcongr : ∀ t ∈ Icc (0 : ℝ) 1,
        ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) ((chartAt (Euc n) x₀).symm ∘ η) (Icc 0 1) t 1‖ₑ
          ≤ ENNReal.ofReal B := fun t ht => by
      rw [chart_curve_enorm_eq x₀ N.LM N.hMa N.htgt N.hinner zero_lt_one hη hball ht]
      exact ENNReal.ofReal_le_ofReal (hB t ht)
    calc ∫⁻ t in Icc (0 : ℝ) 1,
          ‖mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) ((chartAt (Euc n) x₀).symm ∘ η) (Icc 0 1) t 1‖ₑ
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal B :=
          setLIntegral_mono measurable_const hcongr
      _ = ENNReal.ofReal B := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
            ENNReal.ofReal_one, mul_one]
  have h := hed.trans hlen
  rw [edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff hB0).mp h

-- Arcs of one geodesic: the distance between two of its points is at most the parameter
-- difference times the speed.
lemma NChart.dist_arc_le (N : NChart n x₀) {p w : Euc n} (hp : p ∈ ball N.LM.a₀ N.r_n)
    (hw : N.LM.gnorm p w < N.ρ_0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    dist ((chartAt (Euc n) x₀).symm (N.LM.γExt p w s))
        ((chartAt (Euc n) x₀).symm (N.LM.γExt p w t)) ≤ (t - s) * N.LM.gnorm p w := by
  obtain ⟨hw_re, _, _, _, _, hγ_rm⟩ := N.hball_exp p hp w hw
  have hp_rg : p ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hp
  have hw_rg : w ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) hw_re
  obtain ⟨htgt_g, hU_g, _, _, _⟩ := N.hrg p hp_rg w hw_rg
  let a : ℝ → ℝ := fun τ => s + τ * (t - s)
  have ha_mem : ∀ τ ∈ Icc (0 : ℝ) 1, a τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => by
    constructor
    · have := mul_nonneg hτ.1 (sub_nonneg.mpr hst)
      simp only [a]; linarith
    · have := mul_le_mul_of_nonneg_right hτ.2 (sub_nonneg.mpr hst)
      simp only [a]; linarith
  let η : ℝ → Euc n := fun τ => N.LM.γExt p w (a τ)
  have ha_der : ∀ τ : ℝ, HasDerivAt a (t - s) τ := fun τ => by
    have h := ((hasDerivAt_id τ).mul_const (t - s)).const_add s
    simpa [a] using h
  have hη_der : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivAt η ((t - s) • N.LM.ξExt p w (a τ)) τ := fun τ hτ =>
    (N.LM.γExt_hasDerivAt htgt_g (ha_mem τ hτ)).scomp τ (ha_der τ)
  have hξ_cont : Continuous (N.LM.ξExt p w) :=
    continuous_const.sub (continuous_iff_continuousAt.mpr fun s =>
      (intFun_hasDerivAt (N.LM.quadOp (N.LM.geod p w)) s).continuousAt)
  have ha_cont : Continuous a := continuous_const.add (continuous_id.mul continuous_const)
  have hdw : ∀ τ ∈ Icc (0 : ℝ) 1,
      derivWithin η (Icc 0 1) τ = (t - s) • N.LM.ξExt p w (a τ) := fun τ hτ =>
    (hη_der τ hτ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one τ hτ)
  have hη_cd : ContDiffOn ℝ 1 η (Icc 0 1) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun τ hτ => (hη_der τ hτ).differentiableAt.differentiableWithinAt, ?_⟩
    have hc : Continuous (fun τ => (t - s) • N.LM.ξExt p w (a τ)) :=
      (show Continuous (fun τ => N.LM.ξExt p w (a τ)) from hξ_cont.comp ha_cont).const_smul (t - s)
    exact hc.continuousOn.congr hdw
  have hη_ball : ∀ τ ∈ Icc (0 : ℝ) 1, η τ ∈ ball N.LM.a₀ N.LM.r₁ := fun τ hτ =>
    Metric.ball_subset_ball N.hrm_lt.le (hγ_rm (a τ) (ha_mem τ hτ))
  have hsp : ∀ τ ∈ Icc (0 : ℝ) 1,
      N.LM.gnorm (η τ) (derivWithin η (Icc 0 1) τ) ≤ (t - s) * N.LM.gnorm p w := fun τ hτ => by
    rw [hdw τ hτ, gnorm_smul, abs_of_nonneg (sub_nonneg.mpr hst)]
    refine le_of_eq ?_
    congr 1
    simp only [LocalMetric.gnorm, η, N.LM.geod_const_speed htgt_g hU_g (ha_mem τ hτ)]
  have h := N.dist_le_of_curve hη_cd hη_ball hsp
  simpa [η, a] using h

-- A metric ball around the base point inside the normal coordinate ball.
lemma NChart.exists_delta (N : NChart n x₀) :
    ∃ δ > 0, ∀ x : X, dist x x₀ < δ →
      x ∈ (chartAt (Euc n) x₀).source ∧ chartAt (Euc n) x₀ x ∈ ball N.LM.a₀ N.r_n := by
  have h1 : (chartAt (Euc n) x₀).source ∈ 𝓝 x₀ :=
    (chartAt (Euc n) x₀).open_source.mem_nhds (mem_chart_source (Euc n) x₀)
  have h2 : (chartAt (Euc n) x₀) ⁻¹' ball N.LM.a₀ N.r_n ∈ 𝓝 x₀ := by
    refine ((chartAt (Euc n) x₀).continuousAt (mem_chart_source (Euc n) x₀)).preimage_mem_nhds ?_
    rw [← N.hMa]
    exact ball_mem_nhds _ N.hr_n
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem h1 h2)
  exact ⟨δ, hδ, fun x hx => hsub hx⟩

-- Geodesic extension: near the base point every segment can be doubled.
lemma NChart.extend (N : NChart n x₀) (hn : 0 < n) {δ : ℝ}
    (hδ : ∀ x : X, dist x x₀ < δ →
      x ∈ (chartAt (Euc n) x₀).source ∧ chartAt (Euc n) x₀ x ∈ ball N.LM.a₀ N.r_n)
    (a z : X) (ha : dist a x₀ < δ / 5) (hz : dist z x₀ < δ / 5) :
    ∃ c : X, dist a z = dist a c / 2 ∧ dist z c = dist a c / 2 := by
  have hδpos : 0 < δ := by linarith [dist_nonneg (x := a) (y := x₀)]
  obtain ⟨ha_src, hpa⟩ := hδ a (by linarith)
  obtain ⟨hz_src, hpz⟩ := hδ z (by linarith)
  set φ := chartAt (Euc n) x₀ with hφ
  set pa : Euc n := φ a with hpa_def
  set pz : Euc n := φ z with hpz_def
  have ha_eq : φ.symm pa = a := φ.left_inv ha_src
  have hz_eq : φ.symm pz = z := φ.left_inv hz_src
  obtain ⟨_, _, hgn_half, hexp_log, _, _⟩ := N.hball_log pa hpa pz hpz
  set v : Euc n := N.LM.log pa pz with hv
  have hdaz : dist a z = N.LM.gnorm pa v := by
    have h := N.dist_eq hn hpa hpz
    rwa [ha_eq, hz_eq] at h
  set w : Euc n := (2 : ℝ) • v with hw
  have hgw : N.LM.gnorm pa w = 2 * N.LM.gnorm pa v := by
    rw [hw, gnorm_smul, abs_of_pos two_pos]
  have hw_small : N.LM.gnorm pa w < N.ρ_0 := by rw [hgw]; linarith
  obtain ⟨hw_re, hexp_rm, _, hlog_exp, _, hγ_rm⟩ := N.hball_exp pa hpa w hw_small
  have hpa_rg : pa ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hpa
  have hw_rg : w ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) hw_re
  obtain ⟨htgt_g, hU_g, _, hhom, _⟩ := N.hrg pa hpa_rg w hw_rg
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid : N.LM.γExt pa w (1 / 2) = pz := by
    rw [← N.LM.geod_homog htgt_g hU_g hhalf (hhom _ hhalf), hw, smul_smul]
    norm_num
    exact hexp_log
  have hend : N.LM.γExt pa w 1 = N.LM.exp pa w := N.LM.γExt_one htgt_g
  have hstart : N.LM.γExt pa w 0 = pa := N.LM.γExt_zero pa w
  set c : X := φ.symm (N.LM.exp pa w) with hc
  have h01 := N.dist_arc_le hpa hw_small (s := 0) (t := 1) le_rfl zero_le_one le_rfl
  rw [hstart, hend, ha_eq, sub_zero, one_mul] at h01
  have h12 := N.dist_arc_le hpa hw_small (s := 1 / 2) (t := 1) (by norm_num) (by norm_num) le_rfl
  rw [hmid, hend, hz_eq] at h12
  have hdaz_lt : dist a z < 2 * δ / 5 := by
    have := dist_triangle a x₀ z
    rw [dist_comm x₀ z] at this
    linarith
  have hc_near : dist c x₀ < δ := by
    have := dist_triangle c a x₀
    rw [dist_comm c a] at this
    linarith
  obtain ⟨_, hpc⟩ := hδ c hc_near
  have hexp_tgt : N.LM.exp pa w ∈ φ.target :=
    N.htgt (Metric.ball_subset_ball N.hrm_lt.le hexp_rm)
  have hφc : φ c = N.LM.exp pa w := φ.right_inv hexp_tgt
  rw [hφc] at hpc
  have hdac : dist a c = 2 * N.LM.gnorm pa v := by
    have h := N.dist_eq hn hpa hpc
    rw [ha_eq, hlog_exp, hgw] at h
    exact h
  refine ⟨c, by linarith, ?_⟩
  have htri := dist_triangle a z c
  have : dist z c ≤ N.LM.gnorm pa v := by
    have e : (1 - 1 / 2 : ℝ) * N.LM.gnorm pa w = N.LM.gnorm pa v := by rw [hgw]; ring
    linarith
  linarith


lemma gnorm_continuous {n : ℕ} (LM : LocalMetric n) (y : Euc n) :
    Continuous (fun u : Euc n => LM.gnorm y u) := by
  refine Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  exact (continuous_const.mul (EuclideanSpace.proj i).continuous).mul
    (EuclideanSpace.proj j).continuous

-- Straight chart segments: distance is at most the g-length at the initial point plus a
-- higher order term.
lemma NChart.dist_seg_le (N : NChart n x₀) {p q : Euc n} (hp : p ∈ ball N.LM.a₀ N.r_m)
    (hq : q ∈ ball N.LM.a₀ N.r_m) :
    dist ((chartAt (Euc n) x₀).symm p) ((chartAt (Euc n) x₀).symm q)
      ≤ N.LM.gnorm p (q - p) + Real.sqrt (N.L_g * ‖q - p‖) * ‖q - p‖ := by
  let η : ℝ → Euc n := fun t => p + t • (q - p)
  have hη_der : ∀ t, HasDerivAt η (q - p) t := fun t => by
    have h := ((hasDerivAt_id t).smul_const (q - p)).const_add p
    simpa [η] using h
  have hη_cd : ContDiffOn ℝ 1 η (Icc 0 1) :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
  have hη_rm : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ ball N.LM.a₀ N.r_m := fun t ht =>
    (convex_ball N.LM.a₀ N.r_m).add_smul_sub_mem hp hq ht
  have hdw : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin η (Icc 0 1) t = q - p := fun t ht =>
    (hη_der t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hp1 : p ∈ ball N.LM.a₀ N.LM.r₁ := Metric.ball_subset_ball N.hrm_lt.le hp
  have hsp : ∀ t ∈ Icc (0 : ℝ) 1, N.LM.gnorm (η t) (derivWithin η (Icc 0 1) t)
      ≤ N.LM.gnorm p (q - p) + Real.sqrt (N.L_g * ‖q - p‖) * ‖q - p‖ := fun t ht => by
    rw [hdw t ht]
    have hlip := N.hmlip (η t) (Metric.ball_subset_closedBall (hη_rm t ht)) p
      (Metric.ball_subset_closedBall hp) (q - p) (q - p)
    have hnorm : ‖η t - p‖ ≤ ‖q - p‖ := by
      have e : η t - p = t • (q - p) := by simp [η]
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hA : 0 ≤ N.LM.gnorm p (q - p) := N.LM.gnorm_nonneg _ _
    have hS : 0 ≤ Real.sqrt (N.L_g * ‖q - p‖) := Real.sqrt_nonneg _
    have hw : 0 ≤ ‖q - p‖ := norm_nonneg _
    have hS2 : Real.sqrt (N.L_g * ‖q - p‖) ^ 2 = N.L_g * ‖q - p‖ :=
      Real.sq_sqrt (mul_nonneg N.hL_g hw)
    have hA2 : N.LM.gnorm p (q - p) ^ 2 = N.LM.inner p (q - p) (q - p) := N.LM.gnorm_sq hp1 _
    have hI : N.LM.inner (η t) (q - p) (q - p)
        ≤ N.LM.inner p (q - p) (q - p) + N.L_g * ‖q - p‖ * ‖q - p‖ * ‖q - p‖ := by
      have h1 := (abs_le.mp hlip).2
      have h2 : N.L_g * ‖η t - p‖ * ‖q - p‖ * ‖q - p‖ ≤ N.L_g * ‖q - p‖ * ‖q - p‖ * ‖q - p‖ := by
        have := mul_le_mul_of_nonneg_left hnorm N.hL_g
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hw) hw
      linarith
    simp only [LocalMetric.gnorm] at hA2 ⊢
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hS hw), ?_⟩
    have hAA := Real.sqrt_nonneg (N.LM.inner p (q - p) (q - p))
    have e : (Real.sqrt (N.LM.inner p (q - p) (q - p))
          + Real.sqrt (N.L_g * ‖q - p‖) * ‖q - p‖) ^ 2
        = Real.sqrt (N.LM.inner p (q - p) (q - p)) ^ 2
          + 2 * (Real.sqrt (N.LM.inner p (q - p) (q - p)) * Real.sqrt (N.L_g * ‖q - p‖) * ‖q - p‖)
          + Real.sqrt (N.L_g * ‖q - p‖) ^ 2 * (‖q - p‖ * ‖q - p‖) := by ring
    rw [e, hA2, hS2]
    have h3 := mul_nonneg (mul_nonneg hAA hS) hw
    have e2 : N.L_g * ‖q - p‖ * (‖q - p‖ * ‖q - p‖) = N.L_g * ‖q - p‖ * ‖q - p‖ * ‖q - p‖ := by
      ring
    rw [e2]
    linarith
  have h := N.dist_le_of_curve hη_cd
    (fun t ht => Metric.ball_subset_ball N.hrm_lt.le (hη_rm t ht)) hsp
  have e0 : η 0 = p := by simp [η]
  have e1 : η 1 = q := by simp [η]
  rwa [e0, e1] at h

-- Mean value inequality: a differentiable chart curve of g-speed at most B joins points at
-- distance at most B.
lemma NChart.dist_le_of_deriv (N : NChart n x₀) {c c' : ℝ → Euc n} {B : ℝ}
    (hc : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt c (c' s) s)
    (hball : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ ball N.LM.a₀ N.r_m)
    (hB : ∀ s ∈ Icc (0 : ℝ) 1, N.LM.gnorm (c s) (c' s) ≤ B) :
    dist ((chartAt (Euc n) x₀).symm (c 0)) ((chartAt (Euc n) x₀).symm (c 1)) ≤ B := by
  let f : ℝ → ℝ := fun s =>
    dist ((chartAt (Euc n) x₀).symm (c 0)) ((chartAt (Euc n) x₀).symm (c s))
  have hcont_c : ContinuousOn c (Icc 0 1) := fun s hs =>
    (hc s hs).continuousAt.continuousWithinAt
  have hf : ContinuousOn f (Icc 0 1) :=
    (continuous_const.dist continuous_id).comp_continuousOn
      ((chartAt (Euc n) x₀).continuousOn_symm.comp hcont_c
        fun s hs => N.htgt (Metric.ball_subset_ball N.hrm_lt.le (hball s hs)))
  have key : ∀ ⦃x⦄, x ∈ Icc (0 : ℝ) 1 → f x ≤ B * x := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary hf (B := fun x => B * x)
      (B' := fun _ => B) (by simp [f]) (continuous_const.mul continuous_id).continuousOn
      (fun x _ => by
        have h := ((hasDerivAt_id x).const_mul B).hasDerivWithinAt (s := Ici x)
        simpa using h) ?_
    intro x hx r hr
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have hslope : Tendsto (slope c x) (𝓝[>] x) (𝓝 (c' x)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hc x hx01)).mono_left
        (nhdsWithin_mono _ fun z hz => ne_of_gt hz)
    let G : ℝ → ℝ := fun z => N.LM.gnorm (c x) (slope c x z)
      + Real.sqrt (N.L_g * ((z - x) * ‖slope c x z‖)) * ‖slope c x z‖
    have hG : Tendsto G (𝓝[>] x) (𝓝 (N.LM.gnorm (c x) (c' x)
        + Real.sqrt (N.L_g * ((x - x) * ‖c' x‖)) * ‖c' x‖)) := by
      have h1 := ((gnorm_continuous N.LM (c x)).tendsto (c' x)).comp hslope
      have hz : Tendsto (fun z : ℝ => z - x) (𝓝[>] x) (𝓝 (x - x)) :=
        ((continuous_id.sub continuous_const).tendsto x).mono_left nhdsWithin_le_nhds
      have hn' := hslope.norm
      have h2 := (Real.continuous_sqrt.tendsto _).comp ((hz.mul hn').const_mul N.L_g)
      exact h1.add (h2.mul hn')
    have hlim : N.LM.gnorm (c x) (c' x)
        + Real.sqrt (N.L_g * ((x - x) * ‖c' x‖)) * ‖c' x‖ < r := by
      have := hB x hx01
      simp only [sub_self, zero_mul, mul_zero, Real.sqrt_zero, add_zero]
      linarith
    have hev : ∀ᶠ z in 𝓝[>] x, G z < r := hG.eventually (gt_mem_nhds hlim)
    have hev2 : ∀ᶠ z in 𝓝[>] x, z ∈ Ioc x 1 := Ioc_mem_nhdsGT hx.2
    refine (hev.and hev2).frequently.mono ?_
    rintro z ⟨hGz, hz⟩
    have hz01 : z ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hz.1.le, hz.2⟩
    have hzx : 0 < z - x := sub_pos.mpr hz.1
    have hseg := N.dist_seg_le (hball x hx01) (hball z hz01)
    have hdiff : c z - c x = (z - x) • slope c x z := (sub_smul_slope c x z).symm
    rw [hdiff, gnorm_smul, abs_of_pos hzx, norm_smul, Real.norm_eq_abs, abs_of_pos hzx] at hseg
    have htri : f z - f x
        ≤ dist ((chartAt (Euc n) x₀).symm (c x)) ((chartAt (Euc n) x₀).symm (c z)) := by
      have := dist_triangle ((chartAt (Euc n) x₀).symm (c 0)) ((chartAt (Euc n) x₀).symm (c x))
        ((chartAt (Euc n) x₀).symm (c z))
      simp only [f]
      linarith
    rw [slope_def_field, div_lt_iff₀ hzx]
    calc f z - f x ≤ _ := htri
      _ ≤ _ := hseg
      _ = G z * (z - x) := by simp only [G]; ring
      _ < r * (z - x) := mul_lt_mul_of_pos_right hGz hzx
  have h := key (right_mem_Icc.mpr zero_le_one)
  simpa [f] using h

-- The midpoint of two nearby points, in the chart.
lemma NChart.mid (N : NChart n x₀) (hn : 0 < n) {δ : ℝ}
    (hδ : ∀ x : X, dist x x₀ < δ →
      x ∈ (chartAt (Euc n) x₀).source ∧ chartAt (Euc n) x₀ x ∈ ball N.LM.a₀ N.r_n)
    (a b : X) (ha : dist a x₀ < δ / 5) (hb : dist b x₀ < δ / 5) :
    ∃ m : X, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2 ∧
      chartAt (Euc n) x₀ m = N.LM.exp (chartAt (Euc n) x₀ a)
        ((1 / 2 : ℝ) • N.LM.log (chartAt (Euc n) x₀ a) (chartAt (Euc n) x₀ b)) ∧
      dist a b = N.LM.gnorm (chartAt (Euc n) x₀ a)
        (N.LM.log (chartAt (Euc n) x₀ a) (chartAt (Euc n) x₀ b)) := by
  have hδpos : 0 < δ := by linarith [dist_nonneg (x := a) (y := x₀)]
  obtain ⟨ha_src, hpa⟩ := hδ a (by linarith)
  obtain ⟨hb_src, hpb⟩ := hδ b (by linarith)
  set φ := chartAt (Euc n) x₀ with hφ
  set pa : Euc n := φ a with hpa_def
  set pb : Euc n := φ b with hpb_def
  have ha_eq : φ.symm pa = a := φ.left_inv ha_src
  have hb_eq : φ.symm pb = b := φ.left_inv hb_src
  obtain ⟨_, hv_re, hgn_half, hexp_log, _, _⟩ := N.hball_log pa hpa pb hpb
  set v : Euc n := N.LM.log pa pb with hv
  have hdab : dist a b = N.LM.gnorm pa v := by
    have h := N.dist_eq hn hpa hpb
    rwa [ha_eq, hb_eq] at h
  have hv_small : N.LM.gnorm pa v < N.ρ_0 := by linarith [N.hρ_0]
  obtain ⟨_, _, _, _, _, hγ_rm⟩ := N.hball_exp pa hpa v hv_small
  have hpa_rg : pa ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hpa
  have hv_rg : v ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) hv_re
  obtain ⟨htgt_g, hU_g, _, hhom, _⟩ := N.hrg pa hpa_rg v hv_rg
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmid : N.LM.γExt pa v (1 / 2) = N.LM.exp pa ((1 / 2 : ℝ) • v) :=
    (N.LM.geod_homog htgt_g hU_g hhalf (hhom _ hhalf)).symm
  have hend : N.LM.γExt pa v 1 = pb := by rw [N.LM.γExt_one htgt_g, hexp_log]
  have hstart : N.LM.γExt pa v 0 = pa := N.LM.γExt_zero pa v
  have h01 := N.dist_arc_le hpa hv_small (s := 0) (t := 1 / 2) le_rfl (by norm_num) (by norm_num)
  rw [hstart, hmid, ha_eq] at h01
  have h12 := N.dist_arc_le hpa hv_small (s := 1 / 2) (t := 1) (by norm_num) (by norm_num) le_rfl
  rw [hmid, hend, hb_eq] at h12
  have htri := dist_triangle a (φ.symm (N.LM.exp pa ((1 / 2 : ℝ) • v))) b
  have hmem : N.LM.exp pa ((1 / 2 : ℝ) • v) ∈ φ.target := by
    rw [← hmid]
    exact N.htgt (Metric.ball_subset_ball N.hrm_lt.le (hγ_rm _ hhalf))
  refine ⟨φ.symm (N.LM.exp pa ((1 / 2 : ℝ) • v)), by linarith, by linarith,
    φ.right_inv hmem, hdab⟩

-- ===== The Jacobi field estimate =====

-- Trilinear expressions in coordinates: `LM.ΓVec y u v` is `tri (LM.Γ y) u v`.
def tri {m : ℕ} (c : Fin m → Fin m → Fin m → ℝ) (u v : Euc m) : Euc m :=
  WithLp.toLp 2 (fun l => ∑ i, ∑ j, c l i j * u.ofLp i * v.ofLp j)

lemma tri_add_right {m : ℕ} (c : Fin m → Fin m → Fin m → ℝ) (u v w : Euc m) :
    tri c u (v + w) = tri c u v + tri c u w := by
  ext l
  simp only [tri, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma tri_norm_le {m : ℕ} (c : Fin m → Fin m → Fin m → ℝ) {Cb : Fin m → Fin m → Fin m → ℝ}
    (h : ∀ l i j, |c l i j| ≤ Cb l i j) (u v : Euc m) :
    ‖tri c u v‖ ≤ (∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m, Cb l i j) * ‖u‖ * ‖v‖ := by
  have hcoord : ∀ l : Fin m, |(tri c u v).ofLp l|
      ≤ ∑ i : Fin m, ∑ j : Fin m, Cb l i j * ‖u‖ * ‖v‖ := by
    intro l
    change |∑ i, ∑ j, c l i j * u.ofLp i * v.ofLp j| ≤ _
    calc |∑ i, ∑ j, c l i j * u.ofLp i * v.ofLp j|
        ≤ ∑ i, |∑ j, c l i j * u.ofLp i * v.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |c l i j * u.ofLp i * v.ofLp j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, Cb l i j * ‖u‖ * ‖v‖ := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have hui : |u.ofLp i| ≤ ‖u‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
          have hvj : |v.ofLp j| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
          have hC0 : 0 ≤ Cb l i j := (abs_nonneg _).trans (h l i j)
          have h1 := mul_le_mul (h l i j) hui (abs_nonneg _) hC0
          exact mul_le_mul h1 hvj (abs_nonneg _) (mul_nonneg hC0 (norm_nonneg _))
  have hvec : tri c u v = ∑ l : Fin m, (tri c u v).ofLp l • LocalMetric.e l := by
    ext k; simp [LocalMetric.e, Pi.single_apply]
  calc ‖tri c u v‖ = ‖∑ l : Fin m, (tri c u v).ofLp l • LocalMetric.e l‖ := congrArg norm hvec
    _ ≤ ∑ l : Fin m, ‖(tri c u v).ofLp l • LocalMetric.e l‖ := norm_sum_le _ _
    _ = ∑ l : Fin m, |(tri c u v).ofLp l| := by simp [LocalMetric.e, norm_smul]
    _ ≤ ∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m, Cb l i j * ‖u‖ * ‖v‖ :=
        Finset.sum_le_sum fun l _ => hcoord l
    _ = (∑ l : Fin m, ∑ i : Fin m, ∑ j : Fin m, Cb l i j) * ‖u‖ * ‖v‖ := by
        simp only [Finset.sum_mul]

lemma hasDerivAt_euc {m : ℕ} {f : ℝ → Euc m} {f' : Euc m} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun s => (f s).ofLp i) (f'.ofLp i) t) : HasDerivAt f f' t := by
  have key : HasDerivAt (fun s => ∑ l : Fin m, (f s).ofLp l • LocalMetric.e l)
      (∑ l : Fin m, f'.ofLp l • LocalMetric.e l) t :=
    HasDerivAt.fun_sum fun l _ => (h l).smul_const _
  have e1 : (fun s => ∑ l : Fin m, (f s).ofLp l • LocalMetric.e l) = f := by
    funext s; ext k; simp [LocalMetric.e, Pi.single_apply]
  have e2 : (∑ l : Fin m, f'.ofLp l • LocalMetric.e l) = f' := by
    ext k; simp [LocalMetric.e, Pi.single_apply]
  rw [e1, e2] at key
  exact key

lemma tri_hasDerivAt {m : ℕ} {c : ℝ → Fin m → Fin m → Fin m → ℝ}
    {c' : Fin m → Fin m → Fin m → ℝ} {u v : ℝ → Euc m} {u' v' : Euc m} {t : ℝ}
    (hc : ∀ l i j, HasDerivAt (fun s => c s l i j) (c' l i j) t)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s => tri (c s) (u s) (v s))
      (tri c' (u t) (v t) + tri (c t) u' (v t) + tri (c t) (u t) v') t := by
  have hui : ∀ i : Fin m, HasDerivAt (fun s => (u s).ofLp i) (u'.ofLp i) t := fun i => by
    simpa [Function.comp_def] using (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t hu
  have hvj : ∀ j : Fin m, HasDerivAt (fun s => (v s).ofLp j) (v'.ofLp j) t := fun j => by
    simpa [Function.comp_def] using (EuclideanSpace.proj j).hasFDerivAt.comp_hasDerivAt t hv
  refine hasDerivAt_euc fun l => ?_
  have hsum : HasDerivAt (fun s => ∑ i, ∑ j, c s l i j * (u s).ofLp i * (v s).ofLp j)
      (∑ i, ∑ j, ((c' l i j * (u t).ofLp i + c t l i j * u'.ofLp i) * (v t).ofLp j
        + c t l i j * (u t).ofLp i * v'.ofLp j)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((hc l i j).mul (hui i)).mul (hvj j)
  have hval : (tri c' (u t) (v t) + tri (c t) u' (v t) + tri (c t) (u t) v').ofLp l
      = ∑ i, ∑ j, ((c' l i j * (u t).ofLp i + c t l i j * u'.ofLp i) * (v t).ofLp j
        + c t l i j * (u t).ofLp i * v'.ofLp j) := by
    simp only [tri, PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hval]
  exact hsum

-- Coefficients of the derivative of the Christoffel symbols in the direction `a`.
noncomputable def dGam {m : ℕ} (LM : LocalMetric m) (y a : Euc m) : Fin m → Fin m → Fin m → ℝ :=
  fun l i j => fderiv ℝ (fun y' => LM.Γ y' l i j) y a

lemma exists_Gam_bounds {m : ℕ} (LM : LocalMetric m) {r : ℝ} (hr : 0 ≤ r) (hrlt : r < LM.r₁) :
    ∃ G G' : ℝ, 0 ≤ G ∧ 0 ≤ G' ∧
      (∀ y ∈ closedBall LM.a₀ r, ∀ u v : Euc m, ‖LM.ΓVec y u v‖ ≤ G * ‖u‖ * ‖v‖) ∧
      (∀ y ∈ closedBall LM.a₀ r, ∀ a u v : Euc m,
        ‖tri (dGam LM y a) u v‖ ≤ G' * ‖a‖ * ‖u‖ * ‖v‖) := by
  have hKsub : closedBall LM.a₀ r ⊆ ball LM.a₀ LM.r₁ := Metric.closedBall_subset_ball hrlt
  have hΓ_bd : ∀ l i j : Fin m, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ closedBall LM.a₀ r, |LM.Γ y l i j| ≤ C := by
    intro l i j
    have hc : ContinuousOn (fun y => |LM.Γ y l i j|) (closedBall LM.a₀ r) :=
      continuous_abs.comp_continuousOn ((LM.Γ_contDiffOn l i j).continuousOn.mono hKsub)
    obtain ⟨y₀, _, hmax⟩ := (isCompact_closedBall LM.a₀ r).exists_isMaxOn
      ⟨LM.a₀, mem_closedBall_self hr⟩ hc
    exact ⟨|LM.Γ y₀ l i j|, abs_nonneg _, fun y hy => hmax hy⟩
  have hd_bd : ∀ l i j : Fin m, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y ∈ closedBall LM.a₀ r, ‖fderiv ℝ (fun y' => LM.Γ y' l i j) y‖ ≤ C := by
    intro l i j
    have hc : ContinuousOn (fun y => ‖fderiv ℝ (fun y' => LM.Γ y' l i j) y‖)
        (closedBall LM.a₀ r) :=
      continuous_norm.comp_continuousOn
        (((LM.Γ_contDiffOn l i j).continuousOn_fderiv_of_isOpen isOpen_ball
          (by norm_num)).mono hKsub)
    obtain ⟨y₀, _, hmax⟩ := (isCompact_closedBall LM.a₀ r).exists_isMaxOn
      ⟨LM.a₀, mem_closedBall_self hr⟩ hc
    exact ⟨‖fderiv ℝ (fun y' => LM.Γ y' l i j) y₀‖, norm_nonneg _, fun y hy => hmax hy⟩
  choose CΓ hCΓ_nn hCΓ_bd using hΓ_bd
  choose Cd hCd_nn hCd_bd using hd_bd
  refine ⟨∑ l, ∑ i, ∑ j, CΓ l i j, ∑ l, ∑ i, ∑ j, Cd l i j,
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      hCΓ_nn l i j,
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      hCd_nn l i j, ?_, ?_⟩
  · intro y hy u v
    exact tri_norm_le (LM.Γ y) (fun l i j => hCΓ_bd l i j y hy) u v
  · intro y hy a u v
    have hterm : ∀ l i j, |dGam LM y a l i j| ≤ Cd l i j * ‖a‖ := by
      intro l i j
      calc |dGam LM y a l i j|
          ≤ ‖fderiv ℝ (fun y' => LM.Γ y' l i j) y‖ * ‖a‖ := by
            rw [← Real.norm_eq_abs]
            exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ Cd l i j * ‖a‖ := mul_le_mul_of_nonneg_right (hCd_bd l i j y hy) (norm_nonneg _)
    have h := tri_norm_le (dGam LM y a) hterm u v
    have e : (∑ l, ∑ i, ∑ j, Cd l i j * ‖a‖) = (∑ l, ∑ i, ∑ j, Cd l i j) * ‖a‖ := by
      simp only [Finset.sum_mul]
    rw [e] at h
    exact h
lemma Gam_line_hasDerivAt {m : ℕ} (LM : LocalMetric m) {y : Euc m}
    (hy : y ∈ ball LM.a₀ LM.r₁) (a : Euc m) (l i j : Fin m) :
    HasDerivAt (fun s : ℝ => LM.Γ (y + s • a) l i j) (dGam LM y a l i j) 0 := by
  have hl1 : HasDerivAt (fun s : ℝ => y + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add y
  have hΓd : HasFDerivAt (fun y' => LM.Γ y' l i j) (fderiv ℝ (fun y' => LM.Γ y' l i j) y) y :=
    (((LM.Γ_contDiffOn l i j).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
      (by decide)).hasFDerivAt
  exact hΓd.comp_hasDerivAt_of_eq (0 : ℝ) hl1 (by simp)

lemma quadF_hasFDerivAt {m : ℕ} (LM : LocalMetric m) {y : Euc m}
    (hy : y ∈ ball LM.a₀ LM.r₁) (w : Euc m) :
    HasFDerivAt LM.quadF (LM.dquadF (y, w)) (y, w) := by
  have hopen : IsOpen (ball LM.a₀ LM.r₁ ×ˢ (univ : Set (Euc m))) := isOpen_ball.prod isOpen_univ
  have hmem : (y, w) ∈ ball LM.a₀ LM.r₁ ×ˢ (univ : Set (Euc m)) :=
    Set.mk_mem_prod hy (Set.mem_univ w)
  exact ((LM.quadF_contDiffOn.contDiffAt (hopen.mem_nhds hmem)).differentiableAt
      (by decide)).hasFDerivAt

lemma line_pair_hasDerivAt {m : ℕ} (y w a b : Euc m) :
    HasDerivAt (fun s : ℝ => (y + s • a, w + s • b)) (a, b) 0 := by
  have hl1 : HasDerivAt (fun s : ℝ => y + s • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add y
  have hl2 : HasDerivAt (fun s : ℝ => w + s • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add w
  exact hl1.prodMk hl2

lemma quadF_line_hasDerivAt {m : ℕ} (LM : LocalMetric m) {y : Euc m}
    (hy : y ∈ ball LM.a₀ LM.r₁) (w a b : Euc m) :
    HasDerivAt (LM.quadF ∘ fun s : ℝ => (y + s • a, w + s • b)) (LM.dquadF (y, w) (a, b)) 0 := by
  have e0 : (y, w) = (fun s : ℝ => (y + s • a, w + s • b)) 0 := by simp
  exact (quadF_hasFDerivAt LM hy w).comp_hasDerivAt_of_eq (0 : ℝ)
    (line_pair_hasDerivAt y w a b) e0

lemma quadF_eq_tri {m : ℕ} (LM : LocalMetric m) (y w : Euc m) :
    LM.quadF (y, w) = tri (LM.Γ y) w w := rfl

-- The differential of the geodesic spray, in terms of the Christoffel symbols.
lemma dquadF_apply_eq {m : ℕ} (LM : LocalMetric m) {y : Euc m} (hy : y ∈ ball LM.a₀ LM.r₁)
    (w a b : Euc m) :
    LM.dquadF (y, w) (a, b)
      = tri (dGam LM y a) w w + tri (LM.Γ y) b w + tri (LM.Γ y) w b := by
  have h1 := quadF_line_hasDerivAt LM hy w a b
  simp only [Function.comp_def, quadF_eq_tri] at h1
  have hl2 : HasDerivAt (fun s : ℝ => w + s • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add w
  have h2 := tri_hasDerivAt (c := fun s => LM.Γ (y + s • a)) (c' := dGam LM y a)
    (Gam_line_hasDerivAt LM hy a) hl2 hl2
  simp only [zero_smul, add_zero] at h2
  exact h1.unique h2

lemma tri_zero_right {m : ℕ} (c : Fin m → Fin m → Fin m → ℝ) (u : Euc m) :
    tri c u 0 = 0 := by
  ext l
  simp [tri]

-- The linearised geodesic flow as a pair of curves solving the Jacobi system.
lemma jacobi_paths {m : ℕ} (LM : LocalMetric m) {p v : Euc m}
    (htgt : constPairL (p, v) ∈ LM.psiHomeo.target) (hU : LM.geod p v ∈ LM.U_V)
    {L : PathPair m ≃L[ℝ] PathPair m}
    (hL : (L : PathPair m →L[ℝ] PathPair m) = LM.dpsi (LM.geod p v)) (k : Euc m) :
    ∃ J K : ℝ → Euc m, J 0 = 0 ∧ K 0 = k ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt J (K t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt K
        (-(LM.dquadF (LM.γExt p v t, LM.ξExt p v t) (J t, K t))) t) ∧
      J 1 = (L.symm (constPairL (0, k)) ⟨1, right_mem_Icc.mpr zero_le_one⟩).1 := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : PathPair m, Z = L.symm (constPairL (0, k)) := ⟨_, rfl⟩
  have hZ : LM.dpsi (LM.geod p v) Z = constPairL (0, k) := by
    rw [← hL, hZdef]
    exact L.apply_symm_apply _
  have hcomp : ∀ t : I01, (Z t).1 = intFun (proj2L Z) t.1 ∧
      (Z t).2 = k - intFun (LM.dquadOp (LM.geod p v) Z) t.1 := by
    intro t
    have ht := congrArg (fun z : PathPair m => z t) hZ
    have h1 : (Z t).1 - intFun (proj2L Z) t.1 = 0 := congrArg Prod.fst ht
    have h2 : (Z t).2 + intFun (LM.dquadOp (LM.geod p v) Z) t.1 = k := congrArg Prod.snd ht
    exact ⟨sub_eq_zero.mp h1, eq_sub_of_add_eq h2⟩
  refine ⟨fun t => intFun (proj2L Z) t,
    fun t => k - intFun (LM.dquadOp (LM.geod p v) Z) t, ?_, ?_, ?_, ?_, ?_⟩
  · simp [intFun]
  · simp [intFun]
  · intro t ht
    have h := intFun_hasDerivAt (proj2L Z) t
    have hproj : proj01 t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
    rw [hproj] at h
    have hval : proj2L Z ⟨t, ht⟩ = k - intFun (LM.dquadOp (LM.geod p v) Z) t :=
      (hcomp ⟨t, ht⟩).2
    rw [hval] at h
    exact h
  · intro t ht
    have h := (hasDerivAt_const t k).sub
      (intFun_hasDerivAt (LM.dquadOp (LM.geod p v) Z) t)
    have hproj : proj01 t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
    have he := LM.geod_eq_ext htgt ⟨t, ht⟩
    have hz : LM.geod p v ⟨t, ht⟩ = (LM.γExt p v t, LM.ξExt p v t) := Prod.ext he.1 he.2
    have hZt : Z ⟨t, ht⟩
        = (intFun (proj2L Z) t, k - intFun (LM.dquadOp (LM.geod p v) Z) t) :=
      Prod.ext (hcomp ⟨t, ht⟩).1 (hcomp ⟨t, ht⟩).2
    rw [hproj, LM.dquadOp_apply hU Z ⟨t, ht⟩, hz, hZt, zero_sub] at h
    exact h
  · rw [← hZdef]
    exact ((hcomp ⟨1, right_mem_Icc.mpr zero_le_one⟩).1).symm

-- The second covariant derivative of a Jacobi field is of order |ξ|^2 |J|.
lemma jacobi_Q_bound {m : ℕ} (LM : LocalMetric m) {G G' : ℝ} {y ξ J K : Euc m}
    (hy : y ∈ ball LM.a₀ LM.r₁) (hG0 : 0 ≤ G)
    (hG : ∀ u v : Euc m, ‖tri (LM.Γ y) u v‖ ≤ G * ‖u‖ * ‖v‖)
    (hG' : ∀ a u v : Euc m, ‖tri (dGam LM y a) u v‖ ≤ G' * ‖a‖ * ‖u‖ * ‖v‖) :
    ‖(-(LM.dquadF (y, ξ) (J, K)) + (tri (dGam LM y ξ) ξ J
        + tri (LM.Γ y) (-(tri (LM.Γ y) ξ ξ)) J + tri (LM.Γ y) ξ K))
        + tri (LM.Γ y) ξ (K + tri (LM.Γ y) ξ J)‖
      ≤ (2 * G' + 2 * G ^ 2) * ‖ξ‖ ^ 2 * ‖J‖ := by
  have hs : tri (LM.Γ y) K ξ = tri (LM.Γ y) ξ K := LM.ΓVec_symm hy K ξ
  rw [dquadF_apply_eq LM hy, tri_add_right, hs]
  have e : -(tri (dGam LM y J) ξ ξ + tri (LM.Γ y) ξ K + tri (LM.Γ y) ξ K)
        + (tri (dGam LM y ξ) ξ J + tri (LM.Γ y) (-(tri (LM.Γ y) ξ ξ)) J + tri (LM.Γ y) ξ K)
        + (tri (LM.Γ y) ξ K + tri (LM.Γ y) ξ (tri (LM.Γ y) ξ J))
      = -tri (dGam LM y J) ξ ξ + tri (dGam LM y ξ) ξ J
        + tri (LM.Γ y) (-(tri (LM.Γ y) ξ ξ)) J + tri (LM.Γ y) ξ (tri (LM.Γ y) ξ J) := by
    abel
  rw [e]
  have b1 := hG' J ξ ξ
  have b2 := hG' ξ ξ J
  have b3 : ‖tri (LM.Γ y) (-(tri (LM.Γ y) ξ ξ)) J‖ ≤ G * (G * ‖ξ‖ * ‖ξ‖) * ‖J‖ := by
    refine (hG _ _).trans ?_
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hG ξ ξ) hG0) (norm_nonneg _)
  have b4 : ‖tri (LM.Γ y) ξ (tri (LM.Γ y) ξ J)‖ ≤ G * ‖ξ‖ * (G * ‖ξ‖ * ‖J‖) :=
    (hG _ _).trans (mul_le_mul_of_nonneg_left (hG ξ J) (mul_nonneg hG0 (norm_nonneg _)))
  have hn := norm_add_le (-tri (dGam LM y J) ξ ξ + tri (dGam LM y ξ) ξ J
        + tri (LM.Γ y) (-(tri (LM.Γ y) ξ ξ)) J) (tri (LM.Γ y) ξ (tri (LM.Γ y) ξ J))
  have hn2 := norm_add_le (-tri (dGam LM y J) ξ ξ + tri (dGam LM y ξ) ξ J)
        (tri (LM.Γ y) (-(tri (LM.Γ y) ξ ξ)) J)
  have hn3 := norm_add_le (-tri (dGam LM y J) ξ ξ) (tri (dGam LM y ξ) ξ J)
  rw [norm_neg] at hn3
  have er : (2 * G' + 2 * G ^ 2) * ‖ξ‖ ^ 2 * ‖J‖
      = G' * ‖J‖ * ‖ξ‖ * ‖ξ‖ + G' * ‖ξ‖ * ‖ξ‖ * ‖J‖ + G * (G * ‖ξ‖ * ‖ξ‖) * ‖J‖
        + G * ‖ξ‖ * (G * ‖ξ‖ * ‖J‖) := by ring
  rw [er]
  linarith

-- Crude bound for the Jacobi system by Grönwall's inequality.
lemma jacobi_crude {m : ℕ} (LM : LocalMetric m) {G G' : ℝ} {γ ξ J K : ℝ → Euc m}
    (hG0 : 0 ≤ G) (hG'0 : 0 ≤ G')
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball LM.a₀ LM.r₁)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : Euc m, ‖tri (LM.Γ (γ t)) u v‖ ≤ G * ‖u‖ * ‖v‖)
    (hG' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a u v : Euc m,
      ‖tri (dGam LM (γ t) a) u v‖ ≤ G' * ‖a‖ * ‖u‖ * ‖v‖)
    (hξ : ∀ t ∈ Icc (0 : ℝ) 1, ‖ξ t‖ ≤ 1) (hJ0 : J 0 = 0)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt J (K t) t)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt K (-(LM.dquadF (γ t, ξ t) (J t, K t))) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖J t‖ ≤ Real.exp (1 + G' + 2 * G) * ‖K 0‖ ∧
      ‖K t‖ ≤ Real.exp (1 + G' + 2 * G) * ‖K 0‖ := by
  have hcont : ContinuousOn (fun t => (J t, K t)) (Icc (0 : ℝ) 1) := fun t ht =>
    ((hJ t ht).prodMk (hK t ht)).continuousAt.continuousWithinAt
  have hder : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun t => (J t, K t))
      (K t, -(LM.dquadF (γ t, ξ t) (J t, K t))) (Ici t) t := fun t ht =>
    ((hJ t (Ico_subset_Icc_self ht)).prodMk (hK t (Ico_subset_Icc_self ht))).hasDerivWithinAt
  have h0 : ‖(J 0, K 0)‖ ≤ ‖K 0‖ := by
    rw [hJ0, Prod.norm_def, norm_zero]
    exact max_le (norm_nonneg _) le_rfl
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖(K t, -(LM.dquadF (γ t, ξ t) (J t, K t)))‖
      ≤ (1 + G' + 2 * G) * ‖(J t, K t)‖ + 0 := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    have hJle : ‖J t‖ ≤ ‖(J t, K t)‖ := norm_fst_le (J t, K t)
    have hKle : ‖K t‖ ≤ ‖(J t, K t)‖ := norm_snd_le (J t, K t)
    have hW0 : 0 ≤ ‖(J t, K t)‖ := norm_nonneg _
    have hξ1 := hξ t ht'
    have hξ0 : 0 ≤ ‖ξ t‖ := norm_nonneg _
    have hξξ : ‖ξ t‖ * ‖ξ t‖ ≤ 1 := by nlinarith
    have b1 := hG' t ht' (J t) (ξ t) (ξ t)
    have b2 := hG t ht' (K t) (ξ t)
    have b3 := hG t ht' (ξ t) (K t)
    have hn := norm_add_le (tri (dGam LM (γ t) (J t)) (ξ t) (ξ t)
      + tri (LM.Γ (γ t)) (K t) (ξ t)) (tri (LM.Γ (γ t)) (ξ t) (K t))
    have hn2 := norm_add_le (tri (dGam LM (γ t) (J t)) (ξ t) (ξ t))
      (tri (LM.Γ (γ t)) (K t) (ξ t))
    have c1 : G' * ‖J t‖ * ‖ξ t‖ * ‖ξ t‖ ≤ G' * ‖(J t, K t)‖ := by
      calc G' * ‖J t‖ * ‖ξ t‖ * ‖ξ t‖ = (G' * ‖J t‖) * (‖ξ t‖ * ‖ξ t‖) := by ring
        _ ≤ (G' * ‖J t‖) * 1 :=
            mul_le_mul_of_nonneg_left hξξ (mul_nonneg hG'0 (norm_nonneg _))
        _ ≤ G' * ‖(J t, K t)‖ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hJle hG'0
    have c2 : G * ‖K t‖ * ‖ξ t‖ ≤ G * ‖(J t, K t)‖ := by
      calc G * ‖K t‖ * ‖ξ t‖ ≤ (G * ‖K t‖) * 1 :=
            mul_le_mul_of_nonneg_left hξ1 (mul_nonneg hG0 (norm_nonneg _))
        _ ≤ G * ‖(J t, K t)‖ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hKle hG0
    have c3 : G * ‖ξ t‖ * ‖K t‖ ≤ G * ‖(J t, K t)‖ := by
      calc G * ‖ξ t‖ * ‖K t‖ = G * ‖K t‖ * ‖ξ t‖ := by ring
        _ ≤ G * ‖(J t, K t)‖ := c2
    rw [add_zero, Prod.norm_def, norm_neg, dquadF_apply_eq LM (hy t ht')]
    refine max_le ?_ ?_
    · nlinarith [mul_nonneg hG'0 hW0, mul_nonneg hG0 hW0]
    · linarith
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder h0 hbound t ht
  rw [gronwallBound_ε0, sub_zero] at h
  have hexp : ‖K 0‖ * Real.exp ((1 + G' + 2 * G) * t)
      ≤ Real.exp (1 + G' + 2 * G) * ‖K 0‖ := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have h1 : 0 ≤ 1 + G' + 2 * G := by linarith
    nlinarith [ht.2]
  exact ⟨(norm_fst_le (J t, K t)).trans (h.trans hexp),
    (norm_snd_le (J t, K t)).trans (h.trans hexp)⟩

lemma mvt01 {f f' : ℝ → ℝ} {C : ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, |f' t| ≤ C) : ∀ t ∈ Icc (0 : ℝ) 1, |f t - f 0| ≤ C := by
  intro t ht
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hf x hx).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hb x hx)
    (left_mem_Icc.mpr zero_le_one) ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0 (left_mem_Icc.mpr zero_le_one))
  exact h.trans (by nlinarith [ht.2])

-- The scalar comparison: with A = D_t J and Q = D_t A, the functions |A|^2, <J, A> and |J|^2
-- are controlled by the mean value theorem; no square root is taken.
lemma jacobi_scalar {m : ℕ} (LM : LocalMetric m) {Mg G G' E : ℝ} {γ ξ J K : ℝ → Euc m}
    (hG0 : 0 ≤ G)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball LM.a₀ LM.r₁)
    (hMg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Euc m, LM.gnorm (γ t) w ≤ Mg * ‖w‖)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : Euc m, ‖tri (LM.Γ (γ t)) u v‖ ≤ G * ‖u‖ * ‖v‖)
    (hG' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a u v : Euc m,
      ‖tri (dGam LM (γ t) a) u v‖ ≤ G' * ‖a‖ * ‖u‖ * ‖v‖)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (ξ t) t)
    (hξd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ξ (-(LM.ΓVec (γ t) (ξ t) (ξ t))) t)
    (hJ0 : J 0 = 0)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt J (K t) t)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt K (-(LM.dquadF (γ t, ξ t) (J t, K t))) t)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1,
      Mg ^ 2 * ((2 * G' + 2 * G ^ 2) * ‖ξ t‖ ^ 2 * ‖J t‖) * (‖K t‖ + G * ‖ξ t‖ * ‖J t‖) ≤ E ∧
      Mg ^ 2 * ‖J t‖ * ((2 * G' + 2 * G ^ 2) * ‖ξ t‖ ^ 2 * ‖J t‖) ≤ E) :
    |LM.inner (γ 1) (J 1) (J 1) - LM.inner (γ 0) (K 0) (K 0)| ≤ 6 * E := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ → Euc m, ∀ t, A t = K t + tri (LM.Γ (γ t)) (ξ t) (J t) :=
    ⟨_, fun t => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → Euc m, ∀ t, Q t =
      (-(LM.dquadF (γ t, ξ t) (J t, K t)) + (tri (dGam LM (γ t) (ξ t)) (ξ t) (J t)
        + tri (LM.Γ (γ t)) (-(tri (LM.Γ (γ t)) (ξ t) (ξ t))) (J t)
        + tri (LM.Γ (γ t)) (ξ t) (K t)))
        + tri (LM.Γ (γ t)) (ξ t) (A t) := ⟨_, fun t => rfl⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hAd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt A
      (-(LM.dquadF (γ t, ξ t) (J t, K t)) + (tri (dGam LM (γ t) (ξ t)) (ξ t) (J t)
        + tri (LM.Γ (γ t)) (-(tri (LM.Γ (γ t)) (ξ t) (ξ t))) (J t)
        + tri (LM.Γ (γ t)) (ξ t) (K t))) t := by
    intro t ht
    have hc : ∀ l i j, HasDerivAt (fun s => LM.Γ (γ s) l i j) (dGam LM (γ t) (ξ t) l i j) t :=
      fun l i j => (((LM.Γ_contDiffOn l i j).contDiffAt
        (isOpen_ball.mem_nhds (hy t ht))).differentiableAt
          (by decide)).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    have h := (hK t ht).add (tri_hasDerivAt (c := fun s => LM.Γ (γ s))
      (c' := dGam LM (γ t) (ξ t)) hc (hξd t ht) (hJ t ht))
    have hfun : A = fun s => K s + tri (LM.Γ (γ s)) (ξ s) (J s) := funext hA
    rw [hfun]
    exact h
  have hQn : ∀ t ∈ Icc (0 : ℝ) 1, ‖Q t‖ ≤ (2 * G' + 2 * G ^ 2) * ‖ξ t‖ ^ 2 * ‖J t‖ := by
    intro t ht
    rw [hQ t, hA t]
    exact jacobi_Q_bound LM (hy t ht) hG0 (hG t ht) (hG' t ht)
  have hAn : ∀ t ∈ Icc (0 : ℝ) 1, ‖A t‖ ≤ ‖K t‖ + G * ‖ξ t‖ * ‖J t‖ := by
    intro t ht
    rw [hA t]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hG t ht _ _))
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X Y : Euc m,
      |LM.inner (γ t) X Y| ≤ Mg ^ 2 * ‖X‖ * ‖Y‖ := by
    intro t ht X Y
    have h1 := LM.inner_le_gnorm_mul (hy t ht) X Y
    have h2 := hMg t ht X
    have h3 := hMg t ht Y
    have hMg0 : 0 ≤ Mg * ‖X‖ := (LM.gnorm_nonneg _ _).trans h2
    calc |LM.inner (γ t) X Y| ≤ LM.gnorm (γ t) X * LM.gnorm (γ t) Y := h1
      _ ≤ (Mg * ‖X‖) * (Mg * ‖Y‖) := mul_le_mul h2 h3 (LM.gnorm_nonneg _ _) hMg0
      _ = Mg ^ 2 * ‖X‖ * ‖Y‖ := by ring
  have hQA : ∀ t ∈ Icc (0 : ℝ) 1, Mg ^ 2 * ‖Q t‖ * ‖A t‖ ≤ E := by
    intro t ht
    have hq0 : 0 ≤ (2 * G' + 2 * G ^ 2) * ‖ξ t‖ ^ 2 * ‖J t‖ := (norm_nonneg _).trans (hQn t ht)
    calc Mg ^ 2 * ‖Q t‖ * ‖A t‖
        ≤ Mg ^ 2 * ((2 * G' + 2 * G ^ 2) * ‖ξ t‖ ^ 2 * ‖J t‖)
            * (‖K t‖ + G * ‖ξ t‖ * ‖J t‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hQn t ht) (sq_nonneg Mg)) (hAn t ht)
            (norm_nonneg _) (mul_nonneg (sq_nonneg Mg) hq0)
      _ ≤ E := (hE t ht).1
  have hJQ : ∀ t ∈ Icc (0 : ℝ) 1, Mg ^ 2 * ‖J t‖ * ‖Q t‖ ≤ E := by
    intro t ht
    exact (mul_le_mul_of_nonneg_left (hQn t ht)
      (mul_nonneg (sq_nonneg Mg) (norm_nonneg _))).trans (hE t ht).2
  have hA0 : A 0 = K 0 := by rw [hA 0, hJ0, tri_zero_right, add_zero]
  -- first function: |A|^2
  have hφd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => LM.inner (γ s) (A s) (A s))
      (LM.inner (γ t) (Q t) (A t) + LM.inner (γ t) (A t) (Q t)) t := by
    intro t ht
    have h := LM.hasDerivAt_inner (hy t ht) (hγ t ht) (hAd t ht) (hAd t ht)
    rw [hQ t]
    exact h
  have hφb : ∀ t ∈ Icc (0 : ℝ) 1,
      |LM.inner (γ t) (Q t) (A t) + LM.inner (γ t) (A t) (Q t)| ≤ 2 * E := by
    intro t ht
    have ha := (hin t ht (Q t) (A t)).trans (hQA t ht)
    have hb : |LM.inner (γ t) (A t) (Q t)| ≤ E := by
      refine (hin t ht (A t) (Q t)).trans ?_
      calc Mg ^ 2 * ‖A t‖ * ‖Q t‖ = Mg ^ 2 * ‖Q t‖ * ‖A t‖ := by ring
        _ ≤ E := hQA t ht
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, (abs_le.mp hb).1],
      by linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]⟩
  have hφ := mvt01 hφd hφb
  -- second function: <J, A> - I t
  have hχd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun s => LM.inner (γ s) (J s) (A s) - LM.inner (γ 0) (K 0) (K 0) * s)
      (LM.inner (γ t) (A t) (A t) + LM.inner (γ t) (J t) (Q t)
        - LM.inner (γ 0) (K 0) (K 0)) t := by
    intro t ht
    have h := LM.hasDerivAt_inner (hy t ht) (hγ t ht) (hJ t ht) (hAd t ht)
    have e1 : K t + LM.ΓVec (γ t) (ξ t) (J t) = A t := (hA t).symm
    rw [e1] at h
    have h2 := h.sub ((hasDerivAt_id t).const_mul (LM.inner (γ 0) (K 0) (K 0)))
    rw [mul_one] at h2
    rw [hQ t]
    exact h2
  have hχb : ∀ t ∈ Icc (0 : ℝ) 1, |LM.inner (γ t) (A t) (A t) + LM.inner (γ t) (J t) (Q t)
        - LM.inner (γ 0) (K 0) (K 0)| ≤ 3 * E := by
    intro t ht
    have h1 := hφ t ht
    simp only [hA0] at h1
    have h2 := (hin t ht (J t) (Q t)).trans (hJQ t ht)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, (abs_le.mp h2).1],
      by linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]⟩
  have hχ := mvt01 hχd hχb
  have hχ' : ∀ t ∈ Icc (0 : ℝ) 1,
      |LM.inner (γ t) (J t) (A t) - LM.inner (γ 0) (K 0) (K 0) * t| ≤ 3 * E := by
    intro t ht
    have h := hχ t ht
    simp only [hJ0, LM.inner_zero_left, mul_zero, sub_zero] at h
    exact h
  -- third function: |J|^2 - I t^2
  have hψd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun s => LM.inner (γ s) (J s) (J s) - LM.inner (γ 0) (K 0) (K 0) * (s * s))
      (LM.inner (γ t) (A t) (J t) + LM.inner (γ t) (J t) (A t)
        - LM.inner (γ 0) (K 0) (K 0) * (1 * t + t * 1)) t := by
    intro t ht
    have h := LM.hasDerivAt_inner (hy t ht) (hγ t ht) (hJ t ht) (hJ t ht)
    have e1 : K t + LM.ΓVec (γ t) (ξ t) (J t) = A t := (hA t).symm
    rw [e1] at h
    exact h.sub (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul
      (LM.inner (γ 0) (K 0) (K 0)))
  have hψb : ∀ t ∈ Icc (0 : ℝ) 1, |LM.inner (γ t) (A t) (J t) + LM.inner (γ t) (J t) (A t)
        - LM.inner (γ 0) (K 0) (K 0) * (1 * t + t * 1)| ≤ 6 * E := by
    intro t ht
    have h1 := hχ' t ht
    have e : LM.inner (γ 0) (K 0) (K 0) * (1 * t + t * 1)
        = 2 * (LM.inner (γ 0) (K 0) (K 0) * t) := by ring
    rw [LM.inner_symm (hy t ht) (A t) (J t), e]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  have hψ := mvt01 hψd hψb 1 h11
  simp only [hJ0, LM.inner_zero_left, mul_zero, sub_zero, mul_one] at hψ
  exact hψ

-- The Jacobi field estimate in a normal chart. The differential of exp_p at v, applied to k,
-- is the value at time 1 of the solution Z = (J, K) of the linearised geodesic equation with
-- J(0) = 0, K(0) = k. Its squared length differs from that of k by a relative O(|v|^2).
lemma NChart.jacobi_est (N : NChart n x₀) (hn : 0 < n) :
    ∃ c ρ₂ : ℝ, 0 < c ∧ 0 < ρ₂ ∧ ρ₂ < N.ρ_0 ∧
      ∀ p ∈ ball N.LM.a₀ N.r_n, ∀ v : Euc n, N.LM.gnorm p v ≤ ρ₂ →
        ∀ L : PathPair n ≃L[ℝ] PathPair n,
          (L : PathPair n →L[ℝ] PathPair n) = N.LM.dpsi (N.LM.geod p v) →
          ∀ k : Euc n,
            |N.LM.inner (N.LM.exp p v)
                (L.symm (constPairL (0, k)) ⟨1, right_mem_Icc.mpr zero_le_one⟩).1
                (L.symm (constPairL (0, k)) ⟨1, right_mem_Icc.mpr zero_le_one⟩).1
              - N.LM.inner p k k| ≤ c * N.LM.gnorm p v ^ 2 * N.LM.inner p k k := by
  obtain ⟨G, G', hG0, hG'0, hGb, hG'b⟩ := exists_Gam_bounds N.LM N.hr_m.le N.hrm_lt
  have hm := N.hm_g
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp (1 + G' + 2 * G) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; exact Real.exp_pos _
  have hP0 : 0 ≤ 2 * G' + 2 * G ^ 2 := by nlinarith [sq_nonneg G]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = N.M_g ^ 2 * (2 * G' + 2 * G ^ 2) * (1 + G) * B ^ 2 :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hP0) (by linarith)) (sq_nonneg _)
  have hm4 : 0 < N.m_g ^ 4 := pow_pos hm 4
  have hDm : 0 ≤ D / N.m_g ^ 4 := div_nonneg hD0 hm4.le
  refine ⟨6 * (D / N.m_g ^ 4) + 1, min (N.ρ_0 / 2) N.m_g, by linarith,
    lt_min (half_pos N.hρ_0) hm, (min_le_left _ _).trans_lt (half_lt_self N.hρ_0), ?_⟩
  intro p hp v hv L hL k
  have hσ0 : 0 ≤ N.LM.gnorm p v := N.LM.gnorm_nonneg _ _
  have hσ_lt : N.LM.gnorm p v < N.ρ_0 :=
    (hv.trans (min_le_left _ _)).trans_lt (half_lt_self N.hρ_0)
  have hσ_m : N.LM.gnorm p v ≤ N.m_g := hv.trans (min_le_right _ _)
  obtain ⟨hv_re, _, _, _, _, hγ_rm⟩ := N.hball_exp p hp v hσ_lt
  have hp_g : p ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hp
  have hv_g : v ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) hv_re
  obtain ⟨htgt, hU, _, _, _⟩ := N.hrg p hp_g v hv_g
  obtain ⟨J, K, hJ0, hK0, hJ, hK, hJ1⟩ := jacobi_paths N.LM htgt hU hL k
  rw [← hJ1, ← N.LM.γExt_one htgt]
  have hp1 : p ∈ ball N.LM.a₀ N.LM.r₁ := N.ball_rn_sub hp
  have hy : ∀ t ∈ Icc (0 : ℝ) 1, N.LM.γExt p v t ∈ ball N.LM.a₀ N.LM.r₁ := fun t ht =>
    Metric.ball_subset_ball N.hrm_lt.le (hγ_rm t ht)
  have hcb : ∀ t ∈ Icc (0 : ℝ) 1, N.LM.γExt p v t ∈ closedBall N.LM.a₀ N.r_m := fun t ht =>
    Metric.ball_subset_closedBall (hγ_rm t ht)
  have hGt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u w : Euc n,
      ‖tri (N.LM.Γ (N.LM.γExt p v t)) u w‖ ≤ G * ‖u‖ * ‖w‖ :=
    fun t ht u w => hGb _ (hcb t ht) u w
  have hG't : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a u w : Euc n,
      ‖tri (dGam N.LM (N.LM.γExt p v t) a) u w‖ ≤ G' * ‖a‖ * ‖u‖ * ‖w‖ :=
    fun t ht a u w => hG'b _ (hcb t ht) a u w
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = N.LM.gnorm p v / N.m_g := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg hσ0 hm.le
  have hs1 : s ≤ 1 := by rw [hs]; exact (div_le_one hm).mpr hσ_m
  have hξn : ∀ t ∈ Icc (0 : ℝ) 1, ‖N.LM.ξExt p v t‖ ≤ s := by
    intro t ht
    have h1 := (N.hmbd _ (hcb t ht) (N.LM.ξExt p v t)).1
    have h2 : N.LM.gnorm (N.LM.γExt p v t) (N.LM.ξExt p v t) = N.LM.gnorm p v := by
      simp only [LocalMetric.gnorm, N.LM.geod_const_speed htgt hU ht]
    rw [h2, mul_comm] at h1
    rw [hs, le_div_iff₀ hm]
    exact h1
  have hξ1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖N.LM.ξExt p v t‖ ≤ 1 := fun t ht =>
    (hξn t ht).trans hs1
  have hcr := jacobi_crude N.LM hG0 hG'0 hy hGt hG't hξ1 hJ0 hJ hK
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ‖k‖ := ⟨_, rfl⟩
  rw [hK0, ← hB, ← hκ] at hcr
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact norm_nonneg _
  have hI0 : 0 ≤ N.LM.inner p k k := N.LM.inner_nonneg hp1 k
  have hκI : κ ^ 2 ≤ N.LM.inner p k k / N.m_g ^ 2 := by
    have h1 := (N.hmbd p (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (N.hrn_re.trans N.hre_rm) hp)) k).1
    rw [← hκ] at h1
    have h2 : (N.m_g * κ) ^ 2 ≤ N.LM.gnorm p k ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hm.le hκ0) h1 2
    rw [N.LM.gnorm_sq hp1] at h2
    rw [le_div_iff₀ (pow_pos hm 2)]
    calc κ ^ 2 * N.m_g ^ 2 = (N.m_g * κ) ^ 2 := by ring
      _ ≤ N.LM.inner p k k := h2
  have hTE : D * s ^ 2 * κ ^ 2
      ≤ D / N.m_g ^ 4 * N.LM.gnorm p v ^ 2 * N.LM.inner p k k := by
    have h1 : D * s ^ 2 * κ ^ 2 ≤ D * s ^ 2 * (N.LM.inner p k k / N.m_g ^ 2) :=
      mul_le_mul_of_nonneg_left hκI (mul_nonneg hD0 (sq_nonneg _))
    have h2 : D * s ^ 2 * (N.LM.inner p k k / N.m_g ^ 2)
        = D / N.m_g ^ 4 * N.LM.gnorm p v ^ 2 * N.LM.inner p k k := by
      rw [hs]
      ring
    rw [h2] at h1
    exact h1
  have hE : ∀ t ∈ Icc (0 : ℝ) 1,
      N.M_g ^ 2 * ((2 * G' + 2 * G ^ 2) * ‖N.LM.ξExt p v t‖ ^ 2 * ‖J t‖)
          * (‖K t‖ + G * ‖N.LM.ξExt p v t‖ * ‖J t‖)
        ≤ D / N.m_g ^ 4 * N.LM.gnorm p v ^ 2 * N.LM.inner p k k ∧
      N.M_g ^ 2 * ‖J t‖ * ((2 * G' + 2 * G ^ 2) * ‖N.LM.ξExt p v t‖ ^ 2 * ‖J t‖)
        ≤ D / N.m_g ^ 4 * N.LM.gnorm p v ^ 2 * N.LM.inner p k k := by
    intro t ht
    obtain ⟨hJb, hKb⟩ := hcr t ht
    have hx0 : 0 ≤ ‖N.LM.ξExt p v t‖ := norm_nonneg _
    have hx := hξn t ht
    have hx1 := hξ1 t ht
    have hj0 : 0 ≤ ‖J t‖ := norm_nonneg _
    have hBκ : 0 ≤ B * κ := mul_nonneg hB0.le hκ0
    have hx2 : ‖N.LM.ξExt p v t‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hx0 hx 2
    have ha : (2 * G' + 2 * G ^ 2) * ‖N.LM.ξExt p v t‖ ^ 2 * ‖J t‖
        ≤ (2 * G' + 2 * G ^ 2) * s ^ 2 * (B * κ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx2 hP0) hJb hj0 (mul_nonneg hP0 (sq_nonneg _))
    have ha0 : 0 ≤ (2 * G' + 2 * G ^ 2) * ‖N.LM.ξExt p v t‖ ^ 2 * ‖J t‖ :=
      mul_nonneg (mul_nonneg hP0 (sq_nonneg _)) hj0
    have hb : ‖K t‖ + G * ‖N.LM.ξExt p v t‖ * ‖J t‖ ≤ (1 + G) * (B * κ) := by
      have h1 : G * ‖N.LM.ξExt p v t‖ * ‖J t‖ ≤ G * 1 * (B * κ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx1 hG0) hJb hj0 (by linarith)
      linarith
    have hb0 : 0 ≤ ‖K t‖ + G * ‖N.LM.ξExt p v t‖ * ‖J t‖ :=
      add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hG0 hx0) hj0)
    have hM0 : 0 ≤ N.M_g ^ 2 := sq_nonneg _
    constructor
    · calc N.M_g ^ 2 * ((2 * G' + 2 * G ^ 2) * ‖N.LM.ξExt p v t‖ ^ 2 * ‖J t‖)
              * (‖K t‖ + G * ‖N.LM.ξExt p v t‖ * ‖J t‖)
          ≤ N.M_g ^ 2 * ((2 * G' + 2 * G ^ 2) * s ^ 2 * (B * κ)) * ((1 + G) * (B * κ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha hM0) hb hb0
              (mul_nonneg hM0 (ha0.trans ha))
        _ = D * s ^ 2 * κ ^ 2 := by rw [hD]; ring
        _ ≤ D / N.m_g ^ 4 * N.LM.gnorm p v ^ 2 * N.LM.inner p k k := hTE
    · have hnn : 0 ≤ N.M_g ^ 2 * (2 * G' + 2 * G ^ 2) * B ^ 2 * s ^ 2 * κ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 hP0) (sq_nonneg _)) (sq_nonneg _))
          (sq_nonneg _)
      have hsplit : D * s ^ 2 * κ ^ 2
          = N.M_g ^ 2 * (B * κ) * ((2 * G' + 2 * G ^ 2) * s ^ 2 * (B * κ))
            + N.M_g ^ 2 * (2 * G' + 2 * G ^ 2) * B ^ 2 * s ^ 2 * κ ^ 2 * G := by
        rw [hD]; ring
      calc N.M_g ^ 2 * ‖J t‖ * ((2 * G' + 2 * G ^ 2) * ‖N.LM.ξExt p v t‖ ^ 2 * ‖J t‖)
          ≤ N.M_g ^ 2 * (B * κ) * ((2 * G' + 2 * G ^ 2) * s ^ 2 * (B * κ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hJb hM0) ha ha0 (mul_nonneg hM0 hBκ)
        _ ≤ D * s ^ 2 * κ ^ 2 := by
            rw [hsplit]
            linarith [mul_nonneg hnn hG0]
        _ ≤ D / N.m_g ^ 4 * N.LM.gnorm p v ^ 2 * N.LM.inner p k k := hTE
  have hfin := jacobi_scalar N.LM hG0 hy (fun t ht w => (N.hmbd _ (hcb t ht) w).2) hGt hG't
    (fun t ht => N.LM.γExt_hasDerivAt htgt ht) (fun t ht => N.LM.ξExt_hasDerivAt htgt hU ht)
    hJ0 hJ hK hE
  rw [N.LM.γExt_zero, hK0] at hfin
  have hnn : 0 ≤ N.LM.gnorm p v ^ 2 * N.LM.inner p k k := mul_nonneg (sq_nonneg _) hI0
  have hsplit : (6 * (D / N.m_g ^ 4) + 1) * N.LM.gnorm p v ^ 2 * N.LM.inner p k k
      = 6 * (D / N.m_g ^ 4 * N.LM.gnorm p v ^ 2 * N.LM.inner p k k)
        + N.LM.gnorm p v ^ 2 * N.LM.inner p k k := by ring
  rw [hsplit]
  linarith

-- ===== Jacobi fields with general initial data (for the translation leaf) =====

lemma tri_smul_right {m : ℕ} (c : Fin m → Fin m → Fin m → ℝ) (r : ℝ) (u v : Euc m) :
    tri c u (r • v) = r • tri c u v := by
  ext l
  simp only [tri, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma tri_neg_right {m : ℕ} (c : Fin m → Fin m → Fin m → ℝ) (u v : Euc m) :
    tri c u (-v) = -tri c u v := by
  rw [← neg_one_smul ℝ v, tri_smul_right, neg_one_smul]

lemma tri_sub_right {m : ℕ} (c : Fin m → Fin m → Fin m → ℝ) (u v w : Euc m) :
    tri c u (v - w) = tri c u v - tri c u w := by
  rw [sub_eq_add_neg, tri_add_right, tri_neg_right, ← sub_eq_add_neg]

-- The exponential map along a curve of base points and vectors.
lemma exp_curve_hasDerivAt {m : ℕ} (LM : LocalMetric m) {σ V : ℝ → Euc m} {σ' V' : Euc m}
    {s : ℝ} {L : PathPair m ≃L[ℝ] PathPair m}
    (hLs : HasStrictFDerivAt LM.psiHomeo.symm (L.symm : PathPair m →L[ℝ] PathPair m)
      (constPairL (σ s, V s)))
    (hσ : HasDerivAt σ σ' s) (hV : HasDerivAt V V' s) :
    HasDerivAt (fun r => LM.exp (σ r) (V r))
      (L.symm (constPairL (σ', V')) ⟨1, right_mem_Icc.mpr zero_le_one⟩).1 s := by
  have h1 : HasDerivAt (fun r => (σ r, V r)) (σ', V') s := hσ.prodMk hV
  have h2 := (constPairL (n := m)).hasFDerivAt.comp_hasDerivAt s h1
  have h3 := hLs.hasFDerivAt.comp_hasDerivAt s h2
  have h4 := (evalAtL (n := m) ⟨1, right_mem_Icc.mpr zero_le_one⟩).hasFDerivAt.comp_hasDerivAt
    s h3
  exact (ContinuousLinearMap.fst ℝ (Euc m) (Euc m)).hasFDerivAt.comp_hasDerivAt s h4

lemma jacobi_paths' {m : ℕ} (LM : LocalMetric m) {p v : Euc m}
    (htgt : constPairL (p, v) ∈ LM.psiHomeo.target) (hU : LM.geod p v ∈ LM.U_V)
    {L : PathPair m ≃L[ℝ] PathPair m}
    (hL : (L : PathPair m →L[ℝ] PathPair m) = LM.dpsi (LM.geod p v)) (a k : Euc m) :
    ∃ J K : ℝ → Euc m, J 0 = a ∧ K 0 = k ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt J (K t) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt K
        (-(LM.dquadF (LM.γExt p v t, LM.ξExt p v t) (J t, K t))) t) ∧
      J 1 = (L.symm (constPairL (a, k)) ⟨1, right_mem_Icc.mpr zero_le_one⟩).1 := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : PathPair m, Z = L.symm (constPairL (a, k)) := ⟨_, rfl⟩
  have hZ : LM.dpsi (LM.geod p v) Z = constPairL (a, k) := by
    rw [← hL, hZdef]
    exact L.apply_symm_apply _
  have hcomp : ∀ t : I01, (Z t).1 = a + intFun (proj2L Z) t.1 ∧
      (Z t).2 = k - intFun (LM.dquadOp (LM.geod p v) Z) t.1 := by
    intro t
    have ht := congrArg (fun z : PathPair m => z t) hZ
    have h1 : (Z t).1 - intFun (proj2L Z) t.1 = a := congrArg Prod.fst ht
    have h2 : (Z t).2 + intFun (LM.dquadOp (LM.geod p v) Z) t.1 = k := congrArg Prod.snd ht
    exact ⟨by rw [← h1]; abel, eq_sub_of_add_eq h2⟩
  refine ⟨fun t => a + intFun (proj2L Z) t,
    fun t => k - intFun (LM.dquadOp (LM.geod p v) Z) t, ?_, ?_, ?_, ?_, ?_⟩
  · simp [intFun]
  · simp [intFun]
  · intro t ht
    have h := (hasDerivAt_const t a).add (intFun_hasDerivAt (proj2L Z) t)
    have hproj : proj01 t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
    have hval : proj2L Z ⟨t, ht⟩ = k - intFun (LM.dquadOp (LM.geod p v) Z) t :=
      (hcomp ⟨t, ht⟩).2
    rw [hproj, hval, zero_add] at h
    exact h
  · intro t ht
    have h := (hasDerivAt_const t k).sub
      (intFun_hasDerivAt (LM.dquadOp (LM.geod p v) Z) t)
    have hproj : proj01 t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
    have he := LM.geod_eq_ext htgt ⟨t, ht⟩
    have hz : LM.geod p v ⟨t, ht⟩ = (LM.γExt p v t, LM.ξExt p v t) := Prod.ext he.1 he.2
    have hZt : Z ⟨t, ht⟩
        = (a + intFun (proj2L Z) t, k - intFun (LM.dquadOp (LM.geod p v) Z) t) :=
      Prod.ext (hcomp ⟨t, ht⟩).1 (hcomp ⟨t, ht⟩).2
    rw [hproj, LM.dquadOp_apply hU Z ⟨t, ht⟩, hz, hZt, zero_sub] at h
    exact h
  · rw [← hZdef]
    exact ((hcomp ⟨1, right_mem_Icc.mpr zero_le_one⟩).1).symm

lemma jacobi_crude' {m : ℕ} (LM : LocalMetric m) {G G' : ℝ} {γ ξ J K : ℝ → Euc m}
    (hG0 : 0 ≤ G) (hG'0 : 0 ≤ G')
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball LM.a₀ LM.r₁)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : Euc m, ‖tri (LM.Γ (γ t)) u v‖ ≤ G * ‖u‖ * ‖v‖)
    (hG' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a u v : Euc m,
      ‖tri (dGam LM (γ t) a) u v‖ ≤ G' * ‖a‖ * ‖u‖ * ‖v‖)
    (hξ : ∀ t ∈ Icc (0 : ℝ) 1, ‖ξ t‖ ≤ 1)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt J (K t) t)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt K (-(LM.dquadF (γ t, ξ t) (J t, K t))) t) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖J t‖ ≤ Real.exp (1 + G' + 2 * G) * (‖J 0‖ + ‖K 0‖) ∧
      ‖K t‖ ≤ Real.exp (1 + G' + 2 * G) * (‖J 0‖ + ‖K 0‖) := by
  have hcont : ContinuousOn (fun t => (J t, K t)) (Icc (0 : ℝ) 1) := fun t ht =>
    ((hJ t ht).prodMk (hK t ht)).continuousAt.continuousWithinAt
  have hder : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun t => (J t, K t))
      (K t, -(LM.dquadF (γ t, ξ t) (J t, K t))) (Ici t) t := fun t ht =>
    ((hJ t (Ico_subset_Icc_self ht)).prodMk (hK t (Ico_subset_Icc_self ht))).hasDerivWithinAt
  have h0 : ‖(J 0, K 0)‖ ≤ ‖J 0‖ + ‖K 0‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖(K t, -(LM.dquadF (γ t, ξ t) (J t, K t)))‖
      ≤ (1 + G' + 2 * G) * ‖(J t, K t)‖ + 0 := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    have hJle : ‖J t‖ ≤ ‖(J t, K t)‖ := norm_fst_le (J t, K t)
    have hKle : ‖K t‖ ≤ ‖(J t, K t)‖ := norm_snd_le (J t, K t)
    have hW0 : 0 ≤ ‖(J t, K t)‖ := norm_nonneg _
    have hξ1 := hξ t ht'
    have hξ0 : 0 ≤ ‖ξ t‖ := norm_nonneg _
    have hξξ : ‖ξ t‖ * ‖ξ t‖ ≤ 1 := by nlinarith
    have b1 := hG' t ht' (J t) (ξ t) (ξ t)
    have b2 := hG t ht' (K t) (ξ t)
    have b3 := hG t ht' (ξ t) (K t)
    have hn := norm_add_le (tri (dGam LM (γ t) (J t)) (ξ t) (ξ t)
      + tri (LM.Γ (γ t)) (K t) (ξ t)) (tri (LM.Γ (γ t)) (ξ t) (K t))
    have hn2 := norm_add_le (tri (dGam LM (γ t) (J t)) (ξ t) (ξ t))
      (tri (LM.Γ (γ t)) (K t) (ξ t))
    have c1 : G' * ‖J t‖ * ‖ξ t‖ * ‖ξ t‖ ≤ G' * ‖(J t, K t)‖ := by
      calc G' * ‖J t‖ * ‖ξ t‖ * ‖ξ t‖ = (G' * ‖J t‖) * (‖ξ t‖ * ‖ξ t‖) := by ring
        _ ≤ (G' * ‖J t‖) * 1 :=
            mul_le_mul_of_nonneg_left hξξ (mul_nonneg hG'0 (norm_nonneg _))
        _ ≤ G' * ‖(J t, K t)‖ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hJle hG'0
    have c2 : G * ‖K t‖ * ‖ξ t‖ ≤ G * ‖(J t, K t)‖ := by
      calc G * ‖K t‖ * ‖ξ t‖ ≤ (G * ‖K t‖) * 1 :=
            mul_le_mul_of_nonneg_left hξ1 (mul_nonneg hG0 (norm_nonneg _))
        _ ≤ G * ‖(J t, K t)‖ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left hKle hG0
    have c3 : G * ‖ξ t‖ * ‖K t‖ ≤ G * ‖(J t, K t)‖ := by
      calc G * ‖ξ t‖ * ‖K t‖ = G * ‖K t‖ * ‖ξ t‖ := by ring
        _ ≤ G * ‖(J t, K t)‖ := c2
    rw [add_zero, Prod.norm_def, norm_neg, dquadF_apply_eq LM (hy t ht')]
    refine max_le ?_ ?_
    · nlinarith [mul_nonneg hG'0 hW0, mul_nonneg hG0 hW0]
    · linarith
  intro t ht
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder h0 hbound t ht
  rw [gronwallBound_ε0, sub_zero] at h
  have hexp : (‖J 0‖ + ‖K 0‖) * Real.exp ((1 + G' + 2 * G) * t)
      ≤ Real.exp (1 + G' + 2 * G) * (‖J 0‖ + ‖K 0‖) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))
    have h1 : 0 ≤ 1 + G' + 2 * G := by linarith
    nlinarith [ht.2]
  exact ⟨(norm_fst_le (J t, K t)).trans (h.trans hexp),
    (norm_snd_le (J t, K t)).trans (h.trans hexp)⟩

lemma jacobi_A_deriv {m : ℕ} (LM : LocalMetric m) {γ ξ J K : ℝ → Euc m} {t : ℝ}
    (hyt : γ t ∈ ball LM.a₀ LM.r₁) (hγ : HasDerivAt γ (ξ t) t)
    (hξd : HasDerivAt ξ (-(LM.ΓVec (γ t) (ξ t) (ξ t))) t)
    (hJ : HasDerivAt J (K t) t)
    (hK : HasDerivAt K (-(LM.dquadF (γ t, ξ t) (J t, K t))) t) :
    HasDerivAt (fun s => K s + tri (LM.Γ (γ s)) (ξ s) (J s))
      (-(LM.dquadF (γ t, ξ t) (J t, K t)) + (tri (dGam LM (γ t) (ξ t)) (ξ t) (J t)
        + tri (LM.Γ (γ t)) (-(tri (LM.Γ (γ t)) (ξ t) (ξ t))) (J t)
        + tri (LM.Γ (γ t)) (ξ t) (K t))) t := by
  have hc : ∀ l i j, HasDerivAt (fun s => LM.Γ (γ s) l i j) (dGam LM (γ t) (ξ t) l i j) t :=
    fun l i j => (((LM.Γ_contDiffOn l i j).contDiffAt
      (isOpen_ball.mem_nhds hyt)).differentiableAt
        (by decide)).hasFDerivAt.comp_hasDerivAt t hγ
  exact hK.add (tri_hasDerivAt (c := fun s => LM.Γ (γ s))
    (c' := dGam LM (γ t) (ξ t)) hc hξd hJ)

-- General initial data: |J(1)|^2 = |J(0)|^2 + 2 <J(0), A(0)> + |A(0)|^2 up to 6 E.
lemma jacobi_scalar' {m : ℕ} (LM : LocalMetric m) {Mg G G' E : ℝ} {γ ξ J K : ℝ → Euc m}
    (hG0 : 0 ≤ G)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball LM.a₀ LM.r₁)
    (hMg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : Euc m, LM.gnorm (γ t) w ≤ Mg * ‖w‖)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : Euc m, ‖tri (LM.Γ (γ t)) u v‖ ≤ G * ‖u‖ * ‖v‖)
    (hG' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a u v : Euc m,
      ‖tri (dGam LM (γ t) a) u v‖ ≤ G' * ‖a‖ * ‖u‖ * ‖v‖)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (ξ t) t)
    (hξd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ξ (-(LM.ΓVec (γ t) (ξ t) (ξ t))) t)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt J (K t) t)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt K (-(LM.dquadF (γ t, ξ t) (J t, K t))) t)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1,
      Mg ^ 2 * ((2 * G' + 2 * G ^ 2) * ‖ξ t‖ ^ 2 * ‖J t‖) * (‖K t‖ + G * ‖ξ t‖ * ‖J t‖) ≤ E ∧
      Mg ^ 2 * ‖J t‖ * ((2 * G' + 2 * G ^ 2) * ‖ξ t‖ ^ 2 * ‖J t‖) ≤ E) :
    |LM.inner (γ 1) (J 1) (J 1) - (LM.inner (γ 0) (J 0) (J 0)
        + 2 * LM.inner (γ 0) (J 0) (K 0 + tri (LM.Γ (γ 0)) (ξ 0) (J 0))
        + LM.inner (γ 0) (K 0 + tri (LM.Γ (γ 0)) (ξ 0) (J 0))
            (K 0 + tri (LM.Γ (γ 0)) (ξ 0) (J 0)))| ≤ 6 * E := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ → Euc m, ∀ t, A t = K t + tri (LM.Γ (γ t)) (ξ t) (J t) :=
    ⟨_, fun t => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → Euc m, ∀ t, Q t =
      (-(LM.dquadF (γ t, ξ t) (J t, K t)) + (tri (dGam LM (γ t) (ξ t)) (ξ t) (J t)
        + tri (LM.Γ (γ t)) (-(tri (LM.Γ (γ t)) (ξ t) (ξ t))) (J t)
        + tri (LM.Γ (γ t)) (ξ t) (K t)))
        + tri (LM.Γ (γ t)) (ξ t) (A t) := ⟨_, fun t => rfl⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hAd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt A
      (-(LM.dquadF (γ t, ξ t) (J t, K t)) + (tri (dGam LM (γ t) (ξ t)) (ξ t) (J t)
        + tri (LM.Γ (γ t)) (-(tri (LM.Γ (γ t)) (ξ t) (ξ t))) (J t)
        + tri (LM.Γ (γ t)) (ξ t) (K t))) t := by
    intro t ht
    have hfun : A = fun s => K s + tri (LM.Γ (γ s)) (ξ s) (J s) := funext hA
    rw [hfun]
    exact jacobi_A_deriv LM (hy t ht) (hγ t ht) (hξd t ht) (hJ t ht) (hK t ht)
  have hQn : ∀ t ∈ Icc (0 : ℝ) 1, ‖Q t‖ ≤ (2 * G' + 2 * G ^ 2) * ‖ξ t‖ ^ 2 * ‖J t‖ := by
    intro t ht
    rw [hQ t, hA t]
    exact jacobi_Q_bound LM (hy t ht) hG0 (hG t ht) (hG' t ht)
  have hAn : ∀ t ∈ Icc (0 : ℝ) 1, ‖A t‖ ≤ ‖K t‖ + G * ‖ξ t‖ * ‖J t‖ := by
    intro t ht
    rw [hA t]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hG t ht _ _))
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ X Y : Euc m,
      |LM.inner (γ t) X Y| ≤ Mg ^ 2 * ‖X‖ * ‖Y‖ := by
    intro t ht X Y
    have h1 := LM.inner_le_gnorm_mul (hy t ht) X Y
    have h2 := hMg t ht X
    have h3 := hMg t ht Y
    have hMg0 : 0 ≤ Mg * ‖X‖ := (LM.gnorm_nonneg _ _).trans h2
    calc |LM.inner (γ t) X Y| ≤ LM.gnorm (γ t) X * LM.gnorm (γ t) Y := h1
      _ ≤ (Mg * ‖X‖) * (Mg * ‖Y‖) := mul_le_mul h2 h3 (LM.gnorm_nonneg _ _) hMg0
      _ = Mg ^ 2 * ‖X‖ * ‖Y‖ := by ring
  have hQA : ∀ t ∈ Icc (0 : ℝ) 1, Mg ^ 2 * ‖Q t‖ * ‖A t‖ ≤ E := by
    intro t ht
    have hq0 : 0 ≤ (2 * G' + 2 * G ^ 2) * ‖ξ t‖ ^ 2 * ‖J t‖ := (norm_nonneg _).trans (hQn t ht)
    calc Mg ^ 2 * ‖Q t‖ * ‖A t‖
        ≤ Mg ^ 2 * ((2 * G' + 2 * G ^ 2) * ‖ξ t‖ ^ 2 * ‖J t‖)
            * (‖K t‖ + G * ‖ξ t‖ * ‖J t‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hQn t ht) (sq_nonneg Mg)) (hAn t ht)
            (norm_nonneg _) (mul_nonneg (sq_nonneg Mg) hq0)
      _ ≤ E := (hE t ht).1
  have hJQ : ∀ t ∈ Icc (0 : ℝ) 1, Mg ^ 2 * ‖J t‖ * ‖Q t‖ ≤ E := by
    intro t ht
    exact (mul_le_mul_of_nonneg_left (hQn t ht)
      (mul_nonneg (sq_nonneg Mg) (norm_nonneg _))).trans (hE t ht).2
  have hφd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => LM.inner (γ s) (A s) (A s))
      (LM.inner (γ t) (Q t) (A t) + LM.inner (γ t) (A t) (Q t)) t := by
    intro t ht
    have h := LM.hasDerivAt_inner (hy t ht) (hγ t ht) (hAd t ht) (hAd t ht)
    rw [hQ t]
    exact h
  have hφb : ∀ t ∈ Icc (0 : ℝ) 1,
      |LM.inner (γ t) (Q t) (A t) + LM.inner (γ t) (A t) (Q t)| ≤ 2 * E := by
    intro t ht
    have ha := (hin t ht (Q t) (A t)).trans (hQA t ht)
    have hb : |LM.inner (γ t) (A t) (Q t)| ≤ E := by
      refine (hin t ht (A t) (Q t)).trans ?_
      calc Mg ^ 2 * ‖A t‖ * ‖Q t‖ = Mg ^ 2 * ‖Q t‖ * ‖A t‖ := by ring
        _ ≤ E := hQA t ht
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1, (abs_le.mp hb).1],
      by linarith [(abs_le.mp ha).2, (abs_le.mp hb).2]⟩
  have hφ := mvt01 hφd hφb
  have hχd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun s => LM.inner (γ s) (J s) (A s) - LM.inner (γ 0) (A 0) (A 0) * s)
      (LM.inner (γ t) (A t) (A t) + LM.inner (γ t) (J t) (Q t)
        - LM.inner (γ 0) (A 0) (A 0)) t := by
    intro t ht
    have h := LM.hasDerivAt_inner (hy t ht) (hγ t ht) (hJ t ht) (hAd t ht)
    have e1 : K t + LM.ΓVec (γ t) (ξ t) (J t) = A t := (hA t).symm
    rw [e1] at h
    have h2 := h.sub ((hasDerivAt_id t).const_mul (LM.inner (γ 0) (A 0) (A 0)))
    rw [mul_one] at h2
    rw [hQ t]
    exact h2
  have hχb : ∀ t ∈ Icc (0 : ℝ) 1, |LM.inner (γ t) (A t) (A t) + LM.inner (γ t) (J t) (Q t)
        - LM.inner (γ 0) (A 0) (A 0)| ≤ 3 * E := by
    intro t ht
    have h1 : |LM.inner (γ t) (A t) (A t) - LM.inner (γ 0) (A 0) (A 0)| ≤ 2 * E := hφ t ht
    have h2 := (hin t ht (J t) (Q t)).trans (hJQ t ht)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1, (abs_le.mp h2).1],
      by linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]⟩
  have hχ := mvt01 hχd hχb
  have hχ' : ∀ t ∈ Icc (0 : ℝ) 1,
      |LM.inner (γ t) (J t) (A t) - LM.inner (γ 0) (A 0) (A 0) * t
        - LM.inner (γ 0) (J 0) (A 0)| ≤ 3 * E := by
    intro t ht
    have h := hχ t ht
    simp only [mul_zero, sub_zero] at h
    exact h
  have hψd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt
      (fun s => LM.inner (γ s) (J s) (J s) - LM.inner (γ 0) (A 0) (A 0) * (s * s)
        - 2 * LM.inner (γ 0) (J 0) (A 0) * s)
      (LM.inner (γ t) (A t) (J t) + LM.inner (γ t) (J t) (A t)
        - LM.inner (γ 0) (A 0) (A 0) * (1 * t + t * 1)
        - 2 * LM.inner (γ 0) (J 0) (A 0) * 1) t := by
    intro t ht
    have h := LM.hasDerivAt_inner (hy t ht) (hγ t ht) (hJ t ht) (hJ t ht)
    have e1 : K t + LM.ΓVec (γ t) (ξ t) (J t) = A t := (hA t).symm
    rw [e1] at h
    exact (h.sub (((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul
      (LM.inner (γ 0) (A 0) (A 0)))).sub
        ((hasDerivAt_id t).const_mul (2 * LM.inner (γ 0) (J 0) (A 0)))
  have hψb : ∀ t ∈ Icc (0 : ℝ) 1, |LM.inner (γ t) (A t) (J t) + LM.inner (γ t) (J t) (A t)
        - LM.inner (γ 0) (A 0) (A 0) * (1 * t + t * 1)
        - 2 * LM.inner (γ 0) (J 0) (A 0) * 1| ≤ 6 * E := by
    intro t ht
    have h1 := hχ' t ht
    have e : LM.inner (γ 0) (A 0) (A 0) * (1 * t + t * 1)
        = 2 * (LM.inner (γ 0) (A 0) (A 0) * t) := by ring
    rw [LM.inner_symm (hy t ht) (A t) (J t), e]
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
  have hψ := mvt01 hψd hψb 1 h11
  simp only [mul_zero, sub_zero, mul_one] at hψ
  rw [← hA 0]
  have e : LM.inner (γ 1) (J 1) (J 1) - (LM.inner (γ 0) (J 0) (J 0)
        + 2 * LM.inner (γ 0) (J 0) (A 0) + LM.inner (γ 0) (A 0) (A 0))
      = LM.inner (γ 1) (J 1) (J 1) - LM.inner (γ 0) (A 0) (A 0)
        - 2 * LM.inner (γ 0) (J 0) (A 0) - LM.inner (γ 0) (J 0) (J 0) := by ring
  rw [e]
  exact hψ

-- Boundary value form: a Jacobi field vanishing at time 1 has A(0) = -J(0) up to O(|ξ|^2).
lemma jacobi_bvp {m : ℕ} (LM : LocalMetric m) {G G' q : ℝ} {γ ξ J K : ℝ → Euc m}
    (hG0 : 0 ≤ G) (hq0 : 0 ≤ q)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball LM.a₀ LM.r₁)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : Euc m, ‖tri (LM.Γ (γ t)) u v‖ ≤ G * ‖u‖ * ‖v‖)
    (hG' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a u v : Euc m,
      ‖tri (dGam LM (γ t) a) u v‖ ≤ G' * ‖a‖ * ‖u‖ * ‖v‖)
    (hξ : ∀ t ∈ Icc (0 : ℝ) 1, ‖ξ t‖ ≤ 1)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (ξ t) t)
    (hξd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ξ (-(LM.ΓVec (γ t) (ξ t) (ξ t))) t)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt J (K t) t)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt K (-(LM.dquadF (γ t, ξ t) (J t, K t))) t)
    (hJ1 : J 1 = 0)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1, (2 * G' + 2 * G ^ 2) * ‖ξ t‖ ^ 2 * ‖J t‖ ≤ q) :
    ‖J 0 + (K 0 + tri (LM.Γ (γ 0)) (ξ 0) (J 0))‖ ≤ q * Real.exp (G + 1) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ → Euc m, ∀ t, A t = K t + tri (LM.Γ (γ t)) (ξ t) (J t) :=
    ⟨_, fun t => rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ → Euc m, ∀ t, A' t =
      -(LM.dquadF (γ t, ξ t) (J t, K t)) + (tri (dGam LM (γ t) (ξ t)) (ξ t) (J t)
        + tri (LM.Γ (γ t)) (-(tri (LM.Γ (γ t)) (ξ t) (ξ t))) (J t)
        + tri (LM.Γ (γ t)) (ξ t) (K t)) := ⟨_, fun t => rfl⟩
  have hAd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt A (A' t) t := by
    intro t ht
    have hfun : A = fun s => K s + tri (LM.Γ (γ s)) (ξ s) (J s) := funext hA
    rw [hfun, hA' t]
    exact jacobi_A_deriv LM (hy t ht) (hγ t ht) (hξd t ht) (hJ t ht) (hK t ht)
  have hQn : ∀ t ∈ Icc (0 : ℝ) 1, ‖A' t + tri (LM.Γ (γ t)) (ξ t) (A t)‖ ≤ q := by
    intro t ht
    rw [hA' t, hA t]
    exact (jacobi_Q_bound LM (hy t ht) hG0 (hG t ht) (hG' t ht)).trans (hq t ht)
  obtain ⟨X, hX⟩ : ∃ X : ℝ → Euc m, ∀ t, X t = J t + (1 - t) • A t := ⟨_, fun t => rfl⟩
  have hXd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt X
      (K t + ((1 - t) • A' t + (-1 : ℝ) • A t)) t := by
    intro t ht
    have hc : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hfun : X = fun s => J s + (1 - s) • A s := funext hX
    rw [hfun]
    exact (hJ t ht).add (hc.smul (hAd t ht))
  have hXn : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖K t + ((1 - t) • A' t + (-1 : ℝ) • A t)‖ ≤ q + G * ‖X t‖ := by
    intro t ht
    obtain ⟨TA, hTA⟩ : ∃ TA : Euc m, TA = tri (LM.Γ (γ t)) (ξ t) (A t) := ⟨_, rfl⟩
    obtain ⟨TJ, hTJ⟩ : ∃ TJ : Euc m, TJ = tri (LM.Γ (γ t)) (ξ t) (J t) := ⟨_, rfl⟩
    have e1 : tri (LM.Γ (γ t)) (ξ t) (X t) = TJ + (1 - t) • TA := by
      rw [hX t, tri_add_right, tri_smul_right, hTA, hTJ]
    have e2 : A t = K t + TJ := by rw [hTJ]; exact hA t
    have e3 : K t + ((1 - t) • A' t + (-1 : ℝ) • A t)
        = (1 - t) • (A' t + TA) - tri (LM.Γ (γ t)) (ξ t) (X t) := by
      have e4 : (1 - t) • (A' t + TA) = (1 - t) • A' t + (1 - t) • TA := smul_add _ _ _
      have e5 : (-1 : ℝ) • (K t + TJ) = -K t - TJ := by rw [neg_one_smul]; abel
      rw [e1, e2, e4, e5]
      abel
    rw [e3]
    have h1 : ‖(1 - t) • (A' t + TA)‖ ≤ q := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
      have h2 := hQn t ht
      rw [← hTA] at h2
      have h3 : 1 - t ≤ 1 := by linarith [ht.1]
      calc (1 - t) * ‖A' t + TA‖ ≤ 1 * q :=
            mul_le_mul h3 h2 (norm_nonneg _) zero_le_one
        _ = q := one_mul q
    have h4 : ‖tri (LM.Γ (γ t)) (ξ t) (X t)‖ ≤ G * ‖X t‖ := by
      refine (hG t ht _ _).trans ?_
      calc G * ‖ξ t‖ * ‖X t‖ ≤ G * 1 * ‖X t‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hξ t ht) hG0) (norm_nonneg _)
        _ = G * ‖X t‖ := by rw [mul_one]
    exact (norm_sub_le _ _).trans (add_le_add h1 h4)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → Euc m, ∀ t, Y t = X (1 - t) := ⟨_, fun t => rfl⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hYd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Y
      ((-1 : ℝ) • (K (1 - t) + ((1 - (1 - t)) • A' (1 - t) + (-1 : ℝ) • A (1 - t)))) t := by
    intro t ht
    have hc : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hfun : Y = X ∘ fun s : ℝ => 1 - s := funext hY
    rw [hfun]
    exact (hXd (1 - t) (hmem t ht)).scomp t hc
  have hcontY : ContinuousOn Y (Icc (0 : ℝ) 1) := fun t ht =>
    (hYd t ht).continuousAt.continuousWithinAt
  have hY0 : ‖Y 0‖ ≤ 0 := by
    rw [hY 0, sub_zero, hX 1, hJ1, sub_self, zero_smul, add_zero, norm_zero]
  have hboundY : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖(-1 : ℝ) • (K (1 - t) + ((1 - (1 - t)) • A' (1 - t) + (-1 : ℝ) • A (1 - t)))‖
        ≤ (G + 1) * ‖Y t‖ + q := by
    intro t ht
    have h := hXn (1 - t) (hmem t (Ico_subset_Icc_self ht))
    rw [neg_one_smul, norm_neg, hY t]
    have hn0 : 0 ≤ ‖X (1 - t)‖ := norm_nonneg _
    linarith
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le hcontY
    (fun t ht => (hYd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) hY0 hboundY 1
    (right_mem_Icc.mpr zero_le_one)
  have hK1 : G + 1 ≠ 0 := by linarith
  rw [gronwallBound_of_K_ne_0 hK1] at hg
  simp only [sub_zero, mul_one, zero_mul, zero_add] at hg
  have hY1 : Y 1 = J 0 + (K 0 + tri (LM.Γ (γ 0)) (ξ 0) (J 0)) := by
    rw [hY 1, sub_self, hX 0, sub_zero, one_smul, hA 0]
  rw [← hY1]
  refine hg.trans ?_
  have he1 : G + 1 + 1 ≤ Real.exp (G + 1) := Real.add_one_le_exp (G + 1)
  have hdiv : q / (G + 1) ≤ q := div_le_self hq0 (by linarith)
  exact mul_le_mul hdiv (by linarith) (by linarith) hq0

-- ===== Chart lemmas for the translation leaf =====

lemma NChart.exp_zero (N : NChart n x₀) {p : Euc n} (hp : p ∈ ball N.LM.a₀ N.r_n) :
    N.LM.exp p 0 = p := by
  have hp_g : p ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hp
  obtain ⟨htgt, hU, _, hsrc, _⟩ := N.hrg p hp_g 0 (mem_ball_self N.hr_g)
  have h := N.LM.geod_homog htgt hU (s := 0) ⟨le_rfl, zero_le_one⟩ (hsrc 0 ⟨le_rfl, zero_le_one⟩)
  rw [zero_smul, N.LM.γExt_zero] at h
  exact h

lemma NChart.log_self (N : NChart n x₀) {p : Euc n} (hp : p ∈ ball N.LM.a₀ N.r_n) :
    N.LM.log p p = 0 := by
  have h0 : N.LM.gnorm p 0 < N.ρ_0 := by rw [N.LM.gnorm_zero]; exact N.hρ_0
  have h := (N.hball_exp p hp 0 h0).2.2.2.1
  rw [N.exp_zero hp] at h
  exact h

-- Rescaling a vector moves the endpoint of the geodesic by the change of length.
lemma NChart.dist_exp_smul_le (N : NChart n x₀) {p w : Euc n} (hp : p ∈ ball N.LM.a₀ N.r_n)
    (hw : N.LM.gnorm p w < N.ρ_0) {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1) :
    dist ((chartAt (Euc n) x₀).symm (N.LM.exp p (α • w)))
        ((chartAt (Euc n) x₀).symm (N.LM.exp p (β • w))) ≤ |α - β| * N.LM.gnorm p w := by
  obtain ⟨hw_re, _, _, _, _, _⟩ := N.hball_exp p hp w hw
  have hp_g : p ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hp
  have hw_g : w ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) hw_re
  obtain ⟨htgt, hU, _, hsrc, _⟩ := N.hrg p hp_g w hw_g
  rw [N.LM.geod_homog htgt hU hα (hsrc α hα), N.LM.geod_homog htgt hU hβ (hsrc β hβ)]
  rcases le_total α β with h | h
  · have h1 := N.dist_arc_le hp hw hα.1 h hβ.2
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1
  · have h1 := N.dist_arc_le hp hw hβ.1 h hα.2
    rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact h1

-- Homogeneity of the velocity of a geodesic.
lemma NChart.xi_homog (N : NChart n x₀) {p v : Euc n} (hp : p ∈ ball N.LM.a₀ N.r_g)
    (hv : v ∈ ball (0 : Euc n) N.r_g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    N.LM.ξExt p (s • v) 1 = s • N.LM.ξExt p v s := by
  have hsv : s • v ∈ ball (0 : Euc n) N.r_g := by
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hv
  obtain ⟨htgt, hU, _, hsrc, _⟩ := N.hrg p hp v hv
  obtain ⟨htgt', hU', _, hsrc', _⟩ := N.hrg p hp (s • v) hsv
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, N.LM.γExt p (s • v) t = N.LM.γExt p v (t * s) := by
    intro t ht
    have hts : t * s ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg ht.1 hs.1, mul_le_one₀ ht.2 hs.1 hs.2⟩
    rw [← N.LM.geod_homog htgt' hU' ht (hsrc' t ht), smul_smul,
      N.LM.geod_homog htgt hU hts (hsrc (t * s) hts)]
  have h1 : HasDerivWithinAt (N.LM.γExt p (s • v)) (N.LM.ξExt p (s • v) 1) (Icc 0 1) 1 :=
    (N.LM.γExt_hasDerivAt htgt' h11).hasDerivWithinAt
  have h2 : HasDerivAt (fun t : ℝ => N.LM.γExt p v (t * s)) (s • N.LM.ξExt p v s) 1 :=
    (N.LM.γExt_hasDerivAt htgt hs).scomp_of_eq 1 (hasDerivAt_mul_const s) (one_mul s).symm
  have h3 : HasDerivWithinAt (N.LM.γExt p (s • v)) (s • N.LM.ξExt p v s) (Icc 0 1) 1 :=
    h2.hasDerivWithinAt.congr (fun t ht => heq t ht) (heq 1 h11)
  exact (uniqueDiffOn_Icc_zero_one 1 h11).eq_deriv _ h1 h3

-- At the midpoint of a geodesic the two logarithms are opposite.
lemma NChart.log_mid_neg_chart (N : NChart n x₀) {pa pb pm : Euc n}
    (hpa : pa ∈ ball N.LM.a₀ N.r_n) (hpb : pb ∈ ball N.LM.a₀ N.r_n)
    (hpm : pm ∈ ball N.LM.a₀ N.r_n)
    (hm1 : pm = N.LM.exp pa ((1 / 2 : ℝ) • N.LM.log pa pb))
    (hm2 : pm = N.LM.exp pb ((1 / 2 : ℝ) • N.LM.log pb pa)) :
    N.LM.log pm pb = -N.LM.log pm pa := by
  have hρ := N.hρ_0
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨_, hW_re, hW_lt, hexpW, hrevW, _⟩ := N.hball_log pa hpa pb hpb
  obtain ⟨_, hV_re, hV_lt, hexpV, hrevV, _⟩ := N.hball_log pb hpb pa hpa
  have hpa_g : pa ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hpa
  have hpb_g : pb ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hpb
  have hW_g : N.LM.log pa pb ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) hW_re
  have hV_g : N.LM.log pb pa ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) hV_re
  have hWh : N.LM.gnorm pa ((1 / 2 : ℝ) • N.LM.log pa pb) < N.ρ_0 := by
    rw [gnorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [N.LM.gnorm_nonneg pa (N.LM.log pa pb)]
  have hVh : N.LM.gnorm pb ((1 / 2 : ℝ) • N.LM.log pb pa) < N.ρ_0 := by
    rw [gnorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [N.LM.gnorm_nonneg pb (N.LM.log pb pa)]
  have hlogam : N.LM.log pa pm = (1 / 2 : ℝ) • N.LM.log pa pb := by
    rw [hm1]; exact (N.hball_exp pa hpa _ hWh).2.2.2.1
  have hlogbm : N.LM.log pb pm = (1 / 2 : ℝ) • N.LM.log pb pa := by
    rw [hm2]; exact (N.hball_exp pb hpb _ hVh).2.2.2.1
  have hra := (N.hball_log pm hpm pa hpa).2.2.2.2.1
  have hrb := (N.hball_log pm hpm pb hpb).2.2.2.2.1
  rw [hlogam, N.xi_homog hpa_g hW_g hhalf] at hra
  rw [hlogbm, N.xi_homog hpb_g hV_g hhalf] at hrb
  obtain ⟨htgt, hU, _, _, hrev⟩ := N.hrg pa hpa_g _ hW_g
  obtain ⟨htgt', _, _, _, _⟩ := N.hrg pb hpb_g _ hV_g
  have hgeod : N.LM.geod (N.LM.exp pa (N.LM.log pa pb)) (-(N.LM.ξExt pa (N.LM.log pa pb) 1))
      = LocalMetric.revPath (N.LM.geod pa (N.LM.log pa pb)) :=
    (N.LM.geod_reverse htgt hU hrev).1
  rw [hexpW, hrevV, neg_neg] at hgeod
  have h2 := congrArg (fun z : PathPair n => (z ⟨1 / 2, hhalf⟩).2) hgeod
  have h3 : (N.LM.geod pb (N.LM.log pb pa) ⟨1 / 2, hhalf⟩).2
      = -(N.LM.geod pa (N.LM.log pa pb)
          ⟨1 - 1 / 2, ⟨sub_nonneg.mpr hhalf.2, sub_le_self 1 hhalf.1⟩⟩).2 := h2
  rw [(N.LM.geod_eq_ext htgt' _).2, (N.LM.geod_eq_ext htgt _).2] at h3
  have h4 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  simp only [h4] at h3
  have e1 : N.LM.log pm pa = -((1 / 2 : ℝ) • N.LM.ξExt pa (N.LM.log pa pb) (1 / 2)) := by
    rw [hra, neg_neg]
  have e2 : N.LM.log pm pb = -((1 / 2 : ℝ) • N.LM.ξExt pb (N.LM.log pb pa) (1 / 2)) := by
    rw [hrb, neg_neg]
  rw [e1, e2, h3, smul_neg]

lemma mid_unique {M : Type*} [MetricSpace M] (h : HasNPCMidpoints M) {a b u m : M}
    (hu1 : dist a u = dist a b / 2) (hu2 : dist u b = dist a b / 2)
    (hm1 : dist a m = dist a b / 2) (hm2 : dist m b = dist a b / 2) : u = m := by
  have hk := npc_of_mid h a b u hu1 hu2 m
  rw [dist_comm m a, hm1, hm2] at hk
  have e : ((dist a b / 2) ^ 2 + (dist a b / 2) ^ 2) / 2 - dist a b ^ 2 / 4 = 0 := by ring
  rw [e] at hk
  exact (dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp (le_antisymm hk (sq_nonneg _)))).symm

lemma NChart.log_mid_neg (N : NChart n x₀) (hn : 0 < n) (hnpc : HasNPCMidpoints X) {δ : ℝ}
    (hδ : ∀ x : X, dist x x₀ < δ →
      x ∈ (chartAt (Euc n) x₀).source ∧ chartAt (Euc n) x₀ x ∈ ball N.LM.a₀ N.r_n)
    (x y mm : X) (hx : dist x x₀ < δ / 5) (hy : dist y x₀ < δ / 5)
    (h1 : dist x mm = dist x y / 2) (h2 : dist mm y = dist x y / 2) :
    N.LM.log (chartAt (Euc n) x₀ mm) (chartAt (Euc n) x₀ x)
      = -N.LM.log (chartAt (Euc n) x₀ mm) (chartAt (Euc n) x₀ y) := by
  have hδpos : 0 < δ := by linarith [dist_nonneg (x := x) (y := x₀)]
  obtain ⟨m₁, a1, a2, a3, _⟩ := N.mid hn hδ x y hx hy
  have e1 : mm = m₁ := mid_unique hnpc h1 h2 a1 a2
  obtain ⟨m₂, b1, b2, b3, _⟩ := N.mid hn hδ y x hy hx
  have h1' : dist y mm = dist y x / 2 := by rw [dist_comm y mm, dist_comm y x]; exact h2
  have h2' : dist mm x = dist y x / 2 := by rw [dist_comm mm x, dist_comm y x]; exact h1
  have e2 : mm = m₂ := mid_unique hnpc h1' h2' b1 b2
  rw [← e1] at a3
  rw [← e2] at b3
  have hmm : dist mm x₀ < δ := by
    have t1 := dist_triangle mm x x₀
    have t2 := dist_triangle x x₀ y
    rw [dist_comm mm x, h1] at t1
    rw [dist_comm x₀ y] at t2
    linarith
  have h := N.log_mid_neg_chart (hδ x (by linarith)).2 (hδ y (by linarith)).2 (hδ mm hmm).2 a3 b3
  rw [h, neg_neg]

-- A Jacobi field with J(0) = a, K(0) = w' that vanishes at time 1 has w' + Γ(a, w) = -a up
-- to O(|w|^2 |a|).
lemma NChart.bvp_core (N : NChart n x₀) :
    ∃ C₃ ρ₃ : ℝ, 0 < C₃ ∧ 0 < ρ₃ ∧ ρ₃ < N.ρ_0 ∧
      ∀ (p w a w' : Euc n) (L : PathPair n ≃L[ℝ] PathPair n), p ∈ ball N.LM.a₀ N.r_n →
        N.LM.gnorm p w ≤ ρ₃ →
        (L : PathPair n →L[ℝ] PathPair n) = N.LM.dpsi (N.LM.geod p w) →
        (L.symm (constPairL (a, w')) ⟨1, right_mem_Icc.mpr zero_le_one⟩).1 = 0 →
        ‖w' + tri (N.LM.Γ p) a w + a‖ ≤ C₃ * N.LM.gnorm p w ^ 2 * ‖a‖ := by
  obtain ⟨G, G', hG0, hG'0, hGb, hG'b⟩ := exists_Gam_bounds N.LM N.hr_m.le N.hrm_lt
  have hm := N.hm_g
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp (1 + G' + 2 * G) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; exact Real.exp_pos _
  have hP0 : 0 ≤ 2 * G' + 2 * G ^ 2 := by nlinarith [sq_nonneg G]
  obtain ⟨ca, hca⟩ : ∃ ca : ℝ, ca = (2 * G' + 2 * G ^ 2) * B * Real.exp (G + 1) := ⟨_, rfl⟩
  have hca0 : 0 ≤ ca := by
    rw [hca]; exact mul_nonneg (mul_nonneg hP0 hB0.le) (Real.exp_pos _).le
  have hm2 : 0 < N.m_g ^ 2 := pow_pos hm 2
  have h1ca : 0 < 1 + 2 * ca := by linarith
  have hC3 : 0 ≤ ca * (2 * G + 4) / N.m_g ^ 2 :=
    div_nonneg (mul_nonneg hca0 (by linarith)) hm2.le
  refine ⟨ca * (2 * G + 4) / N.m_g ^ 2 + 1, min (N.ρ_0 / 2) (N.m_g / (1 + 2 * ca)),
    by linarith, lt_min (half_pos N.hρ_0) (div_pos hm h1ca),
    (min_le_left _ _).trans_lt (half_lt_self N.hρ_0), ?_⟩
  intro p w a w' L hp hw hL hJ1z
  have hσ0 : 0 ≤ N.LM.gnorm p w := N.LM.gnorm_nonneg _ _
  have hw_lt : N.LM.gnorm p w < N.ρ_0 :=
    (hw.trans (min_le_left _ _)).trans_lt (half_lt_self N.hρ_0)
  have hw_m' : N.LM.gnorm p w ≤ N.m_g / (1 + 2 * ca) := hw.trans (min_le_right _ _)
  have hw_m : N.LM.gnorm p w ≤ N.m_g := hw_m'.trans (div_le_self hm.le (by linarith))
  obtain ⟨hw_re, _, _, _, _, hγ_rm⟩ := N.hball_exp p hp w hw_lt
  have hp_g : p ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hp
  have hw_g : w ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) hw_re
  obtain ⟨htgt, hU, _, _, _⟩ := N.hrg p hp_g w hw_g
  obtain ⟨J, K, hJ0, hK0, hJ, hK, hJ1⟩ := jacobi_paths' N.LM htgt hU hL a w'
  have hJ1' : J 1 = 0 := hJ1.trans hJ1z
  have hp1 : p ∈ ball N.LM.a₀ N.LM.r₁ := N.ball_rn_sub hp
  have hpcb : p ∈ closedBall N.LM.a₀ N.r_m :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (N.hrn_re.trans N.hre_rm) hp)
  have hy : ∀ t ∈ Icc (0 : ℝ) 1, N.LM.γExt p w t ∈ ball N.LM.a₀ N.LM.r₁ := fun t ht =>
    Metric.ball_subset_ball N.hrm_lt.le (hγ_rm t ht)
  have hcb : ∀ t ∈ Icc (0 : ℝ) 1, N.LM.γExt p w t ∈ closedBall N.LM.a₀ N.r_m := fun t ht =>
    Metric.ball_subset_closedBall (hγ_rm t ht)
  have hGt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u z : Euc n,
      ‖tri (N.LM.Γ (N.LM.γExt p w t)) u z‖ ≤ G * ‖u‖ * ‖z‖ :=
    fun t ht u z => hGb _ (hcb t ht) u z
  have hG't : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b u z : Euc n,
      ‖tri (dGam N.LM (N.LM.γExt p w t) b) u z‖ ≤ G' * ‖b‖ * ‖u‖ * ‖z‖ :=
    fun t ht b u z => hG'b _ (hcb t ht) b u z
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = N.LM.gnorm p w / N.m_g := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg hσ0 hm.le
  have hs1 : s ≤ 1 := by rw [hs]; exact (div_le_one hm).mpr hw_m
  have hξn : ∀ t ∈ Icc (0 : ℝ) 1, ‖N.LM.ξExt p w t‖ ≤ s := by
    intro t ht
    have h1 := (N.hmbd _ (hcb t ht) (N.LM.ξExt p w t)).1
    have h2 : N.LM.gnorm (N.LM.γExt p w t) (N.LM.ξExt p w t) = N.LM.gnorm p w := by
      simp only [LocalMetric.gnorm, N.LM.geod_const_speed htgt hU ht]
    rw [h2, mul_comm] at h1
    rw [hs, le_div_iff₀ hm]
    exact h1
  have hξ1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖N.LM.ξExt p w t‖ ≤ 1 := fun t ht =>
    (hξn t ht).trans hs1
  have hcr := jacobi_crude' N.LM hG0 hG'0 hy hGt hG't hξ1 hJ hK
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = ‖a‖ + ‖w'‖ := ⟨_, rfl⟩
  rw [hJ0, hK0, ← hB, ← hΛ] at hcr
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hq : ∀ t ∈ Icc (0 : ℝ) 1,
      (2 * G' + 2 * G ^ 2) * ‖N.LM.ξExt p w t‖ ^ 2 * ‖J t‖
        ≤ (2 * G' + 2 * G ^ 2) * s ^ 2 * (B * Λ) := fun t ht =>
    mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hξn t ht) 2) hP0) (hcr t ht).1 (norm_nonneg _)
      (mul_nonneg hP0 (sq_nonneg _))
  have hq0 : 0 ≤ (2 * G' + 2 * G ^ 2) * s ^ 2 * (B * Λ) :=
    mul_nonneg (mul_nonneg hP0 (sq_nonneg _)) (mul_nonneg hB0.le hΛ0)
  have hb := jacobi_bvp N.LM hG0 hq0 hy hGt hG't hξ1
    (fun t ht => N.LM.γExt_hasDerivAt htgt ht) (fun t ht => N.LM.ξExt_hasDerivAt htgt hU ht)
    hJ hK hJ1' hq
  rw [N.LM.γExt_zero, N.LM.ξExt_zero, hJ0, hK0] at hb
  have hsym : tri (N.LM.Γ p) w a = tri (N.LM.Γ p) a w := N.LM.ΓVec_symm hp1 w a
  have hθ : (2 * G' + 2 * G ^ 2) * s ^ 2 * (B * Λ) * Real.exp (G + 1) = ca * s ^ 2 * Λ := by
    rw [hca]; ring
  rw [hθ, hsym] at hb
  have hvec : w' + tri (N.LM.Γ p) a w + a = a + (w' + tri (N.LM.Γ p) a w) := by abel
  rw [hvec]
  have hwn : ‖w‖ ≤ 1 := by
    have h1 := (N.hmbd p hpcb w).1
    have h2 : N.m_g * ‖w‖ ≤ N.m_g * 1 := by linarith
    exact le_of_mul_le_mul_left h2 hm
  have hT : ‖tri (N.LM.Γ p) a w‖ ≤ G * ‖a‖ := by
    refine (hGb p hpcb a w).trans ?_
    calc G * ‖a‖ * ‖w‖ ≤ G * ‖a‖ * 1 :=
          mul_le_mul_of_nonneg_left hwn (mul_nonneg hG0 (norm_nonneg _))
      _ = G * ‖a‖ := mul_one _
  have hw'n : ‖w'‖ ≤ ‖a + (w' + tri (N.LM.Γ p) a w)‖ + G * ‖a‖ + ‖a‖ := by
    have e : w' = (a + (w' + tri (N.LM.Γ p) a w)) - tri (N.LM.Γ p) a w - a := by abel
    have h1 := norm_sub_le ((a + (w' + tri (N.LM.Γ p) a w)) - tri (N.LM.Γ p) a w) a
    have h2 := norm_sub_le (a + (w' + tri (N.LM.Γ p) a w)) (tri (N.LM.Γ p) a w)
    rw [← e] at h1
    linarith
  have hθs : ca * s ^ 2 ≤ 1 / 2 := by
    have h1 : N.LM.gnorm p w * (1 + 2 * ca) ≤ N.m_g := (le_div_iff₀ h1ca).mp hw_m'
    have h2 : s * (1 + 2 * ca) ≤ 1 := by
      rw [hs, div_mul_eq_mul_div, div_le_one hm]
      exact h1
    have h3 : s * (1 + 2 * ca) = s + 2 * (ca * s) := by ring
    have hcs : ca * s ≤ 1 / 2 := by linarith
    calc ca * s ^ 2 = (ca * s) * s := by ring
      _ ≤ (1 / 2) * 1 := mul_le_mul hcs hs1 hs0 (by norm_num)
      _ = 1 / 2 := by norm_num
  have hθ0 : 0 ≤ ca * s ^ 2 := mul_nonneg hca0 (sq_nonneg _)
  have h1 : ca * s ^ 2 * Λ
      ≤ ca * s ^ 2 * ((G + 2) * ‖a‖ + ‖a + (w' + tri (N.LM.Γ p) a w)‖) := by
    refine mul_le_mul_of_nonneg_left ?_ hθ0
    rw [hΛ]
    linarith
  have h2 : ca * s ^ 2 * ‖a + (w' + tri (N.LM.Γ p) a w)‖
      ≤ 1 / 2 * ‖a + (w' + tri (N.LM.Γ p) a w)‖ :=
    mul_le_mul_of_nonneg_right hθs (norm_nonneg _)
  have h3 : ca * s ^ 2 * ((G + 2) * ‖a‖ + ‖a + (w' + tri (N.LM.Γ p) a w)‖)
      = ca * s ^ 2 * (G + 2) * ‖a‖ + ca * s ^ 2 * ‖a + (w' + tri (N.LM.Γ p) a w)‖ := by ring
  have h4 : ‖a + (w' + tri (N.LM.Γ p) a w)‖ ≤ 2 * (ca * s ^ 2 * (G + 2) * ‖a‖) := by
    linarith
  have h5 : 2 * (ca * s ^ 2 * (G + 2) * ‖a‖)
      = ca * (2 * G + 4) / N.m_g ^ 2 * N.LM.gnorm p w ^ 2 * ‖a‖ := by
    rw [hs]; ring
  have h6 : 0 ≤ N.LM.gnorm p w ^ 2 * ‖a‖ := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have h7 : (ca * (2 * G + 4) / N.m_g ^ 2 + 1) * N.LM.gnorm p w ^ 2 * ‖a‖
      = ca * (2 * G + 4) / N.m_g ^ 2 * N.LM.gnorm p w ^ 2 * ‖a‖
        + N.LM.gnorm p w ^ 2 * ‖a‖ := by ring
  rw [h7]
  linarith

-- Derivative of the logarithm in the base point: D_s (log_{σ(s)} q) = -σ' up to O(r^2 |σ'|).
lemma NChart.log_base_deriv (N : NChart n x₀) :
    ∃ C₃ ρ₃ : ℝ, 0 < C₃ ∧ 0 < ρ₃ ∧ ρ₃ < N.ρ_0 ∧
      ∀ (σ : ℝ → Euc n) (σ' : Euc n) (s : ℝ) (q : Euc n), HasDerivAt σ σ' s →
        σ s ∈ ball N.LM.a₀ N.r_n → q ∈ ball N.LM.a₀ N.r_n →
        N.LM.gnorm (σ s) (N.LM.log (σ s) q) ≤ ρ₃ →
        ∃ w' : Euc n, HasDerivAt (fun r => N.LM.log (σ r) q) w' s ∧
          ‖w' + tri (N.LM.Γ (σ s)) σ' (N.LM.log (σ s) q) + σ'‖
            ≤ C₃ * N.LM.gnorm (σ s) (N.LM.log (σ s) q) ^ 2 * ‖σ'‖ := by
  obtain ⟨C₃, ρ₃, hC, hρ, hρlt, hcore⟩ := N.bvp_core
  refine ⟨C₃, ρ₃, hC, hρ, hρlt, ?_⟩
  intro σ σ' s q hσ hσs hq hw
  obtain ⟨_, _, _, _, _, LE, hLE⟩ := N.hball_log (σ s) hσs q hq
  obtain ⟨w', hW⟩ : ∃ w' : Euc n, HasDerivAt (fun r => N.LM.log (σ r) q) w' s :=
    ⟨_, (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasFDerivAt.comp_hasDerivAt s
      (hLE.hasFDerivAt.comp_hasDerivAt s (hσ.prodMk (hasDerivAt_const s q)))⟩
  have hw_lt : N.LM.gnorm (σ s) (N.LM.log (σ s) q) < N.ρ_0 := lt_of_le_of_lt hw hρlt
  obtain ⟨hw_re, _, _, _, _, _⟩ := N.hball_exp (σ s) hσs _ hw_lt
  have hp_g : σ s ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hσs
  have hw_g : N.LM.log (σ s) q ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) hw_re
  obtain ⟨_, _, ⟨L, hL, hLs⟩, _, _⟩ := N.hrg (σ s) hp_g _ hw_g
  have hE := exp_curve_hasDerivAt N.LM (V := fun r => N.LM.log (σ r) q) hLs hσ hW
  have hconst : HasDerivAt (fun r => N.LM.exp (σ r) (N.LM.log (σ r) q)) 0 s := by
    refine (hasDerivAt_const s q).congr_of_eventuallyEq ?_
    filter_upwards [hσ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hσs)] with r hr
    exact (N.hball_log _ hr q hq).2.2.2.1
  exact ⟨w', hW, hcore (σ s) _ σ' w' L hσs hw hL (hE.unique hconst)⟩

-- The sharp estimate for the endpoint of exp_{σ(s)}(V(s)) when V is nearly parallel.
lemma NChart.transport_est (N : NChart n x₀) :
    ∃ C₅ ρ₅ : ℝ, 0 < C₅ ∧ 0 < ρ₅ ∧ ρ₅ < N.ρ_0 ∧
      ∀ (σ V : ℝ → Euc n) (σ' V' : Euc n) (s δ : ℝ), HasDerivAt σ σ' s → HasDerivAt V V' s →
        σ s ∈ ball N.LM.a₀ N.r_n → N.LM.gnorm (σ s) (V s) ≤ ρ₅ → 0 ≤ δ → δ ≤ 1 →
        ‖V' + tri (N.LM.Γ (σ s)) σ' (V s)‖ ≤ δ * ‖σ'‖ →
        ∃ β' : Euc n, HasDerivAt (fun r => N.LM.exp (σ r) (V r)) β' s ∧
          N.LM.inner (N.LM.exp (σ s) (V s)) β' β'
            ≤ (1 + C₅ * (δ + N.LM.gnorm (σ s) (V s) ^ 2)) * N.LM.inner (σ s) σ' σ' := by
  obtain ⟨G, G', hG0, hG'0, hGb, hG'b⟩ := exists_Gam_bounds N.LM N.hr_m.le N.hrm_lt
  have hm := N.hm_g
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp (1 + G' + 2 * G) := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; exact Real.exp_pos _
  have hP0 : 0 ≤ 2 * G' + 2 * G ^ 2 := by nlinarith [sq_nonneg G]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = N.M_g ^ 2 * (2 * G' + 2 * G ^ 2) * (1 + G) * B ^ 2 :=
    ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hP0) (by linarith)) (sq_nonneg _)
  have hm2 : 0 < N.m_g ^ 2 := pow_pos hm 2
  have hm4 : 0 < N.m_g ^ 4 := pow_pos hm 4
  have hc1 : 0 ≤ 3 * N.M_g ^ 2 / N.m_g ^ 2 := div_nonneg (by positivity) hm2.le
  have hc2 : 0 ≤ 6 * D * (2 + G) ^ 2 / N.m_g ^ 4 :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD0) (sq_nonneg _)) hm4.le
  refine ⟨3 * N.M_g ^ 2 / N.m_g ^ 2 + 6 * D * (2 + G) ^ 2 / N.m_g ^ 4 + 1,
    min (N.ρ_0 / 2) N.m_g, by linarith, lt_min (half_pos N.hρ_0) hm,
    (min_le_left _ _).trans_lt (half_lt_self N.hρ_0), ?_⟩
  intro σ V σ' V' s₁ δ hσ hV hσs hv hδ0 hδ1 hpar
  have hσ0 : 0 ≤ N.LM.gnorm (σ s₁) (V s₁) := N.LM.gnorm_nonneg _ _
  have hv_lt : N.LM.gnorm (σ s₁) (V s₁) < N.ρ_0 :=
    (hv.trans (min_le_left _ _)).trans_lt (half_lt_self N.hρ_0)
  have hv_m : N.LM.gnorm (σ s₁) (V s₁) ≤ N.m_g := hv.trans (min_le_right _ _)
  obtain ⟨hv_re, _, _, _, _, hγ_rm⟩ := N.hball_exp (σ s₁) hσs (V s₁) hv_lt
  have hp_g : σ s₁ ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hσs
  have hv_g : V s₁ ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) hv_re
  obtain ⟨htgt, hU, ⟨L, hL, hLs⟩, _, _⟩ := N.hrg (σ s₁) hp_g (V s₁) hv_g
  have hβ := exp_curve_hasDerivAt N.LM hLs hσ hV
  obtain ⟨J, K, hJ0, hK0, hJ, hK, hJ1⟩ := jacobi_paths' N.LM htgt hU hL σ' V'
  rw [← hJ1] at hβ
  refine ⟨J 1, hβ, ?_⟩
  have hp1 : σ s₁ ∈ ball N.LM.a₀ N.LM.r₁ := N.ball_rn_sub hσs
  have hpcb : σ s₁ ∈ closedBall N.LM.a₀ N.r_m :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (N.hrn_re.trans N.hre_rm) hσs)
  have hy : ∀ t ∈ Icc (0 : ℝ) 1, N.LM.γExt (σ s₁) (V s₁) t ∈ ball N.LM.a₀ N.LM.r₁ :=
    fun t ht => Metric.ball_subset_ball N.hrm_lt.le (hγ_rm t ht)
  have hcb : ∀ t ∈ Icc (0 : ℝ) 1, N.LM.γExt (σ s₁) (V s₁) t ∈ closedBall N.LM.a₀ N.r_m :=
    fun t ht => Metric.ball_subset_closedBall (hγ_rm t ht)
  have hGt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u z : Euc n,
      ‖tri (N.LM.Γ (N.LM.γExt (σ s₁) (V s₁) t)) u z‖ ≤ G * ‖u‖ * ‖z‖ :=
    fun t ht u z => hGb _ (hcb t ht) u z
  have hG't : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b u z : Euc n,
      ‖tri (dGam N.LM (N.LM.γExt (σ s₁) (V s₁) t) b) u z‖ ≤ G' * ‖b‖ * ‖u‖ * ‖z‖ :=
    fun t ht b u z => hG'b _ (hcb t ht) b u z
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = N.LM.gnorm (σ s₁) (V s₁) / N.m_g := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact div_nonneg hσ0 hm.le
  have hs1 : s ≤ 1 := by rw [hs]; exact (div_le_one hm).mpr hv_m
  have hξn : ∀ t ∈ Icc (0 : ℝ) 1, ‖N.LM.ξExt (σ s₁) (V s₁) t‖ ≤ s := by
    intro t ht
    have h1 := (N.hmbd _ (hcb t ht) (N.LM.ξExt (σ s₁) (V s₁) t)).1
    have h2 : N.LM.gnorm (N.LM.γExt (σ s₁) (V s₁) t) (N.LM.ξExt (σ s₁) (V s₁) t)
        = N.LM.gnorm (σ s₁) (V s₁) := by
      simp only [LocalMetric.gnorm, N.LM.geod_const_speed htgt hU ht]
    rw [h2, mul_comm] at h1
    rw [hs, le_div_iff₀ hm]
    exact h1
  have hξ1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖N.LM.ξExt (σ s₁) (V s₁) t‖ ≤ 1 := fun t ht =>
    (hξn t ht).trans hs1
  -- the initial covariant derivative
  have hsym : tri (N.LM.Γ (σ s₁)) (V s₁) σ' = tri (N.LM.Γ (σ s₁)) σ' (V s₁) :=
    N.LM.ΓVec_symm hp1 (V s₁) σ'
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = ‖σ'‖ := ⟨_, rfl⟩
  have hν0 : 0 ≤ ν := by rw [hν]; exact norm_nonneg _
  rw [← hν] at hpar
  have hvn : ‖V s₁‖ ≤ 1 := by
    have h1 := (N.hmbd (σ s₁) hpcb (V s₁)).1
    have h2 : N.m_g * ‖V s₁‖ ≤ N.m_g * 1 := by linarith
    exact le_of_mul_le_mul_left h2 hm
  have hT : ‖tri (N.LM.Γ (σ s₁)) σ' (V s₁)‖ ≤ G * ν := by
    refine (hGb (σ s₁) hpcb σ' (V s₁)).trans ?_
    rw [← hν]
    calc G * ν * ‖V s₁‖ ≤ G * ν * 1 :=
          mul_le_mul_of_nonneg_left hvn (mul_nonneg hG0 hν0)
      _ = G * ν := mul_one _
  have hV'n : ‖V'‖ ≤ (1 + G) * ν := by
    have e : V' = (V' + tri (N.LM.Γ (σ s₁)) σ' (V s₁)) - tri (N.LM.Γ (σ s₁)) σ' (V s₁) := by
      abel
    have h1 := norm_sub_le (V' + tri (N.LM.Γ (σ s₁)) σ' (V s₁)) (tri (N.LM.Γ (σ s₁)) σ' (V s₁))
    rw [← e] at h1
    have h2 : δ * ν ≤ 1 * ν := mul_le_mul_of_nonneg_right hδ1 hν0
    linarith
  have hcr := jacobi_crude' N.LM hG0 hG'0 hy hGt hG't hξ1 hJ hK
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = (2 + G) * ν := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact mul_nonneg (by linarith) hν0
  have hcr' : ∀ t ∈ Icc (0 : ℝ) 1, ‖J t‖ ≤ B * κ ∧ ‖K t‖ ≤ B * κ := by
    intro t ht
    have h := hcr t ht
    rw [hJ0, hK0, ← hB, ← hν] at h
    have hle : B * (ν + ‖V'‖) ≤ B * κ := by
      refine mul_le_mul_of_nonneg_left ?_ hB0.le
      rw [hκ]; linarith
    exact ⟨h.1.trans hle, h.2.trans hle⟩
  have hE : ∀ t ∈ Icc (0 : ℝ) 1,
      N.M_g ^ 2 * ((2 * G' + 2 * G ^ 2) * ‖N.LM.ξExt (σ s₁) (V s₁) t‖ ^ 2 * ‖J t‖)
          * (‖K t‖ + G * ‖N.LM.ξExt (σ s₁) (V s₁) t‖ * ‖J t‖) ≤ D * s ^ 2 * κ ^ 2 ∧
      N.M_g ^ 2 * ‖J t‖ * ((2 * G' + 2 * G ^ 2) * ‖N.LM.ξExt (σ s₁) (V s₁) t‖ ^ 2 * ‖J t‖)
        ≤ D * s ^ 2 * κ ^ 2 := by
    intro t ht
    obtain ⟨hJb, hKb⟩ := hcr' t ht
    have hx0 : 0 ≤ ‖N.LM.ξExt (σ s₁) (V s₁) t‖ := norm_nonneg _
    have hx := hξn t ht
    have hx1 := hξ1 t ht
    have hj0 : 0 ≤ ‖J t‖ := norm_nonneg _
    have hBκ : 0 ≤ B * κ := mul_nonneg hB0.le hκ0
    have hx2 : ‖N.LM.ξExt (σ s₁) (V s₁) t‖ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hx0 hx 2
    have ha : (2 * G' + 2 * G ^ 2) * ‖N.LM.ξExt (σ s₁) (V s₁) t‖ ^ 2 * ‖J t‖
        ≤ (2 * G' + 2 * G ^ 2) * s ^ 2 * (B * κ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx2 hP0) hJb hj0 (mul_nonneg hP0 (sq_nonneg _))
    have ha0 : 0 ≤ (2 * G' + 2 * G ^ 2) * ‖N.LM.ξExt (σ s₁) (V s₁) t‖ ^ 2 * ‖J t‖ :=
      mul_nonneg (mul_nonneg hP0 (sq_nonneg _)) hj0
    have hb : ‖K t‖ + G * ‖N.LM.ξExt (σ s₁) (V s₁) t‖ * ‖J t‖ ≤ (1 + G) * (B * κ) := by
      have h1 : G * ‖N.LM.ξExt (σ s₁) (V s₁) t‖ * ‖J t‖ ≤ G * 1 * (B * κ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx1 hG0) hJb hj0 (by linarith)
      linarith
    have hb0 : 0 ≤ ‖K t‖ + G * ‖N.LM.ξExt (σ s₁) (V s₁) t‖ * ‖J t‖ :=
      add_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hG0 hx0) hj0)
    have hM0 : 0 ≤ N.M_g ^ 2 := sq_nonneg _
    constructor
    · calc N.M_g ^ 2 * ((2 * G' + 2 * G ^ 2) * ‖N.LM.ξExt (σ s₁) (V s₁) t‖ ^ 2 * ‖J t‖)
              * (‖K t‖ + G * ‖N.LM.ξExt (σ s₁) (V s₁) t‖ * ‖J t‖)
          ≤ N.M_g ^ 2 * ((2 * G' + 2 * G ^ 2) * s ^ 2 * (B * κ)) * ((1 + G) * (B * κ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha hM0) hb hb0
              (mul_nonneg hM0 (ha0.trans ha))
        _ = D * s ^ 2 * κ ^ 2 := by rw [hD]; ring
    · have hnn : 0 ≤ N.M_g ^ 2 * (2 * G' + 2 * G ^ 2) * B ^ 2 * s ^ 2 * κ ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hM0 hP0) (sq_nonneg _)) (sq_nonneg _))
          (sq_nonneg _)
      have hsplit : D * s ^ 2 * κ ^ 2
          = N.M_g ^ 2 * (B * κ) * ((2 * G' + 2 * G ^ 2) * s ^ 2 * (B * κ))
            + N.M_g ^ 2 * (2 * G' + 2 * G ^ 2) * B ^ 2 * s ^ 2 * κ ^ 2 * G := by
        rw [hD]; ring
      calc N.M_g ^ 2 * ‖J t‖
              * ((2 * G' + 2 * G ^ 2) * ‖N.LM.ξExt (σ s₁) (V s₁) t‖ ^ 2 * ‖J t‖)
          ≤ N.M_g ^ 2 * (B * κ) * ((2 * G' + 2 * G ^ 2) * s ^ 2 * (B * κ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hJb hM0) ha ha0 (mul_nonneg hM0 hBκ)
        _ ≤ D * s ^ 2 * κ ^ 2 := by
            rw [hsplit]
            linarith [mul_nonneg hnn hG0]
  have hfin := jacobi_scalar' N.LM hG0 hy (fun t ht z => (N.hmbd _ (hcb t ht) z).2) hGt hG't
    (fun t ht => N.LM.γExt_hasDerivAt htgt ht) (fun t ht => N.LM.ξExt_hasDerivAt htgt hU ht)
    hJ hK hE
  rw [N.LM.γExt_zero, N.LM.ξExt_zero, hJ0, hK0, N.LM.γExt_one htgt, hsym] at hfin
  -- estimates at the initial point
  obtain ⟨A0, hA0⟩ : ∃ A0 : Euc n, A0 = V' + tri (N.LM.Γ (σ s₁)) σ' (V s₁) := ⟨_, rfl⟩
  rw [← hA0] at hfin hpar
  have hin : ∀ Xv Yv : Euc n, |N.LM.inner (σ s₁) Xv Yv| ≤ N.M_g ^ 2 * ‖Xv‖ * ‖Yv‖ := by
    intro Xv Yv
    have h1 := N.LM.inner_le_gnorm_mul hp1 Xv Yv
    have h2 := (N.hmbd (σ s₁) hpcb Xv).2
    have h3 := (N.hmbd (σ s₁) hpcb Yv).2
    have hMg0 : 0 ≤ N.M_g * ‖Xv‖ := (N.LM.gnorm_nonneg _ _).trans h2
    calc |N.LM.inner (σ s₁) Xv Yv| ≤ N.LM.gnorm (σ s₁) Xv * N.LM.gnorm (σ s₁) Yv := h1
      _ ≤ (N.M_g * ‖Xv‖) * (N.M_g * ‖Yv‖) := mul_le_mul h2 h3 (N.LM.gnorm_nonneg _ _) hMg0
      _ = N.M_g ^ 2 * ‖Xv‖ * ‖Yv‖ := by ring
  have hM0 : 0 ≤ N.M_g ^ 2 := sq_nonneg _
  have hA0n : 0 ≤ ‖A0‖ := norm_nonneg _
  have hχ0 : |N.LM.inner (σ s₁) σ' A0| ≤ N.M_g ^ 2 * δ * ν ^ 2 := by
    refine (hin σ' A0).trans ?_
    rw [← hν]
    calc N.M_g ^ 2 * ν * ‖A0‖ ≤ N.M_g ^ 2 * ν * (δ * ν) :=
          mul_le_mul_of_nonneg_left hpar (mul_nonneg hM0 hν0)
      _ = N.M_g ^ 2 * δ * ν ^ 2 := by ring
  have hφ0 : |N.LM.inner (σ s₁) A0 A0| ≤ N.M_g ^ 2 * δ * ν ^ 2 := by
    refine (hin A0 A0).trans ?_
    have hδν : δ * ν ≤ ν := by
      calc δ * ν ≤ 1 * ν := mul_le_mul_of_nonneg_right hδ1 hν0
        _ = ν := one_mul ν
    calc N.M_g ^ 2 * ‖A0‖ * ‖A0‖ ≤ N.M_g ^ 2 * (δ * ν) * ν :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpar hM0) (hpar.trans hδν) hA0n
            (mul_nonneg hM0 (mul_nonneg hδ0 hν0))
      _ = N.M_g ^ 2 * δ * ν ^ 2 := by ring
  have hψ0 : 0 ≤ N.LM.inner (σ s₁) σ' σ' := N.LM.inner_nonneg hp1 σ'
  have hνψ : ν ^ 2 ≤ N.LM.inner (σ s₁) σ' σ' / N.m_g ^ 2 := by
    have h1 := (N.hmbd (σ s₁) hpcb σ').1
    rw [← hν] at h1
    have h2 : (N.m_g * ν) ^ 2 ≤ N.LM.gnorm (σ s₁) σ' ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hm.le hν0) h1 2
    rw [N.LM.gnorm_sq hp1] at h2
    rw [le_div_iff₀ hm2]
    calc ν ^ 2 * N.m_g ^ 2 = (N.m_g * ν) ^ 2 := by ring
      _ ≤ N.LM.inner (σ s₁) σ' σ' := h2
  -- collect
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 3 * N.M_g ^ 2 * δ + 6 * D * (2 + G) ^ 2 * s ^ 2 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    rw [hR]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM0) hδ0)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hD0) (sq_nonneg _)) (sq_nonneg _))
  have hup : N.LM.inner (N.LM.exp (σ s₁) (V s₁)) (J 1) (J 1)
      ≤ N.LM.inner (σ s₁) σ' σ' + R * ν ^ 2 := by
    have h1 := (abs_le.mp hfin).2
    have h2 := (abs_le.mp hχ0).2
    have h3 := (abs_le.mp hφ0).2
    have h4 : R * ν ^ 2 = 3 * (N.M_g ^ 2 * δ * ν ^ 2) + 6 * (D * s ^ 2 * κ ^ 2) := by
      rw [hR, hκ]; ring
    rw [h4]
    linarith
  have hRν : R * ν ^ 2 ≤ R * (N.LM.inner (σ s₁) σ' σ' / N.m_g ^ 2) :=
    mul_le_mul_of_nonneg_left hνψ hR0
  have hRm : R / N.m_g ^ 2
      = 3 * N.M_g ^ 2 / N.m_g ^ 2 * δ
        + 6 * D * (2 + G) ^ 2 / N.m_g ^ 4 * N.LM.gnorm (σ s₁) (V s₁) ^ 2 := by
    rw [hR, hs]; ring
  have hg2 : 0 ≤ N.LM.gnorm (σ s₁) (V s₁) ^ 2 := sq_nonneg _
  have hRC : R / N.m_g ^ 2
      ≤ (3 * N.M_g ^ 2 / N.m_g ^ 2 + 6 * D * (2 + G) ^ 2 / N.m_g ^ 4 + 1)
        * (δ + N.LM.gnorm (σ s₁) (V s₁) ^ 2) := by
    rw [hRm]
    nlinarith [mul_nonneg hc1 hg2, mul_nonneg hc2 hδ0]
  have hfinal : R * (N.LM.inner (σ s₁) σ' σ' / N.m_g ^ 2)
      = R / N.m_g ^ 2 * N.LM.inner (σ s₁) σ' σ' := by ring
  have hlast : R / N.m_g ^ 2 * N.LM.inner (σ s₁) σ' σ'
      ≤ (3 * N.M_g ^ 2 / N.m_g ^ 2 + 6 * D * (2 + G) ^ 2 / N.m_g ^ 4 + 1)
        * (δ + N.LM.gnorm (σ s₁) (V s₁) ^ 2) * N.LM.inner (σ s₁) σ' σ' :=
    mul_le_mul_of_nonneg_right hRC hψ0
  have hexpand : (1 + (3 * N.M_g ^ 2 / N.m_g ^ 2 + 6 * D * (2 + G) ^ 2 / N.m_g ^ 4 + 1)
        * (δ + N.LM.gnorm (σ s₁) (V s₁) ^ 2)) * N.LM.inner (σ s₁) σ' σ'
      = N.LM.inner (σ s₁) σ' σ'
        + (3 * N.M_g ^ 2 / N.m_g ^ 2 + 6 * D * (2 + G) ^ 2 / N.m_g ^ 4 + 1)
          * (δ + N.LM.gnorm (σ s₁) (V s₁) ^ 2) * N.LM.inner (σ s₁) σ' σ' := by ring
  rw [hexpand]
  linarith

-- Chart form of the translation: the difference of two logarithm vectors is nearly parallel
-- along a short geodesic, so its two exponentials move by at most the length of the geodesic
-- (up to a quadratic factor) and its length changes only to third order.
lemma NChart.translate_chart (N : NChart n x₀) :
    ∃ Ca Cb ρ₆ : ℝ, 0 < Ca ∧ 0 < Cb ∧ 0 < ρ₆ ∧
      ∀ (pm w q₁ q₂ : Euc n) (r : ℝ), pm ∈ ball N.LM.a₀ N.r_n → N.LM.gnorm pm w < N.ρ_0 →
        q₁ ∈ ball N.LM.a₀ N.r_n → q₂ ∈ ball N.LM.a₀ N.r_n → r ≤ ρ₆ →
        (∀ s ∈ Icc (0 : ℝ) 1, N.LM.γExt pm w s ∈ ball N.LM.a₀ N.r_n) →
        (∀ s ∈ Icc (0 : ℝ) 1,
          N.LM.gnorm (N.LM.γExt pm w s) (N.LM.log (N.LM.γExt pm w s) q₁) ≤ r) →
        (∀ s ∈ Icc (0 : ℝ) 1,
          N.LM.gnorm (N.LM.γExt pm w s) (N.LM.log (N.LM.γExt pm w s) q₂) ≤ r) →
        (∀ ε : ℝ, |ε| = 1 →
          dist ((chartAt (Euc n) x₀).symm (N.LM.exp (N.LM.γExt pm w 0)
              (ε • (N.LM.log (N.LM.γExt pm w 0) q₁ - N.LM.log (N.LM.γExt pm w 0) q₂))))
            ((chartAt (Euc n) x₀).symm (N.LM.exp (N.LM.γExt pm w 1)
              (ε • (N.LM.log (N.LM.γExt pm w 1) q₁ - N.LM.log (N.LM.γExt pm w 1) q₂))))
            ≤ (1 + Ca * r ^ 2) * N.LM.gnorm pm w) ∧
        |N.LM.inner (N.LM.γExt pm w 1)
              (N.LM.log (N.LM.γExt pm w 1) q₁ - N.LM.log (N.LM.γExt pm w 1) q₂)
              (N.LM.log (N.LM.γExt pm w 1) q₁ - N.LM.log (N.LM.γExt pm w 1) q₂)
            - N.LM.inner (N.LM.γExt pm w 0)
              (N.LM.log (N.LM.γExt pm w 0) q₁ - N.LM.log (N.LM.γExt pm w 0) q₂)
              (N.LM.log (N.LM.γExt pm w 0) q₁ - N.LM.log (N.LM.γExt pm w 0) q₂)|
          ≤ Cb * r ^ 3 * N.LM.gnorm pm w := by
  obtain ⟨C₃, ρ₃, hC₃, hρ₃, hρ₃lt, hlog⟩ := N.log_base_deriv
  obtain ⟨C₅, ρ₅, hC₅, hρ₅, hρ₅lt, htr⟩ := N.transport_est
  have hm := N.hm_g
  have hM := N.hM_g
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 * N.M_g / N.m_g := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact div_pos (by linarith) hm
  obtain ⟨Ca, hCa⟩ : ∃ Ca : ℝ, Ca = C₅ * (2 * C₃ + k ^ 2) := ⟨_, rfl⟩
  have hCa0 : 0 < Ca := by rw [hCa]; exact mul_pos hC₅ (by linarith [sq_nonneg k])
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = 4 * N.M_g * C₃ * k / N.m_g := ⟨_, rfl⟩
  have hCb0 : 0 < Cb := by
    rw [hCb]
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hM) hC₃) hk0) hm
  have h1C : 0 < 1 + 2 * C₃ := by linarith
  refine ⟨Ca, Cb, min ρ₃ (min (ρ₅ / k) (1 / (1 + 2 * C₃))), hCa0, hCb0,
    lt_min hρ₃ (lt_min (div_pos hρ₅ hk0) (div_pos one_pos h1C)), ?_⟩
  intro pm w q₁ q₂ r hpm hw hq₁ hq₂ hr
  obtain ⟨σ, hσeq⟩ : ∃ σ : ℝ → Euc n, σ = N.LM.γExt pm w := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = N.LM.gnorm pm w := ⟨_, rfl⟩
  rw [← hσeq, ← he]
  intro hσ hr1 hr2
  have hr3 : r ≤ ρ₃ := hr.trans (min_le_left _ _)
  have hr5 : r ≤ ρ₅ / k := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrC : r ≤ 1 / (1 + 2 * C₃) := hr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr0 : 0 ≤ r := (N.LM.gnorm_nonneg _ _).trans (hr1 0 (left_mem_Icc.mpr zero_le_one))
  have hkr : k * r ≤ ρ₅ := by
    have := (le_div_iff₀ hk0).mp hr5
    linarith
  have hδ0 : 0 ≤ 2 * C₃ * r ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have hδ1 : 2 * C₃ * r ^ 2 ≤ 1 := by
    have h1 : r * (1 + 2 * C₃) ≤ 1 := (le_div_iff₀ h1C).mp hrC
    have h0 : 0 ≤ r * C₃ := mul_nonneg hr0 hC₃.le
    have h2 : r ≤ 1 := by nlinarith
    have h3 : 2 * C₃ * r * r ≤ 2 * C₃ * r * 1 :=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (by norm_num) hC₃.le) hr0)
    nlinarith
  obtain ⟨hw_re, _, _, _, _, _⟩ := N.hball_exp pm hpm w hw
  have hp_g : pm ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hpm
  have hw_g : w ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) hw_re
  obtain ⟨htgt, hU, _, _, _⟩ := N.hrg pm hp_g w hw_g
  have he0 : 0 ≤ e := by rw [he]; exact N.LM.gnorm_nonneg _ _
  have hσd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt σ (N.LM.ξExt pm w s) s := by
    rw [hσeq]; exact fun s hs => N.LM.γExt_hasDerivAt htgt hs
  have hσ1 : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ ball N.LM.a₀ N.LM.r₁ := fun s hs =>
    N.ball_rn_sub (hσ s hs)
  have hσcb : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ closedBall N.LM.a₀ N.r_m := fun s hs =>
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (N.hrn_re.trans N.hre_rm) (hσ s hs))
  have hspeed : ∀ s ∈ Icc (0 : ℝ) 1, N.LM.gnorm (σ s) (N.LM.ξExt pm w s) = e := by
    intro s hs
    rw [hσeq, he]
    simp only [LocalMetric.gnorm, N.LM.geod_const_speed htgt hU hs]
  have hspeed2 : ∀ s ∈ Icc (0 : ℝ) 1,
      N.LM.inner (σ s) (N.LM.ξExt pm w s) (N.LM.ξExt pm w s) = e ^ 2 := by
    intro s hs
    rw [← N.LM.gnorm_sq (hσ1 s hs), hspeed s hs]
  have hξn : ∀ s ∈ Icc (0 : ℝ) 1, ‖N.LM.ξExt pm w s‖ ≤ e / N.m_g := by
    intro s hs
    have h1 := (N.hmbd _ (hσcb s hs) (N.LM.ξExt pm w s)).1
    rw [hspeed s hs, mul_comm] at h1
    rw [le_div_iff₀ hm]
    exact h1
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ → Euc n,
      V = fun s => N.LM.log (σ s) q₁ - N.LM.log (σ s) q₂ := ⟨_, rfl⟩
  have hV0 : ∀ s, V s = N.LM.log (σ s) q₁ - N.LM.log (σ s) q₂ := fun s => by rw [hVdef]
  rw [← hV0 0, ← hV0 1]
  -- the covariant derivative of V along σ is quadratically small
  have hVd : ∀ s ∈ Icc (0 : ℝ) 1, ∃ V' : Euc n, HasDerivAt V V' s ∧
      ‖V' + tri (N.LM.Γ (σ s)) (N.LM.ξExt pm w s) (V s)‖
        ≤ 2 * C₃ * r ^ 2 * ‖N.LM.ξExt pm w s‖ := by
    intro s hs
    obtain ⟨w1, hw1, hb1⟩ := hlog σ (N.LM.ξExt pm w s) s q₁ (hσd s hs) (hσ s hs) hq₁
      ((hr1 s hs).trans hr3)
    obtain ⟨w2, hw2, hb2⟩ := hlog σ (N.LM.ξExt pm w s) s q₂ (hσd s hs) (hσ s hs) hq₂
      ((hr2 s hs).trans hr3)
    refine ⟨w1 - w2, ?_, ?_⟩
    · rw [hVdef]; exact hw1.sub hw2
    · have e1 : (w1 - w2) + tri (N.LM.Γ (σ s)) (N.LM.ξExt pm w s) (V s)
          = (w1 + tri (N.LM.Γ (σ s)) (N.LM.ξExt pm w s) (N.LM.log (σ s) q₁)
              + N.LM.ξExt pm w s)
            - (w2 + tri (N.LM.Γ (σ s)) (N.LM.ξExt pm w s) (N.LM.log (σ s) q₂)
              + N.LM.ξExt pm w s) := by
        rw [hV0 s, tri_sub_right]; abel
      rw [e1]
      refine (norm_sub_le _ _).trans ?_
      have g1 : N.LM.gnorm (σ s) (N.LM.log (σ s) q₁) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (N.LM.gnorm_nonneg _ _) (hr1 s hs) 2
      have g2 : N.LM.gnorm (σ s) (N.LM.log (σ s) q₂) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (N.LM.gnorm_nonneg _ _) (hr2 s hs) 2
      have b1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g1 hC₃.le)
        (norm_nonneg (N.LM.ξExt pm w s))
      have b2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g2 hC₃.le)
        (norm_nonneg (N.LM.ξExt pm w s))
      have e2 : 2 * C₃ * r ^ 2 * ‖N.LM.ξExt pm w s‖
          = C₃ * r ^ 2 * ‖N.LM.ξExt pm w s‖ + C₃ * r ^ 2 * ‖N.LM.ξExt pm w s‖ := by ring
      rw [e2]
      linarith
  have hVn : ∀ s ∈ Icc (0 : ℝ) 1, N.LM.gnorm (σ s) (V s) ≤ k * r := by
    intro s hs
    have a1 := (N.hmbd _ (hσcb s hs) (N.LM.log (σ s) q₁)).1
    have a2 := (N.hmbd _ (hσcb s hs) (N.LM.log (σ s) q₂)).1
    have a3 := (N.hmbd _ (hσcb s hs) (V s)).2
    have a4 : ‖V s‖ ≤ ‖N.LM.log (σ s) q₁‖ + ‖N.LM.log (σ s) q₂‖ := by
      rw [hV0 s]; exact norm_sub_le _ _
    have a5 : ‖V s‖ ≤ 2 * r / N.m_g := by
      rw [le_div_iff₀ hm]
      have a6 := mul_le_mul_of_nonneg_right a4 hm.le
      nlinarith [hr1 s hs, hr2 s hs]
    calc N.LM.gnorm (σ s) (V s) ≤ N.M_g * ‖V s‖ := a3
      _ ≤ N.M_g * (2 * r / N.m_g) := mul_le_mul_of_nonneg_left a5 hM.le
      _ = k * r := by rw [hk]; ring
  constructor
  · intro ε hε
    have hgε : ∀ s, N.LM.gnorm (σ s) (ε • V s) = N.LM.gnorm (σ s) (V s) := fun s => by
      rw [gnorm_smul, hε, one_mul]
    have hc : ∀ s : ℝ, ∃ v : Euc n, s ∈ Icc (0 : ℝ) 1 →
        (HasDerivAt (fun t => N.LM.exp (σ t) (ε • V t)) v s ∧
          N.LM.gnorm (N.LM.exp (σ s) (ε • V s)) v ≤ (1 + Ca * r ^ 2) * e) := by
      intro s
      by_cases hs : s ∈ Icc (0 : ℝ) 1
      · obtain ⟨V', hV', hA⟩ := hVd s hs
        have hpar : ‖ε • V' + tri (N.LM.Γ (σ s)) (N.LM.ξExt pm w s) (ε • V s)‖
            ≤ 2 * C₃ * r ^ 2 * ‖N.LM.ξExt pm w s‖ := by
          rw [tri_smul_right, ← smul_add, norm_smul, Real.norm_eq_abs, hε, one_mul]
          exact hA
        have hsm : N.LM.gnorm (σ s) (ε • V s) ≤ ρ₅ := by
          rw [hgε]; exact (hVn s hs).trans hkr
        obtain ⟨β', hβ', hβb⟩ := htr σ (fun t => ε • V t) (N.LM.ξExt pm w s) (ε • V') s
          (2 * C₃ * r ^ 2) (hσd s hs) (hV'.const_smul ε) (hσ s hs) hsm hδ0 hδ1 hpar
        refine ⟨β', fun _ => ⟨hβ', ?_⟩⟩
        have hβb' : N.LM.inner (N.LM.exp (σ s) (ε • V s)) β' β'
            ≤ (1 + C₅ * (2 * C₃ * r ^ 2 + N.LM.gnorm (σ s) (ε • V s) ^ 2))
              * N.LM.inner (σ s) (N.LM.ξExt pm w s) (N.LM.ξExt pm w s) := hβb
        rw [hgε, hspeed2 s hs] at hβb'
        have hg2 : N.LM.gnorm (σ s) (V s) ^ 2 ≤ (k * r) ^ 2 :=
          pow_le_pow_left₀ (N.LM.gnorm_nonneg _ _) (hVn s hs) 2
        have hX : 1 + C₅ * (2 * C₃ * r ^ 2 + N.LM.gnorm (σ s) (V s) ^ 2)
            ≤ 1 + Ca * r ^ 2 := by
          have := mul_le_mul_of_nonneg_left hg2 hC₅.le
          rw [hCa]
          nlinarith
        have hCr : 0 ≤ Ca * r ^ 2 := mul_nonneg hCa0.le (sq_nonneg r)
        have hY1 : 1 ≤ 1 + Ca * r ^ 2 := by linarith
        have hY0 : 0 ≤ (1 + Ca * r ^ 2) * e := mul_nonneg (by linarith) he0
        have hYe : 0 ≤ (1 + Ca * r ^ 2) * e ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        simp only [LocalMetric.gnorm]
        rw [Real.sqrt_le_left hY0]
        calc N.LM.inner (N.LM.exp (σ s) (ε • V s)) β' β'
            ≤ (1 + C₅ * (2 * C₃ * r ^ 2 + N.LM.gnorm (σ s) (V s) ^ 2)) * e ^ 2 := hβb'
          _ ≤ (1 + Ca * r ^ 2) * e ^ 2 := mul_le_mul_of_nonneg_right hX (sq_nonneg _)
          _ ≤ (1 + Ca * r ^ 2) * ((1 + Ca * r ^ 2) * e ^ 2) := le_mul_of_one_le_left hYe hY1
          _ = ((1 + Ca * r ^ 2) * e) ^ 2 := by ring
      · exact ⟨0, fun h => absurd h hs⟩
    choose c' hc' using hc
    have hballc : ∀ s ∈ Icc (0 : ℝ) 1,
        N.LM.exp (σ s) (ε • V s) ∈ ball N.LM.a₀ N.r_m := fun s hs => by
      refine (N.hball_exp _ (hσ s hs) _ ?_).2.1
      rw [hgε]
      exact lt_of_le_of_lt ((hVn s hs).trans hkr) hρ₅lt
    exact N.dist_le_of_deriv (c := fun t => N.LM.exp (σ t) (ε • V t)) (c' := c')
      (fun s hs => (hc' s hs).1) hballc (fun s hs => (hc' s hs).2)
  · have hf : ∀ s : ℝ, ∃ dd : ℝ, s ∈ Icc (0 : ℝ) 1 →
        (HasDerivAt (fun t => N.LM.inner (σ t) (V t) (V t)) dd s ∧
          |dd| ≤ Cb * r ^ 3 * e) := by
      intro s
      by_cases hs : s ∈ Icc (0 : ℝ) 1
      · obtain ⟨V', hV', hA⟩ := hVd s hs
        have hd := N.LM.hasDerivAt_inner (hσ1 s hs) (hσd s hs) hV' hV'
        refine ⟨_, fun _ => ⟨hd, ?_⟩⟩
        obtain ⟨A, hAdef⟩ : ∃ A : Euc n,
            A = V' + N.LM.ΓVec (σ s) (N.LM.ξExt pm w s) (V s) := ⟨_, rfl⟩
        rw [← hAdef]
        have hA' : ‖A‖ ≤ 2 * C₃ * r ^ 2 * ‖N.LM.ξExt pm w s‖ := by
          rw [hAdef]; exact hA
        have hAA : N.LM.gnorm (σ s) A ≤ N.M_g * (2 * C₃ * r ^ 2 * (e / N.m_g)) :=
          ((N.hmbd _ (hσcb s hs) A).2).trans (mul_le_mul_of_nonneg_left
            (hA'.trans (mul_le_mul_of_nonneg_left (hξn s hs) hδ0)) hM.le)
        have i1 := N.LM.inner_le_gnorm_mul (hσ1 s hs) A (V s)
        have i2 := N.LM.inner_le_gnorm_mul (hσ1 s hs) (V s) A
        have hprod : N.LM.gnorm (σ s) A * N.LM.gnorm (σ s) (V s)
            ≤ N.M_g * (2 * C₃ * r ^ 2 * (e / N.m_g)) * (k * r) :=
          mul_le_mul hAA (hVn s hs) (N.LM.gnorm_nonneg _ _)
            (mul_nonneg hM.le (mul_nonneg hδ0 (div_nonneg he0 hm.le)))
        have hCbeq : Cb * r ^ 3 * e
            = 2 * (N.M_g * (2 * C₃ * r ^ 2 * (e / N.m_g)) * (k * r)) := by
          rw [hCb]; ring
        rw [hCbeq]
        rw [mul_comm (N.LM.gnorm (σ s) (V s))] at i2
        exact abs_le.mpr ⟨by linarith [(abs_le.mp i1).1, (abs_le.mp i2).1],
          by linarith [(abs_le.mp i1).2, (abs_le.mp i2).2]⟩
      · exact ⟨0, fun h => absurd h hs⟩
    choose f' hf' using hf
    exact mvt01 (f := fun t => N.LM.inner (σ t) (V t) (V t)) (f' := f')
      (fun t ht => (hf' t ht).1) (fun t ht => (hf' t ht).2) 1 (right_mem_Icc.mpr zero_le_one)

-- Real arithmetic: a length whose square is close to (d/2)^2 is close to d/2.
lemma norm_corr {n₁ d K e : ℝ} (hd : 0 < d) (hn : 0 ≤ n₁) (he : 0 ≤ e) (hed : e ≤ d)
    (hK : 0 ≤ K) (hKd : K * d ^ 2 ≤ 3 / 16) (h : |n₁ ^ 2 - (d / 2) ^ 2| ≤ K * d ^ 3 * e) :
    d / 4 ≤ n₁ ∧ n₁ ≤ d ∧ |d / 2 - n₁| ≤ 2 * K * d ^ 2 * e := by
  have h1 : K * d ^ 3 * e ≤ 3 / 16 * d ^ 2 := by
    have a1 : K * d ^ 3 * e ≤ K * d ^ 3 * d :=
      mul_le_mul_of_nonneg_left hed (mul_nonneg hK (pow_nonneg hd.le 3))
    have a2 : K * d ^ 3 * d = (K * d ^ 2) * d ^ 2 := by ring
    have a3 : (K * d ^ 2) * d ^ 2 ≤ 3 / 16 * d ^ 2 :=
      mul_le_mul_of_nonneg_right hKd (sq_nonneg d)
    linarith
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have hd2 : 0 < d ^ 2 := pow_pos hd 2
  have h4 : d / 4 ≤ n₁ := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos (sub_pos.mpr hc) (by linarith : (0 : ℝ) < d / 4 + n₁)]
  have h5 : n₁ ≤ d := by
    by_contra hc
    rw [not_le] at hc
    nlinarith [mul_pos (sub_pos.mpr hc) (by linarith : (0 : ℝ) < n₁ + d)]
  refine ⟨h4, h5, ?_⟩
  have h6 : |d / 2 - n₁| * (d / 2) ≤ K * d ^ 3 * e := by
    have e1 : n₁ ^ 2 - (d / 2) ^ 2 = (n₁ - d / 2) * (n₁ + d / 2) := by ring
    rw [e1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ n₁ + d / 2), abs_sub_comm] at h
    have : |d / 2 - n₁| * (d / 2) ≤ |d / 2 - n₁| * (n₁ + d / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith
  have e2 : K * d ^ 3 * e = (2 * K * d ^ 2 * e) * (d / 2) := by ring
  rw [e2] at h6
  exact le_of_mul_le_mul_right h6 (half_pos hd)

-- The exponential map is differentiable in the vector, with differential given by the
-- linearised geodesic flow.
lemma exp_hasFDerivAt_aux {n : ℕ} (LM : LocalMetric n) {p v : Euc n}
    {L : PathPair n ≃L[ℝ] PathPair n}
    (hLs : HasStrictFDerivAt LM.psiHomeo.symm (L.symm : PathPair n →L[ℝ] PathPair n)
      (constPairL (p, v))) :
    ∃ D : Euc n →L[ℝ] Euc n, HasFDerivAt (fun w : Euc n => LM.exp p w) D v ∧
      ∀ k : Euc n, D k = (L.symm (constPairL (0, k)) ⟨1, right_mem_Icc.mpr zero_le_one⟩).1 := by
  have h1 : HasFDerivAt (fun w : Euc n => (p, w))
      (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)) v := hasFDerivAt_prodMk_right p v
  have h2 := (constPairL (n := n)).hasFDerivAt.comp v h1
  have h3 := hLs.hasFDerivAt.comp v h2
  have h4 := (evalAtL (n := n) ⟨1, right_mem_Icc.mpr zero_le_one⟩).hasFDerivAt.comp v h3
  have h5 := (ContinuousLinearMap.fst ℝ (Euc n) (Euc n)).hasFDerivAt.comp v h4
  exact ⟨_, h5, fun k => rfl⟩

-- The differential of the doubling map q ↦ exp_p (2 log_p q) has norm at most
-- 2 exp (C |log_p q|^2), from the Jacobi field estimate.
lemma NChart.double_deriv (N : NChart n x₀) (hn : 0 < n) :
    ∃ C ρ₁ : ℝ, 0 < C ∧ 0 < ρ₁ ∧
      ∀ pa ∈ ball N.LM.a₀ N.r_n, ∀ q ∈ ball N.LM.a₀ N.r_n,
        N.LM.gnorm pa (N.LM.log pa q) ≤ ρ₁ →
        ∃ T : Euc n →L[ℝ] Euc n,
          HasFDerivAt (fun q' : Euc n => N.LM.exp pa ((2 : ℝ) • N.LM.log pa q')) T q ∧
          ∀ h : Euc n, N.LM.gnorm (N.LM.exp pa ((2 : ℝ) • N.LM.log pa q)) (T h)
            ≤ 2 * Real.exp (C * N.LM.gnorm pa (N.LM.log pa q) ^ 2) * N.LM.gnorm q h := by
  obtain ⟨c, ρ₂, hc, hρ₂, hρ₂lt, hjac⟩ := N.jacobi_est hn
  refine ⟨3 * c, min (ρ₂ / 2) (1 / (3 * (1 + c))), by positivity,
    lt_min (by linarith) (by positivity), ?_⟩
  intro pa hpa q hq hx
  have hx1 : N.LM.gnorm pa (N.LM.log pa q) ≤ ρ₂ / 2 := hx.trans (min_le_left _ _)
  have hx2 : N.LM.gnorm pa (N.LM.log pa q) ≤ 1 / (3 * (1 + c)) := hx.trans (min_le_right _ _)
  have hx0 : 0 ≤ N.LM.gnorm pa (N.LM.log pa q) := N.LM.gnorm_nonneg _ _
  have hs6 : c * N.LM.gnorm pa (N.LM.log pa q) ^ 2 ≤ 1 / 6 := by
    have h1 : N.LM.gnorm pa (N.LM.log pa q) * (3 * (1 + c)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp hx2
    have h3 : N.LM.gnorm pa (N.LM.log pa q) ≤ 1 / 3 := by nlinarith
    have h4 : c * N.LM.gnorm pa (N.LM.log pa q) ≤ 1 / 3 := by nlinarith
    nlinarith
  have hpa1 : pa ∈ ball N.LM.a₀ N.LM.r₁ := N.ball_rn_sub hpa
  have hq1 : q ∈ ball N.LM.a₀ N.LM.r₁ := N.ball_rn_sub hq
  have hpa_g : pa ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hpa
  obtain ⟨_, _, _, hexplog, _, LE, hLE⟩ := N.hball_log _ hpa _ hq
  -- the two exponential differentials
  have hV1 : N.LM.gnorm pa (N.LM.log pa q) < N.ρ_0 := by linarith
  have hV2 : N.LM.gnorm pa ((2 : ℝ) • N.LM.log pa q) < N.ρ_0 := by
    rw [gnorm_smul, abs_of_pos two_pos]
    linarith
  have hV1g : N.LM.log pa q ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) (N.hball_exp _ hpa _ hV1).1
  have hV2g : (2 : ℝ) • N.LM.log pa q ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) (N.hball_exp _ hpa _ hV2).1
  obtain ⟨_, _, ⟨L₁, hL₁, hL₁s⟩, _, _⟩ := N.hrg _ hpa_g _ hV1g
  obtain ⟨_, _, ⟨L₂, hL₂, hL₂s⟩, _, _⟩ := N.hrg _ hpa_g _ hV2g
  obtain ⟨D1, hD1, hD1k⟩ := exp_hasFDerivAt_aux N.LM hL₁s
  obtain ⟨D2, hD2, hD2k⟩ := exp_hasFDerivAt_aux N.LM hL₂s
  have hlogd : HasFDerivAt (fun q' : Euc n => N.LM.log pa q')
      ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
        ((LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
          (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)))) q :=
    (ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).hasFDerivAt.comp q
      (hLE.hasFDerivAt.comp q (hasFDerivAt_prodMk_right pa q))
  have hsm : HasFDerivAt (fun w : Euc n => (2 : ℝ) • w)
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (Euc n)) (N.LM.log pa q) :=
    (hasFDerivAt_id (N.LM.log pa q)).const_smul (2 : ℝ)
  have hdbl : HasFDerivAt (fun w : Euc n => N.LM.exp pa ((2 : ℝ) • w))
      (D2.comp ((2 : ℝ) • ContinuousLinearMap.id ℝ (Euc n))) (N.LM.log pa q) :=
    hD2.comp (N.LM.log pa q) hsm
  have hT := hdbl.comp q hlogd
  have hcomp : HasFDerivAt (fun q' : Euc n => N.LM.exp pa (N.LM.log pa q')) _ q :=
    hD1.comp q hlogd
  have hid : HasFDerivAt (fun q' : Euc n => N.LM.exp pa (N.LM.log pa q'))
      (ContinuousLinearMap.id ℝ (Euc n)) q := by
    refine (hasFDerivAt_id q).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hq] with q' hq'
    exact (N.hball_log _ hpa _ hq').2.2.2.1
  have huniq := hcomp.unique hid
  refine ⟨_, hT, fun h => ?_⟩
  -- name the vector k = d log (h)
  obtain ⟨k, hk⟩ : ∃ k : Euc n, k = ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
        ((LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
          (ContinuousLinearMap.inr ℝ (Euc n) (Euc n)))) h := ⟨_, rfl⟩
  have hD1h : D1 k = h := by
    rw [hk]
    exact DFunLike.congr_fun huniq h
  have hTh : ((D2.comp ((2 : ℝ) • ContinuousLinearMap.id ℝ (Euc n))).comp
      ((ContinuousLinearMap.snd ℝ (Euc n) (Euc n)).comp
        ((LE.symm : (Euc n × Euc n) →L[ℝ] (Euc n × Euc n)).comp
          (ContinuousLinearMap.inr ℝ (Euc n) (Euc n))))) h = D2 ((2 : ℝ) • k) := by
    rw [hk]
    rfl
  rw [hTh]
  have hJ2 := hjac pa hpa ((2 : ℝ) • N.LM.log pa q)
    (by rw [gnorm_smul, abs_of_pos two_pos]; linarith) L₂ hL₂ ((2 : ℝ) • k)
  have hJ1 := hjac pa hpa (N.LM.log pa q) (by linarith) L₁ hL₁ k
  rw [← hD2k, gnorm_smul, abs_of_pos (show (0 : ℝ) < 2 from two_pos), N.LM.inner_smul_left,
    N.LM.inner_smul_right] at hJ2
  rw [← hD1k, hD1h, hexplog] at hJ1
  have hE2 : N.LM.exp pa ((2 : ℝ) • N.LM.log pa q) ∈ ball N.LM.a₀ N.LM.r₁ :=
    Metric.ball_subset_ball N.hrm_lt.le (N.hball_exp _ hpa _ hV2).2.1
  have hI0 : 0 ≤ N.LM.inner pa k k := N.LM.inner_nonneg hpa1 k
  have hA1 : 0 ≤ N.LM.inner q h h := N.LM.inner_nonneg hq1 h
  have hs0 : 0 ≤ c * N.LM.gnorm pa (N.LM.log pa q) ^ 2 := by positivity
  have hJ2' := (abs_le.mp hJ2).2
  have hJ1' := (abs_le.mp hJ1).1
  have hexp1 : 1 + 6 * (c * N.LM.gnorm pa (N.LM.log pa q) ^ 2)
      ≤ Real.exp (6 * (c * N.LM.gnorm pa (N.LM.log pa q) ^ 2)) := by
    linarith [Real.add_one_le_exp (6 * (c * N.LM.gnorm pa (N.LM.log pa q) ^ 2))]
  have hexp2 : Real.exp (6 * (c * N.LM.gnorm pa (N.LM.log pa q) ^ 2))
      = Real.exp (3 * c * N.LM.gnorm pa (N.LM.log pa q) ^ 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsq : N.LM.inner (N.LM.exp pa ((2 : ℝ) • N.LM.log pa q)) (D2 ((2 : ℝ) • k))
      (D2 ((2 : ℝ) • k))
      ≤ 4 * Real.exp (6 * (c * N.LM.gnorm pa (N.LM.log pa q) ^ 2)) * N.LM.inner q h h := by
    have hstep1 : N.LM.inner (N.LM.exp pa ((2 : ℝ) • N.LM.log pa q)) (D2 ((2 : ℝ) • k))
        (D2 ((2 : ℝ) • k))
        ≤ 4 * (1 + 4 * (c * N.LM.gnorm pa (N.LM.log pa q) ^ 2)) * N.LM.inner pa k k := by
      nlinarith
    have hstep2 : (1 + 4 * (c * N.LM.gnorm pa (N.LM.log pa q) ^ 2)) * N.LM.inner pa k k
        ≤ (1 + 6 * (c * N.LM.gnorm pa (N.LM.log pa q) ^ 2)) * N.LM.inner q h h := by
      have hA : (1 - c * N.LM.gnorm pa (N.LM.log pa q) ^ 2) * N.LM.inner pa k k
          ≤ N.LM.inner q h h := by nlinarith
      have hB : (1 + 4 * (c * N.LM.gnorm pa (N.LM.log pa q) ^ 2)) * N.LM.inner pa k k
          ≤ (1 + 6 * (c * N.LM.gnorm pa (N.LM.log pa q) ^ 2)) *
            ((1 - c * N.LM.gnorm pa (N.LM.log pa q) ^ 2) * N.LM.inner pa k k) := by
        have hfac : 0 ≤ c * N.LM.gnorm pa (N.LM.log pa q) ^ 2 *
            (1 - 6 * (c * N.LM.gnorm pa (N.LM.log pa q) ^ 2)) :=
          mul_nonneg hs0 (by linarith)
        nlinarith [mul_nonneg hfac hI0]
      exact hB.trans (mul_le_mul_of_nonneg_left hA (by linarith))
    have hstep3 : (1 + 6 * (c * N.LM.gnorm pa (N.LM.log pa q) ^ 2)) * N.LM.inner q h h
        ≤ Real.exp (6 * (c * N.LM.gnorm pa (N.LM.log pa q) ^ 2)) * N.LM.inner q h h :=
      mul_le_mul_of_nonneg_right hexp1 hA1
    nlinarith
  refine (pow_le_pow_iff_left₀ (N.LM.gnorm_nonneg _ _)
    (mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) (N.LM.gnorm_nonneg _ _))
    two_ne_zero).mp ?_
  rw [N.LM.gnorm_sq hE2, mul_pow, mul_pow, N.LM.gnorm_sq hq1, ← hexp2]
  have e4 : (2 : ℝ) ^ 2 = 4 := by norm_num
  rw [e4]
  exact hsq

end ChartGeometry

section Leaves

open Hilbert5H1

-- In dimension zero every point is isolated.
lemma dim_zero_isolated {X : Type*} [MetricSpace X] [ChartedSpace (Euc 0) X] (p : X) :
    ∃ ε > 0, ∀ x : X, dist x p < ε → x = p := by
  have hopen : IsOpen ({p} : Set X) := by
    have heq : (chartAt (Euc 0) p).source = {p} := by
      ext x; constructor
      · intro hx
        have h1 : chartAt (Euc 0) p x = chartAt (Euc 0) p p := Subsingleton.elim _ _
        exact (chartAt (Euc 0) p).injOn hx (mem_chart_source (Euc 0) p) h1
      · rintro rfl; exact mem_chart_source (Euc 0) _
    rw [← heq]; exact (chartAt (Euc 0) p).open_source
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hopen p rfl
  exact ⟨ε, hε, fun x hx => hsub hx⟩

-- The translation leaf in positive dimension: move the vector from the midpoint m to y along
-- the geodesic from m to u (chart translation lemma), then correct its length.
lemma leaf_translate_main (n : ℕ) (hpos : 0 < n) (M : Type*) [MetricSpace M] [Nonempty M]
    [CompleteSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Coordinates n) ∞ (Coordinates n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Coordinates n) M]
    (hn : HasNPCMidpoints M) (p : M) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ x : M, dist x p ≤ ρ → PTrans C ρ x := by
  obtain ⟨N⟩ := exists_nchart hpos (X := M) p
  obtain ⟨δ, hδ, hδsub⟩ := N.exists_delta
  obtain ⟨Ca, Cb, ρ₆, hCa, hCb, hρ₆, hT⟩ := N.translate_chart
  have hρ0 := N.hρ_0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 27 / 8 * Cb := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = min (δ / 40) (min (N.ρ_0 / 8) (min (2 * ρ₆ / 3)
      (min 1 (3 / (16 * K))))) := ⟨_, rfl⟩
  have hρ1 : ρ ≤ δ / 40 := by rw [hρdef]; exact min_le_left _ _
  have hρ2 : ρ ≤ N.ρ_0 / 8 := by
    rw [hρdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : ρ ≤ 2 * ρ₆ / 3 := by
    rw [hρdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ4 : ρ ≤ 1 := by
    rw [hρdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have hρ5 : ρ ≤ 3 / (16 * K) := by
    rw [hρdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))
  have hρpos : 0 < ρ := by
    rw [hρdef]
    exact lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith)
      (lt_min one_pos (div_pos (by norm_num) (by linarith)))))
  refine ⟨2 * K + 9 / 4 * Ca, ρ, by linarith, hρpos, ?_⟩
  intro x hx y m u hxy hxm hmy hmu
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist x y) with h0 | hdpos
  · have hmx : m = x := by
      rw [← h0, zero_div] at hxm
      exact (dist_eq_zero.mp hxm).symm
    have hum : u = m := by
      rw [← h0] at hmu
      exact (dist_eq_zero.mp (le_antisymm hmu dist_nonneg)).symm
    have hyx : y = x := (dist_eq_zero.mp h0.symm).symm
    refine ⟨x, x, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dist_self, ← h0]
    · rw [hum, hmx, dist_self, zero_div]
    · rw [hum, hmx, dist_self, zero_div]
    · rw [dist_self]; positivity
    · rw [hyx, dist_self]; positivity
  have hxp' : dist x p ≤ δ / 40 := hx.trans hρ1
  have hd1 : dist x y ≤ δ / 40 := hxy.trans hρ1
  have hd2 : dist x y ≤ N.ρ_0 / 8 := hxy.trans hρ2
  have hd3 : dist x y ≤ 2 * ρ₆ / 3 := hxy.trans hρ3
  have hd4 : dist x y ≤ 1 := hxy.trans hρ4
  have hd5 : dist x y ≤ 3 / (16 * K) := hxy.trans hρ5
  have hKd : K * dist x y ^ 2 ≤ 3 / 16 := by
    have h1 : dist x y * (16 * K) ≤ 3 := (le_div_iff₀ (by linarith)).mp hd5
    have h2 : dist x y * dist x y ≤ dist x y * 1 := mul_le_mul_of_nonneg_left hd4 dist_nonneg
    have h3 := mul_le_mul_of_nonneg_left h2 hK0.le
    nlinarith
  have txm := dist_triangle m x p
  rw [dist_comm m x, hxm] at txm
  have tum := dist_triangle u m p
  rw [dist_comm u m] at tum
  have tyx := dist_triangle y x p
  rw [dist_comm y x] at tyx
  have hxp : dist x p < δ / 5 := by linarith
  have hyp : dist y p < δ / 5 := by linarith
  have hmp : dist m p < δ / 5 := by linarith
  have hup : dist u p < δ / 5 := by linarith
  obtain ⟨hx_src, hpx⟩ := hδsub x (by linarith)
  obtain ⟨hy_src, hpy⟩ := hδsub y (by linarith)
  obtain ⟨hm_src, hpm⟩ := hδsub m (by linarith)
  obtain ⟨hu_src, hpu⟩ := hδsub u (by linarith)
  have hsx := (chartAt (Euc n) p).left_inv hx_src
  have hsy := (chartAt (Euc n) p).left_inv hy_src
  have hsm := (chartAt (Euc n) p).left_inv hm_src
  have hsu := (chartAt (Euc n) p).left_inv hu_src
  have hmidneg := N.log_mid_neg hpos hn hδsub x y m hxp hyp hxm hmy
  obtain ⟨px, hpxE⟩ : ∃ px : Euc n, px = chartAt (Euc n) p x := ⟨_, rfl⟩
  obtain ⟨py, hpyE⟩ : ∃ py : Euc n, py = chartAt (Euc n) p y := ⟨_, rfl⟩
  obtain ⟨pm, hpmE⟩ : ∃ pm : Euc n, pm = chartAt (Euc n) p m := ⟨_, rfl⟩
  obtain ⟨pu, hpuE⟩ : ∃ pu : Euc n, pu = chartAt (Euc n) p u := ⟨_, rfl⟩
  rw [← hpxE] at hpx hsx hmidneg
  rw [← hpyE] at hpy hsy hmidneg
  rw [← hpmE] at hpm hsm hmidneg
  rw [← hpuE] at hpu hsu
  obtain ⟨w, hwE⟩ : ∃ w : Euc n, w = N.LM.log pm pu := ⟨_, rfl⟩
  obtain ⟨_, hw_re, hw_half, hexp_w, _, _⟩ := N.hball_log pm hpm pu hpu
  rw [← hwE] at hw_re hw_half hexp_w
  have hdmu : dist m u = N.LM.gnorm pm w := by
    have h := N.dist_eq hpos hpm hpu
    rwa [hsm, hsu, ← hwE] at h
  have hdmy : dist m y = N.LM.gnorm pm (N.LM.log pm py) := by
    have h := N.dist_eq hpos hpm hpy
    rwa [hsm, hsy] at h
  have hw_small : N.LM.gnorm pm w < N.ρ_0 := by linarith
  have hpm_rg : pm ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hpm
  have hw_rg : w ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) hw_re
  obtain ⟨htgt_g, _, _, _, _⟩ := N.hrg _ hpm_rg _ hw_rg
  obtain ⟨_, _, _, _, _, hσ_rm⟩ := N.hball_exp _ hpm _ hw_small
  have hσnear : ∀ s ∈ Icc (0 : ℝ) 1,
      dist ((chartAt (Euc n) p).symm (N.LM.γExt pm w s)) m ≤ dist m u := fun s hs => by
    have h := N.dist_arc_le hpm hw_small (s := 0) (t := s) le_rfl hs.1 hs.2
    rw [N.LM.γExt_zero, hsm, sub_zero, ← hdmu] at h
    rw [dist_comm]
    exact h.trans (mul_le_of_le_one_left dist_nonneg hs.2)
  have hσ_rn : ∀ s ∈ Icc (0 : ℝ) 1, N.LM.γExt pm w s ∈ ball N.LM.a₀ N.r_n := fun s hs => by
    have hnear : dist ((chartAt (Euc n) p).symm (N.LM.γExt pm w s)) p < δ := by
      have := dist_triangle ((chartAt (Euc n) p).symm (N.LM.γExt pm w s)) m p
      linarith [hσnear s hs]
    have h2 := (hδsub _ hnear).2
    rwa [(chartAt (Euc n) p).right_inv
      (N.htgt (Metric.ball_subset_ball N.hrm_lt.le (hσ_rm s hs)))] at h2
  have hr1 : ∀ s ∈ Icc (0 : ℝ) 1,
      N.LM.gnorm (N.LM.γExt pm w s) (N.LM.log (N.LM.γExt pm w s) py)
        ≤ 3 * dist x y / 2 := fun s hs => by
    have h := N.dist_eq hpos (hσ_rn s hs) hpy
    rw [hsy] at h
    rw [← h]
    have := dist_triangle ((chartAt (Euc n) p).symm (N.LM.γExt pm w s)) m y
    linarith [hσnear s hs]
  have hr2 : ∀ s ∈ Icc (0 : ℝ) 1,
      N.LM.gnorm (N.LM.γExt pm w s) (N.LM.log (N.LM.γExt pm w s) pm)
        ≤ 3 * dist x y / 2 := fun s hs => by
    have h := N.dist_eq hpos (hσ_rn s hs) hpm
    rw [hsm] at h
    rw [← h]
    linarith [hσnear s hs]
  obtain ⟨hTi, hTii⟩ := hT pm w py pm (3 * dist x y / 2) hpm hw_small hpy hpm (by linarith)
    hσ_rn hr1 hr2
  rw [N.LM.γExt_zero, N.LM.γExt_one htgt_g, hexp_w, N.log_self hpm, sub_zero] at hTi hTii
  obtain ⟨V₁, hV₁⟩ : ∃ V₁ : Euc n, V₁ = N.LM.log pu py - N.LM.log pu pm := ⟨_, rfl⟩
  rw [← hV₁, ← hdmu] at hTi hTii
  have hpu1 : pu ∈ ball N.LM.a₀ N.LM.r₁ := N.ball_rn_sub hpu
  have hpm1 : pm ∈ ball N.LM.a₀ N.LM.r₁ := N.ball_rn_sub hpm
  obtain ⟨n₁, hn₁⟩ : ∃ n₁ : ℝ, n₁ = N.LM.gnorm pu V₁ := ⟨_, rfl⟩
  have hn₁0 : 0 ≤ n₁ := by rw [hn₁]; exact N.LM.gnorm_nonneg _ _
  rw [← N.LM.gnorm_sq hpu1, ← N.LM.gnorm_sq hpm1, ← hdmy, hmy, ← hn₁] at hTii
  have hTii' : |n₁ ^ 2 - (dist x y / 2) ^ 2| ≤ K * dist x y ^ 3 * dist m u := by
    have e : K * dist x y ^ 3 * dist m u = Cb * (3 * dist x y / 2) ^ 3 * dist m u := by
      rw [hK]; ring
    rw [e]; exact hTii
  obtain ⟨hn4, hn5, hncorr⟩ := norm_corr hdpos hn₁0 dist_nonneg hmu hK0.le hKd hTii'
  have hn₁pos : 0 < n₁ := by linarith
  -- the two transported endpoints
  obtain ⟨_, _, _, hexp_y, _, _⟩ := N.hball_log pm hpm py hpy
  obtain ⟨_, _, _, hexp_x, _, _⟩ := N.hball_log pm hpm px hpx
  have hby := hTi 1 abs_one
  rw [one_smul, one_smul, hexp_y, hsy] at hby
  have hax := hTi (-1) (by rw [abs_neg, abs_one])
  rw [neg_one_smul, neg_one_smul, ← hmidneg, hexp_x, hsx] at hax
  -- rescale the transported vector to length d/2
  have hgneg : ∀ v : Euc n, N.LM.gnorm pu (-v) = N.LM.gnorm pu v := fun v => by
    rw [← neg_one_smul ℝ v, gnorm_smul, abs_neg, abs_one, one_mul]
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = dist x y / 2 / n₁ := ⟨_, rfl⟩
  have hlam0 : 0 ≤ lam := by rw [hlam]; exact div_nonneg (by linarith) hn₁0
  have hlam2 : lam ≤ 2 := by rw [hlam, div_le_iff₀ hn₁pos]; linarith
  have hlamn : lam * n₁ = dist x y / 2 := by
    rw [hlam]; exact div_mul_cancel₀ _ hn₁pos.ne'
  obtain ⟨Vt, hVt⟩ : ∃ Vt : Euc n, Vt = lam • V₁ := ⟨_, rfl⟩
  have hgVt : N.LM.gnorm pu Vt = dist x y / 2 := by
    rw [hVt, gnorm_smul, abs_of_nonneg hlam0, ← hn₁, hlamn]
  have hgVt' : N.LM.gnorm pu (-Vt) = dist x y / 2 := by rw [hgneg, hgVt]
  have hsmall_a : N.LM.gnorm pu (-Vt) < N.ρ_0 := by rw [hgVt']; linarith
  obtain ⟨_, hpa_rm, _, hlog_a, _, _⟩ := N.hball_exp pu hpu (-Vt) hsmall_a
  obtain ⟨a, haE⟩ : ∃ a : M, a = (chartAt (Euc n) p).symm (N.LM.exp pu (-Vt)) := ⟨_, rfl⟩
  have hua_le : dist u a ≤ dist x y / 2 := by
    have h := N.dist_exp_smul_le hpu hsmall_a (α := 0) (β := 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    rw [zero_smul, N.exp_zero hpu, one_smul, hsu, ← haE, zero_sub, abs_neg, abs_one, one_mul,
      hgVt'] at h
    exact h
  have hap : dist a p < δ / 5 := by
    have := dist_triangle a u p
    rw [dist_comm a u] at this
    linarith
  obtain ⟨ha_src, hpa⟩ := hδsub a (by linarith)
  have hφa : chartAt (Euc n) p a = N.LM.exp pu (-Vt) := by
    rw [haE]
    exact (chartAt (Euc n) p).right_inv
      (N.htgt (Metric.ball_subset_ball N.hrm_lt.le hpa_rm))
  rw [hφa] at hpa
  have hdua : dist u a = dist x y / 2 := by
    have h := N.dist_eq hpos hpu hpa
    rwa [hsu, ← haE, hlog_a, hgVt'] at h
  -- the far endpoint, by geodesic extension through u
  obtain ⟨c, hc1, hc2⟩ := N.extend hpos hδsub a u hap hup
  have hac : dist a c = dist x y := by
    have h := hc1
    rw [dist_comm a u, hdua] at h
    linarith
  have hcp : dist c p < δ / 5 := by
    have := dist_triangle c u p
    rw [dist_comm c u] at this
    linarith
  obtain ⟨hc_src, hpc⟩ := hδsub c (by linarith)
  have hneg := N.log_mid_neg hpos hn hδsub a c u hap hcp hc1 hc2
  rw [← hpuE, hφa, hlog_a] at hneg
  have hlogc : N.LM.log pu (chartAt (Euc n) p c) = Vt := (neg_inj.mp hneg).symm
  have hφc : chartAt (Euc n) p c = N.LM.exp pu Vt := by
    have h := (N.hball_log pu hpu _ hpc).2.2.2.1
    rw [hlogc] at h
    exact h.symm
  have hcE : c = (chartAt (Euc n) p).symm (N.LM.exp pu Vt) := by
    rw [← hφc]; exact ((chartAt (Euc n) p).left_inv hc_src).symm
  -- compare with the transported endpoints
  have h2n : 0 ≤ 2 * n₁ := by linarith
  have hfac : |lam / 2 - 1 / 2| * (2 * n₁) = |dist x y / 2 - n₁| := by
    rw [← hlamn, ← abs_of_nonneg h2n, ← abs_mul]
    congr 1; ring
  have hgm2 : N.LM.gnorm pu ((-2 : ℝ) • V₁) = 2 * n₁ := by
    rw [gnorm_smul, abs_neg, abs_of_pos (show (0 : ℝ) < 2 from two_pos), ← hn₁]
  have hgp2 : N.LM.gnorm pu ((2 : ℝ) • V₁) = 2 * n₁ := by
    rw [gnorm_smul, abs_of_pos (show (0 : ℝ) < 2 from two_pos), ← hn₁]
  have hlamI : lam / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hhalfI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have haa : dist a ((chartAt (Euc n) p).symm (N.LM.exp pu (-V₁)))
      ≤ |dist x y / 2 - n₁| := by
    have h := N.dist_exp_smul_le hpu (w := (-2 : ℝ) • V₁) (by rw [hgm2]; linarith)
      hlamI hhalfI
    have e1 : (lam / 2) • ((-2 : ℝ) • V₁) = -Vt := by
      rw [hVt, smul_smul, ← neg_smul]; congr 1; ring
    have e2 : (1 / 2 : ℝ) • ((-2 : ℝ) • V₁) = -V₁ := by
      rw [smul_smul, ← neg_one_smul ℝ V₁]; congr 1; norm_num
    rw [e1, e2, ← haE, hgm2, hfac] at h
    exact h
  have hcb : dist c ((chartAt (Euc n) p).symm (N.LM.exp pu V₁))
      ≤ |dist x y / 2 - n₁| := by
    have h := N.dist_exp_smul_le hpu (w := (2 : ℝ) • V₁) (by rw [hgp2]; linarith)
      hlamI hhalfI
    have e1 : (lam / 2) • ((2 : ℝ) • V₁) = Vt := by
      rw [hVt, smul_smul]; congr 1; ring
    have e2 : (1 / 2 : ℝ) • ((2 : ℝ) • V₁) = V₁ := by
      rw [smul_smul]; norm_num
    rw [e1, e2, ← hcE, hgp2, hfac] at h
    exact h
  have hexpb : 1 + (2 * K + 9 / 4 * Ca) * dist x y ^ 2
      ≤ Real.exp ((2 * K + 9 / 4 * Ca) * dist x y ^ 2) := by
    have := Real.add_one_le_exp ((2 * K + 9 / 4 * Ca) * dist x y ^ 2)
    linarith
  have hbound : |dist x y / 2 - n₁| + (1 + Ca * (3 * dist x y / 2) ^ 2) * dist m u
      ≤ Real.exp ((2 * K + 9 / 4 * Ca) * dist x y ^ 2) * dist m u := by
    have h1 := mul_le_mul_of_nonneg_right hexpb (dist_nonneg (x := m) (y := u))
    have e : (1 + (2 * K + 9 / 4 * Ca) * dist x y ^ 2) * dist m u
        = 2 * K * dist x y ^ 2 * dist m u
          + (1 + Ca * (3 * dist x y / 2) ^ 2) * dist m u := by ring
    linarith
  refine ⟨a, c, hac, hc1, hc2, ?_, ?_⟩
  · have := dist_triangle a ((chartAt (Euc n) p).symm (N.LM.exp pu (-V₁))) x
    rw [dist_comm ((chartAt (Euc n) p).symm (N.LM.exp pu (-V₁))) x] at this
    linarith
  · have := dist_triangle c ((chartAt (Euc n) p).symm (N.LM.exp pu V₁)) y
    rw [dist_comm ((chartAt (Euc n) p).symm (N.LM.exp pu V₁)) y] at this
    linarith

-- The translation leaf (pointwise, local Rauch type): near every point, a short segment can
-- be translated by moving its midpoint by at most its own length, keeping its length.
lemma leaf_translate_pt (n : ℕ) (M : Type*) [MetricSpace M] [Nonempty M] [CompleteSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Coordinates n) ∞ (Coordinates n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Coordinates n) M]
    (hn : HasNPCMidpoints M) (p : M) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ x : M, dist x p ≤ ρ → PTrans C ρ x := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · obtain ⟨ε, hε, hiso⟩ := dim_zero_isolated (X := M) p
    refine ⟨1, ε / 3, one_pos, by linarith, fun x hx y m u hxy hxm _ hmu => ?_⟩
    have hx' : x = p := hiso x (by linarith)
    have hy' : y = p := hiso y (by
      have := dist_triangle y x p
      rw [dist_comm y x] at this
      linarith)
    have h0 : dist x y = 0 := by rw [hx', hy', dist_self]
    have hm' : m = x := by
      rw [h0, zero_div] at hxm
      exact (dist_eq_zero.mp hxm).symm
    have hu' : u = m := by
      rw [h0] at hmu
      exact (dist_eq_zero.mp (le_antisymm hmu dist_nonneg)).symm
    refine ⟨x, x, ?_, ?_, ?_, ?_, ?_⟩
    · rw [dist_self, h0]
    · rw [hu', hm', dist_self, zero_div]
    · rw [hu', hm', dist_self, zero_div]
    · rw [dist_self]; positivity
    · rw [← dist_eq_zero.mp h0, dist_self]; positivity
  · exact leaf_translate_main n hpos M hn p

-- The estimate half of the doubling leaf, from the bound on the differential of the chart
-- doubling map (NChart.double_deriv, a Jacobi field estimate): integrate along the
-- geodesic from u to z with the mean value inequality.
lemma leaf_double_est_pt (n : ℕ) (hpos : 0 < n) (M : Type*) [MetricSpace M] [Nonempty M]
    [CompleteSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Coordinates n) ∞ (Coordinates n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Coordinates n) M]
    (hn : HasNPCMidpoints M) (p : M) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ a : M, dist a p ≤ ρ → PDoubleEst C ρ a := by
  obtain ⟨N⟩ := exists_nchart hpos (X := M) p
  obtain ⟨δ, hδ, hδsub⟩ := N.exists_delta
  obtain ⟨C, ρ₁, hC, hρ₁, hT⟩ := N.double_deriv hpos
  have hρ0 := N.hρ_0
  refine ⟨9 / 4 * C, min (δ / 40) (min (ρ₁ / 2) (N.ρ_0 / 8)), by positivity,
    lt_min (by linarith) (lt_min (by linarith) (by linarith)), ?_⟩
  intro a ha b u z c hab hau hub huz haz hzc
  have hρ1 : min (δ / 40) (min (ρ₁ / 2) (N.ρ_0 / 8)) ≤ δ / 40 := min_le_left _ _
  have hρ2 : min (δ / 40) (min (ρ₁ / 2) (N.ρ_0 / 8)) ≤ ρ₁ / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hρ3 : min (δ / 40) (min (ρ₁ / 2) (N.ρ_0 / 8)) ≤ N.ρ_0 / 8 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hd0 : 0 ≤ dist a b := dist_nonneg
  have hap : dist a p < δ / 5 := by linarith
  have hbp : dist b p < δ / 5 := by
    have := dist_triangle b a p
    rw [dist_comm b a] at this
    linarith
  have hup : dist u p < δ / 5 := by
    have := dist_triangle u a p
    rw [dist_comm u a] at this
    linarith
  have hazle : dist a z ≤ 3 * dist a b / 2 := by
    have := dist_triangle a u z
    linarith
  have hzp : dist z p < δ / 5 := by
    have := dist_triangle z a p
    rw [dist_comm z a] at this
    linarith
  have hcp : dist c p < δ / 5 := by
    have := dist_triangle c a p
    rw [dist_comm c a] at this
    linarith
  obtain ⟨ha_src, hpa⟩ := hδsub a (by linarith)
  obtain ⟨hb_src, hpb⟩ := hδsub b (by linarith)
  obtain ⟨hc_src, hpc⟩ := hδsub c (by linarith)
  obtain ⟨hu_src, hpu⟩ := hδsub u (by linarith)
  obtain ⟨hz_src, hpz⟩ := hδsub z (by linarith)
  obtain ⟨mb, hmb1, hmb2, hmb3, hdab⟩ := N.mid hpos hδsub a b hap hbp
  have humb : u = mb := mid_unique hn hau hub hmb1 hmb2
  obtain ⟨mc, hmc1, hmc2, hmc3, hdac⟩ := N.mid hpos hδsub a c hap hcp
  have hzmc : z = mc := mid_unique hn haz hzc hmc1 hmc2
  rw [← humb] at hmb3
  rw [← hzmc] at hmc3
  have hlogu : N.LM.log (chartAt (Euc n) p a) (chartAt (Euc n) p u)
      = (1 / 2 : ℝ) • N.LM.log (chartAt (Euc n) p a) (chartAt (Euc n) p b) := by
    rw [hmb3]
    refine (N.hball_exp _ hpa _ ?_).2.2.2.1
    rw [gnorm_smul, ← hdab, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hlogz : N.LM.log (chartAt (Euc n) p a) (chartAt (Euc n) p z)
      = (1 / 2 : ℝ) • N.LM.log (chartAt (Euc n) p a) (chartAt (Euc n) p c) := by
    rw [hmc3]
    refine (N.hball_exp _ hpa _ ?_).2.2.2.1
    rw [gnorm_smul, ← hdac, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hexpb : N.LM.exp (chartAt (Euc n) p a)
      ((2 : ℝ) • N.LM.log (chartAt (Euc n) p a) (chartAt (Euc n) p u)) = chartAt (Euc n) p b := by
    rw [hlogu, smul_smul]
    norm_num
    exact (N.hball_log _ hpa _ hpb).2.2.2.1
  have hexpc : N.LM.exp (chartAt (Euc n) p a)
      ((2 : ℝ) • N.LM.log (chartAt (Euc n) p a) (chartAt (Euc n) p z)) = chartAt (Euc n) p c := by
    rw [hlogz, smul_smul]
    norm_num
    exact (N.hball_log _ hpa _ hpc).2.2.2.1
  obtain ⟨_, hw_re, hw_half, hexp_w, _, _⟩ := N.hball_log _ hpu _ hpz
  have hduz : dist u z = N.LM.gnorm (chartAt (Euc n) p u)
      (N.LM.log (chartAt (Euc n) p u) (chartAt (Euc n) p z)) := by
    have h := N.dist_eq hpos hpu hpz
    rwa [(chartAt (Euc n) p).left_inv hu_src, (chartAt (Euc n) p).left_inv hz_src] at h
  have hw_small : N.LM.gnorm (chartAt (Euc n) p u)
      (N.LM.log (chartAt (Euc n) p u) (chartAt (Euc n) p z)) < N.ρ_0 := by linarith
  obtain ⟨_, _, _, _, _, hσ_rm⟩ := N.hball_exp _ hpu _ hw_small
  have hpu_rg : chartAt (Euc n) p u ∈ ball N.LM.a₀ N.r_g :=
    Metric.ball_subset_ball ((N.hrn_re.trans N.hre_rm).trans N.hrm_rg) hpu
  have hw_rg : N.LM.log (chartAt (Euc n) p u) (chartAt (Euc n) p z) ∈ ball (0 : Euc n) N.r_g :=
    Metric.ball_subset_ball (N.hre_rm.trans N.hrm_rg) hw_re
  obtain ⟨htgt_g, hU_g, _, _, _⟩ := N.hrg _ hpu_rg _ hw_rg
  let σ : ℝ → Euc n := N.LM.γExt (chartAt (Euc n) p u)
    (N.LM.log (chartAt (Euc n) p u) (chartAt (Euc n) p z))
  have hσ0 : σ 0 = chartAt (Euc n) p u := N.LM.γExt_zero _ _
  have hσ1 : σ 1 = chartAt (Euc n) p z := by
    simp only [σ]
    rw [N.LM.γExt_one htgt_g, hexp_w]
  have hσder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt σ (N.LM.ξExt (chartAt (Euc n) p u)
      (N.LM.log (chartAt (Euc n) p u) (chartAt (Euc n) p z)) s) s := fun s hs =>
    N.LM.γExt_hasDerivAt htgt_g hs
  have hσspeed : ∀ s ∈ Icc (0 : ℝ) 1, N.LM.gnorm (σ s) (N.LM.ξExt (chartAt (Euc n) p u)
      (N.LM.log (chartAt (Euc n) p u) (chartAt (Euc n) p z)) s) = dist u z := fun s hs => by
    rw [hduz]
    simp only [LocalMetric.gnorm, σ, N.LM.geod_const_speed htgt_g hU_g hs]
  have hσnear : ∀ s ∈ Icc (0 : ℝ) 1,
      dist ((chartAt (Euc n) p).symm (σ s)) u ≤ dist u z := fun s hs => by
    have h := N.dist_arc_le hpu hw_small (s := 0) (t := s) le_rfl hs.1 hs.2
    rw [N.LM.γExt_zero, (chartAt (Euc n) p).left_inv hu_src, sub_zero, ← hduz] at h
    rw [dist_comm]
    exact h.trans (mul_le_of_le_one_left dist_nonneg hs.2)
  have hσ_tgt : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ (chartAt (Euc n) p).target := fun s hs =>
    N.htgt (Metric.ball_subset_ball N.hrm_lt.le (hσ_rm s hs))
  have hσ_rn : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ ball N.LM.a₀ N.r_n := fun s hs => by
    have hnear : dist ((chartAt (Euc n) p).symm (σ s)) p < δ := by
      have := dist_triangle ((chartAt (Euc n) p).symm (σ s)) u p
      linarith [hσnear s hs]
    have h2 := (hδsub _ hnear).2
    rwa [(chartAt (Euc n) p).right_inv (hσ_tgt s hs)] at h2
  have hVs : ∀ s ∈ Icc (0 : ℝ) 1,
      N.LM.gnorm (chartAt (Euc n) p a) (N.LM.log (chartAt (Euc n) p a) (σ s))
        ≤ 3 * dist a b / 2 := fun s hs => by
    have h := N.dist_eq hpos hpa (hσ_rn s hs)
    rw [(chartAt (Euc n) p).left_inv ha_src] at h
    rw [← h]
    have := dist_triangle a u ((chartAt (Euc n) p).symm (σ s))
    rw [dist_comm u] at this
    linarith [hσnear s hs]
  let cf : ℝ → Euc n := fun s =>
    N.LM.exp (chartAt (Euc n) p a) ((2 : ℝ) • N.LM.log (chartAt (Euc n) p a) (σ s))
  have hTs : ∀ s : ℝ, ∃ v : Euc n, s ∈ Icc (0 : ℝ) 1 →
      (HasDerivAt cf v s ∧
        N.LM.gnorm (cf s) v ≤ 2 * Real.exp (C * (3 * dist a b / 2) ^ 2) * dist u z) := by
    intro s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · obtain ⟨T, hTd, hTb⟩ := hT _ hpa (σ s) (hσ_rn s hs) (by linarith [hVs s hs])
      refine ⟨T (N.LM.ξExt (chartAt (Euc n) p u)
        (N.LM.log (chartAt (Euc n) p u) (chartAt (Euc n) p z)) s), fun _ =>
          ⟨hTd.comp_hasDerivAt s (hσder s hs), ?_⟩⟩
      refine (hTb _).trans ?_
      rw [hσspeed s hs]
      have hg0 := N.LM.gnorm_nonneg (chartAt (Euc n) p a)
        (N.LM.log (chartAt (Euc n) p a) (σ s))
      have hsq : N.LM.gnorm (chartAt (Euc n) p a) (N.LM.log (chartAt (Euc n) p a) (σ s)) ^ 2
          ≤ (3 * dist a b / 2) ^ 2 := pow_le_pow_left₀ hg0 (hVs s hs) 2
      have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq hC.le)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp zero_le_two) dist_nonneg
    · exact ⟨0, fun h => absurd h hs⟩
  choose c' hc' using hTs
  have hballc : ∀ s ∈ Icc (0 : ℝ) 1, cf s ∈ ball N.LM.a₀ N.r_m := fun s hs => by
    refine (N.hball_exp _ hpa _ ?_).2.1
    rw [gnorm_smul, abs_of_pos two_pos]
    linarith [hVs s hs]
  have hfinal := N.dist_le_of_deriv (c := cf) (c' := c') (fun s hs => (hc' s hs).1) hballc
    (fun s hs => (hc' s hs).2)
  simp only [cf] at hfinal
  rw [hσ0, hσ1, hexpb, hexpc, (chartAt (Euc n) p).left_inv hb_src,
    (chartAt (Euc n) p).left_inv hc_src] at hfinal
  have e : C * (3 * dist a b / 2) ^ 2 = 9 / 4 * C * dist a b ^ 2 := by ring
  rw [e] at hfinal
  rw [dist_comm]
  exact hfinal

-- The doubling leaf: existence by geodesic extension in a normal chart, estimate from leaf 2.
lemma leaf_double_pt (n : ℕ) (M : Type*) [MetricSpace M] [Nonempty M] [CompleteSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, Coordinates n) ∞ (Coordinates n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, Coordinates n) x)]
    [IsRiemannianManifold 𝓘(ℝ, Coordinates n) M]
    (hn : HasNPCMidpoints M) (p : M) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ a : M, dist a p ≤ ρ → PDouble C ρ a := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · obtain ⟨ε, hε, hiso⟩ := dim_zero_isolated (X := M) p
    refine ⟨1, ε / 3, one_pos, by linarith, fun a ha b u z hab hau _ huz => ?_⟩
    have ha' : a = p := hiso a (by linarith)
    have hb' : b = p := hiso b (by
      have := dist_triangle b a p
      rw [dist_comm b a] at this
      linarith)
    have hab0 : dist a b = 0 := by rw [ha', hb', dist_self]
    have hu' : u = a := by
      rw [hab0, zero_div] at hau
      exact (dist_eq_zero.mp hau).symm
    have hz' : z = a := by
      rw [hab0, hu'] at huz
      exact (dist_eq_zero.mp (le_antisymm huz dist_nonneg)).symm
    refine ⟨a, ?_, ?_, ?_⟩
    · rw [hz', dist_self, zero_div]
    · rw [hz', dist_self, zero_div]
    · rw [hab0]
      positivity
  · obtain ⟨N⟩ := exists_nchart hpos (X := M) p
    obtain ⟨δ, hδ, hδsub⟩ := N.exists_delta
    obtain ⟨C, ρ₀, hC, hρ₀, hest⟩ := leaf_double_est_pt n hpos M hn p
    refine ⟨C, min ρ₀ (δ / 20), hC, lt_min hρ₀ (by linarith), fun a ha b u z hab hau hub huz => ?_⟩
    have hρδ : min ρ₀ (δ / 20) ≤ δ / 20 := min_le_right _ _
    have haz : dist a z ≤ dist a b / 2 + dist a b := by
      have := dist_triangle a u z
      linarith
    have hzp : dist z p < δ / 5 := by
      have := dist_triangle z a p
      rw [dist_comm z a] at this
      linarith
    obtain ⟨c, hc1, hc2⟩ := N.extend hpos hδsub a z (by linarith) hzp
    exact ⟨c, hc1, hc2,
      hest a (ha.trans (min_le_left _ _)) b u z c (hab.trans (min_le_left _ _)) hau hub huz hc1 hc2⟩

end Leaves

end OMA.W_mo_463476

open OMA.S_mo_463476 OMA.W_mo_463476 Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_463476.main := by
  intro n M _ _ _ _ _ _ _ _ hn F W hf hw
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Coordinates n) M
  let o := Classical.arbitrary M
  obtain ⟨B, hB⟩ := (hf.image (fun x => dist x o)).bddAbove
  let R := max B 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨C₁, ρ₁, hc₁, hρ₁, hmove⟩ := uniformize (closedBall_compact hn o (R + 2)) PTrans
    PTrans_mono (leaf_translate_pt n M hn)
  obtain ⟨C₂, ρ₂, hc₂, hρ₂, hpin⟩ := uniformize (closedBall_compact hn o (R + 1)) PDouble
    PDouble_mono (leaf_double_pt n M hn)
  let ρ := min (min ρ₁ ρ₂) 1
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) one_pos
  have hmove' := chain_translate hn o R C₁ ρ (min_le_right _ _)
    (fun x y m u hx _ hd =>
      hmove x (mem_closedBall.mpr hx) y m u
        (hd.trans ((min_le_left _ _).trans (min_le_left _ _))))
  exact barrier_loc hn o R C₁ C₂ ρ hR hc₁ hc₂ hρ hmove'
    (fun a b u z ha _ hd =>
      hpin a (mem_closedBall.mpr ha) b u z
        (hd.trans ((min_le_left _ _).trans (min_le_right _ _))))
    F W hf hw (fun x hx => (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _))
