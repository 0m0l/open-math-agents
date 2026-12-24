import OMAStatements.S_mo_348543

namespace OMA.S_mo_348543_Proof

open OMA.S_mo_348543 BoundedContinuousFunction Filter

private lemma shift_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : LinearOp X) : shiftOp T 0 = T.toFun := by
  simp [shiftOp]

private lemma onto_dense {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : LinearOp X) (lam : ℂ) (h : InResolventSet T lam) : InDResolventSet T lam :=
  ⟨h.1, h.2.1.range_eq.symm ▸ dense_univ, h.2.2⟩

private lemma closed_of_resolvent {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : LinearOp X) (h : ∃ lam : ℂ, InResolventSet T lam) : IsClosedOp T := by
  rcases h with ⟨lam, hinj, hsurj, C, _, hC⟩
  let S : T.dom →ₗ[ℂ] X := shiftOp T lam
  let e : T.dom ≃ₗ[ℂ] X := LinearEquiv.ofBijective S ⟨hinj, hsurj⟩
  let R₀ : X →ₗ[ℂ] X := T.dom.subtype.comp e.symm.toLinearMap
  have hR₀ (z : X) : ‖R₀ z‖ ≤ C * ‖z‖ := by
    have hz := hC (e.symm z)
    change ‖R₀ z‖ ≤ C * ‖e (e.symm z)‖ at hz
    rwa [e.apply_symm_apply] at hz
  let R : X →L[ℂ] X := R₀.mkContinuous C hR₀
  have hgraph : opGraph T = {p : X × X | R (p.2 - lam • p.1) = p.1} := by
    ext ⟨x, y⟩
    change (∃ h : x ∈ T.dom, T.toFun ⟨x, h⟩ = y) ↔ R (y - lam • x) = x
    constructor
    · rintro ⟨hx, hTx⟩
      have hs : e ⟨x, hx⟩ = y - lam • x := by
        change T.toFun ⟨x, hx⟩ - lam • x = y - lam • x
        rw [hTx]
      change (e.symm (y - lam • x) : X) = x
      rw [← hs, e.symm_apply_apply]
    · intro hr
      let u := e.symm (y - lam • x)
      have hu : (u : X) = x := hr
      have hx : x ∈ T.dom := hu ▸ u.2
      have he : u = ⟨x, hx⟩ := Subtype.ext hu
      have hs : e ⟨x, hx⟩ = y - lam • x := by
        rw [← he]
        exact e.apply_symm_apply _
      change T.toFun ⟨x, hx⟩ - lam • x = y - lam • x at hs
      exact ⟨hx, sub_left_inj.mp hs⟩
  rw [IsClosedOp, hgraph]
  exact isClosed_eq (R.continuous.comp (continuous_snd.sub (continuous_const.smul continuous_fst)))
    continuous_fst

private lemma resolvent_iff {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    (T : LinearOp X) (hclosed : IsClosedOp T) (lam : ℂ) :
    InResolventSet T lam ↔ InDResolventSet T lam := by
  refine ⟨onto_dense T lam, ?_⟩
  rintro ⟨hinj, hdense, C, hC₀, hC⟩
  refine ⟨hinj, fun y => ?_, C, hC₀, hC⟩
  let S : T.dom →ₗ[ℂ] X := shiftOp T lam
  have hy : y ∈ closure (Set.range S) := hdense y
  have hs : ∀ n : ℕ, ∃ x : T.dom, dist y (S x) < 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ :=
      Metric.mem_closure_iff.mp hy (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨x, hx⟩
  choose x hx using hs
  have hS : Tendsto (fun n => S (x n)) atTop (nhds y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm]
    calc
      dist y (S (x n)) < 1 / ((n : ℝ) + 1) := hx n
      _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
      _ < ε := hN
  have hc : CauchySeq (fun n => (x n : X)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpos : 0 < C + 1 := by linarith
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hS.cauchySeq (ε / (C + 1)) (div_pos hε hpos)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hC (x m - x n)
    change ‖((x m - x n : T.dom) : X)‖ ≤ C * ‖S (x m - x n)‖ at hd
    rw [Submodule.coe_sub, map_sub, ← dist_eq_norm, ← dist_eq_norm] at hd
    calc
      dist (x m : X) (x n : X) ≤ C * dist (S (x m)) (S (x n)) := hd
      _ ≤ (C + 1) * dist (S (x m)) (S (x n)) :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) hpos
      _ = ε := mul_div_cancel₀ _ hpos.ne'
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  have ht : Tendsto (fun n => T.toFun (x n)) atTop (nhds (y + lam • z)) := by
    have heq : (fun n => T.toFun (x n)) = fun n => S (x n) + lam • (x n : X) := by
      funext n
      change T.toFun (x n) = T.toFun (x n) - lam • (x n : X) + lam • (x n : X)
      rw [sub_add_cancel]
    rw [heq]
    exact hS.add (tendsto_const_nhds.smul hz)
  obtain ⟨hdom, hT⟩ : (z, y + lam • z) ∈ opGraph T :=
    hclosed.mem_of_tendsto (hz.prodMk_nhds ht) (Eventually.of_forall fun n => ⟨(x n).2, rfl⟩)
  refine ⟨⟨z, hdom⟩, ?_⟩
  change T.toFun ⟨z, hdom⟩ - lam • z = y
  rw [hT, add_sub_cancel_right]

private lemma closed_of_bounded {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : LinearOp X) (hdom : T.dom = ⊤)
    (hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : T.dom, ‖T.toFun x‖ ≤ M * ‖(x : X)‖) : IsClosedOp T := by
  rcases hbd with ⟨M, _, hM⟩
  have hmem (x : X) : x ∈ T.dom := hdom ▸ Submodule.mem_top
  let L₀ : X →ₗ[ℂ] X :=
    { toFun := fun x => T.toFun ⟨x, hmem x⟩
      map_add' := fun x y => T.toFun.map_add ⟨x, hmem x⟩ ⟨y, hmem y⟩
      map_smul' := fun c x => T.toFun.map_smul c ⟨x, hmem x⟩ }
  let L : X →L[ℂ] X := L₀.mkContinuous M fun x => hM ⟨x, hmem x⟩
  have hgraph : opGraph T = {p : X × X | L p.1 = p.2} := by
    ext ⟨x, y⟩
    change (∃ hx : x ∈ T.dom, T.toFun ⟨x, hx⟩ = y) ↔ T.toFun ⟨x, hmem x⟩ = y
    exact ⟨fun ⟨_, hy⟩ => hy, fun hy => ⟨hmem x, hy⟩⟩
  rw [IsClosedOp, hgraph]
  exact isClosed_eq (L.continuous.comp continuous_fst) continuous_snd

private lemma closed_closable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : LinearOp X) (h : IsClosedOp T) : IsClosableOp T := by
  intro y hy
  rw [h.closure_eq] at hy
  obtain ⟨h₀, hT⟩ := hy
  have hz : (⟨0, h₀⟩ : T.dom) = 0 := rfl
  rw [hz, map_zero] at hT
  exact hT.symm

private lemma c0_complete : CompleteSpace c0Space := by
  have hc : IsClosed (c0Space : Set (ℕ →ᵇ ℂ)) := by
    rw [← closure_subset_iff_isClosed]
    intro f hf
    change Tendsto f atTop (nhds 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (show Tendsto g atTop (nhds 0) from hg)
      (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    calc
      dist (f n) 0 ≤ dist (f n) (g n) + dist (g n) 0 := dist_triangle _ _ _
      _ ≤ dist f g + dist (g n) 0 := add_le_add (dist_coe_le_dist n) le_rfl
      _ < ε / 2 + ε / 2 := add_lt_add hfg (hN n hn)
      _ = ε := add_halves ε
  exact hc.completeSpace_coe

private noncomputable def finiteSeq (a : ℕ → ℂ) (N : ℕ) (hN : ∀ n, N ≤ n → a n = 0) :
    c00Submodule :=
  let B : ℝ := ∑ k ∈ Finset.range N, ‖a k‖
  ⟨⟨mkOfBound ⟨a, continuous_of_discreteTopology⟩ (2 * B) (by
      have hb (k : ℕ) : ‖a k‖ ≤ B := by
        by_cases hk : k < N
        · exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hk)
        · rw [hN k (by omega), norm_zero]
          exact Finset.sum_nonneg fun _ _ => norm_nonneg _
      intro m n
      calc
        dist (a m) (a n) ≤ ‖a m‖ + ‖a n‖ := dist_le_norm_add_norm _ _
        _ ≤ B + B := add_le_add (hb m) (hb n)
        _ = 2 * B := by ring),
    tendsto_atTop_of_eventually_const (i₀ := N) hN⟩, ⟨N, hN⟩⟩

private lemma c00_dense : Dense (c00Submodule : Set c0Space) := by
  rw [Metric.dense_iff]
  intro f ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp f.2 (ε / 2) (half_pos hε)
  let a (n : ℕ) := if n < N then f.1 n else 0
  let g := finiteSeq a N fun n hn => if_neg (by omega)
  refine ⟨g.1, ?_, g.2⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hb : ‖f - g.1‖ ≤ ε / 2 := by
    change ‖f.1 - g.1.1‖ ≤ ε / 2
    refine (BoundedContinuousFunction.norm_le (le_of_lt (half_pos hε))).2 fun n => ?_
    change ‖f.1 n - (if n < N then f.1 n else 0)‖ ≤ ε / 2
    split_ifs with h
    · simpa using (half_pos hε).le
    · rw [sub_zero]
      simpa only [dist_zero_right] using (hN n (by omega)).le
  exact hb.trans_lt (by linarith)

private lemma geometric_ne (n : ℕ) : ex2Vec.1 n ≠ 0 := by
  change Complex.ofReal ((1 / 2 : ℝ) ^ n) ≠ 0
  rw [ne_eq, Complex.ofReal_eq_zero]
  positivity

private lemma geometric_not_finite : ex2Vec ∉ c00Submodule := by
  rintro ⟨N, hN⟩
  exact geometric_ne N (hN N le_rfl)

private lemma ex1_props :
    InDResolventSet ex1Op 0 ∧ ¬ InResolventSet ex1Op 0 ∧
      ¬ IsClosedOp ex1Op ∧ IsClosableOp ex1Op := by
  have hr : Set.range ex1Op.toFun = (c00Submodule : Set c0Space) := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
  have hd : InDResolventSet ex1Op 0 := by
    unfold InDResolventSet
    rw [shift_zero, hr]
    exact ⟨Subtype.val_injective, c00_dense, 1, zero_le_one, fun x => by
      change ‖(x : c0Space)‖ ≤ 1 * ‖(x : c0Space)‖
      rw [one_mul]⟩
  have hn : ¬ InResolventSet ex1Op 0 := by
    intro h
    have hm : ex2Vec ∈ Set.range (shiftOp ex1Op 0) := h.2.1 ex2Vec
    rw [shift_zero, hr] at hm
    exact geometric_not_finite hm
  let : CompleteSpace c0Space := c0_complete
  refine ⟨hd, hn, fun hc => hn ((resolvent_iff ex1Op hc 0).2 hd), ?_⟩
  intro y hy
  have hsub : opGraph ex1Op ⊆ {p : c0Space × c0Space | p.1 = p.2} := by
    rintro ⟨x, z⟩ ⟨hx, hT⟩
    exact hT
  exact (show (0 : c0Space) = y from
    closure_minimal hsub (isClosed_eq continuous_fst continuous_snd) hy).symm

private lemma R_apply (g : c0Space) : ex2R g = g - g.1 0 • ex2Vec := rfl

private lemma R_finite_inj {g : c0Space} (hg : g ∈ c00Submodule) (hR : ex2R g = 0) :
    g = 0 := by
  have he : g = g.1 0 • ex2Vec := sub_eq_zero.mp ((R_apply g).symm.trans hR)
  obtain ⟨N, hN⟩ := hg
  have hmul : g.1 0 * ex2Vec.1 N = 0 := by
    rw [← hN N le_rfl]
    exact (congrArg (fun z : c0Space => z.1 N) he).symm
  rw [(mul_eq_zero.mp hmul).resolve_right (geometric_ne N), zero_smul] at he
  exact he

private lemma ex2_apply {g : c0Space} (hg : g ∈ c00Submodule) :
    (ex2R g, g) ∈ opGraph ex2Op := by
  have hx : ex2R g ∈ ex2Op.dom := Submodule.mem_map_of_mem hg
  refine ⟨hx, ?_⟩
  obtain ⟨hm, he⟩ := Classical.choose_spec hx
  change Classical.choose hx = g
  apply sub_eq_zero.mp
  apply R_finite_inj (c00Submodule.sub_mem hm hg)
  rw [map_sub, he, sub_self]

private lemma R_bound (g : c0Space) : ‖ex2R g‖ ≤ 2 * ‖g‖ := by
  have hvec : ‖ex2Vec‖ ≤ 1 := by
    change ‖ex2Vec.1‖ ≤ 1
    refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun n => ?_
    change ‖Complex.ofReal ((1 / 2 : ℝ) ^ n)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  rw [R_apply]
  calc
    ‖g - g.1 0 • ex2Vec‖ ≤ ‖g‖ + ‖g.1 0 • ex2Vec‖ := norm_sub_le _ _
    _ = ‖g‖ + ‖g.1 0‖ * ‖ex2Vec‖ := by rw [norm_smul]
    _ ≤ ‖g‖ + ‖g‖ * 1 := by
      gcongr
      exact norm_coe_le_norm g.1 0
    _ = 2 * ‖g‖ := by ring

private lemma ex2_props :
    InDResolventSet ex2Op 0 ∧ (∀ lam : ℂ, ¬ InResolventSet ex2Op lam) ∧
      ¬ IsClosedOp ex2Op ∧ ¬ IsClosableOp ex2Op := by
  have hre (x : ex2Op.dom) : ex2R (ex2Op.toFun x) = (x : c0Space) :=
    (Classical.choose_spec x.2).2
  have hd : InDResolventSet ex2Op 0 := by
    unfold InDResolventSet
    rw [shift_zero]
    refine ⟨?_, c00_dense.mono ?_, 2, by norm_num, ?_⟩
    · intro x y he
      exact Subtype.ext ((hre x).symm.trans ((congrArg ex2R he).trans (hre y)))
    · intro g hg
      obtain ⟨hx, hT⟩ := ex2_apply hg
      exact ⟨⟨ex2R g, hx⟩, hT⟩
    · intro x
      rw [← hre x]
      exact R_bound _
  have hn : ¬ IsClosableOp ex2Op := by
    intro h
    let R : c0Space →L[ℂ] c0Space := ex2R.mkContinuous 2 R_bound
    let F : c0Space → c0Space × c0Space := fun g => (R g, g)
    have hF : Continuous F := R.continuous.prodMk continuous_id
    have hs : (c00Submodule : Set c0Space) ⊆ F ⁻¹' closure (opGraph ex2Op) :=
      fun _ hg => subset_closure (ex2_apply hg)
    have hc := closure_minimal hs (isClosed_closure.preimage hF) (c00_dense ex2Vec)
    have hz : R ex2Vec = 0 := by
      change ex2R ex2Vec = 0
      have h₀ : ex2Vec.1 0 = 1 := by
        change Complex.ofReal ((1 / 2 : ℝ) ^ 0) = 1
        simp
      rw [R_apply, h₀, one_smul, sub_self]
    change (R ex2Vec, ex2Vec) ∈ closure (opGraph ex2Op) at hc
    rw [hz] at hc
    exact geometric_not_finite ((h ex2Vec hc).symm ▸ c00Submodule.zero_mem)
  have hc : ¬ IsClosedOp ex2Op := fun h => hn (closed_closable ex2Op h)
  exact ⟨hd, fun lam h => hc (closed_of_resolvent ex2Op ⟨lam, h⟩), hc, hn⟩

private lemma ex3_zero (x : ex3Op.dom) : (ex3Op.toFun x).1.1 0 = x.1.1.1 0 := rfl

private lemma ex3_succ (x : ex3Op.dom) (n : ℕ) :
    (ex3Op.toFun x).1.1 (n + 1) = x.1.1.1 (n + 1) - (1 / 2 : ℂ) * x.1.1.1 n := rfl

private lemma norm_half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num

private lemma ex3_bound (x : ex3Op.dom) : ‖ex3Op.toFun x‖ ≤ (3 / 2 : ℝ) * ‖x.1‖ := by
  let f := x.1.1.1
  change ‖(ex3Op.toFun x).1.1‖ ≤ (3 / 2 : ℝ) * ‖f‖
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun n => ?_
  cases n with
  | zero =>
    rw [ex3_zero]
    have h := norm_coe_le_norm f 0
    have h₀ : 0 ≤ ‖f‖ := norm_nonneg _
    change ‖f 0‖ ≤ (3 / 2 : ℝ) * ‖f‖
    linarith
  | succ k =>
    rw [ex3_succ]
    change ‖f (k + 1) - (1 / 2 : ℂ) * f k‖ ≤ (3 / 2 : ℝ) * ‖f‖
    have h₁ := norm_coe_le_norm f (k + 1)
    have h₂ := norm_coe_le_norm f k
    calc
      ‖f (k + 1) - (1 / 2 : ℂ) * f k‖ ≤ ‖f (k + 1)‖ + ‖(1 / 2 : ℂ) * f k‖ :=
        norm_sub_le _ _
      _ = ‖f (k + 1)‖ + (1 / 2 : ℝ) * ‖f k‖ := by rw [norm_mul, norm_half]
      _ ≤ (3 / 2 : ℝ) * ‖f‖ := by linarith

private lemma ex3_lower (x : ex3Op.dom) : ‖x.1‖ ≤ 2 * ‖ex3Op.toFun x‖ := by
  let f := x.1.1.1
  let g := (ex3Op.toFun x).1.1
  change ‖f‖ ≤ 2 * ‖g‖
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun n => ?_
  induction n with
  | zero =>
    have h : f 0 = g 0 := (ex3_zero x).symm
    rw [h]
    have h₁ := norm_coe_le_norm g 0
    have h₀ : 0 ≤ ‖g‖ := norm_nonneg _
    linarith
  | succ k ih =>
    have h : f (k + 1) = g (k + 1) + (1 / 2 : ℂ) * f k :=
      eq_add_of_sub_eq (ex3_succ x k).symm
    rw [h]
    have h₁ := norm_coe_le_norm g (k + 1)
    calc
      ‖g (k + 1) + (1 / 2 : ℂ) * f k‖ ≤ ‖g (k + 1)‖ + ‖(1 / 2 : ℂ) * f k‖ :=
        norm_add_le _ _
      _ = ‖g (k + 1)‖ + (1 / 2 : ℝ) * ‖f k‖ := by rw [norm_mul, norm_half]
      _ ≤ 2 * ‖g‖ := by linarith

private noncomputable def inverseSeq (y : ℕ → ℂ) : ℕ → ℂ
  | 0 => y 0
  | n + 1 => y (n + 1) + (1 / 2 : ℂ) * inverseSeq y n

private lemma ex3_dense : Dense (Set.range ex3Op.toFun) := by
  rw [Metric.dense_iff]
  intro y ε hε
  obtain ⟨N, hN⟩ := y.2
  let a := inverseSeq fun n => y.1.1 n
  have ha (m : ℕ) : a (N + m) = (1 / 2 : ℂ) ^ m * a N := by
    induction m with
    | zero => simp
    | succ k ih =>
      change y.1.1 (N + k + 1) + (1 / 2 : ℂ) * a (N + k) = _
      rw [hN (N + k + 1) (by omega), zero_add, ih, pow_succ', mul_assoc]
  have ht : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m * ‖a N‖) atTop (nhds 0) := by
    have hp : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hp.mul_const ‖a N‖
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp ht ε hε
  have hsmall : (1 / 2 : ℝ) ^ (m + 1) * ‖a N‖ < ε := by
    have he := hm (m + 1) (by omega)
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at he
    exact he
  let M := N + m + 1
  let b (n : ℕ) := if n < M then a n else 0
  let x : ex3Op.dom := ⟨finiteSeq b M (fun n hn => if_neg (by omega)), Submodule.mem_top⟩
  have hx (n : ℕ) : x.1.1.1 n = b n := rfl
  refine ⟨ex3Op.toFun x, ?_, x, rfl⟩
  rw [Metric.mem_ball]
  change dist (ex3Op.toFun x).1.1 y.1.1 < ε
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (by positivity)).2 fun n => ?_) hsmall
  change ‖(ex3Op.toFun x).1.1 n - y.1.1 n‖ ≤ _
  cases n with
  | zero =>
    rw [ex3_zero, hx]
    have hb : b 0 = y.1.1 0 := if_pos (by omega)
    rw [hb, sub_self, norm_zero]
    positivity
  | succ k =>
    rw [ex3_succ, hx, hx]
    by_cases hk : k + 1 < M
    · have h₁ : b (k + 1) = a (k + 1) := if_pos hk
      have h₂ : b k = a k := if_pos (by omega)
      have hs : a (k + 1) = y.1.1 (k + 1) + (1 / 2 : ℂ) * a k := rfl
      rw [h₁, h₂, hs, add_sub_cancel_right, sub_self, norm_zero]
      positivity
    · have h₁ : b (k + 1) = 0 := if_neg hk
      rw [h₁, hN (k + 1) (by omega)]
      by_cases he : k + 1 = M
      · have hk' : k = N + m := by omega
        have h₂ : b k = a (N + m) := by
          rw [hk']
          exact if_pos (by omega)
        rw [h₂, zero_sub, sub_zero, norm_neg, norm_mul, ha m, norm_mul, norm_pow,
          norm_half, ← mul_assoc, ← pow_succ']
      · have h₂ : b k = 0 := if_neg (by omega)
        rw [h₂, mul_zero, sub_zero, sub_zero, norm_zero]
        positivity

private lemma ex3_not_onto : ¬ Function.Surjective ex3Op.toFun := by
  intro h
  let δ : c00Submodule :=
    finiteSeq (fun n => if n = 0 then 1 else 0) 1 (fun n hn => if_neg (by omega))
  obtain ⟨x, hx⟩ := h δ
  have hp (n : ℕ) : x.1.1.1 n = (1 / 2 : ℂ) ^ n := by
    induction n with
    | zero =>
      rw [← ex3_zero x, hx]
      change (if (0 : ℕ) = 0 then (1 : ℂ) else 0) = (1 / 2 : ℂ) ^ 0
      simp
    | succ k ih =>
      have hs := congrArg (fun z : c00Submodule => z.1.1 (k + 1)) hx
      have hδ : δ.1.1 (k + 1) = 0 := by
        change (if k + 1 = 0 then (1 : ℂ) else 0) = 0
        exact if_neg (by omega)
      change (ex3Op.toFun x).1.1 (k + 1) = δ.1.1 (k + 1) at hs
      rw [ex3_succ, hδ, ih] at hs
      rw [sub_eq_zero.mp hs, pow_succ']
  obtain ⟨N, hN⟩ := x.1.2
  exact pow_ne_zero N (by norm_num : (1 / 2 : ℂ) ≠ 0) ((hp N).symm.trans (hN N le_rfl))

private lemma ex3_props :
    ex3Op.dom = ⊤ ∧
      (∃ M : ℝ, 0 ≤ M ∧ ∀ x : ex3Op.dom, ‖ex3Op.toFun x‖ ≤ M * ‖(x : c00Submodule)‖) ∧
      IsClosedOp ex3Op ∧ InDResolventSet ex3Op 0 ∧ ¬ InResolventSet ex3Op 0 := by
  have hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ex3Op.dom, ‖ex3Op.toFun x‖ ≤ M * ‖(x : c00Submodule)‖ :=
    ⟨3 / 2, by norm_num, ex3_bound⟩
  refine ⟨rfl, hb, closed_of_bounded ex3Op rfl hb, ?_, ?_⟩
  · unfold InDResolventSet
    rw [shift_zero]
    refine ⟨?_, ex3_dense, 2, by norm_num, ex3_lower⟩
    intro x y he
    have hz : ex3Op.toFun (x - y) = 0 := by rw [map_sub, he, sub_self]
    have hl := ex3_lower (x - y)
    have hz' : ‖ex3Op.toFun (x - y)‖ = 0 := by
      rw [hz]
      change ‖(0 : ℕ →ᵇ ℂ)‖ = 0
      exact norm_zero
    rw [hz', mul_zero] at hl
    apply sub_eq_zero.mp
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change (x - y).1.1.1 = (0 : ℕ →ᵇ ℂ)
    change ‖(x - y).1.1.1‖ ≤ (0 : ℝ) at hl
    exact norm_le_zero_iff.mp hl
  · intro h
    apply ex3_not_onto
    simpa only [shift_zero] using h.2.1

end OMA.S_mo_348543_Proof

open OMA.S_mo_348543_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_348543.main := by
  refine ⟨?_, ?_, ?_, ?_, ⟨c0_complete, ex1_props, ex2_props⟩, ex3_props⟩
  · intro X _ _ T lam h
    exact onto_dense T lam h
  · intro X _ _ T h
    exact closed_of_resolvent T h
  · intro X _ _ _ T hc lam
    exact resolvent_iff T hc lam
  · intro X _ _ _ T hdom hb
    have hc := closed_of_bounded T hdom hb
    exact ⟨hc, resolvent_iff T hc⟩
