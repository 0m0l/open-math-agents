import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H1)
-- Credit: @Stratkoss

/-!
# Exact Dual Farkas Static-Equilibrium Stress Theorem (`Erdos99.erdos_99.R3.H3.R1.H2.R2.H2.R1.H1`)

Credit: `@Stratkoss`

Proves `OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1.H1`: any finite planar point set `A` with
`D = diam(A) > 1` satisfying primal first-order rigidity on the non-isolated unit core admits
symmetric non-negative compressive unit-edge weights `omega` and diametral tension weights `lam`,
normalized to `sum_{p, q in A} lam(p, q) = 1`, in exact static equilibrium at every vertex
`sum_{q in A} omega(p, q) (p - q) = sum_{q in A} lam(p, q) (p - q)`, and satisfying the exact
Virial identity `sum_{p, q in A} omega(p, q) = D^2`.

Proof strategy (zero Hahn-Banach, zero Caratheodory):
1. Let `U` be the ordered unit pairs and `W` the ordered non-isolated diametral pairs in `A x A`.
   Primal rigidity applied to `v = 0` ensures both `W` and `U` are nonempty.
2. Consider the compact convex product of simplices
   `S = {(x, y) in R^U x R^W | x >= 0, sum x = D^2, y >= 0, sum y = 1}`
   and minimize the quadratic residual `Phi(x, y) = sum_{p in A} ||F(x, y)(p)||^2` over `S`,
   where `F(x, y)` is the net force field at every vertex.
3. If `Phi(x0, y0) = 0`, symmetrizing `(x0, y0)` immediately yields `(omega, lam)` with exact
   static equilibrium and Virial identity `sum omega = D^2`.
4. If `Phi(x0, y0) > 0`, first-order optimality on the convex set `S` gives
   `D^2 * <e.1 - e.2, F0(e.1) - F0(e.2)> - <d.1 - d.2, F0(d.1) - F0(d.2)> >= Phi(x0, y0) > 0`
   for all `e in U` and `d in W`. Letting `m = min_{e in U} <e.1 - e.2, F0(e.1) - F0(e.2)>` and
   shifting `v(p) = F0(p) - m * p` gives `<p - q, v(p) - v(q)> >= 0` on every unit edge and
   `<p - q, v(p) - v(q)> <= -Phi(x0, y0) < 0` on every non-isolated diametral pair, contradicting
   primal first-order rigidity.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1.H1 := by
  classical
  intro A hD_gt1 hprimal
  let D : ℝ := diam (A : Set ℝ²)
  have hD_pos : 0 < D := lt_trans zero_lt_one hD_gt1
  have hD2_pos : 0 < D ^ 2 := sq_pos_of_pos hD_pos
  let U : Finset (ℝ² × ℝ²) := (A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)
  let W : Finset (ℝ² × ℝ²) := (A ×ˢ A).filter (fun z =>
    dist z.1 z.2 = D ∧ (∃ u ∈ A, dist z.1 u = 1) ∧ (∃ w ∈ A, dist z.2 w = 1))
  have hW_ne : W.Nonempty := by
    obtain ⟨p0, hp0, q0, hq0, hp0u, hq0w, hpq0, _⟩ :=
      hprimal (fun _ => 0) (fun p _ q _ _ => by simp)
    exact ⟨(p0, q0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp0, hq0⟩, hpq0, hp0u, hq0w⟩⟩
  have hU_ne : U.Nonempty := by
    obtain ⟨⟨p0, q0⟩, hmem⟩ := hW_ne
    obtain ⟨hpq_prod, _, ⟨u0, hu0, hpu0⟩, _⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hp0, _⟩ := Finset.mem_product.mp hpq_prod
    exact ⟨(p0, u0), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp0, hu0⟩, hpu0⟩⟩
  let g : ℝ² → ℝ² → ℝ² → ℝ² := fun a b p =>
    (if a = p then a - b else 0) + (if b = p then b - a else 0)
  have hg_inner : ∀ a ∈ A, ∀ b ∈ A, ∀ v : ℝ² → ℝ²,
      ∑ p ∈ A, ⟪g a b p, v p⟫_ℝ = ⟪a - b, v a - v b⟫_ℝ := by
    intro a ha b hb v
    have hsplit : ∀ p ∈ A, ⟪g a b p, v p⟫_ℝ =
        (if a = p then ⟪a - b, v p⟫_ℝ else 0) + (if b = p then ⟪b - a, v p⟫_ℝ else 0) := by
      intro p _
      dsimp only [g]
      rw [inner_add_left]
      by_cases hap : a = p <;> by_cases hbp : b = p <;> simp [hap, hbp]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq A a,
      Finset.sum_ite_eq A b, if_pos ha, if_pos hb]
    rw [show b - a = -(a - b) by abel, inner_neg_left, inner_sub_right]
    ring
  let F : ((U → ℝ) × (W → ℝ)) → ℝ² → ℝ² := fun x p =>
    (∑ e : U, x.1 e • g e.1.1 e.1.2 p) - (∑ d : W, x.2 d • g d.1.1 d.1.2 p)
  have hF_inner : ∀ (x : (U → ℝ) × (W → ℝ)) (v : ℝ² → ℝ²),
      ∑ p ∈ A, ⟪F x p, v p⟫_ℝ =
        (∑ e : U, x.1 e * ⟪e.1.1 - e.1.2, v e.1.1 - v e.1.2⟫_ℝ) -
        (∑ d : W, x.2 d * ⟪d.1.1 - d.1.2, v d.1.1 - v d.1.2⟫_ℝ) := by
    intro x v
    have hterm : ∀ p ∈ A, ⟪F x p, v p⟫_ℝ =
        (∑ e : U, x.1 e * ⟪g e.1.1 e.1.2 p, v p⟫_ℝ) -
        (∑ d : W, x.2 d * ⟪g d.1.1 d.1.2 p, v p⟫_ℝ) := by
      intro p _
      dsimp only [F]
      rw [inner_sub_left, sum_inner, sum_inner]
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_; rw [inner_smul_left]; simp
      · refine Finset.sum_congr rfl fun d _ => ?_; rw [inner_smul_left]; simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_sum]
      obtain ⟨he_prod, _⟩ := Finset.mem_filter.mp e.2
      obtain ⟨he1, he2⟩ := Finset.mem_product.mp he_prod
      rw [hg_inner e.1.1 he1 e.1.2 he2 v]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum]
      obtain ⟨hd_prod, _⟩ := Finset.mem_filter.mp d.2
      obtain ⟨hd1, hd2⟩ := Finset.mem_product.mp hd_prod
      rw [hg_inner d.1.1 hd1 d.1.2 hd2 v]
  let S : Set ((U → ℝ) × (W → ℝ)) :=
    {x | (∀ e, 0 ≤ x.1 e) ∧ (∑ e : U, x.1 e = D ^ 2) ∧
         (∀ d, 0 ≤ x.2 d) ∧ (∑ d : W, x.2 d = 1)}
  have hS_compact : IsCompact S := by
    let B1 : Set (U → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (D ^ 2))
    let B2 : Set (W → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
    have hB_compact : IsCompact (B1 ×ˢ B2) :=
      (isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hS_sub : S ⊆ B1 ×ˢ B2 := by
      intro x hx
      refine ⟨fun e _ => ⟨hx.1 e, ?_⟩, fun d _ => ⟨hx.2.2.1 d, ?_⟩⟩
      · calc x.1 e ≤ ∑ e' : U, x.1 e' :=
              Finset.single_le_sum (fun e' _ => hx.1 e') (Finset.mem_univ e)
          _ = D ^ 2 := hx.2.1
      · calc x.2 d ≤ ∑ d' : W, x.2 d' :=
              Finset.single_le_sum (fun d' _ => hx.2.2.1 d') (Finset.mem_univ d)
          _ = 1 := hx.2.2.2
    have hS_closed : IsClosed S := by
      have h1 : IsClosed {x : (U → ℝ) × (W → ℝ) | ∀ e, 0 ≤ x.1 e} := by
        simpa only [Set.setOf_forall] using isClosed_iInter fun e : U =>
          isClosed_le continuous_const (show Continuous (fun x : (U → ℝ) × (W → ℝ) => x.1 e) by fun_prop)
      have h2 : IsClosed {x : (U → ℝ) × (W → ℝ) | ∑ e : U, x.1 e = D ^ 2} :=
        isClosed_eq (continuous_finset_sum _ fun e _ =>
          show Continuous (fun x : (U → ℝ) × (W → ℝ) => x.1 e) by fun_prop) continuous_const
      have h3 : IsClosed {x : (U → ℝ) × (W → ℝ) | ∀ d, 0 ≤ x.2 d} := by
        simpa only [Set.setOf_forall] using isClosed_iInter fun d : W =>
          isClosed_le continuous_const (show Continuous (fun x : (U → ℝ) × (W → ℝ) => x.2 d) by fun_prop)
      have h4 : IsClosed {x : (U → ℝ) × (W → ℝ) | ∑ d : W, x.2 d = 1} :=
        isClosed_eq (continuous_finset_sum _ fun d _ =>
          show Continuous (fun x : (U → ℝ) × (W → ℝ) => x.2 d) by fun_prop) continuous_const
      exact h1.inter (h2.inter (h3.inter h4))
    exact hB_compact.of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := by
    obtain ⟨e0, he0⟩ := hU_ne
    obtain ⟨d0, hd0⟩ := hW_ne
    let x1 : U → ℝ := fun e => if e = ⟨e0, he0⟩ then D ^ 2 else 0
    let x2 : W → ℝ := fun d => if d = ⟨d0, hd0⟩ then 1 else 0
    refine ⟨(x1, x2), ?_, ?_, ?_, ?_⟩
    · intro e; dsimp only [x1]; split_ifs <;> linarith
    · dsimp only [x1]; simp
    · intro d; dsimp only [x2]; split_ifs <;> norm_num
    · dsimp only [x2]; simp
  let Φ : ((U → ℝ) × (W → ℝ)) → ℝ := fun x => ∑ p ∈ A, ‖F x p‖ ^ 2
  have hΦ_cont : Continuous Φ := by
    refine continuous_finset_sum _ fun p _ => ?_
    refine Continuous.pow (Continuous.norm ?_) 2
    dsimp only [F]
    refine Continuous.sub ?_ ?_
    · exact continuous_finset_sum _ fun e _ =>
        ((continuous_apply e).comp continuous_fst).smul continuous_const
    · exact continuous_finset_sum _ fun d _ =>
        ((continuous_apply d).comp continuous_snd).smul continuous_const
  obtain ⟨x0, hx0S, hx0_min⟩ := hS_compact.exists_isMinOn hS_ne hΦ_cont.continuousOn
  have hΦ0_nonneg : 0 ≤ Φ x0 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hΦ0_eq_zero : Φ x0 = 0 := by
    by_contra hne0
    have hΦ0_pos : 0 < Φ x0 := lt_of_le_of_ne hΦ0_nonneg (Ne.symm hne0)
    have hproj : ∀ x ∈ S, Φ x0 ≤ ∑ p ∈ A, ⟪F x0 p, F x p⟫_ℝ := by
      intro x hxS
      by_contra! hlt
      let B_val : ℝ := ∑ p ∈ A, ⟪F x0 p, F x p - F x0 p⟫_ℝ
      let A_val : ℝ := ∑ p ∈ A, ‖F x p - F x0 p‖ ^ 2
      have hB_neg : B_val < 0 := by
        have hrew : B_val = (∑ p ∈ A, ⟪F x0 p, F x p⟫_ℝ) - Φ x0 := by
          dsimp only [B_val, Φ]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [inner_sub_right, real_inner_self_eq_norm_sq]
        linarith
      have hA_nonneg : 0 ≤ A_val := Finset.sum_nonneg fun p _ => sq_nonneg _
      let t : ℝ := min 1 ((-B_val) / (A_val + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le_frac : t ≤ (-B_val) / (A_val + 1) := min_le_right _ _
      let xt : (U → ℝ) × (W → ℝ) :=
        (fun e => (1 - t) * x0.1 e + t * x.1 e, fun d => (1 - t) * x0.2 d + t * x.2 d)
      have hxt_mem : xt ∈ S := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro e; exact add_nonneg (mul_nonneg (by linarith) (hx0S.1 e)) (mul_nonneg ht_pos.le (hxS.1 e))
        · dsimp only [xt]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx0S.2.1, hxS.2.1]
          ring
        · intro d; exact add_nonneg (mul_nonneg (by linarith) (hx0S.2.2.1 d)) (mul_nonneg ht_pos.le (hxS.2.2.1 d))
        · dsimp only [xt]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx0S.2.2.2, hxS.2.2.2]
          ring
      have hF_lin : ∀ p, F xt p = F x0 p + t • (F x p - F x0 p) := by
        intro p
        dsimp only [F, xt]
        have hs1 : ∑ e : U, ((1 - t) * x0.1 e + t * x.1 e) • g e.1.1 e.1.2 p =
            (1 - t) • (∑ e : U, x0.1 e • g e.1.1 e.1.2 p) +
            t • (∑ e : U, x.1 e • g e.1.1 e.1.2 p) := by
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [add_smul, mul_smul, mul_smul]
        have hs2 : ∑ d : W, ((1 - t) * x0.2 d + t * x.2 d) • g d.1.1 d.1.2 p =
            (1 - t) • (∑ d : W, x0.2 d • g d.1.1 d.1.2 p) +
            t • (∑ d : W, x.2 d • g d.1.1 d.1.2 p) := by
          rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [add_smul, mul_smul, mul_smul]
        simp only [hs1, hs2, sub_smul, one_smul, smul_sub]
        abel
      have hΦ_exp : Φ xt = Φ x0 + 2 * t * B_val + t ^ 2 * A_val := by
        dsimp only [Φ, B_val, A_val]
        have hterm : ∀ p ∈ A, ‖F xt p‖ ^ 2 =
            ‖F x0 p‖ ^ 2 + 2 * t * ⟪F x0 p, F x p - F x0 p⟫_ℝ + t ^ 2 * ‖F x p - F x0 p‖ ^ 2 := by
          intro p _
          rw [hF_lin p, norm_add_sq_real, inner_smul_right, norm_smul,
            Real.norm_of_nonneg ht_pos.le, mul_pow]
          ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      have hmin_le : Φ x0 ≤ Φ xt := hx0_min hxt_mem
      have htA : t * A_val ≤ -B_val := by
        have h1 : t * (A_val + 1) ≤ -B_val := (le_div_iff₀ (by linarith)).mp ht_le_frac
        nlinarith
      nlinarith
    have hpair_bd : ∀ e : U, ∀ d : W,
        Φ x0 ≤ D ^ 2 * ⟪e.1.1 - e.1.2, F x0 e.1.1 - F x0 e.1.2⟫_ℝ -
          ⟪d.1.1 - d.1.2, F x0 d.1.1 - F x0 d.1.2⟫_ℝ := by
      intro e d
      let xed : (U → ℝ) × (W → ℝ) :=
        (fun e' => if e' = e then D ^ 2 else 0, fun d' => if d' = d then 1 else 0)
      have hxed_mem : xed ∈ S := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro e'; dsimp only [xed]; split_ifs <;> linarith
        · dsimp only [xed]; simp
        · intro d'; dsimp only [xed]; split_ifs <;> norm_num
        · dsimp only [xed]; simp
      have hp := hproj xed hxed_mem
      have hcomm : ∑ p ∈ A, ⟪F x0 p, F xed p⟫_ℝ = ∑ p ∈ A, ⟪F xed p, F x0 p⟫_ℝ :=
        Finset.sum_congr rfl fun p _ => real_inner_comm _ _
      rw [hcomm, hF_inner xed (F x0)] at hp
      have hs1 : ∑ e' : U, xed.1 e' * ⟪e'.1.1 - e'.1.2, F x0 e'.1.1 - F x0 e'.1.2⟫_ℝ =
          D ^ 2 * ⟪e.1.1 - e.1.2, F x0 e.1.1 - F x0 e.1.2⟫_ℝ := by
        dsimp only [xed]
        simp
      have hs2 : ∑ d' : W, xed.2 d' * ⟪d'.1.1 - d'.1.2, F x0 d'.1.1 - F x0 d'.1.2⟫_ℝ =
          ⟪d.1.1 - d.1.2, F x0 d.1.1 - F x0 d.1.2⟫_ℝ := by
        dsimp only [xed]
        simp
      rw [hs1, hs2] at hp
      exact hp
    let valU : ℝ² × ℝ² → ℝ := fun z => ⟪z.1 - z.2, F x0 z.1 - F x0 z.2⟫_ℝ
    obtain ⟨e_min, he_min, hminU⟩ := Finset.exists_min_image U valU hU_ne
    let m : ℝ := valU e_min
    let v : ℝ² → ℝ² := fun p => F x0 p - m • p
    have hv_unit : ∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ := by
      intro p hp q hq hpq
      have hmem : (p, q) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
      have hle : m ≤ valU (p, q) := hminU (p, q) hmem
      have hdiff : v p - v q = (F x0 p - F x0 q) - m • (p - q) := by
        dsimp only [v]; rw [smul_sub]; abel
      rw [hdiff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm, hpq]
      change m ≤ ⟪p - q, F x0 p - F x0 q⟫_ℝ at hle
      nlinarith
    obtain ⟨p, hp, q, hq, hpu, hqw, hpqD, hge⟩ := hprimal v hv_unit
    have hd_mem : (p, q) ∈ W :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpqD, hpu, hqw⟩
    have hbd := hpair_bd ⟨e_min, he_min⟩ ⟨(p, q), hd_mem⟩
    have hdiff : v p - v q = (F x0 p - F x0 q) - m • (p - q) := by
      dsimp only [v]; rw [smul_sub]; abel
    rw [hdiff, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      ← dist_eq_norm, hpqD] at hge
    change Φ x0 ≤ D ^ 2 * m - ⟪p - q, F x0 p - F x0 q⟫_ℝ at hbd
    linarith
  have hF0_zero : ∀ p ∈ A, F x0 p = 0 := by
    intro p hp
    have hsq0 : ‖F x0 p‖ ^ 2 = 0 := by
      have hle := Finset.single_le_sum (f := fun q => ‖F x0 q‖ ^ 2)
        (fun q _ => sq_nonneg _) hp
      have hge : 0 ≤ ‖F x0 p‖ ^ 2 := sq_nonneg _
      change ∑ q ∈ A, ‖F x0 q‖ ^ 2 = 0 at hΦ0_eq_zero
      linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  let ω : ℝ² → ℝ² → ℝ := fun p q =>
    ((if h : (p, q) ∈ U then x0.1 ⟨(p, q), h⟩ else 0) +
     (if h : (q, p) ∈ U then x0.1 ⟨(q, p), h⟩ else 0)) / 2
  let lam : ℝ² → ℝ² → ℝ := fun p q =>
    ((if h : (p, q) ∈ W then x0.2 ⟨(p, q), h⟩ else 0) +
     (if h : (q, p) ∈ W then x0.2 ⟨(q, p), h⟩ else 0)) / 2
  have hω_nonneg_symm : ∀ p q, 0 ≤ ω p q ∧ ω p q = ω q p := by
    intro p q
    refine ⟨?_, ?_⟩
    · dsimp only [ω]
      have h1 : 0 ≤ if h : (p, q) ∈ U then x0.1 ⟨(p, q), h⟩ else 0 := by
        split_ifs with h
        · exact hx0S.1 ⟨(p, q), h⟩
        · exact le_rfl
      have h2 : 0 ≤ if h : (q, p) ∈ U then x0.1 ⟨(q, p), h⟩ else 0 := by
        split_ifs with h
        · exact hx0S.1 ⟨(q, p), h⟩
        · exact le_rfl
      linarith
    · dsimp only [ω]; ring
  have hlam_nonneg_symm : ∀ p q, 0 ≤ lam p q ∧ lam p q = lam q p := by
    intro p q
    refine ⟨?_, ?_⟩
    · dsimp only [lam]
      have h1 : 0 ≤ if h : (p, q) ∈ W then x0.2 ⟨(p, q), h⟩ else 0 := by
        split_ifs with h
        · exact hx0S.2.2.1 ⟨(p, q), h⟩
        · exact le_rfl
      have h2 : 0 ≤ if h : (q, p) ∈ W then x0.2 ⟨(q, p), h⟩ else 0 := by
        split_ifs with h
        · exact hx0S.2.2.1 ⟨(q, p), h⟩
        · exact le_rfl
      linarith
    · dsimp only [lam]; ring
  have hω_supp : ∀ p ∈ A, ∀ q ∈ A, ω p q ≠ 0 → dist p q = 1 := by
    intro p _ q _ hne
    by_contra hne1
    have hnot1 : (p, q) ∉ U := fun h => hne1 (Finset.mem_filter.mp h).2
    have hnot2 : (q, p) ∉ U := fun h => hne1 (by rw [dist_comm]; exact (Finset.mem_filter.mp h).2)
    apply hne
    simp [ω, hnot1, hnot2]
  have hlam_supp : ∀ p ∈ A, ∀ q ∈ A, lam p q ≠ 0 →
      dist p q = D ∧ (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1) := by
    intro p _ q _ hne
    by_cases h1 : (p, q) ∈ W
    · exact (Finset.mem_filter.mp h1).2
    · by_cases h2 : (q, p) ∈ W
      · obtain ⟨hqpD, hqu, hpw⟩ := (Finset.mem_filter.mp h2).2
        exact ⟨by rw [dist_comm]; exact hqpD, hpw, hqu⟩
      · exfalso; apply hne; simp [lam, h1, h2]
  have hsum_dir : ∀ (T : Finset (ℝ² × ℝ²)) (hT : T ⊆ A ×ˢ A) (f : T → ℝ),
      ∑ p ∈ A, ∑ q ∈ A, (if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) = ∑ e : T, f e := by
    intro T hT f
    rw [← Finset.sum_product']
    have hsub : ∑ z ∈ A ×ˢ A, (if h : z ∈ T then f ⟨z, h⟩ else 0) =
        ∑ z ∈ T, (if h : z ∈ T then f ⟨z, h⟩ else 0) := by
      refine (Finset.sum_subset hT ?_).symm
      intro z _ hzT
      simp [hzT]
    change (∑ z ∈ A ×ˢ A, if h : z ∈ T then f ⟨z, h⟩ else 0) = ∑ e : T, f e
    rw [hsub, ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [e.2]
  have hsum_rev : ∀ (T : Finset (ℝ² × ℝ²)) (hT : T ⊆ A ×ˢ A) (f : T → ℝ),
      ∑ p ∈ A, ∑ q ∈ A, (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0) = ∑ e : T, f e := by
    intro T hT f
    rw [Finset.sum_comm]
    exact hsum_dir T hT f
  have hlam_sum : ∑ p ∈ A, ∑ q ∈ A, lam p q = 1 := by
    dsimp only [lam]
    have hdiv : ∀ p ∈ A, ∑ q ∈ A,
        ((if h : (p, q) ∈ W then x0.2 ⟨(p, q), h⟩ else 0) +
         (if h : (q, p) ∈ W then x0.2 ⟨(q, p), h⟩ else 0)) / 2 =
        ((∑ q ∈ A, (if h : (p, q) ∈ W then x0.2 ⟨(p, q), h⟩ else 0)) +
         (∑ q ∈ A, (if h : (q, p) ∈ W then x0.2 ⟨(q, p), h⟩ else 0))) / 2 := by
      intro p _; rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hdiv, ← Finset.sum_div, Finset.sum_add_distrib,
      hsum_dir W (Finset.filter_subset _ _) x0.2,
      hsum_rev W (Finset.filter_subset _ _) x0.2, hx0S.2.2.2]
    norm_num
  have hω_sum : ∑ p ∈ A, ∑ q ∈ A, ω p q = D ^ 2 := by
    dsimp only [ω]
    have hdiv : ∀ p ∈ A, ∑ q ∈ A,
        ((if h : (p, q) ∈ U then x0.1 ⟨(p, q), h⟩ else 0) +
         (if h : (q, p) ∈ U then x0.1 ⟨(q, p), h⟩ else 0)) / 2 =
        ((∑ q ∈ A, (if h : (p, q) ∈ U then x0.1 ⟨(p, q), h⟩ else 0)) +
         (∑ q ∈ A, (if h : (q, p) ∈ U then x0.1 ⟨(q, p), h⟩ else 0))) / 2 := by
      intro p _; rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hdiv, ← Finset.sum_div, Finset.sum_add_distrib,
      hsum_dir U (Finset.filter_subset _ _) x0.1,
      hsum_rev U (Finset.filter_subset _ _) x0.1, hx0S.2.1]
    ring
  have hvec_id : ∀ (T : Finset (ℝ² × ℝ²)) (hT : T ⊆ A ×ˢ A) (f : T → ℝ) (p : ℝ²), p ∈ A →
      ∑ q ∈ A, (((if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) +
        (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0)) / 2) • (p - q) =
      ((1 : ℝ) / 2) • ∑ e : T, f e • g e.1.1 e.1.2 p := by
    intro T hT f p hp
    have hsplit : ∀ q ∈ A,
        (((if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) +
          (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0)) / 2) • (p - q) =
        ((1 : ℝ) / 2) • ((if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) • (p - q) +
          (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0) • (p - q)) := by
      intro q _
      rw [div_eq_mul_inv, mul_comm, mul_smul, add_smul]
      congr 1; ring
    rw [Finset.sum_congr rfl hsplit, ← Finset.smul_sum, Finset.sum_add_distrib]
    congr 1
    have h1 : ∑ q ∈ A, (if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) • (p - q) =
        ∑ e : T, f e • (if e.1.1 = p then e.1.1 - e.1.2 else 0) := by
      have hlhs : ∑ q ∈ A, (if h : (p, q) ∈ T then f ⟨(p, q), h⟩ else 0) • (p - q) =
          ∑ x ∈ A, ∑ q ∈ A,
            if x = p then (if h : (x, q) ∈ T then f ⟨(x, q), h⟩ • (x - q) else 0) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_ite_eq' A p, if_pos hp]
        split_ifs <;> simp
      rw [hlhs, ← Finset.sum_product']
      have hsub : ∑ z ∈ A ×ˢ A,
            (if z.1 = p then (if h : z ∈ T then f ⟨z, h⟩ • (z.1 - z.2) else 0) else 0) =
          ∑ z ∈ T,
            (if z.1 = p then (if h : z ∈ T then f ⟨z, h⟩ • (z.1 - z.2) else 0) else 0) := by
        refine (Finset.sum_subset hT ?_).symm
        intro z _ hzT
        simp [hzT]
      rw [hsub, ← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : e.1.1 = p <;> simp [h, e.2]
    have h2 : ∑ q ∈ A, (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0) • (p - q) =
        ∑ e : T, f e • (if e.1.2 = p then e.1.2 - e.1.1 else 0) := by
      have hlhs : ∑ q ∈ A, (if h : (q, p) ∈ T then f ⟨(q, p), h⟩ else 0) • (p - q) =
          ∑ q ∈ A, ∑ y ∈ A,
            if y = p then (if h : (q, y) ∈ T then f ⟨(q, y), h⟩ • (y - q) else 0) else 0 := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_ite_eq' A p, if_pos hp]
        split_ifs <;> simp
      rw [hlhs, ← Finset.sum_product']
      have hsub : ∑ z ∈ A ×ˢ A,
            (if z.2 = p then (if h : z ∈ T then f ⟨z, h⟩ • (z.2 - z.1) else 0) else 0) =
          ∑ z ∈ T,
            (if z.2 = p then (if h : z ∈ T then f ⟨z, h⟩ • (z.2 - z.1) else 0) else 0) := by
        refine (Finset.sum_subset hT ?_).symm
        intro z _ hzT
        simp [hzT]
      rw [hsub, ← Finset.sum_coe_sort T]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h : e.1.2 = p <;> simp [h, e.2]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    dsimp only [g]
    rw [smul_add]
  have hequil : ∀ p ∈ A, ∑ q ∈ A, ω p q • (p - q) = ∑ q ∈ A, lam p q • (p - q) := by
    intro p hp
    dsimp only [ω, lam]
    rw [hvec_id U (Finset.filter_subset _ _) x0.1 p hp,
      hvec_id W (Finset.filter_subset _ _) x0.2 p hp]
    have h0 := hF0_zero p hp
    dsimp only [F] at h0
    have heq : ∑ e : U, x0.1 e • g e.1.1 e.1.2 p = ∑ d : W, x0.2 d • g d.1.1 d.1.2 p :=
      sub_eq_zero.mp h0
    rw [heq]
  exact ⟨ω, lam, hω_nonneg_symm, hω_supp, hlam_nonneg_symm, hlam_supp, hlam_sum, hω_sum, hequil⟩
