import OMAStatements.S_bicyclic_graph_maximal_energy
import Mathlib

/-!
Reduction of `bicyclic-graph-maximal-energy` to two purely algebraic determinant inequalities.

Write `D G x = det (x ^ 2 + A ^ 2)` for the adjacency matrix `A` of `G`; this is `|phi(G, i x)| ^ 2`.
* `H1` (n even, or G bipartite): `D G x < D P x` for all `x > 0`.
* `H2` (n odd, G not bipartite): the pointwise inequality is false in general here. Instead `D G` is compared with
  `D P` times one of four explicit rational functions of degree 8, with explicit integer parameters `a`, `b`.
The proof below contains the whole analytic part: no integral and no energy is left in the hypotheses.
The function `X log (X ^ 2 + a ^ 2) + 2 |a| arctan (X / |a|) - 2 X` vanishes at 0, has derivative `log (X ^ 2 + a ^ 2)`,
and after subtracting `X log (X ^ 2) - 2 X` tends to `pi |a|`; summing over eigenvalues compares the energies.
In the odd case the weights work because the sum of the `a` is smaller than the sum of the `b`.
-/

namespace OMA.R_bicyclic_graph_maximal_energy_R2

open Filter Topology Finset

/-- `n` even or `G` bipartite: strict pointwise inequality of determinants. -/
def H1 : Prop := by
  classical
  exact ∀ n : ℕ, (n = 14 ∨ 16 ≤ n) → ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard = n + 1 →
    (Even n ∨ G.Colorable 2) → IsEmpty (G ≃g OMA.S_bicyclic_graph_maximal_energy.P n) → ∀ x : ℝ, 0 < x →
    (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det <
      (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + (OMA.S_bicyclic_graph_maximal_energy.P n).adjMatrix ℝ *
        (OMA.S_bicyclic_graph_maximal_energy.P n).adjMatrix ℝ).det

/-- `n` odd and `G` not bipartite: a weighted pointwise inequality, with one of four explicit weights `(a, b)`. -/
def H2 : Prop := by
  classical
  exact ∀ n : ℕ, 17 ≤ n → Odd n → ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard = n + 1 →
    ¬ G.Colorable 2 →
    ∃ w ∈ ([(![240, 310, 1780, 1780], ![0, 745, 1365, 2005]), (![180, 265, 815, 1595], ![0, 625, 675, 1560]),
        (![115, 245, 1230, 1230], ![0, 710, 710, 1430]), (![191, 361, 1803, 1792], ![0, 678, 1469, 2001])] :
        List ((Fin 4 → ℕ) × (Fin 4 → ℕ))),
      ∀ x : ℝ, 0 < x →
        (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + G.adjMatrix ℝ * G.adjMatrix ℝ).det *
            ∏ i, ((1000 * x) ^ 2 + (w.2 i : ℝ) ^ 2) ≤
          (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + (OMA.S_bicyclic_graph_maximal_energy.P n).adjMatrix ℝ *
            (OMA.S_bicyclic_graph_maximal_energy.P n).adjMatrix ℝ).det * ∏ i, ((1000 * x) ^ 2 + (w.1 i : ℝ) ^ 2)

/-! ## A primitive of `log (X ^ 2 + a ^ 2)` -/

theorem prim_deriv (a : ℝ) {X : ℝ} (hX : 0 < X) :
    HasDerivAt (fun X : ℝ => X * Real.log (X ^ 2 + a ^ 2) + 2 * |a| * Real.arctan (X / |a|) - 2 * X)
      (Real.log (X ^ 2 + a ^ 2)) X := by
  have hp : 0 < X ^ 2 + a ^ 2 := by positivity
  have h1 : HasDerivAt (fun X : ℝ => X ^ 2 + a ^ 2) (2 * X) X := by simpa using (hasDerivAt_pow 2 X).add_const (a ^ 2)
  have h2 := (hasDerivAt_id X).mul (h1.log hp.ne')
  have h3 := (((hasDerivAt_id X).div_const |a|).arctan).const_mul (2 * |a|)
  have h4 := (h2.add h3).sub ((hasDerivAt_id X).const_mul 2)
  refine h4.congr_deriv ?_
  rcases eq_or_ne a 0 with rfl | ha
  · simp; field_simp; ring
  · have ha' : |a| ≠ 0 := abs_ne_zero.2 ha
    have e : (1 : ℝ) + (X / |a|) ^ 2 = (X ^ 2 + a ^ 2) / a ^ 2 := by
      rw [div_pow, sq_abs]; field_simp; ring
    simp only [id, e]
    field_simp
    ring

theorem prim_cont (a : ℝ) :
    ContinuousOn (fun X : ℝ => X * Real.log (X ^ 2 + a ^ 2) + 2 * |a| * Real.arctan (X / |a|) - 2 * X) (Set.Ici 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · have : (fun X : ℝ => X * Real.log (X ^ 2 + 0 ^ 2) + 2 * |(0 : ℝ)| * Real.arctan (X / |(0 : ℝ)|) - 2 * X)
        = fun X => 2 * (X * Real.log X) - 2 * X := by
      funext X; simp [Real.log_pow]; ring
    rw [this]
    exact ((Real.continuous_mul_log.const_mul 2).sub (continuous_const.mul continuous_id)).continuousOn
  · have hp : ∀ X : ℝ, X ^ 2 + a ^ 2 ≠ 0 := fun X => by positivity
    refine Continuous.continuousOn ?_
    exact ((continuous_id.mul (Continuous.log (by fun_prop) hp)).add
      (continuous_const.mul (Real.continuous_arctan.comp (continuous_id.div_const _)))).sub (by fun_prop)

theorem prim_lim (a : ℝ) :
    Tendsto (fun X : ℝ => X * Real.log (1 + a ^ 2 / X ^ 2) + 2 * |a| * Real.arctan (X / |a|)) atTop (𝓝 (Real.pi * |a|)) := by
  have h1 : Tendsto (fun X : ℝ => X * Real.log (1 + a ^ 2 / X ^ 2)) atTop (𝓝 0) := by
    have hu : Tendsto (fun X : ℝ => a ^ 2 / X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with X hX
      exact mul_nonneg hX.le (Real.log_nonneg (by have : 0 ≤ a ^ 2 / X ^ 2 := by positivity
                                                  linarith))
    · filter_upwards [eventually_gt_atTop 0] with X hX
      have : Real.log (1 + a ^ 2 / X ^ 2) ≤ a ^ 2 / X ^ 2 := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + a ^ 2 / X ^ 2 by positivity); linarith
      calc X * Real.log (1 + a ^ 2 / X ^ 2) ≤ X * (a ^ 2 / X ^ 2) := mul_le_mul_of_nonneg_left this hX.le
        _ = a ^ 2 / X := by field_simp
  have h2 : Tendsto (fun X : ℝ => 2 * |a| * Real.arctan (X / |a|)) atTop (𝓝 (Real.pi * |a|)) := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have h : Tendsto (fun X : ℝ => Real.arctan (X / |a|)) atTop (𝓝 (Real.pi / 2)) :=
        (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_div_const (abs_pos.2 ha))
      have := h.const_mul (2 * |a|)
      rwa [show 2 * |a| * (Real.pi / 2) = Real.pi * |a| by ring] at this
  have := h1.add h2
  rwa [zero_add] at this

theorem prim_exists : ∃ hh kk : ℝ → ℝ → ℝ, (∀ a, hh a 0 = 0) ∧
    (∀ a X, 0 < X → HasDerivAt (hh a) (Real.log (X ^ 2 + a ^ 2)) X) ∧ (∀ a, ContinuousOn (hh a) (Set.Ici 0)) ∧
    (∀ a X, 0 < X → hh a X = kk a X + (X * Real.log (X ^ 2) - 2 * X)) ∧
    ∀ a, Tendsto (kk a) atTop (𝓝 (Real.pi * |a|)) := by
  refine ⟨fun a X => X * Real.log (X ^ 2 + a ^ 2) + 2 * |a| * Real.arctan (X / |a|) - 2 * X,
    fun a X => X * Real.log (1 + a ^ 2 / X ^ 2) + 2 * |a| * Real.arctan (X / |a|),
    fun a => by simp, fun a X hX => prim_deriv a hX, prim_cont, fun a X hX => ?_, prim_lim⟩
  have : X ^ 2 + a ^ 2 = X ^ 2 * (1 + a ^ 2 / X ^ 2) := by field_simp
  simp only
  rw [this, Real.log_mul (by positivity) (by positivity)]; ring

/-! ## Comparison of absolute sums from products -/

theorem compare {ι κ : Type} [Fintype ι] [Fintype κ] (s : ι → ℝ) (r : κ → ℝ) (hc : Fintype.card ι = Fintype.card κ)
    (h : ∀ x : ℝ, 0 < x → ∏ i, (x ^ 2 + s i ^ 2) ≤ ∏ i, (x ^ 2 + r i ^ 2)) :
    ∑ i, |s i| ≤ ∑ i, |r i| ∧
      ((∀ x : ℝ, 0 < x → ∏ i, (x ^ 2 + s i ^ 2) < ∏ i, (x ^ 2 + r i ^ 2)) → ∑ i, |s i| < ∑ i, |r i|) := by
  obtain ⟨hh, kk, hh_zero, hh_deriv, hh_cont, hh_eq, kk_lim⟩ := prim_exists
  set g : ℝ → ℝ := fun X => ∑ i, hh (r i) X - ∑ i, hh (s i) X with hg
  have gd : ∀ X, 0 < X → HasDerivAt g (∑ i, Real.log (X ^ 2 + r i ^ 2) - ∑ i, Real.log (X ^ 2 + s i ^ 2)) X := fun X hX =>
    (HasDerivAt.fun_sum fun i _ => hh_deriv (r i) X hX).sub (HasDerivAt.fun_sum fun i _ => hh_deriv (s i) X hX)
  have gl : ∀ X, 0 < X → ∑ i, Real.log (X ^ 2 + r i ^ 2) - ∑ i, Real.log (X ^ 2 + s i ^ 2)
      = Real.log (∏ i, (X ^ 2 + r i ^ 2)) - Real.log (∏ i, (X ^ 2 + s i ^ 2)) := fun X hX => by
    rw [Real.log_prod (fun i _ => by positivity), Real.log_prod (fun i _ => by positivity)]
  have gc : ContinuousOn g (Set.Ici 0) :=
    (continuousOn_finsetSum _ fun i _ => hh_cont (r i)).sub (continuousOn_finsetSum _ fun i _ => hh_cont (s i))
  have g0 : g 0 = 0 := by simp [hg, hh_zero]
  have glim : Tendsto g atTop (𝓝 (Real.pi * ∑ i, |r i| - Real.pi * ∑ i, |s i|)) := by
    have : Tendsto (fun X => ∑ i, kk (r i) X - ∑ i, kk (s i) X) atTop
        (𝓝 (∑ i, Real.pi * |r i| - ∑ i, Real.pi * |s i|)) :=
      (tendsto_finsetSum _ fun i _ => kk_lim (r i)).sub (tendsto_finsetSum _ fun i _ => kk_lim (s i))
    rw [← mul_sum, ← mul_sum] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with X hX
    simp only [hg, hh_eq _ X hX, sum_add_distrib, sum_const, card_univ, hc]
    ring
  have hpos : ∀ X, 0 < X → 0 < ∏ i, (X ^ 2 + s i ^ 2) := fun X hX => prod_pos fun i _ => by positivity
  constructor
  · have mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) gc ?_ ?_
      · rw [interior_Ici]; exact fun X hX => (gd X hX).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]; intro X hX
        rw [(gd X hX).deriv, gl X hX, sub_nonneg]
        exact Real.log_le_log (hpos X hX) (h X hX)
    have : 0 ≤ Real.pi * ∑ i, |r i| - Real.pi * ∑ i, |s i| := by
      refine ge_of_tendsto glim ?_
      filter_upwards [eventually_ge_atTop 0] with X hX
      rw [← g0]; exact mono (Set.self_mem_Ici) hX hX
    rw [← mul_sub] at this
    linarith [nonneg_of_mul_nonneg_right this Real.pi_pos]
  · intro hs
    have mono : StrictMonoOn g (Set.Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) gc ?_
      rw [interior_Ici]; intro X hX
      rw [(gd X hX).deriv, gl X hX, sub_pos]
      exact Real.log_lt_log (hpos X hX) (hs X hX)
    have h1 : 0 < g 1 := by rw [← g0]; exact mono Set.self_mem_Ici (Set.mem_Ici.2 zero_le_one) zero_lt_one
    have : g 1 ≤ Real.pi * ∑ i, |r i| - Real.pi * ∑ i, |s i| := by
      refine ge_of_tendsto glim ?_
      filter_upwards [eventually_ge_atTop 1] with X hX
      exact mono.monotoneOn (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 (zero_le_one.trans hX)) hX
    have h2 : 0 < Real.pi * (∑ i, |r i| - ∑ i, |s i|) := by rw [mul_sub]; linarith
    linarith [(mul_pos_iff_of_pos_left Real.pi_pos).1 h2]

/-! ## Matrices -/

theorem det_lin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (x : ℝ) (c : ℂ) (hc : c * c = -1) :
    Matrix.det ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + c • A.map (algebraMap ℝ ℂ))
      = ∏ i, ((x : ℂ) + c * (hA.eigenvalues i : ℝ)) := by
  have hp : (A.map (algebraMap ℝ ℂ)).charpoly = ∏ i, (Polynomial.X - Polynomial.C ((hA.eigenvalues i : ℝ) : ℂ)) := by
    rw [Matrix.charpoly_map, hA.charpoly_eq, Polynomial.map_prod]
    simp
  have h1 : (x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + c • A.map (algebraMap ℝ ℂ)
      = (-c) • (Matrix.scalar (Fin n) (c * x) - A.map (algebraMap ℝ ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul]
      linear_combination (x : ℂ) * hc
    · simp [h, Matrix.diagonal]
  rw [h1, Matrix.det_smul, ← Matrix.eval_charpoly, hp, Polynomial.eval_prod, Fintype.card_fin,
    show (-c) ^ n = ∏ _i : Fin n, (-c) by simp, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  linear_combination (-(x : ℂ)) * hc

theorem det_eig {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (x : ℝ) :
    (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A * A).det = ∏ i, (x ^ 2 + hA.eigenvalues i ^ 2) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hI' : -Complex.I * -Complex.I = -1 := by rw [neg_mul_neg, hI]
  have key : (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A * A).map (algebraMap ℝ ℂ)
      = ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + Complex.I • A.map (algebraMap ℝ ℂ)) *
        ((x : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) + (-Complex.I) • A.map (algebraMap ℝ ℂ)) := by
    have e : (x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A * A).map (algebraMap ℝ ℂ)
        = ((x : ℂ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) + A.map (algebraMap ℝ ℂ) * A.map (algebraMap ℝ ℂ) := by
      rw [← Matrix.map_mul]
      ext i j
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    rw [e, add_mul, mul_add, mul_add]
    simp only [smul_mul_smul_comm, one_mul, mul_one, mul_neg, hI, neg_neg, one_smul]
    rw [mul_comm (x : ℂ) Complex.I, neg_smul, sq]
    abel
  have h := congrArg Matrix.det key
  rw [Matrix.det_mul, det_lin A hA x _ hI, det_lin A hA x _ hI', ← prod_mul_distrib] at h
  have h2 : ((x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A * A).map (algebraMap ℝ ℂ)).det
      = (((x ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) + A * A).det : ℝ) : ℂ) :=
    (RingHom.map_det (algebraMap ℝ ℂ) _).symm
  rw [h2] at h
  apply Complex.ofReal_injective
  rw [h, Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  push_cast
  linear_combination (-(hA.eigenvalues i : ℂ) ^ 2) * hI

theorem energy_eig {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hA : (G.adjMatrix ℝ).IsHermitian) :
    OMA.S_bicyclic_graph_maximal_energy.energy G = ∑ i, |hA.eigenvalues i| := by
  unfold OMA.S_bicyclic_graph_maximal_energy.energy
  have : (G.adjMatrix ℝ).charpoly.roots = univ.val.map hA.eigenvalues := by
    simpa using hA.roots_charpoly_eq_eigenvalues
  convert congrArg (fun m : Multiset ℝ => (m.map fun x => |x|).sum) this using 1
  · congr!
  · rw [Multiset.map_map]; rfl

theorem energy_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (e : G ≃g H) :
    OMA.S_bicyclic_graph_maximal_energy.energy G = OMA.S_bicyclic_graph_maximal_energy.energy H := by
  classical
  have : (G.adjMatrix ℝ) = (H.adjMatrix ℝ).submatrix e.toEquiv e.toEquiv := by
    ext i j
    have h := e.map_rel_iff (a := i) (b := j)
    simp only [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
    exact if_congr h.symm rfl rfl
  unfold OMA.S_bicyclic_graph_maximal_energy.energy
  rw [show (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly by
    rw [this]; exact Matrix.charpoly_reindex e.toEquiv.symm (H.adjMatrix ℝ)]

/-- the weighted comparison: `sum a < sum b` turns the inequality of determinants into a strict inequality of energies -/
theorem weighted {n : ℕ} (s r : Fin n → ℝ) (a b : Fin 4 → ℕ) (hab : ∑ i, a i < ∑ i, b i)
    (h : ∀ x : ℝ, 0 < x → (∏ i, (x ^ 2 + s i ^ 2)) * ∏ i, ((1000 * x) ^ 2 + (b i : ℝ) ^ 2) ≤
      (∏ i, (x ^ 2 + r i ^ 2)) * ∏ i, ((1000 * x) ^ 2 + (a i : ℝ) ^ 2)) : ∑ i, |s i| < ∑ i, |r i| := by
  have scale : ∀ (c : Fin 4 → ℕ) (x : ℝ),
      ∏ i, ((1000 * x) ^ 2 + (c i : ℝ) ^ 2) = 1000 ^ 8 * ∏ i, (x ^ 2 + ((c i : ℝ) / 1000) ^ 2) := fun c x => by
    simp only [Fin.prod_univ_four]; ring
  have := (compare (Sum.elim s fun i => (b i : ℝ) / 1000) (Sum.elim r fun i => (a i : ℝ) / 1000) rfl fun x hx => by
    have h1 := h x hx
    rw [scale, scale] at h1
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    linarith).1
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at this
  have ab : ∀ c : Fin 4 → ℕ, ∑ i, |(c i : ℝ) / 1000| = ((∑ i, c i : ℕ) : ℝ) / 1000 := fun c => by
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun i _ => abs_of_nonneg (by positivity)
  rw [ab, ab] at this
  have : ((∑ i, a i : ℕ) : ℝ) < ((∑ i, b i : ℕ) : ℝ) := by exact_mod_cast hab
  linarith

/-- The two determinant inequalities imply the theorem on bicyclic graphs of maximal energy. -/
theorem main : H1 → H2 → type_of% @OMA.S_bicyclic_graph_maximal_energy.main := by
  classical
  intro h1 h2 n hn G hG hE
  by_cases hi : Nonempty (G ≃g OMA.S_bicyclic_graph_maximal_energy.P n)
  · obtain ⟨e⟩ := hi
    exact ⟨(energy_iso e).le, fun _ => ⟨e⟩⟩
  have hlt : OMA.S_bicyclic_graph_maximal_energy.energy G <
      OMA.S_bicyclic_graph_maximal_energy.energy (OMA.S_bicyclic_graph_maximal_energy.P n) := by
    have hA : (G.adjMatrix ℝ).IsHermitian := G.isSymm_adjMatrix
    have hB : ((OMA.S_bicyclic_graph_maximal_energy.P n).adjMatrix ℝ).IsHermitian :=
      (OMA.S_bicyclic_graph_maximal_energy.P n).isSymm_adjMatrix
    rw [energy_eig G hA, energy_eig _ hB]
    by_cases hc : Even n ∨ G.Colorable 2
    · have h : ∀ x : ℝ, 0 < x → ∏ i, (x ^ 2 + hA.eigenvalues i ^ 2) < ∏ i, (x ^ 2 + hB.eigenvalues i ^ 2) := fun x hx => by
        rw [← det_eig _ hA, ← det_eig _ hB]
        convert h1 n hn G hG hE hc (not_nonempty_iff.1 hi) x hx
      exact (compare _ _ rfl fun x hx => (h x hx).le).2 h
    · obtain ⟨ho, hb⟩ := not_or.1 hc
      have ho' := Nat.not_even_iff_odd.1 ho
      have h17 : 17 ≤ n := by
        obtain ⟨k, rfl⟩ := ho'
        omega
      obtain ⟨w, hw, h⟩ := h2 n h17 ho' G hG hE hb
      refine weighted _ _ w.1 w.2 ?_ fun x hx => ?_
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> simp [Fin.sum_univ_four]
      · rw [← det_eig _ hA, ← det_eig _ hB]
        convert h x hx
  exact ⟨hlt.le, fun h => absurd h hlt.ne⟩

end OMA.R_bicyclic_graph_maximal_energy_R2
