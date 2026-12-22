import FormalConjectures.ErdosProblems.«1041»

section
open scoped BigOperators Matrix ComplexConjugate ComplexOrder
open Finset Matrix Polynomial Set

private lemma p_idx {R M : Type*} [CommMonoid M] (s : Multiset R) (g : R → M) :
    (s.map g).prod = ∏ i : Fin s.toList.length, g (s.toList.get i) := by
  rw [← List.prod_ofFn]; change _ = (List.ofFn (g ∘ s.toList.get)).prod; rw [← List.map_ofFn, List.ofFn_get]; simp

theorem OMA.solution : type_of% @Erdos1041.exists_connected_component_contains_two_roots := by
  classical
  intro n p hn hnum hp hr
  let S := {z : ℂ | ‖p.eval z‖ < 1}
  have hdeg : 2 ≤ p.natDegree := hnum ▸ hn
  have hroots (z : ℂ) (hz : z ∈ p.roots) : ‖z‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hr (hp.mem_rootSet.2 (by simpa using (mem_roots hp.ne_zero).1 hz))
  have hcrit : ∃ z, p.derivative.IsRoot z ∧ ‖p.eval z‖ < 1 := by
    let L := p.roots.toList; let r : Fin L.length → ℂ := L.get
    have hs := IsAlgClosed.splits p; have hsd := IsAlgClosed.splits p.derivative
    have hL : L.length = p.natDegree := by simpa [L] using hs.natDegree_eq_card_roots.symm
    have hr' (i : Fin L.length) : ‖r i‖ < 1 := hroots (r i) (Multiset.mem_toList.1 (List.get_mem L i))
    have hpF : p = ∏ j, (X - C (r j)) := (hs.eq_prod_roots_of_monic hp).trans (p_idx _ _)
    have hvn : ‖(vandermonde r).det‖ ^ 2 < (L.length : ℝ) ^ L.length := by
      let V := vandermonde r; let G := V * Vᴴ; have hG : G.PosSemidef := posSemidef_self_mul_conjTranspose V
      let e := hG.isHermitian.eigenvalues; have he (i) : 0 ≤ e i := hG.eigenvalues_nonneg i
      have hnd : 0 < L.length := by omega
      have hnR : 0 < (L.length : ℝ) := by exact_mod_cast hnd
      have htr : ∑ i, e i < (L.length : ℝ) * L.length := by
        have ht := congrArg Complex.re hG.isHermitian.trace_eq_sum_eigenvalues
        change (∑ i : Fin L.length, G i i).re = (∑ i, (e i : ℂ)).re at ht; simp only [Complex.re_sum, Complex.ofReal_re] at ht; rw [← ht]
        have hrow (i : Fin L.length) : (G i i).re < L.length := by
          change (∑ j : Fin L.length, V i j * star (V i j)).re < L.length
          simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
          have hr2 : Complex.normSq (r i) < 1 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg (r i), hr' i, mul_nonneg (norm_nonneg (r i)) (sub_nonneg.2 (hr' i).le)]
          have hsum : ∑ j : Fin L.length, Complex.normSq (V i j) < ∑ _ : Fin L.length, (1 : ℝ) :=
            sum_lt_sum (fun j _ => by simp only [V, vandermonde_apply, map_pow]; exact pow_le_one₀ (Complex.normSq_nonneg _) hr2.le)
              ⟨⟨1, by omega⟩, mem_univ _, by simpa only [V, vandermonde_apply, pow_one] using hr2⟩
          simpa using hsum
        simpa using sum_lt_sum_of_nonempty (s := (univ : Finset (Fin L.length))) ⟨⟨0, hnd⟩, mem_univ _⟩ fun i _ => hrow i
      have hdet : ‖V.det‖ ^ 2 = ∏ i, e i := by
        have hd := congrArg Complex.re hG.isHermitian.det_eq_prod_eigenvalues
        change G.det.re = (∏ i, (e i : ℂ)).re at hd; rw [← Complex.ofReal_prod univ e, Complex.ofReal_re] at hd; rw [← hd]
        simp [G, det_mul, det_conjTranspose, Complex.mul_conj, Complex.sq_norm]
      have ham := Real.geom_mean_le_arith_mean_weighted univ (fun _ => (L.length : ℝ)⁻¹) e (fun _ _ => inv_nonneg.2 hnR.le) (by simp [hnR.ne']) fun i _ => he i
      have hgm : (∏ i, e i) ^ (L.length : ℝ)⁻¹ < L.length := by
        rw [← Real.finsetProd_rpow univ e fun i _ => he i]
        exact ham.trans_lt (by rw [← mul_sum, ← div_eq_inv_mul, div_lt_iff₀ hnR]; exact htr)
      have hp' := Real.rpow_lt_rpow (Real.rpow_nonneg (prod_nonneg fun i _ => he i) _) hgm hnR
      rwa [Real.rpow_inv_rpow (prod_nonneg fun i _ => he i) hnR.ne', Real.rpow_natCast, ← hdet] at hp'
    have hpd : ∏ i, ‖(∏ j, (X - C (r j))).derivative.eval (r i)‖ = ‖(vandermonde r).det‖ ^ 2 := by
      have hd (i : Fin L.length) : ‖(∏ j, (X - C (r j))).derivative.eval (r i)‖ = ∏ j ∈ univ.erase i, ‖r i - r j‖ := by
        rw [← mul_prod_erase univ (fun j => X - C (r j)) (mem_univ i)]; simp [derivative_mul, eval_prod, norm_prod]
      have hsp (i : Fin L.length) : ∏ j ∈ univ.erase i, ‖r i - r j‖ = (∏ j ∈ Ioi i, ‖r i - r j‖) * ∏ j ∈ Iio i, ‖r i - r j‖ := by
        rw [← Finset.prod_union (disjoint_left.2 fun _ hj hk => (not_lt_of_ge (Finset.mem_Ioi.1 hj).le) (Finset.mem_Iio.1 hk))]
        congr 1; ext j; simp only [mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio]; exact ne_iff_lt_or_gt.trans or_comm
      have hsw : (∏ i, ∏ j ∈ Iio i, ‖r i - r j‖) = ∏ i, ∏ j ∈ Ioi i, ‖r j - r i‖ := prod_comm' (by simp)
      rw [det_vandermonde, norm_prod, sq]; simp_rw [norm_prod, hd, hsp, prod_mul_distrib, hsw]
      congr 1; exact prod_congr rfl fun _ _ => prod_congr rfl fun _ _ => norm_sub_rev _ _
    have hdb : ‖(p.roots.map p.derivative.eval).prod‖ < (p.natDegree : ℝ) ^ p.natDegree := by
      rw [p_idx, norm_prod]; change ∏ i, ‖p.derivative.eval (r i)‖ < _
      calc _ = ‖(vandermonde r).det‖ ^ 2 := by convert hpd using 1; exact congrArg (fun q : ℂ[X] => ∏ i, ‖q.derivative.eval (r i)‖) hpF
        _ < _ := by simpa [hL] using hvn
    have hid : (p.natDegree : ℝ) ^ p.natDegree * ‖(p.derivative.roots.map p.eval).prod‖ = ‖(p.roots.map p.derivative.eval).prod‖ := calc
      _ = ‖resultant p.derivative p p.derivative.natDegree p.natDegree‖ := by
        rw [resultant_eq_prod_eval p.derivative p p.natDegree le_rfl hsd, norm_mul, norm_pow, leadingCoeff_derivative, hp.leadingCoeff, one_mul, Complex.norm_natCast]
      _ = ‖resultant p p.derivative p.natDegree p.derivative.natDegree‖ := by rw [resultant_comm p.derivative p]; simp [norm_pow]
      _ = _ := by rw [resultant_eq_prod_eval p p.derivative p.derivative.natDegree le_rfl hs, hp.leadingCoeff, one_pow, one_mul]
    have hdn : p.derivative ≠ 0 := derivative_ne_zero.2 (by omega)
    by_contra! h
    have hpr : 1 ≤ ‖(p.derivative.roots.map p.eval).prod‖ := by rw [p_idx, norm_prod]; exact one_le_prod fun i _ => h _ ((mem_roots hdn).1 (Multiset.mem_toList.1 (List.get_mem _ i)))
    exact (not_lt_of_ge ((le_mul_of_one_le_right (by positivity) hpr).trans_eq hid)) hdb
  obtain ⟨z, hdz, hz⟩ := hcrit
  let q := p - C (p.eval z)
  have hqd : q.natDegree = p.natDegree := natDegree_sub_C
  have hq0 : q ≠ 0 := fun h => by rw [h, natDegree_zero] at hqd; omega
  have hqm : 1 < q.rootMultiplicity z := (one_lt_rootMultiplicity_iff_isRoot hq0).2 ⟨by simp [q, IsRoot], by simpa [q] using hdz⟩
  have hqnd : ¬ q.roots.Nodup := fun hnq => by have := Multiset.nodup_iff_count_le_one.1 hnq z; rw [count_roots] at this; omega
  have hqcard : q.roots.toFinset.card < p.natDegree := by
    have hc := (IsAlgClosed.splits q).natDegree_eq_card_roots
    have hl := q.roots.toFinset_card_le; rw [← hc, hqd] at hl
    exact lt_of_le_of_ne hl fun he => hqnd (Multiset.toFinset_card_eq_card_iff_nodup.1 (by rw [← hc, hqd]; exact he))
  by_contra! hno
  have hsm (x : ℂ) (hx : x ∈ S) : (p.roots.filter (· ∈ connectedComponentIn S x)).card < 2 :=
    hno (connectedComponentIn S x) (connectedComponentIn_subset _ _) (isConnected_connectedComponentIn_iff.2 hx)
  have hmem (x : ℂ) (hx : x ∈ p.roots) : x ∈ S := by change ‖p.eval x‖ < 1; rw [(mem_roots hp.ne_zero).1 hx, norm_zero]; norm_num
  have hnd : p.roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun x => by
    by_contra! hc; have hxS := hmem x (Multiset.count_pos.1 (by omega))
    have hcard := Multiset.count_le_card x (p.roots.filter (· ∈ connectedComponentIn S x))
    rw [Multiset.count_filter_of_pos (mem_connectedComponentIn hxS)] at hcard; have := hsm x hxS; omega
  have hmap : IsOpenMap p.eval := by
    rcases (AnalyticOnNhd.eval_polynomial p).is_constant_or_isOpenMap with ⟨w, heq⟩ | ho
    · have : p = C w := Polynomial.funext (by simpa using heq); simp [this] at hdeg
    · exact ho
  have hpre (x : p.roots.toFinset) : ∃ y, y ∈ connectedComponentIn S x.1 ∧ p.eval y = p.eval z := by
    have hx := hmem x.1 (Multiset.mem_toFinset.1 x.2); let U := connectedComponentIn S x.1
    have hpre' : IsPreconnected (closure U ∩ S) := (isConnected_connectedComponentIn_iff.2 hx).isPreconnected.subset_closure
      (fun _ hq => ⟨subset_closure hq, connectedComponentIn_subset S x.1 hq⟩) inter_subset_left
    have hsurj : Metric.ball (0 : ℂ) 1 ⊆ p.eval '' U := (convex_ball (0 : ℂ) 1).isPreconnected.subset_of_closure_inter_subset
      (hmap _ (isOpen_lt p.continuous.norm continuous_const).connectedComponentIn)
      ⟨p.eval x.1, by simpa [S, Metric.mem_ball, dist_zero_right] using hx, ⟨x.1, mem_connectedComponentIn hx, rfl⟩⟩
      fun w hw => by
        obtain ⟨q', hq', rfl⟩ := p.isClosedMap_eval.closure_image_subset U hw.1
        exact ⟨q', hpre'.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hx), hx⟩ inter_subset_right ⟨hq', by simpa [S, Metric.mem_ball, dist_zero_right] using hw.2⟩, rfl⟩
    exact hsurj (by simpa [Metric.mem_ball, dist_zero_right] using hz)
  choose g hg using hpre
  let f : p.roots.toFinset → q.roots.toFinset := fun x => ⟨g x, Multiset.mem_toFinset.2 ((mem_roots hq0).2 (by simp [q, IsRoot, (hg x).2]))⟩
  have hf : Function.Injective f := fun x y hxy => Subtype.ext <| by_contra fun hne => by
    have hCS : connectedComponentIn S x.1 = connectedComponentIn S y.1 := by rw [connectedComponentIn_eq (hg x).1, show g x = g y from congrArg Subtype.val hxy, ← connectedComponentIn_eq (hg y).1]
    have hxS := hmem x.1 (Multiset.mem_toFinset.1 x.2); have hyS := hmem y.1 (Multiset.mem_toFinset.1 y.2)
    have hsub : ({x.1, y.1} : Finset ℂ) ⊆ (p.roots.filter (· ∈ connectedComponentIn S x.1)).toFinset := fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact Multiset.mem_toFinset.2 (Multiset.mem_filter.2 ⟨Multiset.mem_toFinset.1 x.2, mem_connectedComponentIn hxS⟩)
      · exact Multiset.mem_toFinset.2 (Multiset.mem_filter.2 ⟨Multiset.mem_toFinset.1 y.2, hCS ▸ mem_connectedComponentIn hyS⟩)
    have h2 := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _); rw [card_pair hne] at h2; exact (not_lt_of_ge h2) (hsm x.1 hxS)
  have hle := card_le_card_of_injective hf
  rw [Multiset.toFinset_card_of_nodup hnd, ← (IsAlgClosed.splits p).natDegree_eq_card_roots] at hle
  exact (not_lt_of_ge hle) hqcard

end
