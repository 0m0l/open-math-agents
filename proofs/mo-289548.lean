import OMAStatements.S_mo_289548

open OMA.S_mo_289548
open scoped BigOperators
namespace OMA.P_mo_289548

noncomputable abbrev L := lp (fun _ : ℕ => ℂ) 2
noncomputable abbrev P := L →ₗ.[ℂ] L

lemma normsum (s : Finset ℕ) (a : ℕ → ℂ) :
    ‖∑ i ∈ s, lp.single 2 i (a i)‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.norm_sum_single (p := 2) (by norm_num) a s)

lemma graphsum (m : ℕ → ℕ) (M : P) (hd : M.domain = c00)
    (hm : ∀ r (h : lp.single 2 r (1 : ℂ) ∈ M.domain),
      M ⟨lp.single 2 r (1 : ℂ), h⟩ = lp.single 2 (m r) (1 : ℂ))
    (s : Finset ℕ) (a : ℕ → ℂ) :
    ((∑ i ∈ s, lp.single 2 i (a i)), ∑ i ∈ s, lp.single 2 (m i) (a i)) ∈ M.graph := by
  have he (i : ℕ) : lp.single 2 i (1 : ℂ) ∈ M.domain := by
    rw [hd]
    change (Function.support (fun j => lp.single 2 i (1 : ℂ) j)).Finite
    apply (Set.finite_singleton i).subset
    intro j hj
    by_contra hn
    exact hj (lp.single_apply_ne _ _ _ hn)
  have he' (i : ℕ) : (lp.single 2 i (1 : ℂ), lp.single 2 (m i) (1 : ℂ)) ∈ M.graph := by
    rw [← hm i (he i)]
    exact M.mem_graph ⟨_, he i⟩
  have hs := M.graph.sum_mem (t := s) (f := fun i =>
    (lp.single 2 i (a i), lp.single 2 (m i) (a i))) (fun i _ => by
      have hh := M.graph.smul_mem (a i) (he' i)
      simpa only [Prod.smul_mk, ← lp.single_smul, smul_eq_mul, mul_one] using hh)
  have hp : (∑ i ∈ s, ((lp.single 2 i (a i) : L), (lp.single 2 (m i) (a i) : L))) =
      ((∑ i ∈ s, lp.single 2 i (a i)), ∑ i ∈ s, lp.single 2 (m i) (a i)) := by
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rwa [hp] at hs

lemma ones (m : ℕ → ℕ) (M : P) (hd : M.domain = c00)
    (hm : ∀ r (h : lp.single 2 r (1 : ℂ) ∈ M.domain),
      M ⟨lp.single 2 r (1 : ℂ), h⟩ = lp.single 2 (m r) (1 : ℂ))
    (s : Finset ℕ) (r : ℕ) (hr : ∀ i ∈ s, m i = r) :
    ((∑ i ∈ s, lp.single 2 i (1 : ℂ)), (s.card : ℂ) • lp.single 2 r (1 : ℂ)) ∈ M.graph := by
  convert graphsum m M hd hm s (fun _ => 1) using 1
  congr 1
  rw [Finset.sum_congr rfl (fun i hi => by rw [hr i hi]), Finset.sum_const]
  simp [Nat.cast_smul_eq_nsmul]

lemma coords (m : ℕ → ℕ) (M : P) (hd : M.domain = c00)
    (hm : ∀ r (h : lp.single 2 r (1 : ℂ) ∈ M.domain),
      M ⟨lp.single 2 r (1 : ℂ), h⟩ = lp.single 2 (m r) (1 : ℂ))
    (x y : L) (hxy : (x,y) ∈ M.graph) :
    ∃ s : Finset ℕ, (∀ i ∉ s, x i = 0) ∧
      (∀ r, y r = ∑ i ∈ s.filter (fun i => m i = r), x i) := by
  have hx := LinearPMap.mem_domain_of_mem_graph hxy
  rw [hd] at hx
  change (Function.support (fun i => x i)).Finite at hx
  let s := hx.toFinset
  have hz : ∀ i ∉ s, x i = 0 := by
    intro i hi
    simpa [s, Function.mem_support] using hi
  have hsum : (∑ i ∈ s, lp.single 2 i (x i)) = x := by
    ext j
    simp only [lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single]
    split_ifs with hj
    · rfl
    · exact (hz j hj).symm
  have hg := graphsum m M hd hm s (fun i => x i)
  rw [hsum] at hg
  have hy := M.mem_graph_snd_inj hxy hg rfl
  refine ⟨s, hz, fun r => ?_⟩
  rw [hy, lp.coeFn_sum, Finset.sum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : m i = r
  · subst r
    rw [if_pos rfl, lp.single_apply_self]
  · rw [if_neg h, lp.single_apply_ne _ _ _ (Ne.symm h)]

lemma twopos : 0 < (2 : ENNReal).toReal := by norm_num

end OMA.P_mo_289548
open OMA.P_mo_289548

theorem OMA.solution : type_of% @OMA.S_mo_289548.main := by
  classical
  intro m M hd hm
  constructor
  · constructor
    · intro hc r
      by_contra hf
      obtain ⟨N,hN⟩ := hc
      have hg : (0, lp.single 2 r (1 : ℂ)) ∈ M.graph.topologicalClosure := by
        change (0, lp.single 2 r (1 : ℂ)) ∈ closure (M.graph : Set (L × L))
        apply Metric.mem_closure_iff.mpr
        intro ε hε
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε ^ 2)
        have hn' : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
        obtain ⟨s, hs, hcard⟩ := (show (m ⁻¹' {r}).Infinite from hf).exists_subset_card_eq n
        have hr : ∀ i ∈ s, m i = r := fun i hi => hs hi
        let x : L := ∑ i ∈ s, lp.single 2 i (1 : ℂ)
        have hx : ‖x‖ ^ 2 = n := by simp [x, normsum, hcard]
        have hh := M.graph.smul_mem ((n : ℂ)⁻¹) (ones m M hd hm s r hr)
        rw [hcard] at hh
        have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by exact Nat.ne_of_gt (by exact_mod_cast hn'))
        simp only [Prod.smul_mk, smul_smul, inv_mul_cancel₀ hn0, one_smul] at hh
        refine ⟨((n : ℂ)⁻¹ • x, lp.single 2 r (1 : ℂ)), hh, ?_⟩
        rw [dist_comm, dist_prod_same_right, dist_zero_right, norm_smul, norm_inv, Complex.norm_natCast]
        have hmul : 1 < (n : ℝ) * ε ^ 2 := by
          exact (div_lt_iff₀ (by positivity : 0 < ε ^ 2)).mp hn
        have hlt : ‖x‖ < (n : ℝ) * ε := by
          by_contra! hle
          have hsq := mul_self_le_mul_self (show 0 ≤ (n : ℝ) * ε by positivity) hle
          nlinarith [mul_lt_mul_of_pos_left hmul hn']
        rwa [inv_mul_lt_iff₀ hn']
      rw [hN] at hg
      have hz := N.graph_fst_eq_zero_snd hg rfl
      have := congrArg (fun x : L => x r) hz
      simpa [lp.single_apply_self] using this
    · intro hf
      use M.graph.topologicalClosure.toLinearPMap
      symm
      apply Submodule.toLinearPMap_graph_eq
      intro ⟨x,y⟩ hxy hx
      change x = 0 at hx
      subst x
      apply lp.ext
      funext r
      let t := (hf r).toFinset
      have ht (i : ℕ) : i ∈ t ↔ m i = r := by simp [t]
      let f := lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2
      have hclosed : IsClosed {z : L × L | z.2 r = ∑ i ∈ t, z.1 i} :=
        isClosed_eq ((f r).continuous.comp continuous_snd)
          (continuous_finsetSum t fun i _ => (f i).continuous.comp continuous_fst)
      have hsub : (M.graph : Set (L × L)) ⊆ {z | z.2 r = ∑ i ∈ t, z.1 i} := by
        rintro ⟨a,b⟩ hab
        obtain ⟨s, hz, hc⟩ := coords m M hd hm a b hab
        change b r = ∑ i ∈ t, a i
        rw [hc r]
        apply Finset.sum_subset
        · intro i hi
          exact (ht i).2 (Finset.mem_filter.mp hi).2
        · intro i hi hn
          apply hz
          intro his
          exact hn (Finset.mem_filter.mpr ⟨his, (ht i).1 hi⟩)
      have h := closure_minimal hsub hclosed hxy
      simpa only [Set.mem_setOf_eq, Prod.fst, Prod.snd, lp.coeFn_zero, Pi.zero_apply, Finset.sum_const_zero] using h
  · intro C hC
    constructor
    · intro h s hs
      by_cases hse : s.Nonempty
      · obtain ⟨i, hi⟩ := hse
        have hh := ones m M hd hm s (m i) (fun j hj => hs j hj i hi)
        obtain ⟨x, hx, hy⟩ := (M.mem_graph_iff).mp hh
        have hb := h x
        rw [hy, hx, norm_smul, Complex.norm_natCast, lp.norm_single (by norm_num), norm_one, mul_one] at hb
        have hsq : ‖∑ i ∈ s, lp.single 2 i (1 : ℂ)‖ ^ 2 = (s.card : ℝ) := by simp [normsum]
        have hp : (0 : ℝ) < s.card := by exact_mod_cast (Finset.card_pos.mpr ⟨i, hi⟩)
        change (s.card : ℝ) ≤ C * ‖∑ i ∈ s, lp.single 2 i (1 : ℂ)‖ at hb
        have hsquare : (s.card : ℝ) ^ 2 ≤ (C * ‖∑ i ∈ s, lp.single 2 i (1 : ℂ)‖) ^ 2 := by
          simpa only [pow_two] using mul_self_le_mul_self hp.le hb
        rw [mul_pow, hsq] at hsquare
        by_contra! hlt
        nlinarith [mul_pos hp (sub_pos.mpr hlt)]
      · simp [Finset.not_nonempty_iff_eq_empty.mp hse, sq_nonneg C]
    · intro h x
      obtain ⟨s, hz, hc⟩ := coords m M hd hm x (M x) (M.mem_graph x)
      apply lp.norm_le_of_forall_sum_le twopos (mul_nonneg hC (norm_nonneg _))
      intro t
      simp only [ENNReal.toReal_ofNat, Real.rpow_two]
      calc
        _ ≤ ∑ r ∈ t, C ^ 2 * ∑ i ∈ s.filter (fun i => m i = r), ‖(x : L) i‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro r hr
          rw [hc r]
          let u := s.filter (fun i => m i = r)
          have hu := h u (fun a ha b hb => (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq u (fun i => (1 : ℝ)) (fun i => ‖(x : L) i‖)
          simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
          exact (by
            calc
              _ ≤ (∑ i ∈ u, ‖(x : L) i‖) ^ 2 := by
                nlinarith [norm_sum_le u (fun i => (x : L) i), norm_nonneg (∑ i ∈ u, (x : L) i)]
              _ ≤ _ := hcs
              _ ≤ _ := mul_le_mul_of_nonneg_right hu (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        _ = C ^ 2 * ∑ i ∈ s.filter (fun i => m i ∈ t), ‖(x : L) i‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise_eq_sum_filter]
        _ ≤ (C * ‖(x : L)‖) ^ 2 := by
          rw [mul_pow]
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            lp.sum_rpow_le_norm_rpow twopos (x : L) (s.filter (fun i => m i ∈ t))
