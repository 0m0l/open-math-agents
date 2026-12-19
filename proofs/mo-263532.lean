import OMAStatements.S_mo_263532

namespace OMA.S_mo_263532
open LinearPMap Set
open scoped ENNReal InnerProductSpace

private lemma gk (d : Fin 2) (p : H × H) (hp : p ∈ graphAt d) (h : p.1 = 0) : p.2 = 0 := by
  ext i; simpa [coord, h] using hp i

private lemma oc (d : Fin 2) (x : (op d).domain) (i : I) : (op d x) i = coord d x.val i :=
  Submodule.mem_graph_toLinearPMap (gk d) x i

private lemma sd (d : Fin 2) (i : I) (c : ℂ) : lp.single 2 i c ∈ (op d).domain := by
  refine ⟨(lp.single 2 i c, if i.2 = 0 then lp.single 2 (i.1, d) (((i.1 : ℂ) + 1) * c) else 0), fun j => ?_, rfl⟩
  rcases i with ⟨n, b⟩; rcases j with ⟨m, e⟩
  by_cases he : e = d <;> by_cases hn : m = n <;> by_cases hb : b = 0 <;>
    simp_all [coord, lp.single_apply, Prod.ext_iff]

private lemma od (d : Fin 2) : Dense ((op d).domain : Set H) := fun x =>
  mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
    (Filter.Eventually.of_forall fun _ => Submodule.sum_mem _ fun i _ => sd d i _)

private lemma sad (d : Fin 2) (i : I) (c : ℂ) : lp.single 2 i c ∈ (op d).adjoint.domain := by
  apply mem_adjoint_domain_of_exists
  by_cases hi : i.2 = d
  · exact ⟨lp.single 2 (i.1, 0) (((i.1 : ℂ) + 1) * c), fun x => by
      simp [lp.inner_single_left, RCLike.inner_apply, oc, coord, hi, mul_comm, mul_left_comm, mul_assoc]⟩
  · exact ⟨0, fun x => by simp [lp.inner_single_left, RCLike.inner_apply, oc, coord, hi]⟩

theorem sol : type_of% @OMA.S_mo_263532.main := by
  refine ⟨fun d => ⟨?_, od d⟩, fun x => mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
      (Filter.Eventually.of_forall fun _ => Submodule.sum_mem _ fun i _ => ⟨sd 0 i _, sd 1 i _⟩),
    fun x => mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
      (Filter.Eventually.of_forall fun _ => Submodule.sum_mem _ fun i _ => ⟨sad 0 i _, sad 1 i _⟩),
    fun x y => ?_, fun c => ?_⟩
  · change IsClosed (↑(graphAt d).toLinearPMap.graph : Set (H × H))
    rw [Submodule.toLinearPMap_graph_eq _ (gk d)]
    change IsClosed {p : H × H | ∀ i, p.2 i = coord d p.1 i}
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_eq
      ((lp.evalCLM ℂ (fun _ : I => ℂ) 2 i).continuous.comp continuous_snd) ?_
    by_cases hi : i.2 = d
    · simp only [coord, if_pos hi]
      exact continuous_const.mul ((lp.evalCLM ℂ (fun _ : I => ℂ) 2 (i.1, 0)).continuous.comp continuous_fst)
    · simpa only [coord, if_neg hi] using (continuous_const : Continuous fun _ : H × H => (0 : ℂ))
  · rw [lp.inner_eq_tsum]
    trans ∑' _ : I, (0 : ℂ)
    · exact tsum_congr fun i => by rw [oc, oc]; by_cases h : i.2 = 0 <;> simp [coord, h]
    · simp
  · obtain ⟨n, hn⟩ := exists_nat_gt (2 * c)
    let pr : H := lp.single 2 (n, 0) (1 : ℂ) + lp.single 2 (n, 1) (1 : ℂ)
    let rs : H := lp.single 2 (n, 0) ((n : ℂ) + 1)
    have ap : ∀ d : Fin 2, ∃ h : pr ∈ (op d).adjoint.domain, (op d).adjoint ⟨pr, h⟩ = rs := fun d => by
      have pair (x : (op d).domain) : inner ℂ rs (x : H) = inner ℂ pr (op d x) := by
        simp only [rs, pr, inner_add_left, lp.inner_single_left, RCLike.inner_apply, oc]
        fin_cases d <;> simp [coord, mul_comm]
      have h := mem_adjoint_domain_of_exists (T := op d) pr ⟨rs, pair⟩
      exact ⟨h, adjoint_apply_eq (od d) ⟨_, h⟩ pair⟩
    obtain ⟨h0, e0⟩ := ap 0; obtain ⟨h1, e1⟩ := ap 1
    refine ⟨pr, (Set.toFinite ({(n, 0), (n, 1)} : Set I)).subset fun i hi => ?_, h0, h1, ?_⟩
    · by_contra h
      have h0 : i ≠ (n, 0) := fun e => h (by simp [e])
      have h1 : i ≠ (n, 1) := fun e => h (by simp [e])
      exact hi (by simp [pr, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1])
    · have hnorm : ‖pr‖ ^ 2 = 2 := by
        rw [@norm_sq_eq_re_inner ℂ]
        simp only [pr, inner_add_left, lp.inner_single_left, lp.coeFn_add, Pi.add_apply]
        norm_num [lp.single_apply]
      have hn' : ‖rs‖ = (n : ℝ) + 1 := by rw [lp.norm_single (by norm_num)]; norm_cast
      rw [e0, e1, hnorm, inner_self_eq_norm_sq_to_K, Complex.norm_pow, RCLike.norm_ofReal, hn',
        abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (n : ℝ), show 0 ≤ (n : ℝ) by positivity]

end OMA.S_mo_263532

theorem OMA.solution : type_of% @OMA.S_mo_263532.main := OMA.S_mo_263532.sol
