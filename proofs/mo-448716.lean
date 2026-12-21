import OMAStatements.S_mo_448716
import Mathlib

-- Problem: mo-448716
-- Upstream: https://mathoverflow.net/questions/448716
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MvPolynomial


namespace OMA.Aux_mo_448716
open OMA.S_mo_448716 Filter
open scoped Topology
variable {n : ℕ} {F : Fin n → MvPolynomial (Fin n) ℝ}

lemma smooth (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ 1 (fun y : Fin n → ℝ => eval y P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (contDiff_apply ℝ ℝ i)

lemma chain {γ : ℝ → Fin n → ℝ} {t : ℝ}
    (h : HasDerivAt γ (fieldValue F (γ t)) t) (P : MvPolynomial (Fin n) ℝ) :
    HasDerivAt (fun s => eval (γ s) P) (eval (γ t) (mkDerivation ℝ F P)) t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : mkDerivation ℝ F (C a) = 0 := (mkDerivation ℝ F).map_algebraMap a
    simp only [eval_C, e, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, mkDerivation_X, map_add, map_mul, eval_X]
    convert hp.mul (hasDerivAt_pi.mp h i) using 1 <;> try rfl
    unfold fieldValue
    ring

lemma uniqueLocal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} (hv : ContDiff ℝ 1 v) {f g : ℝ → E}
    (hf : ∀ᶠ t in 𝓝 0, HasDerivAt f (v (f t)) t)
    (hg : ∀ᶠ t in 𝓝 0, HasDerivAt g (v (g t)) t)
    (he : f 0 = g 0) : f =ᶠ[𝓝 0] g := by
  obtain ⟨K, s, hs, hl⟩ := (hv.contDiffAt (x := f 0)).exists_lipschitzOnWith
  exact ODE_solution_unique_of_eventually (v := fun _ => v) (s := fun _ => s)
    (Eventually.of_forall fun _ => hl)
    (hf.and (hf.self_of_nhds.continuousAt.eventually hs))
    (hg.and (hg.self_of_nhds.continuousAt.eventually (he ▸ hs))) he

end OMA.Aux_mo_448716

open OMA.Aux_mo_448716 OMA.S_mo_448716 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_448716.main := by
  intro n F x
  constructor
  · rintro ⟨γ, ε, G, hε, hG, hx, hγ⟩
    let I : Ideal (MvPolynomial (Fin n) ℝ) :=
      { carrier := {P | ∀ t ∈ Set.Ioo (-ε) ε, eval (γ t) P = 0}
        zero_mem' := fun _ _ => map_zero _
        add_mem' := fun ha hb t ht => by rw [map_add, ha t ht, hb t ht, zero_add]
        smul_mem' := fun a _ hb t ht => by rw [smul_eq_mul, map_mul, hb t ht, mul_zero] }
    obtain ⟨m, Q, hQ⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
      (isNoetherian_def.mp inferInstance I)
    have mem (i) : Q i ∈ I := hQ ▸ Submodule.subset_span (Set.mem_range_self i)
    have hd (i) : mkDerivation ℝ F (Q i) ∈ I := by
      intro t ht
      apply (chain (hγ t ht).1 (Q i)).unique
      apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using mem i s hs
    have coeff (i) := Ideal.mem_span_range_iff_exists_fun.mp
      (show mkDerivation ℝ F (Q i) ∈ Ideal.span (Set.range Q) from by rw [Ideal.span, hQ]; exact hd i)
    choose A hA using coeff
    refine ⟨m, Q, A, ?_, ?_, fun i => (hA i).symm⟩
    · by_contra! hz
      have hGI : G ∈ I := fun t ht => (hγ t ht).2
      rw [← hQ, Submodule.mem_span_range_iff_exists_fun] at hGI
      obtain ⟨c, hc⟩ := hGI
      exact hG (by simpa [hz] using hc.symm)
    · intro i
      rw [← hx]
      exact mem i 0 ⟨neg_lt_zero.mpr hε, hε⟩
  · rintro ⟨m, Q, A, ⟨k, hk⟩, hx, hA⟩
    have hF : ContDiff ℝ 1 (fieldValue F) := contDiff_pi.mpr fun i => smooth (F i)
    obtain ⟨γ, h0, ε, hε, hγ⟩ :=
      (hF.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
    simp only [zero_sub, zero_add] at hγ
    have hd : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (fieldValue F (γ t)) t := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with t ht using hγ t ht
    let V : ((Fin n → ℝ) × (Fin m → ℝ)) → ((Fin n → ℝ) × (Fin m → ℝ)) :=
      fun z => (fieldValue F z.1, fun i => ∑ j, eval z.1 (A i j) * z.2 j)
    have hv : ContDiff ℝ 1 V := by
      apply (hF.comp contDiff_fst).prodMk
      apply contDiff_pi.mpr
      intro i
      exact ContDiff.sum fun j _ => ((smooth (A i j)).comp contDiff_fst).mul
        ((contDiff_apply ℝ ℝ j).comp contDiff_snd)
    let f := fun t => (γ t, fun i => eval (γ t) (Q i))
    let g := fun t => (γ t, (0 : Fin m → ℝ))
    have hf : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (V (f t)) t := by
      filter_upwards [hd] with t ht
      apply ht.prodMk
      apply hasDerivAt_pi.mpr
      intro i
      simpa only [hA, map_sum, map_mul, V, f] using chain ht (Q i)
    have hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (V (g t)) t := by
      filter_upwards [hd] with t ht
      simp [V, g]
      exact ht.prodMk (hasDerivAt_const t (0 : Fin m → ℝ))
    have he : f 0 = g 0 := Prod.ext rfl (funext fun i => by simp [f, g, h0, hx])
    obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp (hd.and (uniqueLocal hv hf hg he))
    refine ⟨γ, δ, Q k, hδ, hk, h0, fun t ht => ?_⟩
    have h := H (y := t) (by rw [Real.dist_eq, sub_zero, abs_lt]; exact ht)
    exact ⟨h.1, congrArg (fun z => z.2 k) h.2⟩
