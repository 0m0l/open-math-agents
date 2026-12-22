import OMAStatements.S_mo_461286
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_461286 Filter Topology

def dumD : HigherRankData where
  classes := fun _ => Unit
  twist := fun _ x => x
  unramified := fun _ _ => True
  satake := fun _ _ _ => 0

noncomputable def chiA (z : ℂ) : HeckeCharacter :=
  ⟨1, one_pos, 1, DirichletCharacter.isPrimitive_one_level_one, z⟩

theorem sat_chiA (z : ℂ) (p : Nat.Primes) (i : Fin 1) :
    satake dumD (n := 0) (chiA z) p i = (((p : ℕ) : ℂ)) ^ (-z) := by
  show (1 : DirichletCharacter ℂ 1) ((p : ℕ)) * _ = _
  rw [MulChar.one_apply (isUnit_of_subsingleton _), one_mul]
  rfl

theorem zeta_mero : MeromorphicOn riemannZeta Set.univ := by
  intro x _
  by_cases hx : x = 1
  · subst hx
    refine ⟨2, ?_⟩
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact ((differentiableAt_id.sub_const 1).pow 2).smul (differentiableAt_riemannZeta hz)
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have h1 : Tendsto (fun s : ℂ => (s - 1) * ((s - 1) * riemannZeta s)) (𝓝[≠] 1)
          (𝓝 ((1 - 1) * 1)) := by
        refine Tendsto.mul ?_ riemannZeta_residue_one
        exact tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.sub continuous_const).tendsto 1)
      simp only [sub_self, zero_mul] at h1
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, smul_eq_mul,
        zero_mul]
      refine h1.congr fun s => ?_
      ring
  · refine ⟨0, ?_⟩
    simp only [pow_zero, one_smul]
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · have : ∀ᶠ z in 𝓝 x, z ≠ 1 := isOpen_ne.mem_nhds hx
      filter_upwards [nhdsWithin_le_nhds this] with z hz
      exact differentiableAt_riemannZeta hz
    · exact (differentiableAt_riemannZeta hx).continuousAt

theorem zeta_not_analytic : ¬ AnalyticAt ℂ riemannZeta 1 := by
  intro h
  have hc := h.continuousAt
  have h1 : Tendsto (fun s : ℂ => (s - 1) * riemannZeta s) (𝓝[≠] 1)
      (𝓝 ((1 - 1) * riemannZeta 1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds
      (((continuous_id.sub continuous_const).tendsto 1).mul hc)
  have := tendsto_nhds_unique h1 riemannZeta_residue_one
  simp at this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461286.main) := by
  intro h
  have hc := h dumD (n := 0) (m := 0) (chiA (1 / 2)) (chiA (-1 / 2)) ?_ ∅ ?_ riemannZeta ?_ 1
    (by simp)
  · exact zeta_not_analytic hc
  · intro hh t heq
    have := congrArg (fun χ : CuspidalClass dumD 0 => (show HeckeCharacter from χ).exponent.re) heq
    simp [twist, chiA] at this
    norm_num at this
  · intro p _
    refine ⟨?_, ?_⟩ <;> simp [unramified, chiA] <;> exact p.2.ne_one
  · refine ⟨zeta_mero, 1, fun s hs => ?_⟩
    have key := riemannZeta_eulerProduct_hasProd hs
    have e : (fun p : {p : Nat.Primes // p ∉ (∅ : Finset Nat.Primes)} =>
        localFactor dumD (n := 0) (m := 0) (chiA (1 / 2)) (chiA (-1 / 2)) p.val s) =
        (fun p : Nat.Primes => (1 - (p : ℂ) ^ (-s))⁻¹) ∘
          (Equiv.subtypeUnivEquiv (fun p => Finset.notMem_empty p)) := by
      funext p
      have hp : ((p.val : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.val.2.ne_zero
      simp only [localFactor, sat_chiA, Function.comp_apply, Equiv.subtypeUnivEquiv_apply]
      congr 2
      rw [← Complex.cpow_add _ _ hp]
      norm_num
    rw [e, Equiv.hasProd_iff]
    exact key
