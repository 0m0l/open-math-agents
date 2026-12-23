import OMAStatements.S_mo_461286
import Mathlib

-- Problem: mo-461286
-- Upstream: https://mathoverflow.net/questions/461286
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_461286
open OMA.S_mo_461286 Filter Topology

noncomputable def chi (z : ℂ) : HeckeCharacter :=
  ⟨1, by decide, 1, DirichletCharacter.isPrimitive_one_level_one, z⟩

lemma mero : MeromorphicOn riemannZeta Set.univ := by
  intro z _
  by_cases hz : z = 1
  · subst z
    have hc : MeromorphicAt completedRiemannZeta 1 := by
      have hi : MeromorphicAt (fun s : ℂ => s) 1 := analyticAt_id.meromorphicAt
      have ho : MeromorphicAt (fun _ : ℂ => (1 : ℂ)) 1 := analyticAt_const.meromorphicAt
      exact ((differentiable_completedZeta₀.analyticAt 1).meromorphicAt.sub
        (ho.div hi) |>.sub (ho.div (ho.sub hi))).congr
          (Eventually.of_forall fun s => (completedRiemannZeta_eq s).symm)
    apply (hc.mul (Complex.differentiable_Gammaℝ_inv.analyticAt 1).meromorphicAt).congr
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds
      (show (1 : ℂ) ≠ 0 from one_ne_zero))] with s hs
    exact (div_eq_mul_inv _ _).symm.trans (riemannZeta_def_of_ne_zero hs).symm
  · have hd : DifferentiableOn ℂ riemannZeta {s | s ≠ 1} :=
      fun _ h => (differentiableAt_riemannZeta h).differentiableWithinAt
    exact (hd.analyticAt (isOpen_ne.mem_nhds hz)).meromorphicAt

lemma counter (D : HigherRankData) : ¬ Claim D := by
  intro h
  have hn : NoTwist D (n := 0) (m := 0) (chi 1) (chi (-1)) := by
    intro e t he
    cases e
    have hh := congrArg (fun x : HeckeCharacter => x.exponent.re) he
    norm_num [twist, chi] at hh
  have hc : IsContinuation D (n := 0) (m := 0) (chi 1) (chi (-1)) ∅ riemannZeta := by
    refine ⟨mero, 1, fun s hs => ?_⟩
    let e : {p : Nat.Primes // p ∉ (∅ : Finset Nat.Primes)} ≃ Nat.Primes :=
      ⟨Subtype.val, fun p => ⟨p, by simp⟩, fun _ => rfl, fun _ => rfl⟩
    have hp := e.hasProd_iff.mpr (riemannZeta_eulerProduct_hasProd hs)
    convert hp using 1
    funext p
    have hne : ((p.val : ℕ) : ℂ) ≠ 0 := by exact_mod_cast p.val.property.ne_zero
    have hu : (1 : DirichletCharacter ℂ 1) (p.val : ℕ) = 1 := by
      rw [Subsingleton.elim ((p.val : ℕ) : ZMod 1) 1, map_one]
    simp [localFactor, satake, chi, Complex.cpow_neg, hne, e]
    let a := (1 : DirichletCharacter ℂ 1) (p.val : ℕ)
    let x := ((p.val : ℕ) : ℂ)
    change a * x⁻¹ * (a * x) = 1
    unfold a x
    rw [hu]
    simp [hne]
  have ha := h (n := 0) (m := 0) _ _ hn ∅ (by
    intro p _
    simp [unramified, chi, p.property.not_dvd_one]) riemannZeta hc 1 rfl
  have ht : ContinuousWithinAt (fun s : ℂ => (s - 1) * riemannZeta s) ({1} : Set ℂ)ᶜ 1 :=
    ((continuousAt_id.sub continuousAt_const).mul ha.continuousAt).continuousWithinAt
  have he := tendsto_nhds_unique riemannZeta_residue_one (show
    Tendsto (fun s => (s - 1) * riemannZeta s) (𝓝[≠] 1) (𝓝 ((1 - 1) * riemannZeta 1)) from ht)
  simp at he

end OMA.Aux_mo_461286

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461286.main) := by
  intro h
  let D : OMA.S_mo_461286.HigherRankData :=
    ⟨fun _ => Unit, fun _ x => x, fun _ _ => True, fun _ _ _ => 0⟩
  exact OMA.Aux_mo_461286.counter D (h D)
