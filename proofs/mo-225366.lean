import OMAStatements.S_mo_225366
import Mathlib

-- Problem: mo-225366
-- Upstream: https://mathoverflow.net/questions/225366
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Filter Function
open scoped ContDiff Manifold Topology


namespace OMA.P_mo_225366
open OMA.S_mo_225366

theorem slice {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (φ : LocalFlow n M) {t : ℝ} {x : M} (h : (t, x) ∈ φ.domain) :
    MDifferentiableAt 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun t) x := by
  have h1 := (φ.smooth.contMDiffAt (φ.isOpen_domain.mem_nhds h))
  have h2 : ContMDiffAt 𝓘(ℝ, Euc n) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Euc n)) ∞
      (fun y : M => ((t, y) : ℝ × M)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have h3 := ContMDiffAt.comp x (g := fun p : ℝ × M => φ.toFun p.1 p.2) h1 h2
  exact h3.mdifferentiableAt (by simp)

theorem congr_eval {n : ℕ} {M : Type}
    (a : M → Euc n → Euc n → ℝ) (f h : M → M) (x : M) (u v : Euc n)
    (A B : Euc n →L[ℝ] Euc n) (e : f x = h x) (e' : A = B) :
    a (f x) (A u) (A v) = a (h x) (B u) (B v) := by
  rw [e, e']

theorem key {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (φ : LocalFlow n M) (a : TensorEval n M) (x : M)
    (u v : TangentSpace 𝓘(ℝ, Euc n) x) :
    lieDerivative φ (lieDerivative φ a) x u v = deriv (deriv (pullbackAt φ a x u v)) 0 := by
  have ht : ∀ᶠ t : ℝ in 𝓝 0, (t, x) ∈ φ.domain :=
    (Continuous.prodMk_left x).continuousAt.eventually
      (φ.isOpen_domain.mem_nhds (φ.mem_zero x))
  apply Filter.EventuallyEq.deriv_eq
  filter_upwards [ht] with t ht
  have hc : ContinuousAt (φ.toFun t) x := (slice φ ht).continuousAt
  have e1 : ∀ᶠ p : ℝ × M in 𝓝 (0, x), (t, p.2) ∈ φ.domain := by
    have : ContinuousAt (fun p : ℝ × M => (t, p.2)) (0, x) := by fun_prop
    exact this.eventually (φ.isOpen_domain.mem_nhds ht)
  have e2 : ∀ᶠ p : ℝ × M in 𝓝 (0, x), (p.1, φ.toFun t p.2) ∈ φ.domain := by
    have : ContinuousAt (fun p : ℝ × M => (p.1, φ.toFun t p.2)) (0, x) :=
      continuousAt_fst.prodMk
        (ContinuousAt.comp (f := Prod.snd) (x := ((0 : ℝ), x)) hc continuousAt_snd)
    exact this.eventually (φ.isOpen_domain.mem_nhds (φ.mem_zero _))
  have e3 : ∀ᶠ p : ℝ × M in 𝓝 (0, x), (p.1 + t, p.2) ∈ φ.domain := by
    have : ContinuousAt (fun p : ℝ × M => (p.1 + t, p.2)) (0, x) := by fun_prop
    exact this.eventually (φ.isOpen_domain.mem_nhds (by simpa using ht))
  have e4 : ∀ᶠ p : ℝ × M in 𝓝 (0, x), (p.1, φ.toFun t p.2) ∈ φ.domain ∧
      φ.toFun (p.1 + t) p.2 = φ.toFun p.1 (φ.toFun t p.2) := by
    filter_upwards [e1, e2, e3] with p h1 h2 h3
    exact ⟨h2, φ.map_add h1 h2 h3⟩
  rw [nhds_prod_eq] at e4
  have e5 := e4.curry
  have e6 : (fun s => pullbackAt φ a (φ.toFun t x)
      (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun t) x u)
      (mfderiv 𝓘(ℝ, Euc n) 𝓘(ℝ, Euc n) (φ.toFun t) x v) s) =ᶠ[𝓝 0]
      fun s => pullbackAt φ a x u v (s + t) := by
    filter_upwards [e5] with s hs
    have hd := hs.self_of_nhds.1
    have he : φ.toFun (s + t) =ᶠ[𝓝 x] (φ.toFun s ∘ φ.toFun t) := hs.mono fun y hy => hy.2
    have hm := he.mfderiv_eq (I := 𝓘(ℝ, Euc n)) (I' := 𝓘(ℝ, Euc n))
    have hcomp := mfderiv_comp x (slice φ hd) (slice φ ht)
    exact (congr_eval a (φ.toFun (s + t)) (φ.toFun s ∘ φ.toFun t) x u v _ _
      he.self_of_nhds (hm.trans hcomp)).symm
  have e7 := e6.deriv_eq
  rw [deriv_comp_add_const, zero_add] at e7
  exact e7

end OMA.P_mo_225366

theorem OMA.solution : type_of% @OMA.S_mo_225366.main := by
  intro n M _ _ _ φ g
  have h := OMA.P_mo_225366.key φ (OMA.S_mo_225366.metricEval g)
  refine ⟨h, ?_⟩
  simp only [h]
