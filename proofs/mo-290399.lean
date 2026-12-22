-- Credit: @longvvy
import OMAStatements.S_mo_290399
import Mathlib

/-!
# Dual irreducible implies irreducible (MathOverflow 290399)

The answer is yes. If `W` is a closed invariant subspace of `V` with `0 ≠ W ≠ V`, its
annihilator `W⊥` in the strong dual is closed (evaluations are continuous) and invariant
under the dual action. A non-archimedean Hahn–Banach theorem over the spherically complete
field `ℚ_[p]` (Ingleton) shows `W⊥ ≠ 0` (separate a point outside `W` from `W`) and
`W⊥ ≠ V'` (find a continuous form not vanishing at a nonzero point of `W`).

Spherical completeness of `ℚ_[p]` is obtained from properness: pairwise intersecting
ultrametric balls have the finite intersection property, and closed balls are compact.
-/

open OMA.S_mo_290399

namespace OMA.P290399

section HahnBanach

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]

/-- One-step extension: the needed value exists, by spherical completeness of `ℚ_[p]`. -/
theorem exists_value (N : V → ℝ) (hN0 : ∀ x, 0 ≤ N x)
    (hNadd : ∀ x y, N (x + y) ≤ max (N x) (N y))
    (hNsmul : ∀ (c : ℚ_[p]) x, N (c • x) = ‖c‖ * N x)
    (f : V →ₗ.[ℚ_[p]] ℚ_[p]) (hf : ∀ x : f.domain, ‖f x‖ ≤ N x) (y : V) :
    ∃ a : ℚ_[p], ∀ x : f.domain, ‖f x + a‖ ≤ N ((x : V) + y) := by
  classical
  have hneg : ∀ z, N (-z) = N z := fun z => by
    rw [← neg_one_smul ℚ_[p] z, hNsmul, norm_neg, norm_one, one_mul]
  have pair : ∀ x x' : f.domain,
      dist (-f x) (-f x') ≤ max (N ((x : V) + y)) (N ((x' : V) + y)) := by
    intro x x'
    rw [dist_eq_norm, neg_sub_neg, ← LinearPMap.map_sub]
    refine (hf (x' - x)).trans ?_
    have : ((x' - x : f.domain) : V) = ((x' : V) + y) + -((x : V) + y) := by
      push_cast; abel
    rw [this]
    refine (hNadd _ _).trans ?_
    rw [hneg, max_comm]
  let t : f.domain → Set ℚ_[p] := fun x => Metric.closedBall (-f x) (N ((x : V) + y))
  have hfin : ∀ u : Finset f.domain,
      (Metric.closedBall (0 : ℚ_[p]) (N y) ∩ ⋂ i ∈ u, t i).Nonempty := by
    intro u
    obtain ⟨m, -, hm⟩ := Finset.exists_min_image (insert 0 u)
      (fun x : f.domain => N ((x : V) + y)) (Finset.insert_nonempty _ _)
    refine ⟨-f m, ?_, ?_⟩
    · have h := pair m 0
      have h0 := hm 0 (Finset.mem_insert_self _ _)
      simp only [ZeroMemClass.coe_zero, zero_add, LinearPMap.map_zero, neg_zero] at h h0
      rw [Metric.mem_closedBall]
      exact h.trans (max_le h0 le_rfl)
    · rw [Set.mem_iInter₂]
      intro i hi
      have h := pair m i
      have h0 := hm i (Finset.mem_insert_of_mem hi)
      rw [Metric.mem_closedBall]
      exact h.trans (max_le h0 le_rfl)
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℚ_[p]) (N y)).inter_iInter_nonempty t
    (fun _ => Metric.isClosed_closedBall) hfin
  refine ⟨a, fun x => ?_⟩
  have hx := Set.mem_iInter.1 ha x
  rw [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add, add_comm] at hx
  exact hx

theorem step (N : V → ℝ) (hN0 : ∀ x, 0 ≤ N x)
    (hNadd : ∀ x y, N (x + y) ≤ max (N x) (N y))
    (hNsmul : ∀ (c : ℚ_[p]) x, N (c • x) = ‖c‖ * N x)
    (f : V →ₗ.[ℚ_[p]] ℚ_[p]) (hf : ∀ x : f.domain, ‖f x‖ ≤ N x) (hdom : f.domain ≠ ⊤) :
    ∃ g, f < g ∧ ∀ x : g.domain, ‖g x‖ ≤ N x := by
  obtain ⟨y, -, hy⟩ : ∃ y ∈ ⊤, y ∉ f.domain := SetLike.exists_of_lt (lt_top_iff_ne_top.2 hdom)
  obtain ⟨a, ha⟩ := exists_value N hN0 hNadd hNsmul f hf y
  refine ⟨f.supSpanSingleton y a hy, ?_, ?_⟩
  · refine lt_iff_le_not_ge.2 ⟨f.left_le_sup _ _, fun H => ?_⟩
    replace H := LinearPMap.domain_mono.monotone H
    rw [LinearPMap.domain_supSpanSingleton, sup_le_iff, Submodule.span_le,
      Set.singleton_subset_iff] at H
    exact hy H.2
  · rintro ⟨z, hz⟩
    rcases Submodule.mem_sup.1 hz with ⟨x, hx, y', hy', rfl⟩
    rcases Submodule.mem_span_singleton.1 hy' with ⟨c, rfl⟩
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx, RingHom.id_apply]
    by_cases hc : c = 0
    · subst hc
      simpa using hf ⟨x, hx⟩
    · have h1 := ha (c⁻¹ • ⟨x, hx⟩)
      have e1 : f ⟨x, hx⟩ + c • a = c * (f (c⁻¹ • ⟨x, hx⟩) + a) := by
        rw [LinearPMap.map_smul, smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc,
          mul_inv_cancel₀ hc, one_mul]
      have e2 : x + c • y = c • (((c⁻¹ • ⟨x, hx⟩ : f.domain) : V) + y) := by
        rw [Submodule.coe_smul, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
      show ‖f ⟨x, hx⟩ + c • a‖ ≤ N (x + c • y)
      rw [e1, e2, norm_mul, hNsmul]
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

theorem exists_top (N : V → ℝ) (hN0 : ∀ x, 0 ≤ N x)
    (hNadd : ∀ x y, N (x + y) ≤ max (N x) (N y))
    (hNsmul : ∀ (c : ℚ_[p]) x, N (c • x) = ‖c‖ * N x)
    (f : V →ₗ.[ℚ_[p]] ℚ_[p]) (hf : ∀ x : f.domain, ‖f x‖ ≤ N x) :
    ∃ g ≥ f, g.domain = ⊤ ∧ ∀ x : g.domain, ‖g x‖ ≤ N x := by
  set S := { g : V →ₗ.[ℚ_[p]] ℚ_[p] | ∀ x : g.domain, ‖g x‖ ≤ N x }
  have hSc : ∀ c, c ⊆ S → IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcs c_chain y hy
    have cne : c.Nonempty := ⟨y, hy⟩
    have hcd : DirectedOn (· ≤ ·) c := c_chain.directedOn
    refine ⟨LinearPMap.sSup c hcd, ?_, fun _ ↦ LinearPMap.le_sSup hcd⟩
    rintro ⟨x, hx⟩
    have hdir : DirectedOn (· ≤ ·) (LinearPMap.domain '' c) :=
      directedOn_image.2 (hcd.mono LinearPMap.domain_mono.monotone)
    rcases (Submodule.mem_sSup_of_directed (cne.image _) hdir).1 hx with
      ⟨_, ⟨g, hgc, rfl⟩, hgx⟩
    have hle : g ≤ LinearPMap.sSup c hcd := LinearPMap.le_sSup _ hgc
    have heq : g ⟨x, hgx⟩ = LinearPMap.sSup c hcd ⟨x, hx⟩ := hle.2 rfl
    rw [← heq]
    exact hcs hgc ⟨x, hgx⟩
  obtain ⟨q, hpq, hqs, hq⟩ := zorn_le_nonempty₀ S hSc f hf
  refine ⟨q, hpq, ?_, hqs⟩
  contrapose! hq
  rcases step N hN0 hNadd hNsmul q hqs hq with ⟨r, hqr, hr⟩
  exact ⟨r, hr, hqr.le, fun hrq ↦ hqr.ne' <| hrq.antisymm hqr.le⟩

/-- Non-archimedean Hahn–Banach over `ℚ_[p]`. -/
theorem hahn_banach (N : V → ℝ) (hN0 : ∀ x, 0 ≤ N x)
    (hNadd : ∀ x y, N (x + y) ≤ max (N x) (N y))
    (hNsmul : ∀ (c : ℚ_[p]) x, N (c • x) = ‖c‖ * N x)
    (f : V →ₗ.[ℚ_[p]] ℚ_[p]) (hf : ∀ x : f.domain, ‖f x‖ ≤ N x) :
    ∃ g : V →ₗ[ℚ_[p]] ℚ_[p], (∀ x : f.domain, g x = f x) ∧ ∀ x, ‖g x‖ ≤ N x := by
  rcases exists_top N hN0 hNadd hNsmul f hf with
    ⟨⟨g_dom, g⟩, ⟨-, hfg⟩, rfl : g_dom = ⊤, hgs⟩
  refine ⟨g.comp (LinearMap.id.codRestrict ⊤ fun _ ↦ trivial), ?_, ?_⟩
  · exact fun x => (hfg rfl).symm
  · exact fun x => hgs ⟨x, _⟩

end HahnBanach

section Separation

variable {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
  [TopologicalSpace V] {ι : Type*}

/-- A point outside a closed subspace is separated from it by a continuous linear form. -/
theorem separate {q : SeminormFamily ℚ_[p] V ι} (hq : WithSeminorms q)
    (hna : ∀ i x y, q i (x + y) ≤ max (q i x) (q i y))
    (M : Submodule ℚ_[p] V) (hM : IsClosed (M : Set V)) (v0 : V) (hv0 : v0 ∉ M) :
    ∃ l : StrongDual ℚ_[p] V, (∀ w ∈ M, l w = 0) ∧ l v0 = 1 := by
  obtain ⟨t, r, hr, hball⟩ := (hq.mem_nhds_iff v0 _).1 (hM.isOpen_compl.mem_nhds hv0)
  set S := t.sup q with hS
  have hSna : ∀ x y, S (x + y) ≤ max (S x) (S y) := by
    intro x y
    apply Seminorm.finset_sup_apply_le (le_max_of_le_left (apply_nonneg _ _))
    intro i hi
    exact (hna i x y).trans
      (max_le_max (Seminorm.le_finset_sup_apply hi) (Seminorm.le_finset_sup_apply hi))
  let N : V → ℝ := fun x => r⁻¹ * S x
  have hr' : 0 ≤ r⁻¹ := (inv_pos.2 hr).le
  have hN0 : ∀ x, 0 ≤ N x := fun x => mul_nonneg hr' (apply_nonneg _ _)
  have hNadd : ∀ x y, N (x + y) ≤ max (N x) (N y) := by
    intro x y
    show r⁻¹ * S (x + y) ≤ max (r⁻¹ * S x) (r⁻¹ * S y)
    rw [← mul_max_of_nonneg _ _ hr']
    exact mul_le_mul_of_nonneg_left (hSna x y) hr'
  have hNsmul : ∀ (c : ℚ_[p]) x, N (c • x) = ‖c‖ * N x := by
    intro c x
    show r⁻¹ * S (c • x) = ‖c‖ * (r⁻¹ * S x)
    rw [map_smul_eq_mul]
    ring
  let f0 : V →ₗ.[ℚ_[p]] ℚ_[p] := ⟨M, 0⟩
  have hv0' : v0 ∉ f0.domain := hv0
  let f1 := f0.supSpanSingleton v0 1 hv0'
  have hf1 : ∀ x : f1.domain, ‖f1 x‖ ≤ N x := by
    rintro ⟨z, hz⟩
    rcases Submodule.mem_sup.1 hz with ⟨x, hx, y', hy', rfl⟩
    rcases Submodule.mem_span_singleton.1 hy' with ⟨c, rfl⟩
    rw [LinearPMap.supSpanSingleton_apply_mk _ _ _ _ _ hx, RingHom.id_apply]
    have h0 : f0 ⟨x, hx⟩ = 0 := rfl
    rw [h0, zero_add, smul_eq_mul, mul_one]
    by_cases hc : c = 0
    · subst hc
      simpa using hN0 _
    · have hmem : -(c⁻¹ • x) ∈ M := M.neg_mem (M.smul_mem _ hx)
      have hnot : -(c⁻¹ • x) ∉ S.ball v0 r := fun h => hball h hmem
      rw [Seminorm.mem_ball, not_lt] at hnot
      have e : -(c⁻¹ • x) - v0 = -(c⁻¹ • (x + c • v0)) := by
        rw [smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]
        abel
      rw [e, map_neg_eq_map, map_smul_eq_mul, norm_inv] at hnot
      have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
      show ‖c‖ ≤ r⁻¹ * S (x + c • v0)
      rw [le_inv_mul_iff₀ hr]
      calc r * ‖c‖ = ‖c‖ * r := mul_comm _ _
        _ ≤ S (x + c • v0) := (le_inv_mul_iff₀ hcpos).1 hnot
  obtain ⟨g, hg, hgN⟩ := hahn_banach N hN0 hNadd hNsmul f1 hf1
  have hgc : Continuous g := by
    refine WithSeminorms.continuous_normedSpace_rng ℚ_[p] hq g ⟨t, ⟨r⁻¹, hr'⟩, ?_⟩
    intro x
    simp only [Seminorm.comp_apply, coe_normSeminorm, NNReal.smul_def, NNReal.coe_mk,
      smul_eq_mul]
    exact hgN x
  refine ⟨⟨g, hgc⟩, fun w hw => ?_, ?_⟩
  · show g w = 0
    rw [hg ⟨w, Submodule.mem_sup_left hw⟩]
    exact LinearPMap.supSpanSingleton_apply_mk_of_mem f0 1 hv0' (x' := w) hw
  · show g v0 = 1
    rw [hg ⟨v0, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)⟩]
    exact LinearPMap.supSpanSingleton_apply_self f0 1 hv0'

end Separation

end OMA.P290399

open OMA.P290399 in
theorem OMA.solution : type_of% @OMA.S_mo_290399.main := by
  intro p _ 𝔤 _ _ V _ _ _ _ _ _ _ _ hLC _ hcont hdual W hWc hWinv
  obtain ⟨ι, q, hq, hna⟩ := hLC
  by_contra hcon
  push_neg at hcon
  obtain ⟨hW0, hW1⟩ := hcon
  let A : Submodule ℚ_[p] (StrongDual ℚ_[p] V) :=
    { carrier := {l | ∀ w ∈ W, l w = 0}
      add_mem' := fun {a b} ha hb w hw => by
        simp [ha w hw, hb w hw]
      zero_mem' := fun w _ => rfl
      smul_mem' := fun c l hl w hw => by
        simp [hl w hw] }
  have hAc : IsClosed (A : Set (StrongDual ℚ_[p] V)) := by
    have : (A : Set (StrongDual ℚ_[p] V)) = ⋂ w ∈ W, {l | l w = 0} := by
      ext l
      simp [A]
    rw [this]
    exact isClosed_biInter fun w _ => isClosed_eq (continuous_eval_const w) continuous_const
  have hAinv : ∀ X : 𝔤, ∀ l ∈ A, dualAct p hcont X l ∈ A := by
    intro X l hl w hw
    have h := hl _ (hWinv X w hw)
    show (dualAct p hcont X l) w = 0
    simp only [dualAct, ContinuousLinearMap.neg_apply, ContinuousLinearMap.coe_comp',
      Function.comp_apply]
    rw [neg_eq_zero]
    exact h
  rcases hdual A hAc hAinv with hA | hA
  · obtain ⟨v0, hv0⟩ : ∃ v, v ∉ W := by
      by_contra h
      push_neg at h
      exact hW1 (eq_top_iff.2 fun v _ => h v)
    obtain ⟨l, hlW, hl1⟩ := separate hq hna W hWc v0 hv0
    have hlA : l ∈ A := hlW
    rw [hA, Submodule.mem_bot] at hlA
    rw [hlA] at hl1
    simp at hl1
  · obtain ⟨w0, hw0W, hw0⟩ := (Submodule.ne_bot_iff W).1 hW0
    have hbot : IsClosed ((⊥ : Submodule ℚ_[p] V) : Set V) := by
      rw [Submodule.bot_coe]
      exact isClosed_singleton
    obtain ⟨l, -, hl1⟩ := separate hq hna ⊥ hbot w0 (by simpa using hw0)
    have hlA : l ∈ A := by rw [hA]; trivial
    have := hlA w0 hw0W
    rw [hl1] at this
    exact one_ne_zero this
