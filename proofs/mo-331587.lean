import OMAStatements.S_mo_331587
import Mathlib
open OMA.S_mo_331587 TopologicalSpace
open scoped Topology
private abbrev Ops (n : ℕ) := E n →L[ℝ] E n
private def orth (n : ℕ) : Set (Ops n) := {f | ∀ x, ‖f x‖ = ‖x‖}
private theorem compactOrth (n : ℕ) : IsCompact (orth n) := by
  apply (isCompact_closedBall (0 : Ops n) 1).of_isClosed_subset
  · rw [show orth n = ⋂ x : E n, {f : Ops n | ‖f x‖ = ‖x‖} by
      ext f
      simp [orth]
    ]
    exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
  · intro f hf
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact f.opNorm_le_bound zero_le_one fun x => by rw [hf x, one_mul]

private abbrev orb {n} (K : Body n) := Set.range fun g : E n ≃ₗᵢ[ℝ] E n => K.val.map g g.continuous
private theorem memOwn {n} (K : Body n) : K.val ∈ orb K := by
  refine ⟨LinearIsometryEquiv.refl ℝ _, NonemptyCompacts.ext ?_⟩
  simp
private theorem incl {n} {K L : Body n} (r : rel K L) : orb L ⊆ orb K := by
  obtain ⟨a,ha⟩ := r
  rintro _ ⟨b,rfl⟩
  refine ⟨a.trans b, NonemptyCompacts.ext ?_⟩
  simp only [NonemptyCompacts.coe_map, LinearIsometryEquiv.coe_trans]
  rw [Set.image_comp, ha]
private theorem revRel {n} {K L : Body n} (r : rel K L) : rel L K := by
  obtain ⟨a,ha⟩ := r
  refine ⟨a.symm, ?_⟩
  rw [← ha, Set.image_image]
  simp
private theorem compactOrb {n} (K : Body n) : IsCompact (orb K) := by
  let F := fun f : Ops n => K.val.map f f.continuous
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro f
    rw [Metric.continuousAt_iff]
    obtain ⟨R,hR⟩ := K.val.isCompact.isBounded.subset_closedBall (0 : E n)
    intro ε hε
    refine ⟨ε / (|R|+1), by positivity, ?_⟩
    intro g hg
    have B : dist (F g) (F f) ≤ ‖g-f‖ * (|R|+1) := by
      apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
      all_goals
        rintro _ ⟨x,hx,rfl⟩
        refine ⟨_, ⟨x,hx,rfl⟩, ?_⟩
        first | rw [dist_comm (f x)] | skip
        rw [dist_eq_norm]
        apply ((g-f).le_opNorm x).trans
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have := hR hx
        simp only [Metric.mem_closedBall, dist_zero_right] at this
        linarith [le_abs_self R]
    apply B.trans_lt
    rw [dist_eq_norm] at hg
    exact (lt_div_iff₀ (by positivity : 0 < |R|+1)).mp hg
  have he : orb K = F '' orth n := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.toContinuousLinearEquiv.toContinuousLinearMap, a.norm_map, rfl⟩
    · rintro ⟨a,ha,rfl⟩
      let l : E n →ₗᵢ[ℝ] E n := ⟨a.toLinearMap,ha⟩
      exact ⟨l.toLinearIsometryEquiv rfl, rfl⟩
  rw [he]
  exact (compactOrth n).image hc
private noncomputable def embedOrb {n} (K : Body n) : NonemptyCompacts (NonemptyCompacts (E n)) := ⟨⟨orb K, compactOrb K⟩, ⟨_,memOwn K⟩⟩
private noncomputable def emb {n} : Moduli n → NonemptyCompacts (NonemptyCompacts (E n)) := Quot.lift embedOrb fun _ _ h => NonemptyCompacts.ext (Set.Subset.antisymm (incl (revRel h)) (incl h))
theorem OMA.solution : type_of% @OMA.S_mo_331587.main := by
  intro n hn
  have inj : Function.Injective (@emb n) := by
    intro x y
    induction x using Quot.ind with | _ K =>
      induction y using Quot.ind with | _ L =>
        intro eq
        have h : orb K = orb L := congrArg (fun z : NonemptyCompacts (NonemptyCompacts (E n)) => (z : Set (NonemptyCompacts (E n)))) eq
        have hm := memOwn K
        rw [h] at hm
        obtain ⟨g,hg⟩ := hm
        exact Quot.sound (revRel ⟨g, congrArg (fun z : NonemptyCompacts (E n) => (z : Set (E n))) hg⟩)
  refine ⟨MetricSpace.induced emb inj inferInstance, fun K L => ?_⟩
  exact dist_comm (embedOrb K) (embedOrb L)
