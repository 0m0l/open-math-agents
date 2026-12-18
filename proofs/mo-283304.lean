import OMAStatements.S_mo_283304
import Mathlib

open OMA.S_mo_283304 OMA.S_mo_283304.Diagram Filter Topology

-- Shorter direct proof, adapted from the solution in PR #179256.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/proofs/mo-283304.lean#L5-L16 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/proofs/mo-283304.lean#L18-L117 (via LTS Wiki)
theorem OMA.solution : type_of% @OMA.S_mo_283304.main := by
  classical
  intro V F _ _ D r hr hV hF hn geom k
  -- Corner rises only use vertices of the same facet.
  have defect_eq (h : V → ℝ) (s : F → Slope) (c : F → ℝ)
      (he : ∀ f v, h v = s f (D.pos v) + c f ↔ D.onFace f v) (v : V) :
      D.defect (fun _ a b => h b - h a) v = D.defect (fun f a b => s f (D.pos b - D.pos a)) v := by
    unfold defect
    congr 1
    apply Finset.sum_congr rfl
    intro f _
    by_cases p : D.onFace f v
    · simp [p, (he _ _).mpr p, (he _ _).mpr (hn _ _ p).1, (he _ _).mpr (hn _ _ p).2, map_sub]
    · simp [p]
  constructor
  · rintro ⟨H, _, hz, hp, hk⟩
    choose s c hs _ he using hp
    -- Finitely many strict inequalities persist under one common perturbation.
    have gap : ∀ᶠ ε : ℝ in 𝓝 0, ∀ f v,
        H (D.pos v) + (if D.onFace f v then 0 else ε) ≤ s f (D.pos v) + c f := by
      simp only [eventually_all]
      intro f v
      by_cases p : D.onFace f v
      · simp [p, (he f v).mpr p]
      simp only [p, if_false, ← le_sub_iff_add_le']
      exact eventually_le_nhds (sub_pos.mpr (lt_of_le_of_ne
        (hs f _ (subset_convexHull ℝ _ (Set.mem_range_self v))) (mt (he f v).mp p)))
    obtain ⟨ε, hε, ht⟩ := gap.exists_gt
    refine ⟨s, ε, hε, ?_, fun v hv => (defect_eq (H ∘ D.pos) s c he v).symm.trans (hk v hv)⟩
    have path {a b t} (p : Walk (D.Step s ε) a b t) : H (D.pos b) - H (D.pos a) ≤ t := by
      induction p with
      | nil => simp
      | @snoc b w _ _ _ e ih =>
        cases e with
        | face f _ _ hv d hd =>
          rw [map_sub, hd]
          linarith [(he f b).mpr hv, ht f w]
        | rim _ _ hb hw =>
          linarith [hz _ ((geom.rim b).mp hb), hz _ ((geom.rim w).mp hw)]
    intro v t p
    simpa using path p
  · rintro ⟨s, ε, hε, cy, hk⟩
    -- Every pair has a direct arc. The return arc bounds all costs below.
    let E := D.Step s ε
    have edge (a b) : ∃ t, E a b t := by
      obtain ⟨f, hf⟩ := hV a
      exact ⟨_, Step.face f a b hf _ rfl⟩
    let S (v : V) : Set ℝ := {t | Walk E r v t}
    let h (v) := sInf (S v) - sInf (S r)
    have diff {a b t} (e : E a b t) : h b - h a ≤ t := by
      obtain ⟨_, ea⟩ := edge r a
      obtain ⟨y, eb⟩ := edge b r
      simp only [h, sub_sub_sub_cancel_right]
      rw [sub_le_comm]
      refine le_csInf ⟨_, (Walk.nil _).snoc ea⟩ fun x p => sub_le_iff_le_add.mpr ?_
      exact csInf_le ⟨-y, fun z q => by linarith [cy r _ (Walk.snoc q eb)]⟩ (Walk.snoc p e)
    have zero (v) (hv : D.boundary v) : h v = 0 := by
      linarith [diff (Step.rim r v hr hv), diff (Step.rim v r hv hr), show h r = 0 from sub_self _]
    choose a ha using hF
    let c (f) := h (a f) - s f (D.pos (a f))
    have support (f w) : h w ≤ s f (D.pos w) + c f ∧
        (h w = s f (D.pos w) + c f ↔ D.onFace f w) := by
      have h₁ := diff (Step.face f _ w (ha f) _ rfl)
      by_cases hw : D.onFace f w
      · have h₂ := diff (Step.face f w (a f) hw _ rfl)
        simp [hw, ha, map_sub, c] at h₁ h₂ ⊢
        constructor <;> linarith
      · simp [hw, map_sub, c] at h₁ ⊢
        constructor <;> linarith
    -- The equalizer of a plane with the lower envelope is an intersection of halfspaces.
    let : Nonempty F := ⟨(hV r).choose⟩
    let H (x : Plane) := ⨅ f, s f x + c f
    have upper (x f) : H x ≤ s f x + c f := ciInf_le (Set.finite_range _).bddBelow f
    have agree (f x) (hx : x ∈ cell D f) : H x = s f x + c f := by
      refine le_antisymm (upper _ _) (le_ciInf fun g => ?_)
      rw [add_comm (s g x), ← sub_le_sub_iff]
      apply convexHull_min _ (convex_halfSpace_le (s f - s g).isLinear (c g - c f)) hx
      rintro _ ⟨v, hv, rfl⟩
      simp only [Set.mem_ofPred_eq, LinearMap.sub_apply, sub_le_sub_iff]
      rw [← (support f v).2.mpr hv, add_comm]
      exact (support g v).1
    have vert (v) : H (D.pos v) = h v := by
      obtain ⟨f, hf⟩ := hV v
      exact (agree _ _ ((geom.incidence _ _).mp hf)).trans ((support _ _).2.mpr hf).symm
    refine ⟨H, ⟨convex_convexHull .., ?_⟩, ?_, ?_, ?_⟩
    · intro x _ y _ a b ha hb hab
      apply le_ciInf
      intro f
      simp only [map_add, map_smul, smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (upper x f) ha, mul_le_mul_of_nonneg_left (upper y f) hb,
        congrArg (· * c f) hab]
    · intro x hx
      have closedP : IsClosed (poly D) := ((Set.finite_range D.pos).isCompact_convexHull ℝ).isClosed
      have hin := frontier_subset_iff_isClosed.mpr closedP hx
      rw [geom.cover] at hin
      obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hin
      rw [agree _ _ hf, ← eq_neg_iff_add_eq_zero]
      apply convexHull_min _ (convex_hyperplane (s f).isLinear (-c f)) (geom.rimSpan f ⟨hx, hf⟩)
      rintro _ ⟨v, ⟨hv, hb⟩, rfl⟩
      exact eq_neg_iff_add_eq_zero.mpr (((support _ _).2.mpr hv).symm.trans (zero _ hb))
    · exact fun f => ⟨s f, c f, fun x _ => upper x f, agree f, fun v => by
        rw [vert]
        exact (support _ _).2⟩
    · intro v hv
      simp only [vert]
      exact (defect_eq h s c (fun f w => (support f w).2) v).trans (hk v hv)
