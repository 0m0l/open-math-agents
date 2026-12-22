import OMAStatements.S_mo_481967
import Mathlib

-- Problem: mo-481967
-- Upstream: https://mathoverflow.net/questions/481967
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_481967

namespace OMA.Aux_mo_481967

variable {m : ℕ}

lemma sum_eq (f : Fin m → ℤ) : finSum f = ∑ i, f i := by
  induction m with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_castSucc, ih]; rfl

lemma count_eq (p : Fin m → Bool) :
    countFin p = ∑ i, if p i then 1 else 0 := by
  induction m with
  | zero => simp [countFin]
  | succ n ih => rw [countFin, Fin.sum_univ_castSucc, ih]; rfl

lemma bound (d : Fin m → ℤ) (T : OriRevIsometry d) : posCount d ≤ negCount d := by
  let E : ({i // 0 < d i} → ℤ) →ₗ[ℤ] (Fin m → ℤ) :=
    { toFun := fun v i => if h : 0 < d i then v ⟨i,h⟩ else 0
      map_add' := by intro x y; ext i; by_cases h : 0 < d i <;> simp [h]
      map_smul' := by intro c x; ext i; by_cases h : 0 < d i <;> simp [h] }
  let F : ({i // 0 < d i} → ℤ) →ₗ[ℤ] ({i // d i < 0} → ℤ) :=
    { toFun := fun v i => T.toFun (E v) i.val
      map_add' := by
        intro x y
        ext i
        rw [map_add]
        exact T.map_add _ _ _
      map_smul' := by
        intro c x
        ext i
        rw [map_smul]
        exact T.map_smul _ _ _ }
  have inj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext j
    change x j = 0
    by_contra hj
    have hp : 0 < quadForm d (E x) := by
      rw [quadForm, sum_eq]
      apply Finset.sum_pos'
      · intro i _
        by_cases h : 0 < d i
        · exact mul_nonneg h.le (mul_self_nonneg _)
        · simp [E, h]
      · refine ⟨j.val, Finset.mem_univ _, mul_pos j.property ?_⟩
        simp [E, j.property, mul_self_pos.mpr hj]
    have hn : 0 ≤ quadForm d (T.toFun (E x)) := by
      rw [quadForm, sum_eq]
      apply Finset.sum_nonneg
      intro i _
      by_cases h : d i < 0
      · have hz : T.toFun (E x) i = 0 := congrFun hx ⟨i,h⟩
        simp [hz]
      · exact mul_nonneg (le_of_not_gt h) (mul_self_nonneg _)
    rw [T.rev_quad] at hn
    omega
  have hc := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_pi, Fintype.card_subtype, posCount, negCount, count_eq,
    Finset.sum_boole] using hc

lemma inertia (d : Fin m → ℤ) (T : OriRevIsometry d) : signature d = 0 := by
  have negQ (v : Fin m → ℤ) : quadForm (-d) v = -quadForm d v := by
    simp [quadForm, sum_eq, Finset.sum_neg_distrib]
  let U : OriRevIsometry (-d) :=
    { T with rev_quad := by intro v; rw [negQ, negQ, T.rev_quad] }
  have h : negCount d ≤ posCount d := by
    simpa [posCount, negCount] using bound (-d) U
  rw [signature, le_antisymm (bound d T) h, sub_self]

lemma cover {N M : Manifold8Data} {d : ℕ} (h : IsFiniteCover N M d) :
    (N.sig = 0 ↔ M.sig = 0) ∧ (N.p1sq = 0 ↔ M.p1sq = 0) ∧ (N.p2 = 0 ↔ M.p2 = 0) := by
  obtain ⟨hd, a, b, c⟩ := h
  simp [a, b, c, hd.ne']

lemma vanish (M : Manifold8Data) (h : IsCommensurableWithNonOrientable M) :
    M.sig = 0 ∧ M.p1sq = 0 ∧ M.p2 = 0 := by
  obtain ⟨N, d, hc, hr⟩ := h
  obtain ⟨a,b,c⟩ := cover hc
  rw [← a, ← b, ← c]
  have hs : N.sig = -N.sig := congrArg Manifold8Data.sig hr
  have hp : N.p1sq = -N.p1sq := congrArg Manifold8Data.p1sq hr
  have hq : N.p2 = -N.p2 := congrArg Manifold8Data.p2 hr
  omega

end OMA.Aux_mo_481967

open OMA.Aux_mo_481967

theorem OMA.solution : type_of% @OMA.S_mo_481967.main := by
  refine ⟨fun _ d ⟨T⟩ => inertia d T, ⟨?_, vanish⟩, ?_, ?_⟩
  · rintro M N ⟨P, a, b, ha, hb⟩
    obtain ⟨s,p,q⟩ := cover ha
    obtain ⟨t,u,v⟩ := cover hb
    exact ⟨s.symm.trans t, p.symm.trans u, q.symm.trans v⟩
  · intro M
    refine ⟨by decide, by decide, by decide, fun h => ?_⟩
    exact (show M.p2 ≠ 0 by decide) (vanish M h).2.2
  · exact fun M _ h hc => h (vanish M hc).2.2
