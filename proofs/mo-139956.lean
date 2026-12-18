import OMAStatements.S_mo_139956
import Mathlib

-- Problem: mo-139956
-- Upstream: https://mathoverflow.net/questions/139956
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_139956
open TrivSqZeroExt DualNumber

lemma extend {k R : Type} [Field k] [CommRing R] (i : k →+* R) (t : R)
    (ht : t ^ 2 = 0) :
    ∃ g : DualNumber k →+* R, (∀ a, g (inl a) = i a) ∧ g eps = t := by
  let j : k →ₐ[ℕ] R := { i with commutes' := by intro n; simp }
  let p : {p : (k →ₐ[ℕ] R) × R // p.2 * p.2 = 0 ∧ ∀ a, Commute p.2 (p.1 a)} :=
    ⟨(j,t), by simpa [pow_two] using ht, fun _ => Commute.all _ _⟩
  exact ⟨(DualNumber.lift p).toRingHom, fun a => lift_apply_inl p a, lift_apply_eps p⟩

lemma nonsquare {k : Type} [Field k] (x : DualNumber k) : x ^ 2 ≠ eps := by
  intro h
  rw [pow_two] at h
  have hf := congrArg fst h
  have hs := congrArg snd h
  simp only [fst_mul, fst_eps, mul_self_eq_zero] at hf
  simp [hf] at hs

end OMA.Aux_mo_139956

open OMA.S_mo_139956 OMA.Aux_mo_139956 Polynomial TrivSqZeroExt DualNumber

theorem OMA.solution : type_of% @OMA.S_mo_139956.main := by
  intro k inst
  have hm : (defPoly k).Monic := monic_X_pow_sub_C _ (by decide)
  let := hm.free_adjoinRoot
  refine ⟨this, inferInstance, hm.finite_adjoinRoot, ?_, ?_⟩
  all_goals
    have hr : AdjoinRoot.root (defPoly k) ^ 2 = AdjoinRoot.of (defPoly k) eps := by
      apply sub_eq_zero.mp
      rw [← AdjoinRoot.mk_X, ← AdjoinRoot.mk_C, ← map_pow, ← map_sub]
      exact AdjoinRoot.mk_self
  · let c := AdjoinRoot.of (defPoly k)
    let I := Ideal.span ({c eps} : Set (DefRing k))
    let q := Ideal.Quotient.mk I
    have hz : q (c eps) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    let i : DualNumber k →+* DualNumber k := (inlHom k k).comp (fstHom k k k).toRingHom
    have ie : i eps = 0 := by change (inl (0 : k) : DualNumber k) = 0; rfl
    have he : (defPoly k).eval₂ i eps = 0 := by simp [defPoly, ie]
    let f := AdjoinRoot.lift i eps he
    have fc (a : DualNumber k) : f (c a) = i a := AdjoinRoot.lift_of he
    have ft : f (AdjoinRoot.root (defPoly k)) = eps := AdjoinRoot.lift_root he
    have hk : I ≤ RingHom.ker f := Ideal.span_le.mpr <| Set.singleton_subset_iff.mpr
      (RingHom.mem_ker.mpr ((fc eps).trans ie))
    let F := Ideal.Quotient.lift I f (fun a ha => hk ha)
    have Fq (a : DefRing k) : F (q a) = f a := rfl
    obtain ⟨g, ga, gt⟩ := extend ((q.comp c).comp (inlHom k k))
      (q (AdjoinRoot.root (defPoly k))) (by rw [← map_pow, hr]; exact hz)
    refine ⟨RingEquiv.ofRingHom F g ?_ ?_⟩
    · apply DualNumber.ringHom_ext
      · apply RingHom.ext
        intro a
        change F (g (inl a)) = inl a
        rw [ga]
        change F (q (c (inl a))) = _
        rw [Fq, fc]
        rfl
      · change F (g eps) = eps
        rw [gt, Fq, ft]
    · apply Ideal.Quotient.ringHom_ext
      apply AdjoinRoot.ringHom_ext
      · apply DualNumber.ringHom_ext
        · apply RingHom.ext
          intro a
          change g (F (q (c (inl a)))) = q (c (inl a))
          rw [Fq, fc]
          exact ga a
        · change g (F (q (c eps))) = q (c eps)
          rw [hz, map_zero, map_zero]
      · change g (F (q (AdjoinRoot.root (defPoly k)))) = _
        rw [Fq, ft, gt]
        rfl
  · constructor
    intro e
    rw [← AdjoinRoot.algebraMap_eq] at hr
    have h := congrArg e hr
    rw [map_pow, e.commutes] at h
    apply nonsquare (fst (e (AdjoinRoot.root (defPoly k))))
    rw [pow_two] at h ⊢
    exact congrArg fst h
