import OMAStatements.S_mo_364094
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.GroupTheory.OrderOfElement

open OMA.S_mo_364094

private def dartWalk {V : Type} {G : SimpleGraph V}
    (rot : ∀ v : V, Equiv.Perm {w : V // G.Adj v w}) :
    ∀ (m : ℕ) (d : G.Dart), G.Walk d.fst ((dartSucc G rot)^[m] d).fst
  | 0, d => SimpleGraph.Walk.nil
  | m + 1, d =>
    (SimpleGraph.Walk.cons d.adj (dartWalk rot m (dartSucc G rot d))).copy rfl
      (by rw [Function.iterate_succ_apply])

private lemma not_mem_support_dartWalk {V : Type} {G : SimpleGraph V}
    (rot : ∀ v : V, Equiv.Perm {w : V // G.Adj v w}) (u : V) :
    ∀ (m : ℕ) (d : G.Dart),
      (∀ j ≤ m, ((dartSucc G rot)^[j] d).fst ≠ u) →
      u ∉ (dartWalk rot m d).support
  | 0, d, h => by
    change u ∉ [d.fst]
    simp only [List.mem_singleton]
    exact (h 0 (Nat.le_refl 0)).symm
  | m + 1, d, h => by
    unfold dartWalk
    rw [SimpleGraph.Walk.support_copy]
    change u ∉ d.fst :: (dartWalk rot m (dartSucc G rot d)).support
    rw [List.mem_cons, not_or]
    refine ⟨(h 0 (Nat.zero_le _)).symm, ?_⟩
    exact not_mem_support_dartWalk rot u m (dartSucc G rot d) (fun j hj => by
      have := h (j + 1) (Nat.succ_le_succ hj)
      rwa [Function.iterate_succ_apply] at this)

theorem OMA.solution : type_of% @OMA.S_mo_364094.main := by
  classical
  intro V _ _ G rot
  let inv : G.Dart → G.Dart := fun d =>
    ⟨(((rot d.fst).symm ⟨d.snd, d.adj⟩).1, d.fst),
      (((rot d.fst).symm ⟨d.snd, d.adj⟩).2).symm⟩
  have hleft : Function.LeftInverse inv (dartSucc G rot) := by
    intro d
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · change ((rot d.snd).symm (rot d.snd ⟨d.fst, d.adj.symm⟩)).1 = d.fst
      rw [Equiv.symm_apply_apply]
    · rfl
  have hright : Function.RightInverse inv (dartSucc G rot) := by
    intro d
    apply SimpleGraph.Dart.ext
    apply Prod.ext
    · rfl
    · change (rot d.fst ((rot d.fst).symm ⟨d.snd, d.adj⟩)).1 = d.snd
      rw [Equiv.apply_symm_apply]
  let ePerm : Equiv.Perm G.Dart := ⟨dartSucc G rot, inv, hleft, hright⟩
  refine ⟨ePerm.bijective, ?_⟩
  intro hacyc e
  constructor
  · have : Finite G.Dart := Finite.of_injective (fun d : G.Dart => d.toProd)
      (fun d₁ d₂ h => SimpleGraph.Dart.ext d₁ d₂ h)
    have hord_pos : 0 < orderOf ePerm := orderOf_pos ePerm
    have hpow : ePerm ^ orderOf ePerm = 1 := pow_orderOf_eq_one ePerm
    have hiter : (dartSucc G rot)^[orderOf ePerm] e = e := by
      have h1 : (ePerm ^ orderOf ePerm) e = e := by rw [hpow]; rfl
      rw [Equiv.Perm.coe_pow] at h1
      exact h1
    have hord_ge : 2 ≤ orderOf ePerm := by
      by_contra hlt
      have h1 : orderOf ePerm = 1 := by omega
      rw [h1, Function.iterate_one] at hiter
      have hfst : e.snd = e.fst := congrArg (fun d : G.Dart => d.fst) hiter
      exact e.adj.ne hfst.symm
    refine ⟨orderOf ePerm - 2, ?_⟩
    have hm : (orderOf ePerm - 2) + 1 + 1 = orderOf ePerm := by omega
    have hnext : ((dartSucc G rot)^[(orderOf ePerm - 2) + 1] e).snd =
        ((dartSucc G rot)^[(orderOf ePerm - 2) + 1 + 1] e).fst := by
      conv_rhs => rw [Function.iterate_succ_apply']
      rfl
    rw [hnext, hm, hiter]
  · intro k hk hmin
    by_contra hne
    let dEnd := (dartSucc G rot)^[k + 1] e
    have hdEnd_snd : dEnd.snd = e.fst := hk
    have hdEnd_fst_ne : dEnd.fst ≠ e.snd := by
      intro heq
      apply hne
      apply SimpleGraph.Dart.ext
      exact Prod.ext heq hdEnd_snd
    let w : G.Walk e.snd dEnd.fst :=
      (dartWalk rot k (dartSucc G rot e)).copy rfl (by simp [dEnd, Function.iterate_succ_apply])
    have hu_not_mem : e.fst ∉ w.support := by
      have hcond : ∀ j ≤ k, ((dartSucc G rot)^[j] (dartSucc G rot e)).fst ≠ e.fst := by
        intro j hj
        rcases j with _ | j'
        · exact e.adj.ne.symm
        · have hprev : ((dartSucc G rot)^[j' + 1] (dartSucc G rot e)).fst =
              ((dartSucc G rot)^[j' + 1] e).snd := by
            rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
            rfl
          rw [hprev]
          exact hmin j' (by omega)
      have hsup : w.support = (dartWalk rot k (dartSucc G rot e)).support :=
        SimpleGraph.Walk.support_copy _ _ _
      rw [hsup]
      exact not_mem_support_dartWalk rot e.fst k (dartSucc G rot e) hcond
    let p := w.toPath
    have hu_not_p : e.fst ∉ p.1.support := fun h =>
      hu_not_mem (SimpleGraph.Walk.support_toPath_subset_support w h)
    have hpath1 : (SimpleGraph.Walk.cons e.adj p.1).IsPath :=
      p.2.cons hu_not_p
    have hadj_rev : G.Adj e.fst dEnd.fst := (hdEnd_snd ▸ dEnd.adj).symm
    have hpath2 : (SimpleGraph.Walk.cons hadj_rev SimpleGraph.Walk.nil).IsPath :=
      SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by
        simp [hadj_rev.ne])
    haveI : Subsingleton (G.Path e.fst dEnd.fst) :=
      (SimpleGraph.isAcyclic_iff_subsingleton_path.mp hacyc) e.fst dEnd.fst
    have heq_path : (⟨SimpleGraph.Walk.cons e.adj p.1, hpath1⟩ : G.Path e.fst dEnd.fst) =
        ⟨SimpleGraph.Walk.cons hadj_rev SimpleGraph.Walk.nil, hpath2⟩ :=
      Subsingleton.elim _ _
    have hlen := congrArg (fun q : G.Path e.fst dEnd.fst => q.1.length) heq_path
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen
    have hp0 : p.1.length = 0 := by omega
    exact hdEnd_fst_ne (SimpleGraph.Walk.eq_of_length_eq_zero hp0).symm
