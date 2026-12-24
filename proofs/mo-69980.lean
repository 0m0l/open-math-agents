import OMAStatements.S_mo_69980

open OMA.S_mo_69980 OMA.S_mo_69980.BalancedSurgery
open Filter
open scoped Topology ContDiff

namespace OMA.P_mo_69980

theorem transfer {r : ℕ} {X : Type} [TopologicalSpace X] (A : Atlas r X)
    (w : A.Idx → Model r → Form r)
    (hw : ∀ i j x, x ∈ (A.c i).source → x ∈ (A.c j).source →
      ∀ v : Fin (r * 2) → Model r, w i (A.c i x) v =
        w j (A.c j x) (fun a =>
          fderiv ℝ (fun z => A.c j ((A.c i).symm z)) (A.c i x) (v a)))
    (i j : A.Idx) (F : Model r → Model r) (z : Model r)
    (h : ∀ᶠ t in 𝓝 z, t ∈ (A.c i).target ∧ F t ∈ (A.c j).target ∧
      (A.c i).symm t = (A.c j).symm (F t))
    (v : Fin (r * 2) → Model r) :
    w i z v = w j (F z) (fun a => fderiv ℝ F z (v a)) := by
  have hF : (fun t => A.c j ((A.c i).symm t)) =ᶠ[𝓝 z] F :=
    h.mono fun t ht => by
      change A.c j ((A.c i).symm t) = F t
      rw [ht.2.2, (A.c j).right_inv ht.2.1]
  have hz := h.self_of_nhds
  have e := hw i j ((A.c i).symm z) ((A.c i).map_target hz.1)
    (hz.2.2.symm ▸ (A.c j).map_target hz.2.1) v
  rw [(A.c i).right_inv hz.1, hF.eq_of_nhds, hF.fderiv_eq] at e
  exact e

end OMA.P_mo_69980

open OMA.P_mo_69980

theorem OMA.solution : type_of% @OMA.S_mo_69980.main := by
  intro r M N _ _ _ _ _ _ _ _ A B hTw hBal
  obtain ⟨T⟩ := hTw
  obtain ⟨w, hw, ht⟩ := hBal
  refine ⟨fun i z => w (T.old i) z + w (T.mate (T.old i)) z, ?_, ?_⟩
  · intro i z hz
    have h₁ := hw (T.old i) z (T.range_eq i ▸ hz)
    have h₂ := hw (T.mate (T.old i)) z (T.sameRange (T.old i) ▸ (T.range_eq i ▸ hz))
    refine ⟨h₁.1.add h₂.1, ?_, ?_⟩
    · rw [extDeriv_fun_add (h₁.1.differentiableAt (by simp))
        (h₂.1.differentiableAt (by simp)), h₁.2.1, h₂.2.1, add_zero]
    · obtain ⟨h₁r, h₁p⟩ := h₁.2.2
      obtain ⟨h₂r, h₂p⟩ := h₂.2.2
      refine ⟨fun u hu v => ?_, fun v hv => ?_⟩
      · simp only [ContinuousAlternatingMap.add_apply, h₁r u hu v, h₂r u hu v]
      · exact add_pos (h₁p v hv) (h₂p v hv)
  · intro i j x hi hj v
    let I := T.old i
    let J := T.old j
    let z := B.c i x
    let F := fun t => B.c j ((B.c i).symm t)
    let p := fun t => (A.c I).symm t
    let q := fun t => (A.c J).symm (F t)
    have hz : z ∈ (B.c i).target := (B.c i).map_source hi
    have hbase : ∀ᶠ t in 𝓝 z, t ∈ (B.c i).target ∧ (B.c i).symm t ∈ (B.c j).source :=
      ((B.c i).open_target.eventually_mem hz).and
        ((B.c i).tendsto_symm hi ((B.c j).open_source.mem_nhds hj))
    have dataAt : ∀ᶠ t in 𝓝 z, t ∈ (A.c I).target ∧ F t ∈ (A.c J).target ∧
        p t ∈ (T.piece (T.side i)).source ∧ q t ∈ (T.piece (T.side j)).source ∧
        T.piece (T.side i) (p t) = T.piece (T.side j) (q t) := by
      filter_upwards [hbase] with t h
      have hI : t ∈ (A.c I).target := (T.range_eq i).symm ▸ h.1
      have hJ' : F t ∈ (B.c j).target := (B.c j).map_source h.2
      have hJ : F t ∈ (A.c J).target := (T.range_eq j).symm ▸ hJ'
      refine ⟨hI, hJ, T.inside i ((A.c I).map_target hI),
        T.inside j ((A.c J).map_target hJ), ?_⟩
      exact (T.insertChart i t h.1).trans
        (((T.insertChart j (F t) hJ').trans ((B.c j).left_inv h.2)).symm)
    have hFz : F z = B.c j x := congrArg (B.c j) ((B.c i).left_inv hi)
    rw [← hFz]
    change (w I z + w (T.mate I) z) v =
      (w J (F z) + w (T.mate J) (F z)) (fun a => fderiv ℝ F z (v a))
    simp only [ContinuousAlternatingMap.add_apply]
    have direct (h : ∀ᶠ t in 𝓝 z, p t = q t) :
        w I z v + w (T.mate I) z v =
          w J (F z) (fun a => fderiv ℝ F z (v a)) +
          w (T.mate J) (F z) (fun a => fderiv ℝ F z (v a)) := by
      congr 1
      · apply transfer A w ht I J F z _ v
        filter_upwards [dataAt, h] with t ht' he
        exact ⟨ht'.1, ht'.2.1, he⟩
      · apply transfer A w ht (T.mate I) (T.mate J) F z _ v
        filter_upwards [dataAt, h] with t ht' he
        exact ⟨(T.sameRange I).symm ▸ ht'.1, (T.sameRange J).symm ▸ ht'.2.1,
          (T.paired I t ht'.1).trans ((congrArg T.g he).trans (T.paired J (F t) ht'.2.1).symm)⟩
    by_cases hs : T.side i = T.side j
    · apply direct
      filter_upwards [dataAt] with t ht'
      exact (T.piece (T.side i)).injOn ht'.2.2.1
        (by simpa only [hs] using ht'.2.2.2.1) (by simpa only [hs] using ht'.2.2.2.2)
    have seamAt : ∀ᶠ t in 𝓝 z, (p t ∈ T.fixedEnd ∧ q t = p t) ∨
        (p t ∈ T.movingEnd ∧ q t = T.g (p t)) :=
      dataAt.mono fun t ht' =>
        (T.seam _ _ hs _ ht'.2.2.1 _ ht'.2.2.2.1).mp ht'.2.2.2.2
    have hp : ContinuousAt p z :=
      (A.c I).continuousAt_symm dataAt.self_of_nhds.1
    rcases seamAt.self_of_nhds with hf | hm
    · apply direct
      filter_upwards [seamAt, hp (T.openFixed.mem_nhds hf.1)] with t h ht'
      exact (h.resolve_right fun hm' => (Set.disjoint_left.mp T.separate) ht' hm'.1).2.symm
    · have h : ∀ᶠ t in 𝓝 z, q t = T.g (p t) := by
        filter_upwards [seamAt, hp (T.openMoving.mem_nhds hm.1)] with t h ht'
        exact (h.resolve_left fun hf' => (Set.disjoint_left.mp T.separate) hf'.1 ht').2
      rw [add_comm (w J (F z) _)]
      congr 1
      · apply transfer A w ht I (T.mate J) F z _ v
        filter_upwards [dataAt, h] with t ht' he
        refine ⟨ht'.1, (T.sameRange J).symm ▸ ht'.2.1, ?_⟩
        rw [T.paired J (F t) ht'.2.1, show (A.c J).symm (F t) = q t from rfl, he, T.invol] <;> rfl
      · apply transfer A w ht (T.mate I) J F z _ v
        filter_upwards [dataAt, h] with t ht' he
        exact ⟨(T.sameRange I).symm ▸ ht'.1, ht'.2.1,
          (T.paired I t ht'.1).trans he.symm⟩
