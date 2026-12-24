import OMAStatements.S_wp_gilbert_pollak_conjecture

/- Credit: @bigdegenenergy -/

namespace OMA.R_wp_gilbert_pollak_conjecture_R2

open OMA.S_wp_gilbert_pollak_conjecture (treeLength)

/-- Collinear terminals admit a spanning tree no longer than any competing tree.
The additional vertices of the competitor need not be collinear. -/
def H1 : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty →
    Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q →
      ∀ T : SimpleGraph Q, T.IsTree →
        ∃ M : SimpleGraph P, M.IsTree ∧ treeLength P M ≤ treeLength Q T

/-- The remaining inequality, for noncollinear terminals. -/
def H2 : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.Nonempty →
    ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q →
      ∀ T : SimpleGraph Q, T.IsTree →
        ∃ M : SimpleGraph P, M.IsTree ∧ Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T

open scoped BigOperators

private lemma weighted_dart_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) :
    (∑ u : V, ∑ v : V, open Classical in if G.Adj u v then w s(u, v) else 0) =
      2 * (open Classical in ∑ e ∈ G.edgeFinset, w e) := by
  classical
  let E : {p : V × V // G.Adj p.1 p.2} ≃ G.Dart :=
    ⟨fun p => ⟨p.1, p.2⟩, fun d => ⟨d.toProd, d.adj⟩,
      fun p => by cases p; rfl, fun d => by cases d; rfl⟩
  calc
    _ = ∑ p : V × V, if G.Adj p.1 p.2 then w s(p.1, p.2) else 0 :=
      (Fintype.sum_prod_type _).symm
    _ = ∑ p ∈ Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2), w s(p.1, p.2) := by
      rw [Finset.sum_filter]
    _ = ∑ p : {p : V × V // G.Adj p.1 p.2}, w s(p.1.1, p.1.2) :=
      Finset.sum_subtype _ (by simp) _
    _ = ∑ d : G.Dart, w d.edge := Fintype.sum_equiv E _ _ (fun _ => rfl)
    _ = ∑ e ∈ G.edgeFinset, ∑ d : G.Dart with d.edge = e, w e := by
      symm
      exact Finset.sum_fiberwise_of_maps_to'
        (fun d _ => SimpleGraph.mem_edgeFinset.mpr d.edge_mem) w
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_const, G.dart_edge_fiber_card e (SimpleGraph.mem_edgeFinset.mp he)]
      simp [two_mul]

private lemma edge_weights (V : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ w : Sym2 V → ℝ, (∀ a b : V, w s(a, b) = dist a.1 b.1) ∧
      (∀ e, 0 ≤ w e) ∧ ∀ G : SimpleGraph V,
        treeLength V G = (open Classical in ∑ e ∈ G.edgeFinset, w e) := by
  classical
  let w : Sym2 V → ℝ := Sym2.lift ⟨fun a b : V => dist a.1 b.1, fun _ _ => dist_comm _ _⟩
  have hw (a b : V) : w s(a, b) = dist a.1 b.1 := rfl
  refine ⟨w, hw, ?_, ?_⟩
  · intro e
    induction e using Sym2.ind with
    | _ a b => rw [hw]; exact dist_nonneg
  · intro G
    unfold treeLength
    simp_rw [← hw]
    rw [weighted_dart_sum]
    ring

private lemma treeLength_nonneg (P : Finset (EuclideanSpace ℝ (Fin 2))) (M : SimpleGraph P) :
    0 ≤ treeLength P M := by
  classical
  obtain ⟨w, _, hw, hl⟩ := edge_weights P
  rw [hl]
  exact Finset.sum_nonneg (fun e _ => hw e)

private lemma dist_le_treeLength {Q : Finset (EuclideanSpace ℝ (Fin 2))}
    {T : SimpleGraph Q} (hT : T.IsTree) (a b : Q) : dist a.1 b.1 ≤ treeLength Q T := by
  classical
  obtain ⟨w, hw, hw₀, hl⟩ := edge_weights Q
  have path_bound : ∀ {x y : Q} (p : T.Walk x y), p.IsTrail →
      dist x.1 y.1 ≤ ∑ e ∈ p.edges.toFinset, w e := by
    intro x y p
    induction p with
    | nil => simp
    | @cons x z y h p ih =>
      intro hp
      have hn := hp.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hn
      rw [SimpleGraph.Walk.edges_cons, List.toFinset_cons,
        Finset.sum_insert (by simpa using hn.1), hw]
      exact (dist_triangle _ z.1 _).trans (add_le_add (le_refl _) (ih ⟨hn.2⟩))
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path a b
  rw [hl]
  refine (path_bound p hp.isTrail).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
  · intro e he
    exact SimpleGraph.mem_edgeFinset.mpr (p.edges_subset_edgeSet (by simpa using he))
  · exact fun e _ _ => hw₀ e

private lemma path_edges (n : ℕ) :
    ∃ e : Fin n ≃ (SimpleGraph.pathGraph (n + 1)).edgeSet,
      ∀ i, (e i).val = s(i.castSucc, i.succ) := by
  classical
  let f : Fin n → (SimpleGraph.pathGraph (n + 1)).edgeSet := fun i =>
    ⟨s(i.castSucc, i.succ), SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      have he : s(i.castSucc, i.succ) = s(j.castSucc, j.succ) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp he with hh | hh
      · exact Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) hh.1)
      · have h₁ := congrArg Fin.val hh.1
        have h₂ := congrArg Fin.val hh.2
        simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ a b =>
        change (SimpleGraph.pathGraph (n + 1)).Adj a b at he
        rcases SimpleGraph.pathGraph_adj.mp he with hh | hh
        · let i : Fin n := ⟨a.val, by omega⟩
          exact ⟨i, Subtype.ext (show s(i.castSucc, i.succ) = s(a, b) from
            Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext hh⟩))⟩
        · let i : Fin n := ⟨b.val, by omega⟩
          exact ⟨i, Subtype.ext (show s(i.castSucc, i.succ) = s(a, b) from
            Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext rfl, Fin.ext hh⟩))⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

private lemma adjacent_path_length (n : ℕ)
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (e : Fin (n + 1) ≃ P) :
    ∃ M : SimpleGraph P, M.IsTree ∧
      treeLength P M = ∑ i : Fin n, dist (e i.castSucc).1 (e i.succ).1 := by
  classical
  let G := SimpleGraph.pathGraph (n + 1)
  let M := G.comap e.symm
  let iso : M ≃g G := SimpleGraph.Iso.comap e.symm _
  obtain ⟨w, hw, _, hl⟩ := edge_weights P
  obtain ⟨f, hf⟩ := path_edges n
  have hG : G.IsTree := by
    refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨SimpleGraph.pathGraph_connected n, ?_⟩
    rw [Nat.card_congr f.symm]
    simp
  refine ⟨M, iso.isTree_iff.mpr hG, ?_⟩
  rw [hl, Finset.sum_subtype _ (fun _ => SimpleGraph.mem_edgeFinset)]
  refine (Fintype.sum_equiv (f.trans iso.symm.mapEdgeSet) _ _ (fun i => ?_)).symm
  change dist (e i.castSucc).1 (e i.succ).1 = w (Sym2.map e (f i).val)
  rw [hf]
  exact (hw _ _).symm

/-- The sorted terminal path attains the distance between the extremes. -/
theorem collinear_case : H1 := by
  classical
  intro P hP hc Q hPQ T hT
  obtain ⟨o, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hc
  have ht₀ : ∀ p : P, ∃ t : ℝ, p.1 = t • v + o := fun p => hv p.1 p.2
  choose t ht using ht₀
  have hi : Function.Injective t := by
    intro a b h
    exact Subtype.ext (by rw [ht a, ht b, h])
  letI : LinearOrder P := LinearOrder.lift' t hi
  have hpos : 0 < Fintype.card P := by simpa using Finset.card_pos.mpr hP
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Fintype.card P = n + 1 := ⟨Fintype.card P - 1, by omega⟩
  let e := Fintype.orderIsoFinOfCardEq P hn
  let r : Fin (n + 1) → ℝ := fun i => t (e i)
  have hr : Monotone r := e.monotone
  have hd (i j : Fin (n + 1)) (hij : i ≤ j) :
      dist (e i).1 (e j).1 = (r j - r i) * ‖v‖ := by
    rw [dist_comm, dist_eq_norm, ht (e j), ht (e i), add_sub_add_right_eq_sub,
      ← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hr hij))]
  obtain ⟨M, hM, hlen⟩ := adjacent_path_length n e.toEquiv
  have htel : (∑ i : Fin n, (r i.succ - r i.castSucc)) = r (Fin.last n) - r 0 := by
    rw [Finset.sum_sub_distrib]
    have h₁ := Fin.sum_univ_succ r
    have h₂ := Fin.sum_univ_castSucc r
    linarith
  let a : Q := ⟨(e 0).1, hPQ (e 0).2⟩
  let b : Q := ⟨(e (Fin.last n)).1, hPQ (e (Fin.last n)).2⟩
  refine ⟨M, hM, ?_⟩
  calc
    treeLength P M = ∑ i : Fin n, (r i.succ - r i.castSucc) * ‖v‖ := by
      rw [hlen]
      exact Finset.sum_congr rfl fun i _ => hd _ _ (by simp [Fin.le_def])
    _ = dist a.1 b.1 := by
      rw [← Finset.sum_mul, htel]
      exact (hd _ _ (Fin.zero_le _)).symm
    _ ≤ treeLength Q T := dist_le_treeLength hT a b


theorem main : H1 → H2 → type_of% @OMA.S_wp_gilbert_pollak_conjecture.main := by
  intro h₁ h₂ P hP Q hPQ T hT
  by_cases hc : Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2)))
  · obtain ⟨M, hM, hle⟩ := h₁ P hP hc Q hPQ T hT
    have hs : Real.sqrt 3 / 2 ≤ 1 := by
      have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      nlinarith [Real.sqrt_nonneg (3 : ℝ)]
    exact ⟨M, hM, (mul_le_of_le_one_left (treeLength_nonneg P M) hs).trans hle⟩
  · exact h₂ P hP hc Q hPQ T hT

end OMA.R_wp_gilbert_pollak_conjecture_R2
