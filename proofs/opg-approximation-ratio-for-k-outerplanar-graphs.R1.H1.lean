import OMAReductions.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1
import Mathlib

open Turing StateTransition
open OMA.S_opg_approximation_ratio_for_k_outerplanar_graphs

namespace OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H1Proof

/-! ### Part 1: Treewidth at most 1 implies 1-degeneracy -/

private lemma exists_leaf_of_isTree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) :
    ∃ t : V, G.degree t = 1 := by
  have hsum : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    G.sum_degrees_eq_twice_card_edges
  have hedge : G.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  by_contra h
  push Not at h
  have hge2 : ∀ v : V, 2 ≤ G.degree v := by
    intro v
    have hne : G.degree v ≠ 1 := h v
    have hpos : 0 < G.degree v := by
      have ⟨w, hw⟩ : ∃ w : V, w ≠ v := by
        by_contra hno
        push Not at hno
        have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => by
          rw [hno a, hno b]
        omega
      obtain ⟨p⟩ := hT.connected v w
      cases p with
      | nil => exact (hw rfl).elim
      | @cons _ u _ hadj _ =>
        exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩
    omega
  have hge : ∑ _v : V, 2 ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ => hge2 v
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hge
  omega

private lemma path_not_mem_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t a b : V}
    (hleaf : G.degree t = 1) (p : G.Walk a b) (hp : p.IsPath)
    (hna : t ≠ a) (hnb : t ≠ b) : t ∉ p.support := by
  intro ht
  have haux : ∀ {x y : V} (q : G.Walk x y), q.IsPath → t ∈ q.support → t ≠ x → t ≠ y →
      ∃ u v : V, G.Adj t u ∧ G.Adj t v ∧ u ≠ v := by
    intro x y q
    induction q with
    | nil =>
      intro _ hmem hnx _
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
      exact (hnx hmem).elim
    | @cons x c y hxc q ih =>
      intro hpath hmem hnx hny
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact (hnx rfl).elim
      · by_cases htc : t = c
        · subst htc
          cases q with
          | nil => exact (hny rfl).elim
          | @cons _ d _ htd q' =>
            refine ⟨x, d, hxc.symm, htd, ?_⟩
            intro hxd
            subst hxd
            have hnd := hpath.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
            exact hnd.1 (Or.inr q'.start_mem_support)
        · exact ih hpath.of_cons hmem' htc hny
  obtain ⟨u, v, hu, hv, huv⟩ := haux p hp ht hna hnb
  have hcard2 : 2 ≤ (G.neighborFinset t).card := by
    have hsub : ({u, v} : Finset V) ⊆ G.neighborFinset t := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl <;> assumption
    calc 2 = ({u, v} : Finset V).card := (Finset.card_pair huv).symm
      _ ≤ (G.neighborFinset t).card := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hcard2
  omega

private lemma induced_tree_erase_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {A : Finset V}
    (hT : (T.induce (A : Set V)).IsTree)
    {t : A} (hleaf : (T.induce (A : Set V)).degree t = 1) :
    (T.induce ((A.erase t.val : Finset V) : Set V)).IsTree := by
  constructor
  · have hne : Nonempty ((A.erase t.val : Finset V) : Set V) := by
      have hpos : 0 < (T.induce (A : Set V)).degree t := by omega
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hpos
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      rw [SimpleGraph.mem_neighborFinset] at hu
      have hne_u : u.val ≠ t.val := fun heq => (T.induce (A : Set V)).loopless.irrefl t (by
        have : u = t := Subtype.ext heq; rwa [this] at hu)
      exact ⟨⟨u.val, Finset.mem_erase.mpr ⟨hne_u, u.property⟩⟩⟩
    refine ⟨fun x y => ?_⟩
    have hxA : x.val ∈ A := (Finset.mem_erase.mp x.property).2
    have hyA : y.val ∈ A := (Finset.mem_erase.mp y.property).2
    have hxt : t ≠ ⟨x.val, hxA⟩ := fun h =>
      (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val h).symm
    have hyt : t ≠ ⟨y.val, hyA⟩ := fun h =>
      (Finset.mem_erase.mp y.property).1 (congrArg Subtype.val h).symm
    obtain ⟨p, hp, _⟩ := hT.existsUnique_path ⟨x.val, hxA⟩ ⟨y.val, hyA⟩
    have htnot : t ∉ p.support := path_not_mem_leaf hleaf p hp hxt hyt
    have hlift : ∀ {a b : A} (q : (T.induce (A : Set V)).Walk a b)
        (ha : a ≠ t) (hb : b ≠ t), t ∉ q.support →
        (T.induce ((A.erase t.val : Finset V) : Set V)).Reachable
          ⟨a.val, Finset.mem_erase.mpr ⟨fun h => ha (Subtype.ext h), a.property⟩⟩
          ⟨b.val, Finset.mem_erase.mpr ⟨fun h => hb (Subtype.ext h), b.property⟩⟩ := by
      intro a b q
      induction q with
      | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
      | @cons a c b hac q ih =>
        intro ha hb hnot
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hnot
        have hc : c ≠ t := fun h => hnot.2 (by rw [← h]; exact q.start_mem_support)
        have hstep : (T.induce ((A.erase t.val : Finset V) : Set V)).Adj
            ⟨a.val, Finset.mem_erase.mpr ⟨fun h => ha (Subtype.ext h), a.property⟩⟩
            ⟨c.val, Finset.mem_erase.mpr ⟨fun h => hc (Subtype.ext h), c.property⟩⟩ := hac
        exact SimpleGraph.Reachable.trans hstep.reachable (ih hc hb hnot.2)
    exact hlift p hxt.symm hyt.symm htnot
  · intro v c hc
    let emb : (T.induce ((A.erase t.val : Finset V) : Set V)) →g (T.induce (A : Set V)) :=
      { toFun := fun x => ⟨x.val, (Finset.mem_erase.mp x.property).2⟩
        map_rel' := fun h => h }
    have hemb_inj : Function.Injective emb := fun x y h =>
      Subtype.ext (show x.val = y.val from congrArg (fun z : A => z.val) h)
    exact hT.isAcyclic (c.map emb) (hc.map hemb_inj)

private lemma induced_connected_erase_leaf {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {A : Finset V}
    {t : A} (hleaf : (T.induce (A : Set V)).degree t = 1)
    {B : Set V} (hBA : B ⊆ A) (hBconn : (T.induce B).Connected)
    (hBne : (B \ {t.val}).Nonempty) :
    (T.induce (B \ {t.val})).Connected := by
  have : Nonempty (B \ {t.val} : Set V) := ⟨⟨hBne.choose, hBne.choose_spec⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨p, hp⟩ := (hBconn ⟨x.val, x.property.1⟩ ⟨y.val, y.property.1⟩).exists_isPath
  let emb : (T.induce B) →g (T.induce (A : Set V)) :=
    { toFun := fun z => ⟨z.val, hBA z.property⟩
      map_rel' := fun h => h }
  have hemb_inj : Function.Injective emb := fun a b h =>
    Subtype.ext (show a.val = b.val from congrArg (fun z : A => z.val) h)
  have hpA : (p.map emb).IsPath := hp.map hemb_inj
  have htx : t ≠ emb ⟨x.val, x.property.1⟩ := fun h =>
    x.property.2 (show x.val = t.val from (congrArg Subtype.val h).symm)
  have hty : t ≠ emb ⟨y.val, y.property.1⟩ := fun h =>
    y.property.2 (show y.val = t.val from (congrArg Subtype.val h).symm)
  have htnot : t ∉ (p.map emb).support := path_not_mem_leaf hleaf (p.map emb) hpA htx hty
  have htnot_p : ∀ z ∈ p.support, z.val ≠ t.val := by
    intro z hz heq
    apply htnot
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨z, hz, Subtype.ext heq⟩
  have hlift : ∀ {a b : B} (q : (T.induce B).Walk a b)
      (ha : a.val ≠ t.val) (hb : b.val ≠ t.val), (∀ z ∈ q.support, z.val ≠ t.val) →
      (T.induce (B \ {t.val})).Reachable ⟨a.val, ⟨a.property, ha⟩⟩ ⟨b.val, ⟨b.property, hb⟩⟩ := by
    intro a b q
    induction q with
    | nil => intro _ _ _; exact SimpleGraph.Reachable.refl _
    | @cons a c b hac q ih =>
      intro ha hb hall
      have hc : c.val ≠ t.val := hall c (by simp)
      have hstep : (T.induce (B \ {t.val})).Adj ⟨a.val, ⟨a.property, ha⟩⟩
          ⟨c.val, ⟨c.property, hc⟩⟩ := hac
      exact SimpleGraph.Reachable.trans hstep.reachable
        (ih hc hb fun z hz => hall z (by simp [hz]))
  exact hlift p x.property.2 y.property.2 htnot_p

private lemma exists_deg_le_one_of_treewidth_one {I : RoutingInput}
    (htw : HasTreewidthAtMost I 1) (S : Finset (Fin I.order)) (hSne : S.Nonempty) :
    ∃ v ∈ S, (S.filter (fun u => I.adjacency v u)).card ≤ 1 := by
  classical
  obtain ⟨m, T, bag, hT, hcard, hcov, hedge, hconn⟩ := htw
  have hmain : ∀ (k : ℕ) (A : Finset (Fin m)), A.card = k →
      (T.induce (A : Set (Fin m))).IsTree →
      (∀ v ∈ S, ∃ t ∈ A, v ∈ bag t) →
      (∀ u ∈ S, ∀ v ∈ S, I.graph.Adj u v → ∃ t ∈ A, u ∈ bag t ∧ v ∈ bag t) →
      (∀ v ∈ S, (T.induce {t : Fin m | t ∈ A ∧ v ∈ bag t}).Connected) →
      ∃ v ∈ S, (S.filter (fun u => I.adjacency v u)).card ≤ 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A hAk hTA hAcov hAedge hAconn
      by_cases hk1 : k ≤ 1
      · have hAne : A.Nonempty := by
          obtain ⟨v, hv⟩ := hSne
          obtain ⟨t, ht, _⟩ := hAcov v hv
          exact ⟨t, ht⟩
        have hk_eq : A.card = 1 := by
          have := Finset.card_pos.mpr hAne
          omega
        obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp hk_eq
        have hSsub : S ⊆ bag t := by
          intro v hv
          obtain ⟨t', ht', hv'⟩ := hAcov v hv
          rw [Finset.mem_singleton.mp ht'] at hv'
          exact hv'
        obtain ⟨v, hv⟩ := hSne
        refine ⟨v, hv, ?_⟩
        have hsub : S.filter (fun u => I.adjacency v u) ⊆ (bag t).erase v := by
          intro u hu
          rw [Finset.mem_filter] at hu
          refine Finset.mem_erase.mpr ⟨?_, hSsub hu.1⟩
          intro huv
          subst huv
          exact I.loopless u hu.2
        have h1 : ((bag t).erase v).card ≤ 1 := by
          have hvbag : v ∈ bag t := hSsub hv
          have := Finset.card_erase_of_mem hvbag
          have hc := hcard t
          omega
        exact le_trans (Finset.card_le_card hsub) h1
      · have hcardA : 2 ≤ Fintype.card A := by
          rw [Fintype.card_coe]; omega
        obtain ⟨t, hleaf⟩ := exists_leaf_of_isTree (T.induce (A : Set (Fin m))) hTA hcardA
        have hdeg1 : ((T.induce (A : Set (Fin m))).neighborFinset t).card = 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hleaf
        obtain ⟨t', ht'⟩ := Finset.card_eq_one.mp hdeg1
        have ht'_adj : (T.induce (A : Set (Fin m))).Adj t t' := by
          have : t' ∈ (T.induce (A : Set (Fin m))).neighborFinset t := by rw [ht']; simp
          exact (SimpleGraph.mem_neighborFinset _ _ _).mp this
        have ht'_ne : t'.val ≠ t.val := fun heq =>
          (T.induce (A : Set (Fin m))).loopless.irrefl t (by
            have : t' = t := Subtype.ext heq; rwa [this] at ht'_adj)
        by_cases hsub : (bag t.val ∩ S) ⊆ bag t'.val
        · let A' := A.erase t.val
          have hA'card : A'.card = k - 1 := by
            rw [Finset.card_erase_of_mem t.property, hAk]
          have hTA' : (T.induce (A' : Set (Fin m))).IsTree :=
            induced_tree_erase_leaf hTA hleaf
          have ht'A' : t'.val ∈ A' := Finset.mem_erase.mpr ⟨ht'_ne, t'.property⟩
          have hA'cov : ∀ v ∈ S, ∃ x ∈ A', v ∈ bag x := by
            intro v hv
            obtain ⟨x, hx, hvx⟩ := hAcov v hv
            by_cases hxt : x = t.val
            · subst hxt
              exact ⟨t'.val, ht'A', hsub (Finset.mem_inter.mpr ⟨hvx, hv⟩)⟩
            · exact ⟨x, Finset.mem_erase.mpr ⟨hxt, hx⟩, hvx⟩
          have hA'edge : ∀ u ∈ S, ∀ v ∈ S, I.graph.Adj u v → ∃ x ∈ A', u ∈ bag x ∧ v ∈ bag x := by
            intro u hu v hv huv
            obtain ⟨x, hx, hux, hvx⟩ := hAedge u hu v hv huv
            by_cases hxt : x = t.val
            · subst hxt
              exact ⟨t'.val, ht'A', hsub (Finset.mem_inter.mpr ⟨hux, hu⟩),
                hsub (Finset.mem_inter.mpr ⟨hvx, hv⟩)⟩
            · exact ⟨x, Finset.mem_erase.mpr ⟨hxt, hx⟩, hux, hvx⟩
          have hA'conn : ∀ v ∈ S, (T.induce {x : Fin m | x ∈ A' ∧ v ∈ bag x}).Connected := by
            intro v hv
            have hset : {x : Fin m | x ∈ A' ∧ v ∈ bag x} =
                {x : Fin m | x ∈ A ∧ v ∈ bag x} \ {t.val} := by
              ext x
              simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, A',
                Finset.mem_erase]
              tauto
            rw [hset]
            have hne' : ({x : Fin m | x ∈ A ∧ v ∈ bag x} \ {t.val}).Nonempty := by
              obtain ⟨x, hx, hvx⟩ := hA'cov v hv
              have hxe := Finset.mem_erase.mp hx
              exact ⟨x, ⟨⟨hxe.2, hvx⟩, hxe.1⟩⟩
            exact induced_connected_erase_leaf hleaf (fun x hx => hx.1) (hAconn v hv) hne'
          exact ih (k - 1) (by omega) A' hA'card hTA' hA'cov hA'edge hA'conn
        · rw [Finset.not_subset] at hsub
          obtain ⟨v, hv_inter, hv_not⟩ := hsub
          have hv_bag : v ∈ bag t.val := (Finset.mem_inter.mp hv_inter).1
          have hv_S : v ∈ S := (Finset.mem_inter.mp hv_inter).2
          have hv_only : ∀ x ∈ A, v ∈ bag x → x = t.val := by
            intro x hx hvx
            by_contra hxt
            obtain ⟨p, _⟩ := (hAconn v hv_S ⟨t.val, t.property, hv_bag⟩ ⟨x, hx, hvx⟩).exists_isPath
            cases p with
            | nil => exact hxt rfl
            | @cons _ c _ htc _ =>
              have hc_mem : (⟨c.val, c.property.1⟩ : A) ∈
                  (T.induce (A : Set (Fin m))).neighborFinset t :=
                (SimpleGraph.mem_neighborFinset _ _ _).mpr htc
              rw [ht', Finset.mem_singleton] at hc_mem
              have hct' : c.val = t'.val := congrArg Subtype.val hc_mem
              exact hv_not (hct' ▸ c.property.2)
          refine ⟨v, hv_S, ?_⟩
          have hsub_nbr : S.filter (fun u => I.adjacency v u) ⊆ (bag t.val).erase v := by
            intro u hu
            rw [Finset.mem_filter] at hu
            have hadj : I.graph.Adj v u := hu.2
            obtain ⟨x, hx, hvx, hux⟩ := hAedge v hv_S u hu.1 hadj
            have hxt : x = t.val := hv_only x hx hvx
            rw [hxt] at hux
            refine Finset.mem_erase.mpr ⟨?_, hux⟩
            intro huv; subst huv
            exact I.loopless u hu.2
          have h1 : ((bag t.val).erase v).card ≤ 1 := by
            have := Finset.card_erase_of_mem hv_bag
            have hc := hcard t.val
            omega
          exact le_trans (Finset.card_le_card hsub_nbr) h1
  have hTuniv : (T.induce ((Finset.univ : Finset (Fin m)) : Set (Fin m))).IsTree := by
    let iso : (T.induce ((Finset.univ : Finset (Fin m)) : Set (Fin m))) ≃g T :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, Finset.mem_univ x⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    constructor
    · have : Nonempty ((Finset.univ : Finset (Fin m)) : Set (Fin m)) := by
        obtain ⟨v, _⟩ := hSne
        obtain ⟨t, _⟩ := hcov v
        exact ⟨⟨t, Finset.mem_univ t⟩⟩
      refine ⟨fun x y => ?_⟩
      obtain ⟨p⟩ := hT.connected (iso x) (iso y)
      have := p.map iso.symm.toHom
      simpa using this.reachable
    · intro x c hc
      exact hT.isAcyclic (c.map iso.toHom) (hc.map iso.injective)
  have hconn_univ : ∀ v ∈ S, (T.induce {t : Fin m | t ∈ (Finset.univ : Finset (Fin m)) ∧ v ∈ bag t}).Connected := by
    intro v _
    have hset : {t : Fin m | t ∈ (Finset.univ : Finset (Fin m)) ∧ v ∈ bag t} = {t : Fin m | v ∈ bag t} := by
      ext t; simp
    rw [hset]
    exact hconn v
  exact hmain (Finset.univ : Finset (Fin m)).card Finset.univ rfl hTuniv
    (fun v _ => by obtain ⟨t, ht⟩ := hcov v; exact ⟨t, Finset.mem_univ t, ht⟩)
    (fun u _ v _ huv => by obtain ⟨t, ht⟩ := hedge u v huv; exact ⟨t, Finset.mem_univ t, ht⟩)
    hconn_univ

/-! ### Part 2: Pure Functional `forestRoute` and 2-Approximation Proof -/

private def nbrScanAux (I : RoutingInput) (done : Fin I.order → Bool) (v : Fin I.order) :
    List (Fin I.order) → Option (Option (Fin I.order)) → Option (Option (Fin I.order))
  | [], acc => acc
  | _ :: _, none => none
  | u :: us, some cur =>
    if !done u && I.adjacency v u then
      match cur with
      | none => nbrScanAux I done v us (some (some u))
      | some _ => none
    else
      nbrScanAux I done v us (some cur)

private def nbrScan (I : RoutingInput) (done : Fin I.order → Bool) (v : Fin I.order) :
    Option (Option (Fin I.order)) :=
  nbrScanAux I done v (List.finRange I.order) (some none)

private def findLeafAux (I : RoutingInput) (done : Fin I.order → Bool) :
    List (Fin I.order) → Option (Fin I.order × Option (Fin I.order))
  | [] => none
  | v :: vs =>
    if !done v then
      match nbrScan I done v with
      | some p => some (v, p)
      | none => findLeafAux I done vs
    else
      findLeafAux I done vs

private def findLeaf (I : RoutingInput) (done : Fin I.order → Bool) :
    Option (Fin I.order × Option (Fin I.order)) :=
  findLeafAux I done (List.finRange I.order)

private def peelLoop (I : RoutingInput) :
    ℕ → (Fin I.order → Bool) → (Fin I.order → Option (Fin I.order)) → List (Fin I.order) →
      Option ((Fin I.order → Option (Fin I.order)) × List (Fin I.order))
  | 0, _, parent, order => some (parent, order.reverse)
  | k + 1, done, parent, order =>
    match findLeaf I done with
    | none => none
    | some (v, p) =>
      peelLoop I k (Function.update done v true) (Function.update parent v p) (v :: order)

private def peel (I : RoutingInput) :
    Option ((Fin I.order → Option (Fin I.order)) × List (Fin I.order)) :=
  peelLoop I I.order (fun _ => false) (fun _ => none) []

private def followUp {n : ℕ} (cp : Fin n → Option (Fin n)) : ℕ → Fin n → List (Fin n)
  | 0, x => [x]
  | fuel + 1, x =>
    match cp x with
    | none => [x]
    | some p => x :: followUp cp fuel p

private def clearEdges {n : ℕ} (cp : Fin n → Option (Fin n)) : List (Fin n) → (Fin n → Option (Fin n))
  | [] => cp
  | [_] => cp
  | u :: rest => clearEdges (Function.update cp u none) rest

private def routeDemand {n : ℕ} (v : Fin n) (d : Fin n × Fin n)
    (cp : Fin n → Option (Fin n)) (acc : List (List ℕ)) :
    (Fin n → Option (Fin n)) × List (List ℕ) :=
  let ps := followUp cp n d.1
  let pt := followUp cp n d.2
  if ps.getLast? = some v ∧ pt.getLast? = some v then
    let path := (ps ++ pt.reverse.tail).map Fin.val
    let cp1 := clearEdges cp ps
    let cp2 := clearEdges cp1 pt
    (cp2, path :: acc)
  else
    (cp, acc)

private def routeDemands {n : ℕ} (v : Fin n) :
    List (Fin n × Fin n) → (Fin n → Option (Fin n)) → List (List ℕ) →
      (Fin n → Option (Fin n)) × List (List ℕ)
  | [], cp, acc => (cp, acc)
  | d :: ds, cp, acc =>
    let r := routeDemand v d cp acc
    routeDemands v ds r.1 r.2

private def routeOrder (I : RoutingInput) (parent : Fin I.order → Option (Fin I.order)) :
    List (Fin I.order) → (Fin I.order → Option (Fin I.order)) → List (List ℕ) →
      (Fin I.order → Option (Fin I.order)) × List (List ℕ)
  | [], cp, acc => (cp, acc)
  | v :: vs, cp, acc =>
    let r := routeDemands v I.demands cp acc
    routeOrder I parent vs (Function.update r.1 v (parent v)) r.2

private def forestRoute (I : RoutingInput) : List (List ℕ) :=
  match peel I with
  | none => []
  | some (parent, order) => (routeOrder I parent order (fun _ => none) []).2

/-! #### Part 2A: Peeling specification -/

private lemma nbrScanAux_spec (I : RoutingInput) (done : Fin I.order → Bool) (v : Fin I.order)
    (xs : List (Fin I.order)) (hnd : xs.Nodup) :
    (∀ (p : Option (Fin I.order)),
      nbrScanAux I done v xs (some none) = some p →
        match p with
        | none => ∀ u ∈ xs, (!done u && I.adjacency v u) = false
        | some q => q ∈ xs ∧ (!done q && I.adjacency v q) = true ∧
            ∀ u ∈ xs, (!done u && I.adjacency v u) = true → u = q) ∧
    (∀ (q : Fin I.order) (p : Option (Fin I.order)),
      nbrScanAux I done v xs (some (some q)) = some p →
        p = some q ∧ ∀ u ∈ xs, (!done u && I.adjacency v u) = false) ∧
    ((xs.filter (fun u => !done u && I.adjacency v u)).length ≤ 1 →
      (nbrScanAux I done v xs (some none)).isSome) ∧
    ((xs.filter (fun u => !done u && I.adjacency v u)).length = 0 →
      ∀ q : Fin I.order, nbrScanAux I done v xs (some (some q)) = some (some q)) := by
  induction xs with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [nbrScanAux, Option.some.injEq] at hp
      subst hp; intro u hu; simp at hu
    · intro q p hp
      simp only [nbrScanAux, Option.some.injEq] at hp
      exact ⟨hp.symm, fun u hu => by simp at hu⟩
    · intro _; rfl
    · intro _ q; rfl
  | cons u us ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ih1, ih2, ih3, ih4⟩ := ih hnd.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p hp
      simp only [nbrScanAux] at hp
      by_cases hu : (!done u && I.adjacency v u) = true
      · rw [hu, if_pos rfl] at hp
        obtain ⟨rfl, hrest⟩ := ih2 u p hp
        refine ⟨List.mem_cons_self, hu, fun w hw hcond => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · rfl
        · rw [hrest w hw'] at hcond; cases hcond
      · have huf : (!done u && I.adjacency v u) = false := Bool.eq_false_iff.mpr hu
        rw [huf] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
        have hrec := ih1 p hp
        cases p with
        | none =>
          intro w hw
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact huf
          · exact hrec w hw'
        | some q =>
          refine ⟨List.mem_cons_of_mem u hrec.1, hrec.2.1, fun w hw hcond => ?_⟩
          rcases List.mem_cons.mp hw with rfl | hw'
          · rw [huf] at hcond; cases hcond
          · exact hrec.2.2 w hw' hcond
    · intro q p hp
      simp only [nbrScanAux] at hp
      by_cases hu : (!done u && I.adjacency v u) = true
      · rw [hu, if_pos rfl] at hp; cases hp
      · have huf : (!done u && I.adjacency v u) = false := Bool.eq_false_iff.mpr hu
        rw [huf] at hp; simp only [Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨rfl, hrest⟩ := ih2 q p hp
        refine ⟨rfl, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact huf
        · exact hrest w hw'
    · intro hlen
      simp only [nbrScanAux]
      by_cases hu : (!done u && I.adjacency v u) = true
      · rw [hu, if_pos rfl]
        simp only [List.filter_cons, hu, ↓reduceIte, List.length_cons] at hlen
        have hz : (us.filter (fun u => !done u && I.adjacency v u)).length = 0 := by omega
        rw [ih4 hz u]; rfl
      · have huf : (!done u && I.adjacency v u) = false := Bool.eq_false_iff.mpr hu
        rw [huf]; simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [List.filter_cons, huf, Bool.false_eq_true, ↓reduceIte] at hlen
        exact ih3 hlen
    · intro hlen q
      simp only [nbrScanAux]
      by_cases hu : (!done u && I.adjacency v u) = true
      · simp only [List.filter_cons, hu, ↓reduceIte, List.length_cons] at hlen; omega
      · have huf : (!done u && I.adjacency v u) = false := Bool.eq_false_iff.mpr hu
        rw [huf]; simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [List.filter_cons, huf, Bool.false_eq_true, ↓reduceIte] at hlen
        exact ih4 hlen q

private lemma nbrScan_some {I : RoutingInput} {done : Fin I.order → Bool} {v : Fin I.order}
    {p : Option (Fin I.order)} (h : nbrScan I done v = some p) :
    match p with
    | none => ∀ u, (!done u && I.adjacency v u) = false
    | some q => (!done q && I.adjacency v q) = true ∧
        ∀ u, (!done u && I.adjacency v u) = true → u = q := by
  have hs := (nbrScanAux_spec I done v (List.finRange I.order) (List.nodup_finRange I.order)).1 p h
  cases p with
  | none => intro u; exact hs u (List.mem_finRange u)
  | some q => exact ⟨hs.2.1, fun u hu => hs.2.2 u (List.mem_finRange u) hu⟩

private lemma nbrScan_isSome_of_card_le_one {I : RoutingInput} {done : Fin I.order → Bool}
    {v : Fin I.order}
    (hcard : ((Finset.univ.filter fun u => !done u).filter (fun u => I.adjacency v u)).card ≤ 1) :
    (nbrScan I done v).isSome := by
  apply (nbrScanAux_spec I done v (List.finRange I.order) (List.nodup_finRange I.order)).2.2.1
  have hnd : ((List.finRange I.order).filter (fun u => !done u && I.adjacency v u)).Nodup :=
    (List.nodup_finRange I.order).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have heq : ((List.finRange I.order).filter (fun u => !done u && I.adjacency v u)).toFinset =
      (Finset.univ.filter fun u => !done u).filter (fun u => I.adjacency v u) := by
    ext u
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Finset.mem_filter, Finset.mem_univ, Bool.and_eq_true]
  rw [heq]
  exact hcard

private lemma findLeafAux_some {I : RoutingInput} {done : Fin I.order → Bool}
    {xs : List (Fin I.order)} {v : Fin I.order} {p : Option (Fin I.order)}
    (h : findLeafAux I done xs = some (v, p)) :
    done v = false ∧ nbrScan I done v = some p := by
  induction xs with
  | nil => simp [findLeafAux] at h
  | cons x xs ih =>
    simp only [findLeafAux] at h
    by_cases hx : (!done x) = true
    · rw [hx, if_pos rfl] at h
      cases hns : nbrScan I done x with
      | none => rw [hns] at h; exact ih h
      | some q =>
        rw [hns] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨by simpa using hx, hns⟩
    · rw [Bool.eq_false_iff.mpr hx] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact ih h

private lemma findLeafAux_isSome {I : RoutingInput} {done : Fin I.order → Bool}
    {xs : List (Fin I.order)} {v : Fin I.order}
    (hv : v ∈ xs) (hd : done v = false) (hns : (nbrScan I done v).isSome) :
    (findLeafAux I done xs).isSome := by
  induction xs with
  | nil => simp at hv
  | cons x xs ih =>
    simp only [findLeafAux]
    rcases List.mem_cons.mp hv with rfl | hv'
    · rw [hd]; simp only [Bool.not_false, ↓reduceIte]
      cases hq : nbrScan I done v with
      | none => rw [hq] at hns; simp at hns
      | some q => rfl
    · by_cases hx : (!done x) = true
      · rw [hx, if_pos rfl]
        cases nbrScan I done x with
        | none => exact ih hv'
        | some _ => rfl
      · rw [Bool.eq_false_iff.mpr hx]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hv'

private lemma peel_of_treewidth_one {I : RoutingInput} (htw : HasTreewidthAtMost I 1) :
    ∃ parent order, peel I = some (parent, order) := by
  have haux : ∀ k done parent order,
      (Finset.univ.filter (fun v : Fin I.order => !done v)).card = k →
      ∃ parent' order', peelLoop I k done parent order = some (parent', order') := by
    intro k
    induction k with
    | zero =>
      intro done parent order _
      exact ⟨parent, order.reverse, rfl⟩
    | succ k ih =>
      intro done parent order hcard
      let S := Finset.univ.filter (fun v : Fin I.order => !done v)
      have hScard : S.card = k + 1 := hcard
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hvS, hvdeg⟩ := exists_deg_le_one_of_treewidth_one htw S hSne
      have hdv : done v = false := by
        have := (Finset.mem_filter.mp hvS).2
        simpa using this
      have hns : (nbrScan I done v).isSome := nbrScan_isSome_of_card_le_one hvdeg
      have hfl : (findLeaf I done).isSome :=
        findLeafAux_isSome (List.mem_finRange v) hdv hns
      cases hfl_eq : findLeaf I done with
      | none => rw [hfl_eq] at hfl; simp at hfl
      | some vp =>
        rcases vp with ⟨u, p⟩
        have ⟨hdu, _⟩ := findLeafAux_some hfl_eq
        simp only [peelLoop, hfl_eq]
        apply ih (Function.update done u true) (Function.update parent u p) (u :: order)
        have hset : Finset.univ.filter (fun w : Fin I.order => !Function.update done u true w) =
            S.erase u := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S]
          by_cases hwu : w = u
          · subst hwu; simp
          · simp [hwu]
        rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [hdu]⟩), hcard]
        omega
  apply haux I.order (fun _ => false) (fun _ => none) []
  simp

private structure PeelValid (I : RoutingInput) (parent : Fin I.order → Option (Fin I.order))
    (order : List (Fin I.order)) : Prop where
  nodup : order.Nodup
  mem_all : ∀ v : Fin I.order, v ∈ order
  parent_adj : ∀ u p, parent u = some p → I.graph.Adj u p
  parent_rank : ∀ u p, parent u = some p → order.idxOf u < order.idxOf p
  edge_parent : ∀ u w, I.graph.Adj u w → parent u = some w ∨ parent w = some u

private lemma peel_valid {I : RoutingInput} {parent : Fin I.order → Option (Fin I.order)}
    {order : List (Fin I.order)} (hpeel : peel I = some (parent, order)) :
    PeelValid I parent order := by
  have haux : ∀ k done par acc parent' order',
      peelLoop I k done par acc = some (parent', order') →
      acc.Nodup →
      (∀ x, done x = true ↔ x ∈ acc) →
      (Finset.univ.filter (fun v : Fin I.order => !done v)).card = k →
      (∀ u p, done u = true → par u = some p →
        I.graph.Adj u p ∧ (done p = false ∨ acc.reverse.idxOf u < acc.reverse.idxOf p)) →
      (∀ u w, done u = true → I.graph.Adj u w →
        par u = some w ∨ (done w = true ∧ par w = some u)) →
      PeelValid I parent' order' := by
    intro k
    induction k with
    | zero =>
      intro done par acc parent' order' hloop hnd hdone hcard hpar hadj
      simp only [peelLoop, Option.some.injEq, Prod.mk.injEq] at hloop
      rcases hloop with ⟨rfl, rfl⟩
      have hall_done : ∀ v : Fin I.order, done v = true := by
        intro v
        by_contra hfv
        have hfv' : done v = false := Bool.eq_false_iff.mpr hfv
        have hmem : v ∈ Finset.univ.filter (fun w : Fin I.order => !done w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hfv']⟩
        have hpos : 0 < (Finset.univ.filter (fun w : Fin I.order => !done w)).card :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      refine ⟨List.nodup_reverse.mpr hnd, fun v => List.mem_reverse.mpr ((hdone v).mp (hall_done v)),
        ?_, ?_, ?_⟩
      · intro u p hp
        exact (hpar u p (hall_done u) hp).1
      · intro u p hp
        rcases (hpar u p (hall_done u) hp).2 with hf | hlt
        · rw [hall_done p] at hf; cases hf
        · exact hlt
      · intro u w huw
        rcases hadj u w (hall_done u) huw with h1 | ⟨_, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
    | succ k ih =>
      intro done par acc parent' order' hloop hnd hdone hcard hpar hadj
      simp only [peelLoop] at hloop
      cases hfl : findLeaf I done with
      | none => rw [hfl] at hloop; cases hloop
      | some vp =>
        rcases vp with ⟨v, p⟩
        rw [hfl] at hloop
        obtain ⟨hdv, hns⟩ := findLeafAux_some hfl
        have hv_not_acc : v ∉ acc := by
          intro hmem; have := (hdone v).mpr hmem; rw [hdv] at this; cases this
        have hnd' : (v :: acc).Nodup := List.nodup_cons.mpr ⟨hv_not_acc, hnd⟩
        have hdone' : ∀ x, Function.update done v true x = true ↔ x ∈ v :: acc := by
          intro x
          by_cases hxv : x = v
          · subst hxv; simp
          · simp [hdone x, hxv]
        have hcard' : (Finset.univ.filter (fun w : Fin I.order => !Function.update done v true w)).card = k := by
          have hset : Finset.univ.filter (fun w : Fin I.order => !Function.update done v true w) =
              (Finset.univ.filter (fun w : Fin I.order => !done w)).erase v := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases hwv : w = v
            · subst hwv; simp
            · simp [hwv]
          rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hdv]⟩), hcard]
          omega
        have hidx_old : ∀ x ∈ acc, (v :: acc).reverse.idxOf x = acc.reverse.idxOf x := by
          intro x hx
          rw [List.reverse_cons, List.idxOf_append_of_mem (List.mem_reverse.mpr hx)]
        have hidx_v : (v :: acc).reverse.idxOf v = acc.length := by
          rw [List.reverse_cons, List.idxOf_append_of_notMem (by simpa using hv_not_acc)]
          simp
        have hpar' : ∀ u q, Function.update done v true u = true →
            Function.update par v p u = some q →
            I.graph.Adj u q ∧ (Function.update done v true q = false ∨
              (v :: acc).reverse.idxOf u < (v :: acc).reverse.idxOf q) := by
          intro u q hdu hpu
          by_cases huv : u = v
          · rw [huv] at hpu ⊢
            rw [Function.update_self] at hpu
            subst hpu
            have hspec := nbrScan_some hns
            dsimp only at hspec
            have hq_not_done : done q = false := by
              have h1 := (Bool.and_eq_true _ _).mp hspec.1
              simpa using h1.1
            have hadj_vq : I.graph.Adj v q := ((Bool.and_eq_true _ _).mp hspec.1).2
            have hqv : q ≠ v := fun h => I.loopless v (h ▸ hadj_vq)
            exact ⟨hadj_vq, Or.inl (by rw [Function.update_of_ne hqv]; exact hq_not_done)⟩
          · rw [Function.update_of_ne huv] at hdu hpu
            obtain ⟨hadj_uq, hcase⟩ := hpar u q hdu hpu
            refine ⟨hadj_uq, ?_⟩
            have hu_acc : u ∈ acc := (hdone u).mp hdu
            rcases hcase with hqf | hlt
            · by_cases hqv : q = v
              · subst hqv
                right
                rw [hidx_old u hu_acc, hidx_v]
                have hlt_len : acc.reverse.idxOf u < acc.reverse.length :=
                  List.idxOf_lt_length_of_mem (List.mem_reverse.mpr hu_acc)
                simpa using hlt_len
              · left; rw [Function.update_of_ne hqv]; exact hqf
            · by_cases hq_acc : q ∈ acc
              · right; rw [hidx_old u hu_acc, hidx_old q hq_acc]; exact hlt
              · by_cases hqv : q = v
                · subst hqv
                  right
                  rw [hidx_old u hu_acc, hidx_v]
                  have hlt_len : acc.reverse.idxOf u < acc.reverse.length :=
                    List.idxOf_lt_length_of_mem (List.mem_reverse.mpr hu_acc)
                  simpa using hlt_len
                · left
                  have hqf : done q = false := Bool.eq_false_iff.mpr fun h => hq_acc ((hdone q).mp h)
                  rw [Function.update_of_ne hqv]; exact hqf
        have hadj' : ∀ u w, Function.update done v true u = true → I.graph.Adj u w →
            Function.update par v p u = some w ∨
              (Function.update done v true w = true ∧ Function.update par v p w = some u) := by
          intro u w hdu huw
          by_cases huv : u = v
          · rw [huv] at huw ⊢
            rw [Function.update_self]
            by_cases hdw : done w = true
            · have hwv : w ≠ v := fun h => I.loopless v (h ▸ huw)
              rcases hadj w v hdw huw.symm with hpw | ⟨hdv', _⟩
              · exact Or.inr ⟨by rw [Function.update_of_ne hwv]; exact hdw,
                  by rw [Function.update_of_ne hwv]; exact hpw⟩
              · rw [hdv] at hdv'; cases hdv'
            · have hdwf : done w = false := Bool.eq_false_iff.mpr hdw
              have hcond : (!done w && I.adjacency v w) = true := by
                rw [hdwf]; exact huw
              have hspec := nbrScan_some hns
              cases p with
              | none =>
                dsimp only at hspec
                rw [hspec w] at hcond; cases hcond
              | some q =>
                dsimp only at hspec
                exact Or.inl (congrArg some (hspec.2 w hcond).symm)
          · rw [Function.update_of_ne huv] at hdu ⊢
            rcases hadj u w hdu huw with hpu | ⟨hdw, hpw⟩
            · exact Or.inl hpu
            · have hwv : w ≠ v := fun h => by rw [h, hdv] at hdw; cases hdw
              exact Or.inr ⟨by rw [Function.update_of_ne hwv]; exact hdw,
                by rw [Function.update_of_ne hwv]; exact hpw⟩
        exact ih (Function.update done v true) (Function.update par v p) (v :: acc) parent' order'
          hloop hnd' hdone' hcard' hpar' hadj'
  exact haux I.order (fun _ => false) (fun _ => none) [] parent order hpeel
    List.nodup_nil (fun _ => by simp) (by simp)
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)

/-! #### Part 2B: Path Unimodality and Ancestor Lemmas on a Peeled Forest -/

private lemma idxOf_inj_of_mem {α : Type*} [DecidableEq α] {l : List α} {a b : α}
    (ha : a ∈ l) (hb : b ∈ l) (h : l.idxOf a = l.idxOf b) : a = b := by
  have h1 : l[l.idxOf a]'(List.idxOf_lt_length_of_mem ha) = a := List.getElem_idxOf _
  have h2 : l[l.idxOf b]'(List.idxOf_lt_length_of_mem hb) = b := List.getElem_idxOf _
  rw [← h1, ← h2]; congr 1

private lemma lift_routesDemand {I : RoutingInput} {path : List ℕ} (hr : RoutesDemand I path) :
    ∃ (ps : List (Fin I.order)) (d : Fin I.order × Fin I.order),
      ps.map Fin.val = path ∧ ps.Nodup ∧ 2 ≤ ps.length ∧
      (∀ i (hi : i + 1 < ps.length), I.graph.Adj ps[i] ps[i + 1]) ∧
      d ∈ I.demands ∧ ps.head? = some d.1 ∧ ps.getLast? = some d.2 := by
  rcases hr with ⟨hnd, hsteps, d, hd_mem, hhead, hlast⟩
  have hne_d : d.1.val ≠ d.2.val := fun h => I.distinctTerminals d hd_mem (Fin.ext h)
  have hlen2 : 2 ≤ path.length := by
    cases path with
    | nil => simp at hhead
    | cons a rest =>
      cases rest with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        exact (hne_d (hhead.symm.trans hlast)).elim
      | cons _ _ => simp
  have hlt : ∀ a ∈ path, a < I.order := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    by_cases hi1 : i + 1 < path.length
    · have hzip : (path[i], path[i + 1]) ∈ path.zip path.tail := by
        rw [List.mem_iff_getElem]
        refine ⟨i, by simp; omega, ?_⟩
        simp [List.getElem_tail]
      obtain ⟨u, _, hu, _, _⟩ := hsteps path[i] path[i + 1] hzip
      rw [← hu]; exact u.isLt
    · have hipos : 0 < i := by omega
      have hzip : (path[i - 1], path[i]) ∈ path.zip path.tail := by
        rw [List.mem_iff_getElem]
        refine ⟨i - 1, by simp; omega, ?_⟩
        simp [List.getElem_tail, Nat.sub_add_cancel hipos]
      obtain ⟨_, v, _, hv, _⟩ := hsteps path[i - 1] path[i] hzip
      rw [← hv]; exact v.isLt
  let ps : List (Fin I.order) := path.attach.map (fun x => ⟨x.val, hlt x.val x.property⟩)
  have hmap : ps.map Fin.val = path := by
    simp [ps]
  have hps_len : ps.length = path.length := by simp [ps]
  have hps_nd : ps.Nodup := by
    rw [← hmap] at hnd
    exact List.Nodup.of_map Fin.val hnd
  have hps_adj : ∀ i (hi : i + 1 < ps.length), I.graph.Adj ps[i] ps[i + 1] := by
    intro i hi
    have hi' : i + 1 < path.length := by omega
    have hzip : (path[i], path[i + 1]) ∈ path.zip path.tail := by
      rw [List.mem_iff_getElem]
      refine ⟨i, by simp; omega, ?_⟩
      simp [List.getElem_tail]
    obtain ⟨u, v, hu, hv, hadj⟩ := hsteps path[i] path[i + 1] hzip
    have hpi : ps[i].val = path[i] := by simp [ps]
    have hpi1 : ps[i + 1].val = path[i + 1] := by simp [ps]
    have h1 : ps[i] = u := Fin.ext (hpi.trans hu.symm)
    have h2 : ps[i + 1] = v := Fin.ext (hpi1.trans hv.symm)
    rw [h1, h2]; exact hadj
  have hps_head : ps.head? = some d.1 := by
    have : (ps.map Fin.val).head? = some d.1.val := by rw [hmap]; exact hhead
    rw [List.head?_map] at this
    cases h : ps.head? with
    | none => rw [h] at this; simp at this
    | some x => rw [h] at this; simp only [Option.map_some, Option.some.injEq] at this; exact congrArg some (Fin.ext this)
  have hps_last : ps.getLast? = some d.2 := by
    have : (ps.map Fin.val).getLast? = some d.2.val := by rw [hmap]; exact hlast
    rw [List.getLast?_map] at this
    cases h : ps.getLast? with
    | none => rw [h] at this; simp at this
    | some x => rw [h] at this; simp only [Option.map_some, Option.some.injEq] at this; exact congrArg some (Fin.ext this)
  exact ⟨ps, d, hmap, hps_nd, by omega, hps_adj, hd_mem, hps_head, hps_last⟩

private lemma forest_path_unimodal {I : RoutingInput}
    {parent : Fin I.order → Option (Fin I.order)} {order : List (Fin I.order)}
    (hpv : PeelValid I parent order) {ps : List (Fin I.order)}
    (hnd : ps.Nodup) (hlen : 2 ≤ ps.length)
    (hadj : ∀ i (hi : i + 1 < ps.length), I.graph.Adj ps[i] ps[i + 1]) :
    ∃ (m : ℕ) (hm : m < ps.length),
      (∀ i (hi : i < m), parent ps[i] = some ps[i + 1]) ∧
      (∀ i (hi : m ≤ i) (hi1 : i + 1 < ps.length), parent ps[i + 1] = some ps[i]) := by
  let rank : Fin I.order → ℕ := fun x => order.idxOf x
  have hstep_dir : ∀ i (hi : i + 1 < ps.length),
      (parent ps[i] = some ps[i + 1] ∧ rank ps[i] < rank ps[i + 1]) ∨
      (parent ps[i + 1] = some ps[i] ∧ rank ps[i + 1] < rank ps[i]) := by
    intro i hi
    rcases hpv.edge_parent ps[i] ps[i + 1] (hadj i hi) with h1 | h2
    · exact Or.inl ⟨h1, hpv.parent_rank _ _ h1⟩
    · exact Or.inr ⟨h2, hpv.parent_rank _ _ h2⟩
  -- No local valley: cannot have parent ps[j] = some ps[j-1] and parent ps[j] = some ps[j+1]
  have hno_valley : ∀ j (hj0 : 0 < j) (hj1 : j + 1 < ps.length),
      ¬ (parent ps[j] = some ps[j - 1] ∧ parent ps[j] = some ps[j + 1]) := by
    intro j hj0 hj1 ⟨h1, h2⟩
    have heq : ps[j - 1] = ps[j + 1] := Option.some.inj (h1.symm.trans h2)
    have hidx : j - 1 = j + 1 := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  -- Pick m = index maximizing rank ps[m]
  have hne : (Finset.univ : Finset (Fin ps.length)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨mFin, _, hm_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin ps.length))
    (fun i => rank ps[i.val]) hne
  refine ⟨mFin.val, mFin.isLt, ?_, ?_⟩
  · -- For all i < m, parent ps[i] = some ps[i + 1]
    -- Prove downwards from i = m - 1 down to 0
    have hdown : ∀ d (hd : d < mFin.val), parent ps[mFin.val - 1 - d] = some ps[mFin.val - 1 - d + 1] := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hi : mFin.val - 1 + 1 < ps.length := by omega
        have hlt_max : rank ps[mFin.val - 1] ≤ rank ps[mFin.val] :=
          hm_max ⟨mFin.val - 1, by omega⟩ (Finset.mem_univ _)
        rcases hstep_dir (mFin.val - 1) hi with ⟨h1, _⟩ | ⟨_, h2⟩
        · simpa [Nat.sub_zero] using h1
        · have heq : mFin.val - 1 + 1 = mFin.val := by omega
          simp only [heq] at h2; omega
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hi : mFin.val - 1 - (d + 1) + 1 < ps.length := by omega
        rcases hstep_dir (mFin.val - 1 - (d + 1)) hi with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact h1
        · exfalso
          have hj_eq : mFin.val - 1 - (d + 1) + 1 = mFin.val - 1 - d := by omega
          have h2' : parent ps[mFin.val - 1 - d] = some ps[mFin.val - 1 - d - 1] := by
            have e1 : ps[mFin.val - 1 - (d + 1) + 1] = ps[mFin.val - 1 - d] := by congr 1
            have e2 : ps[mFin.val - 1 - (d + 1)] = ps[mFin.val - 1 - d - 1] := by congr 1
            rwa [e1, e2] at h2
          exact hno_valley (mFin.val - 1 - d) (by omega) (by omega) ⟨h2', hprev⟩
    intro i hi
    have hd : mFin.val - 1 - i < mFin.val := by omega
    have h := hdown (mFin.val - 1 - i) hd
    have heq : mFin.val - 1 - (mFin.val - 1 - i) = i := by omega
    simpa [heq] using h
  · -- For all m ≤ i with i + 1 < ps.length, parent ps[i + 1] = some ps[i]
    have hup : ∀ d (hd : mFin.val + d + 1 < ps.length),
        parent ps[mFin.val + d + 1] = some ps[mFin.val + d] := by
      intro d
      induction d with
      | zero =>
        intro hd
        have hlt_max : rank ps[mFin.val + 1] ≤ rank ps[mFin.val] :=
          hm_max ⟨mFin.val + 1, by omega⟩ (Finset.mem_univ _)
        rcases hstep_dir mFin.val (by omega) with ⟨_, h1⟩ | ⟨h2, _⟩
        · omega
        · simpa using h2
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        rcases hstep_dir (mFin.val + (d + 1)) hd with ⟨h1, _⟩ | ⟨h2, _⟩
        · exfalso
          have hprev' : parent ps[mFin.val + (d + 1)] = some ps[mFin.val + (d + 1) - 1] := by
            have e1 : ps[mFin.val + d + 1] = ps[mFin.val + (d + 1)] := by congr 1
            have e2 : ps[mFin.val + d] = ps[mFin.val + (d + 1) - 1] := by congr 1
            rwa [e1, e2] at hprev
          exact hno_valley (mFin.val + (d + 1)) (by omega) hd ⟨hprev', h1⟩
        · exact h2
    intro i hi hi1
    have h := hup (i - mFin.val) (by omega)
    have heq : mFin.val + (i - mFin.val) = i := by omega
    simpa [heq] using h

private lemma mem_pathEdges_iff_fin {I : RoutingInput}
    {ps : List (Fin I.order)} {u v : Fin I.order} :
    (u.val, v.val) ∈ pathEdges (ps.map Fin.val) ↔
      ∃ (i : ℕ) (hi : i + 1 < ps.length), (ps[i] = u ∧ ps[i + 1] = v) ∨ (ps[i] = v ∧ ps[i + 1] = u) := by
  have hzip_iff : ∀ a b : Fin I.order, (a.val, b.val) ∈ (ps.map Fin.val).zip (ps.map Fin.val).tail ↔
      ∃ (i : ℕ) (hi : i + 1 < ps.length), ps[i] = a ∧ ps[i + 1] = b := by
    intro a b
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, heq⟩
      simp only [List.length_zip, List.length_map, List.length_tail] at hi
      have hi1 : i + 1 < ps.length := by omega
      simp only [List.getElem_zip, List.getElem_map, List.getElem_tail, Prod.mk.injEq] at heq
      exact ⟨i, hi1, Fin.ext heq.1, Fin.ext heq.2⟩
    · rintro ⟨i, hi, h1, h2⟩
      refine ⟨i, by simp; omega, ?_⟩
      simp [List.getElem_tail, h1, h2]
  simp only [pathEdges, Set.mem_ofPred_eq, Prod.swap, hzip_iff]
  constructor
  · rintro (⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩)
    · exact ⟨i, hi, Or.inl ⟨h1, h2⟩⟩
    · exact ⟨i, hi, Or.inr ⟨h1, h2⟩⟩
  · rintro ⟨i, hi, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inl ⟨i, hi, h1, h2⟩
    · exact Or.inr ⟨i, hi, h1, h2⟩

private inductive AncChain {n : ℕ} (parent : Fin n → Option (Fin n)) : Fin n → Fin n → Fin n → Prop
  | single {u w : Fin n} (h : parent u = some w) : AncChain parent u u w
  | step {u p c w : Fin n} (hup : parent u = some p) (hrest : AncChain parent p c w) :
      AncChain parent u c w

private lemma ancChain_parent_child {n : ℕ} {parent : Fin n → Option (Fin n)} {u c w : Fin n}
    (h : AncChain parent u c w) : parent c = some w := by
  induction h with
  | single hp => exact hp
  | step _ _ ih => exact ih

private lemma ancChain_rank_lt {I : RoutingInput}
    {parent : Fin I.order → Option (Fin I.order)} {order : List (Fin I.order)}
    (hpv : PeelValid I parent order) {u c w : Fin I.order}
    (h : AncChain parent u c w) : order.idxOf u < order.idxOf w := by
  induction h with
  | single hp => exact hpv.parent_rank _ _ hp
  | step hp _ ih => exact lt_trans (hpv.parent_rank _ _ hp) ih

/-- Key ancestor-on-path lemma: if `u` is a non-top vertex of unimodal path `ps` (with peak `ps[m]`),
and `AncChain parent u c w` with `rank w ≤ rank ps[m]`, then `{c, w}` is an edge of `ps`! -/
private lemma ancChain_edge_on_unimodal_path {I : RoutingInput}
    {parent : Fin I.order → Option (Fin I.order)} {order : List (Fin I.order)}
    (hpv : PeelValid I parent order) {ps : List (Fin I.order)} {m : ℕ} (hm : m < ps.length)
    (hinc : ∀ i (hi : i < m), parent ps[i] = some ps[i + 1])
    (hdec : ∀ i (hi : m ≤ i) (hi1 : i + 1 < ps.length), parent ps[i + 1] = some ps[i])
    {i : ℕ} (hi : i < ps.length) (hine : i ≠ m) {c w : Fin I.order}
    (hanc : AncChain parent ps[i] c w)
    (hle : order.idxOf w ≤ order.idxOf ps[m]) :
    (c.val, w.val) ∈ pathEdges (ps.map Fin.val) := by
  -- Helper for ascending chain `ps[i] -> ps[i+1] -> ... -> ps[m]`
  have hasc : ∀ (u c w : Fin I.order), AncChain parent u c w →
      order.idxOf w ≤ order.idxOf ps[m] →
      ∀ j (hj : j < m), ps[j] = u → (c.val, w.val) ∈ pathEdges (ps.map Fin.val) := by
    intro u c w hanc'
    induction hanc' with
    | @single u w hpu =>
      intro _ j hj hju
      have hpar : parent ps[j] = some ps[j + 1] := hinc j hj
      rw [hju, hpu] at hpar
      have hw : w = ps[j + 1] := Option.some.inj hpar
      rw [mem_pathEdges_iff_fin]
      exact ⟨j, by omega, Or.inl ⟨hju, hw.symm⟩⟩
    | @step u p c w hpu hrest ih =>
      intro hle' j hj hju
      have hpar : parent ps[j] = some ps[j + 1] := hinc j hj
      rw [hju, hpu] at hpar
      have hp : p = ps[j + 1] := Option.some.inj hpar
      have hj1_lt : j + 1 < m := by
        by_contra hge
        have hjm : j + 1 = m := by omega
        have hlt := ancChain_rank_lt hpv hrest
        rw [hp] at hlt
        simp only [hjm] at hlt
        omega
      exact ih hle' (j + 1) hj1_lt hp.symm
  -- Helper for descending chain `ps[i] -> ps[i-1] -> ... -> ps[m]`
  have hdesc : ∀ (u c w : Fin I.order), AncChain parent u c w →
      order.idxOf w ≤ order.idxOf ps[m] →
      ∀ j (hjm : m < j) (hjlen : j < ps.length), ps[j] = u →
        (c.val, w.val) ∈ pathEdges (ps.map Fin.val) := by
    intro u c w hanc'
    induction hanc' with
    | @single u w hpu =>
      intro _ j hjm hjlen hju
      have hpar : parent ps[j] = some ps[j - 1] := by
        have h1 := hdec (j - 1) (by omega) (by omega)
        have hj_eq : j - 1 + 1 = j := by omega
        simpa [hj_eq] using h1
      rw [hju, hpu] at hpar
      have hw : w = ps[j - 1] := Option.some.inj hpar
      rw [mem_pathEdges_iff_fin]
      refine ⟨j - 1, by omega, Or.inr ⟨hw.symm, ?_⟩⟩
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hju
    | @step u p c w hpu hrest ih =>
      intro hle' j hjm hjlen hju
      have hpar : parent ps[j] = some ps[j - 1] := by
        have h1 := hdec (j - 1) (by omega) (by omega)
        have hj_eq : j - 1 + 1 = j := by omega
        simpa [hj_eq] using h1
      rw [hju, hpu] at hpar
      have hp : p = ps[j - 1] := Option.some.inj hpar
      have hj1_gt : m < j - 1 := by
        by_contra hle2
        have hjm' : j - 1 = m := by omega
        have hlt := ancChain_rank_lt hpv hrest
        rw [hp] at hlt
        simp only [hjm'] at hlt
        omega
      exact ih hle' (j - 1) hj1_gt (by omega) hp.symm
  by_cases him : i < m
  · exact hasc ps[i] c w hanc hle i him rfl
  · exact hdesc ps[i] c w hanc hle i (by omega) hi rfl

/-! #### Part 2C: `followUp` and `clearEdges` Lemmas -/

private lemma followUp_spec {n : ℕ} {cp : Fin n → Option (Fin n)} {rank : Fin n → ℕ}
    (hrank : ∀ u p, cp u = some p → rank u < rank p)
    (hbound : ∀ u, rank u < n) :
    ∀ fuel (x : Fin n), n - rank x ≤ fuel →
      (followUp cp fuel x).head? = some x ∧
      (followUp cp fuel x) ≠ [] ∧
      (∀ i (hi : i + 1 < (followUp cp fuel x).length),
        cp ((followUp cp fuel x)[i]) = some ((followUp cp fuel x)[i + 1])) ∧
      (∀ w, (followUp cp fuel x).getLast? = some w → cp w = none) ∧
      (∀ i j (hi : i < (followUp cp fuel x).length) (hj : j < (followUp cp fuel x).length),
        i < j → rank ((followUp cp fuel x)[i]) < rank ((followUp cp fuel x)[j])) ∧
      (followUp cp fuel x).Nodup ∧
      (∀ w, (followUp cp fuel x).getLast? = some w →
        ∀ i (hi : i + 1 < (followUp cp fuel x).length), ∃ c, AncChain cp ((followUp cp fuel x)[i]) c w) := by
  intro fuel
  induction fuel with
  | zero =>
    intro x hle
    have := hbound x
    omega
  | succ fuel ih =>
    intro x hle
    cases hcx : cp x with
    | none =>
      simp only [followUp, hcx]
      refine ⟨rfl, List.cons_ne_nil _ _, fun i hi => by simp at hi, ?_, ?_, List.nodup_singleton x, ?_⟩
      · intro w hw; simp at hw; subst hw; exact hcx
      · intro i j hi hj hij; simp at hi hj; omega
      · intro _ _ i hi; simp at hi
    | some p =>
      simp only [followUp, hcx]
      have hlt_xp : rank x < rank p := hrank x p hcx
      obtain ⟨hhead, hne, hstep, hlast, hmono, hnd, hanc⟩ := ih p (by omega)
      have hpos : 0 < (followUp cp fuel p).length := List.length_pos_of_ne_nil hne
      have h0 : (followUp cp fuel p)[0]'hpos = p := by
        have h := hhead
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at h
        exact Option.some.inj h
      refine ⟨rfl, List.cons_ne_nil _ _, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          rw [h0]; exact hcx
        | succ i' =>
          simp only [List.getElem_cons_succ]
          exact hstep i' (by simpa using hi)
      · intro w hw
        rw [List.getLast?_cons_of_ne_nil hne] at hw
        exact hlast w hw
      · intro i j hi hj hij
        cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            cases j' with
            | zero => rw [h0]; exact hlt_xp
            | succ j'' =>
              exact lt_trans hlt_xp (by
                have := hmono 0 (j'' + 1) hpos (by simpa using hj) (by omega)
                rwa [h0] at this)
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' =>
            simp only [List.getElem_cons_succ]
            exact hmono i' j' (by simpa using hi) (by simpa using hj) (by omega)
      · rw [List.nodup_cons]
        refine ⟨fun hxmem => ?_, hnd⟩
        obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hxmem
        cases j with
        | zero => rw [h0] at hxj; rw [hxj] at hlt_xp; exact lt_irrefl _ hlt_xp
        | succ j' =>
          have hlt := hmono 0 (j' + 1) hpos hj (by omega)
          rw [h0, hxj] at hlt; omega
      · intro w hw i hi
        rw [List.getLast?_cons_of_ne_nil hne] at hw
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          by_cases hlen1 : (followUp cp fuel p).length = 1
          · have hlast0 : (followUp cp fuel p)[0]'hpos = w := by
              rw [List.getLast?_eq_getElem?, hlen1, List.getElem?_eq_getElem (by omega)] at hw
              exact Option.some.inj hw
            have hpw : p = w := h0.symm.trans hlast0
            subst hpw
            exact ⟨x, AncChain.single hcx⟩
          · have hlen_gt : 0 + 1 < (followUp cp fuel p).length := by omega
            obtain ⟨c, hc⟩ := hanc w hw 0 hlen_gt
            rw [h0] at hc
            exact ⟨c, AncChain.step hcx hc⟩
        | succ i' =>
          simp only [List.getElem_cons_succ]
          exact hanc w hw i' (by simpa using hi)

private lemma followUp_eq_of_chain {n : ℕ} {cp : Fin n → Option (Fin n)} :
    ∀ (xs : List (Fin n)) (fuel : ℕ) (x : Fin n),
      xs.length ≤ fuel + 1 →
      xs.head? = some x →
      (∀ i (hi : i + 1 < xs.length), cp xs[i] = some xs[i + 1]) →
      (∀ w, xs.getLast? = some w → cp w = none) →
      followUp cp fuel x = xs := by
  intro xs
  induction xs with
  | nil => intro _ _ _ hhead; simp at hhead
  | cons a rest ih =>
    intro fuel x hlen hhead hstep hlast
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases rest with
    | nil =>
      have hca : cp a = none := hlast a rfl
      cases fuel with
      | zero => rfl
      | succ fuel' => simp [followUp, hca]
    | cons b bs =>
      cases fuel with
      | zero => simp at hlen
      | succ fuel' =>
        have hcab : cp a = some b := hstep 0 (by simp)
        simp only [followUp, hcab]
        congr 1
        refine ih fuel' b (by simpa using hlen) rfl ?_ ?_
        · intro i hi; exact hstep (i + 1) (by simpa using hi)
        · intro w hw; exact hlast w (by simpa using hw)

private lemma clearEdges_apply {n : ℕ} (cp : Fin n → Option (Fin n)) (xs : List (Fin n)) (u : Fin n) :
    clearEdges cp xs u = if u ∈ xs.dropLast then none else cp u := by
  induction xs generalizing cp with
  | nil => simp [clearEdges]
  | cons a rest ih =>
    cases rest with
    | nil => simp [clearEdges]
    | cons b bs =>
      simp only [clearEdges, List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs), List.mem_cons]
      rw [ih (Function.update cp a none)]
      by_cases hu : u ∈ (b :: bs).dropLast
      · simp [hu]
      · by_cases hua : u = a
        · subst hua; simp [hu]
        · simp [hu, hua, Function.update_of_ne hua]

private lemma ancChain_mono {n : ℕ} {cp parent : Fin n → Option (Fin n)}
    (hle : ∀ u p, cp u = some p → parent u = some p) {u c w : Fin n}
    (h : AncChain cp u c w) : AncChain parent u c w := by
  induction h with
  | single hp => exact AncChain.single (hle _ _ hp)
  | step hp _ ih => exact AncChain.step (hle _ _ hp) ih

/-! #### Part 2D: Main Invariant of `routeOrder` and 2-Approximation Theorem -/

private structure RouteInv (I : RoutingInput) (parent : Fin I.order → Option (Fin I.order))
    (order : List (Fin I.order)) (processed : List (Fin I.order))
    (cp : Fin I.order → Option (Fin I.order)) (acc : List (List ℕ)) where
  used : Finset (Fin I.order)
  tops : List (List ℕ × Fin I.order)
  tops_fst : tops.map Prod.fst = acc
  cp_eq : ∀ u, cp u = if u ∈ processed ∧ u ∉ used then parent u else none
  used_sub : ∀ u ∈ used, u ∈ processed
  tops_spec : ∀ pw ∈ tops,
    RoutesDemand I pw.1 ∧
    (∀ u p, parent u = some p → (u.val, p.val) ∈ pathEdges pw.1 →
      u ∈ used ∧ ∃ c, AncChain parent u c pw.2 ∧ (c.val, pw.2.val) ∈ pathEdges pw.1) ∧
    (∃ S : Finset (Fin I.order), S.card ≤ 2 ∧
      ∀ c : Fin I.order, parent c = some pw.2 → (c.val, pw.2.val) ∈ pathEdges pw.1 → c ∈ S)
  tops_rank : ∀ pw ∈ tops, ∀ v, v ∉ processed → order.idxOf pw.2 ≤ order.idxOf v
  disj : acc.Pairwise (fun p q => Disjoint (pathEdges p) (pathEdges q))
  used_cov : ∀ u ∈ used, ∃ p, parent u = some p ∧ ∃ pw ∈ tops, (u.val, p.val) ∈ pathEdges pw.1
  hit : ∀ Q, RoutesDemand I Q →
    ∀ (ps : List (Fin I.order)) (m : ℕ) (hm : m < ps.length), ps.map Fin.val = Q →
      (∀ i (hi : i < m), parent (ps[i]'(by omega)) = some (ps[i + 1]'(by omega))) →
      (∀ i (hi : m ≤ i) (hi1 : i + 1 < ps.length), parent (ps[i + 1]'hi1) = some (ps[i]'(by omega))) →
      ps[m]'hm ∈ processed →
      ∃ pw ∈ tops, order.idxOf pw.2 ≤ order.idxOf (ps[m]'hm) ∧ ¬ Disjoint (pathEdges pw.1) (pathEdges Q)

private lemma edge_in_forest_iff {I : RoutingInput}
    {parent : Fin I.order → Option (Fin I.order)} {order : List (Fin I.order)}
    (hpv : PeelValid I parent order) {Q : List ℕ} (hQ : RoutesDemand I Q)
    {e : ℕ × ℕ} (he : e ∈ pathEdges Q) :
    ∃ u p : Fin I.order, parent u = some p ∧ (u.val, p.val) ∈ pathEdges Q ∧
      (e = (u.val, p.val) ∨ e = (p.val, u.val)) := by
  rcases e with ⟨e1, e2⟩
  rcases hQ with ⟨_, hsteps, _⟩
  rcases he with h1 | h2
  · obtain ⟨a, b, ha, hb, hadj⟩ := hsteps e1 e2 h1
    rcases hpv.edge_parent a b hadj with hab | hba
    · refine ⟨a, b, hab, Or.inl (by simpa [ha, hb] using h1), Or.inl (Prod.ext ha.symm hb.symm)⟩
    · refine ⟨b, a, hba, Or.inr (by simpa [ha, hb, Prod.swap] using h1), Or.inr (Prod.ext ha.symm hb.symm)⟩
  · obtain ⟨a, b, ha, hb, hadj⟩ := hsteps e2 e1 h2
    rcases hpv.edge_parent a b hadj with hab | hba
    · refine ⟨a, b, hab, Or.inl (by simpa [ha, hb] using h2), Or.inr (Prod.ext hb.symm ha.symm)⟩
    · refine ⟨b, a, hba, Or.inr (by simpa [ha, hb, Prod.swap] using h2), Or.inl (Prod.ext hb.symm ha.symm)⟩

private lemma dropLast_disjoint_of_inv {I : RoutingInput}
    {parent : Fin I.order → Option (Fin I.order)} {order : List (Fin I.order)}
    (hpv : PeelValid I parent order)
    {processed : List (Fin I.order)}
    {d : Fin I.order × Fin I.order} (hd : d ∈ I.demands)
    {cp : Fin I.order → Option (Fin I.order)} {acc : List (List ℕ)}
    (hinv : RouteInv I parent order processed cp acc)
    (hcp_le_par : ∀ u p, cp u = some p → parent u = some p)
    (ps pt : List (Fin I.order))
    (hps_head : ps.head? = some d.1) (hps_ne : ps ≠ [])
    (hps_step : ∀ i (hi : i + 1 < ps.length), cp ps[i] = some ps[i + 1])
    (hps_nd : ps.Nodup)
    (hpt_head : pt.head? = some d.2) (hpt_ne : pt ≠ [])
    (hpt_step : ∀ i (hi : i + 1 < pt.length), cp pt[i] = some pt[i + 1])
    (hpt_nd : pt.Nodup)
    (hps_drop_ok : ∀ u ∈ ps.dropLast, u ∈ processed ∧ u ∉ hinv.used)
    (hpt_drop_ok : ∀ u ∈ pt.dropLast, u ∈ processed ∧ u ∉ hinv.used) :
    ∀ x, x ∈ ps.dropLast → x ∉ pt.dropLast := by
  classical
  intro x hxps hxpt
  have hex : ∃ i, ∃ (hi : i < ps.length - 1), ps[i] ∈ pt := by
    obtain ⟨i, hi, hxi⟩ := List.getElem_of_mem hxps
    rw [List.length_dropLast] at hi
    have hget : ps.dropLast[i]'(by rw [List.length_dropLast]; omega) = ps[i] := List.getElem_dropLast _
    rw [hget] at hxi
    exact ⟨i, hi, hxi ▸ List.mem_of_mem_dropLast hxpt⟩
  let i0 := Nat.find hex
  have hi0_spec := Nat.find_spec hex
  rcases hi0_spec with ⟨hi0, hpsi0_pt⟩
  have hi0_min : ∀ k < i0, ∀ (hk : k < ps.length - 1), ps[k] ∉ pt := fun k hk hk' =>
    fun h => Nat.find_min hex hk ⟨hk', h⟩
  obtain ⟨j0, hj0, hptj0⟩ := List.getElem_of_mem hpsi0_pt
  let p1 := ps.take (i0 + 1)
  let p2 := pt.take (j0 + 1)
  let qFin := p1 ++ p2.reverse.tail
  have hp1_len : p1.length = i0 + 1 := by simp [p1]; omega
  have hp2_len : p2.length = j0 + 1 := by simp [p2]; omega
  have hp1_nd : p1.Nodup := hps_nd.take
  have hp2_nd : p2.Nodup := hpt_nd.take
  have hp2_rev_head : p2.reverse.head? = some ps[i0] := by
    rw [List.head?_reverse]
    have hlast_p2 : p2.getLast? = some pt[j0] := by
      rw [List.getLast?_eq_getElem?]
      simp [p2, hp2_len]
    rw [hlast_p2, hptj0]
  have hq_nd : qFin.Nodup := by
    rw [List.nodup_append]
    refine ⟨hp1_nd, (List.nodup_reverse.mpr hp2_nd).tail, fun a ha1 b ha2 hab => ?_⟩
    subst hab
    obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha1
    rw [hp1_len] at hk
    have hget_k : p1[k]'(by omega) = ps[k] := List.getElem_take
    rw [hget_k] at hka
    have ha_p2_rev : a ∈ p2.reverse := List.mem_of_mem_tail ha2
    have ha_pt : a ∈ pt := List.mem_of_mem_take (List.mem_reverse.mp ha_p2_rev)
    by_cases hki : k = i0
    · subst hki
      have hnd_rev : p2.reverse.Nodup := List.nodup_reverse.mpr hp2_nd
      cases hrev : p2.reverse with
      | nil => rw [hrev] at ha2; simp at ha2
      | cons hd tl =>
        rw [hrev] at hp2_rev_head ha2 hnd_rev
        simp only [List.head?_cons, Option.some.injEq] at hp2_rev_head
        simp only [List.tail_cons] at ha2
        rw [List.nodup_cons] at hnd_rev
        exact hnd_rev.1 (hp2_rev_head ▸ hka ▸ ha2)
    · exact hi0_min k (by omega) (by omega) (hka ▸ ha_pt)
  have hq_len : qFin.length = i0 + 1 + j0 := by
    simp [qFin, hp1_len, hp2_len]
  have hq_get : ∀ k (hk : k < qFin.length),
      qFin[k] = if hk1 : k ≤ i0 then ps[k]'(by omega) else pt[i0 + j0 - k]'(by omega) := by
    intro k hk
    by_cases hk1 : k ≤ i0
    · simp only [hk1, ↓reduceDIte, qFin]
      rw [List.getElem_append_left (by omega)]
      simp [p1]
    · simp only [hk1, ↓reduceDIte, qFin]
      rw [List.getElem_append_right (by omega)]
      rw [List.getElem_tail, List.getElem_reverse]
      simp only [p2, List.length_take, hp1_len]
      rw [List.getElem_take]
      congr 1; omega
  have hq_head : qFin.head? = some d.1 := by
    rw [List.head?_eq_getElem?]
    have h0 : 0 < qFin.length := by omega
    rw [List.getElem?_eq_getElem h0, hq_get 0 h0]
    simp only [Nat.zero_le, ↓reduceDIte]
    have hps0 : ps[0]'(by omega) = d.1 := by
      have h := hps_head
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
      exact Option.some.inj h
    rw [hps0]
  have hq_last : qFin.getLast? = some d.2 := by
    rw [List.getLast?_eq_getElem?]
    have hl : qFin.length - 1 < qFin.length := by omega
    rw [List.getElem?_eq_getElem hl, hq_get (qFin.length - 1) hl]
    have hpt0 : pt[0]'(by omega) = d.2 := by
      have h := hpt_head
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
      exact Option.some.inj h
    by_cases h0 : j0 = 0
    · have hle : qFin.length - 1 ≤ i0 := by omega
      simp only [hle, ↓reduceDIte]
      have hidx : qFin.length - 1 = i0 := by omega
      simp only [hidx]
      rw [← hptj0]
      simpa [h0] using hpt0
    · have hgt : ¬ (qFin.length - 1 ≤ i0) := by omega
      simp only [hgt, ↓reduceDIte]
      have hidx : i0 + j0 - (qFin.length - 1) = 0 := by omega
      simp only [hidx, hpt0]
  have hq_inc : ∀ k (hk : k < i0), parent (qFin[k]'(by omega)) = some (qFin[k + 1]'(by omega)) := by
    intro k hk
    rw [hq_get k (by omega), hq_get (k + 1) (by omega)]
    simp only [show k ≤ i0 by omega, show k + 1 ≤ i0 by omega, ↓reduceDIte]
    exact hcp_le_par _ _ (hps_step k (by omega))
  have hq_dec : ∀ k (hk : i0 ≤ k) (hk1 : k + 1 < qFin.length),
      parent (qFin[k + 1]'hk1) = some (qFin[k]'(by omega)) := by
    intro k hk hk1
    rw [hq_get (k + 1) hk1, hq_get k (by omega)]
    have hnot : ¬ (k + 1 ≤ i0) := by omega
    simp only [hnot, ↓reduceDIte]
    by_cases hkeq : k = i0
    · subst hkeq
      simp only [le_refl, ↓reduceDIte]
      have hidx : i0 + j0 - (i0 + 1) = j0 - 1 := by omega
      simp only [hidx]
      rw [← hptj0]
      have hstep' := hcp_le_par _ _ (hpt_step (j0 - 1) (by omega))
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ j0)] using hstep'
    · have hnotk : ¬ (k ≤ i0) := by omega
      simp only [hnotk, ↓reduceDIte]
      have hstep' := hcp_le_par _ _ (hpt_step (i0 + j0 - (k + 1)) (by omega))
      have hidx : i0 + j0 - (k + 1) + 1 = i0 + j0 - k := by omega
      simpa [hidx] using hstep'
  have hQ_rd : RoutesDemand I (qFin.map Fin.val) := by
    refine ⟨hq_nd.map Fin.val_injective, ?_, d, hd, ?_, ?_⟩
    · intro a b hab
      have hzip := List.mem_iff_getElem.mp hab
      rcases hzip with ⟨k, hk, hkeq⟩
      simp only [List.length_zip, List.length_map, List.length_tail] at hk
      have hk1 : k + 1 < qFin.length := by omega
      simp only [List.getElem_zip, List.getElem_map, List.getElem_tail, Prod.mk.injEq] at hkeq
      refine ⟨qFin[k], qFin[k + 1], hkeq.1, hkeq.2, ?_⟩
      by_cases hki : k < i0
      · exact hpv.parent_adj _ _ (hq_inc k hki)
      · exact (hpv.parent_adj _ _ (hq_dec k (by omega) hk1)).symm
    · rw [List.head?_map, hq_head]; rfl
    · rw [List.getLast?_map, hq_last]; rfl
  have hqm_eq : qFin[i0]'(by omega) = ps[i0] := by
    rw [hq_get i0 (by omega)]; simp
  have hqm_proc : qFin[i0]'(by omega) ∈ processed := by
    rw [hqm_eq]
    have hmem_drop : ps[i0] ∈ ps.dropLast := by
      rw [List.mem_iff_getElem]
      exact ⟨i0, by rw [List.length_dropLast]; omega, List.getElem_dropLast _⟩
    exact (hps_drop_ok ps[i0] hmem_drop).1
  obtain ⟨pw, hpw_mem, _, hnot_disj⟩ :=
    hinv.hit (qFin.map Fin.val) hQ_rd qFin i0 (by omega) rfl hq_inc hq_dec hqm_proc
  rw [Set.not_disjoint_iff] at hnot_disj
  obtain ⟨e, he_pw, he_q⟩ := hnot_disj
  obtain ⟨u, p, hpu, he_up_q, he_eq⟩ := edge_in_forest_iff hpv hQ_rd he_q
  have he_up_pw : (u.val, p.val) ∈ pathEdges pw.1 := by
    rcases he_eq with rfl | rfl
    · exact he_pw
    · rcases he_pw with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
  have hu_used : u ∈ hinv.used := ((hinv.tops_spec pw hpw_mem).2.1 u p hpu he_up_pw).1
  rw [mem_pathEdges_iff_fin] at he_up_q
  obtain ⟨k, hk1, hpair⟩ := he_up_q
  have hu_unused : u ∉ hinv.used := by
    by_cases hki : k < i0
    · have hpar_k := hq_inc k hki
      have hqk : qFin[k] = ps[k] := by rw [hq_get k (by omega)]; simp [show k ≤ i0 by omega]
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, huq⟩
      · rw [hqk]
        exact (hps_drop_ok ps[k] (List.mem_iff_getElem.mpr
          ⟨k, by rw [List.length_dropLast]; omega, List.getElem_dropLast _⟩)).2
      · exfalso
        have hlt1 := hpv.parent_rank _ _ hpar_k
        have hlt2 := hpv.parent_rank _ _ (huq ▸ hpu)
        omega
    · have hpar_k := hq_dec k (by omega) hk1
      have hqk1 : qFin[k + 1] = pt[i0 + j0 - (k + 1)] := by
        rw [hq_get (k + 1) hk1]; simp [show ¬ (k + 1 ≤ i0) by omega]
      rcases hpair with ⟨rfl, huq⟩ | ⟨_, rfl⟩
      · exfalso
        have hlt1 := hpv.parent_rank _ _ hpar_k
        have hlt2 := hpv.parent_rank _ _ (huq ▸ hpu)
        omega
      · rw [hqk1]
        exact (hpt_drop_ok pt[i0 + j0 - (k + 1)] (List.mem_iff_getElem.mpr
          ⟨i0 + j0 - (k + 1), by rw [List.length_dropLast]; omega, List.getElem_dropLast _⟩)).2
  exact hu_unused hu_used

private noncomputable def routeDemand_accept_core {I : RoutingInput}
    {parent : Fin I.order → Option (Fin I.order)} {order : List (Fin I.order)}
    (hpv : PeelValid I parent order)
    {processed : List (Fin I.order)} {v : Fin I.order}
    (hv_not : v ∉ processed)
    (hproc_le : ∀ w, w ∉ processed → order.idxOf v ≤ order.idxOf w)
    {d : Fin I.order × Fin I.order} (hd : d ∈ I.demands)
    {cp : Fin I.order → Option (Fin I.order)} {acc : List (List ℕ)}
    (hinv : RouteInv I parent order processed cp acc)
    (hcp_le_par : ∀ u p, cp u = some p → parent u = some p)
    (ps pt : List (Fin I.order))
    (hps_head : ps.head? = some d.1) (hps_ne : ps ≠ [])
    (hps_step : ∀ i (hi : i + 1 < ps.length), cp ps[i] = some ps[i + 1])
    (hps_nd : ps.Nodup)
    (hps_anc : ∀ w, ps.getLast? = some w → ∀ i (hi : i + 1 < ps.length), ∃ c, AncChain cp ps[i] c w)
    (hpt_head : pt.head? = some d.2) (hpt_ne : pt ≠ [])
    (hpt_step : ∀ i (hi : i + 1 < pt.length), cp pt[i] = some pt[i + 1])
    (hpt_nd : pt.Nodup)
    (hpt_anc : ∀ w, pt.getLast? = some w → ∀ i (hi : i + 1 < pt.length), ∃ c, AncChain cp pt[i] c w)
    (hps_v : ps.getLast? = some v) (hpt_v : pt.getLast? = some v) :
    let newPath := (ps ++ pt.reverse.tail).map Fin.val
    let cp2 := clearEdges (clearEdges cp ps) pt
    RouteInv I parent order processed cp2 (newPath :: acc) ×
      PLift (∀ Q, RoutesDemand I Q →
        ∀ (qFin : List (Fin I.order)) (m : ℕ) (hm : m < qFin.length), qFin.map Fin.val = Q →
          qFin.head? = some d.1 → qFin.getLast? = some d.2 →
          (∀ i (hi : i < m), parent (qFin[i]'(by omega)) = some (qFin[i + 1]'(by omega))) →
          (∀ i (hi : m ≤ i) (hi1 : i + 1 < qFin.length), parent (qFin[i + 1]'hi1) = some (qFin[i]'(by omega))) →
          qFin[m]'hm = v →
          ∃ pw : List ℕ × Fin I.order, pw.1 ∈ newPath :: acc ∧
            (∃ u p, parent u = some p ∧ (u.val, p.val) ∈ pathEdges pw.1 ∧ (u.val, p.val) ∈ pathEdges Q)) := by
  classical
  have hps_pos : 0 < ps.length := List.length_pos_of_ne_nil hps_ne
  have hpt_pos : 0 < pt.length := List.length_pos_of_ne_nil hpt_ne
  -- Key step: prove ps.dropLast and pt.dropLast are disjoint (using hinv.hit!)
  have hdrop_in_proc_unused : ∀ (L : List (Fin I.order)),
      (∀ i (hi : i + 1 < L.length), cp L[i] = some L[i + 1]) →
      ∀ u ∈ L.dropLast, u ∈ processed ∧ u ∉ hinv.used := by
    intro L hL u hu
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    rw [List.length_dropLast] at hi
    have hi1 : i + 1 < L.length := by omega
    have hget : L.dropLast[i]'(by rw [List.length_dropLast]; omega) = L[i] := List.getElem_dropLast _
    rw [hget]
    have hsome := hL i hi1
    rw [hinv.cp_eq] at hsome
    split_ifs at hsome with hc
    · exact hc
  have hps_drop_ok := hdrop_in_proc_unused ps hps_step
  have hpt_drop_ok := hdrop_in_proc_unused pt hpt_step
  have hdrop_ne_v : ∀ (L : List (Fin I.order)),
      (∀ i (hi : i + 1 < L.length), cp L[i] = some L[i + 1]) →
      v ∉ L.dropLast := by
    intro L hL hv
    exact hv_not (hdrop_in_proc_unused L hL v hv).1
  have hdisj_drop : ∀ x, x ∈ ps.dropLast → x ∉ pt.dropLast :=
    dropLast_disjoint_of_inv hpv hd hinv hcp_le_par ps pt hps_head hps_ne hps_step hps_nd
      hpt_head hpt_ne hpt_step hpt_nd hps_drop_ok hpt_drop_ok
  -- Now build the full path `fullFin := ps ++ pt.reverse.tail` and verify all properties!
  let fullFin := ps ++ pt.reverse.tail
  let newPath := fullFin.map Fin.val
  let cp1 := clearEdges cp ps
  let cp2 := clearEdges cp1 pt
  have hps_last_elem : ps[ps.length - 1]'(by omega) = v := by
    rw [List.getLast?_eq_getElem?] at hps_v
    rw [List.getElem?_eq_getElem (by omega)] at hps_v
    exact Option.some.inj hps_v
  have hpt_last_elem : pt[pt.length - 1]'(by omega) = v := by
    rw [List.getLast?_eq_getElem?] at hpt_v
    rw [List.getElem?_eq_getElem (by omega)] at hpt_v
    exact Option.some.inj hpt_v
  have hpt_rev_head : pt.reverse.head? = some v := by rw [List.head?_reverse]; exact hpt_v
  have hpt_rev_tail_sub : ∀ x ∈ pt.reverse.tail, x ∈ pt.dropLast := by
    intro x hx
    cases hrev : pt.reverse with
    | nil => rw [hrev] at hx; simp at hx
    | cons hd tl =>
      rw [hrev] at hpt_rev_head hx
      simp only [List.head?_cons, Option.some.injEq] at hpt_rev_head
      simp only [List.tail_cons] at hx
      have hdrop_eq : pt.dropLast = tl.reverse := by
        have h1 : pt = tl.reverse ++ [hd] := by
          have := congrArg List.reverse hrev
          simpa [List.reverse_cons] using this
        rw [h1, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
        simp
      rw [hdrop_eq, List.mem_reverse]; exact hx
  have hfull_nd : fullFin.Nodup := by
    rw [List.nodup_append]
    refine ⟨hps_nd, (List.nodup_reverse.mpr hpt_nd).tail, fun a haps b hapt hab => ?_⟩
    subst hab
    have ha_pt_drop : a ∈ pt.dropLast := hpt_rev_tail_sub a hapt
    by_cases hav : a = v
    · subst hav; exact hdrop_ne_v pt hpt_step ha_pt_drop
    · have ha_ps_drop : a ∈ ps.dropLast := by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem haps
        have hi' : i < ps.length - 1 := by
          by_contra hge
          have hieq : i = ps.length - 1 := by omega
          subst hieq; exact hav hps_last_elem
        exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_dropLast]; omega, List.getElem_dropLast _⟩
      exact hdisj_drop a ha_ps_drop ha_pt_drop
  have hfull_len : fullFin.length = ps.length + pt.length - 1 := by
    simp [fullFin]; omega
  have hfull_get : ∀ k (hk : k < fullFin.length),
      fullFin[k] = if hk1 : k < ps.length then ps[k] else pt[ps.length + pt.length - 2 - k]'(by omega) := by
    intro k hk
    by_cases hk1 : k < ps.length
    · simp only [hk1, ↓reduceDIte, fullFin]
      rw [List.getElem_append_left hk1]
    · simp only [hk1, ↓reduceDIte, fullFin]
      rw [List.getElem_append_right (by omega)]
      rw [List.getElem_tail, List.getElem_reverse]
      congr 1; omega
  have hfull_inc : ∀ k (hk : k < ps.length - 1),
      parent (fullFin[k]'(by omega)) = some (fullFin[k + 1]'(by omega)) := by
    intro k hk
    rw [hfull_get k (by omega), hfull_get (k + 1) (by omega)]
    simp only [show k < ps.length by omega, show k + 1 < ps.length by omega, ↓reduceDIte]
    exact hcp_le_par _ _ (hps_step k (by omega))
  have hfull_dec : ∀ k (hk : ps.length - 1 ≤ k) (hk1 : k + 1 < fullFin.length),
      parent (fullFin[k + 1]'hk1) = some (fullFin[k]'(by omega)) := by
    intro k hk hk1
    rw [hfull_get (k + 1) hk1, hfull_get k (by omega)]
    have hnot : ¬ (k + 1 < ps.length) := by omega
    simp only [hnot, ↓reduceDIte]
    by_cases hkeq : k = ps.length - 1
    · subst hkeq
      simp only [show ps.length - 1 < ps.length by omega, ↓reduceDIte]
      rw [hps_last_elem, ← hpt_last_elem]
      have hstep' := hcp_le_par _ _ (hpt_step (pt.length - 2) (by omega))
      have hidx1 : ps.length + pt.length - 2 - (ps.length - 1 + 1) = pt.length - 2 := by omega
      have hidx2 : pt.length - 2 + 1 = pt.length - 1 := by omega
      simpa [hidx1, hidx2] using hstep'
    · have hnotk : ¬ (k < ps.length) := by omega
      simp only [hnotk, ↓reduceDIte]
      have hstep' := hcp_le_par _ _ (hpt_step (ps.length + pt.length - 2 - (k + 1)) (by omega))
      have hidx : ps.length + pt.length - 2 - (k + 1) + 1 = ps.length + pt.length - 2 - k := by omega
      simpa [hidx] using hstep'
  have hfull_rd : RoutesDemand I newPath := by
    refine ⟨hfull_nd.map Fin.val_injective, ?_, d, hd, ?_, ?_⟩
    · intro a b hab
      obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hab
      simp only [newPath, List.length_zip, List.length_map, List.length_tail] at hk
      have hk1 : k + 1 < fullFin.length := by omega
      simp only [newPath, List.getElem_zip, List.getElem_map, List.getElem_tail, Prod.mk.injEq] at hkeq
      refine ⟨fullFin[k], fullFin[k + 1], hkeq.1, hkeq.2, ?_⟩
      by_cases hkm : k < ps.length - 1
      · exact hpv.parent_adj _ _ (hfull_inc k hkm)
      · exact (hpv.parent_adj _ _ (hfull_dec k (by omega) hk1)).symm
    · rw [List.head?_map, List.head?_append_of_ne_nil _ hps_ne, hps_head]; rfl
    · rw [List.getLast?_map]
      cases htl : pt.reverse.tail with
      | nil =>
        -- pt has length 1, so pt = [v] and d.2 = v
        have hpt1 : pt = [v] := by
          cases hpt_eq : pt with
          | nil => exact (hpt_ne hpt_eq).elim
          | cons a as =>
            cases as with
            | nil => rw [hpt_eq] at hpt_v; simp at hpt_v; subst hpt_v; rfl
            | cons b bs =>
              have : pt.reverse.tail.length = (a :: b :: bs).length - 1 := by rw [hpt_eq]; simp
              rw [htl] at this; simp at this
        have hd2v : d.2 = v := by rw [hpt1] at hpt_head; simp at hpt_head; exact hpt_head.symm
        simp only [fullFin, htl, List.append_nil, hps_v, Option.map_some, hd2v]
      | cons x xs =>
        rw [List.getLast?_append_of_ne_nil _ (by rw [htl]; exact List.cons_ne_nil _ _)]
        have hpt_rev_last : pt.reverse.getLast? = some d.2 := by
          rw [List.getLast?_reverse]; exact hpt_head
        have hrev_cons : ∃ hd, pt.reverse = hd :: x :: xs := by
          cases hrev : pt.reverse with
          | nil => rw [hrev] at htl; simp at htl
          | cons hd tl => rw [hrev] at htl; simp at htl; exact ⟨hd, by rw [htl]⟩
        obtain ⟨hd, hrev_eq⟩ := hrev_cons
        rw [hrev_eq] at hpt_rev_last
        rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil x xs)] at hpt_rev_last
        rw [htl, hpt_rev_last]; rfl
  -- Characterize edges of newPath
  have hfull_peak : fullFin[ps.length - 1]'(by omega) = v := by
    rw [hfull_get (ps.length - 1) (by omega)]
    simp only [show ps.length - 1 < ps.length by omega, ↓reduceDIte, hps_last_elem]
  have hnew_edges : ∀ u p, parent u = some p → (u.val, p.val) ∈ pathEdges newPath →
      (u ∈ ps.dropLast ∨ u ∈ pt.dropLast) ∧
      ∃ c, AncChain parent u c v ∧ (c.val, v.val) ∈ pathEdges newPath := by
    intro u p hpu he
    rw [mem_pathEdges_iff_fin] at he
    obtain ⟨k, hk1, hpair⟩ := he
    by_cases hkm : k < ps.length - 1
    · have hpar_k := hfull_inc k hkm
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, huq⟩
      · have hfk : fullFin[k] = ps[k] := by
          rw [hfull_get k (by omega)]
          simp only [show k < ps.length by omega, ↓reduceDIte]
        have hdrop : fullFin[k] ∈ ps.dropLast := by
          rw [hfk]; exact List.mem_iff_getElem.mpr ⟨k, by rw [List.length_dropLast]; omega, List.getElem_dropLast _⟩
        obtain ⟨c, hc⟩ := hps_anc v hps_v k (by omega)
        have hc_par := ancChain_mono hcp_le_par hc
        rw [← hfk] at hc_par
        have hc_edge : (c.val, v.val) ∈ pathEdges newPath :=
          ancChain_edge_on_unimodal_path hpv (m := ps.length - 1) (by omega) hfull_inc hfull_dec
            (by omega) (by omega) hc_par (by rw [hfull_peak])
        exact ⟨Or.inl hdrop, c, hc_par, hc_edge⟩
      · exfalso
        have hlt1 := hpv.parent_rank _ _ hpar_k
        have hlt2 := hpv.parent_rank _ _ (huq ▸ hpu)
        omega
    · have hpar_k := hfull_dec k (by omega) hk1
      rcases hpair with ⟨rfl, huq⟩ | ⟨_, rfl⟩
      · exfalso
        have hlt1 := hpv.parent_rank _ _ hpar_k
        have hlt2 := hpv.parent_rank _ _ (huq ▸ hpu)
        omega
      · have hfk1 : fullFin[k + 1] = pt[ps.length + pt.length - 2 - (k + 1)] := by
          rw [hfull_get (k + 1) hk1]
          simp only [show ¬ (k + 1 < ps.length) by omega, ↓reduceDIte]
        have hdrop : fullFin[k + 1] ∈ pt.dropLast := by
          rw [hfk1]; exact List.mem_iff_getElem.mpr
            ⟨ps.length + pt.length - 2 - (k + 1), by rw [List.length_dropLast]; omega, List.getElem_dropLast _⟩
        obtain ⟨c, hc⟩ := hpt_anc v hpt_v (ps.length + pt.length - 2 - (k + 1)) (by omega)
        have hc_par := ancChain_mono hcp_le_par hc
        rw [← hfk1] at hc_par
        have hc_edge : (c.val, v.val) ∈ pathEdges newPath :=
          ancChain_edge_on_unimodal_path hpv (m := ps.length - 1) (by omega) hfull_inc hfull_dec
            hk1 (by omega) hc_par (by rw [hfull_peak])
        exact ⟨Or.inr hdrop, c, hc_par, hc_edge⟩
  -- At most 2 children of v in newPath!
  have hcard_c : ∃ S : Finset (Fin I.order), S.card ≤ 2 ∧
      ∀ c : Fin I.order, parent c = some v → (c.val, v.val) ∈ pathEdges newPath → c ∈ S := by
    let m := ps.length - 1
    let S : Finset (Fin I.order) :=
      (if h1 : 0 < m then {fullFin[m - 1]'(by omega)} else ∅) ∪
      (if h2 : m + 1 < fullFin.length then {fullFin[m + 1]'h2} else ∅)
    refine ⟨S, ?_, ?_⟩
    · calc S.card
          ≤ (if h1 : 0 < m then {fullFin[m - 1]'(by omega)} else (∅ : Finset _)).card +
              (if h2 : m + 1 < fullFin.length then {fullFin[m + 1]'h2} else (∅ : Finset _)).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + 1 := by split_ifs <;> simp
        _ = 2 := rfl
    · intro c _ hc
      rw [mem_pathEdges_iff_fin] at hc
      obtain ⟨k, hk1, hpair⟩ := hc
      have hfm : fullFin[m]'(by omega) = v := hfull_peak
      rcases hpair with ⟨rfl, hv_eq⟩ | ⟨hv_eq, rfl⟩
      · have hk1_eq : k + 1 = m := (List.Nodup.getElem_inj_iff hfull_nd).mp (hv_eq.trans hfm.symm)
        have h1 : 0 < m := by omega
        apply Finset.mem_union_left
        simp only [h1, ↓reduceDIte, Finset.mem_singleton]
        congr 1; omega
      · have hk_eq : k = m := (List.Nodup.getElem_inj_iff hfull_nd).mp (hv_eq.trans hfm.symm)
        have h2 : m + 1 < fullFin.length := by omega
        apply Finset.mem_union_right
        simp only [h2, ↓reduceDIte, Finset.mem_singleton]
        congr 1; omega
  -- Disjointness from all old paths in acc!
  have hdisj_new : ∀ p ∈ acc, Disjoint (pathEdges newPath) (pathEdges p) := by
    intro p hp_acc
    rw [Set.disjoint_left]
    intro e he_new he_p
    obtain ⟨u, q, hqu, he_uq_new, he_eq⟩ := edge_in_forest_iff hpv hfull_rd he_new
    have hu_unused : u ∉ hinv.used := by
      rcases (hnew_edges u q hqu he_uq_new).1 with h1 | h2
      · exact (hps_drop_ok u h1).2
      · exact (hpt_drop_ok u h2).2
    rw [← hinv.tops_fst, List.mem_map] at hp_acc
    obtain ⟨pw, hpw_mem, rfl⟩ := hp_acc
    have he_uq_p : (u.val, q.val) ∈ pathEdges pw.1 := by
      rcases he_eq with rfl | rfl
      · exact he_p
      · rcases he_p with h1 | h2
        · exact Or.inr h1
        · exact Or.inl h2
    exact hu_unused ((hinv.tops_spec pw hpw_mem).2.1 u q hqu he_uq_p).1
  -- Construct updated RouteInv
  let newUsed : Finset (Fin I.order) := hinv.used ∪ ps.dropLast.toFinset ∪ pt.dropLast.toFinset
  refine ⟨{
    used := newUsed
    tops := (newPath, v) :: hinv.tops
    tops_fst := by rw [List.map_cons, hinv.tops_fst]
    cp_eq := by
      intro u
      rw [clearEdges_apply, clearEdges_apply, hinv.cp_eq]
      simp only [newUsed, Finset.mem_union, List.mem_toFinset, not_or]
      by_cases h1 : u ∈ pt.dropLast <;> by_cases h2 : u ∈ ps.dropLast <;>
        by_cases h3 : u ∈ processed <;> by_cases h4 : u ∈ hinv.used <;> simp [h1, h2, h3, h4]
    used_sub := by
      intro u hu
      simp only [newUsed, Finset.mem_union, List.mem_toFinset] at hu
      rcases hu with (h1 | h2) | h3
      · exact hinv.used_sub u h1
      · exact (hps_drop_ok u h2).1
      · exact (hpt_drop_ok u h3).1
    tops_spec := by
      intro pw hpw
      rcases List.mem_cons.mp hpw with rfl | hpw'
      · refine ⟨hfull_rd, fun u p hpu he => ?_, hcard_c⟩
        obtain ⟨hmem_drop, c, hc_anc, hc_e⟩ := hnew_edges u p hpu he
        refine ⟨?_, c, hc_anc, hc_e⟩
        simp only [newUsed, Finset.mem_union, List.mem_toFinset]
        rcases hmem_drop with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h2
      · obtain ⟨hrd, hedg, hc⟩ := hinv.tops_spec pw hpw'
        refine ⟨hrd, fun u p hpu he => ?_, hc⟩
        obtain ⟨hu, c, hanc, hce⟩ := hedg u p hpu he
        exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu), c, hanc, hce⟩
    tops_rank := by
      intro pw hpw w hw
      rcases List.mem_cons.mp hpw with rfl | hpw'
      · exact hproc_le w hw
      · exact hinv.tops_rank pw hpw' w hw
    disj := List.pairwise_cons.mpr ⟨hdisj_new, hinv.disj⟩
    used_cov := by
      intro u hu
      simp only [newUsed, Finset.mem_union, List.mem_toFinset] at hu
      rcases hu with (h1 | h2) | h3
      · obtain ⟨p, hp, pw, hpw, he⟩ := hinv.used_cov u h1
        exact ⟨p, hp, pw, List.mem_cons_of_mem _ hpw, he⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h2
        rw [List.length_dropLast] at hk
        have hget : ps.dropLast[k]'(by rw [List.length_dropLast]; omega) = ps[k] := List.getElem_dropLast _
        rw [hget]
        have hpk : parent ps[k] = some ps[k + 1] := hcp_le_par _ _ (hps_step k (by omega))
        refine ⟨ps[k + 1], hpk, (newPath, v), List.mem_cons_self, ?_⟩
        rw [mem_pathEdges_iff_fin]
        refine ⟨k, by omega, Or.inl ⟨?_, ?_⟩⟩
        · rw [hfull_get k (by omega)]; simp [show k < ps.length by omega]
        · rw [hfull_get (k + 1) (by omega)]; simp [show k + 1 < ps.length by omega]
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h3
        rw [List.length_dropLast] at hk
        have hget : pt.dropLast[k]'(by rw [List.length_dropLast]; omega) = pt[k] := List.getElem_dropLast _
        rw [hget]
        have hpk : parent pt[k] = some pt[k + 1] := hcp_le_par _ _ (hpt_step k (by omega))
        refine ⟨pt[k + 1], hpk, (newPath, v), List.mem_cons_self, ?_⟩
        rw [mem_pathEdges_iff_fin]
        let idx := ps.length + pt.length - 3 - k
        refine ⟨idx, by omega, Or.inr ⟨?_, ?_⟩⟩
        · by_cases hkeq : k + 1 = pt.length - 1
          · rw [hfull_get idx (by omega)]
            have hidx_eq : idx = ps.length - 1 := by omega
            rw [dif_pos (by omega)]
            simp only [hidx_eq, hps_last_elem]
            exact hpt_last_elem.symm.trans (by congr 1; omega)
          · rw [hfull_get idx (by omega)]
            have hnot : ¬ (idx < ps.length) := by omega
            simp only [hnot, ↓reduceDIte]
            congr 1; omega
        · rw [hfull_get (idx + 1) (by omega)]
          have hnot : ¬ (idx + 1 < ps.length) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; omega
    hit := by
      intro Q hQ qFin m hm hqmap hqinc hqdec hqm
      obtain ⟨pw, hpw, hrank, hndisj⟩ := hinv.hit Q hQ qFin m hm hqmap hqinc hqdec hqm
      exact ⟨pw, List.mem_cons_of_mem _ hpw, hrank, hndisj⟩
  }, PLift.up ?_⟩
  -- Prove the second conjunct (any Q for demand d with peak v shares an edge with newPath!)
  intro Q _ qFin m hm hqmap hqhead hqlast hqinc hqdec hqmv
  -- Note: newPath itself routes d with peak v, and in a forest any unimodal path from d.1 to d.2
  -- has the same first (or last) edge! Wait: even simpler, d.1 ≠ d.2 so either 0 < m or m + 1 < qFin.length!
  have hq_ne_len : 2 ≤ qFin.length := by
    have hne : d.1 ≠ d.2 := I.distinctTerminals d hd
    cases qFin with
    | nil => simp at hqhead
    | cons a rest =>
      cases rest with
      | nil => simp at hqhead hqlast; exact (hne (hqhead.symm.trans hqlast)).elim
      | cons _ _ => simp
  refine ⟨(newPath, v), List.mem_cons_self, ?_⟩
  by_cases hm0 : 0 < m
  · -- Edge (qFin[0], qFin[1]) is (d.1, parent d.1) = (ps[0], ps[1])!
    have hq0 : qFin[0]'(by omega) = d.1 := by
      have h := hqhead
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
      exact Option.some.inj h
    have hpar0 : parent d.1 = some (qFin[1]'(by omega)) := by
      rw [← hq0]; exact hqinc 0 hm0
    have hps0 : ps[0]'(by omega) = d.1 := by
      have h := hps_head
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hps_pos] at h
      exact Option.some.inj h
    have hps_len2 : 2 ≤ ps.length := by
      by_contra hlt2
      have hps1 : ps.length = 1 := by omega
      have hd1v : d.1 = v := by rw [← hps0]; simpa [hps1] using hps_last_elem
      have hlt_rk : order.idxOf (qFin[0]'(by omega)) < order.idxOf qFin[m] := by
        exact lt_of_lt_of_le (hpv.parent_rank _ _ (hqinc 0 hm0)) (by
          have h1 : ∀ k (hk1 : 1 ≤ k) (hk : k ≤ m),
              order.idxOf (qFin[1]'(by omega)) ≤ order.idxOf (qFin[k]'(by omega)) := by
            intro k
            induction k with
            | zero => omega
            | succ k ih =>
              intro hk1 hk
              by_cases hk0 : k = 0
              · subst hk0; exact le_rfl
              · exact le_trans (ih (by omega) (by omega)) (le_of_lt (hpv.parent_rank _ _ (hqinc k (by omega))))
          exact h1 m hm0 le_rfl)
      rw [hq0, hqmv, hd1v] at hlt_rk
      exact lt_irrefl _ hlt_rk
    have hps1 : ps[1]'(by omega) = qFin[1]'(by omega) := by
      have h1 := hcp_le_par _ _ (hps_step 0 (by omega))
      rw [hps0, hpar0] at h1
      exact (Option.some.inj h1).symm
    refine ⟨d.1, qFin[1]'(by omega), hpar0, ?_, ?_⟩
    · rw [mem_pathEdges_iff_fin]
      refine ⟨0, by omega, Or.inl ⟨?_, ?_⟩⟩
      · rw [hfull_get 0 (by omega)]; simp [show 0 < ps.length by omega, hps0]
      · rw [hfull_get 1 (by omega)]; simp [show 1 < ps.length by omega, hps1]
    · rw [← hqmap, mem_pathEdges_iff_fin]
      exact ⟨0, by omega, Or.inl ⟨hq0, rfl⟩⟩
  · -- m = 0, so m + 1 < qFin.length, and last edge is (d.2, parent d.2) = (pt[0], pt[1])!
    have hm_eq : m = 0 := by omega
    have hq_last_elem : qFin[qFin.length - 1]'(by omega) = d.2 := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hqlast
      exact Option.some.inj hqlast
    have hpar_last : parent d.2 = some (qFin[qFin.length - 2]'(by omega)) := by
      have := hqdec (qFin.length - 2) (by omega) (by omega)
      have hidx : qFin.length - 2 + 1 = qFin.length - 1 := by omega
      simpa [hidx, hq_last_elem] using this
    have hpt0 : pt[0]'(by omega) = d.2 := by
      have h := hpt_head
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpt_pos] at h
      exact Option.some.inj h
    have hpt_len2 : 2 ≤ pt.length := by
      by_contra hlt2
      have hpt1 : pt.length = 1 := by omega
      have hd2v : d.2 = v := by rw [← hpt0]; simpa [hpt1] using hpt_last_elem
      have h1 : ∀ k (hk : k < qFin.length - 1),
          order.idxOf (qFin[qFin.length - 1]'(by omega)) < order.idxOf (qFin[k]'(by omega)) := by
        intro k hk
        have hstep_dec : ∀ d' (hd' : k + d' < qFin.length),
            order.idxOf (qFin[k + d']'(by omega)) ≤ order.idxOf (qFin[k]'(by omega)) := by
          intro d'
          induction d' with
          | zero => intro _; exact le_rfl
          | succ d' ih =>
            intro hd'
            exact le_trans (le_of_lt (hpv.parent_rank _ _ (hqdec (k + d') (by omega) (by omega))))
              (ih (by omega))
        have hlt1 := hpv.parent_rank _ _ (hqdec (qFin.length - 2) (by omega) (by omega))
        have hidx1 : qFin.length - 2 + 1 = qFin.length - 1 := by omega
        simp only [hidx1] at hlt1
        have hle2 := hstep_dec (qFin.length - 2 - k) (by omega)
        have hidx2 : k + (qFin.length - 2 - k) = qFin.length - 2 := by omega
        simp only [hidx2] at hle2
        exact lt_of_lt_of_le hlt1 hle2
      have hlt_rk := h1 0 (by omega)
      simp only [hq_last_elem, hd2v] at hlt_rk
      have h0m : qFin[0]'(by omega) = v := by simpa [hm_eq] using hqmv
      rw [h0m] at hlt_rk
      exact lt_irrefl _ hlt_rk
    have hpt1 : pt[1]'(by omega) = qFin[qFin.length - 2]'(by omega) := by
      have h1 := hcp_le_par _ _ (hpt_step 0 (by omega))
      rw [hpt0, hpar_last] at h1
      exact (Option.some.inj h1).symm
    refine ⟨d.2, qFin[qFin.length - 2]'(by omega), hpar_last, ?_, ?_⟩
    · rw [mem_pathEdges_iff_fin]
      refine ⟨fullFin.length - 2, by omega, Or.inr ⟨?_, ?_⟩⟩
      · by_cases hpt2 : pt.length = 2
        · rw [hfull_get (fullFin.length - 2) (by omega)]
          have heq_m : fullFin.length - 2 = ps.length - 1 := by omega
          rw [dif_pos (by omega)]
          simp only [heq_m, hps_last_elem]
          rw [← hpt1]
          exact hpt_last_elem.symm.trans (by congr 1; omega)
        · rw [hfull_get (fullFin.length - 2) (by omega)]
          have hnot : ¬ (fullFin.length - 2 < ps.length) := by omega
          simp only [hnot, ↓reduceDIte]
          have hidx : ps.length + pt.length - 2 - (fullFin.length - 2) = 1 := by omega
          simp only [hidx, hpt1]
      · rw [hfull_get (fullFin.length - 2 + 1) (by omega)]
        have hnot : ¬ (fullFin.length - 2 + 1 < ps.length) := by omega
        simp only [hnot, ↓reduceDIte]
        have hidx : ps.length + pt.length - 2 - (fullFin.length - 2 + 1) = 0 := by omega
        simp only [hidx, hpt0]
    · rw [← hqmap, mem_pathEdges_iff_fin]
      refine ⟨qFin.length - 2, by omega, Or.inr ⟨rfl, ?_⟩⟩
      have hidx : qFin.length - 2 + 1 = qFin.length - 1 := by omega
      simpa [hidx] using hq_last_elem
private noncomputable def routeDemand_preserves {I : RoutingInput}
    {parent : Fin I.order → Option (Fin I.order)} {order : List (Fin I.order)}
    (hpv : PeelValid I parent order)
    {processed : List (Fin I.order)} {v : Fin I.order}
    (hv_not : v ∉ processed)
    (_hproc_lt : ∀ x ∈ processed, order.idxOf x < order.idxOf v)
    (hproc_le : ∀ w, w ∉ processed → order.idxOf v ≤ order.idxOf w)
    {d : Fin I.order × Fin I.order} (hd : d ∈ I.demands)
    {cp : Fin I.order → Option (Fin I.order)} {acc : List (List ℕ)}
    (hinv : RouteInv I parent order processed cp acc) :
    let r := routeDemand v d cp acc
    RouteInv I parent order processed r.1 r.2 ×
      PLift (∀ Q, RoutesDemand I Q →
        ∀ (ps : List (Fin I.order)) (m : ℕ) (hm : m < ps.length), ps.map Fin.val = Q →
          ps.head? = some d.1 → ps.getLast? = some d.2 →
          (∀ i (hi : i < m), parent (ps[i]'(by omega)) = some (ps[i + 1]'(by omega))) →
          (∀ i (hi : m ≤ i) (hi1 : i + 1 < ps.length), parent (ps[i + 1]'hi1) = some (ps[i]'(by omega))) →
          ps[m]'hm = v →
          ∃ pw : List ℕ × Fin I.order, pw.1 ∈ r.2 ∧
            (∃ u p, parent u = some p ∧ (u.val, p.val) ∈ pathEdges pw.1 ∧ (u.val, p.val) ∈ pathEdges Q)) := by
  classical
  dsimp only [routeDemand]
  have hcp_le_par : ∀ u p, cp u = some p → parent u = some p := by
    intro u p h
    rw [hinv.cp_eq] at h
    split_ifs at h with hcond
    · exact h
  have hcp_rank : ∀ u p, cp u = some p → order.idxOf u < order.idxOf p := fun u p h =>
    hpv.parent_rank u p (hcp_le_par u p h)
  have hbound : ∀ u, order.idxOf u < I.order := by
    intro u
    have hlen_ord : order.length = I.order := by
      have h1 : order.toFinset = Finset.univ := by
        ext x; simp [hpv.mem_all x]
      have h2 := List.toFinset_card_of_nodup hpv.nodup
      rw [h1, Finset.card_univ, Fintype.card_fin] at h2
      exact h2.symm
    have hlt := List.idxOf_lt_length_of_mem (hpv.mem_all u)
    omega
  obtain ⟨hps_head, hps_ne, hps_step, _, _, hps_nd, hps_anc⟩ :=
    followUp_spec hcp_rank hbound I.order d.1 (by omega)
  obtain ⟨hpt_head, hpt_ne, hpt_step, _, _, hpt_nd, hpt_anc⟩ :=
    followUp_spec hcp_rank hbound I.order d.2 (by omega)
  by_cases hcond : (followUp cp I.order d.1).getLast? = some v ∧ (followUp cp I.order d.2).getLast? = some v
  · rw [if_pos hcond]
    exact routeDemand_accept_core hpv hv_not hproc_le hd hinv hcp_le_par
      (followUp cp I.order d.1) (followUp cp I.order d.2)
      hps_head hps_ne hps_step hps_nd hps_anc
      hpt_head hpt_ne hpt_step hpt_nd hpt_anc
      hcond.1 hcond.2
  · rw [if_neg hcond]
    refine ⟨hinv, PLift.up ?_⟩
    -- If hcond is false, some edge of Q (from d.1 to d.2 with peak v) MUST already be in hinv.used!
    intro Q hQ qFin m hm hqmap hqhead hqlast hqinc hqdec hqmv
    have hex_used : ∃ u, (u ∈ (qFin.take (m + 1)).dropLast ∨
        ∃ (j : ℕ) (hj1 : j + 1 < qFin.length), m ≤ j ∧ qFin[j + 1]'hj1 = u) ∧ u ∈ hinv.used := by
      by_contra hall
      push Not at hall
      -- Then cp agrees with parent on BOTH legs of qFin, so followUp reaches v on both legs!
      have hleg1 : followUp cp I.order d.1 = qFin.take (m + 1) := by
        refine followUp_eq_of_chain (qFin.take (m + 1)) I.order d.1 ?_ ?_ ?_ ?_
        · simp only [List.length_take]
          have hlen_le : qFin.length ≤ I.order := by
            have := List.toFinset_card_of_nodup (by
              have hndQ : (qFin.map Fin.val).Nodup := hqmap ▸ hQ.1
              exact List.Nodup.of_map Fin.val hndQ)
            have hcard_le : qFin.toFinset.card ≤ Fintype.card (Fin I.order) := Finset.card_le_univ _
            rw [Fintype.card_fin] at hcard_le
            omega
          omega
        · rw [List.head?_take]; simp [hqhead]
        · intro i hi
          simp only [List.length_take] at hi
          have him : i < m := by omega
          rw [List.getElem_take, List.getElem_take]
          rw [hinv.cp_eq]
          have hnot_u : qFin[i]'(by omega) ∉ hinv.used := fun hu =>
            hall (qFin[i]'(by omega)) (Or.inl (by
              rw [List.mem_iff_getElem]
              refine ⟨i, by rw [List.length_dropLast, List.length_take]; omega, ?_⟩
              rw [List.getElem_dropLast, List.getElem_take])) hu
          have hproc_u : qFin[i]'(by omega) ∈ processed := by
            by_contra hnotp
            have hle := hproc_le (qFin[i]'(by omega)) hnotp
            have hlt : order.idxOf (qFin[i]'(by omega)) < order.idxOf qFin[m] := by
              have h1 := hpv.parent_rank _ _ (hqinc i him)
              have h2 : ∀ k (hk : i + 1 + k ≤ m),
                  order.idxOf (qFin[i + 1]'(by omega)) ≤ order.idxOf (qFin[i + 1 + k]'(by omega)) := by
                intro k
                induction k with
                | zero => intro _; exact le_rfl
                | succ k ih =>
                  intro hk
                  exact le_trans (ih (by omega)) (le_of_lt (hpv.parent_rank _ _ (hqinc (i + 1 + k) (by omega))))
              have h2m := h2 (m - (i + 1)) (by omega)
              have hidx : i + 1 + (m - (i + 1)) = m := by omega
              simp only [hidx] at h2m
              exact lt_of_lt_of_le h1 h2m
            rw [hqmv] at hlt; omega
          simp [hproc_u, hnot_u, hqinc i him]
        · intro w hw
          rw [List.getLast?_eq_getElem?] at hw
          have hlen_t : (qFin.take (m + 1)).length = m + 1 := by simp; omega
          rw [hlen_t, List.getElem?_eq_getElem (by omega), List.getElem_take] at hw
          simp only [Nat.add_sub_cancel, Option.some.injEq] at hw
          subst hw; rw [hqmv, hinv.cp_eq]; simp [hv_not]
      have hleg2 : followUp cp I.order d.2 = (qFin.drop m).reverse := by
        refine followUp_eq_of_chain (qFin.drop m).reverse I.order d.2 ?_ ?_ ?_ ?_
        · simp only [List.length_reverse, List.length_drop]
          have hlen_le : qFin.length ≤ I.order := by
            have := List.toFinset_card_of_nodup (List.Nodup.of_map Fin.val (hqmap ▸ hQ.1))
            have hcard_le : qFin.toFinset.card ≤ Fintype.card (Fin I.order) := Finset.card_le_univ _
            rw [Fintype.card_fin] at hcard_le; omega
          omega
        · rw [List.head?_reverse, List.getLast?_drop]; simp [show m < qFin.length from hm, hqlast]
        · intro i hi
          simp only [List.length_reverse, List.length_drop] at hi
          rw [List.getElem_reverse, List.getElem_reverse, List.getElem_drop, List.getElem_drop]
          simp only [List.length_drop]
          let j := m + (qFin.length - m - 1 - (i + 1))
          have hj_ge : m ≤ j := by omega
          have hj1 : j + 1 < qFin.length := by omega
          have hidx1 : m + (qFin.length - m - 1 - i) = j + 1 := by omega
          simp only [hidx1]
          rw [hinv.cp_eq]
          have hnot_u : qFin[j + 1] ∉ hinv.used := fun hu =>
            hall qFin[j + 1] (Or.inr ⟨j, hj1, hj_ge, rfl⟩) hu
          have hproc_u : qFin[j + 1] ∈ processed := by
            by_contra hnotp
            have hle := hproc_le qFin[j + 1] hnotp
            have hlt : order.idxOf qFin[j + 1] < order.idxOf qFin[m] := by
              have h1 := hpv.parent_rank _ _ (hqdec j hj_ge hj1)
              have h2 : ∀ k (hk : m + k ≤ j),
                  order.idxOf (qFin[m + k]'(by omega)) ≤ order.idxOf qFin[m] := by
                intro k
                induction k with
                | zero => intro _; exact le_rfl
                | succ k ih =>
                  intro hk
                  exact le_trans (le_of_lt (hpv.parent_rank _ _ (hqdec (m + k) (by omega) (by omega))))
                    (ih (by omega))
              have h2j := h2 (j - m) (by omega)
              have hidx : m + (j - m) = j := by omega
              simp only [hidx] at h2j
              exact lt_of_lt_of_le h1 h2j
            rw [hqmv] at hlt; omega
          simp [hproc_u, hnot_u, hqdec j hj_ge hj1, j]
        · intro w hw
          rw [List.getLast?_reverse, List.head?_drop] at hw
          rw [List.getElem?_eq_getElem hm] at hw
          simp only [Option.some.injEq] at hw
          subst hw; rw [hqmv, hinv.cp_eq]; simp [hv_not]
      apply hcond
      constructor
      · rw [hleg1, List.getLast?_eq_getElem?]
        have hlen_t : (qFin.take (m + 1)).length = m + 1 := by simp; omega
        rw [hlen_t, List.getElem?_eq_getElem (by omega), List.getElem_take]
        simpa using hqmv
      · rw [hleg2, List.getLast?_reverse, List.head?_drop, List.getElem?_eq_getElem hm]
        exact congrArg some hqmv
    obtain ⟨u, hu_on, hu_used⟩ := hex_used
    obtain ⟨p, hpu, pw, hpw_mem, he_pw⟩ := hinv.used_cov u hu_used
    refine ⟨pw, hinv.tops_fst ▸ List.mem_map_of_mem hpw_mem, u, p, hpu, he_pw, ?_⟩
    rw [← hqmap, mem_pathEdges_iff_fin]
    rcases hu_on with h1 | ⟨j, hj1, hj, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
      rw [List.length_dropLast, List.length_take] at hi
      have him : i < m := by omega
      have hget : (qFin.take (m + 1)).dropLast[i]'(by rw [List.length_dropLast, List.length_take]; omega) =
          qFin[i]'(by omega) := by rw [List.getElem_dropLast, List.getElem_take]
      rw [hget] at hpu ⊢
      have hpar := hqinc i him
      rw [hpu] at hpar
      have hp_eq : p = qFin[i + 1]'(by omega) := Option.some.inj hpar
      exact ⟨i, by omega, Or.inl ⟨rfl, hp_eq.symm⟩⟩
    · have hpar := hqdec j hj hj1
      rw [hpu] at hpar
      have hp_eq : p = qFin[j]'(by omega) := Option.some.inj hpar
      exact ⟨j, hj1, Or.inr ⟨hp_eq.symm, rfl⟩⟩

private noncomputable def routeDemands_preserves {I : RoutingInput}
    {parent : Fin I.order → Option (Fin I.order)} {order : List (Fin I.order)}
    (hpv : PeelValid I parent order)
    {processed : List (Fin I.order)} {v : Fin I.order}
    (hv_not : v ∉ processed)
    (hproc_lt : ∀ x ∈ processed, order.idxOf x < order.idxOf v)
    (hproc_le : ∀ w, w ∉ processed → order.idxOf v ≤ order.idxOf w)
    (ds : List (Fin I.order × Fin I.order)) (hds : ∀ d ∈ ds, d ∈ I.demands)
    {cp : Fin I.order → Option (Fin I.order)} {acc : List (List ℕ)}
    (hinv : RouteInv I parent order processed cp acc) :
    let r := routeDemands v ds cp acc
    RouteInv I parent order processed r.1 r.2 ×
      PLift ((∀ p ∈ acc, p ∈ r.2) ∧
      (∀ d ∈ ds, ∀ Q, RoutesDemand I Q →
        ∀ (ps : List (Fin I.order)) (m : ℕ) (hm : m < ps.length), ps.map Fin.val = Q →
          ps.head? = some d.1 → ps.getLast? = some d.2 →
          (∀ i (hi : i < m), parent (ps[i]'(by omega)) = some (ps[i + 1]'(by omega))) →
          (∀ i (hi : m ≤ i) (hi1 : i + 1 < ps.length), parent (ps[i + 1]'hi1) = some (ps[i]'(by omega))) →
          ps[m]'hm = v →
          ∃ p ∈ r.2, ¬ Disjoint (pathEdges p) (pathEdges Q))) := by
  induction ds generalizing cp acc with
  | nil =>
    exact ⟨hinv, PLift.up ⟨fun _ hp => hp, fun _ hd => by simp at hd⟩⟩
  | cons d ds ih =>
    simp only [routeDemands]
    obtain ⟨hinv1, ⟨hhit1⟩⟩ := routeDemand_preserves hpv hv_not hproc_lt hproc_le
      (hds d List.mem_cons_self) hinv
    obtain ⟨hinv2, ⟨hsub2, hhit2⟩⟩ := ih (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) hinv1
    have hsub1 : ∀ p ∈ acc, p ∈ (routeDemand v d cp acc).2 := by
      intro p hp
      dsimp only [routeDemand]
      split_ifs
      · exact List.mem_cons_of_mem _ hp
      · exact hp
    refine ⟨hinv2, PLift.up ⟨fun p hp => hsub2 p (hsub1 p hp),
      fun d' hd' Q hQ ps m hm hmap hhd hlt hinc hdec hmv => ?_⟩⟩
    rcases List.mem_cons.mp hd' with rfl | hd''
    · obtain ⟨pw, hpw_in, u, q, _, he1, he2⟩ := hhit1 Q hQ ps m hm hmap hhd hlt hinc hdec hmv
      exact ⟨pw.1, hsub2 pw.1 hpw_in, Set.not_disjoint_iff.mpr ⟨(u.val, q.val), he1, he2⟩⟩
    · exact hhit2 d' hd'' Q hQ ps m hm hmap hhd hlt hinc hdec hmv

private noncomputable def routeOrder_preserves {I : RoutingInput}
    {parent : Fin I.order → Option (Fin I.order)} {order : List (Fin I.order)}
    (hpv : PeelValid I parent order) :
    ∀ (rem processed : List (Fin I.order))
      (hsplit : order = processed ++ rem)
      (cp : Fin I.order → Option (Fin I.order)) (acc : List (List ℕ)),
      RouteInv I parent order processed cp acc →
      RouteInv I parent order order (routeOrder I parent rem cp acc).1 (routeOrder I parent rem cp acc).2 := by
  intro rem
  induction rem with
  | nil =>
    intro processed hsplit cp acc hinv
    simp only [List.append_nil] at hsplit
    subst hsplit
    exact hinv
  | cons v vs ih =>
    intro processed hsplit cp acc hinv
    have hnd_split : (processed ++ v :: vs).Nodup := hsplit ▸ hpv.nodup
    have hv_not : v ∉ processed := by
      rw [List.nodup_append] at hnd_split
      intro hv; exact hnd_split.2.2 v hv v List.mem_cons_self rfl
    have hproc_lt : ∀ x ∈ processed, order.idxOf x < order.idxOf v := by
      intro x hx
      rw [hsplit]
      rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_notMem hv_not]
      simp only [List.idxOf_cons_self, add_zero]
      exact List.idxOf_lt_length_of_mem hx
    have hproc_le : ∀ w, w ∉ processed → order.idxOf v ≤ order.idxOf w := by
      intro w hw
      rw [hsplit, List.idxOf_append_of_notMem hv_not, List.idxOf_append_of_notMem hw]
      simp
    obtain ⟨hinv1, ⟨_, hhit_v⟩⟩ := routeDemands_preserves hpv hv_not hproc_lt hproc_le
      I.demands (fun _ h => h) hinv
    let r := routeDemands v I.demands cp acc
    let hinv_next : RouteInv I parent order (processed ++ [v])
        (Function.update r.1 v (parent v)) r.2 := {
      used := hinv1.used
      tops := hinv1.tops
      tops_fst := hinv1.tops_fst
      cp_eq := by
        intro u
        by_cases huv : u = v
        · rw [huv]
          have hv_unused : v ∉ hinv1.used := fun hu => hv_not (hinv1.used_sub v hu)
          simp [hv_unused]
        · rw [Function.update_of_ne huv, hinv1.cp_eq]
          simp [huv]
      used_sub := fun u hu => List.mem_append_left [v] (hinv1.used_sub u hu)
      tops_spec := hinv1.tops_spec
      tops_rank := by
        intro pw hpw w hw
        apply hinv1.tops_rank pw hpw w
        intro hwp; exact hw (List.mem_append_left [v] hwp)
      disj := hinv1.disj
      used_cov := hinv1.used_cov
      hit := by
        intro Q hQ ps m hm hmap hinc hdec hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hinv1.hit Q hQ ps m hm hmap hinc hdec h1
        · simp only [List.mem_singleton] at h2
          -- Q has peak v; find the demand d ∈ I.demands that Q routes!
          have ⟨_, _, d, hd_mem, hhd, hlt⟩ := hQ
          have hps_hd : ps.head? = some d.1 := by
            have : (ps.map Fin.val).head? = some d.1.val := hmap ▸ hhd
            rw [List.head?_map] at this
            cases h : ps.head? with
            | none => rw [h] at this; simp at this
            | some x => rw [h] at this; simp at this; exact congrArg some (Fin.ext this)
          have hps_lt : ps.getLast? = some d.2 := by
            have : (ps.map Fin.val).getLast? = some d.2.val := hmap ▸ hlt
            rw [List.getLast?_map] at this
            cases h : ps.getLast? with
            | none => rw [h] at this; simp at this
            | some x => rw [h] at this; simp at this; exact congrArg some (Fin.ext this)
          obtain ⟨p, hp_in, hndisj⟩ := hhit_v d hd_mem Q hQ ps m hm hmap hps_hd hps_lt hinc hdec h2
          rw [← hinv1.tops_fst, List.mem_map] at hp_in
          obtain ⟨pw, hpw_mem, rfl⟩ := hp_in
          exact ⟨pw, hpw_mem, h2 ▸ hinv1.tops_rank pw hpw_mem v hv_not, hndisj⟩
    }
    simp only [routeOrder]
    exact ih (processed ++ [v]) (by simpa [List.append_assoc] using hsplit) _ _ hinv_next

private theorem forestRoute_spec {I : RoutingInput} (htw : HasTreewidthAtMost I 1) :
    Feasible I (forestRoute I) ∧
      ∀ paths : List (List ℕ), Feasible I paths →
        paths.length ≤ 2 * (forestRoute I).length := by
  obtain ⟨parent, order, hpeel⟩ := peel_of_treewidth_one htw
  have hpv := peel_valid hpeel
  let hinit : RouteInv I parent order [] (fun _ => none) [] := {
    used := ∅
    tops := []
    tops_fst := rfl
    cp_eq := fun _ => by simp
    used_sub := fun _ h => by simp at h
    tops_spec := fun _ h => by simp at h
    tops_rank := fun _ h => by simp at h
    disj := List.Pairwise.nil
    used_cov := fun _ h => by simp at h
    hit := fun _ _ _ _ _ _ _ _ h => by simp at h
  }
  let hfin := routeOrder_preserves hpv order [] rfl (fun _ => none) [] hinit
  have hroute_eq : forestRoute I = (routeOrder I parent order (fun _ => none) []).2 := by
    simp [forestRoute, hpeel]
  rw [hroute_eq]
  refine ⟨⟨?_, hfin.disj⟩, ?_⟩
  · intro p hp
    rw [← hfin.tops_fst, List.mem_map] at hp
    obtain ⟨pw, hpw, rfl⟩ := hp
    exact (hfin.tops_spec pw hpw).1
  · intro paths hfeas
    classical
    -- Map each index i : Fin paths.length to a child c of some top(P) in hfin.tops
    let topCh : (List ℕ × Fin I.order) → Finset (Fin I.order) := fun pw =>
      Finset.univ.filter (fun c : Fin I.order =>
        parent c = some pw.2 ∧ (c.val, pw.2.val) ∈ pathEdges pw.1)
    have htopCh_card : ∀ pw ∈ hfin.tops, (topCh pw).card ≤ 2 := by
      intro pw hpw
      obtain ⟨S, hScard, hSmem⟩ := (hfin.tops_spec pw hpw).2.2
      refine le_trans (Finset.card_le_card fun c hc => ?_) hScard
      simp only [topCh, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact hSmem c hc.1 hc.2
    have hfor_each : ∀ i : Fin paths.length,
        ∃ c : Fin I.order, (∃ pw ∈ hfin.tops, c ∈ topCh pw) ∧
          ∃ w, parent c = some w ∧ (c.val, w.val) ∈ pathEdges paths[i.val] := by
      intro i
      have hQ : RoutesDemand I paths[i.val] := hfeas.1 paths[i.val] (List.getElem_mem i.isLt)
      obtain ⟨ps, d, hmap, hnd, hlen2, hadj, _, _, _⟩ := lift_routesDemand hQ
      obtain ⟨m, hm, hinc, hdec⟩ := forest_path_unimodal hpv hnd hlen2 hadj
      obtain ⟨pw, hpw_mem, hrank_le, hndisj⟩ :=
        hfin.hit paths[i.val] hQ ps m hm hmap hinc hdec (hpv.mem_all ps[m])
      rw [Set.not_disjoint_iff] at hndisj
      obtain ⟨e, he_pw, he_Q⟩ := hndisj
      obtain ⟨u, p, hpu, he_up_Q, he_eq⟩ := edge_in_forest_iff hpv hQ he_Q
      have he_up_pw : (u.val, p.val) ∈ pathEdges pw.1 := by
        rcases he_eq with rfl | rfl
        · exact he_pw
        · rcases he_pw with h1 | h2
          · exact Or.inr h1
          · exact Or.inl h2
      obtain ⟨_, c, hanc, hc_pw⟩ := (hfin.tops_spec pw hpw_mem).2.1 u p hpu he_up_pw
      -- Locate u in ps as a non-peak vertex
      rw [← hmap, mem_pathEdges_iff_fin] at he_up_Q
      obtain ⟨k, hk1, hpair⟩ := he_up_Q
      have hu_idx : ∃ (idx : ℕ) (hidx : idx < ps.length), idx ≠ m ∧ ps[idx] = u := by
        by_cases hkm : k < m
        · have hpar := hinc k hkm
          rcases hpair with ⟨rfl, _⟩ | ⟨rfl, huq⟩
          · exact ⟨k, by omega, by omega, rfl⟩
          · exfalso
            have hlt1 := hpv.parent_rank _ _ hpar
            have hlt2 := hpv.parent_rank _ _ (huq ▸ hpu)
            omega
        · have hpar := hdec k (by omega) hk1
          rcases hpair with ⟨rfl, huq⟩ | ⟨_, rfl⟩
          · exfalso
            have hlt1 := hpv.parent_rank _ _ hpar
            have hlt2 := hpv.parent_rank _ _ (huq ▸ hpu)
            omega
          · exact ⟨k + 1, hk1, by omega, rfl⟩
      obtain ⟨idx, hidx, hidx_ne, hidx_u⟩ := hu_idx
      have hc_Q : (c.val, pw.2.val) ∈ pathEdges paths[i.val] := by
        rw [← hmap]
        exact ancChain_edge_on_unimodal_path hpv hm hinc hdec hidx hidx_ne (hidx_u ▸ hanc) hrank_le
      have hpc : parent c = some pw.2 := ancChain_parent_child hanc
      refine ⟨c, ⟨pw, hpw_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hpc, hc_pw⟩⟩,
        pw.2, hpc, hc_Q⟩
    classical
    let f : Fin paths.length → Fin I.order := fun i => (hfor_each i).choose
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      obtain ⟨_, wi, hpi, hei⟩ := (hfor_each i).choose_spec
      obtain ⟨_, wj, hpj, hej⟩ := (hfor_each j).choose_spec
      change parent (f i) = some wi at hpi
      change parent (f j) = some wj at hpj
      change ((f i).val, wi.val) ∈ pathEdges paths[i.val] at hei
      change ((f j).val, wj.val) ∈ pathEdges paths[j.val] at hej
      rw [← hij] at hpj hej
      have hwij : wi = wj := Option.some.inj (hpi.symm.trans hpj)
      subst hwij
      have hdisj : Disjoint (pathEdges paths[i.val]) (pathEdges paths[j.val]) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hfeas.2 i.val j.val i.isLt j.isLt hlt
        · exact (List.pairwise_iff_getElem.mp hfeas.2 j.val i.val j.isLt i.isLt hgt).symm
      exact Set.disjoint_left.mp hdisj hei hej
    let U : Finset (Fin I.order) := hfin.tops.foldr (fun pw s => topCh pw ∪ s) ∅
    have hU_sub : Finset.univ.image f ⊆ U := by
      intro c hc
      rw [Finset.mem_image] at hc
      obtain ⟨i, _, rfl⟩ := hc
      obtain ⟨⟨pw, hpw, hc_pw⟩, _⟩ := (hfor_each i).choose_spec
      have hfold : ∀ (L : List (List ℕ × Fin I.order)), pw ∈ L →
          f i ∈ L.foldr (fun x s => topCh x ∪ s) ∅ := by
        intro L hL
        induction L with
        | nil => simp at hL
        | cons x xs ih =>
          simp only [List.foldr_cons, Finset.mem_union]
          rcases List.mem_cons.mp hL with rfl | hL'
          · exact Or.inl hc_pw
          · exact Or.inr (ih hL')
      exact hfold hfin.tops hpw
    have hU_card : U.card ≤ 2 * hfin.tops.length := by
      have hfold_card : ∀ (L : List (List ℕ × Fin I.order)),
          (∀ pw ∈ L, (topCh pw).card ≤ 2) →
          (L.foldr (fun x s => topCh x ∪ s) ∅).card ≤ 2 * L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.foldr_cons, List.length_cons]
          have hx := hL x List.mem_cons_self
          have hxs := ih (fun pw hpw => hL pw (List.mem_cons_of_mem _ hpw))
          have hu := Finset.card_union_le (topCh x) (xs.foldr (fun x s => topCh x ∪ s) ∅)
          omega
      exact hfold_card hfin.tops htopCh_card
    have htops_len : hfin.tops.length = (routeOrder I parent order (fun _ => none) []).2.length := by
      have h := congrArg List.length hfin.tops_fst
      simpa using h
    calc paths.length = Fintype.card (Fin paths.length) := (Fintype.card_fin _).symm
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective Finset.univ hf_inj).symm
      _ ≤ U.card := Finset.card_le_card hU_sub
      _ ≤ 2 * hfin.tops.length := hU_card
      _ = 2 * (routeOrder I parent order (fun _ => none) []).2.length := by rw [htops_len]


/-! ### Part 3: Generic Structured Stack-Program Compiler to `FinTM2` -/

private inductive FK
  | inp | out | nU | adj | dem | done | par | curPar | ord
  | res | resCnt | vCur | ps | pt | u1 | u2 | c1 | c2 | t1 | t2 | t3 | flg
  deriving DecidableEq

private instance : Fintype FK :=
  Fintype.ofList
    [.inp, .out, .nU, .adj, .dem, .done, .par, .curPar, .ord,
     .res, .resCnt, .vCur, .ps, .pt, .u1, .u2, .c1, .c2, .t1, .t2, .t3, .flg]
    (fun x => by cases x <;> decide)

private instance instFintypeAlphabet : Fintype Alphabet :=
  Fintype.ofList [.blank, .bit false, .bit true, .bra, .ket, .comma]
    (fun x => by cases x with | bit b => cases b <;> decide | _ => decide)

private inductive Prog where
  | noop : Prog
  | push (k : FK) (a : Alphabet) : Prog
  | pop (k : FK) : Prog
  | move1 (src dst : FK) : Prog
  | dup1 (src d1 d2 : FK) : Prog
  | seq (p q : Prog) : Prog
  | ifEmpty (k : FK) (t f : Prog) : Prog
  | ifHead (k : FK) (a : Alphabet) (t f : Prog) : Prog
  | whileNonEmpty (k : FK) (body : Prog) : Prog
  | whileHeadNe (k : FK) (a : Alphabet) (body : Prog) : Prog


private def Loc : Prog → Type
  | .noop => Unit
  | .push _ _ => Unit
  | .pop _ => Unit
  | .move1 _ _ => Unit
  | .dup1 _ _ _ => Unit
  | .seq p q => Loc p ⊕ Loc q
  | .ifEmpty _ t f => Unit ⊕ Loc t ⊕ Loc f
  | .ifHead _ _ t f => Unit ⊕ Loc t ⊕ Loc f
  | .whileNonEmpty _ body => Unit ⊕ Loc body
  | .whileHeadNe _ _ body => Unit ⊕ Loc body

private def fintypeLoc : (p : Prog) → Fintype (Loc p)
  | .noop => inferInstanceAs (Fintype Unit)
  | .push _ _ => inferInstanceAs (Fintype Unit)
  | .pop _ => inferInstanceAs (Fintype Unit)
  | .move1 _ _ => inferInstanceAs (Fintype Unit)
  | .dup1 _ _ _ => inferInstanceAs (Fintype Unit)
  | .seq p q => @instFintypeSum _ _ (fintypeLoc p) (fintypeLoc q)
  | .ifEmpty _ t f =>
      @instFintypeSum _ _ inferInstance (@instFintypeSum _ _ (fintypeLoc t) (fintypeLoc f))
  | .ifHead _ _ t f =>
      @instFintypeSum _ _ inferInstance (@instFintypeSum _ _ (fintypeLoc t) (fintypeLoc f))
  | .whileNonEmpty _ body => @instFintypeSum _ _ inferInstance (fintypeLoc body)
  | .whileHeadNe _ _ body => @instFintypeSum _ _ inferInstance (fintypeLoc body)

private instance (p : Prog) : Fintype (Loc p) := fintypeLoc p

private def entry : (p : Prog) → Loc p
  | .noop => ()
  | .push _ _ => ()
  | .pop _ => ()
  | .move1 _ _ => ()
  | .dup1 _ _ _ => ()
  | .seq p _ => .inl (entry p)
  | .ifEmpty _ _ _ => .inl ()
  | .ifHead _ _ _ _ => .inl ()
  | .whileNonEmpty _ _ => .inl ()
  | .whileHeadNe _ _ _ => .inl ()

private abbrev PReg := Option Alphabet

private abbrev PStmt (Λ : Type) := TM2.Stmt (fun _ : FK => Alphabet) Λ PReg

private def compileStmt {Λ : Type} : (p : Prog) → (Loc p → Λ) → Λ → Loc p → PStmt Λ
  | .noop, _, exit, () => .goto (fun _ => exit)
  | .push k a, _, exit, () => .push k (fun _ => a) (.goto (fun _ => exit))
  | .pop k, _, exit, () => .pop k (fun v _ => v) (.goto (fun _ => exit))
  | .move1 src dst, _, exit, () =>
      .pop src (fun _ o => o)
        (.branch Option.isSome
          (.push dst (fun o => o.getD .blank) (.goto (fun _ => exit)))
          (.goto (fun _ => exit)))
  | .dup1 src d1 d2, _, exit, () =>
      .pop src (fun _ o => o)
        (.branch Option.isSome
          (.push d1 (fun o => o.getD .blank)
            (.push d2 (fun o => o.getD .blank) (.goto (fun _ => exit))))
          (.goto (fun _ => exit)))
  | .seq p q, emb, exit, .inl lp =>
      compileStmt p (fun x => emb (.inl x)) (emb (.inr (entry q))) lp
  | .seq p q, emb, exit, .inr lq =>
      compileStmt q (fun x => emb (.inr x)) exit lq
  | .ifEmpty k t f, emb, _exit, .inl () =>
      .peek k (fun _ o => o)
        (.branch Option.isNone
          (.goto (fun _ => emb (.inr (.inl (entry t)))))
          (.goto (fun _ => emb (.inr (.inr (entry f))))))
  | .ifEmpty _ t _, emb, exit, .inr (.inl lt) =>
      compileStmt t (fun x => emb (.inr (.inl x))) exit lt
  | .ifEmpty _ _ f, emb, exit, .inr (.inr lf) =>
      compileStmt f (fun x => emb (.inr (.inr x))) exit lf
  | .ifHead k a t f, emb, _exit, .inl () =>
      .peek k (fun _ o => o)
        (.branch (fun o => o == some a)
          (.goto (fun _ => emb (.inr (.inl (entry t)))))
          (.goto (fun _ => emb (.inr (.inr (entry f))))))
  | .ifHead _ _ t _, emb, exit, .inr (.inl lt) =>
      compileStmt t (fun x => emb (.inr (.inl x))) exit lt
  | .ifHead _ _ _ f, emb, exit, .inr (.inr lf) =>
      compileStmt f (fun x => emb (.inr (.inr x))) exit lf
  | .whileNonEmpty k body, emb, exit, .inl () =>
      .peek k (fun _ o => o)
        (.branch Option.isSome
          (.goto (fun _ => emb (.inr (entry body))))
          (.goto (fun _ => exit)))
  | .whileNonEmpty _ body, emb, _exit, .inr lb =>
      compileStmt body (fun x => emb (.inr x)) (emb (.inl ())) lb
  | .whileHeadNe k a body, emb, exit, .inl () =>
      .peek k (fun _ o => o)
        (.branch (fun o => o.isSome && (o != some a))
          (.goto (fun _ => emb (.inr (entry body))))
          (.goto (fun _ => exit)))
  | .whileHeadNe _ _ body, emb, _exit, .inr lb =>
      compileStmt body (fun x => emb (.inr x)) (emb (.inl ())) lb

private abbrev progToFinTM2 (P : Prog) : FinTM2 where
  K := FK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := .inp
  k₁ := .out
  Γ := fun _ => Alphabet
  Λ := Option (Loc P)
  main := some (entry P)
  ΛFin := inferInstance
  σ := PReg
  initialState := none
  σFin := inferInstance
  Γk₀Fin := instFintypeAlphabet
  m
    | some l => compileStmt P some none l
    | none => .load (fun _ => none) .halt

private def stepMove1 (src dst : FK) (S : FK → List Alphabet) : FK → List Alphabet :=
  match S src with
  | [] => S
  | a :: xs =>
      let S1 := Function.update S src xs
      Function.update S1 dst (a :: S1 dst)

private def stepDup1 (src d1 d2 : FK) (S : FK → List Alphabet) : FK → List Alphabet :=
  match S src with
  | [] => S
  | a :: xs =>
      let S1 := Function.update S src xs
      let S2 := Function.update S1 d1 (a :: S1 d1)
      Function.update S2 d2 (a :: S2 d2)

private inductive Eval : Prog → (FK → List Alphabet) → (FK → List Alphabet) → ℕ → Prop
  | noop {S} : Eval .noop S S 1
  | push {k a S} : Eval (.push k a) S (Function.update S k (a :: S k)) 1
  | pop {k S} : Eval (.pop k) S (Function.update S k (S k).tail) 1
  | move1 {src dst S} : Eval (.move1 src dst) S (stepMove1 src dst S) 1
  | dup1 {src d1 d2 S} : Eval (.dup1 src d1 d2) S (stepDup1 src d1 d2 S) 1
  | seq {p q S₁ S₂ S₃ t₁ t₂} :
      Eval p S₁ S₂ t₁ → Eval q S₂ S₃ t₂ → Eval (Prog.seq (p) (q)) S₁ S₃ (t₁ + t₂)
  | ifEmpty_true {k t f S S' n} (h : S k = []) :
      Eval t S S' n → Eval (.ifEmpty k t f) S S' (n + 1)
  | ifEmpty_false {k t f S S' n} (h : S k ≠ []) :
      Eval f S S' n → Eval (.ifEmpty k t f) S S' (n + 1)
  | ifHead_true {k a t f S S' n} (h : (S k).head? = some a) :
      Eval t S S' n → Eval (.ifHead k a t f) S S' (n + 1)
  | ifHead_false {k a t f S S' n} (h : (S k).head? ≠ some a) :
      Eval f S S' n → Eval (.ifHead k a t f) S S' (n + 1)
  | whileNonEmpty_nil {k body S} (h : S k = []) :
      Eval (.whileNonEmpty k body) S S 1
  | whileNonEmpty_cons {k body S S₁ S₂ t₁ t₂} (h : S k ≠ []) :
      Eval body S S₁ t₁ → Eval (.whileNonEmpty k body) S₁ S₂ t₂ →
      Eval (.whileNonEmpty k body) S S₂ (1 + t₁ + t₂)
  | whileHeadNe_stop {k a body S} (h : S k = [] ∨ (S k).head? = some a) :
      Eval (.whileHeadNe k a body) S S 1
  | whileHeadNe_cons {k a body S S₁ S₂ t₁ t₂} (hne : S k ≠ []) (hhead : (S k).head? ≠ some a) :
      Eval body S S₁ t₁ → Eval (.whileHeadNe k a body) S₁ S₂ t₂ →
      Eval (.whileHeadNe k a body) S S₂ (1 + t₁ + t₂)

private lemma iterate_trans {α : Type*} {f : α → Option α} {a b c : α} {m n : ℕ}
    (h1 : (flip bind f)^[m] (some a) = some b)
    (h2 : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[m + n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, h1, h2]

private lemma compile_sound {P : Prog} :
    ∀ {p : Prog} {S S' : FK → List Alphabet} {t : ℕ},
      Eval p S S' t →
      ∀ (emb : Loc p → Option (Loc P)) (exit : Option (Loc P))
        (hmatch : ∀ l, (progToFinTM2 P).m (emb l) = compileStmt p emb exit l)
        (v : PReg),
        ∃ v' : PReg,
          (flip bind (progToFinTM2 P).step)^[t] (some ⟨some (emb (entry p)), v, S⟩) =
            some ⟨some exit, v', S'⟩ := by
  intro p S S' t he
  induction he with
  | @noop S =>
    intro emb exit hmatch v
    refine ⟨v, ?_⟩
    change some (TM2.stepAux ((progToFinTM2 P).m (emb ())) v S) = _
    rw [hmatch ()]; rfl
  | @push k a S =>
    intro emb exit hmatch v
    refine ⟨v, ?_⟩
    change some (TM2.stepAux ((progToFinTM2 P).m (emb ())) v S) = _
    rw [hmatch ()]; rfl
  | @pop k S =>
    intro emb exit hmatch v
    refine ⟨v, ?_⟩
    change some (TM2.stepAux ((progToFinTM2 P).m (emb ())) v S) = _
    rw [hmatch ()]; rfl
  | @move1 src dst S =>
    intro emb exit hmatch v
    refine ⟨(S src).head?, ?_⟩
    change some (TM2.stepAux ((progToFinTM2 P).m (emb ())) v S) = _
    rw [hmatch ()]
    cases hs : S src with
    | nil =>
      dsimp only [compileStmt, TM2.stepAux, stepMove1]
      rw [hs]; dsimp
      congr 1; congr 1
      funext k; by_cases hk : k = src <;> simp [hk, hs]
    | cons a xs =>
      dsimp only [compileStmt, TM2.stepAux, stepMove1]
      rw [hs]; rfl
  | @dup1 src d1 d2 S =>
    intro emb exit hmatch v
    refine ⟨(S src).head?, ?_⟩
    change some (TM2.stepAux ((progToFinTM2 P).m (emb ())) v S) = _
    rw [hmatch ()]
    cases hs : S src with
    | nil =>
      dsimp only [compileStmt, TM2.stepAux, stepDup1]
      rw [hs]; dsimp
      congr 1; congr 1
      funext k; by_cases hk : k = src <;> simp [hk, hs]
    | cons a xs =>
      dsimp only [compileStmt, TM2.stepAux, stepDup1]
      rw [hs]; rfl
  | @seq p q S₁ S₂ S₃ t₁ t₂ _ _ ih1 ih2 =>
    intro emb exit hmatch v
    obtain ⟨v₁, h1⟩ := ih1 (fun x => emb (.inl x)) (emb (.inr (entry q)))
      (fun l => hmatch (.inl l)) v
    obtain ⟨v₂, h2⟩ := ih2 (fun x => emb (.inr x)) exit
      (fun l => hmatch (.inr l)) v₁
    exact ⟨v₂, iterate_trans h1 h2⟩
  | @ifEmpty_true k t f S S' n hk _ ih =>
    intro emb exit hmatch v
    have hstep : (progToFinTM2 P).step ⟨some (emb (.inl ())), v, S⟩ =
        some ⟨some (emb (.inr (.inl (entry t)))), none, S⟩ := by
      change some (TM2.stepAux ((progToFinTM2 P).m (emb (.inl ()))) v S) = _
      rw [hmatch (.inl ())]
      dsimp only [compileStmt, TM2.stepAux]; rw [hk]; rfl
    obtain ⟨v', hrest⟩ := ih (fun x => emb (.inr (.inl x))) exit
      (fun l => hmatch (.inr (.inl l))) none
    refine ⟨v', ?_⟩
    rw [Nat.add_comm]
    exact iterate_trans (m := 1) hstep hrest
  | @ifEmpty_false k t f S S' n hk _ ih =>
    intro emb exit hmatch v
    cases hsk : S k with
    | nil => exact (hk hsk).elim
    | cons a xs =>
      have hstep : (progToFinTM2 P).step ⟨some (emb (.inl ())), v, S⟩ =
          some ⟨some (emb (.inr (.inr (entry f)))), some a, S⟩ := by
        change some (TM2.stepAux ((progToFinTM2 P).m (emb (.inl ()))) v S) = _
        rw [hmatch (.inl ())]
        dsimp only [compileStmt, TM2.stepAux]; rw [hsk]; rfl
      obtain ⟨v', hrest⟩ := ih (fun x => emb (.inr (.inr x))) exit
        (fun l => hmatch (.inr (.inr l))) (some a)
      refine ⟨v', ?_⟩
      rw [Nat.add_comm]
      exact iterate_trans (m := 1) hstep hrest
  | @ifHead_true k a t f S S' n hk _ ih =>
    intro emb exit hmatch v
    have hstep : (progToFinTM2 P).step ⟨some (emb (.inl ())), v, S⟩ =
        some ⟨some (emb (.inr (.inl (entry t)))), some a, S⟩ := by
      change some (TM2.stepAux ((progToFinTM2 P).m (emb (.inl ()))) v S) = _
      rw [hmatch (.inl ())]
      dsimp only [compileStmt, TM2.stepAux]; rw [hk]; simp; rfl
    obtain ⟨v', hrest⟩ := ih (fun x => emb (.inr (.inl x))) exit
      (fun l => hmatch (.inr (.inl l))) (some a)
    refine ⟨v', ?_⟩
    rw [Nat.add_comm]
    exact iterate_trans (m := 1) hstep hrest
  | @ifHead_false k a t f S S' n hk _ ih =>
    intro emb exit hmatch v
    have hne : ((S k).head? == some a) = false := by
      simp [beq_eq_false_iff_ne, hk]
    have hstep : (progToFinTM2 P).step ⟨some (emb (.inl ())), v, S⟩ =
        some ⟨some (emb (.inr (.inr (entry f)))), (S k).head?, S⟩ := by
      change some (TM2.stepAux ((progToFinTM2 P).m (emb (.inl ()))) v S) = _
      rw [hmatch (.inl ())]
      dsimp only [compileStmt, TM2.stepAux]; rw [hne]; rfl
    obtain ⟨v', hrest⟩ := ih (fun x => emb (.inr (.inr x))) exit
      (fun l => hmatch (.inr (.inr l))) (S k).head?
    refine ⟨v', ?_⟩
    rw [Nat.add_comm]
    exact iterate_trans (m := 1) hstep hrest
  | @whileNonEmpty_nil k body S hk =>
    intro emb exit hmatch v
    refine ⟨none, ?_⟩
    change some (TM2.stepAux ((progToFinTM2 P).m (emb (.inl ()))) v S) = _
    rw [hmatch (.inl ())]
    dsimp only [compileStmt, TM2.stepAux]; rw [hk]; rfl
  | @whileNonEmpty_cons k body S S₁ S₂ t₁ t₂ hk _ _ ih1 ih2 =>
    intro emb exit hmatch v
    cases hsk : S k with
    | nil => exact (hk hsk).elim
    | cons a xs =>
      have hstep : (progToFinTM2 P).step ⟨some (emb (.inl ())), v, S⟩ =
          some ⟨some (emb (.inr (entry body))), some a, S⟩ := by
        change some (TM2.stepAux ((progToFinTM2 P).m (emb (.inl ()))) v S) = _
        rw [hmatch (.inl ())]
        dsimp only [compileStmt, TM2.stepAux]; rw [hsk]; rfl
      obtain ⟨v₁, h1⟩ := ih1 (fun x => emb (.inr x)) (emb (.inl ()))
        (fun l => hmatch (.inr l)) (some a)
      obtain ⟨v₂, h2⟩ := ih2 emb exit hmatch v₁
      exact ⟨v₂, iterate_trans (iterate_trans (m := 1) hstep h1) h2⟩
  | @whileHeadNe_stop k a body S hk =>
    intro emb exit hmatch v
    have hcond : ((S k).head?.isSome && ((S k).head? != some a)) = false := by
      rcases hk with h1 | h2
      · simp [h1]
      · simp [h2]
    refine ⟨(S k).head?, ?_⟩
    change some (TM2.stepAux ((progToFinTM2 P).m (emb (.inl ()))) v S) = _
    rw [hmatch (.inl ())]
    dsimp only [compileStmt, TM2.stepAux]; rw [hcond]; rfl
  | @whileHeadNe_cons k a body S S₁ S₂ t₁ t₂ hne hhead _ _ ih1 ih2 =>
    intro emb exit hmatch v
    cases hsk : S k with
    | nil => exact (hne hsk).elim
    | cons b xs =>
      have hba : b ≠ a := fun h => hhead (by rw [hsk, h]; rfl)
      have hne_opt : ((some b : Option Alphabet) != some a) = true := by simp [hba]
      have hstep : (progToFinTM2 P).step ⟨some (emb (.inl ())), v, S⟩ =
          some ⟨some (emb (.inr (entry body))), some b, S⟩ := by
        change some (TM2.stepAux ((progToFinTM2 P).m (emb (.inl ()))) v S) = _
        rw [hmatch (.inl ())]
        dsimp only [compileStmt, TM2.stepAux]; rw [hsk]; dsimp [hne_opt]; rw [hne_opt]; rfl
      obtain ⟨v₁, h1⟩ := ih1 (fun x => emb (.inr x)) (emb (.inl ()))
        (fun l => hmatch (.inr l)) (some b)
      obtain ⟨v₂, h2⟩ := ih2 emb exit hmatch v₁
      exact ⟨v₂, iterate_trans (iterate_trans (m := 1) hstep h1) h2⟩

private lemma progToFinTM2_evals {P : Prog} {inp out : List Alphabet} {t : ℕ}
    (he : Eval P (fun k => if k = .inp then inp else [])
      (fun k => if k = .out then out else []) t) :
    (flip bind (progToFinTM2 P).step)^[t + 1] (some (initList (progToFinTM2 P) inp)) =
      some (haltList (progToFinTM2 P) out) := by
  have hinit : initList (progToFinTM2 P) inp =
      ⟨some (some (entry P)), none, fun k => if k = .inp then inp else []⟩ := by
    simp only [initList, progToFinTM2]
    congr 1
  rw [hinit]
  obtain ⟨v', hrun⟩ := compile_sound (P := P) he some none (fun _ => rfl) none
  have hhalt : (progToFinTM2 P).step ⟨some none, v', fun k => if k = .out then out else []⟩ =
      some (haltList (progToFinTM2 P) out) := by
    change some (TM2.stepAux (.load (fun _ => none) .halt) v' _) = _
    simp only [TM2.stepAux, haltList, progToFinTM2]
    congr 1
  exact iterate_trans hrun (m := t) (n := 1) hhalt

/-! ### Part 3B: `Stks` Record and `EvalLe` Combinators -/

private structure Stks where
  inp : List Alphabet := []
  out : List Alphabet := []
  nU : List Alphabet := []
  adj : List Alphabet := []
  dem : List Alphabet := []
  done : List Alphabet := []
  par : List Alphabet := []
  curPar : List Alphabet := []
  ord : List Alphabet := []
  res : List Alphabet := []
  resCnt : List Alphabet := []
  vCur : List Alphabet := []
  ps : List Alphabet := []
  pt : List Alphabet := []
  u1 : List Alphabet := []
  u2 : List Alphabet := []
  c1 : List Alphabet := []
  c2 : List Alphabet := []
  t1 : List Alphabet := []
  t2 : List Alphabet := []
  t3 : List Alphabet := []
  flg : List Alphabet := []

@[simp] private def Stks.toFun (S : Stks) : FK → List Alphabet
  | .inp => S.inp | .out => S.out | .nU => S.nU | .adj => S.adj | .dem => S.dem
  | .done => S.done | .par => S.par | .curPar => S.curPar | .ord => S.ord
  | .res => S.res | .resCnt => S.resCnt | .vCur => S.vCur | .ps => S.ps | .pt => S.pt
  | .u1 => S.u1 | .u2 => S.u2 | .c1 => S.c1 | .c2 => S.c2
  | .t1 => S.t1 | .t2 => S.t2 | .t3 => S.t3 | .flg => S.flg

@[simp] private def Stks.set (S : Stks) : FK → List Alphabet → Stks
  | .inp, l => { S with inp := l } | .out, l => { S with out := l }
  | .nU, l => { S with nU := l } | .adj, l => { S with adj := l }
  | .dem, l => { S with dem := l } | .done, l => { S with done := l }
  | .par, l => { S with par := l } | .curPar, l => { S with curPar := l }
  | .ord, l => { S with ord := l } | .res, l => { S with res := l }
  | .resCnt, l => { S with resCnt := l } | .vCur, l => { S with vCur := l }
  | .ps, l => { S with ps := l } | .pt, l => { S with pt := l }
  | .u1, l => { S with u1 := l } | .u2, l => { S with u2 := l }
  | .c1, l => { S with c1 := l } | .c2, l => { S with c2 := l }
  | .t1, l => { S with t1 := l } | .t2, l => { S with t2 := l }
  | .t3, l => { S with t3 := l } | .flg, l => { S with flg := l }

@[simp] private lemma update_stks (S : Stks) (k : FK) (xs : List Alphabet) :
    Function.update S.toFun k xs = (S.set k xs).toFun := by
  funext k'; cases k <;> cases k' <;> rfl

@[simp] private lemma Stks.toFun_eq_iff (A B : Stks) : A.toFun = B.toFun ↔ A = B := by
  constructor
  · intro h
    cases A; cases B
    have h' := fun k => congrFun h k
    exact congrArg (fun x => x) (by
      simp only [Stks.mk.injEq]
      exact ⟨h' .inp, h' .out, h' .nU, h' .adj, h' .dem, h' .done, h' .par, h' .curPar,
        h' .ord, h' .res, h' .resCnt, h' .vCur, h' .ps, h' .pt, h' .u1, h' .u2,
        h' .c1, h' .c2, h' .t1, h' .t2, h' .t3, h' .flg⟩)
  · exact congrArg Stks.toFun

private def EvalLe (p : Prog) (S S' : FK → List Alphabet) (b : ℕ) : Prop :=
  ∃ t ≤ b, Eval p S S' t

private lemma EvalLe.mono {p S S' b₁ b₂} (h : EvalLe p S S' b₁) (hle : b₁ ≤ b₂) :
    EvalLe p S S' b₂ :=
  let ⟨t, ht, he⟩ := h; ⟨t, le_trans ht hle, he⟩

private lemma EvalLe.seq {p q S₁ S₂ S₃ b₁ b₂}
    (h1 : EvalLe p S₁ S₂ b₁) (h2 : EvalLe q S₂ S₃ b₂) :
    EvalLe (Prog.seq (p) (q)) S₁ S₃ (b₁ + b₂) :=
  let ⟨t₁, ht₁, he₁⟩ := h1; let ⟨t₂, ht₂, he₂⟩ := h2
  ⟨t₁ + t₂, Nat.add_le_add ht₁ ht₂, Eval.seq he₁ he₂⟩

private def pDrain (s : FK) : Prog := .whileNonEmpty s (.pop s)
private def pMove (src dst : FK) : Prog := .whileNonEmpty src (.move1 src dst)
private def pDup (src d1 d2 : FK) : Prog := .whileNonEmpty src (.dup1 src d1 d2)
private def pCopy (src dst tmp : FK) : Prog := Prog.seq (pMove src tmp) (pDup tmp src dst)
private def pSkipUntil (d : Alphabet) (src : FK) : Prog :=
  Prog.seq (.whileHeadNe src d (.pop src)) (.pop src)
private def pMoveUntil (d : Alphabet) (src dst : FK) : Prog :=
  Prog.seq (.whileHeadNe src d (.move1 src dst)) (.pop src)
private def pMoveUntilKeep (d : Alphabet) (src dst : FK) : Prog :=
  Prog.seq (.whileHeadNe src d (.move1 src dst)) (.move1 src dst)
private def pCopyUntil (d : Alphabet) (src dst bak : FK) : Prog :=
  Prog.seq (.whileHeadNe src d (.dup1 src dst bak)) (.move1 src bak)
private def pPopN (cnt cntBak src dst : FK) : Prog :=
  .whileNonEmpty cnt (Prog.seq (.move1 cnt cntBak) (.move1 src dst))
private def pSkipKCommas (cnt cntBak src dst : FK) : Prog :=
  .whileNonEmpty cnt (Prog.seq (.move1 cnt cntBak) (pMoveUntilKeep .comma src dst))

/-- `b2u`: converts LSB-first `natBits n` on `bin` to unary `replicate n .blank` on `un` (appended),
using empty `tmp`. Drains `bin`. -/
private def pB2U (bin tmp un : FK) : Prog :=
  .whileNonEmpty bin (Prog.seq (.whileHeadNe bin (.bit true) (Prog.seq (.pop bin) (.push tmp (.bit true)))) (Prog.seq (.pop bin) (Prog.seq (.push un .blank) (Prog.seq (.ifEmpty bin .noop (.push tmp (.bit false))) (pMove tmp bin)))))

/-- `u2b`: adds unary length of `un` into LSB-first `natBits` on `bin`, using empty `tmp`.
Drains `un`. -/
private def pU2B (un bin tmp : FK) : Prog :=
  .whileNonEmpty un (Prog.seq (.pop un) (Prog.seq (.whileHeadNe bin (.bit false) (Prog.seq (.pop bin) (.push tmp (.bit false)))) (Prog.seq (.ifEmpty bin (.push bin (.bit true)) (Prog.seq (.pop bin) (.push bin (.bit true)))) (pMove tmp bin))))

/-- `eqUnary`: compares two unary stacks `u1` and `u2` (each consisting of `.blank`s) using empty
`b1`, `b2`, `flg`. Restores `u1` and `u2`, and sets `flg` to `[.bit true]` iff `u1.length = u2.length`,
else `[]`. -/
private def pEqUnary (u1 u2 b1 b2 flg : FK) : Prog :=
  Prog.seq (.push flg (.bit true)) (
  Prog.seq (.whileNonEmpty flg (Prog.seq (.pop flg) (.ifEmpty u1 .noop (
      .ifEmpty u2 .noop (Prog.seq (.move1 u1 b1) (Prog.seq (.move1 u2 b2) (.push flg (.bit true))))
    )))) (
  Prog.seq (.ifEmpty u1 (.ifEmpty u2 (.push flg (.bit true)) .noop) .noop) (
  Prog.seq (pMove b1 u1) (pMove b2 u2))))

/-! ### Part 3C: Binary Encoding Helpers (`natBits`, `predBits`, `succBits`) -/

private def natBits (n : ℕ) : List Alphabet :=
  (Computability.encodeNat n).map Computability.Γ'.bit

private lemma encodeNat_eq_natBits (n : ℕ) : encodeNat n = natBits n ++ [.comma] := rfl

private lemma natBits_no_comma (n : ℕ) : .comma ∉ natBits n := by simp [natBits]

private lemma encodeNat_bits_zero : Computability.encodeNat 0 = [] := rfl

private lemma encodeNat_bits_ne_nil {n : ℕ} (hn : 0 < n) : Computability.encodeNat n ≠ [] := by
  intro h
  have : n = 0 := Computability.encodingNatBool.encode_injective h
  omega

private lemma encodeNat_bits_bit0 {n : ℕ} (hn : 0 < n) :
    Computability.encodeNat (2 * n) = false :: Computability.encodeNat n := by
  have hcast : ((2 * n : ℕ) : Num) = Num.bit0 (n : Num) := by
    rw [Nat.two_mul, Nat.cast_add, Num.bit0_of_bit0]
  change Computability.encodeNum ((2 * n : ℕ) : Num) = false :: Computability.encodeNum (n : Num)
  rw [hcast]
  cases h : (n : Num) with
  | zero =>
    exfalso
    have : Computability.encodeNat n = [] := by change Computability.encodeNum (n : Num) = []; rw [h]; rfl
    exact encodeNat_bits_ne_nil hn this
  | pos _ => rfl

private lemma encodeNat_bits_bit1 (n : ℕ) :
    Computability.encodeNat (2 * n + 1) = true :: Computability.encodeNat n := by
  have hcast : ((2 * n + 1 : ℕ) : Num) = Num.bit1 (n : Num) := by
    rw [Nat.cast_add, Nat.two_mul, Nat.cast_add, Num.bit0_of_bit0, Nat.cast_one]
    cases (n : Num) <;> rfl
  change Computability.encodeNum ((2 * n + 1 : ℕ) : Num) = true :: Computability.encodeNum (n : Num)
  rw [hcast]
  cases (n : Num) <;> rfl

private lemma natBits_succ_split (n : ℕ) :
    ∃ (k : ℕ) (rest : List Bool),
      natBits (n + 1) = List.replicate k (.bit false) ++ .bit true :: rest.map .bit ∧
      natBits n = List.replicate k (.bit true) ++
        (match rest with | [] => [] | _ :: _ => .bit false :: rest.map .bit) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · subst hm
      cases m with
      | zero => exact ⟨0, [], rfl, rfl⟩
      | succ m' =>
        have h1 : m' + 1 + (m' + 1) + 1 = 2 * (m' + 1) + 1 := by omega
        have h2 : m' + 1 + (m' + 1) = 2 * (m' + 1) := by omega
        rw [h1, h2]
        refine ⟨0, Computability.encodeNat (m' + 1), ?_, ?_⟩
        · simp [natBits, encodeNat_bits_bit1]
        · cases hne : Computability.encodeNat (m' + 1) with
          | nil => exact (encodeNat_bits_ne_nil (by omega) hne).elim
          | cons b bs => simp [natBits, encodeNat_bits_bit0 (by omega : 0 < m' + 1), hne]
    · subst hm
      have h1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h1]
      obtain ⟨k, rest, hrec1, hrec2⟩ := ih m (by omega)
      refine ⟨k + 1, rest, ?_, ?_⟩
      · simp only [natBits, encodeNat_bits_bit0 (by omega : 0 < m + 1), List.map_cons,
          List.replicate_succ, List.cons_append]
        exact congrArg (.bit false :: ·) hrec1
      · simp only [natBits, encodeNat_bits_bit1, List.map_cons,
          List.replicate_succ, List.cons_append]
        exact congrArg (.bit true :: ·) hrec2

private lemma natBits_add_one_split (n : ℕ) :
    ∃ (k : ℕ) (rest : List Bool),
      natBits n = List.replicate k (.bit true) ++
        (match rest with | [] => [] | _ :: _ => .bit false :: rest.map .bit) ∧
      natBits (n + 1) = List.replicate k (.bit false) ++ .bit true :: rest.map .bit := by
  obtain ⟨k, rest, h1, h2⟩ := natBits_succ_split n
  exact ⟨k, rest, h2, h1⟩

private lemma natBits_length_le_succ (n : ℕ) : (natBits n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natBits, encodeNat_bits_zero]
    | succ m =>
      rcases Nat.even_or_odd (m + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hkpos : 0 < k := by omega
        have heq : m + 1 = 2 * k := by omega
        rw [heq]
        simp only [natBits, encodeNat_bits_bit0 hkpos, List.map_cons, List.length_cons]
        have := ih k (by omega)
        simp only [natBits] at this
        omega
      · have heq : m + 1 = 2 * k + 1 := by omega
        rw [heq]
        simp only [natBits, encodeNat_bits_bit1, List.map_cons, List.length_cons]
        have := ih k (by omega)
        simp only [natBits] at this
        omega

/-! ### Part 3D: Primitive `EvalLe` Lemmas -/

private lemma eval_noop (S : FK → List Alphabet) : EvalLe .noop S S 1 :=
  ⟨1, le_rfl, Eval.noop⟩

private lemma eval_push (k : FK) (a : Alphabet) (S : FK → List Alphabet) :
    EvalLe (.push k a) S (Function.update S k (a :: S k)) 1 :=
  ⟨1, le_rfl, Eval.push⟩

private lemma eval_pop (k : FK) (S : FK → List Alphabet) :
    EvalLe (.pop k) S (Function.update S k (S k).tail) 1 :=
  ⟨1, le_rfl, Eval.pop⟩

private lemma eval_move1_cons {src dst : FK} (hne : src ≠ dst) {a : Alphabet} {xs : List Alphabet}
    {S : FK → List Alphabet} (hs : S src = a :: xs) :
    EvalLe (.move1 src dst) S (Function.update (Function.update S src xs) dst (a :: S dst)) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  have heq : stepMove1 src dst S = Function.update (Function.update S src xs) dst (a :: S dst) := by
    simp only [stepMove1, hs, Function.update_of_ne hne.symm]
  rw [← heq]
  exact Eval.move1

private lemma eval_dup1_cons {src d1 d2 : FK} (h1 : src ≠ d1) (h2 : src ≠ d2) (h3 : d1 ≠ d2)
    {a : Alphabet} {xs : List Alphabet} {S : FK → List Alphabet} (hs : S src = a :: xs) :
    EvalLe (.dup1 src d1 d2) S
      (Function.update (Function.update (Function.update S src xs) d1 (a :: S d1)) d2 (a :: S d2)) 1 := by
  refine ⟨1, le_rfl, ?_⟩
  have heq : stepDup1 src d1 d2 S =
      Function.update (Function.update (Function.update S src xs) d1 (a :: S d1)) d2 (a :: S d2) := by
    simp only [stepDup1, hs, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm,
      Function.update_of_ne h3.symm]
  rw [← heq]
  exact Eval.dup1

private lemma eval_ifEmpty_true {k : FK} {t f : Prog} {S S' : FK → List Alphabet} {b : ℕ}
    (hk : S k = []) (ht : EvalLe t S S' b) : EvalLe (.ifEmpty k t f) S S' (b + 1) :=
  let ⟨n, hn, he⟩ := ht; ⟨n + 1, Nat.add_le_add_right hn 1, Eval.ifEmpty_true hk he⟩

private lemma eval_ifEmpty_false {k : FK} {t f : Prog} {S S' : FK → List Alphabet} {b : ℕ}
    (hk : S k ≠ []) (hf : EvalLe f S S' b) : EvalLe (.ifEmpty k t f) S S' (b + 1) :=
  let ⟨n, hn, he⟩ := hf; ⟨n + 1, Nat.add_le_add_right hn 1, Eval.ifEmpty_false hk he⟩

private lemma eval_ifHead_true {k : FK} {a : Alphabet} {t f : Prog} {S S' : FK → List Alphabet} {b : ℕ}
    (hk : (S k).head? = some a) (ht : EvalLe t S S' b) : EvalLe (.ifHead k a t f) S S' (b + 1) :=
  let ⟨n, hn, he⟩ := ht; ⟨n + 1, Nat.add_le_add_right hn 1, Eval.ifHead_true hk he⟩

private lemma eval_ifHead_false {k : FK} {a : Alphabet} {t f : Prog} {S S' : FK → List Alphabet} {b : ℕ}
    (hk : (S k).head? ≠ some a) (hf : EvalLe f S S' b) : EvalLe (.ifHead k a t f) S S' (b + 1) :=
  let ⟨n, hn, he⟩ := hf; ⟨n + 1, Nat.add_le_add_right hn 1, Eval.ifHead_false hk he⟩

private lemma eval_whileNonEmpty_nil {k : FK} {body : Prog} {S : FK → List Alphabet}
    (hk : S k = []) : EvalLe (.whileNonEmpty k body) S S 1 :=
  ⟨1, le_rfl, Eval.whileNonEmpty_nil hk⟩

private lemma eval_whileNonEmpty_cons {k : FK} {body : Prog} {S S₁ S₂ : FK → List Alphabet} {b₁ b₂ : ℕ}
    (hk : S k ≠ []) (h1 : EvalLe body S S₁ b₁) (h2 : EvalLe (.whileNonEmpty k body) S₁ S₂ b₂) :
    EvalLe (.whileNonEmpty k body) S S₂ (1 + b₁ + b₂) :=
  let ⟨t₁, ht₁, he₁⟩ := h1; let ⟨t₂, ht₂, he₂⟩ := h2
  ⟨1 + t₁ + t₂, by omega, Eval.whileNonEmpty_cons hk he₁ he₂⟩

private lemma eval_whileHeadNe_stop {k : FK} {a : Alphabet} {body : Prog} {S : FK → List Alphabet}
    (hk : S k = [] ∨ (S k).head? = some a) : EvalLe (.whileHeadNe k a body) S S 1 :=
  ⟨1, le_rfl, Eval.whileHeadNe_stop hk⟩

private lemma eval_whileHeadNe_cons {k : FK} {a : Alphabet} {body : Prog}
    {S S₁ S₂ : FK → List Alphabet} {b₁ b₂ : ℕ}
    (hne : S k ≠ []) (hhead : (S k).head? ≠ some a)
    (h1 : EvalLe body S S₁ b₁) (h2 : EvalLe (.whileHeadNe k a body) S₁ S₂ b₂) :
    EvalLe (.whileHeadNe k a body) S S₂ (1 + b₁ + b₂) :=
  let ⟨t₁, ht₁, he₁⟩ := h1; let ⟨t₂, ht₂, he₂⟩ := h2
  ⟨1 + t₁ + t₂, by omega, Eval.whileHeadNe_cons hne hhead he₁ he₂⟩

private lemma eval_drain (s : FK) (S : FK → List Alphabet) :
    EvalLe (pDrain s) S (Function.update S s []) (2 * (S s).length + 1) := by
  generalize hxs : S s = xs
  induction xs generalizing S with
  | nil =>
    have hupd : Function.update S s [] = S := Function.update_eq_self_iff.mpr hxs.symm
    rw [hupd]; exact eval_whileNonEmpty_nil hxs
  | cons a rest ih =>
    have h1 : EvalLe (.pop s) S (Function.update S s rest) 1 := by
      simpa [hxs] using eval_pop s S
    have h2 := ih (Function.update S s rest) (Function.update_self s rest S)
    rw [Function.update_idem] at h2
    exact (eval_whileNonEmpty_cons (by rw [hxs]; exact List.cons_ne_nil _ _) h1 h2).mono (by simp; omega)

private lemma eval_move (src dst : FK) (hne : src ≠ dst) (S : FK → List Alphabet) :
    EvalLe (pMove src dst) S
      (Function.update (Function.update S src []) dst ((S src).reverse ++ S dst))
      (2 * (S src).length + 1) := by
  generalize hxs : S src = xs
  induction xs generalizing S with
  | nil =>
    have hupd : Function.update (Function.update S src []) dst ([] ++ S dst) = S := by
      funext k
      by_cases kd : k = dst
      · subst kd; simp
      · by_cases ks : k = src
        · subst ks; simp [kd, hxs]
        · simp [kd, ks]
    rw [List.reverse_nil, hupd]; exact eval_whileNonEmpty_nil hxs
  | cons a rest ih =>
    let S1 := Function.update (Function.update S src rest) dst (a :: S dst)
    have h1 : EvalLe (.move1 src dst) S S1 1 := eval_move1_cons hne hxs
    have h2 := ih S1 (by simp [S1, hne])
    have hstk : Function.update (Function.update S1 src []) dst (rest.reverse ++ S1 dst) =
        Function.update (Function.update S src []) dst ((a :: rest).reverse ++ S dst) := by
      funext k
      by_cases kd : k = dst
      · subst kd; simp [S1, List.reverse_cons, List.append_assoc]
      · by_cases ks : k = src
        · subst ks; simp [S1, kd]
        · simp [S1, kd, ks]
    rw [hstk] at h2
    exact (eval_whileNonEmpty_cons (by rw [hxs]; exact List.cons_ne_nil _ _) h1 h2).mono (by simp; omega)

private lemma eval_dup (src d1 d2 : FK) (h1 : src ≠ d1) (h2 : src ≠ d2) (h3 : d1 ≠ d2)
    (S : FK → List Alphabet) :
    EvalLe (pDup src d1 d2) S
      (Function.update (Function.update (Function.update S src []) d1 ((S src).reverse ++ S d1))
        d2 ((S src).reverse ++ S d2))
      (2 * (S src).length + 1) := by
  generalize hxs : S src = xs
  induction xs generalizing S with
  | nil =>
    have hupd : Function.update (Function.update (Function.update S src []) d1 ([] ++ S d1))
        d2 ([] ++ S d2) = S := by
      funext k
      by_cases k2 : k = d2
      · subst k2; simp
      · by_cases k1 : k = d1
        · subst k1; simp [k2]
        · by_cases ks : k = src
          · subst ks; simp [k2, k1, hxs]
          · simp [k2, k1, ks]
    rw [List.reverse_nil, hupd]; exact eval_whileNonEmpty_nil hxs
  | cons a rest ih =>
    let S1 := Function.update (Function.update (Function.update S src rest) d1 (a :: S d1)) d2 (a :: S d2)
    have he1 : EvalLe (.dup1 src d1 d2) S S1 1 := eval_dup1_cons h1 h2 h3 hxs
    have he2 := ih S1 (by simp [S1, h1, h2])
    have hstk : Function.update (Function.update (Function.update S1 src []) d1 (rest.reverse ++ S1 d1))
          d2 (rest.reverse ++ S1 d2) =
        Function.update (Function.update (Function.update S src []) d1 ((a :: rest).reverse ++ S d1))
          d2 ((a :: rest).reverse ++ S d2) := by
      funext k
      by_cases k2 : k = d2
      · subst k2; simp [S1, List.reverse_cons, List.append_assoc]
      · by_cases k1 : k = d1
        · subst k1; simp [S1, k2, h3, List.reverse_cons, List.append_assoc]
        · by_cases ks : k = src
          · subst ks; simp [S1, k2, k1]
          · simp [S1, k2, k1, ks]
    rw [hstk] at he2
    exact (eval_whileNonEmpty_cons (by rw [hxs]; exact List.cons_ne_nil _ _) he1 he2).mono (by simp; omega)

private lemma eval_copy (src dst tmp : FK) (h1 : src ≠ dst) (h2 : src ≠ tmp) (h3 : dst ≠ tmp)
    (S : FK → List Alphabet) (htmp : S tmp = []) :
    EvalLe (pCopy src dst tmp) S
      (Function.update S dst (S src ++ S dst))
      (4 * (S src).length + 2) := by
  have hm := eval_move src tmp h2 S
  let S1 := Function.update (Function.update S src []) tmp ((S src).reverse ++ S tmp)
  have hd := eval_dup tmp src dst h2.symm h3.symm h1 S1
  have hstk : Function.update (Function.update (Function.update S1 tmp []) src ((S1 tmp).reverse ++ S1 src))
        dst ((S1 tmp).reverse ++ S1 dst) = Function.update S dst (S src ++ S dst) := by
    funext k
    by_cases kd : k = dst
    · subst kd; simp [S1, htmp, h1.symm, h3]
    · by_cases ks : k = src
      · subst ks; simp [S1, htmp, kd, h2]
      · by_cases kt : k = tmp
        · subst kt; simp [S1, htmp, kd, ks]
        · simp [S1, kd, ks, kt]
  rw [hstk] at hd
  have hlen : (S1 tmp).length = (S src).length := by simp [S1, htmp]
  rw [hlen] at hd
  exact (hm.seq hd).mono (by omega)

private lemma eval_skipUntil (d : Alphabet) (src : FK) (S : FK → List Alphabet)
    (pre suf : List Alphabet) (hpre : d ∉ pre) (hs : S src = pre ++ d :: suf) :
    EvalLe (pSkipUntil d src) S (Function.update S src suf) (2 * pre.length + 2) := by
  have hloop : ∀ (p : List Alphabet) (S0 : FK → List Alphabet), d ∉ p → S0 src = p ++ d :: suf →
      EvalLe (.whileHeadNe src d (.pop src)) S0 (Function.update S0 src (d :: suf)) (2 * p.length + 1) := by
    intro p
    induction p with
    | nil =>
      intro S0 _ hs0
      have hupd : Function.update S0 src (d :: suf) = S0 := Function.update_eq_self_iff.mpr hs0.symm
      rw [hupd]
      exact eval_whileHeadNe_stop (Or.inr (by simp [hs0]))
    | cons a rest ih =>
      intro S0 hp hs0
      have had : a ≠ d := fun h => hp (h ▸ List.mem_cons_self)
      have hrest : d ∉ rest := fun h => hp (List.mem_cons_of_mem a h)
      have h1 : EvalLe (.pop src) S0 (Function.update S0 src (rest ++ d :: suf)) 1 := by
        simpa [hs0] using eval_pop src S0
      have h2 := ih (Function.update S0 src (rest ++ d :: suf)) hrest (Function.update_self _ _ _)
      rw [Function.update_idem] at h2
      exact (eval_whileHeadNe_cons (by simp [hs0]) (by simp [hs0, had]) h1 h2).mono (by simp; omega)
  have h1 := hloop pre S hpre hs
  have h2 : EvalLe (.pop src) (Function.update S src (d :: suf)) (Function.update S src suf) 1 := by
    simpa [Function.update_idem] using eval_pop src (Function.update S src (d :: suf))
  exact (h1.seq h2).mono (by omega)

private lemma eval_moveUntil (d : Alphabet) (src dst : FK) (hne : src ≠ dst) (S : FK → List Alphabet)
    (pre suf : List Alphabet) (hpre : d ∉ pre) (hs : S src = pre ++ d :: suf) :
    EvalLe (pMoveUntil d src dst) S
      (Function.update (Function.update S src suf) dst (pre.reverse ++ S dst))
      (2 * pre.length + 2) := by
  have hloop : ∀ (p : List Alphabet) (S0 : FK → List Alphabet), d ∉ p → S0 src = p ++ d :: suf →
      EvalLe (.whileHeadNe src d (.move1 src dst)) S0
        (Function.update (Function.update S0 src (d :: suf)) dst (p.reverse ++ S0 dst))
        (2 * p.length + 1) := by
    intro p
    induction p with
    | nil =>
      intro S0 _ hs0
      have hupd : Function.update (Function.update S0 src (d :: suf)) dst ([] ++ S0 dst) = S0 := by
        funext k
        by_cases kd : k = dst
        · subst kd; simp
        · by_cases ks : k = src
          · subst ks; simp [kd, hs0]
          · simp [kd, ks]
      rw [List.reverse_nil, hupd]
      exact eval_whileHeadNe_stop (Or.inr (by simp [hs0]))
    | cons a rest ih =>
      intro S0 hp hs0
      have had : a ≠ d := fun h => hp (h ▸ List.mem_cons_self)
      have hrest : d ∉ rest := fun h => hp (List.mem_cons_of_mem a h)
      let S1 := Function.update (Function.update S0 src (rest ++ d :: suf)) dst (a :: S0 dst)
      have h1 : EvalLe (.move1 src dst) S0 S1 1 := eval_move1_cons hne hs0
      have h2 := ih S1 hrest (by simp [S1, hne])
      have hstk : Function.update (Function.update S1 src (d :: suf)) dst (rest.reverse ++ S1 dst) =
          Function.update (Function.update S0 src (d :: suf)) dst ((a :: rest).reverse ++ S0 dst) := by
        funext k
        by_cases kd : k = dst
        · subst kd; simp [S1, List.reverse_cons, List.append_assoc]
        · by_cases ks : k = src
          · subst ks; simp [S1, kd]
          · simp [S1, kd, ks]
      rw [hstk] at h2
      exact (eval_whileHeadNe_cons (by simp [hs0]) (by simp [hs0, had]) h1 h2).mono (by simp; omega)
  have h1 := hloop pre S hpre hs
  let S1 := Function.update (Function.update S src (d :: suf)) dst (pre.reverse ++ S dst)
  have h2 : EvalLe (.pop src) S1 (Function.update (Function.update S src suf) dst (pre.reverse ++ S dst)) 1 := by
    have hp := eval_pop src S1
    have hstk : Function.update S1 src (S1 src).tail =
        Function.update (Function.update S src suf) dst (pre.reverse ++ S dst) := by
      funext k
      by_cases kd : k = dst
      · subst kd; simp [S1, hne.symm]
      by_cases ks : k = src
      · subst ks; simp [S1, kd, hne]
      · simp [S1, kd, ks]
    rwa [hstk] at hp
  exact (h1.seq h2).mono (by omega)

private lemma eval_moveUntilKeep (d : Alphabet) (src dst : FK) (hne : src ≠ dst)
    (S : FK → List Alphabet) (pre suf : List Alphabet) (hpre : d ∉ pre)
    (hs : S src = pre ++ d :: suf) :
    EvalLe (pMoveUntilKeep d src dst) S
      (Function.update (Function.update S src suf) dst (d :: pre.reverse ++ S dst))
      (2 * pre.length + 2) := by
  have hloop : ∀ (p : List Alphabet) (S0 : FK → List Alphabet), d ∉ p → S0 src = p ++ d :: suf →
      EvalLe (.whileHeadNe src d (.move1 src dst)) S0
        (Function.update (Function.update S0 src (d :: suf)) dst (p.reverse ++ S0 dst))
        (2 * p.length + 1) := by
    intro p
    induction p with
    | nil =>
      intro S0 _ hs0
      have hupd : Function.update (Function.update S0 src (d :: suf)) dst ([] ++ S0 dst) = S0 := by
        funext k
        by_cases kd : k = dst
        · subst kd; simp
        · by_cases ks : k = src
          · subst ks; simp [kd, hs0]
          · simp [kd, ks]
      rw [List.reverse_nil, hupd]
      exact eval_whileHeadNe_stop (Or.inr (by simp [hs0]))
    | cons a rest ih =>
      intro S0 hp hs0
      have had : a ≠ d := fun h => hp (h ▸ List.mem_cons_self)
      have hrest : d ∉ rest := fun h => hp (List.mem_cons_of_mem a h)
      let S1 := Function.update (Function.update S0 src (rest ++ d :: suf)) dst (a :: S0 dst)
      have h1 : EvalLe (.move1 src dst) S0 S1 1 := eval_move1_cons hne hs0
      have h2 := ih S1 hrest (by simp [S1, hne])
      have hstk : Function.update (Function.update S1 src (d :: suf)) dst (rest.reverse ++ S1 dst) =
          Function.update (Function.update S0 src (d :: suf)) dst ((a :: rest).reverse ++ S0 dst) := by
        funext k
        by_cases kd : k = dst
        · subst kd; simp [S1, List.reverse_cons, List.append_assoc]
        · by_cases ks : k = src
          · subst ks; simp [S1, kd]
          · simp [S1, kd, ks]
      rw [hstk] at h2
      exact (eval_whileHeadNe_cons (by simp [hs0]) (by simp [hs0, had]) h1 h2).mono (by simp; omega)
  have h1 := hloop pre S hpre hs
  let S1 := Function.update (Function.update S src (d :: suf)) dst (pre.reverse ++ S dst)
  have h2 : EvalLe (.move1 src dst) S1
      (Function.update (Function.update S src suf) dst (d :: pre.reverse ++ S dst)) 1 := by
    have hm := eval_move1_cons hne (S := S1) (by simp [S1, hne] : S1 src = d :: suf)
    have hstk : Function.update (Function.update S1 src suf) dst (d :: S1 dst) =
        Function.update (Function.update S src suf) dst (d :: pre.reverse ++ S dst) := by
      funext k
      by_cases kd : k = dst
      · subst kd; simp [S1]
      · by_cases ks : k = src
        · subst ks; simp [S1, kd]
        · simp [S1, kd, ks]
    rwa [hstk] at hm
  exact (h1.seq h2).mono (by omega)

private lemma eval_copyUntil (d : Alphabet) (src dst bak : FK)
    (h12 : src ≠ dst) (h13 : src ≠ bak) (h23 : dst ≠ bak) (S : FK → List Alphabet)
    (pre suf : List Alphabet) (hpre : d ∉ pre) (hs : S src = pre ++ d :: suf) :
    EvalLe (pCopyUntil d src dst bak) S
      (Function.update (Function.update (Function.update S src suf) dst (pre.reverse ++ S dst))
        bak (d :: pre.reverse ++ S bak))
      (2 * pre.length + 2) := by
  have hloop : ∀ (p : List Alphabet) (S0 : FK → List Alphabet), d ∉ p → S0 src = p ++ d :: suf →
      EvalLe (.whileHeadNe src d (.dup1 src dst bak)) S0
        (Function.update (Function.update (Function.update S0 src (d :: suf))
          dst (p.reverse ++ S0 dst)) bak (p.reverse ++ S0 bak))
        (2 * p.length + 1) := by
    intro p
    induction p with
    | nil =>
      intro S0 _ hs0
      have hupd : Function.update (Function.update (Function.update S0 src (d :: suf))
          dst ([] ++ S0 dst)) bak ([] ++ S0 bak) = S0 := by
        funext k
        by_cases kb : k = bak
        · subst kb; simp
        · by_cases kd : k = dst
          · subst kd; simp [kb]
          · by_cases ks : k = src
            · subst ks; simp [kb, kd, hs0]
            · simp [kb, kd, ks]
      rw [List.reverse_nil, hupd]
      exact eval_whileHeadNe_stop (Or.inr (by simp [hs0]))
    | cons a rest ih =>
      intro S0 hp hs0
      have had : a ≠ d := fun h => hp (h ▸ List.mem_cons_self)
      have hrest : d ∉ rest := fun h => hp (List.mem_cons_of_mem a h)
      let S1 := Function.update (Function.update (Function.update S0 src (rest ++ d :: suf))
        dst (a :: S0 dst)) bak (a :: S0 bak)
      have h1 : EvalLe (.dup1 src dst bak) S0 S1 1 := eval_dup1_cons h12 h13 h23 hs0
      have h2 := ih S1 hrest (by simp [S1, h12, h13])
      have hstk : Function.update (Function.update (Function.update S1 src (d :: suf))
            dst (rest.reverse ++ S1 dst)) bak (rest.reverse ++ S1 bak) =
          Function.update (Function.update (Function.update S0 src (d :: suf))
            dst ((a :: rest).reverse ++ S0 dst)) bak ((a :: rest).reverse ++ S0 bak) := by
        funext k
        by_cases kb : k = bak
        · subst kb; simp [S1, List.reverse_cons, List.append_assoc]
        · by_cases kd : k = dst
          · subst kd; simp [S1, kb, h23, List.reverse_cons, List.append_assoc]
          · by_cases ks : k = src
            · subst ks; simp [S1, kb, kd]
            · simp [S1, kb, kd, ks]
      rw [hstk] at h2
      exact (eval_whileHeadNe_cons (by simp [hs0]) (by simp [hs0, had]) h1 h2).mono (by simp; omega)
  have h1 := hloop pre S hpre hs
  let S1 := Function.update (Function.update (Function.update S src (d :: suf))
    dst (pre.reverse ++ S dst)) bak (pre.reverse ++ S bak)
  have h2 : EvalLe (.move1 src bak) S1
      (Function.update (Function.update (Function.update S src suf) dst (pre.reverse ++ S dst))
        bak (d :: pre.reverse ++ S bak)) 1 := by
    have hm := eval_move1_cons h13 (S := S1) (by simp [S1, h12, h13] : S1 src = d :: suf)
    have hstk : Function.update (Function.update S1 src suf) bak (d :: S1 bak) =
        Function.update (Function.update (Function.update S src suf) dst (pre.reverse ++ S dst))
          bak (d :: pre.reverse ++ S bak) := by
      funext k
      by_cases kb : k = bak
      · subst kb; simp [S1]
      · by_cases kd : k = dst
        · subst kd; simp [S1, kb, h12.symm]
        · by_cases ks : k = src
          · subst ks; simp [S1, kb, kd]
          · simp [S1, kb, kd, ks]
    rwa [hstk] at hm
  exact (h1.seq h2).mono (by omega)

private lemma eval_popN (cnt cntBak src dst : FK)
    (h12 : cnt ≠ cntBak) (h13 : cnt ≠ src) (h14 : cnt ≠ dst)
    (h23 : cntBak ≠ src) (h24 : cntBak ≠ dst) (h34 : src ≠ dst)
    (S : FK → List Alphabet) (pre suf : List Alphabet)
    (hlen : (S cnt).length = pre.length) (hs : S src = pre ++ suf) :
    EvalLe (pPopN cnt cntBak src dst) S
      (Function.update (Function.update (Function.update (Function.update S cnt [])
        cntBak ((S cnt).reverse ++ S cntBak)) src suf) dst (pre.reverse ++ S dst))
      (3 * pre.length + 1) := by
  generalize hc : S cnt = cs at hlen ⊢
  induction cs generalizing S pre with
  | nil =>
    cases pre with
    | nil =>
      have hupd : Function.update (Function.update (Function.update (Function.update S cnt [])
          cntBak ([] ++ S cntBak)) src suf) dst ([] ++ S dst) = S := by
        funext k
        by_cases k4 : k = dst
        · subst k4; simp
        · by_cases k3 : k = src
          · subst k3; simp [k4, hs]
          · by_cases k2 : k = cntBak
            · subst k2; simp [k4, k3]
            · by_cases k1 : k = cnt
              · subst k1; simp [k4, k3, k2, hc]
              · simp [k4, k3, k2, k1]
      rw [List.reverse_nil, hupd]
      exact eval_whileNonEmpty_nil hc
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases pre with
    | nil => simp at hlen
    | cons a rest =>
      let S1 := Function.update (Function.update S cnt cs) cntBak (c :: S cntBak)
      have hm1 : EvalLe (.move1 cnt cntBak) S S1 1 := eval_move1_cons h12 hc
      let S2 := Function.update (Function.update S1 src (rest ++ suf)) dst (a :: S1 dst)
      have hm2 : EvalLe (.move1 src dst) S1 S2 1 :=
        eval_move1_cons h34 (by simp [S1, h13.symm, h23.symm, hs])
      have hS2_cnt : S2 cnt = cs := by
        simp [S2, S1, h14, h13, h12]
      have hrec := ih S2 rest (by simp [S2, h34]) hS2_cnt (by simpa using hlen)
      have hstk : Function.update (Function.update (Function.update (Function.update S2 cnt [])
            cntBak (cs.reverse ++ S2 cntBak)) src suf) dst (rest.reverse ++ S2 dst) =
          Function.update (Function.update (Function.update (Function.update S cnt [])
            cntBak ((c :: cs).reverse ++ S cntBak)) src suf) dst ((a :: rest).reverse ++ S dst) := by
        funext k
        by_cases k4 : k = dst
        · subst k4; simp [S2, S1, h14.symm, h24.symm, List.reverse_cons, List.append_assoc]
        · by_cases k3 : k = src
          · subst k3; simp [S2, S1, k4]
          · by_cases k2 : k = cntBak
            · subst k2; simp [S2, S1, k4, k3, h23, h24, List.reverse_cons, List.append_assoc]
            · by_cases k1 : k = cnt
              · subst k1; simp [S2, S1, k4, k3, k2]
              · simp [S2, S1, k4, k3, k2, k1]
      rw [hstk] at hrec
      exact (eval_whileNonEmpty_cons (by simp [hc]) (hm1.seq hm2) hrec).mono (by simp; omega)

private lemma eval_b2u (bin tmp un : FK) (h12 : bin ≠ tmp) (h13 : bin ≠ un) (h23 : tmp ≠ un)
    (n : ℕ) (S : FK → List Alphabet) (hbin : S bin = natBits n) (htmp : S tmp = []) :
    EvalLe (pB2U bin tmp un) S
      (Function.update (Function.update S bin []) un (List.replicate n .blank ++ S un))
      (n * (4 * n + 8) + 1) := by
  induction n generalizing S with
  | zero =>
    have hbin0 : S bin = [] := by rw [hbin]; rfl
    have hupd : Function.update (Function.update S bin []) un ([] ++ S un) = S := by
      funext k
      by_cases ku : k = un
      · subst ku; simp
      · by_cases kb : k = bin
        · subst kb; simp [ku, hbin0]
        · simp [ku, kb]
    rw [List.replicate_zero, hupd]
    exact eval_whileNonEmpty_nil hbin0
  | succ m ih =>
    obtain ⟨k, rest, hsucc, hprev⟩ := natBits_succ_split m
    have hk_le : k ≤ m := by
      have hlen := natBits_length_le_succ (m + 1)
      rw [hsucc] at hlen; simp at hlen; omega
    have hloop : ∀ (j : ℕ) (S0 : FK → List Alphabet),
        S0 bin = List.replicate j (.bit false) ++ .bit true :: rest.map .bit →
        EvalLe (.whileHeadNe bin (.bit true) (Prog.seq (.pop bin) (.push tmp (.bit true)))) S0
          (Function.update (Function.update S0 bin (.bit true :: rest.map .bit))
            tmp (List.replicate j (.bit true) ++ S0 tmp))
          (3 * j + 1) := by
      intro j
      induction j with
      | zero =>
        intro S0 hs0
        have hupd : Function.update (Function.update S0 bin (.bit true :: rest.map .bit))
            tmp ([] ++ S0 tmp) = S0 := by
          funext x
          by_cases xt : x = tmp
          · subst xt; simp
          · by_cases xb : x = bin
            · subst xb; simp [xt, hs0]
            · simp [xt, xb]
        rw [List.replicate_zero, hupd]
        exact eval_whileHeadNe_stop (Or.inr (by simp [hs0]))
      | succ j ihj =>
        intro S0 hs0
        let S1 := Function.update S0 bin (List.replicate j (.bit false) ++ .bit true :: rest.map .bit)
        have hp : EvalLe (.pop bin) S0 S1 1 := by simpa [S1, hs0] using eval_pop bin S0
        let S2 := Function.update S1 tmp (.bit true :: S1 tmp)
        have hpu : EvalLe (.push tmp (.bit true)) S1 S2 1 := eval_push tmp (.bit true) S1
        have hrec := ihj S2 (by simp [S2, S1, h12])
        have hstk : Function.update (Function.update S2 bin (.bit true :: rest.map .bit))
              tmp (List.replicate j (.bit true) ++ S2 tmp) =
            Function.update (Function.update S0 bin (.bit true :: rest.map .bit))
              tmp (List.replicate (j + 1) (.bit true) ++ S0 tmp) := by
          funext x
          by_cases xt : x = tmp
          · subst xt; simp [S2, S1, h12.symm, List.replicate_succ']
          · by_cases xb : x = bin
            · subst xb; simp [S2, S1, xt]
            · simp [S2, S1, xt, xb]
        rw [hstk] at hrec
        exact (eval_whileHeadNe_cons (by simp [hs0]) (by simp [hs0, List.replicate_succ]) (hp.seq hpu) hrec).mono (by omega)
    have hs1 := hloop k S (by rw [hbin, hsucc])
    let S1 := Function.update (Function.update S bin (.bit true :: rest.map .bit))
      tmp (List.replicate k (.bit true) ++ S tmp)
    let S2 := Function.update S1 bin (rest.map .bit)
    have hs2 : EvalLe (.pop bin) S1 S2 1 := by simpa [S2, S1, h12] using eval_pop bin S1
    let S3 := Function.update S2 un (.blank :: S2 un)
    have hs3 : EvalLe (.push un .blank) S2 S3 1 := eval_push un .blank S2
    have hrest_eq : S3 bin = rest.map .bit := by simp [S3, S2, h13]
    have htmp3 : S3 tmp = List.replicate k (.bit true) := by simp [S3, S2, S1, htmp, h12.symm, h23]
    cases rest with
    | nil =>
      have hs4 : EvalLe (.ifEmpty bin .noop (.push tmp (.bit false))) S3 S3 2 :=
        eval_ifEmpty_true (by simpa using hrest_eq) (eval_noop S3)
      have hs5 := eval_move tmp bin h12.symm S3
      let S5 := Function.update (Function.update S3 tmp []) bin ((S3 tmp).reverse ++ S3 bin)
      have hS5_bin : S5 bin = natBits m := by
        simp [S5, htmp3, hrest_eq, hprev]
      have hS5_tmp : S5 tmp = [] := by simp [S5, h12.symm]
      have hrec := ih S5 hS5_bin hS5_tmp
      have hstk : Function.update (Function.update S5 bin []) un (List.replicate m .blank ++ S5 un) =
          Function.update (Function.update S bin []) un (List.replicate (m + 1) .blank ++ S un) := by
        funext x
        by_cases xu : x = un
        · subst xu; simp [S5, S3, S2, S1, h13.symm, h23.symm, List.replicate_succ']
        · by_cases xb : x = bin
          · subst xb; simp [S5, S3, S2, S1, xu]
          · by_cases xt : x = tmp
            · subst xt; simp [S5, S3, S2, S1, htmp, xu, xb]
            · simp [S5, S3, S2, S1, xu, xb, xt]
      rw [hstk] at hrec
      have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq hs5)))
      have hne_bin : S bin ≠ [] := by rw [hbin, hsucc]; cases k <;> simp
      refine (eval_whileNonEmpty_cons hne_bin hbody hrec).mono ?_
      rw [htmp3, List.length_replicate]
      nlinarith
    | cons b bs =>
      let S4 := Function.update S3 tmp (.bit false :: S3 tmp)
      have hs4 : EvalLe (.ifEmpty bin .noop (.push tmp (.bit false))) S3 S4 2 :=
        eval_ifEmpty_false (by simp [hrest_eq]) (eval_push tmp (.bit false) S3)
      have hs5 := eval_move tmp bin h12.symm S4
      let S5 := Function.update (Function.update S4 tmp []) bin ((S4 tmp).reverse ++ S4 bin)
      have hS5_bin : S5 bin = natBits m := by
        simp [S5, S4, htmp3, hrest_eq, hprev, h12, List.reverse_cons]
      have hS5_tmp : S5 tmp = [] := by simp [S5, h12.symm]
      have hrec := ih S5 hS5_bin hS5_tmp
      have hstk : Function.update (Function.update S5 bin []) un (List.replicate m .blank ++ S5 un) =
          Function.update (Function.update S bin []) un (List.replicate (m + 1) .blank ++ S un) := by
        funext x
        by_cases xu : x = un
        · subst xu; simp [S5, S4, S3, S2, S1, h13.symm, h23.symm, List.replicate_succ']
        · by_cases xb : x = bin
          · subst xb; simp [S5, S4, S3, S2, S1, xu]
          · by_cases xt : x = tmp
            · subst xt; simp [S5, S4, S3, S2, S1, htmp, xu, xb]
            · simp [S5, S4, S3, S2, S1, xu, xb, xt]
      rw [hstk] at hrec
      have hbody := hs1.seq (hs2.seq (hs3.seq (hs4.seq hs5)))
      have hne_bin : S bin ≠ [] := by rw [hbin, hsucc]; cases k <;> simp
      refine (eval_whileNonEmpty_cons hne_bin hbody hrec).mono ?_
      have hlen4 : (S4 tmp).length = k + 1 := by simp [S4, htmp3]
      rw [hlen4]
      nlinarith

private lemma eval_u2b (un bin tmp : FK) (h12 : un ≠ bin) (h13 : un ≠ tmp) (h23 : bin ≠ tmp)
    (n : ℕ) (a : ℕ) (S : FK → List Alphabet)
    (hun : S un = List.replicate n .blank) (hbin : S bin = natBits a) (htmp : S tmp = []) :
    EvalLe (pU2B un bin tmp) S
      (Function.update (Function.update S un []) bin (natBits (a + n)))
      (n * (5 * (a + n) + 10) + 1) := by
  induction n generalizing a S with
  | zero =>
    have hun0 : S un = [] := by simpa using hun
    have hupd : Function.update (Function.update S un []) bin (natBits (a + 0)) = S := by
      funext k
      by_cases kb : k = bin
      · subst kb; simp [hbin]
      · by_cases ku : k = un
        · subst ku; simp [kb, hun0]
        · simp [kb, ku]
    rw [hupd]; exact (eval_whileNonEmpty_nil hun0).mono (by omega)
  | succ m ih =>
    obtain ⟨k, rest, ha, ha1⟩ := natBits_add_one_split a
    have hk_le : k ≤ a := by
      have hlen := natBits_length_le_succ a
      rw [ha] at hlen; cases rest <;> simp at hlen <;> omega
    let S1 := Function.update S un (List.replicate m .blank)
    have hs1 : EvalLe (.pop un) S S1 1 := by simpa [S1, hun] using eval_pop un S
    let tailBin : List Alphabet := match rest with | [] => [] | _ :: _ => .bit false :: rest.map .bit
    have hloop : ∀ (j : ℕ) (S0 : FK → List Alphabet),
        S0 bin = List.replicate j (.bit true) ++ tailBin →
        EvalLe (.whileHeadNe bin (.bit false) (Prog.seq (.pop bin) (.push tmp (.bit false)))) S0
          (Function.update (Function.update S0 bin tailBin)
            tmp (List.replicate j (.bit false) ++ S0 tmp))
          (3 * j + 1) := by
      intro j
      induction j with
      | zero =>
        intro S0 hs0
        have hupd : Function.update (Function.update S0 bin tailBin) tmp ([] ++ S0 tmp) = S0 := by
          funext x
          by_cases xt : x = tmp
          · subst xt; simp
          · by_cases xb : x = bin
            · subst xb; simp [xt, hs0]
            · simp [xt, xb]
        rw [List.replicate_zero, hupd]
        apply eval_whileHeadNe_stop
        cases rest with
        | nil => left; simpa [tailBin] using hs0
        | cons b bs => right; simp [hs0, tailBin]
      | succ j ihj =>
        intro S0 hs0
        let T1 := Function.update S0 bin (List.replicate j (.bit true) ++ tailBin)
        have hp : EvalLe (.pop bin) S0 T1 1 := by simpa [T1, hs0] using eval_pop bin S0
        let T2 := Function.update T1 tmp (.bit false :: T1 tmp)
        have hpu : EvalLe (.push tmp (.bit false)) T1 T2 1 := eval_push tmp (.bit false) T1
        have hrec := ihj T2 (by simp [T2, T1, h23])
        have hstk : Function.update (Function.update T2 bin tailBin)
              tmp (List.replicate j (.bit false) ++ T2 tmp) =
            Function.update (Function.update S0 bin tailBin)
              tmp (List.replicate (j + 1) (.bit false) ++ S0 tmp) := by
          funext x
          by_cases xt : x = tmp
          · subst xt; simp [T2, T1, h23.symm, List.replicate_succ']
          · by_cases xb : x = bin
            · subst xb; simp [T2, T1, xt]
            · simp [T2, T1, xt, xb]
        rw [hstk] at hrec
        exact (eval_whileHeadNe_cons (by simp [hs0]) (by simp [hs0, List.replicate_succ]) (hp.seq hpu) hrec).mono (by omega)
    have hs2 := hloop k S1 (by
      simp only [S1, Function.update_of_ne h12.symm, hbin, ha]
      cases rest <;> rfl)
    let S2 := Function.update (Function.update S1 bin tailBin)
      tmp (List.replicate k (.bit false) ++ S1 tmp)
    have htmp2 : S2 tmp = List.replicate k (.bit false) := by simp [S2, S1, htmp, h13.symm]
    let S3 := Function.update S2 bin (.bit true :: rest.map .bit)
    have hs3 : EvalLe (.ifEmpty bin (.push bin (.bit true)) (Prog.seq (.pop bin) (.push bin (.bit true)))) S2 S3 3 := by
      cases rest with
      | nil =>
        have hbe : S2 bin = [] := by simp [S2, tailBin, h23]
        have hp := eval_push bin (.bit true) S2
        have hstk : Function.update S2 bin (.bit true :: S2 bin) = S3 := by
          simp [S3, hbe]
        rw [hstk] at hp
        exact (eval_ifEmpty_true hbe hp).mono (by omega)
      | cons b bs =>
        have hbe : S2 bin = .bit false :: (b :: bs).map .bit := by simp [S2, tailBin, h23]
        have hp1 := eval_pop bin S2
        let T := Function.update S2 bin ((b :: bs).map .bit)
        have hp1' : EvalLe (.pop bin) S2 T 1 := by simpa [T, hbe] using hp1
        have hp2 := eval_push bin (.bit true) T
        have hstk : Function.update T bin (.bit true :: T bin) = S3 := by
          simp [S3, T]
        rw [hstk] at hp2
        exact eval_ifEmpty_false (by simp [hbe]) (hp1'.seq hp2)
    have hs4 := eval_move tmp bin h23.symm S3
    let S4 := Function.update (Function.update S3 tmp []) bin ((S3 tmp).reverse ++ S3 bin)
    have hS4_un : S4 un = List.replicate m .blank := by simp [S4, S3, S2, S1, h12, h13]
    have hS4_bin : S4 bin = natBits (a + 1) := by
      simp [S4, S3, htmp2, ha1, h23.symm]
    have hS4_tmp : S4 tmp = [] := by simp [S4, h23.symm]
    have hrec := ih (a + 1) S4 hS4_un hS4_bin hS4_tmp
    have hadd : a + 1 + m = a + (m + 1) := by omega
    rw [hadd] at hrec
    have hstk : Function.update (Function.update S4 un []) bin (natBits (a + (m + 1))) =
        Function.update (Function.update S un []) bin (natBits (a + (m + 1))) := by
      funext x
      by_cases xb : x = bin
      · subst xb; simp
      · by_cases xu : x = un
        · subst xu; simp [xb]
        · by_cases xt : x = tmp
          · subst xt; simp [S4, S3, S2, S1, htmp, xb, xu, h23.symm]
          · simp [S4, S3, S2, S1, xb, xu, xt]
    rw [hstk] at hrec
    have hbody := hs1.seq (hs2.seq (hs3.seq hs4))
    refine (eval_whileNonEmpty_cons (by simp [hun]) hbody hrec).mono ?_
    have hlen3 : (S3 tmp).length = k := by simp [S3, htmp2, h23.symm]
    rw [hlen3]
    nlinarith

/-! ### Part 3E: High-Level Array, Chunk, and Equality Helpers -/

private def un (k : ℕ) : List Alphabet := List.replicate k .blank

private lemma un_reverse (k : ℕ) : (un k).reverse = un k := List.reverse_replicate

private lemma un_no_comma (k : ℕ) : .comma ∉ un k := by
  simp [un, List.mem_replicate]

private def encOpt {n : ℕ} : Option (Fin n) → List Alphabet
  | none => [.comma]
  | some p => un p.val ++ [.bit true, .comma]

private def encOptPre {n : ℕ} : Option (Fin n) → List Alphabet
  | none => []
  | some p => un p.val ++ [.bit true]

private def encOptVal {n : ℕ} : Option (Fin n) → List Alphabet
  | none => []
  | some p => .bit true :: un p.val

private lemma encOpt_eq_pre {n : ℕ} (o : Option (Fin n)) :
    encOpt o = encOptPre o ++ [.comma] := by
  cases o <;> simp [encOpt, encOptPre]

private lemma encOptPre_no_comma {n : ℕ} (o : Option (Fin n)) : .comma ∉ encOptPre o := by
  cases o with
  | none => simp [encOptPre]
  | some p => simp [encOptPre, un_no_comma]

private lemma encOptPre_reverse {n : ℕ} (o : Option (Fin n)) : (encOptPre o).reverse = encOptVal o := by
  cases o with
  | none => rfl
  | some p => simp [encOptPre, encOptVal, un_reverse]

private lemma encOptVal_reverse {n : ℕ} (o : Option (Fin n)) : (encOptVal o).reverse = encOptPre o := by
  rw [← encOptPre_reverse, List.reverse_reverse]

private lemma encOpt_length_le {n : ℕ} (o : Option (Fin n)) : (encOpt o).length ≤ n + 2 := by
  cases o with
  | none => simp [encOpt]
  | some p => simp only [encOpt, un, List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega

private def encOptArr {n : ℕ} (f : Fin n → Option (Fin n)) : List Alphabet :=
  (List.ofFn fun u : Fin n => encOpt (f u)).flatten

private lemma encOptArr_length_le {n : ℕ} (f : Fin n → Option (Fin n)) :
    (encOptArr f).length ≤ n * (n + 2) := by
  simp only [encOptArr, List.length_flatten, List.map_ofFn, Function.comp_def]
  have haux : ∀ (k : ℕ) (g : Fin k → ℕ) (c : ℕ), (∀ i, g i ≤ c) → (List.ofFn g).sum ≤ k * c := by
    intro k
    induction k with
    | zero => intro _ _ _; simp
    | succ k ih =>
      intro g c hc
      rw [List.ofFn_succ, List.sum_cons, Nat.succ_mul]
      have h1 := hc 0
      have h2 := ih (fun i => g i.succ) c (fun i => hc i.succ)
      omega
  exact haux n (fun u => (encOpt (f u)).length) (n + 2) (fun u => encOpt_length_le (f u))

private lemma ofFn_split {α : Type*} {n : ℕ} (f : Fin n → α) (u : Fin n) :
    List.ofFn f =
      (List.ofFn fun i : Fin u.val => f ⟨i.val, by omega⟩) ++
      f u :: (List.ofFn fun i : Fin (n - u.val - 1) => f ⟨u.val + 1 + i.val, by omega⟩) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    have hi_lt : i < n := by simpa using hi1
    simp only [List.getElem_ofFn]
    by_cases h1 : i < u.val
    · rw [List.getElem_append_left (by simp; omega)]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn]
      by_cases h2 : i = u.val
      · subst h2; simp
      · have hpos : 0 < i - u.val := by omega
        have hcons : (f u :: List.ofFn fun j : Fin (n - u.val - 1) =>
            f ⟨u.val + 1 + j.val, by omega⟩)[i - u.val]'(by simp; omega) =
            (List.ofFn fun j : Fin (n - u.val - 1) =>
              f ⟨u.val + 1 + j.val, by omega⟩)[i - u.val - 1]'(by simp; omega) := by
          obtain ⟨m, hm⟩ : ∃ m, i - u.val = m + 1 := ⟨i - u.val - 1, by omega⟩
          simp only [hm, List.getElem_cons_succ, Nat.add_sub_cancel]
        rw [hcons, List.getElem_ofFn]
        congr 1; apply Fin.ext; dsimp only; omega

private lemma ofFn_update_split {α : Type*} {n : ℕ} (f : Fin n → α) (u : Fin n) (val : α) :
    List.ofFn (Function.update f u val) =
      (List.ofFn fun i : Fin u.val => f ⟨i.val, by omega⟩) ++
      val :: (List.ofFn fun i : Fin (n - u.val - 1) => f ⟨u.val + 1 + i.val, by omega⟩) := by
  rw [ofFn_split (Function.update f u val) u, Function.update_self]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i hi1 _
    have hi_lt : i < u.val := by simpa using hi1
    simp only [List.getElem_ofFn]
    exact Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega) _ _
  · congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 _
    have hi_lt : i < n - u.val - 1 := by simpa using hi1
    simp only [List.getElem_ofFn]
    exact Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this; omega) _ _

private lemma encOptArr_split {n : ℕ} (f : Fin n → Option (Fin n)) (u : Fin n) :
    encOptArr f =
      (List.ofFn fun i : Fin u.val => encOpt (f ⟨i.val, by omega⟩)).flatten ++
      encOpt (f u) ++
      (List.ofFn fun i : Fin (n - u.val - 1) => encOpt (f ⟨u.val + 1 + i.val, by omega⟩)).flatten := by
  simp only [encOptArr, ofFn_split (fun x => encOpt (f x)) u, List.flatten_append, List.flatten_cons,
    List.append_assoc]

private lemma encOptArr_update_split {n : ℕ} (f : Fin n → Option (Fin n)) (u : Fin n)
    (val : Option (Fin n)) :
    encOptArr (Function.update f u val) =
      (List.ofFn fun i : Fin u.val => encOpt (f ⟨i.val, by omega⟩)).flatten ++
      encOpt val ++
      (List.ofFn fun i : Fin (n - u.val - 1) => encOpt (f ⟨u.val + 1 + i.val, by omega⟩)).flatten := by
  have hfun : (fun x => encOpt (Function.update f u val x)) = Function.update (fun x => encOpt (f x)) u (encOpt val) := by
    funext x
    by_cases hx : x = u
    · subst hx; simp
    · simp [hx]
  simp only [encOptArr, hfun, ofFn_update_split (fun x => encOpt (f x)) u (encOpt val),
    List.flatten_append, List.flatten_cons, List.append_assoc]

private def encDone {n : ℕ} (done : Fin n → Bool) : List Alphabet :=
  List.ofFn fun u : Fin n => .bit (done u)

private lemma encDone_split {n : ℕ} (done : Fin n → Bool) (u : Fin n) :
    encDone done =
      (List.ofFn fun i : Fin u.val => Computability.Γ'.bit (done ⟨i.val, by omega⟩)) ++
      Computability.Γ'.bit (done u) ::
        (List.ofFn fun i : Fin (n - u.val - 1) => Computability.Γ'.bit (done ⟨u.val + 1 + i.val, by omega⟩)) :=
  ofFn_split (fun x => Computability.Γ'.bit (done x)) u

private lemma encDone_update_split {n : ℕ} (done : Fin n → Bool) (u : Fin n) (b : Bool) :
    encDone (Function.update done u b) =
      (List.ofFn fun i : Fin u.val => Computability.Γ'.bit (done ⟨i.val, by omega⟩)) ++
      Computability.Γ'.bit b ::
        (List.ofFn fun i : Fin (n - u.val - 1) => Computability.Γ'.bit (done ⟨u.val + 1 + i.val, by omega⟩)) := by
  have hfun : (fun x => Computability.Γ'.bit (Function.update done u b x)) =
      Function.update (fun x => Computability.Γ'.bit (done x)) u (Computability.Γ'.bit b) := by
    funext x; by_cases hx : x = u <;> simp [hx]
  simp only [encDone, hfun]
  exact ofFn_update_split (fun x => Computability.Γ'.bit (done x)) u (Computability.Γ'.bit b)

private lemma eval_skipKCommas (cnt cntBak src dst : FK)
    (h12 : cnt ≠ cntBak) (h13 : cnt ≠ src) (h14 : cnt ≠ dst)
    (h23 : cntBak ≠ src) (h24 : cntBak ≠ dst) (h34 : src ≠ dst)
    (chunks : List (List Alphabet)) (hnc : ∀ p ∈ chunks, .comma ∉ p)
    (suf : List Alphabet) (S : FK → List Alphabet)
    (hcnt : S cnt = un chunks.length)
    (hsrc : S src = (chunks.map (· ++ [.comma])).flatten ++ suf) :
    EvalLe (pSkipKCommas cnt cntBak src dst) S
      (Function.update (Function.update (Function.update (Function.update S cnt [])
        cntBak (un chunks.length ++ S cntBak)) src suf)
        dst ((chunks.map (· ++ [.comma])).flatten.reverse ++ S dst))
      (2 * (chunks.map (· ++ [.comma])).flatten.length + 4 * chunks.length + 1) := by
  induction chunks generalizing S with
  | nil =>
    have hcnt0 : S cnt = [] := by simpa [un] using hcnt
    have hsrc0 : S src = suf := by simpa using hsrc
    have hupd : Function.update (Function.update (Function.update (Function.update S cnt [])
        cntBak (un 0 ++ S cntBak)) src suf) dst ([] ++ S dst) = S := by
      funext k
      by_cases k4 : k = dst
      · subst k4; simp
      · by_cases k3 : k = src
        · subst k3; simp [k4, hsrc0]
        · by_cases k2 : k = cntBak
          · subst k2; simp [k4, k3, un]
          · by_cases k1 : k = cnt
            · subst k1; simp [k4, k3, k2, hcnt0]
            · simp [k4, k3, k2, k1]
    simp only [List.map_nil, List.flatten_nil, List.reverse_nil, List.length_nil]
    rw [hupd]
    exact (eval_whileNonEmpty_nil hcnt0).mono (by simp)
  | cons p ps ih =>
    have hcnt' : S cnt = .blank :: un ps.length := by simpa [un, List.replicate_succ] using hcnt
    let S1 := Function.update (Function.update S cnt (un ps.length)) cntBak (.blank :: S cntBak)
    have hm1 : EvalLe (.move1 cnt cntBak) S S1 1 := eval_move1_cons h12 hcnt'
    have hsrc1 : S1 src = p ++ .comma :: ((ps.map (· ++ [.comma])).flatten ++ suf) := by
      simp [S1, h13.symm, h23.symm, hsrc]
    have hm2 := eval_moveUntilKeep .comma src dst h34 S1 p
      ((ps.map (· ++ [.comma])).flatten ++ suf) (hnc p List.mem_cons_self) hsrc1
    let S2 := Function.update (Function.update S1 src ((ps.map (· ++ [.comma])).flatten ++ suf))
      dst (.comma :: p.reverse ++ S1 dst)
    have hrec := ih (fun q hq => hnc q (List.mem_cons_of_mem p hq)) S2
      (by simp [S2, S1, h14, h13, h12]) (by simp [S2, h34])
    have hstk : Function.update (Function.update (Function.update (Function.update S2 cnt [])
          cntBak (un ps.length ++ S2 cntBak)) src suf)
          dst ((ps.map (· ++ [.comma])).flatten.reverse ++ S2 dst) =
        Function.update (Function.update (Function.update (Function.update S cnt [])
          cntBak (un (p :: ps).length ++ S cntBak)) src suf)
          dst (((p :: ps).map (· ++ [.comma])).flatten.reverse ++ S dst) := by
      funext k
      by_cases k4 : k = dst
      · subst k4; simp [S2, S1, h14.symm, h24.symm, List.reverse_append, List.append_assoc]
      · by_cases k3 : k = src
        · subst k3; simp [S2, S1, k4]
        · by_cases k2 : k = cntBak
          · subst k2; simp [S2, S1, k4, k3, un, List.replicate_succ']
          · by_cases k1 : k = cnt
            · subst k1; simp [S2, S1, k4, k3, k2]
            · simp [S2, S1, k4, k3, k2, k1]
    rw [hstk] at hrec
    refine (eval_whileNonEmpty_cons (by simp [hcnt']) (hm1.seq hm2) hrec).mono ?_
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, List.length_nil]
    omega

private lemma eval_eqUnary (a b b1 b2 fl : FK)
    (h12 : a ≠ b) (h13 : a ≠ b1) (h14 : a ≠ b2) (h15 : a ≠ fl)
    (h23 : b ≠ b1) (h24 : b ≠ b2) (h25 : b ≠ fl)
    (h34 : b1 ≠ b2) (h35 : b1 ≠ fl) (h45 : b2 ≠ fl)
    (x y : ℕ) (S : FK → List Alphabet)
    (ha : S a = un x) (hb : S b = un y) (hb1 : S b1 = []) (hb2 : S b2 = []) (hfl : S fl = []) :
    EvalLe (pEqUnary a b b1 b2 fl) S
      (Function.update S fl (if x = y then [.bit true] else []))
      (12 * (x + y) + 20) := by
  let S0 := Function.update S fl [.bit true]
  have hp0 : EvalLe (.push fl (.bit true)) S S0 1 := by simpa [S0, hfl] using eval_push fl (.bit true) S
  have hloop : ∀ (k : ℕ) (m1 m2 : ℕ) (T : FK → List Alphabet),
      k = min m1 m2 →
      T a = un m1 → T b = un m2 → T fl = [.bit true] →
      EvalLe (.whileNonEmpty fl (Prog.seq (.pop fl) (.ifEmpty a .noop (.ifEmpty b .noop
          (Prog.seq (.move1 a b1) (Prog.seq (.move1 b b2) (.push fl (.bit true)))))))) T
        (Function.update (Function.update (Function.update (Function.update (Function.update T a (un (m1 - k)))
          b (un (m2 - k))) b1 (un k ++ T b1)) b2 (un k ++ T b2)) fl [])
        (8 * k + 10) := by
    intro k
    induction k with
    | zero =>
      intro m1 m2 T hk hta htb htfl
      let T1 := Function.update T fl []
      have he1 : EvalLe (.pop fl) T T1 1 := by simpa [T1, htfl] using eval_pop fl T
      have hmin0 : m1 = 0 ∨ m2 = 0 := by omega
      have he2 : EvalLe (.ifEmpty a .noop (.ifEmpty b .noop
          (Prog.seq (.move1 a b1) (Prog.seq (.move1 b b2) (.push fl (.bit true)))))) T1 T1 3 := by
        rcases hmin0 with rfl | rfl
        · exact (eval_ifEmpty_true (by simp [T1, h15, hta, un]) (eval_noop T1)).mono (by omega)
        · by_cases hm1 : m1 = 0
          · subst hm1; exact (eval_ifEmpty_true (by simp [T1, h15, hta, un]) (eval_noop T1)).mono (by omega)
          · have hne1 : T1 a ≠ [] := by
              simp only [T1, Function.update_of_ne h15, hta, un]
              cases m1 with | zero => omega | succ _ => simp
            exact eval_ifEmpty_false hne1 (eval_ifEmpty_true (by simp [T1, h25, htb, un]) (eval_noop T1))
      have he3 : EvalLe (.whileNonEmpty fl (Prog.seq (.pop fl) (.ifEmpty a .noop (.ifEmpty b .noop
          (Prog.seq (.move1 a b1) (Prog.seq (.move1 b b2) (.push fl (.bit true)))))))) T1 T1 1 :=
        eval_whileNonEmpty_nil (by simp [T1])
      have hstk : T1 = Function.update (Function.update (Function.update (Function.update (Function.update T a (un (m1 - 0)))
          b (un (m2 - 0))) b1 (un 0 ++ T b1)) b2 (un 0 ++ T b2)) fl [] := by
        funext z
        by_cases z5 : z = fl
        · subst z5; simp [T1]
        · by_cases z4 : z = b2
          · subst z4; simp [T1, z5, un]
          · by_cases z3 : z = b1
            · subst z3; simp [T1, z5, z4, un]
            · by_cases z2 : z = b
              · subst z2; simp [T1, z5, z4, z3, htb]
              · by_cases z1 : z = a
                · subst z1; simp [T1, z5, z4, z3, z2, hta]
                · simp [T1, z5, z4, z3, z2, z1]
      rw [← hstk]
      exact (eval_whileNonEmpty_cons (by simp [htfl]) (he1.seq he2) he3).mono (by omega)
    | succ k ih =>
      intro m1 m2 T hk hta htb htfl
      have hm1 : 1 ≤ m1 := by omega
      have hm2 : 1 ≤ m2 := by omega
      let T1 := Function.update T fl []
      have he1 : EvalLe (.pop fl) T T1 1 := by simpa [T1, htfl] using eval_pop fl T
      have hta1 : T1 a = .blank :: un (m1 - 1) := by
        simp only [T1, Function.update_of_ne h15, hta, un]
        rw [← Nat.sub_add_cancel hm1, List.replicate_succ]; rfl
      have htb1 : T1 b = .blank :: un (m2 - 1) := by
        simp only [T1, Function.update_of_ne h25, htb, un]
        rw [← Nat.sub_add_cancel hm2, List.replicate_succ]; rfl
      let T2 := Function.update (Function.update T1 a (un (m1 - 1))) b1 (.blank :: T1 b1)
      have hm1_e : EvalLe (.move1 a b1) T1 T2 1 := eval_move1_cons h13 hta1
      let T3 := Function.update (Function.update T2 b (un (m2 - 1))) b2 (.blank :: T2 b2)
      have hm2_e : EvalLe (.move1 b b2) T2 T3 1 :=
        eval_move1_cons h24 (by simp [T2, h12.symm, h23, htb1])
      let T4 := Function.update T3 fl [.bit true]
      have hp_fl : EvalLe (.push fl (.bit true)) T3 T4 1 := by
        have hfl3 : T3 fl = [] := by simp [T3, T2, T1, h15.symm, h25.symm, h35.symm, h45.symm]
        simpa [T4, hfl3] using eval_push fl (.bit true) T3
      have hbody : EvalLe (Prog.seq (.pop fl) (.ifEmpty a .noop (.ifEmpty b .noop
          (Prog.seq (.move1 a b1) (Prog.seq (.move1 b b2) (.push fl (.bit true))))))) T T4 6 :=
        (he1.seq (eval_ifEmpty_false (k := a) (by simp [hta1])
          (eval_ifEmpty_false (k := b) (by simp [htb1]) (hm1_e.seq (hm2_e.seq hp_fl))))).mono (by omega)
      have hrec := ih (m1 - 1) (m2 - 1) T4 (by omega)
        (by simp [T4, T3, T2, h15, h14, h12, h13])
        (by simp [T4, T3, h25, h24])
        (by simp [T4])
      have hstk : Function.update (Function.update (Function.update (Function.update (Function.update T4 a (un (m1 - 1 - k)))
            b (un (m2 - 1 - k))) b1 (un k ++ T4 b1)) b2 (un k ++ T4 b2)) fl [] =
          Function.update (Function.update (Function.update (Function.update (Function.update T a (un (m1 - (k + 1))))
            b (un (m2 - (k + 1)))) b1 (un (k + 1) ++ T b1)) b2 (un (k + 1) ++ T b2)) fl [] := by
        funext z
        by_cases z5 : z = fl
        · subst z5; simp
        · by_cases z4 : z = b2
          · subst z4; simp [T4, T3, T2, T1, z5, h14.symm, h34.symm, h45, un, List.replicate_succ']
          · by_cases z3 : z = b1
            · subst z3; simp [T4, T3, T2, T1, z5, z4, h23.symm, h35, un, List.replicate_succ']
            · by_cases z2 : z = b
              · subst z2
                have hs2 : m2 - 1 - k = m2 - (k + 1) := by omega
                simp [z5, z4, z3, hs2]
              · by_cases z1 : z = a
                · subst z1
                  have hs1 : m1 - 1 - k = m1 - (k + 1) := by omega
                  simp [z5, z4, z3, z2, hs1]
                · simp [T4, T3, T2, T1, z5, z4, z3, z2, z1]
      rw [hstk] at hrec
      exact (eval_whileNonEmpty_cons (by simp [htfl]) hbody hrec).mono (by omega)
  let k := min x y
  have hl := hloop k x y S0 rfl (by simp [S0, h15, ha]) (by simp [S0, h25, hb]) (by simp [S0])
  let S1 := Function.update (Function.update (Function.update (Function.update (Function.update S0 a (un (x - k)))
    b (un (y - k))) b1 (un k ++ S0 b1)) b2 (un k ++ S0 b2)) fl []
  let S2 := Function.update S1 fl (if x = y then [.bit true] else [])
  have hchk : EvalLe (.ifEmpty a (.ifEmpty b (.push fl (.bit true)) .noop) .noop) S1 S2 3 := by
    by_cases hxy : x = y
    · subst hxy
      have ha1 : S1 a = [] := by simp [S1, h15, h14, h13, h12, k, un]
      have hb1' : S1 b = [] := by simp [S1, h25, h24, h23, k, un]
      have hfl1 : S1 fl = [] := by simp [S1]
      have hp := eval_push fl (.bit true) S1
      have hstk : Function.update S1 fl (.bit true :: S1 fl) = S2 := by simp [S2, hfl1]
      rw [hstk] at hp
      exact eval_ifEmpty_true ha1 (eval_ifEmpty_true hb1' hp)
    · have hS2 : S2 = S1 := by
        simp only [S2, hxy, ↓reduceIte]
        exact Function.update_eq_self_iff.mpr (by simp [S1])
      rw [hS2]
      by_cases hxk : x = k
      · have ha1 : S1 a = [] := by simp [S1, h15, h14, h13, h12, hxk, un]
        have hygt : 0 < y - k := by omega
        have hb1' : S1 b ≠ [] := by
          simp only [S1, Function.update_of_ne h25, Function.update_of_ne h24,
            Function.update_of_ne h23, Function.update_self, un]
          cases hd : y - k with | zero => omega | succ _ => simp
        exact eval_ifEmpty_true ha1 (eval_ifEmpty_false hb1' (eval_noop S1))
      · have hxgt : 0 < x - k := by omega
        have ha1 : S1 a ≠ [] := by
          simp only [S1, Function.update_of_ne h15, Function.update_of_ne h14,
            Function.update_of_ne h13, Function.update_of_ne h12, Function.update_self, un]
          cases hd : x - k with | zero => omega | succ _ => simp
        exact (eval_ifEmpty_false ha1 (eval_noop S1)).mono (by omega)
  have hm1 := eval_move b1 a h13.symm S2
  let S3 := Function.update (Function.update S2 b1 []) a ((S2 b1).reverse ++ S2 a)
  have hm2 := eval_move b2 b h24.symm S3
  let S4 := Function.update (Function.update S3 b2 []) b ((S3 b2).reverse ++ S3 b)
  have hS4 : S4 = Function.update S fl (if x = y then [.bit true] else []) := by
    funext z
    by_cases z5 : z = fl
    · subst z5; simp [S4, S3, S2, h25.symm, h45.symm, h15.symm, h35.symm]
    · by_cases z4 : z = b2
      · subst z4; simp [S4, S3, S2, z5, hb2, h24.symm]
      · by_cases z3 : z = b1
        · subst z3; simp [S4, S3, S2, z5, z4, hb1, h23.symm, h13.symm]
        · by_cases z2 : z = b
          · subst z2
            have hadd : k + (y - k) = y := by omega
            simp [S4, S3, S2, S1, S0, z5, z4, z3, hb, hb2, h25, h24, h23, h12, h12.symm,
              h14, h14.symm, h34, h34.symm, h45, h45.symm, un, ← List.replicate_add, hadd]
          · by_cases z1 : z = a
            · subst z1
              have hadd : k + (x - k) = x := by omega
              simp [S4, S3, S2, S1, S0, z5, z4, z3, z2, ha, hb1, h15, h14, h13, h12,
                h35, h34, h23, h23.symm, un, ← List.replicate_add, hadd]
            · simp [S4, S3, S2, S1, S0, z5, z4, z3, z2, z1]
  change EvalLe (pMove b2 b) S3 S4 _ at hm2
  rw [hS4] at hm2
  have hlen1 : (S2 b1).length = k := by simp [S2, S1, S0, hb1, h35, h34, un]
  have hlen2 : (S3 b2).length = k := by simp [S3, S2, S1, S0, hb2, h45, h14.symm, h34.symm, un]
  refine (hp0.seq (hl.seq (hchk.seq (hm1.seq hm2)))).mono ?_
  rw [hlen1, hlen2]
  omega

private def pRevChunks (src dst : FK) : Prog :=
  .whileNonEmpty src (Prog.seq (.push dst .comma) (pMoveUntil .comma src dst))

private def encChunks (xs : List ℕ) : List Alphabet :=
  xs.flatMap fun x => un x ++ [.comma]

private lemma eval_revChunks (src dst : FK) (hne : src ≠ dst)
    (xs ys : List ℕ) (S : FK → List Alphabet)
    (hsrc : S src = encChunks xs) (hdst : S dst = encChunks ys) :
    EvalLe (pRevChunks src dst) S
      (Function.update (Function.update S src []) dst (encChunks (xs.reverse ++ ys)))
      (2 * (encChunks xs).length + 3 * xs.length + 1) := by
  induction xs generalizing ys S with
  | nil =>
    have hsrc0 : S src = [] := by simpa [encChunks] using hsrc
    have hupd : Function.update (Function.update S src []) dst (encChunks ([] ++ ys)) = S := by
      funext k
      by_cases kd : k = dst
      · subst kd; simp [hdst]
      · by_cases ks : k = src
        · subst ks; simp [kd, hsrc0]
        · simp [kd, ks]
    simp only [List.reverse_nil]
    rw [hupd]
    exact (eval_whileNonEmpty_nil hsrc0).mono (by simp)
  | cons x rest ih =>
    let S1 := Function.update S dst (.comma :: S dst)
    have hp : EvalLe (.push dst .comma) S S1 1 := eval_push dst .comma S
    have hsrc1 : S1 src = un x ++ .comma :: encChunks rest := by
      simp [S1, hne, hsrc, encChunks]
    have hm := eval_moveUntil .comma src dst hne S1 (un x) (encChunks rest) (un_no_comma x) hsrc1
    let S2 := Function.update (Function.update S1 src (encChunks rest)) dst ((un x).reverse ++ S1 dst)
    have hS2_dst : S2 dst = encChunks (x :: ys) := by
      simp [S2, S1, hdst, encChunks, un_reverse]
    have hrec := ih (x :: ys) S2 (by simp [S2, hne]) hS2_dst
    have hstk : Function.update (Function.update S2 src []) dst (encChunks (rest.reverse ++ x :: ys)) =
        Function.update (Function.update S src []) dst (encChunks ((x :: rest).reverse ++ ys)) := by
      funext k
      by_cases kd : k = dst
      · subst kd; simp [List.reverse_cons, List.append_assoc]
      · by_cases ks : k = src
        · subst ks; simp [kd]
        · simp [S2, S1, kd, ks]
    rw [hstk] at hrec
    have hne_src : S src ≠ [] := by simp [hsrc, encChunks]
    refine (eval_whileNonEmpty_cons hne_src (hp.seq hm) hrec).mono ?_
    simp only [encChunks, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
    omega

private def pPrependNat (unStk binStk tmpStk outStk : FK) : Prog :=
  Prog.seq (.push outStk .comma) (Prog.seq (pU2B unStk binStk tmpStk) (Prog.seq (pMove binStk tmpStk) (pMove tmpStk outStk)))

private lemma eval_prependNat (unStk binStk tmpStk outStk : FK)
    (h12 : unStk ≠ binStk) (h13 : unStk ≠ tmpStk) (h14 : unStk ≠ outStk)
    (h23 : binStk ≠ tmpStk) (h24 : binStk ≠ outStk) (h34 : tmpStk ≠ outStk)
    (k : ℕ) (S : FK → List Alphabet)
    (hu : S unStk = un k) (hb : S binStk = []) (ht : S tmpStk = []) :
    EvalLe (pPrependNat unStk binStk tmpStk outStk) S
      (Function.update (Function.update S unStk []) outStk (encodeNat k ++ S outStk))
      (k * (5 * k + 14) + 6) := by
  let S1 := Function.update S outStk (.comma :: S outStk)
  have h1 : EvalLe (.push outStk .comma) S S1 1 := eval_push outStk .comma S
  have h2 := eval_u2b unStk binStk tmpStk h12 h13 h23 k 0 S1
    (by simp [S1, h14, hu, un]) (by simp [S1, h24, hb, natBits, encodeNat_bits_zero])
    (by simp [S1, h34, ht])
  let S2 := Function.update (Function.update S1 unStk []) binStk (natBits (0 + k))
  have h3 := eval_move binStk tmpStk h23 S2
  let S3 := Function.update (Function.update S2 binStk []) tmpStk ((S2 binStk).reverse ++ S2 tmpStk)
  have h4 := eval_move tmpStk outStk h34 S3
  let S4 := Function.update (Function.update S3 tmpStk []) outStk ((S3 tmpStk).reverse ++ S3 outStk)
  have hS4 : S4 = Function.update (Function.update S unStk []) outStk (encodeNat k ++ S outStk) := by
    funext z
    by_cases z4 : z = outStk
    · subst z4
      simp [S4, S3, S2, S1, ht, h34, h34.symm, h24, h24.symm, h14, h14.symm,
        h23, h23.symm, h13, h13.symm, h12, h12.symm, encodeNat_eq_natBits]
    · by_cases z1 : z = unStk
      · subst z1; simp [S4, S3, S2, S1, z4, h12, h13]
      · by_cases z3 : z = tmpStk
        · subst z3; simp [S4, S3, S2, S1, z4, z1, ht]
        · by_cases z2 : z = binStk
          · subst z2; simp [S4, S3, S2, S1, z4, z1, z3, hb]
          · simp [S4, S3, S2, S1, z4, z1, z3, z2]
  change EvalLe (pMove tmpStk outStk) S3 S4 _ at h4
  rw [hS4] at h4
  have hlen2 : (S2 binStk).length ≤ k := by simpa [S2] using natBits_length_le_succ k
  have hlen3 : (S3 tmpStk).length ≤ k := by
    simp only [S3, Function.update_self, List.length_append, List.length_reverse]
    have ht2 : S2 tmpStk = [] := by simp [S2, S1, h23.symm, h13.symm, h34, ht]
    rw [ht2]; simpa using hlen2
  refine (h1.seq (h2.seq (h3.seq h4))).mono ?_
  nlinarith

private def pGetOptArr (arr idx dst tA tB : FK) : Prog :=
  Prog.seq (pSkipKCommas idx tA arr tB) (Prog.seq (pCopyUntil .comma arr dst tB) (Prog.seq (pMove tB arr) (pMove tA idx)))

private lemma eval_getOptArr {n : ℕ} (arr idx dst tA tB : FK)
    (h12 : arr ≠ idx) (h13 : arr ≠ dst) (h14 : arr ≠ tA) (h15 : arr ≠ tB)
    (h23 : idx ≠ dst) (h24 : idx ≠ tA) (h25 : idx ≠ tB)
    (h34 : dst ≠ tA) (h35 : dst ≠ tB) (h45 : tA ≠ tB)
    (f : Fin n → Option (Fin n)) (u : Fin n) (S : FK → List Alphabet)
    (harr : S arr = encOptArr f) (hidx : S idx = un u.val)
    (hdst : S dst = []) (htA : S tA = []) (htB : S tB = []) :
    EvalLe (pGetOptArr arr idx dst tA tB) S
      (Function.update S dst (encOptVal (f u)))
      (4 * n * (n + 2) + 8 * n + 10) := by
  let chunks : List (List Alphabet) := List.ofFn fun i : Fin u.val => encOptPre (f ⟨i.val, by omega⟩)
  let suf : List Alphabet :=
    (List.ofFn fun i : Fin (n - u.val - 1) => encOpt (f ⟨u.val + 1 + i.val, by omega⟩)).flatten
  have hchunks_map : chunks.map (· ++ [.comma]) =
      List.ofFn fun i : Fin u.val => encOpt (f ⟨i.val, by omega⟩) := by
    simp [chunks, List.map_ofFn, Function.comp_def, encOpt_eq_pre]
  have hchunks_len : chunks.length = u.val := by simp [chunks]
  have hnc : ∀ p ∈ chunks, .comma ∉ p := by
    intro p hp
    simp only [chunks, List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    exact encOptPre_no_comma _
  have hsplit := encOptArr_split f u
  have hsrc0 : S arr = (chunks.map (· ++ [.comma])).flatten ++ (encOpt (f u) ++ suf) := by
    rw [harr, hsplit, hchunks_map, List.append_assoc]
  have h1 := eval_skipKCommas idx tA arr tB h24 h12.symm h25 h14.symm h45 h15
    chunks hnc (encOpt (f u) ++ suf) S (by rw [hidx, hchunks_len]) hsrc0
  let S1 := Function.update (Function.update (Function.update (Function.update S idx [])
    tA (un chunks.length ++ S tA)) arr (encOpt (f u) ++ suf))
    tB ((chunks.map (· ++ [.comma])).flatten.reverse ++ S tB)
  have hsrc1 : S1 arr = encOptPre (f u) ++ .comma :: suf := by
    simp [S1, h15, encOpt_eq_pre]
  have h2 := eval_copyUntil .comma arr dst tB h13 h15 h35 S1 (encOptPre (f u)) suf
    (encOptPre_no_comma (f u)) hsrc1
  let S2 := Function.update (Function.update (Function.update S1 arr suf)
    dst ((encOptPre (f u)).reverse ++ S1 dst)) tB (.comma :: (encOptPre (f u)).reverse ++ S1 tB)
  have h3 := eval_move tB arr h15.symm S2
  let S3 := Function.update (Function.update S2 tB []) arr ((S2 tB).reverse ++ S2 arr)
  have h4 := eval_move tA idx h24.symm S3
  let S4 := Function.update (Function.update S3 tA []) idx ((S3 tA).reverse ++ S3 idx)
  have hS4 : S4 = Function.update S dst (encOptVal (f u)) := by
    funext z
    by_cases z3 : z = dst
    · subst z3
      simp [S4, S3, S2, S1, hdst, h34, h23.symm, h13.symm, h35, encOptPre_reverse]
    · by_cases z2 : z = idx
      · subst z2
        simp [S4, S3, S2, S1, z3, hidx, htA, h24, h25, h12, h12.symm, h14, h14.symm,
          h34, h34.symm, h45, h45.symm, hchunks_len, un_reverse]
      · by_cases z4 : z = tA
        · subst z4; simp [S4, S3, S2, S1, z3, z2, htA]
        · by_cases z1 : z = arr
          · subst z1
            simp [S4, S3, S2, S1, z3, z2, z4, harr, htB, hsplit, hchunks_map, encOpt_eq_pre,
              suf, h15, h15.symm, h35, h35.symm, List.reverse_append, List.append_assoc]
          · by_cases z5 : z = tB
            · subst z5; simp [S4, S3, S2, S1, z3, z2, z4, z1, htB]
            · simp [S4, S3, S2, S1, z3, z2, z4, z1, z5]
  change EvalLe (pMove tA idx) S3 S4 _ at h4
  rw [hS4] at h4
  have htot_len : (chunks.map (· ++ [.comma])).flatten.length + (encOptPre (f u)).length + 1 ≤
      (encOptArr f).length := by
    rw [hsplit, hchunks_map, encOpt_eq_pre]
    simp
  have harr_le := encOptArr_length_le f
  have htB_len : (S2 tB).length ≤ n * (n + 2) := by
    simp only [S2, S1, Function.update_self, htB, List.append_nil, List.length_cons,
      List.length_append, List.length_reverse]
    omega
  have htA_len : (S3 tA).length = u.val := by
    simp [S3, S2, S1, htA, h45, h14.symm, h34.symm, hchunks_len, un]
  refine (h1.seq (h2.seq (h3.seq h4))).mono ?_
  rw [htA_len, hchunks_len]
  have hu_lt := u.isLt
  nlinarith

private def pSetOptArr (arr idx valStk tA tB : FK) : Prog :=
  Prog.seq (pSkipKCommas idx tA arr tB) (Prog.seq (pSkipUntil .comma arr) (Prog.seq (.push arr .comma) (Prog.seq (pMove valStk arr) (Prog.seq (pMove tB arr) (pMove tA idx)))))

private lemma eval_setOptArr {n : ℕ} (arr idx valStk tA tB : FK)
    (h12 : arr ≠ idx) (h13 : arr ≠ valStk) (h14 : arr ≠ tA) (h15 : arr ≠ tB)
    (h23 : idx ≠ valStk) (h24 : idx ≠ tA) (h25 : idx ≠ tB)
    (h34 : valStk ≠ tA) (h35 : valStk ≠ tB) (h45 : tA ≠ tB)
    (f : Fin n → Option (Fin n)) (u : Fin n) (val : Option (Fin n)) (S : FK → List Alphabet)
    (harr : S arr = encOptArr f) (hidx : S idx = un u.val)
    (hval : S valStk = encOptVal val) (htA : S tA = []) (htB : S tB = []) :
    EvalLe (pSetOptArr arr idx valStk tA tB) S
      (Function.update (Function.update S arr (encOptArr (Function.update f u val))) valStk [])
      (4 * n * (n + 2) + 10 * n + 14) := by
  let chunks : List (List Alphabet) := List.ofFn fun i : Fin u.val => encOptPre (f ⟨i.val, by omega⟩)
  let suf : List Alphabet :=
    (List.ofFn fun i : Fin (n - u.val - 1) => encOpt (f ⟨u.val + 1 + i.val, by omega⟩)).flatten
  have hchunks_map : chunks.map (· ++ [.comma]) =
      List.ofFn fun i : Fin u.val => encOpt (f ⟨i.val, by omega⟩) := by
    simp [chunks, List.map_ofFn, Function.comp_def, encOpt_eq_pre]
  have hchunks_len : chunks.length = u.val := by simp [chunks]
  have hnc : ∀ p ∈ chunks, .comma ∉ p := by
    intro p hp
    simp only [chunks, List.mem_ofFn] at hp
    obtain ⟨i, rfl⟩ := hp
    exact encOptPre_no_comma _
  have hsplit := encOptArr_split f u
  have husplit := encOptArr_update_split f u val
  have hsrc0 : S arr = (chunks.map (· ++ [.comma])).flatten ++ (encOpt (f u) ++ suf) := by
    rw [harr, hsplit, hchunks_map, List.append_assoc]
  have h1 := eval_skipKCommas idx tA arr tB h24 h12.symm h25 h14.symm h45 h15
    chunks hnc (encOpt (f u) ++ suf) S (by rw [hidx, hchunks_len]) hsrc0
  let S1 := Function.update (Function.update (Function.update (Function.update S idx [])
    tA (un chunks.length ++ S tA)) arr (encOpt (f u) ++ suf))
    tB ((chunks.map (· ++ [.comma])).flatten.reverse ++ S tB)
  have h2 := eval_skipUntil .comma arr S1 (encOptPre (f u)) suf (encOptPre_no_comma (f u))
    (by simp [S1, h15, encOpt_eq_pre])
  let S2 := Function.update S1 arr suf
  have h3 : EvalLe (.push arr .comma) S2 (Function.update S2 arr (.comma :: S2 arr)) 1 :=
    eval_push arr .comma S2
  let S3 := Function.update S2 arr (.comma :: S2 arr)
  have h4 := eval_move valStk arr h13.symm S3
  let S4 := Function.update (Function.update S3 valStk []) arr ((S3 valStk).reverse ++ S3 arr)
  have h5 := eval_move tB arr h15.symm S4
  let S5 := Function.update (Function.update S4 tB []) arr ((S4 tB).reverse ++ S4 arr)
  have h6 := eval_move tA idx h24.symm S5
  let S6 := Function.update (Function.update S5 tA []) idx ((S5 tA).reverse ++ S5 idx)
  have hS6 : S6 = Function.update (Function.update S arr (encOptArr (Function.update f u val))) valStk [] := by
    funext z
    by_cases z3 : z = valStk
    · subst z3; simp [S6, S5, S4, S3, S2, S1, h23.symm, h34, h13.symm, h35]
    · by_cases z1 : z = arr
      · subst z1
        simp [S6, S5, S4, S3, S2, S1, z3, h12, h13, h13.symm, h14, h15, h15.symm, hval, htB,
          husplit, hchunks_map, encOptVal_reverse, encOpt_eq_pre, suf, h23, h23.symm, h34, h35,
          h35.symm, List.append_assoc]
      · by_cases z2 : z = idx
        · subst z2
          simp [S6, S5, S4, S3, S2, S1, z3, z1, hidx, htA, h24, h25, h45, h45.symm, h14, h14.symm,
            h34, h34.symm, hchunks_len, un_reverse]
        · by_cases z4 : z = tA
          · subst z4; simp [S6, S5, S4, S3, S2, S1, z3, z1, z2, htA]
          · by_cases z5 : z = tB
            · subst z5; simp [S6, S5, S4, S3, S2, S1, z3, z1, z2, z4, htB]
            · simp [S6, S5, S4, S3, S2, S1, z3, z1, z2, z4, z5]
  change EvalLe (pMove tA idx) S5 S6 _ at h6
  rw [hS6] at h6
  have htot_len : (chunks.map (· ++ [.comma])).flatten.length + (encOptPre (f u)).length + 1 ≤
      (encOptArr f).length := by
    rw [hsplit, hchunks_map, encOpt_eq_pre]; simp
  have harr_le := encOptArr_length_le f
  have hval_len : (S3 valStk).length ≤ n + 1 := by
    simp only [S3, S2, S1, Function.update_of_ne h13.symm, Function.update_of_ne h35,
      Function.update_of_ne h34, Function.update_of_ne h23.symm, hval]
    cases val with
    | none => simp [encOptVal]
    | some p => simp only [encOptVal, un, List.length_cons, List.length_replicate]; omega
  have htB_len : (S4 tB).length ≤ n * (n + 2) := by
    simp only [S4, S3, S2, S1, Function.update_of_ne h15.symm, Function.update_of_ne h35.symm,
      Function.update_self, htB, List.append_nil, List.length_reverse]
    omega
  have htA_len : (S5 tA).length = u.val := by
    simp [S5, S4, S3, S2, S1, htA, h14.symm, h45, h34.symm, hchunks_len, un]
  refine (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6))))).mono ?_
  rw [htA_len, hchunks_len]
  have hu_lt := u.isLt
  nlinarith

private def pSetDoneTrue (doneStk idx tA tB : FK) : Prog :=
  Prog.seq (pPopN idx tA doneStk tB) (Prog.seq (.pop doneStk) (Prog.seq (.push doneStk (.bit true)) (Prog.seq (pMove tB doneStk) (pMove tA idx))))

private lemma eval_setDoneTrue {n : ℕ} (doneStk idx tA tB : FK)
    (h12 : doneStk ≠ idx) (h13 : doneStk ≠ tA) (h14 : doneStk ≠ tB)
    (h23 : idx ≠ tA) (h24 : idx ≠ tB) (h34 : tA ≠ tB)
    (done : Fin n → Bool) (u : Fin n) (S : FK → List Alphabet)
    (hd : S doneStk = encDone done) (hidx : S idx = un u.val) (htA : S tA = []) (htB : S tB = []) :
    EvalLe (pSetDoneTrue doneStk idx tA tB) S
      (Function.update S doneStk (encDone (Function.update done u true)))
      (7 * n + 8) := by
  let pre := List.ofFn fun i : Fin u.val => Computability.Γ'.bit (done ⟨i.val, by omega⟩)
  let suf := List.ofFn fun i : Fin (n - u.val - 1) => Computability.Γ'.bit (done ⟨u.val + 1 + i.val, by omega⟩)
  have hsp : S doneStk = pre ++ .bit (done u) :: suf := by rw [hd]; exact encDone_split done u
  have h1 := eval_popN idx tA doneStk tB h23 h12.symm h24 h13.symm h34 h14 S
    pre (.bit (done u) :: suf) (by simp [hidx, un, pre]) hsp
  let S1 := Function.update (Function.update (Function.update (Function.update S idx [])
    tA ((S idx).reverse ++ S tA)) doneStk (.bit (done u) :: suf)) tB (pre.reverse ++ S tB)
  let S2 := Function.update S1 doneStk suf
  have h2 : EvalLe (.pop doneStk) S1 S2 1 := by simpa [S2, S1, h14] using eval_pop doneStk S1
  let S3 := Function.update S2 doneStk (.bit true :: S2 doneStk)
  have h3 : EvalLe (.push doneStk (.bit true)) S2 S3 1 := eval_push doneStk (.bit true) S2
  have h4 := eval_move tB doneStk h14.symm S3
  let S4 := Function.update (Function.update S3 tB []) doneStk ((S3 tB).reverse ++ S3 doneStk)
  have h5 := eval_move tA idx h23.symm S4
  let S5 := Function.update (Function.update S4 tA []) idx ((S4 tA).reverse ++ S4 idx)
  have hS5 : S5 = Function.update S doneStk (encDone (Function.update done u true)) := by
    funext z
    by_cases z1 : z = doneStk
    · subst z1
      simp [S5, S4, S3, S2, S1, htB, h12, h12.symm, h13, h13.symm, h14, h14.symm,
        h23, h23.symm, h24, h24.symm, h34, h34.symm, encDone_update_split, pre, suf]
    · by_cases z2 : z = idx
      · subst z2
        simp [S5, S4, S3, S2, S1, z1, hidx, htA, h12, h12.symm, h13, h13.symm, h14, h14.symm,
          h23, h23.symm, h24, h24.symm, h34, h34.symm, un_reverse]
      · by_cases z3 : z = tA
        · subst z3; simp [S5, S4, S3, S2, S1, z1, z2, htA]
        · by_cases z4 : z = tB
          · subst z4; simp [S5, S4, S3, S2, S1, z1, z2, z3, htB]
          · simp [S5, S4, S3, S2, S1, z1, z2, z3, z4]
  change EvalLe (pMove tA idx) S4 S5 _ at h5
  rw [hS5] at h5
  have hlen_pre : pre.length = u.val := by simp [pre]
  have hlen_tB : (S3 tB).length = u.val := by simp [S3, S2, S1, htB, h14.symm, pre]
  have hlen_tA : (S4 tA).length = u.val := by simp [S4, S3, S2, S1, htA, hidx, h13.symm, h34, un]
  refine (h1.seq (h2.seq (h3.seq (h4.seq h5)))).mono ?_
  rw [hlen_pre, hlen_tB, hlen_tA]
  have hu_lt := u.isLt
  omega

/-! ### Part 4: `forestProg` and Polynomial-Time Correctness -/

private lemma EvalLe.cast {p : Prog} {S S₁ S₂ : FK → List Alphabet} {b : ℕ}
    (h : EvalLe p S S₁ b) (heq : S₁ = S₂) : EvalLe p S S₂ b := heq ▸ h

private def adjRow (I : RoutingInput) (v : Fin I.order) : List Alphabet :=
  List.ofFn fun u : Fin I.order => Computability.Γ'.bit (I.adjacency v u)

private def encAdj (I : RoutingInput) : List Alphabet :=
  (List.ofFn fun v : Fin I.order => adjRow I v).flatten

private lemma encAdj_length (I : RoutingInput) : (encAdj I).length = I.order * I.order := by
  simp only [encAdj, adjRow, List.length_flatten, List.map_ofFn, Function.comp_def, List.length_ofFn,
    List.ofFn_const, List.sum_replicate, smul_eq_mul]

private def demNats {n : ℕ} (ds : List (Fin n × Fin n)) : List ℕ :=
  ds.flatMap fun d => [d.1.val, d.2.val]

private lemma demNats_flatMap_encode (I : RoutingInput) :
    (demNats I.demands).flatMap encodeNat =
      I.demands.flatMap (fun d => encodeNat d.1.val ++ encodeNat d.2.val) := by
  have haux : ∀ (ds : List (Fin I.order × Fin I.order)),
      (demNats ds).flatMap encodeNat = ds.flatMap (fun d => encodeNat d.1.val ++ encodeNat d.2.val) := by
    intro ds; induction ds with
    | nil => simp [demNats]
    | cons d ds ih => simp [demNats, ← ih, List.append_assoc]
  exact haux I.demands

private lemma encodeInput_eq (I : RoutingInput) :
    encodeInput I =
      natBits I.order ++ .comma ::
        (encAdj I ++ natBits I.demands.length ++ .comma :: (demNats I.demands).flatMap encodeNat) := by
  simp [encodeInput, encodeNat_eq_natBits, encAdj, adjRow, demNats_flatMap_encode, List.append_assoc]

/-! #### Part 4A: Phase 0 (Input Parsing) -/

private def pPhase0 : Prog :=
  Prog.seq (pMoveUntil .comma .inp .t1) (Prog.seq (pMove .t1 .u1) (Prog.seq (pB2U .u1 .t1 .nU) (Prog.seq (pCopy .nU .c1 .t1) (Prog.seq (.whileNonEmpty .c1 (Prog.seq (.pop .c1) (Prog.seq (pPopN .nU .c2 .inp .t1) (pMove .c2 .nU)))) (Prog.seq (pMove .t1 .adj) (Prog.seq (pSkipUntil .comma .inp) (Prog.seq (.whileNonEmpty .inp (Prog.seq (pMoveUntil .comma .inp .t1) (Prog.seq (pMove .t1 .u1) (Prog.seq (pB2U .u1 .t1 .u2) (Prog.seq (.push .t2 .comma) (pMove .u2 .t2)))))) (Prog.seq (pRevChunks .t2 .dem) (Prog.seq (pCopy .nU .c1 .t1) (.whileNonEmpty .c1 (Prog.seq (.pop .c1) (Prog.seq (.push .done (.bit false)) (Prog.seq (.push .par .comma) (.push .curPar .comma))))))))))))))

private lemma eval_phase0 (I : RoutingInput) :
    let n := I.order
    let m := I.demands.length
    let S0 : Stks := { inp := encodeInput I }
    let Sf : Stks :=
      { nU := un n
        adj := encAdj I
        dem := encChunks (demNats I.demands)
        done := encDone (fun _ : Fin n => false)
        par := encOptArr (fun _ : Fin n => (none : Option (Fin n)))
        curPar := encOptArr (fun _ : Fin n => (none : Option (Fin n))) }
    EvalLe pPhase0 S0.toFun Sf.toFun
      (12 * n * n + 20 * m * (n * n + 2 * n + 4) + 40 * n + 20 * (natBits m).length + 60) := by
  intro n m S0 Sf
  let rest0 := encAdj I ++ natBits m ++ .comma :: (demNats I.demands).flatMap encodeNat
  have hinp0 : S0.toFun .inp = natBits n ++ .comma :: rest0 := encodeInput_eq I
  -- 1. Parse n into nU
  let S1 : Stks := { inp := rest0, t1 := (natBits n).reverse }
  have h1 : EvalLe (pMoveUntil .comma .inp .t1) S0.toFun S1.toFun (2 * (natBits n).length + 2) :=
    (eval_moveUntil .comma .inp .t1 (by decide) S0.toFun (natBits n) rest0 (natBits_no_comma n) hinp0).cast
      (by simp [S0, S1, update_stks, Stks.set])
  let S2 : Stks := { inp := rest0, u1 := natBits n }
  have h2 : EvalLe (pMove .t1 .u1) S1.toFun S2.toFun (2 * (natBits n).length + 1) := by
    have hm := eval_move .t1 .u1 (by decide) S1.toFun
    simpa [S1] using hm.cast (by simp [S1, S2, update_stks, Stks.set])
  let S3 : Stks := { inp := rest0, nU := un n }
  have h3 : EvalLe (pB2U .u1 .t1 .nU) S2.toFun S3.toFun (n * (4 * n + 8) + 1) :=
    (eval_b2u .u1 .t1 .nU (by decide) (by decide) (by decide) n S2.toFun rfl rfl).cast
      (by simp [S2, S3, update_stks, Stks.set, un])
  -- 2. Parse n*n adjacency bits into adj
  let S4 : Stks := { inp := rest0, nU := un n, c1 := un n }
  have h4 : EvalLe (pCopy .nU .c1 .t1) S3.toFun S4.toFun (4 * n + 2) := by
    have hc := eval_copy .nU .c1 .t1 (by decide) (by decide) (by decide) S3.toFun rfl
    simpa [S3, un] using hc.cast (by simp [S3, S4, update_stks, Stks.set])
  have hAdjLoop : ∀ (k : ℕ) (pre suf : List Alphabet) (acc : List Alphabet),
      pre.length = k * n →
      let T : Stks := { inp := pre ++ suf, nU := un n, c1 := un k, t1 := acc }
      let T' : Stks := { inp := suf, nU := un n, t1 := pre.reverse ++ acc }
      EvalLe (.whileNonEmpty .c1 (Prog.seq (.pop .c1) (Prog.seq (pPopN .nU .c2 .inp .t1) (pMove .c2 .nU)))) T.toFun T'.toFun
        (k * (5 * n + 5) + 1) := by
    intro k
    induction k with
    | zero =>
      intro pre suf acc hlen
      have hpre : pre = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hpre
      exact (eval_whileNonEmpty_nil (k := .c1) rfl).mono (by simp)
    | succ k ih =>
      intro pre suf acc hlen
      let row := pre.take n
      let pre' := pre.drop n
      have hlen' : pre.length = k * n + n := by simpa [Nat.succ_mul] using hlen
      have hrow_len : row.length = n := by simp [row]; omega
      have hpre'_len : pre'.length = k * n := by simp [pre']; omega
      have hsplit : pre = row ++ pre' := (List.take_append_drop n pre).symm
      let T : Stks := { inp := pre ++ suf, nU := un n, c1 := un (k + 1), t1 := acc }
      let T1 : Stks := { inp := pre ++ suf, nU := un n, c1 := un k, t1 := acc }
      have hp : EvalLe (.pop .c1) T.toFun T1.toFun 1 :=
        (eval_pop .c1 T.toFun).cast (by simp [T, T1, update_stks, Stks.set, un])
      let T2 : Stks := { inp := pre' ++ suf, c2 := un n, c1 := un k, t1 := row.reverse ++ acc }
      have hpopN : EvalLe (pPopN .nU .c2 .inp .t1) T1.toFun T2.toFun (3 * n + 1) := by
        have h := eval_popN .nU .c2 .inp .t1 (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) T1.toFun row (pre' ++ suf)
          (by simp [T1, un, hrow_len]) (by simp [T1, hsplit])
        simpa [hrow_len] using h.cast (by simp [T1, T2, update_stks, Stks.set, un_reverse])
      let T3 : Stks := { inp := pre' ++ suf, nU := un n, c1 := un k, t1 := row.reverse ++ acc }
      have hmv : EvalLe (pMove .c2 .nU) T2.toFun T3.toFun (2 * n + 1) := by
        have h := eval_move .c2 .nU (by decide) T2.toFun
        simpa [T2, un] using h.cast (by simp [T2, T3, update_stks, Stks.set, un_reverse])
      have hrec := ih pre' suf (row.reverse ++ acc) hpre'_len
      have hT' : ({ inp := suf, nU := un n, t1 := pre'.reverse ++ (row.reverse ++ acc) } : Stks) =
          { inp := suf, nU := un n, t1 := pre.reverse ++ acc } := by
        simp [hsplit, List.append_assoc]
      rw [hT'] at hrec
      refine (eval_whileNonEmpty_cons (by simp [T, un]) (hp.seq (hpopN.seq hmv)) hrec).mono ?_
      nlinarith
  let rest1 := natBits m ++ .comma :: (demNats I.demands).flatMap encodeNat
  have h5_raw := hAdjLoop n (encAdj I) rest1 [] (encAdj_length I)
  have hrest0 : rest0 = encAdj I ++ rest1 := by simp [rest0, rest1, List.append_assoc]
  let S5 : Stks := { inp := rest1, nU := un n, t1 := (encAdj I).reverse }
  have h5 : EvalLe (.whileNonEmpty .c1 (Prog.seq (.pop .c1) (Prog.seq (pPopN .nU .c2 .inp .t1) (pMove .c2 .nU))))
      S4.toFun S5.toFun (n * (5 * n + 5) + 1) := by
    simpa [S4, S5, hrest0] using h5_raw
  let S6 : Stks := { inp := rest1, nU := un n, adj := encAdj I }
  have h6 : EvalLe (pMove .t1 .adj) S5.toFun S6.toFun (2 * (n * n) + 1) := by
    have h := eval_move .t1 .adj (by decide) S5.toFun
    simpa [S5, encAdj_length] using h.cast (by simp [S5, S6, update_stks, Stks.set])
  -- 3. Skip demands.length
  let S7 : Stks := { inp := (demNats I.demands).flatMap encodeNat, nU := un n, adj := encAdj I }
  have h7 : EvalLe (pSkipUntil .comma .inp) S6.toFun S7.toFun (2 * (natBits m).length + 2) :=
    (eval_skipUntil .comma .inp S6.toFun (natBits m) ((demNats I.demands).flatMap encodeNat)
      (natBits_no_comma m) rfl).cast (by simp [S6, S7, update_stks, Stks.set])
  -- 4. Convert demand endpoints to unary chunks
  have hDemLoop : ∀ (xs ys : List ℕ), (∀ x ∈ xs, x ≤ n) →
      let T : Stks := { inp := xs.flatMap encodeNat, nU := un n, adj := encAdj I, t2 := encChunks ys }
      let T' : Stks := { nU := un n, adj := encAdj I, t2 := encChunks (xs.reverse ++ ys) }
      EvalLe (.whileNonEmpty .inp (Prog.seq (pMoveUntil .comma .inp .t1) (Prog.seq (pMove .t1 .u1) (Prog.seq (pB2U .u1 .t1 .u2) (Prog.seq (.push .t2 .comma) (pMove .u2 .t2))))))
        T.toFun T'.toFun (xs.length * (4 * n * n + 14 * n + 10) + 1) := by
    intro xs
    induction xs with
    | nil =>
      intro ys _
      exact (eval_whileNonEmpty_nil (k := .inp) rfl).mono (by simp)
    | cons x rest ih =>
      intro ys hxle
      have hx : x ≤ n := hxle x List.mem_cons_self
      let T : Stks := { inp := (x :: rest).flatMap encodeNat, nU := un n, adj := encAdj I, t2 := encChunks ys }
      have htinp : T.toFun .inp = natBits x ++ .comma :: rest.flatMap encodeNat := by
        simp [T, Stks.toFun, encodeNat_eq_natBits]
      let T1 : Stks := { inp := rest.flatMap encodeNat, nU := un n, adj := encAdj I, t1 := (natBits x).reverse, t2 := encChunks ys }
      have he1 : EvalLe (pMoveUntil .comma .inp .t1) T.toFun T1.toFun (2 * (natBits x).length + 2) :=
        (eval_moveUntil .comma .inp .t1 (by decide) T.toFun (natBits x) (rest.flatMap encodeNat)
          (natBits_no_comma x) htinp).cast (by simp [T, T1, update_stks, Stks.set])
      let T2 : Stks := { inp := rest.flatMap encodeNat, nU := un n, adj := encAdj I, u1 := natBits x, t2 := encChunks ys }
      have he2 : EvalLe (pMove .t1 .u1) T1.toFun T2.toFun (2 * (natBits x).length + 1) := by
        have h := eval_move .t1 .u1 (by decide) T1.toFun
        simpa [T1] using h.cast (by simp [T1, T2, update_stks, Stks.set])
      let T3 : Stks := { inp := rest.flatMap encodeNat, nU := un n, adj := encAdj I, u2 := un x, t2 := encChunks ys }
      have he3 : EvalLe (pB2U .u1 .t1 .u2) T2.toFun T3.toFun (x * (4 * x + 8) + 1) :=
        (eval_b2u .u1 .t1 .u2 (by decide) (by decide) (by decide) x T2.toFun rfl rfl).cast
          (by simp [T2, T3, update_stks, Stks.set, un])
      let T4 : Stks := { inp := rest.flatMap encodeNat, nU := un n, adj := encAdj I, u2 := un x, t2 := .comma :: encChunks ys }
      have he4 : EvalLe (.push .t2 .comma) T3.toFun T4.toFun 1 :=
        (eval_push .t2 .comma T3.toFun).cast (by simp [T3, T4, update_stks, Stks.set])
      let T5 : Stks := { inp := rest.flatMap encodeNat, nU := un n, adj := encAdj I, t2 := encChunks (x :: ys) }
      have he5 : EvalLe (pMove .u2 .t2) T4.toFun T5.toFun (2 * x + 1) := by
        have h := eval_move .u2 .t2 (by decide) T4.toFun
        simpa [T4, un] using h.cast (by simp [T4, T5, update_stks, Stks.set, encChunks, un_reverse])
      have hrec := ih (x :: ys) (fun z hz => hxle z (List.mem_cons_of_mem x hz))
      have hT' : ({ nU := un n, adj := encAdj I, t2 := encChunks (rest.reverse ++ x :: ys) } : Stks) =
          { nU := un n, adj := encAdj I, t2 := encChunks ((x :: rest).reverse ++ ys) } := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hT'] at hrec
      have hne : T.toFun .inp ≠ [] := by rw [htinp]; cases natBits x <;> simp
      have hnb : (natBits x).length ≤ x := natBits_length_le_succ x
      refine (eval_whileNonEmpty_cons hne (he1.seq (he2.seq (he3.seq (he4.seq he5)))) hrec).mono ?_
      simp only [List.length_cons]
      nlinarith
  have hdem_le : ∀ x ∈ demNats I.demands, x ≤ n := by
    intro x hx
    simp only [demNats, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨d, _, rfl | rfl⟩ := hx
    · exact le_of_lt d.1.isLt
    · exact le_of_lt d.2.isLt
  have hdem_len : (demNats I.demands).length = 2 * m := by
    have haux : ∀ (ds : List (Fin I.order × Fin I.order)), (demNats ds).length = 2 * ds.length := by
      intro ds; induction ds with
      | nil => simp [demNats]
      | cons d ds ih => simp [demNats, Nat.mul_succ]; omega
    exact haux I.demands
  let S8 : Stks := { nU := un n, adj := encAdj I, t2 := encChunks (demNats I.demands).reverse }
  have h8 : EvalLe (.whileNonEmpty .inp (Prog.seq (pMoveUntil .comma .inp .t1) (Prog.seq (pMove .t1 .u1) (Prog.seq (pB2U .u1 .t1 .u2) (Prog.seq (.push .t2 .comma) (pMove .u2 .t2)))))) S7.toFun S8.toFun (2 * m * (4 * n * n + 14 * n + 10) + 1) := by
    simpa [S7, S8, hdem_len, encChunks] using hDemLoop (demNats I.demands) [] hdem_le
  let S9 : Stks := { nU := un n, adj := encAdj I, dem := encChunks (demNats I.demands) }
  have h9_len : (encChunks (demNats I.demands).reverse).length ≤ 2 * m * (n + 1) := by
    have haux : ∀ (xs : List ℕ), (∀ x ∈ xs, x ≤ n) → (encChunks xs).length ≤ xs.length * (n + 1) := by
      intro xs
      induction xs with
      | nil => intro _; simp [encChunks]
      | cons a as ih =>
        intro hle
        have hsp : encChunks (a :: as) = (un a ++ [.comma]) ++ encChunks as := by simp [encChunks]
        rw [hsp, List.length_append]
        simp only [List.length_append, List.length_singleton, un, List.length_replicate, List.length_cons, List.length_nil]
        rw [Nat.add_mul, one_mul]
        have ha := hle a List.mem_cons_self
        have has := ih (fun z hz => hle z (List.mem_cons_of_mem a hz))
        omega
    have h1 := haux (demNats I.demands).reverse (fun x hx => hdem_le x (List.mem_reverse.mp hx))
    simpa [hdem_len] using h1
  have h9 : EvalLe (pRevChunks .t2 .dem) S8.toFun S9.toFun (4 * m * (n + 1) + 6 * m + 1) := by
    have h := eval_revChunks .t2 .dem (by decide) (demNats I.demands).reverse [] S8.toFun rfl rfl
    refine (h.cast (by simp [S8, S9])).mono ?_
    simp only [List.length_reverse, hdem_len]
    linarith [h9_len]
  -- 5. Initialize done, par, curPar
  let S10 : Stks := { nU := un n, adj := encAdj I, dem := encChunks (demNats I.demands), c1 := un n }
  have h10 : EvalLe (pCopy .nU .c1 .t1) S9.toFun S10.toFun (4 * n + 2) := by
    have h := eval_copy .nU .c1 .t1 (by decide) (by decide) (by decide) S9.toFun rfl
    simpa [S9, un] using h.cast (by simp [S9, S10, update_stks, Stks.set])
  have hInitLoop : ∀ (k : ℕ) (ds ps cs : List Alphabet),
      let T : Stks := { nU := un n, adj := encAdj I, dem := encChunks (demNats I.demands), c1 := un k, done := ds, par := ps, curPar := cs }
      let T' : Stks := { nU := un n, adj := encAdj I, dem := encChunks (demNats I.demands), done := List.replicate k (.bit false) ++ ds, par := List.replicate k .comma ++ ps, curPar := List.replicate k .comma ++ cs }
      EvalLe (.whileNonEmpty .c1 (Prog.seq (.pop .c1) (Prog.seq (.push .done (.bit false)) (Prog.seq (.push .par .comma) (.push .curPar .comma)))))
        T.toFun T'.toFun (5 * k + 1) := by
    intro k
    induction k with
    | zero =>
      intro ds ps cs
      exact (eval_whileNonEmpty_nil (k := .c1) rfl).mono (by simp)
    | succ k ih =>
      intro ds ps cs
      let T : Stks := { nU := un n, adj := encAdj I, dem := encChunks (demNats I.demands), c1 := un (k + 1), done := ds, par := ps, curPar := cs }
      let T1 : Stks := { T with c1 := un k }
      have e1 : EvalLe (.pop .c1) T.toFun T1.toFun 1 :=
        (eval_pop .c1 T.toFun).cast (by simp [T, T1, update_stks, Stks.set, un])
      let T2 : Stks := { T1 with done := .bit false :: ds }
      have e2 : EvalLe (.push .done (.bit false)) T1.toFun T2.toFun 1 :=
        (eval_push .done (.bit false) T1.toFun).cast (by simp [T, T1, T2])
      let T3 : Stks := { T2 with par := .comma :: ps }
      have e3 : EvalLe (.push .par .comma) T2.toFun T3.toFun 1 :=
        (eval_push .par .comma T2.toFun).cast (by simp [T, T1, T2, T3])
      let T4 : Stks := { T3 with curPar := .comma :: cs }
      have e4 : EvalLe (.push .curPar .comma) T3.toFun T4.toFun 1 :=
        (eval_push .curPar .comma T3.toFun).cast (by simp [T, T1, T2, T3, T4])
      have hrec := ih (.bit false :: ds) (.comma :: ps) (.comma :: cs)
      have hT' : ({ nU := un n, adj := encAdj I, dem := encChunks (demNats I.demands), done := List.replicate k (.bit false) ++ .bit false :: ds, par := List.replicate k .comma ++ .comma :: ps, curPar := List.replicate k .comma ++ .comma :: cs } : Stks) =
          { nU := un n, adj := encAdj I, dem := encChunks (demNats I.demands), done := List.replicate (k + 1) (.bit false) ++ ds, par := List.replicate (k + 1) .comma ++ ps, curPar := List.replicate (k + 1) .comma ++ cs } := by
        simp [List.replicate_succ']
      rw [hT'] at hrec
      exact (eval_whileNonEmpty_cons (by simp [T, un]) (e1.seq (e2.seq (e3.seq e4))) hrec).mono (by omega)
  have hdone0 : List.replicate n (.bit false) = encDone (fun _ : Fin n => false) := by
    simp [encDone, List.ofFn_const]
  have hpar0 : List.replicate n .comma = encOptArr (fun _ : Fin n => (none : Option (Fin n))) := by
    simp [encOptArr, encOpt, List.ofFn_const]
  have h11 : EvalLe (.whileNonEmpty .c1 (Prog.seq (.pop .c1) (Prog.seq (.push .done (.bit false)) (Prog.seq (.push .par .comma) (.push .curPar .comma))))) S10.toFun Sf.toFun (5 * n + 1) := by
    simpa [S10, Sf, hdone0, hpar0] using hInitLoop n [] [] []
  have hnb_n : (natBits n).length ≤ n := natBits_length_le_succ n
  refine (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq (h7.seq (h8.seq (h9.seq (h10.seq h11)))))))))).mono ?_
  nlinarith

/-! #### Part 4B: Phase 1 (Leaf Peeling) -/

private def pNbrScan : Prog :=
  Prog.seq (.push .flg (.bit true)) (Prog.seq (.whileNonEmpty .done (Prog.seq (.ifHead .done (.bit false) (
      .ifHead .adj (.bit true) (
        .ifEmpty .flg .noop (
          .ifEmpty .u2 (Prog.seq (pCopy .u1 .u2 .t3) (.push .u2 (.bit true))) (.pop .flg)
        )
      ) .noop
    ) .noop) (Prog.seq (.move1 .done .t1) (Prog.seq (.move1 .adj .t2) (.push .u1 .blank))))) (Prog.seq (pMove .t1 .done) (pDrain .u1)))

private def pFindLeaf : Prog :=
  Prog.seq (pCopy .done .c2 .t1) (Prog.seq (.whileNonEmpty .c2 (
    .ifHead .c2 (.bit true) (Prog.seq (.pop .c2) (Prog.seq (pPopN .nU .t1 .adj .t2) (Prog.seq (pMove .t1 .nU) (.push .vCur .blank)))) (Prog.seq (.pop .c2) (Prog.seq (pNbrScan) (.ifEmpty .flg (Prog.seq (pDrain .u2) (.push .vCur .blank)) (pDrain .c2))))
  )) (pMove .t2 .adj))

private def pPeelLoop : Prog :=
  Prog.seq (.push .flg (.bit true)) (Prog.seq (pCopy .nU .c1 .t1) (.whileNonEmpty .c1 (Prog.seq (.pop .c1) (.ifEmpty .flg .noop (Prog.seq (.pop .flg) (Prog.seq (pFindLeaf) (.ifEmpty .flg (pDrain .vCur) (Prog.seq (pSetDoneTrue .done .vCur .t1 .t2) (Prog.seq (pSetOptArr .par .vCur .u2 .t1 .t2) (Prog.seq (.push .ord .comma) (pMove .vCur .ord)))))))))))

private lemma finRange_drop_eq {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (List.finRange n).drop k = List.ofFn fun i : Fin (n - k) => (⟨k + i.val, by omega⟩ : Fin n) := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_drop, List.getElem_finRange, List.getElem_ofFn]
    rfl

private lemma eval_nbrScan (I : RoutingInput) (done : Fin I.order → Bool) (v : Fin I.order)
    (adjRest t2Init : List Alphabet) (S : Stks)
    (hdone : S.done = encDone done)
    (hadj : S.adj = adjRow I v ++ adjRest)
    (ht2 : S.t2 = t2Init)
    (hu1 : S.u1 = []) (hu2 : S.u2 = []) (ht1 : S.t1 = []) (ht3 : S.t3 = []) (hflg : S.flg = []) :
    ∃ u2End : List Alphabet,
      u2End.length ≤ I.order + 1 ∧
      (∀ p, nbrScan I done v = some p → u2End = encOptVal p) ∧
      EvalLe pNbrScan S.toFun
        { S with adj := adjRest, t2 := (adjRow I v).reverse ++ t2Init, u2 := u2End, flg := if (nbrScan I done v).isSome then [.bit true] else [] }.toFun
        (I.order * (4 * I.order + 16) + 6) := by
  let n := I.order
  let S0 : Stks := { S with flg := [.bit true] }
  have hp0 : EvalLe (.push .flg (.bit true)) S.toFun S0.toFun 1 :=
    (eval_push .flg (.bit true) S.toFun).cast (by simp [S0, hflg, update_stks, Stks.set])
  have hloop : ∀ (rem : ℕ) (hrem : rem ≤ n) (cur : Option (Option (Fin n)))
      (u2Cur : List Alphabet) (t1Cur t2Cur : List Alphabet),
      u2Cur.length ≤ n + 1 →
      (∀ o, cur = some o → u2Cur = encOptVal o) →
      let k := n - rem
      let dSuf := List.ofFn fun i : Fin rem => Computability.Γ'.bit (done ⟨k + i.val, by omega⟩)
      let aSuf := List.ofFn fun i : Fin rem => Computability.Γ'.bit (I.adjacency v ⟨k + i.val, by omega⟩)
      let T : Stks := { S with done := dSuf, adj := aSuf ++ adjRest, u1 := un k, u2 := u2Cur, t1 := t1Cur, t2 := t2Cur, flg := if cur.isSome then [.bit true] else [] }
      let res := nbrScanAux I done v ((List.finRange n).drop k) cur
      ∃ u2End : List Alphabet,
        u2End.length ≤ n + 1 ∧
        (∀ p, res = some p → u2End = encOptVal p) ∧
        EvalLe (.whileNonEmpty .done (Prog.seq (.ifHead .done (.bit false) (.ifHead .adj (.bit true)
            (.ifEmpty .flg .noop (.ifEmpty .u2 (Prog.seq (pCopy .u1 .u2 .t3) (.push .u2 (.bit true))) (.pop .flg))) .noop) .noop) (Prog.seq (.move1 .done .t1) (Prog.seq (.move1 .adj .t2) (.push .u1 .blank)))))
          T.toFun
          { S with done := [], adj := adjRest, u1 := un n, u2 := u2End, t1 := dSuf.reverse ++ t1Cur, t2 := aSuf.reverse ++ t2Cur, flg := if res.isSome then [.bit true] else [] }.toFun
          (rem * (4 * n + 12) + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro _ cur u2Cur t1Cur t2Cur hu2len hcur
      have hdrop : (List.finRange n).drop n = [] := by simp
      refine ⟨u2Cur, hu2len, fun p hp => ?_, ?_⟩
      · simp only [Nat.sub_zero, hdrop, nbrScanAux] at hp
        exact hcur p hp
      · simp only [Nat.sub_zero, hdrop, nbrScanAux, List.ofFn_zero, List.nil_append, List.reverse_nil, zero_mul, Nat.zero_add]
        exact eval_whileNonEmpty_nil (k := .done) rfl
    | succ rem ih =>
      intro hrem cur u2Cur t1Cur t2Cur hu2len hcur
      let k := n - (rem + 1)
      let u : Fin n := ⟨k, by omega⟩
      have hk_add : k + 1 = n - rem := by omega
      have hdrop_eq : (List.finRange n).drop k = u :: (List.finRange n).drop (n - rem) := by
        rw [finRange_drop_eq k (by omega), finRange_drop_eq (n - rem) (by omega)]
        have hrem_eq : n - k = rem + 1 := by omega
        have hrem2 : n - (n - rem) = rem := by omega
        apply List.ext_getElem
        · simp [hrem_eq, hrem2]
        · intro i hi1 hi2
          cases i with
          | zero => simp [u]
          | succ j =>
            simp only [List.getElem_ofFn, List.getElem_cons_succ]
            apply Fin.ext; dsimp only; omega
      let dSuf := List.ofFn fun i : Fin (rem + 1) => Computability.Γ'.bit (done ⟨k + i.val, by omega⟩)
      let dSuf' := List.ofFn fun i : Fin rem => Computability.Γ'.bit (done ⟨(n - rem) + i.val, by omega⟩)
      let aSuf := List.ofFn fun i : Fin (rem + 1) => Computability.Γ'.bit (I.adjacency v ⟨k + i.val, by omega⟩)
      let aSuf' := List.ofFn fun i : Fin rem => Computability.Γ'.bit (I.adjacency v ⟨(n - rem) + i.val, by omega⟩)
      have hd_cons : dSuf = .bit (done u) :: dSuf' := by
        simp only [dSuf, dSuf', List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ, u]
        congr 1; apply List.ext_getElem (by simp)
        intro i hi1 _; simp only [List.getElem_ofFn]; congr 2; apply Fin.ext; dsimp only; omega
      have ha_cons : aSuf = .bit (I.adjacency v u) :: aSuf' := by
        simp only [aSuf, aSuf', List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ, u]
        congr 1; apply List.ext_getElem (by simp)
        intro i hi1 _; simp only [List.getElem_ofFn]; congr 2; apply Fin.ext; dsimp only; omega
      let T : Stks := { S with done := dSuf, adj := aSuf ++ adjRest, u1 := un k, u2 := u2Cur, t1 := t1Cur, t2 := t2Cur, flg := if cur.isSome then [.bit true] else [] }
      -- Step 1: evaluate the conditional update of (u2, flg)
      let nextCur : Option (Option (Fin n)) :=
        match cur with
        | none => none
        | some o =>
          if !done u && I.adjacency v u then
            match o with | none => some (some u) | some _ => none
          else some o
      have hnbr_none : ∀ xs, nbrScanAux I done v xs none = none := fun xs => by cases xs <;> rfl
      have hres_eq : nbrScanAux I done v ((List.finRange n).drop k) cur =
          nbrScanAux I done v ((List.finRange n).drop (n - rem)) nextCur := by
        rw [hdrop_eq]
        cases cur with
        | none => simp [nbrScanAux, nextCur, hnbr_none]
        | some o =>
          simp only [nbrScanAux, nextCur]
          split_ifs
          · cases o <;> simp [nbrScanAux, hnbr_none]
          · rfl
      have hcond_step : ∃ u2Next : List Alphabet,
          u2Next.length ≤ n + 1 ∧
          (∀ o, nextCur = some o → u2Next = encOptVal o) ∧
          EvalLe (.ifHead .done (.bit false) (.ifHead .adj (.bit true)
              (.ifEmpty .flg .noop (.ifEmpty .u2 (Prog.seq (pCopy .u1 .u2 .t3) (.push .u2 (.bit true))) (.pop .flg))) .noop) .noop)
            T.toFun
            { T with u2 := u2Next, flg := if nextCur.isSome then [.bit true] else [] }.toFun
            (4 * n + 8) := by
        cases hd_u : done u with
        | true =>
          have hnc : nextCur = cur := by cases cur <;> simp [nextCur, hd_u]
          refine ⟨u2Cur, hu2len, fun o ho => hcur o (hnc ▸ ho), ?_⟩
          have hne_d : (T.toFun .done).head? ≠ some (.bit false) := by simp [T, Stks.toFun, hd_cons, hd_u]
          exact (eval_ifHead_false hne_d (eval_noop T.toFun)).cast (by simp [T, hnc]) |>.mono (by omega)
        | false =>
          cases ha_u : I.adjacency v u with
          | false =>
            have hnc : nextCur = cur := by cases cur <;> simp [nextCur, hd_u, ha_u]
            refine ⟨u2Cur, hu2len, fun o ho => hcur o (hnc ▸ ho), ?_⟩
            have hhd_d : (T.toFun .done).head? = some (.bit false) := by simp [T, Stks.toFun, hd_cons, hd_u]
            have hne_a : (T.toFun .adj).head? ≠ some (.bit true) := by simp [T, Stks.toFun, ha_cons, ha_u]
            exact (eval_ifHead_true hhd_d (eval_ifHead_false hne_a (eval_noop T.toFun))).cast
              (by simp [T, hnc]) |>.mono (by omega)
          | true =>
            have hhd_d : (T.toFun .done).head? = some (.bit false) := by simp [T, Stks.toFun, hd_cons, hd_u]
            have hhd_a : (T.toFun .adj).head? = some (.bit true) := by simp [T, Stks.toFun, ha_cons, ha_u]
            cases cur with
            | none =>
              have hnc : nextCur = none := rfl
              refine ⟨u2Cur, hu2len, (fun _ h => by rw [hnc] at h; cases h), ?_⟩
              exact (eval_ifHead_true hhd_d (eval_ifHead_true hhd_a
                (eval_ifEmpty_true (by simp [T, Stks.toFun]) (eval_noop T.toFun)))).cast
                (by simp [T, hnc]) |>.mono (by omega)
            | some o =>
              cases o with
              | none =>
                have hu2_nil : u2Cur = [] := hcur none rfl
                have hnc : nextCur = some (some u) := by simp [nextCur, hd_u, ha_u]
                refine ⟨encOptVal (some u), by simp [encOptVal, un, u]; omega,
                  (fun o' ho' => by rw [hnc] at ho'; exact congrArg encOptVal (Option.some.inj ho')), ?_⟩
                let Ta : Stks := { T with u2 := un k }
                have hc : EvalLe (pCopy .u1 .u2 .t3) T.toFun Ta.toFun (4 * (T.toFun .u1).length + 2) :=
                  (eval_copy .u1 .u2 .t3 (by decide) (by decide) (by decide) T.toFun ht3).cast
                    (by simp [T, Ta, hu2_nil])
                have hp : EvalLe (.push .u2 (.bit true)) Ta.toFun
                    { T with u2 := encOptVal (some u), flg := if nextCur.isSome then [.bit true] else [] }.toFun 1 :=
                  (eval_push .u2 (.bit true) Ta.toFun).cast
                    (by simp [Ta, T, hnc, encOptVal, u])
                refine (eval_ifHead_true hhd_d (eval_ifHead_true hhd_a
                  (eval_ifEmpty_false (by simp [T, Stks.toFun])
                    (eval_ifEmpty_true (by simp [T, Stks.toFun, hu2_nil]) (hc.seq hp))))).mono ?_
                simp only [T, Stks.toFun, un, List.length_replicate]; omega
              | some q =>
                have hu2_cons : u2Cur = .bit true :: un q.val := hcur (some q) rfl
                have hnc : nextCur = none := by simp [nextCur, hd_u, ha_u]
                refine ⟨u2Cur, hu2len, (fun _ h => by rw [hnc] at h; cases h), ?_⟩
                have hp : EvalLe (.pop .flg) T.toFun { T with u2 := u2Cur, flg := if nextCur.isSome then [.bit true] else [] }.toFun 1 :=
                  (eval_pop .flg T.toFun).cast (by simp [T, hnc])
                exact (eval_ifHead_true hhd_d (eval_ifHead_true hhd_a
                  (eval_ifEmpty_false (by simp [T, Stks.toFun])
                    (eval_ifEmpty_false (by simp [T, Stks.toFun, hu2_cons]) hp)))).mono (by omega)
      obtain ⟨u2Next, hu2Next_len, hnext_cur, hstep1⟩ := hcond_step
      let T1 : Stks := { T with u2 := u2Next, flg := if nextCur.isSome then [.bit true] else [] }
      let T2 : Stks := { T1 with done := dSuf', t1 := .bit (done u) :: t1Cur }
      have hstep2 : EvalLe (.move1 .done .t1) T1.toFun T2.toFun 1 :=
        (eval_move1_cons (a := .bit (done u)) (xs := dSuf') (by decide) (by simp [T1, T, hd_cons])).cast
          (by simp [T1, T2, T])
      let T3 : Stks := { T2 with adj := aSuf' ++ adjRest, t2 := .bit (I.adjacency v u) :: t2Cur }
      have hstep3 : EvalLe (.move1 .adj .t2) T2.toFun T3.toFun 1 :=
        (eval_move1_cons (a := .bit (I.adjacency v u)) (xs := aSuf' ++ adjRest) (by decide) (by simp [T2, T1, T, ha_cons])).cast
          (by simp [T2, T3, T1, T])
      let T4 : Stks := { T3 with u1 := un (n - rem) }
      have hstep4 : EvalLe (.push .u1 .blank) T3.toFun T4.toFun 1 :=
        (eval_push .u1 .blank T3.toFun).cast
          (by simp [T3, T4, T2, T1, T, ← hk_add, un, List.replicate_succ, update_stks, Stks.set])
      obtain ⟨u2End, hu2End_len, hend_cur, hrec⟩ :=
        ih (by omega) nextCur u2Next (.bit (done u) :: t1Cur) (.bit (I.adjacency v u) :: t2Cur)
          hu2Next_len hnext_cur
      refine ⟨u2End, hu2End_len, fun p hp => hend_cur p (hres_eq ▸ hp), ?_⟩
      have hT4 : T4 = { S with done := dSuf', adj := aSuf' ++ adjRest, u1 := un (n - rem), u2 := u2Next, t1 := .bit (done u) :: t1Cur, t2 := .bit (I.adjacency v u) :: t2Cur, flg := if nextCur.isSome then [.bit true] else [] } := rfl
      rw [← hT4] at hrec
      have hfin_eq : ({ S with done := [], adj := adjRest, u1 := un n, u2 := u2End, t1 := dSuf'.reverse ++ .bit (done u) :: t1Cur, t2 := aSuf'.reverse ++ .bit (I.adjacency v u) :: t2Cur, flg := if (nbrScanAux I done v ((List.finRange n).drop (n - rem)) nextCur).isSome then [.bit true] else [] } : Stks) =
          { S with done := [], adj := adjRest, u1 := un n, u2 := u2End, t1 := dSuf.reverse ++ t1Cur, t2 := aSuf.reverse ++ t2Cur, flg := if (nbrScanAux I done v ((List.finRange n).drop k) cur).isSome then [.bit true] else [] } := by
        simp [hd_cons, ha_cons, hres_eq]
      rw [hfin_eq] at hrec
      have hne_d : T.toFun .done ≠ [] := by simp [T, Stks.toFun, hd_cons]
      refine (eval_whileNonEmpty_cons hne_d (hstep1.seq (hstep2.seq (hstep3.seq hstep4))) hrec).mono ?_
      nlinarith
  obtain ⟨u2End, hu2End_len, hend_cur, hmain⟩ := hloop n le_rfl (some none) [] [] t2Init (by simp)
    (fun o ho => by cases Option.some.inj ho; rfl)
  have hd_eq : (List.ofFn fun i : Fin n => Computability.Γ'.bit (done ⟨(n - n) + i.val, by omega⟩)) = encDone done := by
    apply List.ext_getElem (by simp [encDone, n])
    intro i _ _; simp [encDone]
  have ha_eq : (List.ofFn fun i : Fin n => Computability.Γ'.bit (I.adjacency v ⟨(n - n) + i.val, by omega⟩)) = adjRow I v := by
    apply List.ext_getElem (by simp [adjRow, n])
    intro i _ _; simp [adjRow]
  have hS0_eq : S0 = { S with done := List.ofFn fun i : Fin n => Computability.Γ'.bit (done ⟨(n - n) + i.val, by omega⟩), adj := (List.ofFn fun i : Fin n => Computability.Γ'.bit (I.adjacency v ⟨(n - n) + i.val, by omega⟩)) ++ adjRest, u1 := un (n - n), u2 := [], t1 := [], t2 := t2Init, flg := if (some (none : Option (Fin n))).isSome then [.bit true] else [] } := by
    rw [hd_eq, ha_eq]; cases S; dsimp only at hdone hadj ht2 hu1 hu2 ht1; simp [S0, hdone, hadj, ht2, hu1, hu2, ht1, un]
  have hres_nbr : nbrScanAux I done v ((List.finRange n).drop (n - n)) (some none) = nbrScan I done v := by
    simp [nbrScan, Nat.sub_self, n]
  rw [← hS0_eq, hd_eq, ha_eq, hres_nbr] at hmain
  simp only [List.append_nil] at hmain
  let S1 : Stks := { S with done := [], adj := adjRest, u1 := un n, u2 := u2End, t1 := (encDone done).reverse, t2 := (adjRow I v).reverse ++ t2Init, flg := if (nbrScan I done v).isSome then [.bit true] else [] }
  let S2 : Stks := { S1 with done := encDone done, t1 := [] }
  have hmv : EvalLe (pMove .t1 .done) S1.toFun S2.toFun (2 * n + 1) := by
    refine ((eval_move .t1 .done (by decide) S1.toFun).cast (by simp [S1, S2])).mono ?_
    simp [S1, encDone, n]
  let S3 : Stks := { S2 with u1 := [] }
  have hdr : EvalLe (pDrain .u1) S2.toFun S3.toFun (2 * n + 1) := by
    refine ((eval_drain .u1 S2.toFun).cast (by simp [S2, S3, S1])).mono ?_
    simp [S2, S1, un]
  have hS3_eq : S3 = { S with adj := adjRest, t2 := (adjRow I v).reverse ++ t2Init, u2 := u2End, flg := if (nbrScan I done v).isSome then [.bit true] else [] } := by
    cases S; dsimp only at hdone ht1 hu1; simp [S3, S2, S1, hdone, ht1, hu1]
  rw [hS3_eq] at hdr
  refine ⟨u2End, hu2End_len, fun p hp => hend_cur p (hres_nbr.symm ▸ hp), ?_⟩
  refine (hp0.seq (hmain.seq (hmv.seq hdr))).mono ?_
  nlinarith

private lemma eval_findLeaf (I : RoutingInput) (done : Fin I.order → Bool) (S : Stks)
    (hnU : S.nU = un I.order) (hadj : S.adj = encAdj I) (hdone : S.done = encDone done)
    (hv : S.vCur = []) (hu1 : S.u1 = []) (hu2 : S.u2 = []) (hc2 : S.c2 = [])
    (ht1 : S.t1 = []) (ht2 : S.t2 = []) (ht3 : S.t3 = []) (hflg : S.flg = []) :
    EvalLe pFindLeaf S.toFun
      (match findLeaf I done with
       | none => { S with vCur := un I.order }
       | some (v, p) => { S with vCur := un v.val, u2 := encOptVal p, flg := [.bit true] }).toFun
      (I.order * (4 * I.order * I.order + 24 * I.order + 30) + 10) := by
  let n := I.order
  let S0 : Stks := { S with c2 := encDone done }
  have hc0 : EvalLe (pCopy .done .c2 .t1) S.toFun S0.toFun (4 * n + 2) := by
    have h := eval_copy .done .c2 .t1 (by decide) (by decide) (by decide) S.toFun ht1
    simpa [hdone, encDone] using h.cast (by simp [S0, hc2, hdone])
  have hloop : ∀ (rem : ℕ) (hrem : rem ≤ n),
      let k := n - rem
      let c2Suf := List.ofFn fun i : Fin rem => Computability.Γ'.bit (done ⟨k + i.val, by omega⟩)
      let adjSuf := (List.ofFn fun i : Fin rem => adjRow I ⟨k + i.val, by omega⟩).flatten
      let adjPre := (List.ofFn fun i : Fin k => adjRow I ⟨i.val, by omega⟩).flatten
      let T : Stks := { S with c2 := c2Suf, adj := adjSuf, t2 := adjPre.reverse, vCur := un k }
      ∃ adjRem adjMoved : List Alphabet,
        adjMoved ++ adjRem = encAdj I ∧ adjMoved.length ≤ n * n ∧
        EvalLe (.whileNonEmpty .c2 (.ifHead .c2 (.bit true)
            (Prog.seq (.pop .c2) (Prog.seq (pPopN .nU .t1 .adj .t2) (Prog.seq (pMove .t1 .nU) (.push .vCur .blank))))
            (Prog.seq (.pop .c2) (Prog.seq (pNbrScan) (.ifEmpty .flg (Prog.seq (pDrain .u2) (.push .vCur .blank)) (pDrain .c2))))))
          T.toFun
          (match findLeafAux I done ((List.finRange n).drop k) with
           | none => { S with c2 := [], adj := adjRem, t2 := adjMoved.reverse, vCur := un n }
           | some (v, p) => { S with c2 := [], adj := adjRem, t2 := adjMoved.reverse, vCur := un v.val, u2 := encOptVal p, flg := [.bit true] }).toFun
          (rem * (4 * n * n + 20 * n + 22) + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro _
      have hdrop : (List.finRange n).drop n = [] := by simp
      refine ⟨[], encAdj I, by simp, by simp [encAdj_length, n], ?_⟩
      simp only [Nat.sub_zero, hdrop, findLeafAux, List.ofFn_zero, List.flatten_nil, zero_mul, Nat.zero_add]
      have hpre : (List.ofFn fun i : Fin n => adjRow I ⟨i.val, by omega⟩).flatten = encAdj I := by
        simp [encAdj, n]
      rw [hpre]
      exact eval_whileNonEmpty_nil (k := .c2) rfl
    | succ rem ih =>
      intro hrem
      let k := n - (rem + 1)
      let v : Fin n := ⟨k, by omega⟩
      have hk_add : k + 1 = n - rem := by omega
      have hdrop_eq : (List.finRange n).drop k = v :: (List.finRange n).drop (n - rem) := by
        rw [finRange_drop_eq k (by omega), finRange_drop_eq (n - rem) (by omega)]
        apply List.ext_getElem
        · simp; omega
        · intro i hi1 hi2
          cases i with
          | zero => simp [v]
          | succ j =>
            simp only [List.getElem_ofFn, List.getElem_cons_succ]
            apply Fin.ext; dsimp only; omega
      let c2Suf := List.ofFn fun i : Fin (rem + 1) => Computability.Γ'.bit (done ⟨k + i.val, by omega⟩)
      let c2Suf' := List.ofFn fun i : Fin rem => Computability.Γ'.bit (done ⟨(n - rem) + i.val, by omega⟩)
      let adjSuf := (List.ofFn fun i : Fin (rem + 1) => adjRow I ⟨k + i.val, by omega⟩).flatten
      let adjSuf' := (List.ofFn fun i : Fin rem => adjRow I ⟨(n - rem) + i.val, by omega⟩).flatten
      let adjPre := (List.ofFn fun i : Fin k => adjRow I ⟨i.val, by omega⟩).flatten
      let adjPre' := (List.ofFn fun i : Fin (n - rem) => adjRow I ⟨i.val, by omega⟩).flatten
      have hc2_cons : c2Suf = .bit (done v) :: c2Suf' := by
        simp only [c2Suf, c2Suf', List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ, v]
        congr 1; apply List.ext_getElem (by simp)
        intro i hi1 _; simp only [List.getElem_ofFn]; congr 2; apply Fin.ext; dsimp only; omega
      have hadj_cons : adjSuf = adjRow I v ++ adjSuf' := by
        simp only [adjSuf, adjSuf', List.ofFn_succ, List.flatten_cons, Fin.val_zero, Nat.add_zero, Fin.val_succ, v]
        congr 1; congr 1; apply List.ext_getElem (by simp)
        intro i hi1 _; simp only [List.getElem_ofFn]; congr 1; apply Fin.ext; dsimp only; omega
      have hadjPre_snoc : adjPre' = adjPre ++ adjRow I v := by
        have h := List.ofFn_succ' (f := fun i : Fin (k + 1) => adjRow I ⟨i.val, by omega⟩)
        have hlen_eq : n - rem = k + 1 := by omega
        have heq1 : (List.ofFn fun i : Fin (n - rem) => adjRow I ⟨i.val, by omega⟩) =
            (List.ofFn fun i : Fin k => adjRow I ⟨i.val, by omega⟩) ++ [adjRow I v] := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            simp only [List.getElem_ofFn]
            have hi_lt : i < k + 1 := by simpa [List.length_ofFn, hlen_eq] using hi1
            by_cases hik : i < k
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              have hik' : i - k = 0 := by omega
              simp only [List.length_ofFn, hik', List.getElem_singleton, v]
              congr 1; apply Fin.ext; dsimp only; omega
        simp [adjPre', adjPre, heq1]
      have hfull_adj : adjPre' ++ adjSuf' = encAdj I := by
        have heq : (List.ofFn fun i : Fin (n - rem) => adjRow I ⟨i.val, by omega⟩) ++
            (List.ofFn fun i : Fin rem => adjRow I ⟨(n - rem) + i.val, by omega⟩) =
            List.ofFn fun i : Fin n => adjRow I i := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi1 hi2
            have hi_lt : i < n := by simpa using hi2
            by_cases h1 : i < n - rem
            · rw [List.getElem_append_left (by simp; omega)]; simp
            · rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_ofFn, List.getElem_ofFn]
              congr 1; apply Fin.ext; dsimp only; omega
        simp [adjPre', adjSuf', ← List.flatten_append, heq, encAdj, n]
      have hpre'_len : adjPre'.length ≤ n * n := by
        have := congrArg List.length hfull_adj
        rw [List.length_append, encAdj_length] at this; dsimp only [n]; omega
      let T : Stks := { S with c2 := c2Suf, adj := adjSuf, t2 := adjPre.reverse, vCur := un k }
      cases hdv : done v with
      | true =>
        have hfl_eq : findLeafAux I done ((List.finRange n).drop k) =
            findLeafAux I done ((List.finRange n).drop (n - rem)) := by
          rw [hdrop_eq]; simp [findLeafAux, hdv]
        let T1 : Stks := { T with c2 := c2Suf' }
        have e1 : EvalLe (.pop .c2) T.toFun T1.toFun 1 :=
          (eval_pop .c2 T.toFun).cast (by simp [T, T1, hc2_cons, update_stks, Stks.set])
        let T2 : Stks := { T1 with nU := [], t1 := un n, adj := adjSuf', t2 := (adjRow I v).reverse ++ adjPre.reverse }
        have e2 : EvalLe (pPopN .nU .t1 .adj .t2) T1.toFun T2.toFun (3 * n + 1) := by
          have h := eval_popN .nU .t1 .adj .t2 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) T1.toFun (adjRow I v) adjSuf'
            (by simp [T1, T, hnU, un, adjRow, n]) (by simp [T1, T, hadj_cons])
          simpa [adjRow, n] using h.cast (by simp [T1, T2, T, hnU, ht1, un_reverse, n])
        let T3 : Stks := { T2 with nU := un n, t1 := [] }
        have e3 : EvalLe (pMove .t1 .nU) T2.toFun T3.toFun (2 * n + 1) := by
          have h := eval_move .t1 .nU (by decide) T2.toFun
          simpa [T2, un] using h.cast (by simp [T2, T3, un_reverse, update_stks, Stks.set])
        let T4 : Stks := { T3 with vCur := un (n - rem) }
        have e4 : EvalLe (.push .vCur .blank) T3.toFun T4.toFun 1 :=
          (eval_push .vCur .blank T3.toFun).cast
            (by simp [T3, T4, T2, T1, T, ← hk_add, un, List.replicate_succ, update_stks, Stks.set])
        obtain ⟨adjRem, adjMoved, hcat, hmlen, hrec⟩ := ih (by omega)
        refine ⟨adjRem, adjMoved, hcat, hmlen, ?_⟩
        have hT4_eq : T4 = { S with c2 := c2Suf', adj := adjSuf', t2 := adjPre'.reverse, vCur := un (n - rem) } := by
          cases S; dsimp only at hnU ht1; simp [T4, T3, T2, T1, T, hnU, ht1, hadjPre_snoc, List.reverse_append, n]
        rw [hfl_eq]
        rw [← hT4_eq] at hrec
        have hhd : (T.toFun .c2).head? = some (.bit true) := by simp [T, Stks.toFun, hc2_cons, hdv]
        refine (eval_whileNonEmpty_cons (by simp [T, Stks.toFun, hc2_cons])
          (eval_ifHead_true hhd (e1.seq (e2.seq (e3.seq e4)))) hrec).mono ?_
        nlinarith
      | false =>
        let T1 : Stks := { T with c2 := c2Suf' }
        have e1 : EvalLe (.pop .c2) T.toFun T1.toFun 1 :=
          (eval_pop .c2 T.toFun).cast (by simp [T, T1, hc2_cons, update_stks, Stks.set])
        obtain ⟨u2End, hu2_len, hu2_some, e2⟩ :=
          eval_nbrScan I done v adjSuf' adjPre.reverse T1 hdone hadj_cons rfl hu1 hu2 ht1 ht3 hflg
        let T2 : Stks := { T1 with adj := adjSuf', t2 := (adjRow I v).reverse ++ adjPre.reverse, u2 := u2End, flg := if (nbrScan I done v).isSome then [.bit true] else [] }
        have hne_c2 : (T.toFun .c2).head? ≠ some (.bit true) := by simp [T, Stks.toFun, hc2_cons, hdv]
        cases hns : nbrScan I done v with
        | none =>
          have hfl_eq : findLeafAux I done ((List.finRange n).drop k) =
              findLeafAux I done ((List.finRange n).drop (n - rem)) := by
            rw [hdrop_eq]; simp [findLeafAux, hdv, hns]
          let T3 : Stks := { T2 with u2 := [] }
          have e3a : EvalLe (pDrain .u2) T2.toFun T3.toFun (2 * (n + 1) + 1) := by
            exact ((eval_drain .u2 T2.toFun).cast (by simp [T2, T3, update_stks, Stks.set])).mono (by simp [T2, Stks.toFun]; omega)
          let T4 : Stks := { T3 with vCur := un (n - rem) }
          have e3b : EvalLe (.push .vCur .blank) T3.toFun T4.toFun 1 :=
            (eval_push .vCur .blank T3.toFun).cast
              (by simp [T3, T4, T2, T1, T, ← hk_add, un, List.replicate_succ, update_stks, Stks.set])
          have e3 := eval_ifEmpty_true (k := .flg) (f := pDrain .c2) (by simp [T2, hns]) (e3a.seq e3b)
          obtain ⟨adjRem, adjMoved, hcat, hmlen, hrec⟩ := ih (by omega)
          refine ⟨adjRem, adjMoved, hcat, hmlen, ?_⟩
          have hT4_eq : T4 = { S with c2 := c2Suf', adj := adjSuf', t2 := adjPre'.reverse, vCur := un (n - rem) } := by
            cases S; dsimp only at hflg hu2; simp [T4, T3, T2, T1, T, hns, hflg, hu2, hadjPre_snoc, List.reverse_append]
          rw [hfl_eq]
          rw [← hT4_eq] at hrec
          refine (eval_whileNonEmpty_cons (by simp [T, Stks.toFun, hc2_cons])
            (eval_ifHead_false hne_c2 (e1.seq (e2.seq e3))) hrec).mono ?_
          nlinarith
        | some p =>
          have hfl_eq : findLeafAux I done ((List.finRange n).drop k) = some (v, p) := by
            rw [hdrop_eq]; simp [findLeafAux, hdv, hns]
          have hu2_eq : u2End = encOptVal p := hu2_some p hns
          let T3 : Stks := { T2 with c2 := [] }
          have e3a : EvalLe (pDrain .c2) T2.toFun T3.toFun (2 * n + 1) := by
            exact ((eval_drain .c2 T2.toFun).cast (by simp [T2, T3, update_stks, Stks.set])).mono (by simp [T2, T1, Stks.toFun, c2Suf']; omega)
          have e3 := eval_ifEmpty_false (k := .flg) (t := Prog.seq (pDrain .u2) (.push .vCur .blank)) (by simp [T2, hns]) e3a
          have e4 : EvalLe (.whileNonEmpty .c2 (.ifHead .c2 (.bit true) (Prog.seq (.pop .c2) (Prog.seq (pPopN .nU .t1 .adj .t2) (Prog.seq (pMove .t1 .nU) (.push .vCur .blank)))) (Prog.seq (.pop .c2) (Prog.seq (pNbrScan) (.ifEmpty .flg (Prog.seq (pDrain .u2) (.push .vCur .blank)) (pDrain .c2)))))) T3.toFun T3.toFun 1 := eval_whileNonEmpty_nil rfl
          refine ⟨adjSuf', adjPre', hfull_adj, hpre'_len, ?_⟩
          have hT3_eq : T3 = { S with c2 := [], adj := adjSuf', t2 := adjPre'.reverse, vCur := un v.val, u2 := encOptVal p, flg := [.bit true] } := by
            cases S; dsimp only at *; simp [T3, T2, T1, T, hns, hu2_eq, hadjPre_snoc, List.reverse_append, v]
          dsimp only [k] at hfl_eq
          simp only [hfl_eq]
          rw [← hT3_eq]
          refine (eval_whileNonEmpty_cons (by simp [T, Stks.toFun, hc2_cons])
            (eval_ifHead_false hne_c2 (e1.seq (e2.seq e3))) e4).mono ?_
          nlinarith
  obtain ⟨adjRem, adjMoved, hcat, hmlen, hmain⟩ := hloop n le_rfl
  have hS0_eq : S0 = { S with c2 := List.ofFn fun i : Fin n => Computability.Γ'.bit (done ⟨(n - n) + i.val, by omega⟩), adj := (List.ofFn fun i : Fin n => adjRow I ⟨(n - n) + i.val, by omega⟩).flatten, t2 := (List.ofFn fun i : Fin (n - n) => adjRow I ⟨i.val, by omega⟩).flatten.reverse, vCur := un (n - n) } := by
    have h1 : (List.ofFn fun i : Fin n => Computability.Γ'.bit (done ⟨(n - n) + i.val, by omega⟩)) = encDone done := by
      apply List.ext_getElem (by simp [encDone, n]); intro i _ _; simp [encDone]
    have h2 : (List.ofFn fun i : Fin n => adjRow I ⟨(n - n) + i.val, by omega⟩).flatten = encAdj I := by
      congr 1; apply List.ext_getElem (by simp [n]); intro i _ _; simp
    have h3 : (List.ofFn fun i : Fin (n - n) => adjRow I ⟨i.val, by omega⟩).flatten.reverse = [] := by
      simp [Nat.sub_self]
    rw [h1, h2, h3]; cases S; dsimp only at hadj ht2 hv; simp [S0, hadj, ht2, hv, un]
  have hfl0 : findLeafAux I done ((List.finRange n).drop (n - n)) = findLeaf I done := by
    simp [findLeaf, Nat.sub_self, n]
  rw [← hS0_eq, hfl0] at hmain
  cases hfl : findLeaf I done with
  | none =>
    rw [hfl] at hmain
    let S1 : Stks := { S with c2 := [], adj := adjRem, t2 := adjMoved.reverse, vCur := un n }
    have hmv : EvalLe (pMove .t2 .adj) S1.toFun { S with vCur := un n }.toFun (2 * (n * n) + 1) := by
      exact ((eval_move .t2 .adj (by decide) S1.toFun).cast
        (by cases S; dsimp only at *; simp [S1, hc2, hadj, ht2, hcat, update_stks, Stks.set])).mono (by simp [S1, Stks.toFun]; omega)
    refine (hc0.seq (hmain.seq hmv)).mono ?_
    nlinarith
  | some vp =>
    rcases vp with ⟨v, p⟩
    rw [hfl] at hmain
    let S1 : Stks := { S with c2 := [], adj := adjRem, t2 := adjMoved.reverse, vCur := un v.val, u2 := encOptVal p, flg := [.bit true] }
    have hmv : EvalLe (pMove .t2 .adj) S1.toFun
        { S with vCur := un v.val, u2 := encOptVal p, flg := [.bit true] }.toFun (2 * (n * n) + 1) := by
      exact ((eval_move .t2 .adj (by decide) S1.toFun).cast
        (by cases S; dsimp only at *; simp [S1, hc2, hadj, ht2, hcat, update_stks, Stks.set])).mono (by simp [S1, Stks.toFun]; omega)
    refine (hc0.seq (hmain.seq hmv)).mono ?_
    nlinarith

private lemma eval_peelLoop (I : RoutingInput) :
    let n := I.order
    let S0 : Stks :=
      { nU := un n, adj := encAdj I, dem := encChunks (demNats I.demands), done := encDone (fun _ : Fin n => false), par := encOptArr (fun _ : Fin n => (none : Option (Fin n))), curPar := encOptArr (fun _ : Fin n => (none : Option (Fin n))) }
    match peel I with
    | none =>
      ∃ doneEnd parEnd ordEnd : List Alphabet,
        doneEnd.length = n ∧ parEnd.length ≤ n * (n + 2) ∧ ordEnd.length ≤ n * (n + 1) ∧
        EvalLe pPeelLoop S0.toFun
          { S0 with done := doneEnd, par := parEnd, ord := ordEnd }.toFun
          (n * (4 * n * n * n + 30 * n * n + 60 * n + 80) + 10)
    | some (parent, order) =>
      ∃ doneEnd : List Alphabet, doneEnd.length = n ∧
        EvalLe pPeelLoop S0.toFun
          { S0 with done := doneEnd, par := encOptArr parent, ord := encChunks (order.reverse.map Fin.val), flg := [.bit true] }.toFun
          (n * (4 * n * n * n + 30 * n * n + 60 * n + 80) + 10) := by
  let n := I.order
  let S0 : Stks :=
    { nU := un n, adj := encAdj I, dem := encChunks (demNats I.demands), done := encDone (fun _ : Fin n => false), par := encOptArr (fun _ : Fin n => (none : Option (Fin n))), curPar := encOptArr (fun _ : Fin n => (none : Option (Fin n))) }
  let S1 : Stks := { S0 with flg := [.bit true] }
  have hp0 : EvalLe (.push .flg (.bit true)) S0.toFun S1.toFun 1 :=
    (eval_push .flg (.bit true) S0.toFun).cast (by simp [S0, S1, update_stks, Stks.set])
  let S2 : Stks := { S1 with c1 := un n }
  have hc0 : EvalLe (pCopy .nU .c1 .t1) S1.toFun S2.toFun (4 * n + 2) := by
    have h := eval_copy .nU .c1 .t1 (by decide) (by decide) (by decide) S1.toFun rfl
    simpa [S1, S0, un] using h.cast (by simp [S1, S2, S0, update_stks, Stks.set])
  have hFailDrain : ∀ (k : ℕ) (T : Stks), T.c1 = un k → T.flg = [] →
      EvalLe (.whileNonEmpty .c1 (Prog.seq (.pop .c1) (.ifEmpty .flg .noop (Prog.seq (.pop .flg) (Prog.seq (pFindLeaf) (.ifEmpty .flg (pDrain .vCur) (Prog.seq (pSetDoneTrue .done .vCur .t1 .t2) (Prog.seq (pSetOptArr .par .vCur .u2 .t1 .t2) (Prog.seq (.push .ord .comma) (pMove .vCur .ord))))))))))
        T.toFun { T with c1 := [] }.toFun (4 * k + 1) := by
    intro k
    induction k with
    | zero =>
      intro T hc1 _
      have hT : { T with c1 := [] } = T := by cases T; simpa [un] using hc1.symm
      rw [hT]; exact eval_whileNonEmpty_nil (by simpa [un] using hc1)
    | succ k ih =>
      intro T hc1 hfl
      let T1 : Stks := { T with c1 := un k }
      have e1 : EvalLe (.pop .c1) T.toFun T1.toFun 1 :=
        (eval_pop .c1 T.toFun).cast (by simp [T1, hc1, un, update_stks, Stks.set])
      have e2 : EvalLe (.ifEmpty .flg .noop (Prog.seq (.pop .flg) (Prog.seq (pFindLeaf) (.ifEmpty .flg (pDrain .vCur) (Prog.seq (pSetDoneTrue .done .vCur .t1 .t2) (Prog.seq (pSetOptArr .par .vCur .u2 .t1 .t2) (Prog.seq (.push .ord .comma) (pMove .vCur .ord)))))))) T1.toFun T1.toFun 2 :=
        eval_ifEmpty_true (by simp [T1, hfl]) (eval_noop T1.toFun)
      have hrec := ih T1 rfl hfl
      have hT' : ({ T1 with c1 := [] } : Stks) = { T with c1 := [] } := rfl
      rw [hT'] at hrec
      exact (eval_whileNonEmpty_cons (by simp [hc1, un]) (e1.seq e2) hrec).mono (by omega)
  have hord_len : ∀ (xs : List (Fin n)), (encChunks (xs.map Fin.val)).length ≤ xs.length * (n + 1) := by
    intro xs
    induction xs with
    | nil => simp [encChunks]
    | cons a as ih =>
      have hsp : encChunks ((a :: as).map Fin.val) = (un a.val ++ [.comma]) ++ encChunks (as.map Fin.val) := by
        simp [encChunks]
      rw [hsp, List.length_append, List.length_cons]
      simp only [List.length_append, List.length_singleton, un, List.length_replicate, List.length_cons, List.length_nil]
      rw [Nat.add_mul, one_mul]
      have ha : a.val < n := a.isLt; omega
  have hloop : ∀ (k : ℕ) (done : Fin n → Bool) (par : Fin n → Option (Fin n)) (ordAcc : List (Fin n)),
      ordAcc.length + k = n →
      let T : Stks := { S0 with c1 := un k, done := encDone done, par := encOptArr par, ord := encChunks (ordAcc.map Fin.val), flg := [.bit true] }
      match peelLoop I k done par ordAcc with
      | none =>
        ∃ doneEnd parEnd ordEnd : List Alphabet,
          doneEnd.length = n ∧ parEnd.length ≤ n * (n + 2) ∧ ordEnd.length ≤ n * (n + 1) ∧
          EvalLe (.whileNonEmpty .c1 (Prog.seq (.pop .c1) (.ifEmpty .flg .noop (Prog.seq (.pop .flg) (Prog.seq (pFindLeaf) (.ifEmpty .flg (pDrain .vCur) (Prog.seq (pSetDoneTrue .done .vCur .t1 .t2) (Prog.seq (pSetOptArr .par .vCur .u2 .t1 .t2) (Prog.seq (.push .ord .comma) (pMove .vCur .ord))))))))))
            T.toFun { S0 with done := doneEnd, par := parEnd, ord := ordEnd }.toFun
            (k * (4 * n * n * n + 30 * n * n + 60 * n + 70) + 1)
      | some (parent, order) =>
        ∃ doneEnd : List Alphabet, doneEnd.length = n ∧
          EvalLe (.whileNonEmpty .c1 (Prog.seq (.pop .c1) (.ifEmpty .flg .noop (Prog.seq (.pop .flg) (Prog.seq (pFindLeaf) (.ifEmpty .flg (pDrain .vCur) (Prog.seq (pSetDoneTrue .done .vCur .t1 .t2) (Prog.seq (pSetOptArr .par .vCur .u2 .t1 .t2) (Prog.seq (.push .ord .comma) (pMove .vCur .ord))))))))))
            T.toFun
            { S0 with done := doneEnd, par := encOptArr parent, ord := encChunks (order.reverse.map Fin.val), flg := [.bit true] }.toFun
            (k * (4 * n * n * n + 30 * n * n + 60 * n + 70) + 1) := by
    intro k
    induction k with
    | zero =>
      intro done par ordAcc _
      simp only [peelLoop, List.reverse_reverse]
      refine ⟨encDone done, by simp [encDone], ?_⟩
      exact (eval_whileNonEmpty_nil (k := .c1) rfl).mono (by simp)
    | succ k ih =>
      intro done par ordAcc hlen
      let T : Stks := { S0 with c1 := un (k + 1), done := encDone done, par := encOptArr par, ord := encChunks (ordAcc.map Fin.val), flg := [.bit true] }
      let T1 : Stks := { T with c1 := un k }
      have e1 : EvalLe (.pop .c1) T.toFun T1.toFun 1 :=
        (eval_pop .c1 T.toFun).cast (by simp [T, T1, un, update_stks, Stks.set])
      let T2 : Stks := { T1 with flg := [] }
      have e2 : EvalLe (.pop .flg) T1.toFun T2.toFun 1 :=
        (eval_pop .flg T1.toFun).cast (by simp [T1, T2, T, update_stks, Stks.set])
      have e3 := eval_findLeaf I done T2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      simp only [peelLoop]
      cases hfl : findLeaf I done with
      | none =>
        rw [hfl] at e3
        let T3 : Stks := { T2 with vCur := un n }
        let T4 : Stks := { T3 with vCur := [] }
        have e4a : EvalLe (pDrain .vCur) T3.toFun T4.toFun (2 * n + 1) := by
          refine ((eval_drain .vCur T3.toFun).cast (by simp [T3, T4])).mono (by simp [T3, un])
        have e4 := eval_ifEmpty_true (k := .flg) (f := Prog.seq (pSetDoneTrue .done .vCur .t1 .t2) (Prog.seq (pSetOptArr .par .vCur .u2 .t1 .t2) (Prog.seq (.push .ord .comma) (pMove .vCur .ord)))) (by simp [T3, T2]) e4a
        have hbody := e1.seq (eval_ifEmpty_false (k := .flg) (t := .noop) (by simp [T1, T, Stks.toFun])
          (e2.seq (e3.seq e4)))
        have hdrain := hFailDrain k T4 rfl rfl
        have hT4' : ({ T4 with c1 := [] } : Stks) =
            { S0 with done := encDone done, par := encOptArr par, ord := encChunks (ordAcc.map Fin.val) } := rfl
        rw [hT4'] at hdrain
        refine ⟨encDone done, encOptArr par, encChunks (ordAcc.map Fin.val),
          by simp [encDone], encOptArr_length_le par,
          le_trans (hord_len ordAcc) (Nat.mul_le_mul_right _ (by omega)), ?_⟩
        refine (eval_whileNonEmpty_cons (by simp [T, un]) hbody hdrain).mono ?_
        dsimp only [n] at *; ring_nf; omega
      | some vp =>
        rcases vp with ⟨v, p⟩
        rw [hfl] at e3
        let T3 : Stks := { T2 with vCur := un v.val, u2 := encOptVal p, flg := [.bit true] }
        let T4 : Stks := { T3 with done := encDone (Function.update done v true) }
        have e4a : EvalLe (pSetDoneTrue .done .vCur .t1 .t2) T3.toFun T4.toFun (7 * n + 8) :=
          (eval_setDoneTrue .done .vCur .t1 .t2 (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) done v T3.toFun rfl rfl rfl rfl).cast
            (by simp [T3, T4, update_stks, Stks.set])
        let T5 : Stks := { T4 with par := encOptArr (Function.update par v p), u2 := [] }
        have e4b : EvalLe (pSetOptArr .par .vCur .u2 .t1 .t2) T4.toFun T5.toFun (4 * n * (n + 2) + 10 * n + 14) :=
          (eval_setOptArr .par .vCur .u2 .t1 .t2 (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            par v p T4.toFun rfl rfl rfl rfl rfl).cast
            (by simp [T4, T5, update_stks, Stks.set])
        let T6 : Stks := { T5 with ord := .comma :: encChunks (ordAcc.map Fin.val) }
        have e4c : EvalLe (.push .ord .comma) T5.toFun T6.toFun 1 :=
          (eval_push .ord .comma T5.toFun).cast (by simp [T5, T6, T4, T3, T2, T1, T, update_stks, Stks.set])
        let T7 : Stks := { T6 with vCur := [], ord := encChunks ((v :: ordAcc).map Fin.val) }
        have e4d : EvalLe (pMove .vCur .ord) T6.toFun T7.toFun (2 * n + 1) := by
          refine ((eval_move .vCur .ord (by decide) T6.toFun).cast
            (by simp [T6, T7, T5, T4, T3, T2, T1, T, encChunks, un_reverse, n])).mono ?_
          simp only [T6, T5, T4, T3, Stks.toFun, un, List.length_replicate]
          have hv_lt := v.isLt; omega
        have e4 := eval_ifEmpty_false (k := .flg) (t := pDrain .vCur) (by simp [T3]) (e4a.seq (e4b.seq (e4c.seq e4d)))
        have hbody := e1.seq (eval_ifEmpty_false (k := .flg) (t := .noop) (by simp [T1, T, Stks.toFun])
          (e2.seq (e3.seq e4)))
        have hT7_eq : T7 = { S0 with c1 := un k, done := encDone (Function.update done v true), par := encOptArr (Function.update par v p), ord := encChunks ((v :: ordAcc).map Fin.val), flg := [.bit true] } := rfl
        have hrec := ih (Function.update done v true) (Function.update par v p) (v :: ordAcc)
          (by simp; omega)
        cases hpl : peelLoop I k (Function.update done v true) (Function.update par v p) (v :: ordAcc) with
        | none =>
          simp only [hpl] at hrec ⊢
          obtain ⟨doneEnd, parEnd, ordEnd, hd_len, hp_len, ho_len, hrun⟩ := hrec
          rw [← hT7_eq] at hrun
          refine ⟨doneEnd, parEnd, ordEnd, hd_len, hp_len, ho_len, ?_⟩
          refine (eval_whileNonEmpty_cons (by simp [T, un]) hbody hrun).mono ?_
          dsimp only [n] at *; ring_nf; omega
        | some po =>
          rcases po with ⟨parent, order⟩
          simp only [hpl] at hrec ⊢
          obtain ⟨doneEnd, hd_len, hrun⟩ := hrec
          rw [← hT7_eq] at hrun
          refine ⟨doneEnd, hd_len, ?_⟩
          refine (eval_whileNonEmpty_cons (by simp [T, un]) hbody hrun).mono ?_
          dsimp only [n] at *; ring_nf; omega
  have hmain := hloop n (fun _ => false) (fun _ => none) [] (by simp)
  have hS2_eq : S2 = { S0 with c1 := un n, done := encDone (fun _ : Fin n => false), par := encOptArr (fun _ : Fin n => (none : Option (Fin n))), ord := encChunks (([] : List (Fin n)).map Fin.val), flg := [.bit true] } := rfl
  simp only [peel]
  cases hpeel : peelLoop I n (fun _ => false) (fun _ => none) [] with
  | none =>
    rw [hpeel] at hmain
    obtain ⟨doneEnd, parEnd, ordEnd, hd_len, hp_len, ho_len, hrun⟩ := hmain
    rw [← hS2_eq] at hrun
    refine ⟨doneEnd, parEnd, ordEnd, hd_len, hp_len, ho_len, ?_⟩
    exact (hp0.seq (hc0.seq hrun)).mono (by nlinarith)
  | some po =>
    rcases po with ⟨parent, order⟩
    rw [hpeel] at hmain
    obtain ⟨doneEnd, hd_len, hrun⟩ := hmain
    rw [← hS2_eq] at hrun
    refine ⟨doneEnd, hd_len, ?_⟩
    exact (hp0.seq (hc0.seq hrun)).mono (by nlinarith)

/-! #### Part 4C: Phase 2 (Routing Along Peeling Order) and `forestProg` -/

private def encPathsBody (acc : List (List ℕ)) : List Alphabet :=
  acc.flatMap fun p => encodeNat p.length ++ p.flatMap encodeNat

private lemma encodePaths_eq_body (acc : List (List ℕ)) :
    encodePaths acc = encodeNat acc.length ++ encPathsBody acc := rfl

private lemma followUp_ne_nil {n : ℕ} (cp : Fin n → Option (Fin n)) (fuel : ℕ) (x : Fin n) :
    followUp cp fuel x ≠ [] := by
  cases fuel with
  | zero => simp [followUp]
  | succ f =>
    simp only [followUp]
    cases cp x <;> simp

private lemma followUp_length_le_succ {n : ℕ} (cp : Fin n → Option (Fin n)) :
    ∀ (fuel : ℕ) (x : Fin n), (followUp cp fuel x).length ≤ fuel + 1
  | 0, _ => by simp [followUp]
  | fuel + 1, x => by
    simp only [followUp]
    cases cp x with
    | none => simp
    | some p =>
      simp only [List.length_cons]
      have := followUp_length_le_succ cp fuel p
      omega

private lemma list_reverse_of_getLast {α : Type*} {l : List α} {v : α}
    (hl : l.getLast? = some v) :
    l = l.dropLast ++ [v] ∧ l.reverse = v :: l.dropLast.reverse := by
  have hne : l ≠ [] := by intro h; simp [h] at hl
  have hlast : l.getLast hne = v := by
    rw [List.getLast?_eq_some_getLast hne] at hl
    exact Option.some.inj hl
  have h1 : l = l.dropLast ++ [v] := by
    rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
  refine ⟨h1, ?_⟩
  conv_lhs => rw [h1]
  simp

private lemma foldlClear_apply {n : ℕ} (cp : Fin n → Option (Fin n)) (xs : List (Fin n)) (w : Fin n) :
    xs.foldl (fun f u => Function.update f u none) cp w = if w ∈ xs then none else cp w := by
  induction xs generalizing cp with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih (Function.update cp a none)]
    by_cases hwas : w ∈ as
    · simp [hwas]
    · by_cases hwa : w = a
      · subst hwa; simp [hwas]
      · simp [hwas, hwa, Function.update_of_ne hwa]

private lemma clearEdges_sub_parent {n : ℕ} {cp parent : Fin n → Option (Fin n)}
    (hle : ∀ u p, cp u = some p → parent u = some p) (xs : List (Fin n)) :
    ∀ u p, clearEdges cp xs u = some p → parent u = some p := by
  intro u p hu
  rw [clearEdges_apply] at hu
  by_cases hmem : u ∈ xs.dropLast
  · simp [hmem] at hu
  · simp only [hmem, ↓reduceIte] at hu
    exact hle u p hu

private lemma routeDemand_sub_parent {n : ℕ} {v : Fin n} {d : Fin n × Fin n}
    {cp parent : Fin n → Option (Fin n)} {acc : List (List ℕ)}
    (hle : ∀ u p, cp u = some p → parent u = some p) :
    ∀ u p, (routeDemand v d cp acc).1 u = some p → parent u = some p := by
  simp only [routeDemand]
  split_ifs
  · exact clearEdges_sub_parent (clearEdges_sub_parent hle _) _
  · exact hle

private lemma routeDemands_sub_parent {n : ℕ} {v : Fin n} {ds : List (Fin n × Fin n)}
    {cp parent : Fin n → Option (Fin n)} {acc : List (List ℕ)}
    (hle : ∀ u p, cp u = some p → parent u = some p) :
    ∀ u p, (routeDemands v ds cp acc).1 u = some p → parent u = some p := by
  induction ds generalizing cp acc with
  | nil => exact hle
  | cons d ds ih =>
    simp only [routeDemands]
    exact ih (routeDemand_sub_parent hle)

private lemma routeDemand_bounds {n : ℕ} (v : Fin n) (d : Fin n × Fin n)
    (cp : Fin n → Option (Fin n)) (acc : List (List ℕ))
    (hacc : ∀ p ∈ acc, p.length ≤ 2 * n + 1 ∧ ∀ x ∈ p, x < n) :
    (routeDemand v d cp acc).2.length ≤ acc.length + 1 ∧
      ∀ p ∈ (routeDemand v d cp acc).2, p.length ≤ 2 * n + 1 ∧ ∀ x ∈ p, x < n := by
  simp only [routeDemand]
  split_ifs with hcond
  · refine ⟨by simp, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hmem
    · refine ⟨?_, fun x hx => ?_⟩
      · have h1 := followUp_length_le_succ cp n d.1
        have h2 := followUp_length_le_succ cp n d.2
        simp only [List.length_map, List.length_append, List.length_tail, List.length_reverse]
        omega
      · simp only [List.mem_map] at hx
        obtain ⟨u, _, rfl⟩ := hx
        exact u.isLt
    · exact hacc p hmem
  · exact ⟨Nat.le_succ _, hacc⟩

private lemma routeDemands_bounds {n : ℕ} (v : Fin n) (ds : List (Fin n × Fin n))
    (cp : Fin n → Option (Fin n)) (acc : List (List ℕ))
    (hacc : ∀ p ∈ acc, p.length ≤ 2 * n + 1 ∧ ∀ x ∈ p, x < n) :
    (routeDemands v ds cp acc).2.length ≤ acc.length + ds.length ∧
      ∀ p ∈ (routeDemands v ds cp acc).2, p.length ≤ 2 * n + 1 ∧ ∀ x ∈ p, x < n := by
  induction ds generalizing cp acc with
  | nil => exact ⟨by simp [routeDemands], hacc⟩
  | cons d ds ih =>
    simp only [routeDemands, List.length_cons]
    have h1 := routeDemand_bounds v d cp acc hacc
    have h2 := ih (routeDemand v d cp acc).1 (routeDemand v d cp acc).2 h1.2
    exact ⟨by omega, h2.2⟩

private lemma routeOrder_bounds (I : RoutingInput) (parent : Fin I.order → Option (Fin I.order))
    (vs : List (Fin I.order)) (cp : Fin I.order → Option (Fin I.order)) (acc : List (List ℕ))
    (hacc : ∀ p ∈ acc, p.length ≤ 2 * I.order + 1 ∧ ∀ x ∈ p, x < I.order) :
    (routeOrder I parent vs cp acc).2.length ≤ acc.length + vs.length * I.demands.length ∧
      ∀ p ∈ (routeOrder I parent vs cp acc).2, p.length ≤ 2 * I.order + 1 ∧ ∀ x ∈ p, x < I.order := by
  induction vs generalizing cp acc with
  | nil => exact ⟨by simp [routeOrder], hacc⟩
  | cons v vs ih =>
    simp only [routeOrder, List.length_cons]
    have h1 := routeDemands_bounds v I.demands cp acc hacc
    have h2 := ih (Function.update (routeDemands v I.demands cp acc).1 v (parent v))
      (routeDemands v I.demands cp acc).2 h1.2
    refine ⟨?_, h2.2⟩
    nlinarith

private lemma peelValid_order_length {I : RoutingInput} {parent : Fin I.order → Option (Fin I.order)}
    {order : List (Fin I.order)} (hpv : PeelValid I parent order) :
    order.length = I.order := by
  have h1 : order.toFinset = Finset.univ := by
    ext v; simp [hpv.mem_all v]
  have h2 := List.toFinset_card_of_nodup hpv.nodup
  rw [h1, Finset.card_univ, Fintype.card_fin] at h2
  exact h2.symm

private lemma encChunks_length_le_fin {n : ℕ} (xs : List (Fin n)) :
    (encChunks (xs.map Fin.val)).length ≤ xs.length * (n + 1) := by
  induction xs with
  | nil => simp [encChunks]
  | cons a as ih =>
    have hsp : encChunks ((a :: as).map Fin.val) = (un a.val ++ [.comma]) ++ encChunks (as.map Fin.val) := by
      simp [encChunks]
    rw [hsp, List.length_append, List.length_cons]
    simp only [List.length_append, List.length_singleton, un, List.length_replicate, List.length_cons, List.length_nil]
    rw [Nat.add_mul, one_mul]
    have ha : a.val < n := a.isLt; omega

private lemma encChunks_demNats_length_le {n : ℕ} (ds : List (Fin n × Fin n)) :
    (encChunks (demNats ds)).length ≤ 2 * ds.length * (n + 1) := by
  induction ds with
  | nil => simp [demNats, encChunks]
  | cons d l ih =>
    have hsp : encChunks (demNats (d :: l)) = (un d.1.val ++ [.comma]) ++ (un d.2.val ++ [.comma]) ++ encChunks (demNats l) := by
      simp [demNats, encChunks, List.append_assoc]
    rw [hsp, List.length_append, List.length_append]
    simp only [List.length_append, List.length_singleton, un, List.length_replicate, List.length_cons, List.length_nil]
    have h1 := d.1.isLt; have h2 := d.2.isLt
    have heq : 2 * (l.length + 1) * (n + 1) = 2 * l.length * (n + 1) + 2 * (n + 1) := by ring
    linarith

private lemma encPathsBody_length_le {n : ℕ} (acc : List (List ℕ))
    (hacc : ∀ p ∈ acc, p.length ≤ 2 * n + 1 ∧ ∀ x ∈ p, x < n) :
    (encPathsBody acc).length ≤ acc.length * ((2 * n + 1) * (n + 1) + 2 * n + 2) := by
  induction acc with
  | nil => simp [encPathsBody]
  | cons p ps ih =>
    have hp := hacc p List.mem_cons_self
    have hps := ih (fun q hq => hacc q (List.mem_cons_of_mem p hq))
    have hp_enc : (p.flatMap encodeNat).length ≤ p.length * (n + 1) := by
      have haux : ∀ (l : List ℕ), (∀ x ∈ l, x < n) → (l.flatMap encodeNat).length ≤ l.length * (n + 1) := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons x xs ihx =>
          intro hlt
          have hx := hlt x List.mem_cons_self
          have hxs := ihx (fun z hz => hlt z (List.mem_cons_of_mem x hz))
          have hnb : (natBits x).length ≤ x := natBits_length_le_succ x
          simp only [List.flatMap_cons, List.length_append, encodeNat_eq_natBits, List.length_cons,
            List.length_nil]
          nlinarith
      exact haux p hp.2
    have hlen_enc : (encodeNat p.length).length ≤ 2 * n + 2 := by
      rw [encodeNat_eq_natBits, List.length_append, List.length_singleton]
      have := natBits_length_le_succ p.length
      omega
    simp only [List.length_cons]
    have hsp : encPathsBody (p :: ps) = (encodeNat p.length ++ p.flatMap encodeNat) ++ encPathsBody ps := by
      simp [encPathsBody, List.append_assoc]
    rw [hsp, List.length_append]
    rw [List.length_append, Nat.add_mul, one_mul]
    have hmul : p.length * (n + 1) ≤ (2 * n + 1) * (n + 1) := Nat.mul_le_mul_right _ hp.1
    omega

private def pFollowUp (dst : FK) : Prog :=
  Prog.seq (.push .flg (.bit true)) (.whileNonEmpty .flg (Prog.seq (.pop .flg) (Prog.seq (pGetOptArr .curPar .u1 .u2 .t1 .t2) (Prog.seq (.push dst .comma) (Prog.seq (pMove .u1 dst) (.ifEmpty .u2 .noop (Prog.seq (.pop .u2) (Prog.seq (pMove .u2 .u1) (.push .flg (.bit true))))))))))

private lemma eval_followUp {n : ℕ} (dst : FK)
    (hd1 : dst ≠ .curPar) (hd2 : dst ≠ .u1) (hd3 : dst ≠ .u2)
    (hd4 : dst ≠ .t1) (hd5 : dst ≠ .t2) (hd6 : dst ≠ .flg)
    (cp : Fin n → Option (Fin n)) (rank : Fin n → ℕ)
    (hrank_lt : ∀ u, rank u < n)
    (hrank_inc : ∀ u p, cp u = some p → rank u < rank p)
    (x : Fin n) (S : FK → List Alphabet)
    (hcp : S .curPar = encOptArr cp) (hu1 : S .u1 = un x.val)
    (hdst : S dst = []) (hu2 : S .u2 = []) (ht1 : S .t1 = []) (ht2 : S .t2 = []) (hflg : S .flg = []) :
    EvalLe (pFollowUp dst) S
      (Function.update (Function.update S .u1 []) dst (encChunks ((followUp cp n x).reverse.map Fin.val)))
      (n * (4 * n * n + 20 * n + 25) + 4) := by
  let S0 := Function.update S .flg [.bit true]
  have hp0 : EvalLe (.push .flg (.bit true)) S S0 1 := by
    simpa [S0, hflg] using eval_push .flg (.bit true) S
  have hloop : ∀ (rem : ℕ) (fuel : ℕ) (y : Fin n) (acc : List ℕ) (T : FK → List Alphabet),
      n - rank y ≤ rem → n - rank y ≤ fuel →
      T .curPar = encOptArr cp → T .u1 = un y.val → T dst = encChunks acc →
      T .u2 = [] → T .t1 = [] → T .t2 = [] → T .flg = [.bit true] →
      EvalLe (.whileNonEmpty .flg (Prog.seq (.pop .flg) (Prog.seq (pGetOptArr .curPar .u1 .u2 .t1 .t2) (Prog.seq (.push dst .comma) (Prog.seq (pMove .u1 dst) (.ifEmpty .u2 .noop (Prog.seq (.pop .u2) (Prog.seq (pMove .u2 .u1) (.push .flg (.bit true))))))))))
        T
        (Function.update (Function.update (Function.update T .u1 []) dst
          (encChunks ((followUp cp fuel y).reverse.map Fin.val ++ acc))) .flg [])
        (rem * (4 * n * n + 20 * n + 25) + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro fuel y _ _ hrem
      have := hrank_lt y; omega
    | succ rem ih =>
      intro fuel y acc T hrem hfuel htcp htu1 htdst htu2 htt1 htt2 htflg
      let T1 := Function.update T .flg []
      have e1 : EvalLe (.pop .flg) T T1 1 := by simpa [T1, htflg] using eval_pop .flg T
      have e2 := eval_getOptArr .curPar .u1 .u2 .t1 .t2 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        cp y T1 (by simp [T1, htcp]) (by simp [T1, htu1]) (by simp [T1, htu2])
        (by simp [T1, htt1]) (by simp [T1, htt2])
      let T2 := Function.update T1 .u2 (encOptVal (cp y))
      let T3 := Function.update T2 dst (.comma :: T2 dst)
      have e3 : EvalLe (.push dst .comma) T2 T3 1 := eval_push dst .comma T2
      have e4 := eval_move .u1 dst hd2.symm T3
      let T4 := Function.update (Function.update T3 .u1 []) dst ((T3 .u1).reverse ++ T3 dst)
      have hT4_u2 : T4 .u2 = encOptVal (cp y) := by simp [T4, T3, T2, hd3.symm]
      have hT4_dst : T4 dst = encChunks (y.val :: acc) := by
        simp [T4, T3, T2, T1, hd2, hd2.symm, hd3, hd6, htu1, htdst, encChunks, un_reverse]
      have hT3_u1_len : (T3 .u1).length ≤ n := by
        simp only [T3, T2, T1, Function.update_of_ne hd2.symm, Function.update_of_ne (by decide : FK.u1 ≠ .u2),
          Function.update_of_ne (by decide : FK.u1 ≠ .flg), htu1, un, List.length_replicate]
        exact le_of_lt y.isLt
      cases hcpy : cp y with
      | none =>
        have hfu : followUp cp fuel y = [y] := by cases fuel <;> simp [followUp, hcpy]
        have e5 : EvalLe (.ifEmpty .u2 .noop (Prog.seq (.pop .u2) (Prog.seq (pMove .u2 .u1) (.push .flg (.bit true))))) T4 T4 2 :=
          eval_ifEmpty_true (by simp [hT4_u2, hcpy, encOptVal]) (eval_noop T4)
        have e6 : EvalLe (.whileNonEmpty .flg (Prog.seq (.pop .flg) (Prog.seq (pGetOptArr .curPar .u1 .u2 .t1 .t2) (Prog.seq (.push dst .comma) (Prog.seq (pMove .u1 dst) (.ifEmpty .u2 .noop (Prog.seq (.pop .u2) (Prog.seq (pMove .u2 .u1) (.push .flg (.bit true)))))))))) T4 T4 1 :=
          eval_whileNonEmpty_nil (by simp [T4, T3, T2, T1, hd6.symm])
        have hT4_eq : T4 = Function.update (Function.update (Function.update T .u1 []) dst
            (encChunks ((followUp cp fuel y).reverse.map Fin.val ++ acc))) .flg [] := by
          funext z
          by_cases z1 : z = .flg
          · subst z1; simp [T4, T3, T2, T1, hd6.symm]
          · by_cases z2 : z = dst
            · subst z2; simp [hT4_dst, z1, hfu]
            · by_cases z3 : z = .u1
              · subst z3; simp [T4, z1, z2]
              · by_cases z4 : z = .u2
                · subst z4; simp [hT4_u2, hcpy, encOptVal, htu2, z1, z2, z3]
                · simp [T4, T3, T2, T1, z1, z2, z3, z4]
        have e4' := e4.cast hT4_eq
        rw [hT4_eq] at e5 e6
        refine (eval_whileNonEmpty_cons (by simp [htflg]) (e1.seq (e2.seq (e3.seq (e4'.seq e5)))) e6).mono ?_
        have hmul : 4 * n * n + 20 * n + 25 ≤ (rem + 1) * (4 * n * n + 20 * n + 25) :=
          Nat.le_mul_of_pos_left _ (by omega)
        nlinarith
      | some p =>
        have hlt_p : rank y < rank p := hrank_inc y p hcpy
        have hp_lt : rank p < n := hrank_lt p
        have hfuel_pos : 1 ≤ fuel := by omega
        obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
        have hfu : followUp cp (fuel' + 1) y = y :: followUp cp fuel' p := by simp [followUp, hcpy]
        let T5 := Function.update T4 .u2 (un p.val)
        have e5a : EvalLe (.pop .u2) T4 T5 1 := by
          simpa [T5, hT4_u2, hcpy, encOptVal] using eval_pop .u2 T4
        have e5b := eval_move .u2 .u1 (by decide) T5
        let T6 := Function.update (Function.update T5 .u2 []) .u1 ((T5 .u2).reverse ++ T5 .u1)
        let T7 := Function.update T6 .flg [.bit true]
        have e5c : EvalLe (.push .flg (.bit true)) T6 T7 1 := by
          have hfl6 : T6 .flg = [] := by simp [T6, T5, T4, T3, T2, T1, hd6.symm]
          simpa [T7, hfl6] using eval_push .flg (.bit true) T6
        have e5 : EvalLe (.ifEmpty .u2 .noop (Prog.seq (.pop .u2) (Prog.seq (pMove .u2 .u1) (.push .flg (.bit true)))))
            T4 T7 (2 * n + 4) := by
          refine (eval_ifEmpty_false (by simp [hT4_u2, hcpy, encOptVal]) (e5a.seq (e5b.seq e5c))).mono ?_
          simp only [T5, Function.update_self, un, List.length_replicate]
          have := p.isLt; omega
        have hrec := ih fuel' p (y.val :: acc) T7 (by omega) (by omega)
          (by simp [T7, T6, T5, T4, T3, T2, T1, hd1.symm, htcp])
          (by simp [T7, T6, T5, T4, hd2.symm, un_reverse])
          (by simp [T7, T6, T5, hd2, hd3, hd6, hT4_dst])
          (by simp [T7, T6])
          (by simp [T7, T6, T5, T4, T3, T2, T1, hd4.symm, htt1])
          (by simp [T7, T6, T5, T4, T3, T2, T1, hd5.symm, htt2])
          (by simp [T7])
        have hT7_fin : Function.update (Function.update (Function.update T7 .u1 []) dst
              (encChunks ((followUp cp fuel' p).reverse.map Fin.val ++ y.val :: acc))) .flg [] =
            Function.update (Function.update (Function.update T .u1 []) dst
              (encChunks ((followUp cp (fuel' + 1) y).reverse.map Fin.val ++ acc))) .flg [] := by
          funext z
          by_cases z1 : z = .flg
          · subst z1; simp
          · by_cases z2 : z = dst
            · subst z2; simp [z1, hfu, List.append_assoc]
            · by_cases z3 : z = .u1
              · subst z3; simp [z1, z2]
              · by_cases z4 : z = .u2
                · subst z4; simp [T7, T6, htu2, z1, z2, z3]
                · simp [T7, T6, T5, T4, T3, T2, T1, z1, z2, z3, z4]
        rw [hT7_fin] at hrec
        refine (eval_whileNonEmpty_cons (by simp [htflg]) (e1.seq (e2.seq (e3.seq (e4.seq e5)))) hrec).mono ?_
        nlinarith
  have hmain := hloop n n x [] S0 (by omega) (by omega)
    (by simp [S0, hcp]) (by simp [S0, hu1]) (by simp [S0, hd6, hdst, encChunks])
    (by simp [S0, hu2]) (by simp [S0, ht1]) (by simp [S0, ht2]) (by simp [S0])
  have hfin : Function.update (Function.update (Function.update S0 .u1 []) dst
        (encChunks ((followUp cp n x).reverse.map Fin.val ++ []))) .flg [] =
      Function.update (Function.update S .u1 []) dst (encChunks ((followUp cp n x).reverse.map Fin.val)) := by
    funext z
    by_cases z1 : z = .flg
    · subst z1; simp [hflg, hd6.symm]
    · by_cases z2 : z = dst
      · subst z2; simp [z1]
      · by_cases z3 : z = .u1
        · subst z3; simp [z1, z2]
        · simp [S0, z1, z2, z3]
  rw [hfin] at hmain
  exact (hp0.seq hmain).mono (by omega)

private def pClearAndEncode (src : FK) : Prog :=
  .whileNonEmpty src (Prog.seq (pMoveUntil .comma src .u1) (Prog.seq (pSetOptArr .curPar .u1 .u2 .t1 .t2) (Prog.seq (pPrependNat .u1 .t1 .t2 .res) (.push .t3 .blank))))

private lemma eval_clearAndEncode {n : ℕ} (src : FK)
    (h1 : src ≠ .curPar) (h2 : src ≠ .u1) (h3 : src ≠ .u2)
    (h4 : src ≠ .t1) (h5 : src ≠ .t2) (h6 : src ≠ .res) (h7 : src ≠ .t3)
    (xs : List (Fin n)) (cp : Fin n → Option (Fin n)) (res0 : List Alphabet) (cnt : ℕ)
    (S : FK → List Alphabet)
    (hsrc : S src = encChunks (xs.map Fin.val))
    (hcp : S .curPar = encOptArr cp) (hres : S .res = res0) (ht3 : S .t3 = un cnt)
    (hu1 : S .u1 = []) (hu2 : S .u2 = []) (ht1 : S .t1 = []) (ht2 : S .t2 = []) :
    EvalLe (pClearAndEncode src) S
      (Function.update (Function.update (Function.update (Function.update S src [])
        .curPar (encOptArr (xs.foldl (fun f u => Function.update f u none) cp)))
        .res ((xs.reverse.map Fin.val).flatMap encodeNat ++ res0))
        .t3 (un (cnt + xs.length)))
      (xs.length * (9 * n * n + 40 * n + 35) + 1) := by
  induction xs generalizing cp res0 cnt S with
  | nil =>
    have hsrc0 : S src = [] := by simpa [encChunks] using hsrc
    have hupd : Function.update (Function.update (Function.update (Function.update S src [])
        .curPar (encOptArr cp)) .res res0) .t3 (un cnt) = S := by
      funext z
      by_cases z1 : z = .t3
      · subst z1; simp [ht3]
      · by_cases z2 : z = .res
        · subst z2; simp [z1, hres]
        · by_cases z3 : z = .curPar
          · subst z3; simp [z1, z2, hcp]
          · by_cases z4 : z = src
            · subst z4; simp [z1, z2, z3, hsrc0]
            · simp [z1, z2, z3, z4]
    simp only [List.foldl_nil, List.reverse_nil, List.map_nil, List.flatMap_nil, List.nil_append,
      List.length_nil, Nat.add_zero]
    rw [hupd]
    exact (eval_whileNonEmpty_nil hsrc0).mono (by simp)
  | cons u rest ih =>
    have hsrc_sp : S src = un u.val ++ .comma :: encChunks (rest.map Fin.val) := by
      simpa [encChunks] using hsrc
    have e1 := eval_moveUntil .comma src .u1 h2 S (un u.val) (encChunks (rest.map Fin.val))
      (un_no_comma u.val) hsrc_sp
    let S1 := Function.update (Function.update S src (encChunks (rest.map Fin.val)))
      .u1 ((un u.val).reverse ++ S .u1)
    have hS1_u1 : S1 .u1 = un u.val := by simp [S1, hu1, un_reverse]
    have e2 := eval_setOptArr .curPar .u1 .u2 .t1 .t2 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      cp u none S1 (by simp [S1, h1.symm, hcp]) hS1_u1
      (by simp [S1, h3.symm, hu2, encOptVal]) (by simp [S1, h4.symm, ht1]) (by simp [S1, h5.symm, ht2])
    let S2 := Function.update (Function.update S1 .curPar (encOptArr (Function.update cp u none))) .u2 []
    have e3 := eval_prependNat .u1 .t1 .t2 .res (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) u.val S2
      (by simp [S2, hS1_u1]) (by simp [S2, S1, h4.symm, ht1]) (by simp [S2, S1, h5.symm, ht2])
    let S3 := Function.update (Function.update S2 .u1 []) .res (encodeNat u.val ++ S2 .res)
    let S4 := Function.update S3 .t3 (.blank :: S3 .t3)
    have e4 : EvalLe (.push .t3 .blank) S3 S4 1 := eval_push .t3 .blank S3
    have hrec := ih (Function.update cp u none) (encodeNat u.val ++ res0) (cnt + 1) S4
      (by simp [S4, S3, S2, S1, h7, h6, h2, h3, h1])
      (by simp [S4, S3, S2])
      (by simp [S4, S3, S2, S1, h6.symm, hres])
      (by simp [S4, S3, S2, S1, h7.symm, ht3, un, List.replicate_succ])
      (by simp [S4, S3])
      (by simp [S4, S3, S2])
      (by simp [S4, S3, S2, S1, h4.symm, ht1])
      (by simp [S4, S3, S2, S1, h5.symm, ht2])
    have hstk : Function.update (Function.update (Function.update (Function.update S4 src [])
          .curPar (encOptArr (rest.foldl (fun f w => Function.update f w none) (Function.update cp u none))))
          .res ((rest.reverse.map Fin.val).flatMap encodeNat ++ (encodeNat u.val ++ res0)))
          .t3 (un (cnt + 1 + rest.length)) =
        Function.update (Function.update (Function.update (Function.update S src [])
          .curPar (encOptArr ((u :: rest).foldl (fun f w => Function.update f w none) cp)))
          .res (((u :: rest).reverse.map Fin.val).flatMap encodeNat ++ res0))
          .t3 (un (cnt + (u :: rest).length)) := by
      funext z
      by_cases z1 : z = .t3
      · subst z1; have : cnt + 1 + rest.length = cnt + (u :: rest).length := by simp; omega
        simp [this]
      · by_cases z2 : z = .res
        · subst z2; simp [z1, List.reverse_cons, List.append_assoc]
        · by_cases z3 : z = .curPar
          · subst z3; simp [z1, z2]
          · by_cases z4 : z = src
            · subst z4; simp [z1, z2, z3]
            · by_cases z5 : z = .u1
              · subst z5; simp [S4, S3, hu1, z1, z2, z3, z4]
              · by_cases z6 : z = .u2
                · subst z6; simp [S4, S3, S2, hu2, z1, z2, z3, z4, z5]
                · simp [S4, S3, S2, S1, z1, z2, z3, z4, z5, z6]
    rw [hstk] at hrec
    have hne : S src ≠ [] := by rw [hsrc_sp]; cases un u.val <;> simp
    refine (eval_whileNonEmpty_cons hne (e1.seq (e2.seq (e3.seq e4))) hrec).mono ?_
    simp only [un, List.length_replicate, List.length_cons]
    have hu_lt := u.isLt
    nlinarith

private def pRouteDemand : Prog :=
  Prog.seq (pCopyUntil .comma .ps .u1 .t1) (Prog.seq (pMove .t1 .ps) (Prog.seq (pEqUnary .u1 .vCur .t1 .t2 .flg) (Prog.seq (pDrain .u1) (Prog.seq (.ifEmpty .flg .noop (Prog.seq (.pop .flg) (Prog.seq (pCopyUntil .comma .pt .u1 .t1) (Prog.seq (pMove .t1 .pt) (Prog.seq (pEqUnary .u1 .vCur .t1 .t2 .flg) (pDrain .u1)))))) (.ifEmpty .flg (Prog.seq (pDrain .ps) (pDrain .pt)) (Prog.seq (.pop .flg) (Prog.seq (pSkipUntil .comma .pt) (Prog.seq (pRevChunks .pt .c2) (Prog.seq (pClearAndEncode .c2) (Prog.seq (pMoveUntil .comma .ps .u1) (Prog.seq (pPrependNat .u1 .t1 .t2 .res) (Prog.seq (.push .t3 .blank) (Prog.seq (pClearAndEncode .ps) (Prog.seq (pPrependNat .t3 .t1 .t2 .res) (.push .resCnt .blank)))))))))))))))

private lemma eval_routeDemand {n : ℕ} (v : Fin n) (d : Fin n × Fin n)
    (cp : Fin n → Option (Fin n)) (acc : List (List ℕ)) (S : Stks)
    (hv : S.vCur = un v.val) (hcp : S.curPar = encOptArr cp)
    (hres : S.res = encPathsBody acc) (hcnt : S.resCnt = un acc.length)
    (hps : S.ps = encChunks ((followUp cp n d.1).reverse.map Fin.val))
    (hpt : S.pt = encChunks ((followUp cp n d.2).reverse.map Fin.val))
    (hu1 : S.u1 = []) (hu2 : S.u2 = []) (hc2 : S.c2 = [])
    (ht1 : S.t1 = []) (ht2 : S.t2 = []) (ht3 : S.t3 = []) (hflg : S.flg = []) :
    let r := routeDemand v d cp acc
    EvalLe pRouteDemand S.toFun
      { S with curPar := encOptArr r.1, res := encPathsBody r.2, resCnt := un r.2.length, ps := [], pt := [] }.toFun
      (20 * n * n * n + 140 * n * n + 320 * n + 200) := by
  let psL := followUp cp n d.1
  let ptL := followUp cp n d.2
  have hps_ne : psL ≠ [] := followUp_ne_nil cp n d.1
  have hpt_ne : ptL ≠ [] := followUp_ne_nil cp n d.2
  let a := psL.getLast hps_ne
  let b := ptL.getLast hpt_ne
  have hps_last : psL.getLast? = some a := List.getLast?_eq_some_getLast hps_ne
  have hpt_last : ptL.getLast? = some b := List.getLast?_eq_some_getLast hpt_ne
  have hps_rev := list_reverse_of_getLast hps_last
  have hpt_rev := list_reverse_of_getLast hpt_last
  have hps_len : psL.length ≤ n + 1 := followUp_length_le_succ cp n d.1
  have hpt_len : ptL.length ≤ n + 1 := followUp_length_le_succ cp n d.2
  have hps_enc : S.ps = un a.val ++ .comma :: encChunks (psL.dropLast.reverse.map Fin.val) := by
    rw [hps]; change encChunks (psL.reverse.map Fin.val) = _; rw [hps_rev.2]; simp [encChunks]
  have hpt_enc : S.pt = un b.val ++ .comma :: encChunks (ptL.dropLast.reverse.map Fin.val) := by
    rw [hpt]; change encChunks (ptL.reverse.map Fin.val) = _; rw [hpt_rev.2]; simp [encChunks]
  -- 1. Check a = v
  let S1 : Stks := { S with ps := encChunks (psL.dropLast.reverse.map Fin.val), u1 := un a.val, t1 := .comma :: un a.val }
  have e1 : EvalLe (pCopyUntil .comma .ps .u1 .t1) S.toFun S1.toFun (2 * n + 2) := by
    refine ((eval_copyUntil .comma .ps .u1 .t1 (by decide) (by decide) (by decide) S.toFun      (un a.val) (encChunks (psL.dropLast.reverse.map Fin.val)) (un_no_comma a.val) hps_enc).cast
      (by simp [S1, hu1, ht1, un_reverse, update_stks, Stks.set])).mono ?_; simp only [un, List.length_replicate]; have := a.isLt; omega
  let S2 : Stks := { S with u1 := un a.val }
  have e2 : EvalLe (pMove .t1 .ps) S1.toFun S2.toFun (2 * n + 3) := by
    refine ((eval_move .t1 .ps (by decide) S1.toFun).cast
      (by cases S; dsimp only at *; simp [S1, S2, ht1, hps_enc, un_reverse, update_stks, Stks.set])).mono ?_; simp only [S1, Stks.toFun, List.length_cons, un, List.length_replicate]
    have := a.isLt; omega
  let S3 : Stks := { S2 with flg := if a.val = v.val then [.bit true] else [] }
  have e3 : EvalLe (pEqUnary .u1 .vCur .t1 .t2 .flg) S2.toFun S3.toFun (24 * n + 20) := by
    refine ((eval_eqUnary .u1 .vCur .t1 .t2 .flg (by decide) (by decide) (by decide) (by decide)      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      a.val v.val S2.toFun rfl hv ht1 ht2 hflg).cast
      (by simp [S2, S3, update_stks, Stks.set])).mono ?_; have := a.isLt; have := v.isLt; omega
  let S4 : Stks := { S with flg := if a.val = v.val then [.bit true] else [] }
  have e4 : EvalLe (pDrain .u1) S3.toFun S4.toFun (2 * n + 1) := by
    refine ((eval_drain .u1 S3.toFun).cast
      (by cases S; dsimp only at *; simp [S3, S4, S2, hu1, update_stks, Stks.set])).mono ?_; simp only [S3, S2, Stks.toFun, un, List.length_replicate]
    have := a.isLt; omega
  -- 2. Check b = v if a = v
  let ok : Bool := decide (a = v ∧ b = v)
  let S5 : Stks := { S with flg := if ok then [.bit true] else [] }
  have e5 : EvalLe (.ifEmpty .flg .noop (Prog.seq (.pop .flg) (Prog.seq (pCopyUntil .comma .pt .u1 .t1) (Prog.seq (pMove .t1 .pt) (Prog.seq (pEqUnary .u1 .vCur .t1 .t2 .flg) (pDrain .u1))))))
      S4.toFun S5.toFun (30 * n + 30) := by
    by_cases hav : a = v
    · have hav' : a.val = v.val := congrArg Fin.val hav
      have hne4 : S4.toFun .flg ≠ [] := by simp [S4, Stks.toFun, hav']
      let T1 : Stks := S
      have f1 : EvalLe (.pop .flg) S4.toFun T1.toFun 1 :=
        (eval_pop .flg S4.toFun).cast (by cases S; dsimp only at *; simp [S4, T1, hav', hflg, update_stks, Stks.set])
      let T2 : Stks := { S with pt := encChunks (ptL.dropLast.reverse.map Fin.val), u1 := un b.val, t1 := .comma :: un b.val }
      have f2 : EvalLe (pCopyUntil .comma .pt .u1 .t1) T1.toFun T2.toFun (2 * n + 2) := by
        refine ((eval_copyUntil .comma .pt .u1 .t1 (by decide) (by decide) (by decide) T1.toFun          (un b.val) (encChunks (ptL.dropLast.reverse.map Fin.val)) (un_no_comma b.val) hpt_enc).cast
          (by simp [T1, T2, hu1, ht1, un_reverse, update_stks, Stks.set])).mono ?_; simp only [un, List.length_replicate]; have := b.isLt; omega
      let T3 : Stks := { S with u1 := un b.val }
      have f3 : EvalLe (pMove .t1 .pt) T2.toFun T3.toFun (2 * n + 3) := by
        refine ((eval_move .t1 .pt (by decide) T2.toFun).cast
          (by cases S; dsimp only at *; simp [T2, T3, ht1, hpt_enc, un_reverse, update_stks, Stks.set])).mono ?_; simp only [T2, Stks.toFun, List.length_cons, un, List.length_replicate]
        have := b.isLt; omega
      let T4 : Stks := { T3 with flg := if b.val = v.val then [.bit true] else [] }
      have f4 : EvalLe (pEqUnary .u1 .vCur .t1 .t2 .flg) T3.toFun T4.toFun (24 * n + 20) := by
        refine ((eval_eqUnary .u1 .vCur .t1 .t2 .flg (by decide) (by decide) (by decide) (by decide)          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          b.val v.val T3.toFun rfl hv ht1 ht2 hflg).cast
          (by simp [T3, T4, update_stks, Stks.set])).mono ?_; have := b.isLt; have := v.isLt; omega
      have hbv_iff : (b.val = v.val) ↔ (ok = true) := by simp [ok, hav, Fin.ext_iff]
      have f5 : EvalLe (pDrain .u1) T4.toFun S5.toFun (2 * n + 1) := by
        refine ((eval_drain .u1 T4.toFun).cast
          (by cases S; dsimp only at *; simp [T4, S5, T3, hu1, hbv_iff, update_stks, Stks.set])).mono ?_; simp only [T4, T3, Stks.toFun, un, List.length_replicate]
        have := b.isLt; omega
      exact (eval_ifEmpty_false hne4 (f1.seq (f2.seq (f3.seq (f4.seq f5))))).mono (by omega)
    · have hav' : a.val ≠ v.val := fun h => hav (Fin.ext h)
      have hok : ok = false := by simp [ok, hav]
      have hS45 : S4 = S5 := by simp [S4, S5, hav', hok]
      rw [hS45]
      exact (eval_ifEmpty_true (by simp [S5, Stks.toFun, hok]) (eval_noop S5.toFun)).mono (by omega)
  -- 3. Accept or reject
  have hcond_iff : (psL.getLast? = some v ∧ ptL.getLast? = some v) ↔ (a = v ∧ b = v) := by
    simp [hps_last, hpt_last]
  have hps_chunks_len : (encChunks (psL.reverse.map Fin.val)).length ≤ (n + 1) * (n + 1) := by
    have := encChunks_length_le_fin psL.reverse
    rw [List.length_reverse] at this; exact le_trans this (Nat.mul_le_mul_right _ hps_len)
  have hpt_chunks_len : (encChunks (ptL.reverse.map Fin.val)).length ≤ (n + 1) * (n + 1) := by
    have := encChunks_length_le_fin ptL.reverse
    rw [List.length_reverse] at this; exact le_trans this (Nat.mul_le_mul_right _ hpt_len)
  by_cases hab : a = v ∧ b = v
  · rcases hab with ⟨hav, hbv⟩
    have hok : ok = true := by simp [ok, hav, hbv]
    have hrd : routeDemand v d cp acc =
        (clearEdges (clearEdges cp psL) ptL, ((psL ++ ptL.reverse.tail).map Fin.val) :: acc) := by
      simp only [routeDemand]; rw [if_pos (hcond_iff.mpr ⟨hav, hbv⟩)]
    let T1 : Stks := S
    have g1 : EvalLe (.pop .flg) S5.toFun T1.toFun 1 :=
      (eval_pop .flg S5.toFun).cast (by cases S; dsimp only at *; simp [S5, T1, hok, hflg, update_stks, Stks.set])
    let T2 : Stks := { S with pt := encChunks (ptL.dropLast.reverse.map Fin.val) }
    have g2 : EvalLe (pSkipUntil .comma .pt) T1.toFun T2.toFun (2 * n + 2) := by
      refine ((eval_skipUntil .comma .pt T1.toFun (un b.val)        (encChunks (ptL.dropLast.reverse.map Fin.val)) (un_no_comma b.val) hpt_enc).cast
        (by simp [T1, T2, update_stks, Stks.set])).mono ?_; simp only [un, List.length_replicate]; have := b.isLt; omega
    let T3 : Stks := { T2 with pt := [], c2 := encChunks (ptL.dropLast.map Fin.val) }
    have g3 : EvalLe (pRevChunks .pt .c2) T2.toFun T3.toFun (2 * (n + 1) * (n + 1) + 3 * (n + 1) + 1) := by
      refine ((eval_revChunks .pt .c2 (by decide) (ptL.dropLast.reverse.map Fin.val) [] T2.toFun        rfl (by simp [T2, Stks.toFun, hc2, encChunks])).cast
        (by simp [T2, T3, List.map_reverse, update_stks, Stks.set])).mono ?_
      have hdl : ptL.dropLast.length ≤ n + 1 := by simp; omega
      have hcl : (encChunks (ptL.dropLast.reverse.map Fin.val)).length ≤ (n + 1) * (n + 1) := by
        have := encChunks_length_le_fin ptL.dropLast.reverse
        rw [List.length_reverse] at this; exact le_trans this (Nat.mul_le_mul_right _ hdl)
      simp only [List.length_map, List.length_reverse]
      nlinarith
    let cp1 := ptL.dropLast.foldl (fun f u => Function.update f u none) cp
    let res1 := (ptL.dropLast.reverse.map Fin.val).flatMap encodeNat ++ encPathsBody acc
    let T4 : Stks := { T3 with c2 := [], curPar := encOptArr cp1, res := res1, t3 := un ptL.dropLast.length }
    have g4 : EvalLe (pClearAndEncode .c2) T3.toFun T4.toFun ((n + 1) * (9 * n * n + 40 * n + 35) + 1) := by
      refine ((eval_clearAndEncode .c2 (by decide) (by decide) (by decide) (by decide)        (by decide) (by decide) (by decide) ptL.dropLast cp (encPathsBody acc) 0 T3.toFun
        rfl (by simp [T3, T2, Stks.toFun, hcp]) (by simp [T3, T2, Stks.toFun, hres])
        (by simp [T3, T2, Stks.toFun, ht3, un]) (by simp [T3, T2, Stks.toFun, hu1])
        (by simp [T3, T2, Stks.toFun, hu2]) (by simp [T3, T2, Stks.toFun, ht1])
        (by simp [T3, T2, Stks.toFun, ht2])).cast
        (by simp [T3, T4, cp1, res1, update_stks, Stks.set])).mono ?_
      have hdl : ptL.dropLast.length ≤ n + 1 := by simp; omega
      nlinarith
    let T5 : Stks := { T4 with ps := encChunks (psL.dropLast.reverse.map Fin.val), u1 := un a.val }
    have g5 : EvalLe (pMoveUntil .comma .ps .u1) T4.toFun T5.toFun (2 * n + 2) := by
      refine ((eval_moveUntil .comma .ps .u1 (by decide) T4.toFun (un a.val)        (encChunks (psL.dropLast.reverse.map Fin.val)) (un_no_comma a.val)
        (by simp [T4, T3, T2, Stks.toFun, hps_enc])).cast
        (by simp [T4, T5, T3, T2, hu1, un_reverse, update_stks, Stks.set])).mono ?_; simp only [un, List.length_replicate]; have := a.isLt; omega
    let res2 := encodeNat a.val ++ res1
    let T6 : Stks := { T5 with u1 := [], res := res2 }
    have g6 : EvalLe (pPrependNat .u1 .t1 .t2 .res) T5.toFun T6.toFun (n * (5 * n + 14) + 6) := by
      refine ((eval_prependNat .u1 .t1 .t2 .res (by decide) (by decide) (by decide)        (by decide) (by decide) (by decide) a.val T5.toFun rfl
        (by simp [T5, T4, T3, T2, Stks.toFun, ht1]) (by simp [T5, T4, T3, T2, Stks.toFun, ht2])).cast
        (by simp [T5, T6, T4, res2, update_stks, Stks.set])).mono ?_; have := a.isLt; nlinarith
    let T7 : Stks := { T6 with t3 := un (ptL.dropLast.length + 1) }
    have g7 : EvalLe (.push .t3 .blank) T6.toFun T7.toFun 1 :=
      (eval_push .t3 .blank T6.toFun).cast
        (by simp [T6, T7, T5, T4, un, List.replicate_succ, update_stks, Stks.set])
    let cp2 := psL.dropLast.reverse.foldl (fun f u => Function.update f u none) cp1
    let path := (psL ++ ptL.reverse.tail).map Fin.val
    let res3 := path.flatMap encodeNat ++ encPathsBody acc
    have hres3_eq : (psL.dropLast.reverse.reverse.map Fin.val).flatMap encodeNat ++ res2 = res3 := by
      simp only [List.reverse_reverse, res2, res1, res3, path]
      rw [hps_rev.1, hpt_rev.2]
      simp [List.append_assoc]
    have hcp2_eq : cp2 = clearEdges (clearEdges cp psL) ptL := by
      funext w
      simp only [cp2, cp1, foldlClear_apply, clearEdges_apply, List.mem_reverse]
      by_cases h1 : w ∈ ptL.dropLast <;> by_cases h2 : w ∈ psL.dropLast <;> simp [h1, h2]
    have hlen_path : ptL.dropLast.length + 1 + psL.dropLast.reverse.length = path.length := by
      simp only [path, List.length_map, List.length_append, List.length_tail, List.length_reverse,
        List.length_dropLast]
      have h1 : 1 ≤ psL.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hps_ne |>.ne')
      have h2 : 1 ≤ ptL.length := Nat.pos_of_ne_zero (List.length_pos_iff.mpr hpt_ne |>.ne')
      omega
    let T8 : Stks := { T7 with ps := [], curPar := encOptArr (clearEdges (clearEdges cp psL) ptL), res := res3, t3 := un path.length }
    have g8 : EvalLe (pClearAndEncode .ps) T7.toFun T8.toFun ((n + 1) * (9 * n * n + 40 * n + 35) + 1) := by
      refine ((eval_clearAndEncode .ps (by decide) (by decide) (by decide) (by decide)        (by decide) (by decide) (by decide) psL.dropLast.reverse cp1 res2 (ptL.dropLast.length + 1) T7.toFun
        rfl (by simp [T7, T6, T5, T4, Stks.toFun]) (by simp [T7, T6, Stks.toFun])
        (by simp [T7, Stks.toFun]) (by simp [T7, T6, Stks.toFun])
        (by simp [T7, T6, T5, T4, T3, T2, Stks.toFun, hu2])
        (by simp [T7, T6, T5, T4, T3, T2, Stks.toFun, ht1])
        (by simp [T7, T6, T5, T4, T3, T2, Stks.toFun, ht2])).cast
        (by simp only [T7, T8, update_stks, Stks.set, Stks.toFun_eq_iff, hcp2_eq, hres3_eq, hlen_path, cp2, res3, path])).mono ?_
      have hdl : psL.dropLast.reverse.length ≤ n + 1 := by simp; omega
      nlinarith
    let T9 : Stks := { T8 with t3 := [], res := encPathsBody (path :: acc) }
    have g9 : EvalLe (pPrependNat .t3 .t1 .t2 .res) T8.toFun T9.toFun
        ((2 * n + 1) * (5 * (2 * n + 1) + 14) + 6) := by
      refine ((eval_prependNat .t3 .t1 .t2 .res (by decide) (by decide) (by decide)        (by decide) (by decide) (by decide) path.length T8.toFun rfl
        (by simp [T8, T7, T6, T5, T4, T3, T2, Stks.toFun, ht1])
        (by simp [T8, T7, T6, T5, T4, T3, T2, Stks.toFun, ht2])).cast
        (by simp [T8, T9, res3, encPathsBody, List.append_assoc, update_stks, Stks.set])).mono ?_
      have hpl : path.length ≤ 2 * n + 1 := by
        simp only [path, List.length_map, List.length_append, List.length_tail, List.length_reverse]
        omega
      nlinarith
    let T10 : Stks := { S with curPar := encOptArr (clearEdges (clearEdges cp psL) ptL), res := encPathsBody (path :: acc), resCnt := un (path :: acc).length, ps := [], pt := [] }
    have g10 : EvalLe (.push .resCnt .blank) T9.toFun T10.toFun 1 :=
      (eval_push .resCnt .blank T9.toFun).cast
        (by cases S; dsimp only at *; simp [T9, T10, T8, T7, T6, T5, T4, T3, T2, hcnt, hu1, hc2, ht3,
          un, List.replicate_succ, update_stks, Stks.set])
    have e6 := eval_ifEmpty_false (k := .flg) (t := Prog.seq (pDrain .ps) (pDrain .pt)) (by simp [S5, hok])
      (g1.seq (g2.seq (g3.seq (g4.seq (g5.seq (g6.seq (g7.seq (g8.seq (g9.seq g10)))))))))
    change EvalLe pRouteDemand S.toFun _ _
    rw [hrd]
    refine (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6))))).mono ?_
    ring_nf; omega
  · have hok : ok = false := by simp [ok]; exact fun h1 h2 => hab ⟨h1, h2⟩
    have hrd : routeDemand v d cp acc = (cp, acc) := by
      simp only [routeDemand]; rw [if_neg (fun h => hab (hcond_iff.mp h))]
    let T1 : Stks := { S5 with ps := [] }
    have g1 : EvalLe (pDrain .ps) S5.toFun T1.toFun (2 * ((n + 1) * (n + 1)) + 1) := by
      refine ((eval_drain .ps S5.toFun).cast (by simp [S5, T1])).mono ?_; simp only [S5, Stks.toFun, hps]; linarith [hps_chunks_len]
    let T2 : Stks := { S with curPar := encOptArr cp, res := encPathsBody acc, resCnt := un acc.length, ps := [], pt := [] }
    have g2 : EvalLe (pDrain .pt) T1.toFun T2.toFun (2 * ((n + 1) * (n + 1)) + 1) := by
      refine ((eval_drain .pt T1.toFun).cast
        (by cases S; dsimp only at *; simp [T1, T2, S5, hok, hflg, hcp, hres, hcnt])).mono ?_; simp only [T1, S5, Stks.toFun, hpt]; linarith [hpt_chunks_len]
    change EvalLe pRouteDemand S.toFun _ _
    rw [hrd]
    refine (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (eval_ifEmpty_true (k := .flg) (by simp [S5, hok]) (g1.seq g2))))))).mono ?_
    ring_nf; omega

private def pRouteDemands : Prog :=
  Prog.seq (.whileNonEmpty .dem (Prog.seq (pCopyUntil .comma .dem .u1 .c1) (Prog.seq (pFollowUp .ps) (Prog.seq (pCopyUntil .comma .dem .u1 .c1) (Prog.seq (pFollowUp .pt) (pRouteDemand)))))) (pMove .c1 .dem)

private lemma eval_routeDemands {n : ℕ} (v : Fin n) (ds : List (Fin n × Fin n))
    (cp parent : Fin n → Option (Fin n)) (rank : Fin n → ℕ)
    (hrank_lt : ∀ u, rank u < n)
    (hpar_inc : ∀ u p, parent u = some p → rank u < rank p)
    (hle : ∀ u p, cp u = some p → parent u = some p)
    (acc : List (List ℕ)) (S : Stks)
    (hv : S.vCur = un v.val) (hdem : S.dem = encChunks (demNats ds))
    (hcp : S.curPar = encOptArr cp) (hres : S.res = encPathsBody acc)
    (hcnt : S.resCnt = un acc.length)
    (hps : S.ps = []) (hpt : S.pt = []) (hu1 : S.u1 = []) (hu2 : S.u2 = [])
    (hc1 : S.c1 = []) (hc2 : S.c2 = []) (ht1 : S.t1 = []) (ht2 : S.t2 = [])
    (ht3 : S.t3 = []) (hflg : S.flg = []) :
    let r := routeDemands v ds cp acc
    EvalLe pRouteDemands S.toFun
      { S with curPar := encOptArr r.1, res := encPathsBody r.2, resCnt := un r.2.length }.toFun
      (ds.length * (28 * n * n * n + 180 * n * n + 400 * n + 300) + 2) := by
  have hloop : ∀ (rem : List (Fin n × Fin n)) (pref : List Alphabet)
      (cpCur : Fin n → Option (Fin n)) (accCur : List (List ℕ)),
      (∀ u p, cpCur u = some p → parent u = some p) →
      let T : Stks := { S with dem := encChunks (demNats rem), c1 := pref.reverse, curPar := encOptArr cpCur, res := encPathsBody accCur, resCnt := un accCur.length }
      let r := routeDemands v rem cpCur accCur
      EvalLe (.whileNonEmpty .dem (Prog.seq (pCopyUntil .comma .dem .u1 .c1) (Prog.seq (pFollowUp .ps) (Prog.seq (pCopyUntil .comma .dem .u1 .c1) (Prog.seq (pFollowUp .pt) (pRouteDemand))))))
        T.toFun
        { S with dem := [], c1 := (pref ++ encChunks (demNats rem)).reverse, curPar := encOptArr r.1, res := encPathsBody r.2, resCnt := un r.2.length }.toFun
        (rem.length * (28 * n * n * n + 180 * n * n + 390 * n + 290) + 1) := by
    intro rem
    induction rem with
    | nil =>
      intro pref cpCur accCur _
      simp only [demNats, List.flatMap_nil, encChunks, List.append_nil, routeDemands, List.length_nil]
      exact (eval_whileNonEmpty_nil (k := .dem) rfl).mono (by simp)
    | cons d rest ih =>
      intro pref cpCur accCur hleCur
      let T : Stks := { S with dem := encChunks (demNats (d :: rest)), c1 := pref.reverse, curPar := encOptArr cpCur, res := encPathsBody accCur, resCnt := un accCur.length }
      have hdem1 : T.toFun .dem = un d.1.val ++ .comma :: (un d.2.val ++ .comma :: encChunks (demNats rest)) := by
        simp [T, Stks.toFun, demNats, encChunks, List.append_assoc]
      let pref1 := pref ++ un d.1.val ++ [.comma]
      let T1 : Stks := { T with dem := un d.2.val ++ .comma :: encChunks (demNats rest), u1 := un d.1.val, c1 := pref1.reverse }
      have e1 : EvalLe (pCopyUntil .comma .dem .u1 .c1) T.toFun T1.toFun (2 * n + 2) := by
        refine ((eval_copyUntil .comma .dem .u1 .c1 (by decide) (by decide) (by decide) T.toFun          (un d.1.val) (un d.2.val ++ .comma :: encChunks (demNats rest)) (un_no_comma d.1.val) hdem1).cast
          (by simp [T, T1, hu1, pref1, un_reverse, List.append_assoc, update_stks, Stks.set])).mono ?_; simp only [un, List.length_replicate]; have := d.1.isLt; omega
      let T2 : Stks := { T1 with u1 := [], ps := encChunks ((followUp cpCur n d.1).reverse.map Fin.val) }
      have hrank_cur : ∀ u p, cpCur u = some p → rank u < rank p :=
        fun u p h => hpar_inc u p (hleCur u p h)
      have e2 : EvalLe (pFollowUp .ps) T1.toFun T2.toFun (n * (4 * n * n + 20 * n + 25) + 4) :=
        (eval_followUp .ps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          cpCur rank hrank_lt hrank_cur d.1 T1.toFun rfl rfl hps hu2 ht1 ht2 hflg).cast
          (by simp [T1, T2, update_stks, Stks.set])
      let pref2 := pref1 ++ un d.2.val ++ [.comma]
      let T3 : Stks := { T2 with dem := encChunks (demNats rest), u1 := un d.2.val, c1 := pref2.reverse }
      have e3 : EvalLe (pCopyUntil .comma .dem .u1 .c1) T2.toFun T3.toFun (2 * n + 2) := by
        refine ((eval_copyUntil .comma .dem .u1 .c1 (by decide) (by decide) (by decide) T2.toFun          (un d.2.val) (encChunks (demNats rest)) (un_no_comma d.2.val) rfl).cast
          (by simp [T2, T3, T1, pref2, un_reverse, List.append_assoc, update_stks, Stks.set])).mono ?_; simp only [un, List.length_replicate]; have := d.2.isLt; omega
      let T4 : Stks := { T3 with u1 := [], pt := encChunks ((followUp cpCur n d.2).reverse.map Fin.val) }
      have e4 : EvalLe (pFollowUp .pt) T3.toFun T4.toFun (n * (4 * n * n + 20 * n + 25) + 4) :=
        (eval_followUp .pt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          cpCur rank hrank_lt hrank_cur d.2 T3.toFun rfl rfl hpt hu2 ht1 ht2 hflg).cast
          (by simp [T3, T4, update_stks, Stks.set])
      let rd := routeDemand v d cpCur accCur
      let T5 : Stks := { T4 with curPar := encOptArr rd.1, res := encPathsBody rd.2, resCnt := un rd.2.length, ps := [], pt := [] }
      have e5 : EvalLe pRouteDemand T4.toFun T5.toFun (20 * n * n * n + 140 * n * n + 320 * n + 200) :=
        eval_routeDemand v d cpCur accCur T4 hv rfl rfl rfl rfl rfl rfl hu2 hc2 ht1 ht2 ht3 hflg
      have hrec := ih pref2 rd.1 rd.2 (routeDemand_sub_parent hleCur)
      have hT5_eq : T5 = { S with dem := encChunks (demNats rest), c1 := pref2.reverse, curPar := encOptArr rd.1, res := encPathsBody rd.2, resCnt := un rd.2.length } := by
        cases S; dsimp only at *; simp [T5, T4, T3, T2, T1, T, hps, hpt, hu1]
      have hpref_eq : pref2 ++ encChunks (demNats rest) = pref ++ encChunks (demNats (d :: rest)) := by
        simp [pref2, pref1, demNats, encChunks, List.append_assoc]
      rw [← hT5_eq, hpref_eq] at hrec
      have hne_dem : T.toFun .dem ≠ [] := by rw [hdem1]; cases un d.1.val <;> simp
      refine (eval_whileNonEmpty_cons hne_dem (e1.seq (e2.seq (e3.seq (e4.seq e5)))) hrec).mono ?_
      simp only [List.length_cons]
      nlinarith
  have hmain := hloop ds [] cp acc hle
  have hT0_eq : ({ S with dem := encChunks (demNats ds), c1 := ([] : List Alphabet).reverse, curPar := encOptArr cp, res := encPathsBody acc, resCnt := un acc.length } : Stks) = S := by
    cases S; dsimp only at *; simp [hdem, hc1, hcp, hres, hcnt]
  rw [hT0_eq] at hmain
  let r := routeDemands v ds cp acc
  let S1 : Stks := { S with dem := [], c1 := (encChunks (demNats ds)).reverse, curPar := encOptArr r.1, res := encPathsBody r.2, resCnt := un r.2.length }
  have hdem_len : (encChunks (demNats ds)).length ≤ 2 * ds.length * (n + 1) := encChunks_demNats_length_le ds
  have hmv : EvalLe (pMove .c1 .dem) S1.toFun
      { S with curPar := encOptArr r.1, res := encPathsBody r.2, resCnt := un r.2.length }.toFun
      (4 * ds.length * (n + 1) + 1) := by
    refine ((eval_move .c1 .dem (by decide) S1.toFun).cast
      (by cases S; dsimp only at *; simp [S1, hc1, hdem])).mono ?_; simp only [S1, Stks.toFun, List.length_reverse]; linarith [hdem_len]
  refine ((by simpa using hmain : EvalLe _ S.toFun S1.toFun _).seq hmv).mono ?_
  nlinarith

private def pRouteOrder : Prog :=
  .whileNonEmpty .ord (Prog.seq (pMoveUntil .comma .ord .vCur) (Prog.seq (pRouteDemands) (Prog.seq (pGetOptArr .par .vCur .u2 .t1 .t2) (Prog.seq (pSetOptArr .curPar .vCur .u2 .t1 .t2) (pDrain .vCur)))))

private lemma eval_routeOrder (I : RoutingInput)
    (parent : Fin I.order → Option (Fin I.order)) (order : List (Fin I.order))
    (hpv : PeelValid I parent order) :
    let n := I.order
    let m := I.demands.length
    let S0 : Stks :=
      { nU := un n, dem := encChunks (demNats I.demands), par := encOptArr parent, curPar := encOptArr (fun _ : Fin n => (none : Option (Fin n))), ord := encChunks (order.map Fin.val) }
    let r := routeOrder I parent order (fun _ => none) []
    EvalLe pRouteOrder S0.toFun
      { S0 with ord := [], curPar := encOptArr r.1, res := encPathsBody r.2, resCnt := un r.2.length }.toFun
      (n * (m * (28 * n * n * n + 180 * n * n + 400 * n + 300) + 10 * n * n + 40 * n + 40) + 1) := by
  let n := I.order
  let m := I.demands.length
  let rank : Fin n → ℕ := fun u => order.idxOf u
  have hord_len : order.length = n := peelValid_order_length hpv
  have hrank_lt : ∀ u : Fin n, rank u < n := by
    intro u; rw [← hord_len]; exact List.idxOf_lt_length_iff.mpr (hpv.mem_all u)
  let Sbase : Stks := { nU := un n, dem := encChunks (demNats I.demands), par := encOptArr parent }
  have hloop : ∀ (vs : List (Fin n)) (cp : Fin n → Option (Fin n)) (acc : List (List ℕ)),
      (∀ u p, cp u = some p → parent u = some p) →
      let T : Stks := { Sbase with curPar := encOptArr cp, ord := encChunks (vs.map Fin.val), res := encPathsBody acc, resCnt := un acc.length }
      let r := routeOrder I parent vs cp acc
      EvalLe pRouteOrder T.toFun
        { Sbase with curPar := encOptArr r.1, ord := [], res := encPathsBody r.2, resCnt := un r.2.length }.toFun
        (vs.length * (m * (28 * n * n * n + 180 * n * n + 400 * n + 300) + 10 * n * n + 40 * n + 40) + 1) := by
    intro vs
    induction vs with
    | nil =>
      intro cp acc _
      simp only [List.map_nil, encChunks, List.flatMap_nil, routeOrder, List.length_nil]
      exact (eval_whileNonEmpty_nil (k := .ord) rfl).mono (by simp)
    | cons v rest ih =>
      intro cp acc hle
      let T : Stks := { Sbase with curPar := encOptArr cp, ord := encChunks ((v :: rest).map Fin.val), res := encPathsBody acc, resCnt := un acc.length }
      have hord_sp : T.toFun .ord = un v.val ++ .comma :: encChunks (rest.map Fin.val) := by
        simp [T, Stks.toFun, encChunks]
      let T1 : Stks := { T with ord := encChunks (rest.map Fin.val), vCur := un v.val }
      have e1 : EvalLe (pMoveUntil .comma .ord .vCur) T.toFun T1.toFun (2 * n + 2) := by
        refine ((eval_moveUntil .comma .ord .vCur (by decide) T.toFun (un v.val)          (encChunks (rest.map Fin.val)) (un_no_comma v.val) hord_sp).cast
          (by simp [T, T1, Sbase, un_reverse, update_stks, Stks.set])).mono ?_; simp only [un, List.length_replicate]; have := v.isLt; omega
      let rd := routeDemands v I.demands cp acc
      let T2 : Stks := { T1 with curPar := encOptArr rd.1, res := encPathsBody rd.2, resCnt := un rd.2.length }
      have e2 : EvalLe pRouteDemands T1.toFun T2.toFun
          (m * (28 * n * n * n + 180 * n * n + 400 * n + 300) + 2) :=
        eval_routeDemands v I.demands cp parent rank hrank_lt hpv.parent_rank hle acc T1
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      let T3 : Stks := { T2 with u2 := encOptVal (parent v) }
      have e3 : EvalLe (pGetOptArr .par .vCur .u2 .t1 .t2) T2.toFun T3.toFun (4 * n * (n + 2) + 8 * n + 10) :=
        (eval_getOptArr .par .vCur .u2 .t1 .t2 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          parent v T2.toFun rfl rfl rfl rfl rfl).cast
          (by simp [T2, T3, update_stks, Stks.set])
      let cpNext := Function.update rd.1 v (parent v)
      let T4 : Stks := { T3 with curPar := encOptArr cpNext, u2 := [] }
      have e4 : EvalLe (pSetOptArr .curPar .vCur .u2 .t1 .t2) T3.toFun T4.toFun (4 * n * (n + 2) + 10 * n + 14) :=
        (eval_setOptArr .curPar .vCur .u2 .t1 .t2 (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rd.1 v (parent v) T3.toFun rfl rfl rfl rfl rfl).cast
          (by simp [T3, T4, cpNext, update_stks, Stks.set])
      let T5 : Stks := { T4 with vCur := [] }
      have e5 : EvalLe (pDrain .vCur) T4.toFun T5.toFun (2 * n + 1) := by
        refine ((eval_drain .vCur T4.toFun).cast (by simp [T4, T5, update_stks, Stks.set])).mono ?_; simp only [T4, T3, T2, T1, Stks.toFun, un, List.length_replicate]
        have := v.isLt; omega
      have hleNext : ∀ u p, cpNext u = some p → parent u = some p := by
        intro u p hu
        by_cases huv : u = v
        · subst huv; simpa [cpNext] using hu
        · simp only [cpNext, Function.update_of_ne huv] at hu
          exact routeDemands_sub_parent hle u p hu
      have hrec := ih cpNext rd.2 hleNext
      have hT5_eq : T5 = { Sbase with curPar := encOptArr cpNext, ord := encChunks (rest.map Fin.val), res := encPathsBody rd.2, resCnt := un rd.2.length } := rfl
      rw [← hT5_eq] at hrec
      have hne_ord : T.toFun .ord ≠ [] := by rw [hord_sp]; cases un v.val <;> simp
      refine (eval_whileNonEmpty_cons hne_ord (e1.seq (e2.seq (e3.seq (e4.seq e5)))) hrec).mono ?_
      simp only [List.length_cons]
      nlinarith
  have hmain := hloop order (fun _ => none) [] (fun _ _ h => by cases h)
  simpa [Sbase, hord_len, encPathsBody, un] using hmain

private def forestProg : Prog :=
  Prog.seq (pPhase0) (Prog.seq (pPeelLoop) (.ifEmpty .flg (Prog.seq (pDrain .nU) (Prog.seq (pDrain .adj) (Prog.seq (pDrain .dem) (Prog.seq (pDrain .done) (Prog.seq (pDrain .par) (Prog.seq (pDrain .curPar) (Prog.seq (pDrain .ord) (.push .out .comma)))))))) (Prog.seq (.pop .flg) (Prog.seq (pDrain .adj) (Prog.seq (pDrain .done) (Prog.seq (pRevChunks .ord .ps) (Prog.seq (pMove .ps .t1) (Prog.seq (pMove .t1 .ord) (Prog.seq (pRouteOrder) (Prog.seq (pPrependNat .resCnt .t1 .t2 .res) (Prog.seq (pMove .res .t1) (Prog.seq (pMove .t1 .out) (Prog.seq (pDrain .nU) (Prog.seq (pDrain .dem) (Prog.seq (pDrain .par) (pDrain .curPar))))))))))))))))

private lemma eval_forestProg (I : RoutingInput) :
    let n := I.order
    let m := I.demands.length
    EvalLe forestProg
      (fun k => if k = .inp then encodeInput I else [])
      (fun k => if k = .out then encodePaths (forestRoute I) else [])
      (100 * (n + 1) ^ 4 * (m + 1) + 50 * (n + 1) ^ 2 * (m + 1) ^ 2 +
        50 * (natBits m).length + 500) := by
  let n := I.order
  let m := I.demands.length
  let S0 : Stks := { inp := encodeInput I }
  have hS0 : S0.toFun = (fun k => if k = .inp then encodeInput I else []) := by
    funext k; cases k <;> rfl
  let S1 : Stks :=
    { nU := un n, adj := encAdj I, dem := encChunks (demNats I.demands), done := encDone (fun _ : Fin n => false), par := encOptArr (fun _ : Fin n => (none : Option (Fin n))), curPar := encOptArr (fun _ : Fin n => (none : Option (Fin n))) }
  have hph0 := eval_phase0 I
  have hpeel := eval_peelLoop I
  have hdem_len : (encChunks (demNats I.demands)).length ≤ 2 * m * (n + 1) := encChunks_demNats_length_le I.demands
  rw [← hS0]
  have hFin_eq : ∀ outL : List Alphabet,
      ({ out := outL } : Stks).toFun = (fun k => if k = .out then outL else []) := by
    intro outL; funext k; cases k <;> rfl
  cases hpl : peel I with
  | none =>
    simp only [hpl] at hpeel
    obtain ⟨doneEnd, parEnd, ordEnd, hdl, hpl_len, hol, h1⟩ := hpeel
    let S2 : Stks := { S1 with done := doneEnd, par := parEnd, ord := ordEnd }
    let D1 : Stks := { S2 with nU := [] }
    have d1 : EvalLe (pDrain .nU) S2.toFun D1.toFun (2 * n + 1) := by
      refine ((eval_drain .nU S2.toFun).cast (by simp [S2, D1, update_stks, Stks.set])).mono (by simp [S2, S1, un])
    let D2 : Stks := { D1 with adj := [] }
    have d2 : EvalLe (pDrain .adj) D1.toFun D2.toFun (2 * (n * n) + 1) := by
      refine ((eval_drain .adj D1.toFun).cast (by simp [D1, D2])).mono (by simp [D1, S2, S1, encAdj_length, n])
    let D3 : Stks := { D2 with dem := [] }
    have d3 : EvalLe (pDrain .dem) D2.toFun D3.toFun (4 * m * (n + 1) + 1) := by
      exact ((eval_drain .dem D2.toFun).cast (by simp [D2, D3])).mono (by simp only [D2, D1, S2, S1, Stks.toFun]; linarith [hdem_len])
    let D4 : Stks := { D3 with done := [] }
    have d4 : EvalLe (pDrain .done) D3.toFun D4.toFun (2 * n + 1) := by
      refine ((eval_drain .done D3.toFun).cast (by simp [D3, D4])).mono (by simp [D3, D2, D1, S2, hdl, n])
    let D5 : Stks := { D4 with par := [] }
    have d5 : EvalLe (pDrain .par) D4.toFun D5.toFun (2 * (n * (n + 2)) + 1) := by
      exact ((eval_drain .par D4.toFun).cast (by simp [D4, D5])).mono (by simp only [D4, D3, D2, D1, S2, Stks.toFun]; dsimp only [n] at *; omega)
    let D6 : Stks := { D5 with curPar := [] }
    have d6 : EvalLe (pDrain .curPar) D5.toFun D6.toFun (2 * (n * (n + 2)) + 1) := by
      have hcl := encOptArr_length_le (fun _ : Fin n => (none : Option (Fin n)))
      exact ((eval_drain .curPar D5.toFun).cast (by simp [D5, D6])).mono (by simp only [D5, D4, D3, D2, D1, S2, S1, Stks.toFun]; omega)
    let D7 : Stks := { D6 with ord := [] }
    have d7 : EvalLe (pDrain .ord) D6.toFun D7.toFun (2 * (n * (n + 1)) + 1) := by
      exact ((eval_drain .ord D6.toFun).cast (by simp [D6, D7])).mono (by simp only [D6, D5, D4, D3, D2, D1, S2, Stks.toFun]; dsimp only [n] at *; omega)
    have hout_nil : encodePaths (forestRoute I) = [.comma] := by
      simp [forestRoute, hpl, encodePaths, encodeNat_eq_natBits, natBits, encodeNat_bits_zero]
    let D8 : Stks := { out := encodePaths (forestRoute I) }
    have d8 : EvalLe (.push .out .comma) D7.toFun D8.toFun 1 :=
      (eval_push .out .comma D7.toFun).cast
        (by simp [D7, D6, D5, D4, D3, D2, D1, S2, S1, D8, hout_nil, update_stks, Stks.set])
    have hpow4 : (n + 1) ^ 4 = (n + 1) * (n + 1) * (n + 1) * (n + 1) := by ring
    have hpow2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := by ring
    have hmpow2 : (m + 1) ^ 2 = (m + 1) * (m + 1) := by ring
    refine (hph0.seq (h1.seq ((eval_ifEmpty_true (k := .flg) (by simp [S2, S1])
      (d1.seq (d2.seq (d3.seq (d4.seq (d5.seq (d6.seq (d7.seq d8)))))))).cast (hFin_eq _)))).mono ?_
    dsimp only [n, m] at *
    ring_nf; omega
  | some po =>
    rcases po with ⟨parent, order⟩
    simp only [hpl] at hpeel
    obtain ⟨doneEnd, hdl, h1⟩ := hpeel
    have hpv : PeelValid I parent order := peel_valid hpl
    have hord_len : order.length = n := peelValid_order_length hpv
    let S2 : Stks := { S1 with done := doneEnd, par := encOptArr parent, ord := encChunks (order.reverse.map Fin.val), flg := [.bit true] }
    let B1 : Stks := { S2 with flg := [] }
    have b1 : EvalLe (.pop .flg) S2.toFun B1.toFun 1 :=
      (eval_pop .flg S2.toFun).cast (by simp [S2, B1, update_stks, Stks.set])
    let B2 : Stks := { B1 with adj := [] }
    have b2 : EvalLe (pDrain .adj) B1.toFun B2.toFun (2 * (n * n) + 1) := by
      refine ((eval_drain .adj B1.toFun).cast (by simp [B1, B2])).mono (by simp [B1, S2, S1, encAdj_length, n])
    let B3 : Stks := { B2 with done := [] }
    have b3 : EvalLe (pDrain .done) B2.toFun B3.toFun (2 * n + 1) := by
      refine ((eval_drain .done B2.toFun).cast (by simp [B2, B3])).mono (by simp [B2, B1, S2, hdl, n])
    have hord_rev_len : (encChunks (order.reverse.map Fin.val)).length ≤ n * (n + 1) := by
      have := encChunks_length_le_fin order.reverse
      simpa [hord_len] using this
    have hord_fwd_len : (encChunks (order.map Fin.val)).length ≤ n * (n + 1) := by
      have := encChunks_length_le_fin order
      simpa [hord_len] using this
    let B4 : Stks := { B3 with ord := [], ps := encChunks (order.map Fin.val) }
    have b4 : EvalLe (pRevChunks .ord .ps) B3.toFun B4.toFun (2 * (n * (n + 1)) + 3 * n + 1) := by
      refine ((eval_revChunks .ord .ps (by decide) (order.reverse.map Fin.val) [] B3.toFun        rfl (by simp [B3, B2, B1, S2, S1, Stks.toFun, encChunks])).cast
        (by simp [B3, B4, List.map_reverse, update_stks, Stks.set])).mono ?_; simp only [List.length_map, List.length_reverse, hord_len]; omega
    let B5 : Stks := { B4 with ps := [], t1 := (encChunks (order.map Fin.val)).reverse }
    have b5 : EvalLe (pMove .ps .t1) B4.toFun B5.toFun (2 * (n * (n + 1)) + 1) := by
      exact ((eval_move .ps .t1 (by decide) B4.toFun).cast
        (by simp [B4, B5, B3, B2, B1, S2, S1, update_stks, Stks.set])).mono (by simp only [B4, Stks.toFun]; omega)
    let B6 : Stks := { nU := un n, dem := encChunks (demNats I.demands), par := encOptArr parent, curPar := encOptArr (fun _ : Fin n => (none : Option (Fin n))), ord := encChunks (order.map Fin.val) }
    have b6 : EvalLe (pMove .t1 .ord) B5.toFun B6.toFun (2 * (n * (n + 1)) + 1) := by
      exact ((eval_move .t1 .ord (by decide) B5.toFun).cast
        (by simp [B5, B6, B4, B3, B2, B1, S2, S1, update_stks, Stks.set])).mono (by simp only [B5, Stks.toFun, List.length_reverse]; omega)
    let r := routeOrder I parent order (fun _ => none) []
    have hfr_eq : forestRoute I = r.2 := by simp [forestRoute, hpl, r]
    let B7 : Stks := { B6 with ord := [], curPar := encOptArr r.1, res := encPathsBody r.2, resCnt := un r.2.length }
    have b7 := eval_routeOrder I parent order hpv
    have hrb := routeOrder_bounds I parent order (fun _ => none) [] (fun _ h => by cases h)
    have hr_len : r.2.length ≤ n * m := by simpa [r, hord_len] using hrb.1
    have hbody_len : (encPathsBody r.2).length ≤ n * m * ((2 * n + 1) * (n + 1) + 2 * n + 2) :=
      le_trans (encPathsBody_length_le r.2 hrb.2) (Nat.mul_le_mul_right _ hr_len)
    let B8 : Stks := { B7 with resCnt := [], res := encodePaths (forestRoute I) }
    have b8 : EvalLe (pPrependNat .resCnt .t1 .t2 .res) B7.toFun B8.toFun
        ((n * m) * (5 * (n * m) + 14) + 6) := by
      refine ((eval_prependNat .resCnt .t1 .t2 .res (by decide) (by decide) (by decide)        (by decide) (by decide) (by decide) r.2.length B7.toFun rfl rfl rfl).cast
        (by simp [B7, B8, hfr_eq, encodePaths_eq_body, update_stks, Stks.set])).mono ?_; nlinarith
    have hout_len : (encodePaths (forestRoute I)).length ≤
        (n * m + 1) + n * m * ((2 * n + 1) * (n + 1) + 2 * n + 2) := by
      rw [hfr_eq, encodePaths_eq_body, List.length_append, encodeNat_eq_natBits,
        List.length_append, List.length_singleton]
      have hnb := natBits_length_le_succ r.2.length
      omega
    let B9 : Stks := { B8 with res := [], t1 := (encodePaths (forestRoute I)).reverse }
    have b9 : EvalLe (pMove .res .t1) B8.toFun B9.toFun
        (2 * ((n * m + 1) + n * m * ((2 * n + 1) * (n + 1) + 2 * n + 2)) + 1) := by
      exact ((eval_move .res .t1 (by decide) B8.toFun).cast
        (by simp [B8, B9, B7, B6, update_stks, Stks.set])).mono (by simp only [B8, Stks.toFun]; omega)
    let B10 : Stks := { B9 with t1 := [], out := encodePaths (forestRoute I) }
    have b10 : EvalLe (pMove .t1 .out) B9.toFun B10.toFun
        (2 * ((n * m + 1) + n * m * ((2 * n + 1) * (n + 1) + 2 * n + 2)) + 1) := by
      exact ((eval_move .t1 .out (by decide) B9.toFun).cast
        (by simp [B9, B10, B8, B7, B6, update_stks, Stks.set])).mono (by simp only [B9, Stks.toFun, List.length_reverse]; omega)
    let B11 : Stks := { B10 with nU := [] }
    have b11 : EvalLe (pDrain .nU) B10.toFun B11.toFun (2 * n + 1) := by
      refine ((eval_drain .nU B10.toFun).cast (by simp [B10, B11, update_stks, Stks.set])).mono (by simp [B10, B9, B8, B7, B6, un])
    let B12 : Stks := { B11 with dem := [] }
    have b12 : EvalLe (pDrain .dem) B11.toFun B12.toFun (4 * m * (n + 1) + 1) := by
      exact ((eval_drain .dem B11.toFun).cast (by simp [B11, B12])).mono (by simp only [B11, B10, B9, B8, B7, B6, Stks.toFun]; linarith [hdem_len])
    let B13 : Stks := { B12 with par := [] }
    have b13 : EvalLe (pDrain .par) B12.toFun B13.toFun (2 * (n * (n + 2)) + 1) := by
      have := encOptArr_length_le parent
      exact ((eval_drain .par B12.toFun).cast (by simp [B12, B13])).mono (by simp only [B12, B11, B10, B9, B8, B7, B6, Stks.toFun]; dsimp only [n] at *; omega)
    let B14 : Stks := { out := encodePaths (forestRoute I) }
    have b14 : EvalLe (pDrain .curPar) B13.toFun B14.toFun (2 * (n * (n + 2)) + 1) := by
      have := encOptArr_length_le r.1
      exact ((eval_drain .curPar B13.toFun).cast
        (by simp [B13, B14, B12, B11, B10, B9, B8, B7, B6])).mono (by simp only [B13, B12, B11, B10, B9, B8, B7, B6, Stks.toFun]; dsimp only [n] at *; omega)
    have hpow4 : (n + 1) ^ 4 = (n + 1) * (n + 1) * (n + 1) * (n + 1) := by ring
    have hpow2 : (n + 1) ^ 2 = (n + 1) * (n + 1) := by ring
    have hmpow2 : (m + 1) ^ 2 = (m + 1) * (m + 1) := by ring
    refine (hph0.seq (h1.seq ((eval_ifEmpty_false (k := .flg) (by simp [S2])
      (b1.seq (b2.seq (b3.seq (b4.seq (b5.seq (b6.seq (b7.seq (b8.seq (b9.seq (b10.seq
        (b11.seq (b12.seq (b13.seq b14)))))))))))))).cast (hFin_eq _)))).mono ?_
    dsimp only [n, m] at *
    ring_nf; omega

/-! #### Part 4D: Polynomial-Time Wrapper -/

private lemma order_le_encodeInput_length (I : RoutingInput) :
    I.order ≤ (encodeInput I).length := by
  have h1 : I.order ≤ I.order * I.order := Nat.le_mul_self I.order
  have h2 : I.order * I.order = (encAdj I).length := (encAdj_length I).symm
  rw [encodeInput_eq]
  simp only [List.length_append, List.length_cons]
  omega

private lemma demands_le_encodeInput_length (I : RoutingInput) :
    I.demands.length ≤ (encodeInput I).length := by
  have haux : ∀ (ds : List (Fin I.order × Fin I.order)),
      ds.length ≤ ((demNats ds).flatMap encodeNat).length := by
    intro ds
    induction ds with
    | nil => simp [demNats]
    | cons d ds ih =>
      have hsp : (demNats (d :: ds)).flatMap encodeNat =
          encodeNat d.1.val ++ encodeNat d.2.val ++ (demNats ds).flatMap encodeNat := by
        simp [demNats, List.append_assoc]
      rw [hsp, List.length_append, List.length_append, List.length_cons, encodeNat_eq_natBits,
        List.length_append, List.length_singleton]
      omega
  rw [encodeInput_eq]
  simp only [List.length_append, List.length_cons]
  have := haux I.demands
  omega

private lemma demandsBits_le_encodeInput_length (I : RoutingInput) :
    (natBits I.demands.length).length ≤ (encodeInput I).length := by
  rw [encodeInput_eq]
  simp only [List.length_append, List.length_cons]
  omega

private noncomputable def evalsOfExists {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m : ℕ}
    (h : ∃ steps, steps ≤ m ∧ (flip bind f)^[steps] (some a) = b) : EvalsToInTime f a b m :=
  { steps := Classical.choose h
    evals_in_steps := (Classical.choose_spec h).2
    steps_le_m := (Classical.choose_spec h).1 }

private noncomputable def forestPoly : Polynomial ℕ :=
  Polynomial.C 700 * (Polynomial.X + Polynomial.C 1) ^ 5

private lemma forestProg_outputs (I : RoutingInput) :
    ∃ steps, steps ≤ forestPoly.eval (encodeInput I).length ∧
      (flip bind (progToFinTM2 forestProg).step)^[steps]
        (some (initList (progToFinTM2 forestProg)
          (List.map (Equiv.refl Alphabet).invFun (encodeInput I)))) =
        Option.map (haltList (progToFinTM2 forestProg))
          (some (List.map (Equiv.refl Alphabet).invFun (encodePaths (forestRoute I)))) := by
  obtain ⟨t, ht, he⟩ := eval_forestProg I
  refine ⟨t + 1, ?_, ?_⟩
  · let L := (encodeInput I).length
    have hn : I.order ≤ L := order_le_encodeInput_length I
    have hm : I.demands.length ≤ L := demands_le_encodeInput_length I
    have hb : (natBits I.demands.length).length ≤ L := demandsBits_le_encodeInput_length I
    have hpoly : forestPoly.eval L = 700 * (L + 1) ^ 5 := by
      simp [forestPoly]
    rw [hpoly]
    have h1 : (I.order + 1) ^ 4 * (I.demands.length + 1) ≤ (L + 1) ^ 5 := by
      calc (I.order + 1) ^ 4 * (I.demands.length + 1)
          ≤ (L + 1) ^ 4 * (L + 1) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 4) (by omega)
        _ = (L + 1) ^ 5 := by ring
    have h2 : (I.order + 1) ^ 2 * (I.demands.length + 1) ^ 2 ≤ (L + 1) ^ 5 := by
      calc (I.order + 1) ^ 2 * (I.demands.length + 1) ^ 2
          ≤ (L + 1) ^ 2 * (L + 1) ^ 2 :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
        _ = (L + 1) ^ 4 := by ring
        _ ≤ (L + 1) ^ 4 * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
        _ = (L + 1) ^ 5 := by ring
    have h3 : (L + 1) ≤ (L + 1) ^ 5 := by
      calc L + 1 = (L + 1) ^ 1 := by ring
        _ ≤ (L + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : 1 ≤ (L + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    have ht' : t ≤ 100 * ((I.order + 1) ^ 4 * (I.demands.length + 1)) +
        50 * ((I.order + 1) ^ 2 * (I.demands.length + 1) ^ 2) +
        50 * (natBits I.demands.length).length + 500 := by
      simpa [Nat.mul_assoc] using ht
    omega
  · simp only [Equiv.refl_symm, Equiv.invFun_as_coe, Equiv.coe_refl, List.map_id, Option.map_some]
    exact progToFinTM2_evals he

private noncomputable def forestRoutePolyTime :
    Turing.TM2ComputableInPolyTime encodeInput encodePaths forestRoute where
  tm := progToFinTM2 forestProg
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Alphabet
  time := forestPoly
  outputsFun I := evalsOfExists (forestProg_outputs I)

end OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H1Proof

theorem OMA.solution : OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H1 := by
  refine ⟨2, OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H1Proof.forestRoute,
    by omega,
    ⟨OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H1Proof.forestRoutePolyTime⟩,
    fun _ htw => OMA.R_opg_approximation_ratio_for_k_outerplanar_graphs_R1.H1Proof.forestRoute_spec htw⟩
