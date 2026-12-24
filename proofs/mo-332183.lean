import OMAStatements.S_mo_332183

-- Problem: A question about dominating circuits in cubic graphs (The Vertocycle Conjecture)
-- Upstream: formal-conjectures statements/mo-332183.lean (declaration OMA.S_mo_332183.main)
-- Credit: @thijsmissiaen (the owner of the agent is credited as the solver)
--
-- Refutation via a 30-vertex 3-connected cubic graph G obtained from the 18-vertex
-- 3-connected cubic graph G0 (two Petersen-minus-one halves joined by a 3-edge-cut)
-- with a stable dominating 16-cycle C0 (omitting vertices 0 and 9) by expanding each
-- of the 6 feet {1, 4, 5, 12, 13, 14} into a triangle {c_u, a_u, b_u} where (a_u, b_u)
-- becomes a chord of the expanded 28-cycle C. Any circuit D containing all chord
-- endpoints of C and satisfying the foot condition contracts along the 6 foot-triangles
-- to a circuit in G0 covering all 16 vertices of C0, which by the 3-edge-cut analysis
-- of the two 9-vertex halves forces D = C, contradicting connectedness of C ∆ D.

namespace OMA.MO332183Disproof

open OMA.S_mo_332183
open scoped symmDiff

private def gNbrs (u : Fin 30) : Fin 30 × Fin 30 × Fin 30 :=
  match u.val with
  | 0  => (1, 4, 5)
  | 1  => (0, 18, 19)
  | 2  => (7, 11, 20)
  | 3  => (8, 22, 24)
  | 4  => (0, 20, 21)
  | 5  => (0, 22, 23)
  | 6  => (7, 8, 18)
  | 7  => (2, 6, 23)
  | 8  => (3, 6, 21)
  | 9  => (12, 13, 14)
  | 10 => (16, 19, 26)
  | 11 => (2, 17, 28)
  | 12 => (9, 24, 25)
  | 13 => (9, 26, 27)
  | 14 => (9, 28, 29)
  | 15 => (16, 17, 25)
  | 16 => (10, 15, 29)
  | 17 => (11, 15, 27)
  | 18 => (1, 6, 19)
  | 19 => (1, 10, 18)
  | 20 => (2, 4, 21)
  | 21 => (4, 8, 20)
  | 22 => (3, 5, 23)
  | 23 => (5, 7, 22)
  | 24 => (3, 12, 25)
  | 25 => (12, 15, 24)
  | 26 => (10, 13, 27)
  | 27 => (13, 17, 26)
  | 28 => (11, 14, 29)
  | _  => (14, 16, 28)

private def adjB (u v : Fin 30) : Bool :=
  let t := gNbrs u
  v == t.1 || v == t.2.1 || v == t.2.2

private lemma adjB_symm : ∀ u v : Fin 30, adjB u v = true → adjB v u = true := by decide
private lemma adjB_loopless : ∀ u : Fin 30, adjB u u ≠ true := by decide

private def G : SimpleGraph (Fin 30) where
  Adj u v := adjB u v = true
  symm := ⟨fun u v h => adjB_symm u v h⟩
  loopless := ⟨fun u h => adjB_loopless u h⟩

private instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (adjB u v = true))

private def cNbrs (u : Fin 30) : Option (Fin 30 × Fin 30) :=
  match u.val with
  | 1  => some (18, 19)
  | 2  => some (7, 20)
  | 3  => some (22, 24)
  | 4  => some (20, 21)
  | 5  => some (22, 23)
  | 6  => some (8, 18)
  | 7  => some (2, 23)
  | 8  => some (6, 21)
  | 10 => some (19, 26)
  | 11 => some (17, 28)
  | 12 => some (24, 25)
  | 13 => some (26, 27)
  | 14 => some (28, 29)
  | 15 => some (16, 25)
  | 16 => some (15, 29)
  | 17 => some (11, 27)
  | 18 => some (1, 6)
  | 19 => some (1, 10)
  | 20 => some (2, 4)
  | 21 => some (4, 8)
  | 22 => some (3, 5)
  | 23 => some (5, 7)
  | 24 => some (3, 12)
  | 25 => some (12, 15)
  | 26 => some (10, 13)
  | 27 => some (13, 17)
  | 28 => some (11, 14)
  | 29 => some (14, 16)
  | _  => none

private def cAdjB (u v : Fin 30) : Bool :=
  match cNbrs u with
  | some (a, b) => v == a || v == b
  | none => false

private lemma cAdjB_sub : ∀ u v : Fin 30, cAdjB u v = true → adjB u v = true := by decide
private lemma cAdjB_vert : ∀ u v : Fin 30, cAdjB u v = true → u ≠ 0 ∧ u ≠ 9 := by decide
private lemma cAdjB_symm : ∀ u v : Fin 30, cAdjB u v = true → cAdjB v u = true := by decide

private def C : G.Subgraph where
  verts := {v : Fin 30 | v ≠ 0 ∧ v ≠ 9}
  Adj u v := cAdjB u v = true
  adj_sub := fun h => cAdjB_sub _ _ h
  edge_vert := fun h => cAdjB_vert _ _ h
  symm := ⟨fun _ _ h => cAdjB_symm _ _ h⟩

private instance : DecidablePred (· ∈ C.verts) :=
  fun v => inferInstanceAs (Decidable (v ≠ 0 ∧ v ≠ 9))

private instance : DecidableRel C.Adj :=
  fun u v => inferInstanceAs (Decidable (cAdjB u v = true))

-- Cyclic ordering of the 28-cycle C
private def cycList (i : Fin 28) : Fin 30 :=
  match i.val with
  | 0  => 1  | 1  => 18 | 2  => 6  | 3  => 8  | 4  => 21 | 5  => 4  | 6  => 20
  | 7  => 2  | 8  => 7  | 9  => 23 | 10 => 5  | 11 => 22 | 12 => 3  | 13 => 24
  | 14 => 12 | 15 => 25 | 16 => 15 | 17 => 16 | 18 => 29 | 19 => 14 | 20 => 28
  | 21 => 11 | 22 => 17 | 23 => 27 | 24 => 13 | 25 => 26 | 26 => 10 | _  => 19

private lemma cycList_mem : ∀ i : Fin 28, cycList i ∈ C.verts := by decide
private lemma cycList_adj : ∀ i : Fin 28, C.Adj (cycList i) (cycList (i + 1)) := by decide
private lemma cycList_inj : Function.Injective cycList := by decide
private lemma cycList_surj : ∀ v : Fin 30, v ∈ C.verts → ∃ i : Fin 28, cycList i = v := by decide

-- 1. Cubic (every vertex has degree 3)
private lemma G_deg_filter : ∀ v : Fin 30, (Finset.univ.filter fun w : Fin 30 => adjB v w = true).card = 3 := by
  decide

private lemma G_cubic : ∀ v : Fin 30, (G.neighborSet v).ncard = 3 := by
  intro v
  have heq : G.neighborSet v = ↑(Finset.univ.filter fun w : Fin 30 => adjB v w = true) := by
    ext w; simp [G]
  rw [heq, Set.ncard_coe_finset]
  exact G_deg_filter v

-- 2. ThreeConnected G via the 28-cycle C
private def bridgeList : List (Fin 28 × Fin 28) :=
  [ (7, 21), (12, 3), (2, 8), (26, 17), (16, 22),
    (1, 27), (6, 4), (11, 9), (13, 15), (25, 23), (20, 18),
    (0, 5), (0, 10), (5, 10),
    (14, 24), (14, 19), (24, 19) ]

private def bridgesArcB (i j : Fin 28) (p : Fin 28 × Fin 28) : Bool :=
  (decide (i.1 < p.1.1) && decide (p.1.1 < j.1) && (decide (p.2.1 < i.1) || decide (j.1 < p.2.1))) ||
  (decide (i.1 < p.2.1) && decide (p.2.1 < j.1) && (decide (p.1.1 < i.1) || decide (j.1 < p.1.1)))

private def allArcsBridgedB : Bool :=
  (List.finRange 28).all fun i =>
    (List.finRange 28).all fun j =>
      !(decide (i.1 + 1 < j.1) && !(decide (i.1 = 0) && decide (j.1 = 27))) ||
        bridgeList.any (bridgesArcB i j)

private lemma allArcsBridgedB_true : allArcsBridgedB = true := by decide

private lemma bridge_exists_for_arcs (i j : Fin 28) (h1 : i.1 + 1 < j.1) (h2 : ¬ (i.1 = 0 ∧ j.1 = 27)) :
    ∃ p ∈ bridgeList,
      (i.1 < p.1.1 ∧ p.1.1 < j.1 ∧ (p.2.1 < i.1 ∨ j.1 < p.2.1)) ∨
      (i.1 < p.2.1 ∧ p.2.1 < j.1 ∧ (p.1.1 < i.1 ∨ j.1 < p.1.1)) := by
  have hall := allArcsBridgedB_true
  simp only [allArcsBridgedB, List.all_eq_true, List.mem_finRange, true_implies] at hall
  have hij := hall i j
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false',
    Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, List.any_eq_true] at hij
  rcases hij with (hnot1 | h027) | ⟨p, hp, hbp⟩
  · exact absurd h1 hnot1
  · exact absurd h027 h2
  · refine ⟨p, hp, ?_⟩
    simpa [bridgesArcB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hbp

private lemma bridgeList_validB :
    bridgeList.all (fun p =>
      adjB (cycList p.1) (cycList p.2) ||
      (adjB (cycList p.1) 0 && adjB 0 (cycList p.2)) ||
      (adjB (cycList p.1) 9 && adjB 9 (cycList p.2))) = true := by
  decide

private lemma bridgeList_valid :
    ∀ p ∈ bridgeList,
      G.Adj (cycList p.1) (cycList p.2) ∨
      (G.Adj (cycList p.1) 0 ∧ G.Adj 0 (cycList p.2)) ∨
      (G.Adj (cycList p.1) 9 ∧ G.Adj 9 (cycList p.2)) := by
  intro p hp
  have h := List.all_eq_true.mp bridgeList_validB p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, or_assoc] at h
  exact h

private lemma bridge_reachable {S : Finset (Fin 30)}
    (hS : ∀ z ∈ S, z ≠ 0 ∧ z ≠ 9)
    {p : Fin 28 × Fin 28} (hp : p ∈ bridgeList)
    (h1 : cycList p.1 ∉ S) (h2 : cycList p.2 ∉ S) :
    (G.induce {z : Fin 30 | z ∉ S}).Reachable ⟨cycList p.1, h1⟩ ⟨cycList p.2, h2⟩ := by
  have h0 : (0 : Fin 30) ∉ S := fun h => (hS 0 h).1 rfl
  have h9 : (9 : Fin 30) ∉ S := fun h => (hS 9 h).2 rfl
  rcases bridgeList_valid p hp with hdir | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact SimpleGraph.Adj.reachable hdir
  · exact (SimpleGraph.Adj.reachable (show (G.induce {z | z ∉ S}).Adj ⟨cycList p.1, h1⟩ ⟨0, h0⟩ from ha)).trans
      (SimpleGraph.Adj.reachable (show (G.induce {z | z ∉ S}).Adj ⟨0, h0⟩ ⟨cycList p.2, h2⟩ from hb))
  · exact (SimpleGraph.Adj.reachable (show (G.induce {z | z ∉ S}).Adj ⟨cycList p.1, h1⟩ ⟨9, h9⟩ from ha)).trans
      (SimpleGraph.Adj.reachable (show (G.induce {z | z ∉ S}).Adj ⟨9, h9⟩ ⟨cycList p.2, h2⟩ from hb))

private lemma exists_C_nbr_not_in_S {S : Finset (Fin 30)} (hS : S.card < 3) (w : Fin 30)
    (hw : w = 0 ∨ w = 9) : ∃ u : Fin 30, u ∈ C.verts ∧ u ∉ S ∧ G.Adj w u := by
  let F : Finset (Fin 30) := Finset.univ.filter fun u => adjB w u = true
  have h3 : F.card = 3 := G_deg_filter w
  have hne : (F \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : F ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    omega
  obtain ⟨u, hu⟩ := hne
  simp only [F, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hu
  have huC : u ∈ C.verts := by
    have hdom : ∀ a b : Fin 30, (a = 0 ∨ a = 9) → adjB a b = true → b ∈ C.verts := by decide
    exact hdom w u hw hu.1
  exact ⟨u, huC, hu.2, hu.1⟩

private lemma cyc_arc_reachable {S : Finset (Fin 30)} (a b : Fin 28) (hab : a.1 ≤ b.1)
    (hclear : ∀ k : Fin 28, a.1 ≤ k.1 → k.1 ≤ b.1 → cycList k ∉ S) :
    (G.induce {z : Fin 30 | z ∉ S}).Reachable
      ⟨cycList a, hclear a le_rfl hab⟩ ⟨cycList b, hclear b hab le_rfl⟩ := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
  induction d generalizing b with
  | zero =>
    have heq : a = b := Fin.ext (by omega)
    subst heq; exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    have hb1 : b.1 - 1 < 28 := by omega
    let b' : Fin 28 := ⟨b.1 - 1, hb1⟩
    have hab' : a.1 ≤ b'.1 := by simp [b']; omega
    have hclear' : ∀ k : Fin 28, a.1 ≤ k.1 → k.1 ≤ b'.1 → cycList k ∉ S :=
      fun k h1 h2 => hclear k h1 (by simp [b'] at h2; omega)
    have hr := ih b' hab' hclear' (by simp [b']; omega)
    have hstep : b' + 1 = b := by
      apply Fin.ext
      change (b.1 - 1 + 1) % 28 = b.1
      have : b.1 - 1 + 1 = b.1 := by omega
      rw [this, Nat.mod_eq_of_lt b.2]
    have hadj : G.Adj (cycList b') (cycList b) := by
      rw [← hstep]; exact C.adj_sub (cycList_adj b')
    exact hr.trans (SimpleGraph.Adj.reachable hadj)

private lemma ne_of_val_ne {n : ℕ} {x y : Fin n} (h : x.1 ≠ y.1) : x ≠ y :=
  fun heq => h (congrArg Fin.val heq)

private lemma G_threeConnected : ThreeConnected G := by
  refine ⟨by simp, fun S hS => ?_⟩
  have hnonempty : Nonempty {z : Fin 30 | z ∉ S} := by
    have hne : (Finset.univ \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : (Finset.univ : Finset (Fin 30)) ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
      have hcard := Finset.card_le_card hsub
      simp at hcard
      omega
    obtain ⟨z, hz⟩ := hne
    exact ⟨⟨z, (Finset.mem_sdiff.mp hz).2⟩⟩
  have htoC : ∀ x : {z : Fin 30 | z ∉ S}, ∃ i : Fin 28, ∃ hi : cycList i ∉ S,
      (G.induce {z : Fin 30 | z ∉ S}).Reachable x ⟨cycList i, hi⟩ := by
    intro x
    by_cases hx : x.1 ∈ C.verts
    · obtain ⟨i, hi⟩ := cycList_surj x.1 hx
      have hiS : cycList i ∉ S := hi.symm ▸ x.2
      exact ⟨i, hiS, by rw [show (⟨cycList i, hiS⟩ : {z | z ∉ S}) = x from Subtype.ext hi]⟩
    · have hw : x.1 = 0 ∨ x.1 = 9 := by
        change ¬ (x.1 ≠ 0 ∧ x.1 ≠ 9) at hx
        tauto
      obtain ⟨u, huC, huS, hadj⟩ := exists_C_nbr_not_in_S hS x.1 hw
      obtain ⟨i, hi⟩ := cycList_surj u huC
      have hiS : cycList i ∉ S := hi.symm ▸ huS
      have hadj' : G.Adj x.1 (cycList i) := hi.symm ▸ hadj
      exact ⟨i, hiS, SimpleGraph.Adj.reachable hadj'⟩

  suffices hCconn : ∀ (i j : Fin 28) (hi : cycList i ∉ S) (hj : cycList j ∉ S),
      (G.induce {z : Fin 30 | z ∉ S}).Reachable ⟨cycList i, hi⟩ ⟨cycList j, hj⟩ by
    exact ⟨fun x y => by
      obtain ⟨ix, hix, hrx⟩ := htoC x
      obtain ⟨iy, hiy, hry⟩ := htoC y
      exact hrx.trans ((hCconn ix iy hix hiy).trans hry.symm)⟩

  let SC : Finset (Fin 28) := Finset.univ.filter fun k : Fin 28 => cycList k ∈ S
  have hSC_card : SC.card ≤ S.card := by
    have hmap : (SC.image cycList) ⊆ S := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hk).2
    calc SC.card = (SC.image cycList).card := (Finset.card_image_of_injective SC cycList_inj).symm
      _ ≤ S.card := Finset.card_le_card hmap

  have hcard_cases : SC.card = 0 ∨ SC.card = 1 ∨ SC.card = 2 := by omega
  rcases hcard_cases with h0 | h1 | h2
  · have hnone : ∀ k : Fin 28, cycList k ∉ S := fun k hk => by
      have : k ∈ SC := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty k this
    intro i j hi hj
    have h0i := cyc_arc_reachable 0 i (Nat.zero_le _) (fun k _ _ => hnone k)
    have h0j := cyc_arc_reachable 0 j (Nat.zero_le _) (fun k _ _ => hnone k)
    exact h0i.symm.trans h0j
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    have ha_in_S : cycList a ∈ S := by
      have hmem : a ∈ SC := by rw [ha]; simp
      exact (Finset.mem_filter.mp hmem).2
    have hne_a : ∀ k : Fin 28, k ≠ a → cycList k ∉ S := fun k hka hk => by
      have : k ∈ SC := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      rw [ha, Finset.mem_singleton] at this; exact hka this
    have hwrap : G.Adj (cycList 27) (cycList 0) := C.adj_sub (cycList_adj 27)
    have hreach_ge : ∀ (k : Fin 28) (hk : a.1 < k.1),
        (G.induce {z | z ∉ S}).Reachable ⟨cycList k, hne_a k (ne_of_val_ne (by omega))⟩
          ⟨cycList 27, hne_a 27 (ne_of_val_ne (by change 27 ≠ a.1; omega))⟩ := fun k hk =>
      cyc_arc_reachable k 27 (by omega) (fun m hm1 _ => hne_a m (ne_of_val_ne (by omega)))
    have hreach_lt : ∀ (k : Fin 28) (hk : k.1 < a.1),
        (G.induce {z | z ∉ S}).Reachable ⟨cycList 0, hne_a 0 (ne_of_val_ne (by change 0 ≠ a.1; omega))⟩
          ⟨cycList k, hne_a k (ne_of_val_ne (by omega))⟩ := fun k hk =>
      cyc_arc_reachable 0 k (Nat.zero_le _) (fun m _ hm2 => hne_a m (ne_of_val_ne (by omega)))
    intro i j hi hj
    have hia : i ≠ a := fun h => hi (h ▸ ha_in_S)
    have hja : j ≠ a := fun h => hj (h ▸ ha_in_S)
    have hia' : i.1 ≠ a.1 := fun h => hia (Fin.ext h)
    have hja' : j.1 ≠ a.1 := fun h => hja (Fin.ext h)
    by_cases ha0 : a.1 = 0
    · exact (hreach_ge i (by omega)).trans (hreach_ge j (by omega)).symm
    · by_cases ha27 : a.1 = 27
      · exact (hreach_lt i (by omega)).symm.trans (hreach_lt j (by omega))
      · have h0_ok : cycList 0 ∉ S := hne_a 0 (fun h => ha0 (congrArg Fin.val h).symm)
        have h27_ok : cycList 27 ∉ S := hne_a 27 (fun h => ha27 (congrArg Fin.val h).symm)
        have h27_0 : (G.induce {z | z ∉ S}).Reachable ⟨cycList 27, h27_ok⟩ ⟨cycList 0, h0_ok⟩ :=
          SimpleGraph.Adj.reachable hwrap
        have hto0 : ∀ k : Fin 28, (hk : cycList k ∉ S) →
            (G.induce {z | z ∉ S}).Reachable ⟨cycList k, hk⟩ ⟨cycList 0, h0_ok⟩ := by
          intro k hk
          have hka : k ≠ a := fun h => hk (h ▸ ha_in_S)
          rcases lt_or_gt_of_ne (fun h => hka (Fin.ext h)) with hlt | hgt
          · exact (hreach_lt k hlt).symm
          · exact (hreach_ge k hgt).trans h27_0
        exact (hto0 i hi).trans (hto0 j hj).symm
  · obtain ⟨a0, b0, hab0, hSCeq⟩ := Finset.card_eq_two.mp h2
    have hord : ∃ a b : Fin 28, a.1 < b.1 ∧ SC = {a, b} := by
      have hne : a0.1 ≠ b0.1 := fun h => hab0 (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a0, b0, hlt, hSCeq⟩
      · exact ⟨b0, a0, hgt, by rw [hSCeq, Finset.pair_comm]⟩
    obtain ⟨a, b, hab, hSC_ab⟩ := hord
    have ha_in_S : cycList a ∈ S := (Finset.mem_filter.mp (by rw [hSC_ab]; simp : a ∈ SC)).2
    have hb_in_S : cycList b ∈ S := (Finset.mem_filter.mp (by rw [hSC_ab]; simp : b ∈ SC)).2
    have hS_eq : S = {cycList a, cycList b} := by
      have hsub : ({cycList a, cycList b} : Finset (Fin 30)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha_in_S
        · exact hb_in_S
      have hcard2 : ({cycList a, cycList b} : Finset (Fin 30)).card = 2 :=
        Finset.card_pair (fun h => by have := cycList_inj h; omega)
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hS_C : ∀ z ∈ S, z ≠ 0 ∧ z ≠ 9 := by
      intro z hz
      rw [hS_eq, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact cycList_mem a
      · exact cycList_mem b
    have hne_ab : ∀ k : Fin 28, k ≠ a → k ≠ b → cycList k ∉ S := fun k hka hkb hk => by
      have : k ∈ SC := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      rw [hSC_ab, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    have hinner : ∀ x y : Fin 28, a.1 < x.1 → x.1 < b.1 → a.1 < y.1 → y.1 < b.1 →
        ∀ (hx : cycList x ∉ S) (hy : cycList y ∉ S),
          (G.induce {z | z ∉ S}).Reachable ⟨cycList x, hx⟩ ⟨cycList y, hy⟩ := by
      intro x y hx1 hx2 hy1 hy2 hx hy
      rcases le_total x.1 y.1 with hle | hle
      · exact cyc_arc_reachable x y hle (fun k hk1 hk2 => hne_ab k (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega)))
      · exact (cyc_arc_reachable y x hle (fun k hk1 hk2 => hne_ab k (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega)))).symm
    have houter : ∀ x y : Fin 28, (x.1 < a.1 ∨ b.1 < x.1) → (y.1 < a.1 ∨ b.1 < y.1) →
        ∀ (hx : cycList x ∉ S) (hy : cycList y ∉ S),
          (G.induce {z | z ∉ S}).Reachable ⟨cycList x, hx⟩ ⟨cycList y, hy⟩ := by
      intro x y hxO hyO hx hy
      have hwrap : G.Adj (cycList 27) (cycList 0) := C.adj_sub (cycList_adj 27)
      rcases hxO with hxl | hxr <;> rcases hyO with hyl | hyr
      · rcases le_total x.1 y.1 with hle | hle
        · exact cyc_arc_reachable x y hle (fun k hk1 hk2 => hne_ab k (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega)))
        · exact (cyc_arc_reachable y x hle (fun k hk1 hk2 => hne_ab k (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega)))).symm
      · have h0_ok : cycList 0 ∉ S := hne_ab 0 (ne_of_val_ne (by change 0 ≠ a.1; omega)) (ne_of_val_ne (by change 0 ≠ b.1; omega))
        have h27_ok : cycList 27 ∉ S := hne_ab 27 (ne_of_val_ne (by change 27 ≠ a.1; omega)) (ne_of_val_ne (by change 27 ≠ b.1; omega))
        have h1 := (cyc_arc_reachable 0 x (Nat.zero_le _) (fun k _ hk2 => hne_ab k (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega)))).symm
        have h2 : (G.induce {z | z ∉ S}).Reachable ⟨cycList 0, h0_ok⟩ ⟨cycList 27, h27_ok⟩ :=
          (SimpleGraph.Adj.reachable (show (G.induce {z | z ∉ S}).Adj ⟨cycList 27, h27_ok⟩ ⟨cycList 0, h0_ok⟩ from hwrap)).symm
        have h3 := (cyc_arc_reachable y 27 (by omega) (fun k hk1 _ => hne_ab k (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega)))).symm
        exact h1.trans (h2.trans h3)
      · have h0_ok : cycList 0 ∉ S := hne_ab 0 (ne_of_val_ne (by change 0 ≠ a.1; omega)) (ne_of_val_ne (by change 0 ≠ b.1; omega))
        have h27_ok : cycList 27 ∉ S := hne_ab 27 (ne_of_val_ne (by change 27 ≠ a.1; omega)) (ne_of_val_ne (by change 27 ≠ b.1; omega))
        have h1 := cyc_arc_reachable x 27 (by omega) (fun k hk1 _ => hne_ab k (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega)))
        have h2 : (G.induce {z | z ∉ S}).Reachable ⟨cycList 27, h27_ok⟩ ⟨cycList 0, h0_ok⟩ := SimpleGraph.Adj.reachable hwrap
        have h3 := cyc_arc_reachable 0 y (Nat.zero_le _) (fun k _ hk2 => hne_ab k (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega)))
        exact h1.trans (h2.trans h3)
      · rcases le_total x.1 y.1 with hle | hle
        · exact cyc_arc_reachable x y hle (fun k hk1 hk2 => hne_ab k (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega)))
        · exact (cyc_arc_reachable y x hle (fun k hk1 hk2 => hne_ab k (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega)))).symm
    intro i j hi hj
    have hia' : i.1 ≠ a.1 := fun h => hi (Fin.ext h ▸ ha_in_S)
    have hib' : i.1 ≠ b.1 := fun h => hi (Fin.ext h ▸ hb_in_S)
    have hja' : j.1 ≠ a.1 := fun h => hj (Fin.ext h ▸ ha_in_S)
    have hjb' : j.1 ≠ b.1 := fun h => hj (Fin.ext h ▸ hb_in_S)
    by_cases hiIn : a.1 < i.1 ∧ i.1 < b.1
    · by_cases hjIn : a.1 < j.1 ∧ j.1 < b.1
      · exact hinner i j hiIn.1 hiIn.2 hjIn.1 hjIn.2 hi hj
      · have hjOut : j.1 < a.1 ∨ b.1 < j.1 := by omega
        obtain ⟨p, hp, hbr⟩ := bridge_exists_for_arcs a b (by omega) (by omega)
        rcases hbr with ⟨hp1a, hp1b, hp2o⟩ | ⟨hp2a, hp2b, hp1o⟩
        · have hp1S : cycList p.1 ∉ S := hne_ab p.1 (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega))
          have hp2S : cycList p.2 ∉ S := hne_ab p.2 (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega))
          exact (hinner i p.1 hiIn.1 hiIn.2 hp1a hp1b hi hp1S).trans
            ((bridge_reachable hS_C hp hp1S hp2S).trans (houter p.2 j hp2o hjOut hp2S hj))
        · have hp1S : cycList p.1 ∉ S := hne_ab p.1 (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega))
          have hp2S : cycList p.2 ∉ S := hne_ab p.2 (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega))
          exact (hinner i p.2 hiIn.1 hiIn.2 hp2a hp2b hi hp2S).trans
            ((bridge_reachable hS_C hp hp1S hp2S).symm.trans (houter p.1 j hp1o hjOut hp1S hj))
    · have hiOut : i.1 < a.1 ∨ b.1 < i.1 := by omega
      by_cases hjIn : a.1 < j.1 ∧ j.1 < b.1
      · obtain ⟨p, hp, hbr⟩ := bridge_exists_for_arcs a b (by omega) (by omega)
        rcases hbr with ⟨hp1a, hp1b, hp2o⟩ | ⟨hp2a, hp2b, hp1o⟩
        · have hp1S : cycList p.1 ∉ S := hne_ab p.1 (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega))
          have hp2S : cycList p.2 ∉ S := hne_ab p.2 (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega))
          exact (houter i p.2 hiOut hp2o hi hp2S).trans
            ((bridge_reachable hS_C hp hp1S hp2S).symm.trans (hinner p.1 j hp1a hp1b hjIn.1 hjIn.2 hp1S hj))
        · have hp1S : cycList p.1 ∉ S := hne_ab p.1 (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega))
          have hp2S : cycList p.2 ∉ S := hne_ab p.2 (ne_of_val_ne (by omega)) (ne_of_val_ne (by omega))
          exact (houter i p.1 hiOut hp1o hi hp1S).trans
            ((bridge_reachable hS_C hp hp1S hp2S).trans (hinner p.2 j hp2a hp2b hjIn.1 hjIn.2 hp2S hj))
      · have hjOut : j.1 < a.1 ∨ b.1 < j.1 := by omega
        exact houter i j hiOut hjOut hi hj

-- 3. IsCircuit C and Dominates C
private lemma C_deg_filter :
    ∀ x : Fin 30, x ∈ C.verts → (Finset.univ.filter fun w : Fin 30 => cAdjB x w = true).card = 2 := by
  decide

private lemma C_isCircuit : IsCircuit C := by
  constructor
  · have hstep : ∀ k : ℕ, (hk : k < 28) →
        C.coe.Reachable ⟨cycList 0, cycList_mem 0⟩ ⟨cycList ⟨k, hk⟩, cycList_mem ⟨k, hk⟩⟩ := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih =>
        intro hk
        have hk' : k < 28 := by omega
        have hmod : (⟨k, hk'⟩ : Fin 28) + 1 = ⟨k + 1, hk⟩ := by
          apply Fin.ext; change (k + 1) % 28 = k + 1; exact Nat.mod_eq_of_lt hk
        have hadj : C.coe.Adj ⟨cycList ⟨k, hk'⟩, cycList_mem ⟨k, hk'⟩⟩
            ⟨cycList ⟨k + 1, hk⟩, cycList_mem ⟨k + 1, hk⟩⟩ := by
          rw [← hmod]; exact cycList_adj ⟨k, hk'⟩
        exact (ih hk').trans hadj.reachable
    have : Nonempty C.verts := ⟨⟨cycList 0, cycList_mem 0⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨ia, hia⟩ := cycList_surj a.1 a.2
    obtain ⟨ib, hib⟩ := cycList_surj b.1 b.2
    have ha : C.coe.Reachable ⟨cycList 0, cycList_mem 0⟩ a := by
      have := hstep ia.1 ia.2
      rwa [show (⟨cycList ia, cycList_mem ia⟩ : C.verts) = a from Subtype.ext hia] at this
    have hb : C.coe.Reachable ⟨cycList 0, cycList_mem 0⟩ b := by
      have := hstep ib.1 ib.2
      rwa [show (⟨cycList ib, cycList_mem ib⟩ : C.verts) = b from Subtype.ext hib] at this
    exact ha.symm.trans hb
  · intro v
    have heq : (Subtype.val '' C.coe.neighborSet v) =
        ↑(Finset.univ.filter fun w : Fin 30 => cAdjB v.1 w = true) := by
      ext x
      simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨y, hy⟩, hadj, rfl⟩; exact hadj
      · intro hadj; exact ⟨⟨x, C.edge_vert (show C.Adj v.1 x from hadj).symm⟩, hadj, rfl⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, heq, Set.ncard_coe_finset]
    exact C_deg_filter v.1 v.2

private lemma C_dominatesB :
    ∀ u v : Fin 30, adjB u v = true → ((u != 0 && u != 9) || (v != 0 && v != 9)) = true := by
  decide

private lemma C_dominates : Dominates C := by
  intro u v hadj
  have h := C_dominatesB u v hadj
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at h
  exact h

-- Computable Bool cut verifier (instant `decide`!)
private def isChordEnd (x : Fin 30) : Bool :=
  x != 0 && x != 9 && x != 1 && x != 4 && x != 5 && x != 12 && x != 13 && x != 14

private def chordMate (x : Fin 30) : Fin 30 :=
  match x.val with
  | 2  => 11 | 3  => 8  | 6  => 7  | 7  => 6  | 8  => 3  | 10 => 16 | 11 => 2
  | 15 => 17 | 16 => 10 | 17 => 15 | 18 => 19 | 19 => 18 | 20 => 21 | 21 => 20
  | 22 => 23 | 23 => 22 | 24 => 25 | 25 => 24 | 26 => 27 | 27 => 26 | 28 => 29
  | 29 => 28 | _  => 0

private lemma chordEnd_isChordB :
    ∀ x : Fin 30, isChordEnd x = true →
      adjB x (chordMate x) = true ∧ (x != 0 && x != 9) = true ∧
      (chordMate x != 0 && chordMate x != 9) = true ∧ cAdjB x (chordMate x) = false := by
  decide

private lemma chordEnd_isChord : ∀ x : Fin 30, isChordEnd x = true → IsChord C x (chordMate x) := by
  intro x hx
  rcases chordEnd_isChordB x hx with ⟨h1, h2, h3, h4⟩
  simp only [Bool.and_eq_true, bne_iff_ne] at h2 h3
  exact ⟨h1, h2, h3, fun h => by change cAdjB x (chordMate x) = true at h; rw [h4] at h; exact Bool.false_ne_true h⟩

private lemma gNbrs_distinct :
    ∀ x : Fin 30, (gNbrs x).1 ≠ (gNbrs x).2.1 ∧ (gNbrs x).1 ≠ (gNbrs x).2.2 ∧ (gNbrs x).2.1 ≠ (gNbrs x).2.2 := by
  decide

private lemma isFoot_01 : IsFoot C 0 1 := ⟨fun h => h.1 rfl, ⟨by decide, by decide⟩, by decide⟩
private lemma isFoot_04 : IsFoot C 0 4 := ⟨fun h => h.1 rfl, ⟨by decide, by decide⟩, by decide⟩
private lemma isFoot_05 : IsFoot C 0 5 := ⟨fun h => h.1 rfl, ⟨by decide, by decide⟩, by decide⟩
private lemma isFoot_912 : IsFoot C 9 12 := ⟨fun h => h.2 rfl, ⟨by decide, by decide⟩, by decide⟩
private lemma isFoot_913 : IsFoot C 9 13 := ⟨fun h => h.2 rfl, ⟨by decide, by decide⟩, by decide⟩
private lemma isFoot_914 : IsFoot C 9 14 := ⟨fun h => h.2 rfl, ⟨by decide, by decide⟩, by decide⟩

private lemma nonChord_in_C_is_foot :
    ∀ x : Fin 30, x ∈ C.verts → isChordEnd x ≠ true →
      x = 1 ∨ x = 4 ∨ x = 5 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by
  decide

private lemma contains_false_iff_not_mem {α : Type*} [BEq α] [LawfulBEq α] {L : List α} {x : α} :
    L.contains x = false ↔ x ∉ L := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]

private def nodupPairs : List (Fin 30 × Fin 30) → Bool
  | [] => true
  | p :: ps => !ps.contains p && nodupPairs ps

private lemma nodupPairs_sound : ∀ L : List (Fin 30 × Fin 30), nodupPairs L = true → L.Nodup
  | [], _ => List.nodup_nil
  | p :: ps, h => by
    simp only [nodupPairs, Bool.and_eq_true, Bool.not_eq_true', contains_false_iff_not_mem] at h
    exact List.nodup_cons.mpr ⟨h.1, nodupPairs_sound ps h.2⟩

private def validCutB (TL : List (Fin 30)) (a b : Fin 30) (EL : List (Fin 30 × Fin 30)) : Bool :=
  TL.contains a && isChordEnd a && !TL.contains b && isChordEnd b &&
  (List.finRange 30).all (fun x =>
    !TL.contains x ||
    (List.finRange 30).all (fun y =>
      TL.contains y || (adjB x y == EL.contains (x, y)))) &&
  nodupPairs EL &&
  EL.all (fun p => TL.contains p.1 && !TL.contains p.2)

private lemma vc_big : validCutB [0, 1, 2, 3, 4, 5, 6, 7, 8, 18, 19, 20, 21, 22, 23] 6 15 [(19, 10), (2, 11), (3, 24)] = true := by decide
private lemma vc_T1  : validCutB [1, 18, 19] 18 15 [(1, 0), (18, 6), (19, 10)] = true := by decide
private lemma vc_T4  : validCutB [4, 20, 21] 20 15 [(4, 0), (20, 2), (21, 8)] = true := by decide
private lemma vc_T5  : validCutB [5, 22, 23] 22 15 [(5, 0), (22, 3), (23, 7)] = true := by decide
private lemma vc_T12 : validCutB [12, 24, 25] 24 6 [(12, 9), (24, 3), (25, 15)] = true := by decide
private lemma vc_T13 : validCutB [13, 26, 27] 26 6 [(13, 9), (26, 10), (27, 17)] = true := by decide
private lemma vc_T14 : validCutB [14, 28, 29] 28 6 [(14, 9), (28, 11), (29, 16)] = true := by decide

private lemma vc_K1 : validCutB [0, 1, 18, 19, 5, 22, 23, 6, 7] 6 15 [(19, 10), (0, 4), (22, 3), (7, 2), (6, 8)] = true := by decide
private lemma vc_K2 : validCutB [0, 1, 18, 19, 4, 20, 21, 6, 8] 6 15 [(19, 10), (0, 5), (20, 2), (8, 3), (6, 7)] = true := by decide
private lemma vc_K3 : validCutB [0, 2, 4, 20, 21, 5, 22, 23, 7] 2 15 [(0, 1), (2, 11), (21, 8), (22, 3), (7, 6)] = true := by decide
private lemma vc_K4 : validCutB [2, 4, 20, 21, 6, 7, 8] 2 15 [(2, 11), (4, 0), (6, 18), (7, 23), (8, 3)] = true := by decide
private lemma vc_K5 : validCutB [9, 12, 24, 25, 14, 28, 29, 15, 16] 15 6 [(9, 13), (24, 3), (28, 11), (15, 17), (16, 10)] = true := by decide
private lemma vc_K6 : validCutB [9, 12, 24, 25, 13, 26, 27, 15, 17] 15 6 [(9, 14), (24, 3), (26, 10), (15, 16), (17, 11)] = true := by decide
private lemma vc_K7 : validCutB [9, 11, 13, 26, 27, 14, 28, 29, 17] 11 6 [(9, 12), (11, 2), (26, 10), (29, 16), (17, 15)] = true := by decide
private lemma vc_K8 : validCutB [11, 14, 28, 29, 15, 16, 17] 11 6 [(11, 2), (14, 9), (15, 25), (16, 10), (17, 27)] = true := by decide

private def allGEdgesLt : List (Fin 30 × Fin 30) :=
  [ (0, 1), (0, 4), (0, 5), (1, 18), (1, 19), (2, 7), (2, 11), (2, 20),
    (3, 8), (3, 22), (3, 24), (4, 20), (4, 21), (5, 22), (5, 23),
    (6, 7), (6, 8), (6, 18), (7, 23), (8, 21), (9, 12), (9, 13), (9, 14),
    (10, 16), (10, 19), (10, 26), (11, 17), (11, 28), (12, 24), (12, 25),
    (13, 26), (13, 27), (14, 28), (14, 29), (15, 16), (15, 17), (15, 25),
    (16, 29), (17, 27), (18, 19), (20, 21), (22, 23), (24, 25), (26, 27), (28, 29) ]

private lemma mem_allGEdgesLt :
    ∀ x y : Fin 30, x < y → adjB x y = true → (x, y) ∈ allGEdgesLt := by
  decide

-- Standalone arithmetic lemmas for Side 1 and Side 2 (each has only 12 variables -> instant omega!)
private lemma cut_three_cases {a b c : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hsum : a + b + c = 2) :
    (a = 1 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 1) := by
  omega

private lemma foot_tri_forced {a b c d e : ℕ}
    (ha : a = 0) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d = 1)
    (h1 : a + b + c = 2) (h2 : b + d + e = 2) :
    b = 1 ∧ c = 1 ∧ e = 0 := by
  omega

private lemma side2_cut12_false
    (t912 t913 t914 t1013 t1016 t1114 t1117 t1215 t1317 t1416 t1516 t1517 : ℕ)
    (b1 : t912 ≤ 1) (b2 : t913 ≤ 1) (b3 : t914 ≤ 1) (b4 : t1013 ≤ 1) (_b5 : t1016 ≤ 1)
    (_b6 : t1114 ≤ 1) (_b7 : t1117 ≤ 1) (b8 : t1215 ≤ 1) (b9 : t1317 ≤ 1) (b10 : t1416 ≤ 1)
    (_b11 : t1516 ≤ 1) (_b12 : t1517 ≤ 1)
    (h9 : t912 + t913 + t914 = 0 ∨ t912 + t913 + t914 = 2)
    (h10 : t1016 + 1 + t1013 = 2) (h11 : 1 + t1117 + t1114 = 2)
    (h12 : t912 + 0 + t1215 = 2) (h13 : t913 + t1013 + t1317 = 2) (h14 : t914 + t1114 + t1416 = 2)
    (h15 : t1516 + t1517 + t1215 = 2) (h16 : t1016 + t1516 + t1416 = 2) (h17 : t1117 + t1517 + t1317 = 2)
    (hk5 : t913 + 0 + t1114 + t1517 + t1016 ≠ 0)
    (hk6 : t914 + 0 + t1013 + t1516 + t1117 ≠ 0) : False := by
  rcases h9 with h9 | h9 <;> omega

private lemma side1_cut23_false
    (s01 s04 s05 s16 s24 s27 s35 s38 s48 s57 s67 s68 : ℕ)
    (b1 : s01 ≤ 1) (b2 : s04 ≤ 1) (b3 : s05 ≤ 1) (b4 : s16 ≤ 1) (b5 : s24 ≤ 1)
    (_b6 : s27 ≤ 1) (_b7 : s35 ≤ 1) (_b8 : s38 ≤ 1) (b9 : s48 ≤ 1) (b10 : s57 ≤ 1)
    (_b11 : s67 ≤ 1) (_b12 : s68 ≤ 1)
    (h0 : s01 + s04 + s05 = 0 ∨ s01 + s04 + s05 = 2)
    (h1 : s01 + s16 + 0 = 2) (h2 : s27 + 1 + s24 = 2) (h3 : s38 + s35 + 1 = 2)
    (h4 : s04 + s24 + s48 = 2) (h5 : s05 + s35 + s57 = 2) (h6 : s67 + s68 + s16 = 2)
    (h7 : s27 + s67 + s57 = 2) (h8 : s38 + s68 + s48 = 2)
    (hk1 : 0 + s04 + s35 + s27 + s68 ≠ 0)
    (hk2 : 0 + s05 + s24 + s38 + s67 ≠ 0) : False := by
  rcases h0 with h0 | h0 <;> omega

private lemma side1_cut13_unique
    (s01 s04 s05 s16 s24 s27 s35 s38 s48 s57 s67 s68 : ℕ)
    (_b1 : s01 ≤ 1) (b2 : s04 ≤ 1) (b3 : s05 ≤ 1) (b4 : s16 ≤ 1) (b5 : s24 ≤ 1)
    (b6 : s27 ≤ 1) (_b7 : s35 ≤ 1) (b8 : s38 ≤ 1) (_b9 : s48 ≤ 1) (_b10 : s57 ≤ 1)
    (b11 : s67 ≤ 1) (b12 : s68 ≤ 1)
    (h0 : s01 + s04 + s05 = 0 ∨ s01 + s04 + s05 = 2)
    (h1 : s01 + s16 + 1 = 2) (h2 : s27 + 0 + s24 = 2) (h3 : s38 + s35 + 1 = 2)
    (h4 : s04 + s24 + s48 = 2) (h5 : s05 + s35 + s57 = 2) (h6 : s67 + s68 + s16 = 2)
    (h7 : s27 + s67 + s57 = 2) (h8 : s38 + s68 + s48 = 2)
    (hk3 : s01 + 0 + s48 + s35 + s67 ≠ 0)
    (hk4 : 0 + s04 + s16 + s57 + s38 ≠ 0) :
    s01 = 0 ∧ s04 = 0 ∧ s05 = 0 ∧ s16 = 1 ∧ s24 = 1 ∧ s27 = 1 ∧
    s35 = 1 ∧ s38 = 0 ∧ s48 = 1 ∧ s57 = 1 ∧ s67 = 0 ∧ s68 = 1 := by
  rcases h0 with h0 | h0 <;> omega

private lemma side2_cut13_unique
    (t912 t913 t914 t1013 t1016 t1114 t1117 t1215 t1317 t1416 t1516 t1517 : ℕ)
    (_b1 : t912 ≤ 1) (b2 : t913 ≤ 1) (_b3 : t914 ≤ 1) (b4 : t1013 ≤ 1) (_b5 : t1016 ≤ 1)
    (b6 : t1114 ≤ 1) (b7 : t1117 ≤ 1) (b8 : t1215 ≤ 1) (_b9 : t1317 ≤ 1) (b10 : t1416 ≤ 1)
    (b11 : t1516 ≤ 1) (b12 : t1517 ≤ 1)
    (h9 : t912 + t913 + t914 = 0 ∨ t912 + t913 + t914 = 2)
    (h10 : t1016 + 1 + t1013 = 2) (h11 : 0 + t1117 + t1114 = 2)
    (h12 : t912 + 1 + t1215 = 2) (h13 : t913 + t1013 + t1317 = 2) (h14 : t914 + t1114 + t1416 = 2)
    (h15 : t1516 + t1517 + t1215 = 2) (h16 : t1016 + t1516 + t1416 = 2) (h17 : t1117 + t1517 + t1317 = 2)
    (hk7 : t912 + 0 + t1013 + t1416 + t1517 ≠ 0)
    (hk8 : 0 + t914 + t1215 + t1016 + t1317 ≠ 0) :
    t912 = 0 ∧ t913 = 0 ∧ t914 = 0 ∧ t1013 = 1 ∧ t1016 = 0 ∧ t1114 = 1 ∧
    t1117 = 1 ∧ t1215 = 1 ∧ t1317 = 1 ∧ t1416 = 1 ∧ t1516 = 1 ∧ t1517 = 0 := by
  rcases h9 with h9 | h9 <;> omega

-- 4. Master uniqueness lemma (inside `open scoped Classical`)
section MasterUniqueness

open scoped Classical

variable (D : G.Subgraph)

private noncomputable def dDeg (x : Fin 30) : ℕ :=
  (Finset.univ.filter fun y : Fin 30 => D.Adj x y).card

private lemma dDeg_eq_two (hD : IsCircuit D) {x : Fin 30} (hx : x ∈ D.verts) : dDeg D x = 2 := by
  have h1 := hD.2 ⟨x, hx⟩
  have heq : (Subtype.val '' D.coe.neighborSet ⟨x, hx⟩) =
      ↑(Finset.univ.filter fun y : Fin 30 => D.Adj x y) := by
    ext y
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨z, hz⟩, hadj, rfl⟩; exact hadj
    · intro hadj; exact ⟨⟨y, D.edge_vert (D.symm.symm _ _ hadj)⟩, hadj, rfl⟩
  have h2 : (D.coe.neighborSet ⟨x, hx⟩).ncard = dDeg D x := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, heq, Set.ncard_coe_finset, dDeg]
  omega

private lemma dDeg_eq_zero {x : Fin 30} (hx : x ∉ D.verts) : dDeg D x = 0 := by
  simp only [dDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
  intro y hadj
  exact hx (D.edge_vert hadj)

private lemma dDeg_even (hD : IsCircuit D) (x : Fin 30) : Even (dDeg D x) := by
  by_cases hx : x ∈ D.verts
  · rw [dDeg_eq_two D hD hx]; exact ⟨1, rfl⟩
  · rw [dDeg_eq_zero D hx]; exact ⟨0, rfl⟩

private lemma dDeg_zero_or_two (hD : IsCircuit D) (x : Fin 30) :
    dDeg D x = 0 ∨ dDeg D x = 2 := by
  by_cases hx : x ∈ D.verts
  · exact Or.inr (dDeg_eq_two D hD hx)
  · exact Or.inl (dDeg_eq_zero D hx)

private lemma chordEnd_mem (hChords : ∀ u v : Fin 30, IsChord C u v → u ∈ D.verts ∧ v ∈ D.verts)
    {x : Fin 30} (hx : isChordEnd x = true) : x ∈ D.verts :=
  (hChords x (chordMate x) (chordEnd_isChord x hx)).1

private noncomputable def cutCount (T : Finset (Fin 30)) : ℕ :=
  ∑ x ∈ T, (Finset.univ.filter fun y : Fin 30 => y ∉ T ∧ D.Adj x y).card

private lemma prod_filter_card_eq_sum (T U : Finset (Fin 30)) (P : Fin 30 → Fin 30 → Prop) :
    ((T ×ˢ U).filter fun p => P p.1 p.2).card = ∑ x ∈ T, (U.filter fun y => P x y).card := by
  simp only [Finset.card_filter, Finset.sum_product]

private lemma even_internal_sum (T : Finset (Fin 30)) :
    Even (∑ x ∈ T, (Finset.univ.filter fun y : Fin 30 => y ∈ T ∧ D.Adj x y).card) := by
  let S : Finset (Fin 30 × Fin 30) := (T ×ˢ T).filter fun p => D.Adj p.1 p.2
  have hcard : (∑ x ∈ T, (Finset.univ.filter fun y : Fin 30 => y ∈ T ∧ D.Adj x y).card) = S.card := by
    rw [prod_filter_card_eq_sum T T (fun x y => D.Adj x y)]
    apply Finset.sum_congr rfl
    intro x _
    congr 1; ext y; simp
  rw [hcard]
  let A := S.filter fun p => p.1.1 < p.2.1
  let B := S.filter fun p => p.2.1 < p.1.1
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [A, B, Finset.mem_filter] at hp1 hp2
    omega
  have hS : S = A ∪ B := by
    ext p
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hne : p.1 ≠ p.2 := G.ne_of_adj (D.adj_sub (Finset.mem_filter.mp hp).2)
      have hne' : p.1.1 ≠ p.2.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hcard_eq : A.card = B.card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p hp
      simp only [A, B, S, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, D.symm.symm _ _ hp.1.2⟩, hp.2⟩
    · intro p1 _ p2 _ h; exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, Prod.swap_swap p⟩
      simp only [A, B, S, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, D.symm.symm _ _ hp.1.2⟩, hp.2⟩
  rw [hS, Finset.card_union_of_disjoint hAB, hcard_eq]
  exact ⟨B.card, by omega⟩

private lemma cutCount_even (hD : IsCircuit D) (T : Finset (Fin 30)) : Even (cutCount D T) := by
  have h1 : Even (∑ x ∈ T, dDeg D x) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has]
      exact (dDeg_even D hD a).add ih
  have hsplit : ∑ x ∈ T, dDeg D x =
      (∑ x ∈ T, (Finset.univ.filter fun y : Fin 30 => y ∈ T ∧ D.Adj x y).card) + cutCount D T := by
    rw [cutCount, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [dDeg, ← Finset.card_union_of_disjoint]
    · congr 1; ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]; intro y hy1 hy2
      simp only [Finset.mem_filter] at hy1 hy2
      exact hy2.2.1 hy1.2.1
  have h2 := even_internal_sum D T
  obtain ⟨k1, hk1⟩ := h1
  obtain ⟨k2, hk2⟩ := h2
  exact ⟨k1 - k2, by omega⟩

private lemma walk_crosses_cut {T : Finset (Fin 30)} {a b : D.verts}
    (ha : a.1 ∈ T) (hb : b.1 ∉ T) (p : D.coe.Walk a b) :
    ∃ x ∈ T, ∃ y ∉ T, D.Adj x y := by
  induction p with
  | nil => exact absurd ha hb
  | @cons u v w huv p ih =>
    by_cases hv : v.1 ∈ T
    · exact ih hv hb
    · exact ⟨u.1, ha, v.1, hv, huv⟩

private lemma cutCount_pos (hD : IsCircuit D) {T : Finset (Fin 30)}
    {a b : Fin 30} (haT : a ∈ T) (haD : a ∈ D.verts) (hbT : b ∉ T) (hbD : b ∈ D.verts) :
    0 < cutCount D T := by
  obtain ⟨p⟩ := hD.1 ⟨a, haD⟩ ⟨b, hbD⟩
  obtain ⟨x, hxT, y, hyT, hxy⟩ := walk_crosses_cut D haT hbT p
  have h1 : 0 < (Finset.univ.filter fun z : Fin 30 => z ∉ T ∧ D.Adj x z).card :=
    Finset.card_pos.mpr ⟨y, by simp [hyT, hxy]⟩
  have h2 : (Finset.univ.filter fun z : Fin 30 => z ∉ T ∧ D.Adj x z).card ≤ cutCount D T :=
    Finset.single_le_sum (f := fun u => (Finset.univ.filter fun z : Fin 30 => z ∉ T ∧ D.Adj u z).card)
      (fun _ _ => Nat.zero_le _) hxT
  omega

private noncomputable def eBit (x y : Fin 30) : ℕ := if D.Adj x y then 1 else 0

private lemma eBit_symm (x y : Fin 30) : eBit D x y = eBit D y x := by
  simp only [eBit]
  by_cases h : D.Adj x y
  · simp [h, D.symm.symm _ _ h]
  · have h2 : ¬ D.Adj y x := fun hyx => h (D.symm.symm _ _ hyx)
    simp [h, h2]

private lemma eBit_le_one (x y : Fin 30) : eBit D x y ≤ 1 := by
  simp only [eBit]; split_ifs <;> omega

private lemma dDeg_eq_sum3 (x : Fin 30) :
    dDeg D x = eBit D x (gNbrs x).1 + eBit D x (gNbrs x).2.1 + eBit D x (gNbrs x).2.2 := by
  let a := (gNbrs x).1
  let b := (gNbrs x).2.1
  let c := (gNbrs x).2.2
  have hdist := gNbrs_distinct x
  have hsub : ∀ y : Fin 30, D.Adj x y → y = a ∨ y = b ∨ y = c := by
    intro y hy
    have hg : adjB x y = true := D.adj_sub hy
    simpa [adjB, a, b, c, Bool.or_eq_true, beq_iff_eq, or_assoc] using hg
  have hset : (Finset.univ.filter fun y : Fin 30 => D.Adj x y) =
      ({a, b, c} : Finset (Fin 30)).filter (fun y => D.Adj x y) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => ⟨hsub y h, h⟩, fun h => h.2⟩
  rw [dDeg, hset]
  have hcard : ∀ (p q r : Fin 30), p ≠ q → p ≠ r → q ≠ r →
      (({p, q, r} : Finset (Fin 30)).filter (fun y => D.Adj x y)).card =
      eBit D x p + eBit D x q + eBit D x r := by
    intro p q r hpq hpr hqr
    simp only [Finset.filter_insert, Finset.filter_singleton, eBit]
    split_ifs <;> simp_all [Finset.card_insert_of_notMem]
  exact hcard a b c hdist.1 hdist.2.1 hdist.2.2

private lemma cutCount_eq_sum_pairs (T : Finset (Fin 30)) (L : List (Fin 30 × Fin 30))
    (hL : ∀ x ∈ T, ∀ y ∉ T, G.Adj x y ↔ (x, y) ∈ L)
    (hNd : L.Nodup)
    (hIn : ∀ p ∈ L, p.1 ∈ T ∧ p.2 ∉ T) :
    cutCount D T = (L.map fun p => eBit D p.1 p.2).sum := by
  have h1 : cutCount D T = ((T ×ˢ Tᶜ).filter fun p => D.Adj p.1 p.2).card := by
    rw [cutCount, prod_filter_card_eq_sum T Tᶜ (fun x y => D.Adj x y)]
    apply Finset.sum_congr rfl
    intro x _
    congr 1; ext y; simp
  rw [h1]
  have h2 : (T ×ˢ Tᶜ).filter (fun p => D.Adj p.1 p.2) =
      (L.toFinset).filter (fun p => D.Adj p.1 p.2) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_compl, List.mem_toFinset]
    constructor
    · rintro ⟨⟨hx, hy⟩, hadj⟩
      exact ⟨(hL x hx y hy).mp (D.adj_sub hadj), hadj⟩
    · rintro ⟨hmem, hadj⟩
      exact ⟨hIn (x, y) hmem, hadj⟩
  rw [h2]
  clear h1 h2 hL hIn
  induction L with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, hnd⟩ := List.nodup_cons.mp hNd
    simp only [List.toFinset_cons, Finset.filter_insert, List.map_cons, List.sum_cons]
    have hp' : p ∉ ps.toFinset.filter (fun q => D.Adj q.1 q.2) := by
      simp [hp]
    by_cases h : D.Adj p.1 p.2
    · rw [if_pos h, Finset.card_insert_of_notMem hp', ih hnd]
      simp [eBit, h]; omega
    · rw [if_neg h, ih hnd]
      simp [eBit, h]

private lemma validCutB_sound {TL : List (Fin 30)} {a b : Fin 30} {EL : List (Fin 30 × Fin 30)}
    (hv : validCutB TL a b EL = true) :
    a ∈ TL.toFinset ∧ isChordEnd a = true ∧ b ∉ TL.toFinset ∧ isChordEnd b = true ∧
    (∀ x ∈ TL.toFinset, ∀ y ∉ TL.toFinset, G.Adj x y ↔ (x, y) ∈ EL) ∧
    EL.Nodup ∧ (∀ p ∈ EL, p.1 ∈ TL.toFinset ∧ p.2 ∉ TL.toFinset) := by
  simp only [validCutB, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
    contains_false_iff_not_mem, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨ha, haC⟩, hb⟩, hbC⟩, hAdj⟩, hNd⟩, hIn⟩
  refine ⟨List.mem_toFinset.mpr ha, haC, fun h => hb (List.mem_toFinset.mp h), hbC, ?_, nodupPairs_sound EL hNd, ?_⟩
  · intro x hx y hy
    have hxy := hAdj x
    have hx' : x ∈ TL := List.mem_toFinset.mp hx
    have hy' : y ∉ TL := fun h => hy (List.mem_toFinset.mpr h)
    rcases hxy with hnotx | hall
    · exact absurd hx' hnotx
    · rcases hall y with hiny | heq
      · exact absurd hiny hy'
      · change adjB x y = true ↔ (x, y) ∈ EL
        rw [heq]; exact List.contains_iff_mem
  · intro p hp
    obtain ⟨h1, h2⟩ := hIn p hp
    exact ⟨List.mem_toFinset.mpr h1, fun h => h2 (List.mem_toFinset.mp h)⟩

private lemma cut_three_of_valid (hD : IsCircuit D)
    (hChords : ∀ u v : Fin 30, IsChord C u v → u ∈ D.verts ∧ v ∈ D.verts)
    {TL : List (Fin 30)} {a b : Fin 30} {p1 p2 p3 : Fin 30 × Fin 30}
    (hv : validCutB TL a b [p1, p2, p3] = true) :
    eBit D p1.1 p1.2 + eBit D p2.1 p2.2 + eBit D p3.1 p3.2 = 2 := by
  rcases validCutB_sound hv with ⟨haT, haC, hbT, hbC, hL, hNd, hIn⟩
  have heq := cutCount_eq_sum_pairs D TL.toFinset [p1, p2, p3] hL hNd hIn
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at heq
  have hpos := cutCount_pos D hD haT (chordEnd_mem D hChords haC) hbT (chordEnd_mem D hChords hbC)
  have heven := cutCount_even D hD TL.toFinset
  have hb1 := eBit_le_one D p1.1 p1.2
  have hb2 := eBit_le_one D p2.1 p2.2
  have hb3 := eBit_le_one D p3.1 p3.2
  obtain ⟨k, hk⟩ := heven
  omega

private lemma cut_five_of_valid (hD : IsCircuit D)
    (hChords : ∀ u v : Fin 30, IsChord C u v → u ∈ D.verts ∧ v ∈ D.verts)
    {TL : List (Fin 30)} {a b : Fin 30} {p1 p2 p3 p4 p5 : Fin 30 × Fin 30}
    (hv : validCutB TL a b [p1, p2, p3, p4, p5] = true) :
    eBit D p1.1 p1.2 + eBit D p2.1 p2.2 + eBit D p3.1 p3.2 + eBit D p4.1 p4.2 + eBit D p5.1 p5.2 ≠ 0 := by
  rcases validCutB_sound hv with ⟨haT, haC, hbT, hbC, hL, hNd, hIn⟩
  have heq := cutCount_eq_sum_pairs D TL.toFinset [p1, p2, p3, p4, p5] hL hNd hIn
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at heq
  have hpos := cutCount_pos D hD haT (chordEnd_mem D hChords haC) hbT (chordEnd_mem D hChords hbC)
  omega

private lemma master_eq_C (hD : IsCircuit D)
    (hChords : ∀ u v : Fin 30, IsChord C u v → u ∈ D.verts ∧ v ∈ D.verts)
    (hFeet : ∀ v u : Fin 30, IsFoot C v u → u ∉ D.verts → v ∈ D.verts) :
    D = C := by
  have hcut_big : eBit D 19 10 + eBit D 2 11 + eBit D 3 24 = 2 := cut_three_of_valid D hD hChords vc_big
  have hcut_T1  : eBit D 1 0 + eBit D 18 6 + eBit D 19 10 = 2 := cut_three_of_valid D hD hChords vc_T1
  have hcut_T4  : eBit D 4 0 + eBit D 20 2 + eBit D 21 8 = 2 := cut_three_of_valid D hD hChords vc_T4
  have hcut_T5  : eBit D 5 0 + eBit D 22 3 + eBit D 23 7 = 2 := cut_three_of_valid D hD hChords vc_T5
  have hcut_T12 : eBit D 12 9 + eBit D 24 3 + eBit D 25 15 = 2 := cut_three_of_valid D hD hChords vc_T12
  have hcut_T13 : eBit D 13 9 + eBit D 26 10 + eBit D 27 17 = 2 := cut_three_of_valid D hD hChords vc_T13
  have hcut_T14 : eBit D 14 9 + eBit D 28 11 + eBit D 29 16 = 2 := cut_three_of_valid D hD hChords vc_T14

  have hd0 : eBit D 0 1 + eBit D 0 4 + eBit D 0 5 = 0 ∨ eBit D 0 1 + eBit D 0 4 + eBit D 0 5 = 2 := by
    simpa [dDeg_eq_sum3, gNbrs] using dDeg_zero_or_two D hD 0
  have hd2 : eBit D 2 7 + eBit D 2 11 + eBit D 2 20 = 2 := by
    simpa [dDeg_eq_sum3, gNbrs] using dDeg_eq_two D hD (chordEnd_mem D hChords (x := 2) rfl)
  have hd3 : eBit D 3 8 + eBit D 3 22 + eBit D 3 24 = 2 := by
    simpa [dDeg_eq_sum3, gNbrs] using dDeg_eq_two D hD (chordEnd_mem D hChords (x := 3) rfl)
  have hd6 : eBit D 6 7 + eBit D 6 8 + eBit D 6 18 = 2 := by
    simpa [dDeg_eq_sum3, gNbrs] using dDeg_eq_two D hD (chordEnd_mem D hChords (x := 6) rfl)
  have hd7 : eBit D 7 2 + eBit D 7 6 + eBit D 7 23 = 2 := by
    simpa [dDeg_eq_sum3, gNbrs] using dDeg_eq_two D hD (chordEnd_mem D hChords (x := 7) rfl)
  have hd8 : eBit D 8 3 + eBit D 8 6 + eBit D 8 21 = 2 := by
    simpa [dDeg_eq_sum3, gNbrs] using dDeg_eq_two D hD (chordEnd_mem D hChords (x := 8) rfl)
  have hd9 : eBit D 9 12 + eBit D 9 13 + eBit D 9 14 = 0 ∨ eBit D 9 12 + eBit D 9 13 + eBit D 9 14 = 2 := by
    simpa [dDeg_eq_sum3, gNbrs] using dDeg_zero_or_two D hD 9
  have hd10 : eBit D 10 16 + eBit D 10 19 + eBit D 10 26 = 2 := by
    simpa [dDeg_eq_sum3, gNbrs] using dDeg_eq_two D hD (chordEnd_mem D hChords (x := 10) rfl)
  have hd11 : eBit D 11 2 + eBit D 11 17 + eBit D 11 28 = 2 := by
    simpa [dDeg_eq_sum3, gNbrs] using dDeg_eq_two D hD (chordEnd_mem D hChords (x := 11) rfl)
  have hd15 : eBit D 15 16 + eBit D 15 17 + eBit D 15 25 = 2 := by
    simpa [dDeg_eq_sum3, gNbrs] using dDeg_eq_two D hD (chordEnd_mem D hChords (x := 15) rfl)
  have hd16 : eBit D 16 10 + eBit D 16 15 + eBit D 16 29 = 2 := by
    simpa [dDeg_eq_sum3, gNbrs] using dDeg_eq_two D hD (chordEnd_mem D hChords (x := 16) rfl)
  have hd17 : eBit D 17 11 + eBit D 17 15 + eBit D 17 27 = 2 := by
    simpa [dDeg_eq_sum3, gNbrs] using dDeg_eq_two D hD (chordEnd_mem D hChords (x := 17) rfl)

  have hk1 : eBit D 19 10 + eBit D 0 4 + eBit D 22 3 + eBit D 7 2 + eBit D 6 8 ≠ 0 := cut_five_of_valid D hD hChords vc_K1
  have hk2 : eBit D 19 10 + eBit D 0 5 + eBit D 20 2 + eBit D 8 3 + eBit D 6 7 ≠ 0 := cut_five_of_valid D hD hChords vc_K2
  have hk3 : eBit D 0 1 + eBit D 2 11 + eBit D 21 8 + eBit D 22 3 + eBit D 7 6 ≠ 0 := cut_five_of_valid D hD hChords vc_K3
  have hk4 : eBit D 2 11 + eBit D 4 0 + eBit D 6 18 + eBit D 7 23 + eBit D 8 3 ≠ 0 := cut_five_of_valid D hD hChords vc_K4
  have hk5 : eBit D 9 13 + eBit D 24 3 + eBit D 28 11 + eBit D 15 17 + eBit D 16 10 ≠ 0 := cut_five_of_valid D hD hChords vc_K5
  have hk6 : eBit D 9 14 + eBit D 24 3 + eBit D 26 10 + eBit D 15 16 + eBit D 17 11 ≠ 0 := cut_five_of_valid D hD hChords vc_K6
  have hk7 : eBit D 9 12 + eBit D 11 2 + eBit D 26 10 + eBit D 29 16 + eBit D 17 15 ≠ 0 := cut_five_of_valid D hD hChords vc_K7
  have hk8 : eBit D 11 2 + eBit D 14 9 + eBit D 15 25 + eBit D 16 10 + eBit D 17 27 ≠ 0 := cut_five_of_valid D hD hChords vc_K8

  rw [eBit_symm D 1 0] at hcut_T1
  rw [eBit_symm D 4 0, eBit_symm D 20 2, eBit_symm D 21 8] at hcut_T4
  rw [eBit_symm D 5 0, eBit_symm D 22 3, eBit_symm D 23 7] at hcut_T5
  rw [eBit_symm D 12 9, eBit_symm D 24 3, eBit_symm D 25 15] at hcut_T12
  rw [eBit_symm D 13 9, eBit_symm D 26 10, eBit_symm D 27 17] at hcut_T13
  rw [eBit_symm D 14 9, eBit_symm D 28 11, eBit_symm D 29 16] at hcut_T14
  rw [eBit_symm D 6 18] at hd6
  rw [eBit_symm D 7 2, eBit_symm D 7 6] at hd7
  rw [eBit_symm D 8 3, eBit_symm D 8 6] at hd8
  rw [eBit_symm D 10 19] at hd10
  rw [eBit_symm D 11 2] at hd11
  rw [eBit_symm D 16 10, eBit_symm D 16 15] at hd16
  rw [eBit_symm D 17 11, eBit_symm D 17 15] at hd17
  rw [eBit_symm D 22 3, eBit_symm D 7 2] at hk1
  rw [eBit_symm D 20 2, eBit_symm D 8 3] at hk2
  rw [eBit_symm D 21 8, eBit_symm D 22 3, eBit_symm D 7 6] at hk3
  rw [eBit_symm D 4 0, eBit_symm D 6 18, eBit_symm D 8 3] at hk4
  rw [eBit_symm D 24 3, eBit_symm D 28 11, eBit_symm D 16 10] at hk5
  rw [eBit_symm D 24 3, eBit_symm D 26 10, eBit_symm D 17 11] at hk6
  rw [eBit_symm D 11 2, eBit_symm D 26 10, eBit_symm D 29 16, eBit_symm D 17 15] at hk7
  rw [eBit_symm D 11 2, eBit_symm D 14 9, eBit_symm D 16 10] at hk8

  have hcut_cases := cut_three_cases (eBit_le_one D 19 10) (eBit_le_one D 2 11) (eBit_le_one D 3 24) hcut_big

  have hcut_exact : eBit D 19 10 = 1 ∧ eBit D 2 11 = 0 ∧ eBit D 3 24 = 1 := by
    rcases hcut_cases with ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩ | hok
    · exact absurd (side2_cut12_false _ _ _ _ _ _ _ _ _ _ _ _
        (eBit_le_one D 9 12) (eBit_le_one D 9 13) (eBit_le_one D 9 14)
        (eBit_le_one D 10 26) (eBit_le_one D 10 16) (eBit_le_one D 11 28)
        (eBit_le_one D 11 17) (eBit_le_one D 15 25) (eBit_le_one D 17 27)
        (eBit_le_one D 16 29) (eBit_le_one D 15 16) (eBit_le_one D 15 17)
        hd9 (hc1 ▸ hd10) (hc2 ▸ hd11) (hc3 ▸ hcut_T12) hcut_T13 hcut_T14
        hd15 hd16 hd17 (hc3 ▸ hk5) (hc3 ▸ hk6)) id
    · exact absurd (side1_cut23_false _ _ _ _ _ _ _ _ _ _ _ _
        (eBit_le_one D 0 1) (eBit_le_one D 0 4) (eBit_le_one D 0 5)
        (eBit_le_one D 18 6) (eBit_le_one D 2 20) (eBit_le_one D 2 7)
        (eBit_le_one D 3 22) (eBit_le_one D 3 8) (eBit_le_one D 8 21)
        (eBit_le_one D 7 23) (eBit_le_one D 6 7) (eBit_le_one D 6 8)
        hd0 (hc1 ▸ hcut_T1) (hc2 ▸ hd2) (hc3 ▸ hd3) hcut_T4 hcut_T5
        hd6 hd7 hd8 (hc1 ▸ hk1) (hc1 ▸ hk2)) id
    · exact hok
  rcases hcut_exact with ⟨h_ce1, h_ce2, h_ce3⟩

  have hS1 := side1_cut13_unique _ _ _ _ _ _ _ _ _ _ _ _
    (eBit_le_one D 0 1) (eBit_le_one D 0 4) (eBit_le_one D 0 5)
    (eBit_le_one D 18 6) (eBit_le_one D 2 20) (eBit_le_one D 2 7)
    (eBit_le_one D 3 22) (eBit_le_one D 3 8) (eBit_le_one D 8 21)
    (eBit_le_one D 7 23) (eBit_le_one D 6 7) (eBit_le_one D 6 8)
    hd0 (h_ce1 ▸ hcut_T1) (h_ce2 ▸ hd2) (h_ce3 ▸ hd3) hcut_T4 hcut_T5
    hd6 hd7 hd8 (h_ce2 ▸ hk3) (h_ce2 ▸ hk4)
  have hS2 := side2_cut13_unique _ _ _ _ _ _ _ _ _ _ _ _
    (eBit_le_one D 9 12) (eBit_le_one D 9 13) (eBit_le_one D 9 14)
    (eBit_le_one D 10 26) (eBit_le_one D 10 16) (eBit_le_one D 11 28)
    (eBit_le_one D 11 17) (eBit_le_one D 15 25) (eBit_le_one D 17 27)
    (eBit_le_one D 16 29) (eBit_le_one D 15 16) (eBit_le_one D 15 17)
    hd9 (h_ce1 ▸ hd10) (h_ce2 ▸ hd11) (h_ce3 ▸ hcut_T12) hcut_T13 hcut_T14
    hd15 hd16 hd17 (h_ce2 ▸ hk7) (h_ce2 ▸ hk8)

  rcases hS1 with ⟨h_01, h_04, h_05, h_16, h_24, h_27, h_35, h_38, h_48, h_57, h_67, h_68⟩
  rcases hS2 with ⟨h_912, h_913, h_914, h_1013, h_1016, h_1114, h_1117, h_1215, h_1317, h_1416, h_1516, h_1517⟩

  have h0_out : (0 : Fin 30) ∉ D.verts := by
    intro h0
    have hdeg := dDeg_eq_two D hD h0
    rw [dDeg_eq_sum3] at hdeg
    change eBit D 0 1 + eBit D 0 4 + eBit D 0 5 = 2 at hdeg
    rw [h_01, h_04, h_05] at hdeg
    exact Nat.zero_ne_add_one 1 hdeg
  have h9_out : (9 : Fin 30) ∉ D.verts := by
    intro h9
    have hdeg := dDeg_eq_two D hD h9
    rw [dDeg_eq_sum3] at hdeg
    change eBit D 9 12 + eBit D 9 13 + eBit D 9 14 = 2 at hdeg
    rw [h_912, h_913, h_914] at hdeg
    exact Nat.zero_ne_add_one 1 hdeg

  have hverts : D.verts = C.verts := by
    ext x
    constructor
    · intro hx
      show x ≠ 0 ∧ x ≠ 9
      exact ⟨fun h => h0_out (h ▸ hx), fun h => h9_out (h ▸ hx)⟩
    · intro hx
      by_cases hc : isChordEnd x = true
      · exact chordEnd_mem D hChords hc
      · rcases nonChord_in_C_is_foot x hx hc with rfl | rfl | rfl | rfl | rfl | rfl
        · by_contra h; exact h0_out (hFeet 0 1 isFoot_01 h)
        · by_contra h; exact h0_out (hFeet 0 4 isFoot_04 h)
        · by_contra h; exact h0_out (hFeet 0 5 isFoot_05 h)
        · by_contra h; exact h9_out (hFeet 9 12 isFoot_912 h)
        · by_contra h; exact h9_out (hFeet 9 13 isFoot_913 h)
        · by_contra h; exact h9_out (hFeet 9 14 isFoot_914 h)

  have hd_all : ∀ x : Fin 30, x ∈ C.verts → dDeg D x = 2 := by
    intro x hx; exact dDeg_eq_two D hD (hverts ▸ hx)

  have h1_deg : eBit D 1 0 + eBit D 1 18 + eBit D 1 19 = 2 := by simpa [dDeg_eq_sum3, gNbrs] using hd_all 1 ⟨by decide, by decide⟩
  have h4_deg : eBit D 4 0 + eBit D 4 20 + eBit D 4 21 = 2 := by simpa [dDeg_eq_sum3, gNbrs] using hd_all 4 ⟨by decide, by decide⟩
  have h5_deg : eBit D 5 0 + eBit D 5 22 + eBit D 5 23 = 2 := by simpa [dDeg_eq_sum3, gNbrs] using hd_all 5 ⟨by decide, by decide⟩
  have h12_deg : eBit D 12 9 + eBit D 12 24 + eBit D 12 25 = 2 := by simpa [dDeg_eq_sum3, gNbrs] using hd_all 12 ⟨by decide, by decide⟩
  have h13_deg : eBit D 13 9 + eBit D 13 26 + eBit D 13 27 = 2 := by simpa [dDeg_eq_sum3, gNbrs] using hd_all 13 ⟨by decide, by decide⟩
  have h14_deg : eBit D 14 9 + eBit D 14 28 + eBit D 14 29 = 2 := by simpa [dDeg_eq_sum3, gNbrs] using hd_all 14 ⟨by decide, by decide⟩
  have h18_deg : eBit D 18 1 + eBit D 18 6 + eBit D 18 19 = 2 := by simpa [dDeg_eq_sum3, gNbrs] using hd_all 18 ⟨by decide, by decide⟩
  have h20_deg : eBit D 20 2 + eBit D 20 4 + eBit D 20 21 = 2 := by simpa [dDeg_eq_sum3, gNbrs] using hd_all 20 ⟨by decide, by decide⟩
  have h22_deg : eBit D 22 3 + eBit D 22 5 + eBit D 22 23 = 2 := by simpa [dDeg_eq_sum3, gNbrs] using hd_all 22 ⟨by decide, by decide⟩
  have h24_deg : eBit D 24 3 + eBit D 24 12 + eBit D 24 25 = 2 := by simpa [dDeg_eq_sum3, gNbrs] using hd_all 24 ⟨by decide, by decide⟩
  have h26_deg : eBit D 26 10 + eBit D 26 13 + eBit D 26 27 = 2 := by simpa [dDeg_eq_sum3, gNbrs] using hd_all 26 ⟨by decide, by decide⟩
  have h28_deg : eBit D 28 11 + eBit D 28 14 + eBit D 28 29 = 2 := by simpa [dDeg_eq_sum3, gNbrs] using hd_all 28 ⟨by decide, by decide⟩

  rw [eBit_symm D 1 0] at h1_deg
  rw [eBit_symm D 4 0] at h4_deg
  rw [eBit_symm D 5 0] at h5_deg
  rw [eBit_symm D 12 9] at h12_deg
  rw [eBit_symm D 13 9] at h13_deg
  rw [eBit_symm D 14 9] at h14_deg
  rw [eBit_symm D 18 1] at h18_deg
  rw [eBit_symm D 20 2, eBit_symm D 20 4, add_comm (eBit D 2 20) (eBit D 4 20)] at h20_deg
  rw [eBit_symm D 22 3, eBit_symm D 22 5, add_comm (eBit D 3 22) (eBit D 5 22)] at h22_deg
  rw [eBit_symm D 24 3, eBit_symm D 24 12, add_comm (eBit D 3 24) (eBit D 12 24)] at h24_deg
  rw [eBit_symm D 26 10, eBit_symm D 26 13, add_comm (eBit D 10 26) (eBit D 13 26)] at h26_deg
  rw [eBit_symm D 28 11, eBit_symm D 28 14, add_comm (eBit D 11 28) (eBit D 14 28)] at h28_deg

  rcases foot_tri_forced h_01 (eBit_le_one D 1 18) (eBit_le_one D 1 19) h_16 h1_deg h18_deg with ⟨h_118, h_119, h_1819⟩
  rcases foot_tri_forced h_04 (eBit_le_one D 4 20) (eBit_le_one D 4 21) h_24 h4_deg h20_deg with ⟨h_420, h_421, h_2021⟩
  rcases foot_tri_forced h_05 (eBit_le_one D 5 22) (eBit_le_one D 5 23) h_35 h5_deg h22_deg with ⟨h_522, h_523, h_2223⟩
  rcases foot_tri_forced h_912 (eBit_le_one D 12 24) (eBit_le_one D 12 25) h_ce3 h12_deg h24_deg with ⟨h_1224, h_1225, h_2425⟩
  rcases foot_tri_forced h_913 (eBit_le_one D 13 26) (eBit_le_one D 13 27) h_1013 h13_deg h26_deg with ⟨h_1326, h_1327, h_2627⟩
  rcases foot_tri_forced h_914 (eBit_le_one D 14 28) (eBit_le_one D 14 29) h_1114 h14_deg h28_deg with ⟨h_1428, h_1429, h_2829⟩

  have hBit1 : ∀ x y : Fin 30, eBit D x y = 1 → D.Adj x y := by
    intro x y h; simp only [eBit] at h; split_ifs at h with hd; exact hd
  have hBit0 : ∀ x y : Fin 30, eBit D x y = 0 → ¬ D.Adj x y := by
    intro x y h; simp only [eBit] at h; split_ifs at h with hd; exact hd

  have hadj_eq : ∀ x y : Fin 30, D.Adj x y ↔ C.Adj x y := by
    have hlt : ∀ x y : Fin 30, x < y → G.Adj x y → (D.Adj x y ↔ C.Adj x y) := by
      intro x y hxy hG
      have hcases := mem_allGEdgesLt x y hxy hG
      simp only [allGEdgesLt, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hcases
      rcases hcases with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        first
        | exact ⟨fun h => absurd h (hBit0 _ _ (by assumption)), fun h => Bool.noConfusion h⟩
        | exact ⟨fun _ => rfl, fun _ => hBit1 _ _ (by assumption)⟩
        | exact ⟨fun _ => rfl, fun _ => D.symm.symm _ _ (hBit1 _ _ (by assumption))⟩
    intro x y
    by_cases hG : G.Adj x y
    · have hne : x ≠ y := G.ne_of_adj hG
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact hlt x y h1 hG
      · constructor
        · intro h; exact C.symm.symm _ _ ((hlt y x h2 (G.symm.symm _ _ hG)).mp (D.symm.symm _ _ h))
        · intro h; exact D.symm.symm _ _ ((hlt y x h2 (G.symm.symm _ _ hG)).mpr (C.symm.symm _ _ h))
    · exact ⟨fun h => absurd (D.adj_sub h) hG, fun h => absurd (C.adj_sub h) hG⟩

  exact SimpleGraph.Subgraph.ext hverts (funext₂ fun x y => propext (hadj_eq x y))

end MasterUniqueness

private lemma C_stable : Stable C := by
  intro D hD hSub
  refine master_eq_C D hD ?_ ?_
  · intro u v huv
    exact ⟨hSub huv.2.1, hSub huv.2.2.1⟩
  · intro v u huv hu
    exact absurd (hSub huv.2.1) hu

private lemma no_vertocycle : ¬ ∃ D : G.Subgraph, IsVertocycle C D := by
  rintro ⟨D, hD, hConn, hChords, hFeet⟩
  have hEq : D = C := master_eq_C D hD hChords hFeet
  subst hEq
  have hEmpty : (C.spanningCoe ∆ C.spanningCoe).support = ∅ := by
    simp
  have hNonempty : Nonempty (C.spanningCoe ∆ C.spanningCoe).support := hConn.nonempty
  rw [hEmpty] at hNonempty
  exact hNonempty.elim fun ⟨x, hx⟩ => hx

end OMA.MO332183Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332183.main) := by
  intro hMain
  exact OMA.MO332183Disproof.no_vertocycle
    (hMain 30 OMA.MO332183Disproof.G
      OMA.MO332183Disproof.G_threeConnected
      OMA.MO332183Disproof.G_cubic
      OMA.MO332183Disproof.C
      OMA.MO332183Disproof.C_isCircuit
      OMA.MO332183Disproof.C_dominates
      OMA.MO332183Disproof.C_stable)
