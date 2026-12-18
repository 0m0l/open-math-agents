import OMAReductions.R_Erdos85_erdos_85_R1_H2_R2

/-
# Erdős 85. Interpolating the minimum degree by a switch

Credit: @lastguru-net.

The obstruction lemma of @desenyon reduces the problem to a regular graph
in which every neighborhood induces a perfect matching. Delete a center v,
one endpoint x of a pair xy and a union of other pairs. This costs y one
neighbor too many. Pick another surviving neighbor t of v and add yt.
To prevent four-cycles, delete the middle edges of all paths y-z-w-t.
These form a matching and both ends of each such edge had full degree.
-/

open SimpleGraph Filter Finset
open scoped Classical

open OMA.R_Erdos85_erdos_85_R1_H2_R2
namespace Interval85

/-- For disjoint neighborhoods of nonadjacent y and t, insert the edge yt
and remove all edges between the neighborhoods. These deletions form a matching.
Any four-cycle through yt would require one of the removed edges. -/
lemma edge_switch {V : Type} [Fintype V] (J : SimpleGraph V)
    (hf : ¬ cycleGraph 4 ⊑ J)
    (y t : V) (hne : y ≠ t) (hn : ¬ J.Adj y t)
    (hdis : ∀ z, J.Adj y z → J.Adj t z → False) :
    ∃ H : SimpleGraph V, ¬ cycleGraph 4 ⊑ H ∧ J.degree y + 1 ≤ H.degree y ∧
      (∀ w, J.degree w ≤ H.degree w + 1) ∧
      (∀ w, (∀ z, J.Adj w z → J.Adj y w → J.Adj t z → False) →
            (∀ z, J.Adj w z → J.Adj t w → J.Adj y z → False) →
            J.degree w ≤ H.degree w) := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun a b => (J.Adj a b ∧ ¬(J.Adj y a ∧ J.Adj t b) ∧ ¬(J.Adj t a ∧ J.Adj y b))
          ∨ (a = y ∧ b = t) ∨ (a = t ∧ b = y)
      symm := by
        constructor
        rintro a b (⟨h, p, q⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact .inl ⟨h.symm, fun h => q h.symm, fun h => p h.symm⟩
        · exact .inr (.inr ⟨rfl, rfl⟩)
        · exact .inr (.inl ⟨rfl, rfl⟩)
      loopless := by
        constructor
        rintro a (⟨h, -, -⟩ | ⟨p, q⟩ | ⟨p, q⟩)
        · exact J.irrefl h
        · exact hne (p.symm.trans q)
        · exact hne (q.symm.trans p) }
  let : DecidableRel H.Adj := fun a b => Classical.propDecidable (H.Adj a b)
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · have no_path {z w : V} (hz : z ≠ t) (hw : w ≠ y)
        (hyz : H.Adj y z) (hzw : H.Adj z w) (htw : H.Adj t w) : False := by
      have hyz' : J.Adj y z := by
        rcases hyz with ⟨h, -, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact (hz h).elim
        · exact (hne h).elim
      have htw' : J.Adj t w := by
        rcases htw with ⟨h, -, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
        · exact h
        · exact (hne h.symm).elim
        · exact (hw h).elim
      rcases hzw with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact h ⟨hyz', htw'⟩
      · exact hyz'.ne h.symm
      · exact hz h
    have old {a b c d : V} (hab : H.Adj a b) (hbc : H.Adj b c)
        (hcd : H.Adj c d) (hda : H.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) :
        J.Adj a b := by
      rcases hab with ⟨h, -, -⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact (no_path hbd.symm hac.symm hda.symm hcd.symm hbc).elim
      · exact (no_path hac.symm hbd.symm hbc hcd hda.symm).elim
    rintro ⟨p⟩
    have a := p.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)
    have b := p.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2)
    have c := p.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3)
    have d := p.toHom.map_adj (by decide : (cycleGraph 4).Adj 3 0)
    have u := p.injective.ne (by decide : (0 : Fin 4) ≠ 2)
    have v := p.injective.ne (by decide : (1 : Fin 4) ≠ 3)
    exact v (sw_unique_common J hf u (old a b c d u v) (old b c d a v u.symm).symm
      (old d a b c v.symm u).symm (old c d a b u.symm v.symm))
  · have ht : t ∉ J.neighborFinset y := fun h => hn ((J.mem_neighborFinset _ _).mp h)
    have hsub : insert t (J.neighborFinset y) ⊆ H.neighborFinset y := by
      intro z hz
      apply (H.mem_neighborFinset _ _).mpr
      rcases mem_insert.mp hz with rfl | hz
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inl ⟨(J.mem_neighborFinset _ _).mp hz, fun h => J.irrefl h.1,
          fun h => hn h.1.symm⟩
    simpa only [card_insert_of_notMem ht, card_neighborFinset_eq_degree] using
      card_le_card hsub
  · intro w
    have lost {z : V} (hz : z ∈ J.neighborFinset w \ H.neighborFinset w) :
        J.Adj w z ∧ ((J.Adj y w ∧ J.Adj t z) ∨ (J.Adj t w ∧ J.Adj y z)) := by
      obtain ⟨h, h'⟩ := mem_sdiff.mp hz
      have hw := (J.mem_neighborFinset _ _).mp h
      refine ⟨hw, ?_⟩
      by_contra! hbad
      exact h' ((H.mem_neighborFinset _ _).mpr (.inl
        ⟨hw, fun h => hbad.1 h.1 h.2, fun h => hbad.2 h.1 h.2⟩))
    have hmatch : (J.neighborFinset w \ H.neighborFinset w).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro a ha b hb
      obtain ⟨h, ⟨p, q⟩ | ⟨p, q⟩⟩ := lost ha
      · obtain ⟨h', ⟨p', q'⟩ | ⟨p', q'⟩⟩ := lost hb
        · exact sw_unique_common J hf (show w ≠ t by rintro rfl; exact hn p) h q h' q'
        · exact (hdis w p p').elim
      · obtain ⟨h', ⟨p', q'⟩ | ⟨p', q'⟩⟩ := lost hb
        · exact (hdis w p' p).elim
        · exact sw_unique_common J hf (show w ≠ y by rintro rfl; exact hn p.symm) h q h' q'
    have hcard := card_sdiff_add_card_inter (J.neighborFinset w) (H.neighborFinset w)
    have hle : (J.neighborFinset w ∩ H.neighborFinset w).card ≤ (H.neighborFinset w).card :=
      card_le_card inter_subset_right
    rw [← J.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    omega
  · intro w hp hq
    rw [← J.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
    apply card_le_card
    intro z hz
    have h := (J.mem_neighborFinset _ _).mp hz
    exact (H.mem_neighborFinset _ _).mpr (.inl
      ⟨h, fun p => hp z h p.1 p.2, fun q => hq z h q.1 q.2⟩)

end Interval85

namespace Interval85

-- Credit: @desenyon for even_selection.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ec680b8668bded56413ca6a33474d7518c5a700d/reductions/Erdos85.erdos_85.R1.lean
private lemma even_selection {V : Type*} (G : SimpleGraph V)
    (T : Finset V) (matching : ∀ x ∈ T, ∀ a ∈ T, ∀ b ∈ T,
      G.Adj x a → G.Adj x b → a = b)
    (r : ℕ) (hsize : 2 * r ≤ T.card) :
    ∃ S ⊆ T, S.card = 2 * r ∧ ∀ x ∈ T, x ∉ S → ∀ y ∈ S, ¬ G.Adj x y := by
  classical
  induction r generalizing T with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨a, ha, b, hb, hab, hclosed⟩ :
        ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧
          ∀ x ∈ T, x ≠ a → x ≠ b → ¬ G.Adj x a ∧ ¬ G.Adj x b := by
      by_cases hedge : ∃ a ∈ T, ∃ b ∈ T, G.Adj a b
      · obtain ⟨a, ha, b, hb, e⟩ := hedge
        exact ⟨a, ha, b, hb, e.ne, fun x hx hxa hxb =>
          ⟨fun h => hxb (matching a ha x hx b hb h.symm e),
           fun h => hxa (matching b hb x hx a ha h.symm e.symm)⟩⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
        exact ⟨a, ha, b, hb, hab, fun x hx _ _ =>
          ⟨fun h => hedge ⟨x,hx,a,ha,h⟩, fun h => hedge ⟨x,hx,b,hb,h⟩⟩⟩
    let U := (T.erase a).erase b
    have hb' : b ∈ T.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
    have hcard : U.card + 2 = T.card := by
      dsimp [U]
      rw [card_erase_of_mem hb', card_erase_of_mem ha]
      omega
    have hUT : U ⊆ T := (erase_subset ..).trans (erase_subset ..)
    obtain ⟨S, hS, hc, hs⟩ := ih U
      (fun x hx a ha b hb => matching x (hUT hx) a (hUT ha) b (hUT hb)) (by omega)
    have haS : a ∉ S := by intro h; simpa [U] using hS h
    have hbS : b ∉ S := by intro h; simpa [U] using hS h
    refine ⟨insert a (insert b S), ?_, ?_, ?_⟩
    · exact insert_subset ha (insert_subset hb (hS.trans hUT))
    · simp [hab, haS, hbS, hc, Nat.mul_succ]
    · intro x hx hxout y hy
      simp only [mem_insert, not_or] at hxout
      obtain ⟨hxa, hxb, hxs⟩ := hxout
      have hxU : x ∈ U := by simp [U, hxa, hxb, hx]
      rcases mem_insert.mp hy with rfl | hy
      · exact (hclosed x hx hxa hxb).1
      rcases mem_insert.mp hy with rfl | hy
      · exact (hclosed x hx hxa hxb).2
      · exact hs x hxU hxs y hy

/-- Delete v, x and a union of matched pairs away from y. Keep a second
neighbor t of v. Only y can lose both v and a neighbor of v. -/
private lemma choose_cut {M n d : ℕ} (G : SimpleGraph (Fin M))
    (hf : ¬ cycleGraph 4 ⊑ G) (reg : G.IsRegularOfDegree (d + 1))
    (tri : ∀ v a, G.Adj v a → ∃ x, G.Adj v x ∧ G.Adj x a)
    (hlt : n < M) (hnear : M ≤ n + d) (he : Even (M - n)) :
    ∃ (v y t : Fin M) (D : Finset (Fin M)), D.card = M - n ∧ v ∈ D ∧
      (∀ a ∈ D, a = v ∨ G.Adj v a) ∧
      G.Adj v y ∧ G.Adj v t ∧ y ≠ t ∧ y ∉ D ∧ t ∉ D ∧ ¬ G.Adj y t ∧
      (∀ w, G.Adj v w → w ∉ D → w ≠ y → ∀ a ∈ D, G.Adj w a → a = v) := by
  let v : Fin M := ⟨0, by omega⟩
  let N := G.neighborFinset v
  have memN (z) : z ∈ N ↔ G.Adj v z := G.mem_neighborFinset _ _
  have sizeN : N.card = d + 1 := (G.card_neighborFinset_eq_degree v).trans (reg v)
  have link (w a b) (hw : w ∈ N) (ha : a ∈ N) (hb : b ∈ N)
      (hwa : G.Adj w a) (hwb : G.Adj w b) : a = b :=
    sw_unique_common G hf ((memN w).mp hw).ne ((memN a).mp ha) hwa ((memN b).mp hb) hwb
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < N.card by omega)
  obtain ⟨y, hvy, hyx⟩ := tri v x ((memN x).mp hx)
  have hy : y ∈ N := (memN y).mpr hvy
  let T := (N.erase x).erase y
  have hy' : y ∈ N.erase x := mem_erase.mpr ⟨hyx.ne, hy⟩
  have sizeT : T.card + 2 = N.card := by
    unfold T
    rw [card_erase_of_mem hy', card_erase_of_mem hx]
    omega
  have sub : T ⊆ N := (erase_subset ..).trans (erase_subset ..)
  obtain ⟨k, hk⟩ := he
  obtain ⟨S, hST, hsize, hcut⟩ := even_selection G T
    (fun w hw a ha b hb => link w a b (sub hw) (sub ha) (sub hb)) (k - 1) (by omega)
  have hxS : x ∉ S := fun h => ne_of_mem_erase (mem_of_mem_erase (hST h)) rfl
  have hyS : y ∉ S := fun h => ne_of_mem_erase (hST h) rfl
  have hvN : v ∉ N := fun h => G.irrefl ((memN _).mp h)
  have hvS : v ∉ S := fun h => hvN (sub (hST h))
  have hvx := (memN x).mp hx
  have hroom : 0 < (T \ S).card := by rw [card_sdiff_of_subset hST]; omega
  obtain ⟨t, ht⟩ := card_pos.mp hroom
  obtain ⟨htT, htS⟩ := mem_sdiff.mp ht
  have hty := ne_of_mem_erase htT
  have htx := ne_of_mem_erase (mem_of_mem_erase htT)
  have hvt := (memN t).mp (sub htT)
  refine ⟨v, y, t, insert v (insert x S), ?_, mem_insert_self .., ?_,
    hvy, hvt, hty.symm, ?_, ?_, ?_, ?_⟩
  · simp [hvx.ne, hvS, hxS, hsize]
    omega
  · intro a ha
    rcases mem_insert.mp ha with h | h
    · exact .inl h
    rcases mem_insert.mp h with rfl | h
    · exact .inr hvx
    exact .inr ((memN a).mp (sub (hST h)))
  · simp [hvy.ne.symm, hyx.ne, hyS]
  · simp [hvt.ne.symm, htx, htS]
  · exact fun h => htx (link y t x hy (sub htT) hx h hyx)
  · intro w hvw hw hwy a ha hwa
    have hwN := (memN w).mpr hvw
    have hwx : w ≠ x := fun e => hw (mem_insert_of_mem (mem_insert.mpr (.inl e)))
    have hwS : w ∉ S := fun h => hw (mem_insert_of_mem (mem_insert_of_mem h))
    have hwT : w ∈ T := mem_erase.mpr ⟨hwy, mem_erase.mpr ⟨hwx, hwN⟩⟩
    rcases mem_insert.mp ha with h | h
    · exact h
    rcases mem_insert.mp h with rfl | h
    · exact (hwy (link _ w y hx hwN hy hwa.symm hyx.symm)).elim
    exact (hcut w hwT hwS a h hwa).elim
end Interval85

open Interval85

theorem OMA.solution : OMA.R_Erdos85_erdos_85_R1_H2_R2.H1 := by
  intro n d M hn hlt hnear hM
  by_contra! hmiss
  obtain ⟨G, hf, hg⟩ := OMA.R_Erdos85_erdos_85_R1.lt_threshold_iff.mp hM
  obtain ⟨he, reg, tri⟩ := OMA.R_Erdos85_erdos_85_R1.obstruction hn hlt (by omega) hmiss G hf hg
  obtain ⟨v, y, t, D, hc, hv, hD, hvy, hvt, hyt, hy, ht, hnon, hcut⟩ :=
    choose_cut G hf reg tri hlt hnear he
  let R := univ \ D
  let U := (↑R : Set (Fin M))
  have cardU : Fintype.card U = n := by
    change Fintype.card (↥R) = n
    rw [Fintype.card_coe, show R = univ \ D from rfl, card_sdiff_of_subset (subset_univ D),
      card_univ, Fintype.card_fin, hc]
    omega
  have kept (w : U) : w.val ∉ D := (mem_sdiff.mp w.property).2
  have notV (w : U) : w.val ≠ v := fun h => kept w (h.symm ▸ hv)
  let Y : U := ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩
  let T : U := ⟨t, mem_sdiff.mpr ⟨mem_univ _, ht⟩⟩
  let J := G.induce U
  have hfree : ¬ cycleGraph 4 ⊑ J := by
    let emb : J ↪g G := SimpleGraph.Embedding.comap (.subtype (· ∈ U)) G
    exact fun h => hf (h.trans ⟨emb.toCopy⟩)
  have dis (z : U) (e : J.Adj Y z) (f : J.Adj T z) : False :=
    notV z (sw_unique_common G hf hyt e f hvy.symm hvt.symm)
  obtain ⟨H, Hfree, Hgain, Hloss, Hsame⟩ :=
    edge_switch J hfree Y T (fun h => hyt (congrArg Subtype.val h)) hnon dis
  -- In the induced graph the only possible two-edge loss occurs at y.
  have balance (w : U) :
      J.degree w + (G.neighborFinset w.val ∩ D).card = d + 1 :=
    (dropped G D w).trans (reg w.val)
  have atMostOne (w : U) :
      ((G.neighborFinset w.val ∩ D).erase v).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨hav, ha'⟩ := mem_erase.mp ha
    obtain ⟨hbv, hb'⟩ := mem_erase.mp hb
    obtain ⟨hwa, haD⟩ := mem_inter.mp ha'
    obtain ⟨hwb, hbD⟩ := mem_inter.mp hb'
    exact sw_unique_common G hf (notV w)
      ((G.mem_neighborFinset _ _).mp hwa) ((hD a haD).resolve_left hav)
      ((G.mem_neighborFinset _ _).mp hwb) ((hD b hbD).resolve_left hbv)
  have base (w : U) (hw : w ≠ Y) : d ≤ J.degree w := by
    have le : (G.neighborFinset w.val ∩ D).card ≤ 1 := by
      by_cases hwv : G.Adj v w.val
      · have only (a) (ha : a ∈ G.neighborFinset w.val ∩ D) : a = v :=
          hcut w.val hwv (kept w) (fun e => hw (Subtype.ext e)) a
            (mem_inter.mp ha).2 ((G.mem_neighborFinset _ _).mp (mem_inter.mp ha).1)
        exact card_le_one.mpr (fun a ha b hb => (only a ha).trans (only b hb).symm)
      · have hv' : v ∉ G.neighborFinset w.val ∩ D := fun h =>
          hwv ((G.mem_neighborFinset _ _).mp (mem_inter.mp h).1).symm
        simpa only [erase_eq_of_notMem hv'] using atMostOne w
    have := balance w
    omega
  -- A vertex on an edge removed by the switch had lost nothing in the cut.
  have full (w z : U) (p q : Fin M) (hvp : G.Adj v p) (hvq : G.Adj v q)
      (hp : p ∉ D) (hpq : ¬ G.Adj p q)
      (hwz : J.Adj w z) (hpw : G.Adj p w.val) (hqz : G.Adj q z.val) :
      d + 1 ≤ J.degree w := by
    have hwq : w.val ≠ q := fun h => hpq (h ▸ hpw)
    have hwv : ¬ G.Adj w.val v := fun h =>
      notV z (sw_unique_common G hf hwq hwz hqz h hvq.symm)
    have empty : G.neighborFinset w.val ∩ D = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha', haD⟩ := mem_inter.mp ha
      have hwa := (G.mem_neighborFinset _ _).mp ha'
      rcases hD a haD with rfl | hva
      · exact hwv hwa
      · have e := sw_unique_common G hf (notV w) hwa hva hpw.symm hvp
        exact hp (e ▸ haD)
    have h := balance w
    rw [empty, card_empty, Nat.add_zero] at h
    exact h.ge
  apply hmiss.not_gt
  apply OMA.R_Erdos85_erdos_85_R1.lt_threshold_iff.mpr
  refine realize cardU hn H Hfree ?_
  intro w
  by_cases hw : w = Y
  · subst w
    have hv' : v ∈ G.neighborFinset Y.val ∩ D :=
      mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvy.symm, hv⟩
    have h := atMostOne Y
    rw [card_erase_of_mem hv'] at h
    apply le_trans _ Hgain
    change d ≤ J.degree Y + 1
    have := balance Y
    omega
  by_cases h : d + 1 ≤ J.degree w
  · exact Nat.le_of_succ_le_succ (h.trans (Hloss w))
  exact (base w hw).trans (Hsame w
    (fun z hz e f => h (full w z y t hvy hvt hy hnon hz e f))
    (fun z hz e f => h (full w z t y hvt hvy ht (fun h' => hnon h'.symm) hz e f)))
