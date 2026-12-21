import OMAReductions.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1

-- Proof of step wp-1-factorization-conjecture.R1.H2.R1.H2.R1.H1
--
-- Proves 1-factorability (proper k-edge-coloring) for BOTH classical families in H1:
--   1. Prism / involution double-covers (via Vizing's theorem on the (k - 1)-regular half G[A]),
--   2. Connected Abelian Cayley graphs of even order (Stern-Lenz 1980 / Stong 1985),
--      strictly generalizing all connected circulant graphs on ZMod (2 * n).
--
-- Architecture:
--   Section 1: Symmetric pair-coloring primitives and disjoint-union coloring combinator.
--   Section 2: Self-contained Misra-Gries (1992) proof of Vizing's theorem (Delta + 1 colors).
--   Section 3: Prism double-cover theorem (k colors for k-regular prism double-covers).
--   Section 4: Index-2 character existence for even-order finite Abelian groups, even-order
--              generator parity decomposition, and the full Stong / Stern-Lenz theorem.

namespace OMA.H1_wp_1_factorization

open SimpleGraph

/-! ### Section 1: Pair-coloring primitives -/

private def Symm {V Col : Type*} (c : V → V → Col) : Prop :=
  ∀ u v, c u v = c v u

private def Proper {V Col : Type*} (G : SimpleGraph V) (c : V → V → Col) : Prop :=
  ∀ v u1 u2, G.Adj v u1 → G.Adj v u2 → c v u1 = c v u2 → u1 = u2

private def Free {V Col : Type*} (G : SimpleGraph V) (c : V → V → Col) (v : V) (γ : Col) : Prop :=
  ∀ w, G.Adj v w → c v w ≠ γ

private lemma pair_of_coloring {V Col : Type*} [Inhabited Col]
    (G : SimpleGraph V) [DecidableRel G.Adj] (C : G.lineGraph.Coloring Col) :
    ∃ c : V → V → Col, Symm c ∧ Proper G c := by
  refine ⟨fun u v => if h : G.Adj u v then C ⟨s(u, v), h⟩ else default, ?_, ?_⟩
  · intro u v
    by_cases h : G.Adj u v
    · have h' : G.Adj v u := h.symm
      simp only [dif_pos h, dif_pos h']
      congr 1
      exact Subtype.ext (Sym2.eq_swap)
    · have h' : ¬ G.Adj v u := fun hs => h hs.symm
      simp only [dif_neg h, dif_neg h']
  · intro v u1 u2 h1 h2 heq
    simp only [dif_pos h1, dif_pos h2] at heq
    by_contra hne
    have hadj : G.lineGraph.Adj ⟨s(v, u1), h1⟩ ⟨s(v, u2), h2⟩ := by
      rw [SimpleGraph.lineGraph_adj_iff_exists]
      refine ⟨?_, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
      intro he
      have hval := congrArg Subtype.val he
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hval
      rcases hval with ⟨-, h⟩ | ⟨h', h⟩
      · exact hne h
      · exact hne (h.trans h')
    exact C.valid hadj heq

private lemma exists_free_of_degree_lt {V Col : Type*} [Fintype V] [Fintype Col] [DecidableEq Col]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → V → Col) (v : V)
    (hlt : G.degree v < Fintype.card Col) :
    ∃ γ : Col, Free G c v γ := by
  let used : Finset Col := (G.neighborFinset v).image (c v)
  have hcard : used.card < (Finset.univ : Finset Col).card := by
    calc used.card ≤ (G.neighborFinset v).card := Finset.card_image_le
      _ = G.degree v := SimpleGraph.card_neighborFinset_eq_degree G v
      _ < Fintype.card Col := hlt
      _ = (Finset.univ : Finset Col).card := (Finset.card_univ).symm
  have hne : (Finset.univ \ used).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact absurd (Finset.card_le_card hsub) (not_le.mpr hcard)
  obtain ⟨γ, hγ⟩ := hne
  refine ⟨γ, fun w hvw heq => ?_⟩
  have hmem : γ ∈ used := by
    rw [← heq]
    exact Finset.mem_image_of_mem (c v) ((G.mem_neighborFinset v w).mpr hvw)
  exact (Finset.mem_sdiff.mp hγ).2 hmem

private lemma union_proper {V Col1 Col2 : Type*}
    (G H1 H2 : SimpleGraph V) [DecidableRel H1.Adj]
    (hcov : ∀ u v, G.Adj u v → H1.Adj u v ∨ H2.Adj u v)
    (_hdisj : ∀ u v, ¬ (H1.Adj u v ∧ H2.Adj u v))
    (c1 : V → V → Col1) (hs1 : Symm c1) (hp1 : Proper H1 c1)
    (c2 : V → V → Col2) (hs2 : Symm c2) (hp2 : Proper H2 c2) :
    ∃ c : V → V → Col1 ⊕ Col2, Symm c ∧ Proper G c := by
  let c : V → V → Col1 ⊕ Col2 := fun u v =>
    if H1.Adj u v then Sum.inl (c1 u v) else Sum.inr (c2 u v)
  refine ⟨c, ?_, ?_⟩
  · intro u v
    by_cases h : H1.Adj u v
    · have h' : H1.Adj v u := h.symm
      simp only [c, if_pos h, if_pos h', hs1 u v]
    · have h' : ¬ H1.Adj v u := fun hs => h hs.symm
      simp only [c, if_neg h, if_neg h', hs2 u v]
  · intro v u1 u2 h1 h2 heq
    by_cases ha1 : H1.Adj v u1 <;> by_cases ha2 : H1.Adj v u2
    · simp only [c, if_pos ha1, if_pos ha2, Sum.inl.injEq] at heq
      exact hp1 v u1 u2 ha1 ha2 heq
    · simp only [c, if_pos ha1, if_neg ha2, reduceCtorEq] at heq
    · simp only [c, if_neg ha1, if_pos ha2, reduceCtorEq] at heq
    · simp only [c, if_neg ha1, if_neg ha2, Sum.inr.injEq] at heq
      have hb1 : H2.Adj v u1 := (hcov v u1 h1).resolve_left ha1
      have hb2 : H2.Adj v u2 := (hcov v u2 h2).resolve_left ha2
      exact hp2 v u1 u2 hb1 hb2 heq

/-! ### Section 2: Vizing's theorem via Misra-Gries (1992) -/

private lemma exists_edge_leaving_finset {V : Type*} (K : SimpleGraph V) (T : Finset V)
    {u w : V} (p : K.Walk u w) (hu : u ∈ T) (hw : w ∉ T) :
    ∃ a ∈ T, ∃ b, b ∉ T ∧ K.Adj a b := by
  induction p with
  | nil => exact (hw hu).elim
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ T
    · exact ih hy hw
    · exact ⟨x, hu, y, hy, hxy⟩

private lemma component_degree_sum_lb {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj] (u0 : V) :
    let C : Finset V := Finset.univ.filter (fun v => K.Reachable u0 v)
    2 * (C.card - 1) ≤ ∑ v ∈ C, K.degree v := by
  classical
  intro C
  have hgrow : ∀ (m : ℕ) (T : Finset V), T ⊆ C → u0 ∈ T →
      2 * (T.card - 1) ≤ ∑ v ∈ T, (K.neighborFinset v ∩ T).card →
      C.card - T.card ≤ m →
      2 * (C.card - 1) ≤ ∑ v ∈ C, (K.neighborFinset v ∩ C).card := by
    intro m
    induction m with
    | zero =>
      intro T hTC _ hlb hm
      have hcard_eq : T.card = C.card := by
        have := Finset.card_le_card hTC
        omega
      have hEq : T = C := Finset.eq_of_subset_of_card_le hTC (by omega)
      subst hEq
      exact hlb
    | succ m ih =>
      intro T hTC hu0T hlb hm
      by_cases hEq : T = C
      · subst hEq; exact hlb
      · have hne : (C \ T).Nonempty := by
          rw [Finset.sdiff_nonempty]
          intro hCT
          exact hEq (Finset.Subset.antisymm hTC hCT)
        obtain ⟨w, hw⟩ := hne
        have hwC : w ∈ C := (Finset.mem_sdiff.mp hw).1
        have hwT : w ∉ T := (Finset.mem_sdiff.mp hw).2
        have hreach : K.Reachable u0 w := (Finset.mem_filter.mp hwC).2
        obtain ⟨p⟩ := hreach
        obtain ⟨a, haT, b, hbT, hab⟩ := exists_edge_leaving_finset K T p hu0T hwT
        have haC : a ∈ C := hTC haT
        have hbC : b ∈ C := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ b, (Finset.mem_filter.mp haC).2.trans hab.reachable⟩
        let T' : Finset V := insert b T
        have hT'C : T' ⊆ C := Finset.insert_subset_iff.mpr ⟨hbC, hTC⟩
        have hu0T' : u0 ∈ T' := Finset.mem_insert_of_mem hu0T
        have hT'_card : T'.card = T.card + 1 := Finset.card_insert_of_notMem hbT
        have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨u0, hu0T⟩
        have hfb : 1 ≤ (K.neighborFinset b ∩ T').card := by
          refine Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ?_⟩
          exact ⟨(K.mem_neighborFinset b a).mpr hab.symm, Finset.mem_insert_of_mem haT⟩
        have hfa : (K.neighborFinset a ∩ T).card + 1 ≤ (K.neighborFinset a ∩ T').card := by
          have hsub : insert b (K.neighborFinset a ∩ T) ⊆ K.neighborFinset a ∩ T' := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact Finset.mem_inter.mpr ⟨(K.mem_neighborFinset a x).mpr hab, Finset.mem_insert_self x T⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx').1,
                Finset.mem_insert_of_mem (Finset.mem_inter.mp hx').2⟩
          have hbnot : b ∉ K.neighborFinset a ∩ T := fun h => hbT (Finset.mem_inter.mp h).2
          have hle := Finset.card_le_card hsub
          rwa [Finset.card_insert_of_notMem hbnot] at hle
        have hmono : ∀ v ∈ T, (K.neighborFinset v ∩ T).card ≤ (K.neighborFinset v ∩ T').card := by
          intro v _
          exact Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_insert b T))
        have hsum_T : (∑ v ∈ T, (K.neighborFinset v ∩ T).card) + 1 ≤
            ∑ v ∈ T, (K.neighborFinset v ∩ T').card := by
          have h1 := Finset.sum_erase_add T (fun v => (K.neighborFinset v ∩ T).card) haT
          have h2 := Finset.sum_erase_add T (fun v => (K.neighborFinset v ∩ T').card) haT
          have h3 : ∑ v ∈ T.erase a, (K.neighborFinset v ∩ T).card ≤
              ∑ v ∈ T.erase a, (K.neighborFinset v ∩ T').card :=
            Finset.sum_le_sum (fun v hv => hmono v (Finset.mem_of_mem_erase hv))
          omega
        have hsum_T' : (∑ v ∈ T, (K.neighborFinset v ∩ T).card) + 2 ≤
            ∑ v ∈ T', (K.neighborFinset v ∩ T').card := by
          rw [Finset.sum_insert hbT]
          omega
        have hlb' : 2 * (T'.card - 1) ≤ ∑ v ∈ T', (K.neighborFinset v ∩ T').card := by omega
        exact ih T' hT'C hu0T' hlb' (by omega)
  have hu0C : u0 ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u0, SimpleGraph.Reachable.refl u0⟩
  have h1 := hgrow C.card {u0} (Finset.singleton_subset_iff.mpr hu0C) (Finset.mem_singleton_self u0)
    (by simp) (by omega)
  have h2 : ∑ v ∈ C, (K.neighborFinset v ∩ C).card ≤ ∑ v ∈ C, K.degree v := by
    refine Finset.sum_le_sum (fun v _ => ?_)
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card Finset.inter_subset_left
  exact h1.trans h2

private lemma three_endpoints_impossible {V : Type*} [Fintype V] [DecidableEq V]
    (K : SimpleGraph V) [DecidableRel K.Adj]
    (hdeg2 : ∀ v, K.degree v ≤ 2)
    {u1 u2 u3 : V} (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (hd1 : K.degree u1 ≤ 1) (hd2 : K.degree u2 ≤ 1) (hd3 : K.degree u3 ≤ 1)
    (hr12 : K.Reachable u1 u2) (hr13 : K.Reachable u1 u3) : False := by
  classical
  let C : Finset V := Finset.univ.filter (fun v => K.Reachable u1 v)
  have hlb : 2 * (C.card - 1) ≤ ∑ v ∈ C, K.degree v := component_degree_sum_lb K u1
  let U : Finset V := {u1, u2, u3}
  have hUC : U ⊆ C := by
    intro v hv
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ v, ?_⟩
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl v
    · exact hr12
    · exact hr13
  have hU_card : U.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  have hC_ge : 3 ≤ C.card := hU_card ▸ Finset.card_le_card hUC
  have hsum_split : ∑ v ∈ C, K.degree v =
      (∑ v ∈ U, K.degree v) + (∑ v ∈ C \ U, K.degree v) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hUC]
  have hsum_U : ∑ v ∈ U, K.degree v ≤ 3 := by
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
    omega
  have hsum_rest : ∑ v ∈ C \ U, K.degree v ≤ 2 * (C.card - 3) := by
    calc ∑ v ∈ C \ U, K.degree v
        ≤ ∑ _v ∈ C \ U, 2 := Finset.sum_le_sum (fun v _ => hdeg2 v)
      _ = (C \ U).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = (C.card - U.card) * 2 := by rw [Finset.card_sdiff_of_subset hUC]
      _ = 2 * (C.card - 3) := by rw [hU_card]; ring
  omega

private lemma kempe_swap_props {V Col : Type*} [Fintype V] [DecidableEq V] [DecidableEq Col]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (c : V → V → Col) (hs : Symm c) (hp : Proper H c)
    (x : V) (α β : Col) :
    let K : SimpleGraph V :=
      { Adj := fun u v => H.Adj u v ∧ (c u v = α ∨ c u v = β)
        symm := ⟨fun u v h => ⟨h.1.symm, by rw [hs v u]; exact h.2⟩⟩
        loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩ }
    let c' : V → V → Col := fun u v =>
      if K.Reachable x u ∧ K.Reachable x v then Equiv.swap α β (c u v) else c u v
    Symm c' ∧
    Proper H c' ∧
    (∀ u v, H.Adj u v → K.Reachable x u → c' u v = Equiv.swap α β (c u v)) ∧
    (∀ u v, H.Adj u v → ¬ K.Reachable x u → c' u v = c u v) ∧
    (∀ v γ, K.Reachable x v → (Free H c' v γ ↔ Free H c v (Equiv.swap α β γ))) ∧
    (∀ v γ, ¬ K.Reachable x v → (Free H c' v γ ↔ Free H c v γ)) ∧
    (∀ [DecidableRel K.Adj], (∀ v, K.degree v ≤ 2) ∧
      (∀ v, Free H c v α → K.degree v ≤ 1) ∧
      (∀ v, Free H c v β → K.degree v ≤ 1)) := by
  classical
  intro K c'
  have hsymm' : Symm c' := by
    intro u v
    by_cases h : K.Reachable x u ∧ K.Reachable x v
    · have h' : K.Reachable x v ∧ K.Reachable x u := ⟨h.2, h.1⟩
      simp only [c', if_pos h, if_pos h', hs u v]
    · have h' : ¬ (K.Reachable x v ∧ K.Reachable x u) := fun ⟨hv, hu⟩ => h ⟨hu, hv⟩
      simp only [c', if_neg h, if_neg h', hs u v]
  have hin : ∀ u v, H.Adj u v → K.Reachable x u → c' u v = Equiv.swap α β (c u v) := by
    intro u v huv hru
    by_cases hrv : K.Reachable x v
    · have h : K.Reachable x u ∧ K.Reachable x v := ⟨hru, hrv⟩
      simp only [c', if_pos h]
    · have h : ¬ (K.Reachable x u ∧ K.Reachable x v) := fun hr => hrv hr.2
      simp only [c', if_neg h]
      have hna : c u v ≠ α := fun ha => hrv (hru.trans (SimpleGraph.Adj.reachable ⟨huv, Or.inl ha⟩))
      have hnb : c u v ≠ β := fun hb => hrv (hru.trans (SimpleGraph.Adj.reachable ⟨huv, Or.inr hb⟩))
      exact (Equiv.swap_apply_of_ne_of_ne hna hnb).symm
  have hout : ∀ u v, H.Adj u v → ¬ K.Reachable x u → c' u v = c u v := by
    intro u v _ hnru
    have h : ¬ (K.Reachable x u ∧ K.Reachable x v) := fun hr => hnru hr.1
    simp only [c', if_neg h]
  have hprop' : Proper H c' := by
    intro v u1 u2 h1 h2 heq
    by_cases hrv : K.Reachable x v
    · rw [hin v u1 h1 hrv, hin v u2 h2 hrv] at heq
      exact hp v u1 u2 h1 h2 ((Equiv.swap α β).injective heq)
    · rw [hout v u1 h1 hrv, hout v u2 h2 hrv] at heq
      exact hp v u1 u2 h1 h2 heq
  have hfree_in : ∀ v γ, K.Reachable x v → (Free H c' v γ ↔ Free H c v (Equiv.swap α β γ)) := by
    intro v γ hrv
    constructor <;> intro hf w hvw heq
    · apply hf w hvw
      rw [hin v w hvw hrv, heq, Equiv.swap_apply_self]
    · apply hf w hvw
      rw [hin v w hvw hrv] at heq
      rw [← heq, Equiv.swap_apply_self]
  have hfree_out : ∀ v γ, ¬ K.Reachable x v → (Free H c' v γ ↔ Free H c v γ) := by
    intro v γ hnrv
    constructor <;> intro hf w hvw heq
    · apply hf w hvw; rwa [hout v w hvw hnrv]
    · apply hf w hvw; rwa [hout v w hvw hnrv] at heq
  refine ⟨hsymm', hprop', hin, hout, hfree_in, hfree_out, ?_⟩
  intro _
  have hdeg_le : ∀ v (S : Finset Col), (∀ w, K.Adj v w → c v w ∈ S) → K.degree v ≤ S.card := by
    intro v S hS
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : (K.neighborFinset v).image (c v) ⊆ S := by
      intro col hcol
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hcol
      exact hS w ((K.mem_neighborFinset v w).mp hw)
    have hinj : Set.InjOn (c v) (K.neighborFinset v : Set V) := by
      intro w1 hw1 w2 hw2 heq
      have h1 : H.Adj v w1 := ((K.mem_neighborFinset v w1).mp hw1).1
      have h2 : H.Adj v w2 := ((K.mem_neighborFinset v w2).mp hw2).1
      exact hp v w1 w2 h1 h2 heq
    calc (K.neighborFinset v).card
        = ((K.neighborFinset v).image (c v)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ S.card := Finset.card_le_card hsub
  refine ⟨?_, ?_, ?_⟩
  · intro v
    calc K.degree v ≤ ({α, β} : Finset Col).card := by
          refine hdeg_le v {α, β} (fun w ⟨_, hc⟩ => ?_)
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hc
      _ ≤ 2 := Finset.card_le_two
  · intro v hfa
    calc K.degree v ≤ ({β} : Finset Col).card := by
          refine hdeg_le v {β} (fun w ⟨hvw, hc⟩ => ?_)
          rw [Finset.mem_singleton]
          exact hc.resolve_left (hfa w hvw)
      _ = 1 := Finset.card_singleton β
  · intro v hfb
    calc K.degree v ≤ ({α} : Finset Col).card := by
          refine hdeg_le v {α} (fun w ⟨hvw, hc⟩ => ?_)
          rw [Finset.mem_singleton]
          exact hc.resolve_right (hfb w hvw)
      _ = 1 := Finset.card_singleton α

private def IsFan {V Col : Type*} (H : SimpleGraph V) (c : V → V → Col)
    (x y : V) (F : List V) : Prop :=
  ∃ hne : F ≠ [],
    F.Nodup ∧
    F.head hne = y ∧
    (∀ i (hi : i < F.length), 0 < i → H.Adj x F[i]) ∧
    (∀ i (hi : i + 1 < F.length), Free H c F[i] (c x F[i + 1]))

private lemma isFan_not_mem_center {V Col : Type*} {H : SimpleGraph V} {c : V → V → Col}
    {x y : V} {F : List V} (hxy : x ≠ y) (hF : IsFan H c x y F) : x ∉ F := by
  obtain ⟨hne, _, hhead, hadj, _⟩ := hF
  intro hxF
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hxF
  by_cases hi0 : i = 0
  · subst hi0
    have h0 : F[0] = F.head hne := (List.head_eq_getElem_zero hne).symm
    rw [h0, hhead] at hix
    exact hxy hix.symm
  · have h1 := hadj i hi (Nat.pos_of_ne_zero hi0)
    rw [hix] at h1
    exact H.loopless.irrefl x h1

private lemma shift_fan {V Col : Type*} [DecidableEq V]
    (H : SimpleGraph V) (x y : V) (hxy : x ≠ y) (hnadj : ¬ H.Adj x y) :
    ∀ (m : ℕ) (F : List V) (hne : F ≠ []) (c : V → V → Col) (β : Col),
      F.length = m + 1 →
      Symm c → Proper H c → IsFan H c x y F →
      Free H c x β → Free H c (F.getLast hne) β →
      ∃ c' : V → V → Col, Symm c' ∧ Proper (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}) c' := by
  classical
  intro m
  induction m with
  | zero =>
    intro F hne c β hlen hs hp hF hfx hflast
    obtain ⟨_, _, hhead, _, _⟩ := hF
    have hylast : F.getLast hne = y := by
      have h1 : F.getLast hne = F[0]'(by omega) := by
        rw [List.getLast_eq_getElem]
        congr 1; omega
      rw [h1, ← List.head_eq_getElem_zero hne, hhead]
    rw [hylast] at hflast
    let c' : V → V → Col := fun u v => if s(u, v) = s(x, y) then β else c u v
    refine ⟨c', ?_, ?_⟩
    · intro u v
      simp only [c', Sym2.eq_swap, hs u v]
    · intro v u1 u2 h1 h2 heq
      have hsub : ∀ a b, (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}).Adj a b ↔
          H.Adj a b ∨ s(a, b) = s(x, y) := by
        intro a b
        simp only [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
        constructor
        · rintro (h | ⟨h, _⟩); exact Or.inl h; exact Or.inr h
        · rintro (h | h); exact Or.inl h
          refine Or.inr ⟨h, fun hab => hxy ?_⟩
          subst hab
          have hmem : x ∈ s(a, a) := by rw [h]; exact Sym2.mem_mk_left x y
          have hmem2 : y ∈ s(a, a) := by rw [h]; exact Sym2.mem_mk_right x y
          simp only [Sym2.mem_iff] at hmem hmem2
          rcases hmem with rfl | rfl <;> rcases hmem2 with rfl | rfl <;> rfl
      rw [hsub] at h1 h2
      by_cases hs1 : s(v, u1) = s(x, y) <;> by_cases hs2 : s(v, u2) = s(x, y)
      · have hEq : s(v, u1) = s(v, u2) := hs1.trans hs2.symm
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
        rcases hEq with ⟨-, h⟩ | ⟨h1', h2'⟩
        · exact h
        · exact h2'.trans h1'
      · exfalso
        have hH2 : H.Adj v u2 := h2.resolve_right hs2
        simp only [c', if_pos hs1, if_neg hs2] at heq
        have hvxy : v = x ∨ v = y := by
          have : v ∈ s(x, y) := hs1 ▸ Sym2.mem_mk_left v u1
          exact Sym2.mem_iff.mp this
        rcases hvxy with rfl | rfl
        · exact hfx u2 hH2 heq.symm
        · exact hflast u2 hH2 heq.symm
      · exfalso
        have hH1 : H.Adj v u1 := h1.resolve_right hs1
        simp only [c', if_neg hs1, if_pos hs2] at heq
        have hvxy : v = x ∨ v = y := by
          have : v ∈ s(x, y) := hs2 ▸ Sym2.mem_mk_left v u2
          exact Sym2.mem_iff.mp this
        rcases hvxy with rfl | rfl
        · exact hfx u1 hH1 heq
        · exact hflast u1 hH1 heq
      · simp only [c', if_neg hs1, if_neg hs2] at heq
        exact hp v u1 u2 (h1.resolve_right hs1) (h2.resolve_right hs2) heq
  | succ m ih =>
    intro F hne c β hlen hs hp hF hfx hflast
    obtain ⟨_, hnodup, hhead, hadj, hfan⟩ := hF
    have hxnotF : x ∉ F := isFan_not_mem_center hxy ⟨hne, hnodup, hhead, hadj, hfan⟩
    let yw : V := F.getLast hne
    have hyw_eq : yw = F[m + 1]'(by omega) := by
      simp only [yw, List.getLast_eq_getElem]
      congr 1; omega
    have hxyw : H.Adj x yw := by
      rw [hyw_eq]
      exact hadj (m + 1) (by omega) (by omega)
    let γ : Col := c x yw
    have hγβ : γ ≠ β := hfx yw hxyw
    let c1 : V → V → Col := fun u v => if s(u, v) = s(x, yw) then β else c u v
    have hs1 : Symm c1 := by
      intro u v
      simp only [c1, Sym2.eq_swap, hs u v]
    have hp1 : Proper H c1 := by
      intro v u1 u2 h1 h2 heq
      by_cases hs1' : s(v, u1) = s(x, yw) <;> by_cases hs2' : s(v, u2) = s(x, yw)
      · have hEq : s(v, u1) = s(v, u2) := hs1'.trans hs2'.symm
        simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hEq
        rcases hEq with ⟨-, h⟩ | ⟨h1', h2'⟩
        · exact h
        · exact h2'.trans h1'
      · exfalso
        simp only [c1, if_pos hs1', if_neg hs2'] at heq
        have hvxy : v = x ∨ v = yw := Sym2.mem_iff.mp (hs1' ▸ Sym2.mem_mk_left v u1)
        rcases hvxy with rfl | rfl
        · exact hfx u2 h2 heq.symm
        · exact hflast u2 h2 heq.symm
      · exfalso
        simp only [c1, if_neg hs1', if_pos hs2'] at heq
        have hvxy : v = x ∨ v = yw := Sym2.mem_iff.mp (hs2' ▸ Sym2.mem_mk_left v u2)
        rcases hvxy with rfl | rfl
        · exact hfx u1 h1 heq
        · exact hflast u1 h1 heq
      · simp only [c1, if_neg hs1', if_neg hs2'] at heq
        exact hp v u1 u2 h1 h2 heq
    have hfx1 : Free H c1 x γ := by
      intro u hxu
      by_cases huyw : u = yw
      · subst huyw
        simp only [c1, if_pos rfl]
        exact hγβ.symm
      · have hsne : s(x, u) ≠ s(x, yw) := by
          intro h
          simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
          rcases h with ⟨-, h⟩ | ⟨h1, -⟩
          · exact huyw h
          · exact hxyw.ne h1
        simp only [c1, if_neg hsne]
        intro heq
        exact huyw (hp x u yw hxu hxyw heq)
    let F' : List V := F.take (m + 1)
    have hF'_len : F'.length = m + 1 := by simp [F', hlen]
    have hF'_ne : F' ≠ [] := by intro h; rw [h] at hF'_len; simp at hF'_len
    have hF'_get : ∀ i (hi : i < m + 1), F'[i]'(by omega) = F[i]'(by omega) := by
      intro i hi
      exact List.getElem_take
    have hne_yw : ∀ i (hi : i < m + 1), F[i]'(by omega) ≠ yw := by
      intro i hi heq
      rw [hyw_eq] at heq
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
    have hne_x : ∀ i (hi : i < m + 1), F[i]'(by omega) ≠ x := by
      intro i hi heq
      exact hxnotF (heq ▸ List.getElem_mem (by omega))
    have hc1_on_F' : ∀ i (hi : i < m + 1) (u : V), c1 (F[i]'(by omega)) u = c (F[i]'(by omega)) u := by
      intro i hi u
      have hsne : s(F[i]'(by omega), u) ≠ s(x, yw) := by
        intro h
        have hmem : F[i]'(by omega) ∈ s(x, yw) := h ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hmem with h1 | h2
        · exact hne_x i hi h1
        · exact hne_yw i hi h2
      simp only [c1, if_neg hsne]
    have hc1_x_F' : ∀ i (hi : i < m + 1), c1 x (F[i]'(by omega)) = c x (F[i]'(by omega)) := by
      intro i hi
      rw [hs1, hc1_on_F' i hi x, hs]
    have hflast1 : Free H c1 (F'.getLast hF'_ne) γ := by
      have hlast_eq : F'.getLast hF'_ne = F[m]'(by omega) := by
        rw [List.getLast_eq_getElem]
        have := hF'_get m (by omega)
        convert this using 2; omega
      rw [hlast_eq]
      intro u hu
      rw [hc1_on_F' m (by omega) u]
      have h := hfan m (by omega)
      rw [← hyw_eq] at h
      exact h u hu
    have hFan' : IsFan H c1 x y F' := by
      refine ⟨hF'_ne, hnodup.take, ?_, ?_, ?_⟩
      · rw [List.head_eq_getElem_zero, hF'_get 0 (by omega), ← List.head_eq_getElem_zero hne, hhead]
      · intro i hi hpos
        rw [hF'_get i (by omega)]
        exact hadj i (by omega) hpos
      · intro i hi
        have hi1 : i + 1 < m + 1 := by omega
        have hi0 : i < m + 1 := by omega
        rw [hF'_get i hi0, hF'_get (i + 1) hi1, hc1_x_F' (i + 1) hi1]
        intro u hu
        rw [hc1_on_F' i hi0 u]
        exact hfan i (by omega) u hu
    exact ih F' hF'_ne c1 γ hF'_len hs1 hp1 hFan' hfx1 hflast1

private lemma add_edge_vizing {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (Δ : ℕ)
    (hΔ : ∀ v, H.degree v ≤ Δ) (x y : V) (hxy : x ≠ y) (hnadj : ¬ H.Adj x y)
    (c : V → V → Fin (Δ + 1)) (hs : Symm c) (hp : Proper H c) :
    ∃ c' : V → V → Fin (Δ + 1), Symm c' ∧ Proper (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}) c' := by
  classical
  have hstep : ∀ (r : ℕ) (F : List V),
      IsFan H c x y F → Fintype.card V - F.length ≤ r →
      ∃ c' : V → V → Fin (Δ + 1), Symm c' ∧ Proper (H ⊔ SimpleGraph.fromEdgeSet {s(x, y)}) c' := by
    intro r
    induction r with
    | zero =>
      intro F hF hr
      exfalso
      have hxnot : x ∉ F := isFan_not_mem_center hxy hF
      obtain ⟨_, hnodup, _, _, _⟩ := hF
      have hlt : F.length < Fintype.card V := by
        have hcard : F.toFinset.card = F.length := List.toFinset_card_of_nodup hnodup
        have hsub : insert x F.toFinset ⊆ Finset.univ := Finset.subset_univ _
        have hxnot' : x ∉ F.toFinset := by simpa using hxnot
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hxnot', hcard, Finset.card_univ] at hle
        omega
      omega
    | succ r ih =>
      intro F hF hr
      obtain ⟨hne, hnodup, hhead, hadj, hfan⟩ := hF
      have hFlen_pos : 0 < F.length := List.length_pos_iff.mpr hne
      let ym : V := F.getLast hne
      have hfree_ym : ∃ β : Fin (Δ + 1), Free H c ym β :=
        exists_free_of_degree_lt H c ym (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (hΔ ym))
      obtain ⟨β, hβ_ym⟩ := hfree_ym
      by_cases hβ_x : Free H c x β
      · exact shift_fan H x y hxy hnadj (F.length - 1) F hne c β (by omega) hs hp
          ⟨hne, hnodup, hhead, hadj, hfan⟩ hβ_x hβ_ym
      · unfold Free at hβ_x
        push Not at hβ_x
        obtain ⟨z, hxz, hcxz⟩ := hβ_x
        by_cases hzF : z ∈ F
        · obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hzF
          have hj_pos : 0 < j := by
            by_contra hj0
            have hjz : j = 0 := by omega
            subst hjz
            have h0 : F[0] = y := by rw [← List.head_eq_getElem_zero hne, hhead]
            rw [h0] at hj_eq
            exact hnadj (hj_eq ▸ hxz)
          have hzym : z ≠ ym := by
            intro hzeq
            subst hzeq
            exact hβ_ym x hxz.symm (by rw [hs, hcxz])
          have hj_lt_last : j < F.length - 1 := by
            by_contra hge
            have hjeq : j = F.length - 1 := by omega
            have hlast : ym = F[j] := by simp only [ym, List.getLast_eq_getElem, hjeq]
            exact hzym (hj_eq.symm.trans hlast.symm)
          obtain ⟨α, hα_x⟩ : ∃ α : Fin (Δ + 1), Free H c x α :=
            exists_free_of_degree_lt H c x (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (hΔ x))
          have hαβ : α ≠ β := fun h => hα_x z hxz (hcxz.trans h.symm)
          let K : SimpleGraph V :=
            { Adj := fun u v => H.Adj u v ∧ (c u v = α ∨ c u v = β)
              symm := ⟨fun u v h => ⟨h.1.symm, by rw [hs v u]; exact h.2⟩⟩
              loopless := ⟨fun u h => H.loopless.irrefl u h.1⟩ }
          let c1 : V → V → Fin (Δ + 1) := fun u v =>
            if K.Reachable x u ∧ K.Reachable x v then Equiv.swap α β (c u v) else c u v
          have hkp := kempe_swap_props H c hs hp x α β
          obtain ⟨hs1, hp1, hin1, hout1, hfree_in1, hfree_out1, hdegK⟩ := hkp
          have hK_deg := hdegK
          have hβ_x1 : Free H c1 x β := by
            rw [hfree_in1 x β (SimpleGraph.Reachable.refl x), Equiv.swap_apply_right]
            exact hα_x
          let yj1 : V := F[j - 1]'(by omega)
          have hβ_yj1 : Free H c yj1 β := by
            have h := hfan (j - 1) (by omega)
            have hidx : j - 1 + 1 = j := by omega
            have hfeq : F[j - 1 + 1]'(by omega) = z := by
              convert hj_eq using 2
            rw [hfeq, hcxz] at h
            exact h
          have hx_ne_yj1 : x ≠ yj1 := fun h =>
            isFan_not_mem_center hxy ⟨hne, hnodup, hhead, hadj, hfan⟩ (h ▸ List.getElem_mem _)
          have hx_ne_ym : x ≠ ym := fun h =>
            isFan_not_mem_center hxy ⟨hne, hnodup, hhead, hadj, hfan⟩ (h ▸ List.getLast_mem hne)
          have hyj1_ne_ym : yj1 ≠ ym := by
            intro heq
            have hlast : ym = F[F.length - 1]'(by omega) := List.getLast_eq_getElem hne
            rw [hlast] at heq
            have hidx := (List.Nodup.getElem_inj_iff hnodup).mp heq
            omega
          have hc1_nonj : ∀ i (hi : i + 1 < F.length), i + 1 ≠ j →
              c1 x (F[i + 1]) = c x (F[i + 1]) ∧
              Free H c1 (F[i]) (c x (F[i + 1])) := by
            intro i hi hne_j
            have hxFi1 : H.Adj x (F[i + 1]) := hadj (i + 1) hi (by omega)
            have hne_z : F[i + 1] ≠ z := by
              intro h
              rw [← hj_eq] at h
              exact hne_j ((List.Nodup.getElem_inj_iff hnodup).mp h)
            have hne_α : c x (F[i + 1]) ≠ α := hα_x (F[i + 1]) hxFi1
            have hne_β : c x (F[i + 1]) ≠ β := fun h =>
              hne_z (hp x (F[i + 1]) z hxFi1 hxz (h.trans hcxz.symm))
            have hfix : Equiv.swap α β (c x (F[i + 1])) = c x (F[i + 1]) :=
              Equiv.swap_apply_of_ne_of_ne hne_α hne_β
            refine ⟨?_, ?_⟩
            · exact (hin1 x (F[i + 1]) hxFi1 (SimpleGraph.Reachable.refl x)).trans hfix
            · by_cases hrFi : K.Reachable x (F[i])
              · rw [hfree_in1 (F[i]) (c x (F[i + 1])) hrFi, hfix]
                exact hfan i hi
              · rw [hfree_out1 (F[i]) (c x (F[i + 1])) hrFi]
                exact hfan i hi
          by_cases hryj1 : K.Reachable x yj1
          · have hnotrym : ¬ K.Reachable x ym := fun hrym =>
              three_endpoints_impossible K hK_deg.1 hx_ne_yj1 hx_ne_ym hyj1_ne_ym
                (hK_deg.2.1 x hα_x) (hK_deg.2.2 yj1 hβ_yj1) (hK_deg.2.2 ym hβ_ym) hryj1 hrym
            have hβ_ym1 : Free H c1 ym β := (hfree_out1 ym β hnotrym).mpr hβ_ym
            have hFan1 : IsFan H c1 x y F := by
              refine ⟨hne, hnodup, hhead, hadj, ?_⟩
              intro i hi
              by_cases hij : i + 1 = j
              · have hi_eq : i = j - 1 := by omega
                have hFi1 : F[i + 1] = z := by convert hj_eq using 2
                have hFi : F[i] = yj1 := by simp only [yj1]; congr 1
                have hcz1 : c1 x z = α := by
                  have h := hin1 x z hxz (SimpleGraph.Reachable.refl x)
                  rw [hcxz, Equiv.swap_apply_right] at h
                  exact h
                rw [hFi1, hFi, hcz1]
                exact (hfree_in1 yj1 α hryj1).mpr (by rw [Equiv.swap_apply_left]; exact hβ_yj1)
              · have h := hc1_nonj i hi hij
                rw [h.1]
                exact h.2
            exact shift_fan H x y hxy hnadj (F.length - 1) F hne c1 β (by omega) hs1 hp1
              hFan1 hβ_x1 hβ_ym1
          · have hβ_yj1' : Free H c1 yj1 β := (hfree_out1 yj1 β hryj1).mpr hβ_yj1
            let F' : List V := F.take j
            have hF'_len : F'.length = j := by simp [F', Nat.min_eq_left (by omega : j ≤ F.length)]
            have hF'_ne : F' ≠ [] := by intro h; rw [h] at hF'_len; simp at hF'_len; omega
            have hF'_get : ∀ i (hi : i < j), F'[i]'(by omega) = F[i]'(by omega) := by
              intro i hi; exact List.getElem_take
            have hF'_last : F'.getLast hF'_ne = yj1 := by
              rw [List.getLast_eq_getElem]
              simp only [yj1]
              convert hF'_get (j - 1) (by omega) using 2; omega
            have hFan' : IsFan H c1 x y F' := by
              refine ⟨hF'_ne, hnodup.take, ?_, ?_, ?_⟩
              · rw [List.head_eq_getElem_zero, hF'_get 0 (by omega),
                    ← List.head_eq_getElem_zero hne, hhead]
              · intro i hi hpos
                rw [hF'_get i (by omega)]
                exact hadj i (by omega) hpos
              · intro i hi
                have hi1 : i + 1 < j := by omega
                rw [hF'_get i (by omega), hF'_get (i + 1) hi1]
                have h := hc1_nonj i (by omega) (by omega)
                rw [h.1]
                exact h.2
            rw [← hF'_last] at hβ_yj1'
            exact shift_fan H x y hxy hnadj (j - 1) F' hF'_ne c1 β (by omega) hs1 hp1
              hFan' hβ_x1 hβ_yj1'
        · let F' : List V := F ++ [z]
          have hF'_ne : F' ≠ [] := by simp [F']
          have hF'_len : F'.length = F.length + 1 := by simp [F']
          have hFan' : IsFan H c x y F' := by
            refine ⟨hF'_ne, ?_, ?_, ?_, ?_⟩
            · rw [List.nodup_append]
              refine ⟨hnodup, List.nodup_singleton z, ?_⟩
              intro a ha b hb hab
              rw [List.mem_singleton] at hb
              subst hb; subst hab
              exact hzF ha
            · rw [List.head_append_of_ne_nil hne, hhead]
            · intro i hi hpos
              by_cases hlt : i < F.length
              · rw [List.getElem_append_left hlt]
                exact hadj i hlt hpos
              · have hieq : i = F.length := by omega
                subst hieq
                simp only [F', List.getElem_append_right (le_refl _), Nat.sub_self,
                  List.getElem_cons_zero]
                exact hxz
            · intro i hi
              by_cases hlt : i + 1 < F.length
              · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
                exact hfan i hlt
              · have hieq : i = F.length - 1 := by omega
                have h1 : F'[i] = ym := by
                  rw [List.getElem_append_left (by omega)]
                  simp only [ym, List.getLast_eq_getElem, hieq]
                have h2 : F'[i + 1] = z := by
                  have : i + 1 = F.length := by omega
                  simp only [F', List.getElem_append_right (by omega : F.length ≤ i + 1)]
                  have hsub : i + 1 - F.length = 0 := by omega
                  simp [hsub]
                rw [h1, h2, hcxz]
                exact hβ_ym
          exact ih F' hFan' (by omega)
  have hinit : IsFan H c x y [y] := by
    refine ⟨List.cons_ne_nil y [], List.nodup_singleton y, rfl, ?_, ?_⟩
    · intro i hi hpos; simp at hi; omega
    · intro i hi; simp at hi
  exact hstep (Fintype.card V) [y] hinit (by omega)

private theorem vizing_pair {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ : ℕ)
    (hΔ : ∀ v, G.degree v ≤ Δ) :
    ∃ c : V → V → Fin (Δ + 1), Symm c ∧ Proper G c := by
  classical
  have hmain : ∀ (m : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m → (∀ v, H.degree v ≤ Δ) →
      ∃ c : V → V → Fin (Δ + 1), Symm c ∧ Proper H c := by
    intro m
    induction m with
    | zero =>
      intro H _ hcard _
      refine ⟨fun _ _ => 0, fun _ _ => rfl, ?_⟩
      intro v u1 u2 h1 _ _
      exfalso
      have hmem : s(v, u1) ∈ H.edgeFinset := H.mem_edgeFinset.mpr h1
      rw [Finset.card_eq_zero] at hcard
      rw [hcard] at hmem
      exact Finset.notMem_empty _ hmem
    | succ m ih =>
      intro H _ hcard hHΔ
      have hne : H.edgeFinset.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with
      | _ x y =>
        have hxy_adj : H.Adj x y := H.mem_edgeFinset.mp he
        have hxy : x ≠ y := hxy_adj.ne
        let H' : SimpleGraph V := H.deleteEdges {s(x, y)}
        have hH'_sub : H' ≤ H := SimpleGraph.deleteEdges_le _
        have hH'_card : H'.edgeFinset.card = m := by
          have heq : H'.edgeFinset = H.edgeFinset.erase s(x, y) := by
            ext e'
            simp only [H', SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
              Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase]
            tauto
          rw [heq, Finset.card_erase_of_mem he, hcard]
          omega
        have hH'_deg : ∀ v, H'.degree v ≤ Δ := fun v =>
          (SimpleGraph.degree_le_of_le hH'_sub).trans (hHΔ v)
        obtain ⟨c, hs, hp⟩ := ih H' hH'_card hH'_deg
        have hnadj : ¬ H'.Adj x y := by
          simp [H', SimpleGraph.deleteEdges_adj]
        obtain ⟨c', hs', hp'⟩ := add_edge_vizing H' Δ hH'_deg x y hxy hnadj c hs hp
        have hH_eq : H' ⊔ SimpleGraph.fromEdgeSet {s(x, y)} = H := by
          ext u v
          simp only [H', SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj,
            SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]
          constructor
          · rintro (⟨h, _⟩ | ⟨heq, _⟩)
            · exact h
            · have : s(u, v) ∈ H.edgeSet := heq ▸ hxy_adj
              exact H.mem_edgeSet.mp this
          · intro huv
            by_cases h : s(u, v) = s(x, y)
            · exact Or.inr ⟨h, huv.ne⟩
            · exact Or.inl ⟨huv, h⟩
        rw [hH_eq] at hp'
        exact ⟨c', hs', hp'⟩
  exact hmain G.edgeFinset.card G rfl hΔ

/-! ### Section 3: Prism / involution double-cover theorem -/

private theorem prism_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ v, G.degree v ≤ k)
    (A : Finset V) (σ : Equiv.Perm V)
    (hinv : ∀ x, σ (σ x) = x)
    (hswap : ∀ x, x ∈ A ↔ σ x ∉ A)
    (hauto : ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y)
    (hrung : ∀ x, G.Adj x (σ x))
    (honly : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → y = σ x) :
    ∃ c : V → V → Fin k, Symm c ∧ Proper G c := by
  classical
  let GA : SimpleGraph {x : V // x ∈ A} := G.induce (A : Set V)
  have hGA_deg : ∀ u : {x : V // x ∈ A}, GA.degree u ≤ k - 1 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let f : {x : V // x ∈ A} → V := Subtype.val
    have hsub : (GA.neighborFinset u).image f ⊆ (G.neighborFinset u.1).erase (σ u.1) := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have huv : G.Adj u.1 v.1 := (GA.mem_neighborFinset u v).mp hv
      rw [Finset.mem_erase]
      refine ⟨?_, (G.mem_neighborFinset u.1 v.1).mpr huv⟩
      intro heq
      have hnotA : σ u.1 ∉ A := (hswap u.1).mp u.2
      exact hnotA (heq ▸ v.2)
    have hinj : Set.InjOn f (GA.neighborFinset u : Set {x : V // x ∈ A}) :=
      fun _ _ _ _ h => Subtype.ext h
    have hmem : σ u.1 ∈ G.neighborFinset u.1 := (G.mem_neighborFinset u.1 (σ u.1)).mpr (hrung u.1)
    have hcard_le : (GA.neighborFinset u).card ≤ (G.neighborFinset u.1).card - 1 := by
      calc (GA.neighborFinset u).card
          = ((GA.neighborFinset u).image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((G.neighborFinset u.1).erase (σ u.1)).card := Finset.card_le_card hsub
        _ = (G.neighborFinset u.1).card - 1 := Finset.card_erase_of_mem hmem
    simp only [SimpleGraph.card_neighborFinset_eq_degree] at hcard_le
    have := hdeg u.1
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨cA0, hsA0, hpA0⟩ := vizing_pair GA (k - 1) hGA_deg
  have hk_eq : k - 1 + 1 = k := by omega
  let cA : {x : V // x ∈ A} → {x : V // x ∈ A} → Fin k :=
    fun u v => (cA0 u v).cast hk_eq
  have hsA : Symm cA := fun u v => congrArg (Fin.cast hk_eq) (hsA0 u v)
  have hpA : Proper GA cA := fun v u1 u2 h1 h2 heq =>
    hpA0 v u1 u2 h1 h2 (Fin.ext (by simpa [cA] using congrArg Fin.val heq))
  have hmiss_ex : ∀ u : {x : V // x ∈ A}, ∃ γ : Fin k, Free GA cA u γ := by
    intro u
    refine exists_free_of_degree_lt GA cA u ?_
    rw [Fintype.card_fin]
    have := hGA_deg u
    omega
  let miss : {x : V // x ∈ A} → Fin k := fun u => (hmiss_ex u).choose
  have hmiss_free : ∀ u : {x : V // x ∈ A}, Free GA cA u (miss u) :=
    fun u => (hmiss_ex u).choose_spec
  have hσ_in : ∀ {x : V}, x ∉ A → σ x ∈ A := by
    intro x hx
    exact (hswap (σ x)).mpr (by rw [hinv]; exact hx)
  let c : V → V → Fin k := fun x y =>
    if hx : x ∈ A then
      if hy : y ∈ A then cA ⟨x, hx⟩ ⟨y, hy⟩ else miss ⟨x, hx⟩
    else
      if hy : y ∈ A then miss ⟨y, hy⟩ else cA ⟨σ x, hσ_in hx⟩ ⟨σ y, hσ_in hy⟩
  refine ⟨c, ?_, ?_⟩
  · intro x y
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp only [c, dif_pos hx, dif_pos hy]; exact hsA _ _
    · simp only [c, dif_pos hx, dif_neg hy]
    · simp only [c, dif_neg hx, dif_pos hy]
    · simp only [c, dif_neg hx, dif_neg hy]; exact hsA _ _
  · intro v u1 u2 h1 h2 heq
    by_cases hv : v ∈ A
    · by_cases hu1 : u1 ∈ A <;> by_cases hu2 : u2 ∈ A
      · simp only [c, dif_pos hv, dif_pos hu1, dif_pos hu2] at heq
        exact congrArg Subtype.val (hpA ⟨v, hv⟩ ⟨u1, hu1⟩ ⟨u2, hu2⟩ h1 h2 heq)
      · simp only [c, dif_pos hv, dif_pos hu1, dif_neg hu2] at heq
        exact (hmiss_free ⟨v, hv⟩ ⟨u1, hu1⟩ h1 heq).elim
      · simp only [c, dif_pos hv, dif_neg hu1, dif_pos hu2] at heq
        exact (hmiss_free ⟨v, hv⟩ ⟨u2, hu2⟩ h2 heq.symm).elim
      · exact (honly v hv u1 hu1 h1).trans (honly v hv u2 hu2 h2).symm
    · have hback : ∀ u ∈ A, G.Adj v u → u = σ v := by
        intro u hu hvu
        have hveq : v = σ u := honly u hu v hv hvu.symm
        rw [hveq, hinv]
      by_cases hu1 : u1 ∈ A <;> by_cases hu2 : u2 ∈ A
      · exact (hback u1 hu1 h1).trans (hback u2 hu2 h2).symm
      · simp only [c, dif_neg hv, dif_pos hu1, dif_neg hu2] at heq
        have hu1eq : u1 = σ v := hback u1 hu1 h1
        have hσv_eq : (⟨u1, hu1⟩ : {x : V // x ∈ A}) = ⟨σ v, hσ_in hv⟩ := Subtype.ext hu1eq
        rw [hσv_eq] at heq
        have hadj : GA.Adj ⟨σ v, hσ_in hv⟩ ⟨σ u2, hσ_in hu2⟩ := (hauto v u2).mpr h2
        exact (hmiss_free ⟨σ v, hσ_in hv⟩ ⟨σ u2, hσ_in hu2⟩ hadj heq.symm).elim
      · simp only [c, dif_neg hv, dif_neg hu1, dif_pos hu2] at heq
        have hu2eq : u2 = σ v := hback u2 hu2 h2
        have hσv_eq : (⟨u2, hu2⟩ : {x : V // x ∈ A}) = ⟨σ v, hσ_in hv⟩ := Subtype.ext hu2eq
        rw [hσv_eq] at heq
        have hadj : GA.Adj ⟨σ v, hσ_in hv⟩ ⟨σ u1, hσ_in hu1⟩ := (hauto v u1).mpr h1
        exact (hmiss_free ⟨σ v, hσ_in hv⟩ ⟨σ u1, hσ_in hu1⟩ hadj heq).elim
      · simp only [c, dif_neg hv, dif_neg hu1, dif_neg hu2] at heq
        have ha1 : GA.Adj ⟨σ v, hσ_in hv⟩ ⟨σ u1, hσ_in hu1⟩ := (hauto v u1).mpr h1
        have ha2 : GA.Adj ⟨σ v, hσ_in hv⟩ ⟨σ u2, hσ_in hu2⟩ := (hauto v u2).mpr h2
        have hσeq : σ u1 = σ u2 :=
          congrArg Subtype.val (hpA ⟨σ v, hσ_in hv⟩ ⟨σ u1, hσ_in hu1⟩ ⟨σ u2, hσ_in hu2⟩ ha1 ha2 heq)
        exact σ.injective hσeq

/-! ### Section 4: Abelian Cayley graphs (Stern-Lenz 1980 / Stong 1985) -/

private lemma exists_surj_zmod2 {A : Type} [AddCommGroup A] [Fintype A]
    (heven : Even (Fintype.card A)) :
    ∃ φ : A →+ ZMod 2, ∃ v : A, φ v ≠ 0 := by
  classical
  have hdvd : 2 ∣ Fintype.card (Multiplicative A) := by
    rw [Fintype.card_multiplicative]
    obtain ⟨m, hm⟩ := heven
    exact ⟨m, by omega⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 2 hdvd
  let a : A := Multiplicative.toAdd g
  have ha_ne : a ≠ 0 := by
    intro h0
    have hg1 : g = 1 := by
      have := congrArg Multiplicative.ofAdd h0
      simpa [a] using this
    rw [hg1, orderOf_one] at hg
    omega
  have ha_add : a + a = 0 := by
    have hg2 : g ^ 2 = 1 := hg ▸ pow_orderOf_eq_one g
    have : g * g = 1 := by simpa [sq] using hg2
    have hto := congrArg Multiplicative.toAdd this
    simpa [a] using hto
  let dbl : A →+ A :=
    { toFun := fun x => x + x
      map_zero' := add_zero 0
      map_add' := fun x y => by abel }
  have hnot_inj : ¬ Function.Injective dbl := fun hinj =>
    ha_ne (hinj (by simp [dbl, ha_add]))
  have hnot_surj : ¬ Function.Surjective dbl := fun hsurj =>
    hnot_inj ((Finite.injective_iff_surjective).mpr hsurj)
  unfold Function.Surjective at hnot_surj
  push Not at hnot_surj
  obtain ⟨w, hw⟩ := hnot_surj
  let Q := A ⧸ dbl.range
  have hw_not_mem : w ∉ dbl.range := fun ⟨x, hx⟩ => hw x hx
  let q0 : Q := QuotientAddGroup.mk w
  have hq0_ne : q0 ≠ 0 := by
    intro h
    exact hw_not_mem ((QuotientAddGroup.eq_zero_iff w).mp h)
  have hQ2 : ∀ q : Q, q + q = 0 := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      change QuotientAddGroup.mk (x + x) = (0 : Q)
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨x, rfl⟩
  have hz2 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  let _ : SMul (ZMod 2) Q := ⟨fun r q => if r = 0 then 0 else q⟩
  let _ : Module (ZMod 2) Q :=
    { one_smul := fun q => by change (if (1 : ZMod 2) = 0 then 0 else q) = q; simp [h10]
      mul_smul := fun r s q => by
        change (if r * s = 0 then 0 else q) = (if r = 0 then 0 else if s = 0 then 0 else q)
        rcases hz2 r with rfl | rfl <;> rcases hz2 s with rfl | rfl <;> simp [h10]
      smul_zero := fun r => by change (if r = 0 then (0 : Q) else 0) = 0; simp
      smul_add := fun r x y => by
        change (if r = 0 then 0 else x + y) = (if r = 0 then 0 else x) + (if r = 0 then 0 else y)
        rcases hz2 r with rfl | rfl <;> simp [h10]
      add_smul := fun r s x => by
        change (if r + s = 0 then 0 else x) = (if r = 0 then 0 else x) + (if s = 0 then 0 else x)
        rcases hz2 r with rfl | rfl <;> rcases hz2 s with rfl | rfl <;> simp [h10, h11, hQ2 x]
      zero_smul := fun x => by change (if (0 : ZMod 2) = 0 then 0 else x) = 0; simp }
  let b := Module.Basis.ofVectorSpace (ZMod 2) Q
  have hrepr_ne : b.repr q0 ≠ 0 := fun h => hq0_ne ((b.repr.map_eq_zero_iff).mp h)
  have hex_i : ∃ i, b.repr q0 i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr_ne (Finsupp.ext hall)
  obtain ⟨i, hi⟩ := hex_i
  refine ⟨(b.coord i).toAddMonoidHom.comp (QuotientAddGroup.mk' dbl.range), w, ?_⟩
  change (b.repr q0) i ≠ 0
  exact hi

private lemma even_order_step_parity {A : Type} [AddCommGroup A] [Fintype A]
    (s : A) (hEven : Even (addOrderOf s)) :
    ∃ par : A → Bool, ∀ x : A, par (x + s) ≠ par x := by
  classical
  let L : ℕ := addOrderOf s
  have hL_pos : 0 < L := (isOfFinAddOrder_of_finite s).addOrderOf_pos
  let K : AddSubgroup A := AddSubgroup.zmultiples s
  let rep : A → A := fun x => (QuotientAddGroup.mk (s := K) x).out
  have hrep_sub : ∀ x : A, x - rep x ∈ K := by
    intro x
    have hq : (QuotientAddGroup.mk (s := K) (rep x) : A ⧸ K) = QuotientAddGroup.mk x :=
      Quotient.out_eq _
    have hmem : -(rep x) + x ∈ K := (QuotientAddGroup.eq).mp hq
    simpa [sub_eq_neg_add] using hmem
  have hrep_step : ∀ x : A, rep (x + s) = rep x := by
    intro x
    have hq : (QuotientAddGroup.mk (s := K) (x + s) : A ⧸ K) = QuotientAddGroup.mk x := by
      rw [QuotientAddGroup.eq]
      have : -(x + s) + x = (-1 : ℤ) • s := by abel
      rw [this]
      exact ⟨-1, rfl⟩
    simp only [rep, hq]
  have hL_smul : L • s = 0 := addOrderOf_nsmul_eq_zero s
  have hmod_smul : ∀ n : ℕ, (n % L) • s = n • s := by
    intro n
    have hdiv := Nat.div_add_mod n L
    conv_rhs => rw [← hdiv]
    rw [add_nsmul, mul_nsmul, hL_smul, smul_zero, zero_add]
  have hex_j : ∀ x : A, ∃ j : ℕ, j < L ∧ rep x + j • s = x := by
    intro x
    obtain ⟨m, hm⟩ := hrep_sub x
    have hL_int_pos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hL_pos
    let r : ℤ := m % (L : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg m (ne_of_gt hL_int_pos)
    have hr_lt : r < (L : ℤ) := Int.emod_lt_of_pos m hL_int_pos
    refine ⟨r.toNat, by omega, ?_⟩
    have hsm : (r.toNat : ℕ) • s = m • s := by
      have h1 : ((r.toNat : ℕ) : ℤ) • s = r • s := by
        rw [Int.toNat_of_nonneg hr_nonneg]
      rw [← natCast_zsmul, h1]
      have hdiv : (L : ℤ) * (m / (L : ℤ)) + r = m := Int.mul_ediv_add_emod m (L : ℤ)
      have hLz : (L : ℤ) • s = 0 := by rw [natCast_zsmul]; exact hL_smul
      calc r • s = 0 + r • s := (zero_add _).symm
        _ = ((m / (L : ℤ)) • ((L : ℤ) • s)) + r • s := by rw [hLz, smul_zero]
        _ = ((L : ℤ) * (m / (L : ℤ))) • s + r • s := by rw [mul_comm, mul_zsmul]
        _ = ((L : ℤ) * (m / (L : ℤ)) + r) • s := (add_zsmul _ _ _).symm
        _ = m • s := by rw [hdiv]
    dsimp only at hm
    rw [hsm, hm]
    abel
  have huniq_j : ∀ x : A, ∀ j1 j2 : ℕ, j1 < L → j2 < L →
      rep x + j1 • s = x → rep x + j2 • s = x → j1 = j2 := by
    intro x j1 j2 hj1 hj2 h1 h2
    have hsm : j1 • s = j2 • s := add_left_cancel (h1.trans h2.symm)
    rcases le_total j1 j2 with hle | hle
    · have hsub : (j2 - j1) • s = 0 := by
        have : (j2 - j1) • s + j1 • s = j2 • s := by
          rw [← add_nsmul, Nat.sub_add_cancel hle]
        rw [hsm] at this
        exact add_right_cancel (this.trans (zero_add _).symm)
      have hdvd : L ∣ (j2 - j1) := addOrderOf_dvd_of_nsmul_eq_zero hsub
      have hzero : j2 - j1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hsub : (j1 - j2) • s = 0 := by
        have : (j1 - j2) • s + j2 • s = j1 • s := by
          rw [← add_nsmul, Nat.sub_add_cancel hle]
        rw [← hsm] at this
        exact add_right_cancel (this.trans (zero_add _).symm)
      have hdvd : L ∣ (j1 - j2) := addOrderOf_dvd_of_nsmul_eq_zero hsub
      have hzero : j1 - j2 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  let idx : A → ℕ := fun x => (hex_j x).choose
  have hidx_lt : ∀ x, idx x < L := fun x => (hex_j x).choose_spec.1
  have hidx_eq : ∀ x, rep x + (idx x) • s = x := fun x => (hex_j x).choose_spec.2
  have hidx_step : ∀ x, idx (x + s) = (idx x + 1) % L := by
    intro x
    refine huniq_j (x + s) (idx (x + s)) ((idx x + 1) % L) (hidx_lt _) (Nat.mod_lt _ hL_pos)
      (hidx_eq (x + s)) ?_
    rw [hrep_step x, hmod_smul, add_nsmul, one_nsmul, ← add_assoc, hidx_eq x]
  refine ⟨fun x => decide (idx x % 2 = 0), ?_⟩
  intro x
  dsimp only
  rw [hidx_step x]
  obtain ⟨m, hm⟩ := hEven
  have hmod2 : ((idx x + 1) % L) % 2 = (idx x + 1) % 2 := by
    have h2L : 2 ∣ L := ⟨m, by omega⟩
    exact Nat.mod_mod_of_dvd (idx x + 1) h2L
  rw [hmod2]
  intro heq
  have hiff : ((idx x + 1) % 2 = 0) ↔ (idx x % 2 = 0) := by
    simpa using congrArg (fun b => b = true) heq
  omega

private lemma even_order_cayley_coloring {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (S : Finset A) (hSne : S.Nonempty) (h0 : (0 : A) ∉ S) (hsymm : ∀ s ∈ S, -s ∈ S)
    (heven : ∀ s ∈ S, Even (addOrderOf s)) :
    let H : SimpleGraph A :=
      { Adj := fun x y => y - x ∈ S
        symm := ⟨fun x y h => by
          have : x - y = -(y - x) := by abel
          rw [this]
          exact hsymm _ h⟩
        loopless := ⟨fun x h => by rw [sub_self] at h; exact h0 h⟩ }
    ∃ (Col : Type) (_ : Fintype Col), Fintype.card Col = S.card ∧
      ∃ c : A → A → Col, Symm c ∧ Proper H c := by
  classical
  intro H
  let eA : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let Sinv : Finset A := S.filter (fun s => s = -s)
  let Spos : Finset A := S.filter (fun s => eA s < eA (-s))
  let Sneg : Finset A := S.filter (fun s => eA (-s) < eA s)
  have hcard_pos_neg : Spos.card = Sneg.card := by
    refine Finset.card_bij (fun s _ => -s) ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨hsymm s hs.1, ?_⟩
      simpa using hs.2
    · intro s1 _ s2 _ h
      exact neg_injective h
    · intro s hs
      rw [Finset.mem_filter] at hs
      refine ⟨-s, ?_, neg_neg s⟩
      rw [Finset.mem_filter]
      refine ⟨hsymm s hs.1, ?_⟩
      simpa using hs.2
  have hpart : S.card = Sinv.card + 2 * Spos.card := by
    have hunion : Sinv ∪ (Spos ∪ Sneg) = S := by
      ext s
      simp only [Sinv, Spos, Sneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hs
        rcases lt_trichotomy (eA s) (eA (-s)) with hlt | heq | hgt
        · exact Or.inr (Or.inl ⟨hs, hlt⟩)
        · exact Or.inl ⟨hs, eA.injective heq⟩
        · exact Or.inr (Or.inr ⟨hs, hgt⟩)
    have hd1 : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
    have hd2 : Disjoint Sinv (Spos ∪ Sneg) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      rw [Finset.mem_filter] at h1
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h2
      rcases h2 with ⟨_, hlt⟩ | ⟨_, hgt⟩
      · rw [← h1.2] at hlt; exact lt_irrefl _ hlt
      · rw [← h1.2] at hgt; exact lt_irrefl _ hgt
    rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hcard_pos_neg]
    omega
  let par : ∀ s : {a : A // a ∈ Spos}, A → Bool :=
    fun s => (even_order_step_parity s.1 (heven s.1 (Finset.mem_filter.mp s.2).1)).choose
  have hpar : ∀ s : {a : A // a ∈ Spos}, ∀ x : A, par s (x + s.1) ≠ par s x :=
    fun s => (even_order_step_parity s.1 (heven s.1 (Finset.mem_filter.mp s.2).1)).choose_spec
  let Col : Type := {a : A // a ∈ Sinv} ⊕ ({a : A // a ∈ Spos} × Bool)
  have hCol_card : Fintype.card Col = S.card := by
    simp only [Col, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
    omega
  have hCol_ne : Nonempty Col := Fintype.card_pos_iff.mp (by rw [hCol_card]; exact Finset.card_pos.mpr hSne)
  let defCol : Col := Classical.arbitrary Col
  let c : A → A → Col := fun u v =>
    if h1 : v - u ∈ Sinv then Sum.inl ⟨v - u, h1⟩
    else if h2 : v - u ∈ Spos then Sum.inr (⟨v - u, h2⟩, par ⟨v - u, h2⟩ u)
    else if h3 : u - v ∈ Spos then Sum.inr (⟨u - v, h3⟩, par ⟨u - v, h3⟩ v)
    else defCol
  have hnot_both_pos : ∀ d : A, d ∈ Spos → -d ∉ Spos := by
    intro d h1 h2
    rw [Finset.mem_filter] at h1 h2
    simp only [neg_neg] at h2
    exact lt_asymm h1.2 h2.2
  have hnot_inv_pos : ∀ d : A, d ∈ Sinv → d ∉ Spos := by
    intro d h1 h2
    rw [Finset.mem_filter] at h1 h2
    rw [← h1.2] at h2
    exact lt_irrefl _ h2.2
  refine ⟨Col, inferInstance, hCol_card, c, ?_, ?_⟩
  · intro u v
    have hneg : u - v = -(v - u) := by abel
    by_cases h1 : v - u ∈ Sinv
    · have h1' : u - v ∈ Sinv := by
        have heq := (Finset.mem_filter.mp h1).2
        rw [hneg, ← heq]; exact h1
      have heq_sub : (⟨v - u, h1⟩ : {a : A // a ∈ Sinv}) = ⟨u - v, h1'⟩ := by
        apply Subtype.ext
        change v - u = u - v
        rw [hneg]
        exact (Finset.mem_filter.mp h1).2
      simp only [c, dif_pos h1, dif_pos h1', heq_sub]
    · have h1' : u - v ∉ Sinv := by
        intro h
        have heq := (Finset.mem_filter.mp h).2
        have hvu : v - u = u - v := by rw [heq, hneg, neg_neg]
        exact h1 (hvu ▸ h)
      by_cases h2 : v - u ∈ Spos
      · have h2' : u - v ∉ Spos := hneg ▸ hnot_both_pos (v - u) h2
        simp only [c, dif_neg h1, dif_pos h2, dif_neg h1', dif_neg h2']
      · by_cases h3 : u - v ∈ Spos
        · simp only [c, dif_neg h1, dif_neg h2, dif_pos h3, dif_neg h1']
        · simp only [c, dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h1']
  · intro x y z hxy hxz heq
    have hcases : ∀ w : A, H.Adj x w →
        (w - x ∈ Sinv) ∨ (w - x ∈ Spos) ∨ (x - w ∈ Spos) := by
      intro w hxw
      rcases lt_trichotomy (eA (w - x)) (eA (-(w - x))) with hlt | hEq | hgt
      · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hxw, hlt⟩))
      · exact Or.inl (Finset.mem_filter.mpr ⟨hxw, eA.injective hEq⟩)
      · refine Or.inr (Or.inr (Finset.mem_filter.mpr ⟨?_, ?_⟩))
        · have : x - w = -(w - x) := by abel
          rw [this]; exact hsymm _ hxw
        · have : x - w = -(w - x) := by abel
          rw [this, neg_neg]; exact hgt
    rcases hcases y hxy with hy1 | hy2 | hy3 <;> rcases hcases z hxz with hz1 | hz2 | hz3
    · simp only [c, dif_pos hy1, dif_pos hz1] at heq
      have heq' : y - x = z - x := congrArg Subtype.val (Sum.inl.inj heq)
      exact sub_left_inj.mp heq'
    · have hz1' : z - x ∉ Sinv := fun h => hnot_inv_pos _ h hz2
      simp only [c, dif_pos hy1, dif_neg hz1', dif_pos hz2, reduceCtorEq] at heq
    · have hz1' : z - x ∉ Sinv := by
        intro h
        have hzx : x - z = z - x := by rw [(Finset.mem_filter.mp h).2]; abel
        exact hnot_inv_pos _ h (hzx ▸ hz3)
      have hz2' : z - x ∉ Spos := by
        have : z - x = -(x - z) := by abel
        rw [this]; exact hnot_both_pos _ hz3
      simp only [c, dif_pos hy1, dif_neg hz1', dif_neg hz2', dif_pos hz3, reduceCtorEq] at heq
    · have hy1' : y - x ∉ Sinv := fun h => hnot_inv_pos _ h hy2
      simp only [c, dif_neg hy1', dif_pos hy2, dif_pos hz1, reduceCtorEq] at heq
    · have hy1' : y - x ∉ Sinv := fun h => hnot_inv_pos _ h hy2
      have hz1' : z - x ∉ Sinv := fun h => hnot_inv_pos _ h hz2
      simp only [c, dif_neg hy1', dif_pos hy2, dif_neg hz1', dif_pos hz2] at heq
      have hp := Prod.mk.inj (Sum.inr.inj heq)
      exact sub_left_inj.mp (congrArg Subtype.val hp.1)
    · exfalso
      have hy1' : y - x ∉ Sinv := fun h => hnot_inv_pos _ h hy2
      have hz1' : z - x ∉ Sinv := by
        intro h
        have hzx : x - z = z - x := by rw [(Finset.mem_filter.mp h).2]; abel
        exact hnot_inv_pos _ h (hzx ▸ hz3)
      have hz2' : z - x ∉ Spos := by
        have : z - x = -(x - z) := by abel
        rw [this]; exact hnot_both_pos _ hz3
      simp only [c, dif_neg hy1', dif_pos hy2, dif_neg hz1', dif_neg hz2', dif_pos hz3] at heq
      have hp := Prod.mk.inj (Sum.inr.inj heq)
      have hstep_eq : z + (x - z) = x := by abel
      have hne := hpar ⟨x - z, hz3⟩ z
      rw [hstep_eq, ← hp.1] at hne
      have hp2 := hp.2
      rw [← hp.1] at hp2
      exact hne hp2
    · have hy1' : y - x ∉ Sinv := by
        intro h
        have hyx : x - y = y - x := by rw [(Finset.mem_filter.mp h).2]; abel
        exact hnot_inv_pos _ h (hyx ▸ hy3)
      have hy2' : y - x ∉ Spos := by
        have : y - x = -(x - y) := by abel
        rw [this]; exact hnot_both_pos _ hy3
      simp only [c, dif_neg hy1', dif_neg hy2', dif_pos hy3, dif_pos hz1, reduceCtorEq] at heq
    · exfalso
      have hy1' : y - x ∉ Sinv := by
        intro h
        have hyx : x - y = y - x := by rw [(Finset.mem_filter.mp h).2]; abel
        exact hnot_inv_pos _ h (hyx ▸ hy3)
      have hy2' : y - x ∉ Spos := by
        have : y - x = -(x - y) := by abel
        rw [this]; exact hnot_both_pos _ hy3
      have hz1' : z - x ∉ Sinv := fun h => hnot_inv_pos _ h hz2
      simp only [c, dif_neg hy1', dif_neg hy2', dif_pos hy3, dif_neg hz1', dif_pos hz2] at heq
      have hp := Prod.mk.inj (Sum.inr.inj heq)
      have hstep_eq : y + (x - y) = x := by abel
      have hne := hpar ⟨x - y, hy3⟩ y
      rw [hstep_eq, hp.1] at hne
      have hp2 := hp.2.symm
      rw [hp.1] at hp2
      exact hne hp2
    · have hy1' : y - x ∉ Sinv := by
        intro h
        have hyx : x - y = y - x := by rw [(Finset.mem_filter.mp h).2]; abel
        exact hnot_inv_pos _ h (hyx ▸ hy3)
      have hy2' : y - x ∉ Spos := by
        have : y - x = -(x - y) := by abel
        rw [this]; exact hnot_both_pos _ hy3
      have hz1' : z - x ∉ Sinv := by
        intro h
        have hzx : x - z = z - x := by rw [(Finset.mem_filter.mp h).2]; abel
        exact hnot_inv_pos _ h (hzx ▸ hz3)
      have hz2' : z - x ∉ Spos := by
        have : z - x = -(x - z) := by abel
        rw [this]; exact hnot_both_pos _ hz3
      simp only [c, dif_neg hy1', dif_neg hy2', dif_pos hy3, dif_neg hz1', dif_neg hz2',
        dif_pos hz3] at heq
      have hp := Prod.mk.inj (Sum.inr.inj heq)
      exact sub_right_inj.mp (congrArg Subtype.val hp.1)

private lemma walk_preserves_hom {A : Type} [AddCommGroup A]
    (G : SimpleGraph A) (φ : A →+ ZMod 2)
    (hstep : ∀ x y, G.Adj x y → φ (y - x) = 0)
    {u v : A} (p : G.Walk u v) : φ u = φ v := by
  induction p with
  | nil => rfl
  | @cons x y z hxy q ih =>
    have h0 := hstep x y hxy
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm.trans ih

private theorem abelian_cayley_coloring {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
    (G : SimpleGraph A) [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k)
    (heven : Even (Fintype.card A))
    (hreg : G.IsRegularOfDegree k) (hconn : G.Connected)
    (hinv : ∀ a x y : A, G.Adj (x + a) (y + a) ↔ G.Adj x y) :
    Nonempty (G.lineGraph.Coloring (Fin k)) := by
  classical
  let S : Finset A := G.neighborFinset 0
  have hS_card : S.card = k := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg 0]
  have h0_not_S : (0 : A) ∉ S := G.notMem_neighborFinset_self 0
  have hadj_iff : ∀ x y : A, G.Adj x y ↔ y - x ∈ S := by
    intro x y
    rw [G.mem_neighborFinset]
    have h := hinv (-x) x y
    simpa [sub_eq_add_neg] using h.symm
  have hS_symm : ∀ s ∈ S, -s ∈ S := by
    intro s hs
    have h0s : G.Adj 0 s := (G.mem_neighborFinset 0 s).mp hs
    have hs0 : G.Adj s 0 := h0s.symm
    have h := (hadj_iff s 0).mp hs0
    simpa using h
  let Sodd : Finset A := S.filter (fun s => Odd (addOrderOf s))
  have hSodd_symm : ∀ s ∈ Sodd, -s ∈ Sodd := by
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    refine ⟨hS_symm s hs.1, ?_⟩
    rw [addOrderOf_neg]
    exact hs.2
  by_cases hSodd_empty : Sodd = ∅
  · have hAllEven : ∀ s ∈ S, Even (addOrderOf s) := by
      intro s hs
      by_contra hne
      have hodd : Odd (addOrderOf s) := Nat.not_even_iff_odd.mp hne
      have hmem : s ∈ Sodd := Finset.mem_filter.mpr ⟨hs, hodd⟩
      rw [hSodd_empty] at hmem
      exact Finset.notMem_empty s hmem
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨Col, _, hCol_card, c, hs, hp⟩ := even_order_cayley_coloring S hSne h0_not_S hS_symm hAllEven
    have hG_eq : Proper G c := fun v u1 u2 h1 h2 heq =>
      hp v u1 u2 ((hadj_iff v u1).mp h1) ((hadj_iff v u2).mp h2) heq
    exact OMA.R_wp_1_factorization_conjecture_R1.coloring_fin _ (hCol_card.trans hS_card)
      (OMA.R_wp_1_factorization_conjecture_R1.coloring_of_pair G c hs hG_eq)
  · obtain ⟨φ, v0, hv0⟩ := exists_surj_zmod2 heven
    have hφ_odd : ∀ s ∈ Sodd, φ s = 0 := by
      intro s hs
      have hodd : Odd (addOrderOf s) := (Finset.mem_filter.mp hs).2
      have h1 : (addOrderOf s) • φ s = 0 := by
        rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
      have h2 : (2 : ℕ) • φ s = 0 := by
        have : ∀ z : ZMod 2, 2 • z = 0 := by decide
        exact this (φ s)
      obtain ⟨m, hm⟩ := hodd
      rw [hm, add_nsmul, mul_nsmul, h2, smul_zero, zero_add, one_nsmul] at h1
      exact h1
    have hex_t : ∃ t ∈ S, φ t ≠ 0 := by
      by_contra hall
      push Not at hall
      obtain ⟨p⟩ := hconn 0 v0
      have heq := walk_preserves_hom G φ (fun x y hxy => hall (y - x) ((hadj_iff x y).mp hxy)) p
      rw [map_zero] at heq
      exact hv0 heq.symm
    obtain ⟨t, htS, hφt⟩ := hex_t
    have hφt1 : φ t = 1 := by
      have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      exact this (φ t) hφt
    have ht_not_odd : t ∉ Sodd := fun h => hφt (hφ_odd t h)
    have hnt_not_odd : -t ∉ Sodd := fun h => by
      have := hφ_odd (-t) h
      rw [map_neg, hφt1] at this
      exact absurd this (by decide)
    have hφ_neg : ∀ z : ZMod 2, -z = z := by decide
    let A0 : Finset A := Finset.univ.filter (fun x => φ x = 0)
    let σ : Equiv.Perm A :=
      { toFun := fun x => if φ x = 0 then x + t else x - t
        invFun := fun x => if φ x = 0 then x + t else x - t
        left_inv := fun x => by
          by_cases hx : φ x = 0
          · have hxt : φ (x + t) ≠ 0 := by rw [map_add, hx, zero_add, hφt1]; decide
            simp only [if_pos hx, if_neg hxt]
            abel
          · have hx1 : φ x = 1 := by
              have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
              exact this (φ x) hx
            have hxt : φ (x - t) = 0 := by rw [map_sub, hx1, hφt1, sub_self]
            simp only [if_neg hx, if_pos hxt]
            abel
        right_inv := fun x => by
          by_cases hx : φ x = 0
          · have hxt : φ (x + t) ≠ 0 := by rw [map_add, hx, zero_add, hφt1]; decide
            simp only [if_pos hx, if_neg hxt]
            abel
          · have hx1 : φ x = 1 := by
              have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
              exact this (φ x) hx
            have hxt : φ (x - t) = 0 := by rw [map_sub, hx1, hφt1, sub_self]
            simp only [if_neg hx, if_pos hxt]
            abel }
    have hσ_inv : ∀ x, σ (σ x) = x := σ.left_inv
    have hσ_swap : ∀ x, x ∈ A0 ↔ σ x ∉ A0 := by
      intro x
      simp only [A0, Finset.mem_filter, Finset.mem_univ, true_and, σ, Equiv.coe_fn_mk]
      by_cases hx : φ x = 0
      · rw [if_pos hx]
        simp only [hx, true_iff]
        rw [map_add, hx, zero_add, hφt1]
        decide
      · have hx1 : φ x = 1 := by
          have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
          exact this (φ x) hx
        rw [if_neg hx]
        simp only [hx, false_iff, not_not]
        rw [map_sub, hx1, hφt1, sub_self]
    let G1 : SimpleGraph A :=
      { Adj := fun x y => y - x ∈ Sodd ∨ (x ∈ A0 ∧ y = x + t) ∨ (y ∈ A0 ∧ x = y + t)
        symm := ⟨fun x y h => by
          rcases h with h1 | h2 | h3
          · left
            have : x - y = -(y - x) := by abel
            rw [this]; exact hSodd_symm _ h1
          · exact Or.inr (Or.inr h2)
          · exact Or.inr (Or.inl h3)⟩
        loopless := ⟨fun x h => by
          rcases h with h1 | ⟨_, h2⟩ | ⟨_, h3⟩
          · rw [sub_self] at h1
            exact h0_not_S (Finset.mem_filter.mp h1).1
          · have ht0 : t = 0 := by
              have := congrArg (fun z => z - x) h2
              simpa using this.symm
            exact hφt (by rw [ht0, map_zero])
          · have ht0 : t = 0 := by
              have := congrArg (fun z => z - x) h3
              simpa using this.symm
            exact hφt (by rw [ht0, map_zero])⟩ }
    have hG1_auto : ∀ x y, G1.Adj (σ x) (σ y) ↔ G1.Adj x y := by
      have hdir : ∀ x y, G1.Adj x y → G1.Adj (σ x) (σ y) := by
        intro x y hxy
        rcases hxy with hodd | ⟨hxA, hy⟩ | ⟨hyA, hx⟩
        · left
          have hφeq : φ y = φ x := by
            have := hφ_odd (y - x) hodd
            rw [map_sub, sub_eq_zero] at this
            exact this
          by_cases hx : φ x = 0
          · have hy0 : φ y = 0 := hφeq.trans hx
            have hdiff : σ y - σ x = y - x := by
              simp only [σ, Equiv.coe_fn_mk, if_pos hx, if_pos hy0]; abel
            rwa [hdiff]
          · have hy0 : φ y ≠ 0 := by rwa [hφeq]
            have hdiff : σ y - σ x = y - x := by
              simp only [σ, Equiv.coe_fn_mk, if_neg hx, if_neg hy0]; abel
            rwa [hdiff]
        · right; right
          have hx0 : φ x = 0 := (Finset.mem_filter.mp hxA).2
          have hσx : σ x = x + t := by simp [σ, if_pos hx0]
          have hσy : σ y = x := by rw [hy, ← hσx, hσ_inv]
          rw [hσy, hσx]
          exact ⟨hxA, rfl⟩
        · right; left
          have hy0 : φ y = 0 := (Finset.mem_filter.mp hyA).2
          have hσy : σ y = y + t := by simp [σ, if_pos hy0]
          have hσx : σ x = y := by rw [hx, ← hσy, hσ_inv]
          rw [hσx, hσy]
          exact ⟨hyA, rfl⟩
      intro x y
      exact ⟨fun h => by simpa [hσ_inv] using hdir (σ x) (σ y) h, hdir x y⟩
    have hG1_rung : ∀ x, G1.Adj x (σ x) := by
      intro x
      by_cases hx : φ x = 0
      · right; left
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, ?_⟩
        simp [σ, if_pos hx]
      · right; right
        have hx1 : φ x = 1 := by
          have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
          exact this (φ x) hx
        have hσx : σ x = x - t := by simp [σ, if_neg hx]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ (σ x), ?_⟩, ?_⟩
        · rw [hσx, map_sub, hx1, hφt1, sub_self]
        · rw [hσx]; abel
    have hG1_only : ∀ x ∈ A0, ∀ y ∉ A0, G1.Adj x y → y = σ x := by
      intro x hx y hy hxy
      have hx0 : φ x = 0 := (Finset.mem_filter.mp hx).2
      have hy0 : φ y ≠ 0 := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
      rcases hxy with hodd | ⟨_, hy_eq⟩ | ⟨hyA, _⟩
      · exfalso
        have := hφ_odd (y - x) hodd
        rw [map_sub, hx0, sub_zero] at this
        exact hy0 this
      · rw [hy_eq]; simp [σ, if_pos hx0]
      · exact (hy hyA).elim
    have hG1_deg : ∀ x, G1.degree x ≤ Sodd.card + 1 := by
      intro x
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : G1.neighborFinset x ⊆ insert (σ x) (Sodd.image (fun s => x + s)) := by
        intro y hy
        have hxy : G1.Adj x y := (G1.mem_neighborFinset x y).mp hy
        rcases hxy with hodd | ⟨hxA, hy_eq⟩ | ⟨hyA, hx_eq⟩
        · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y - x, hodd, by abel⟩)
        · have hx0 : φ x = 0 := (Finset.mem_filter.mp hxA).2
          rw [Finset.mem_insert]
          left; rw [hy_eq]; simp [σ, if_pos hx0]
        · have hy0 : φ y = 0 := (Finset.mem_filter.mp hyA).2
          have hx0 : φ x ≠ 0 := by rw [hx_eq, map_add, hy0, zero_add, hφt1]; decide
          rw [Finset.mem_insert]
          left
          have hσx : σ x = x - t := by simp only [σ, Equiv.coe_fn_mk, if_neg hx0]
          rw [hσx, hx_eq]; abel
      calc (G1.neighborFinset x).card
          ≤ (insert (σ x) (Sodd.image (fun s => x + s))).card := Finset.card_le_card hsub
        _ ≤ (Sodd.image (fun s => x + s)).card + 1 := Finset.card_insert_le _ _
        _ ≤ Sodd.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    obtain ⟨c1, hs1, hp1⟩ := prism_coloring G1 (Sodd.card + 1) (by omega) hG1_deg A0 σ
      hσ_inv hσ_swap hG1_auto hG1_rung hG1_only
    by_cases ht_inv : t = -t
    · let Srem : Finset A := S \ insert t Sodd
      have hSrem_card : Srem.card = S.card - (Sodd.card + 1) := by
        have hsub : insert t Sodd ⊆ S :=
          Finset.insert_subset_iff.mpr ⟨htS, Finset.filter_subset _ S⟩
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem ht_not_odd]
      have hSrem_0 : (0 : A) ∉ Srem := fun h => h0_not_S (Finset.mem_sdiff.mp h).1
      have hSrem_symm : ∀ s ∈ Srem, -s ∈ Srem := by
        intro s hs
        rw [Finset.mem_sdiff, Finset.mem_insert] at hs ⊢
        refine ⟨hS_symm s hs.1, ?_⟩
        push Not at hs ⊢
        refine ⟨fun heq => hs.2.1 (by rw [ht_inv, ← heq, neg_neg]),
                fun hodd => hs.2.2 (by simpa using hSodd_symm (-s) hodd)⟩
      have hSrem_even : ∀ s ∈ Srem, Even (addOrderOf s) := by
        intro s hs
        rw [Finset.mem_sdiff, Finset.mem_insert] at hs
        by_contra hne
        exact hs.2 (Or.inr (Finset.mem_filter.mpr ⟨hs.1, Nat.not_even_iff_odd.mp hne⟩))
      by_cases hSrem_ne : Srem.Nonempty
      · obtain ⟨Col2, _, hCol2_card, c2, hs2, hp2⟩ :=
          even_order_cayley_coloring Srem hSrem_ne hSrem_0 hSrem_symm hSrem_even
        let H2 : SimpleGraph A :=
          { Adj := fun x y => y - x ∈ Srem
            symm := ⟨fun x y h => by
              have : x - y = -(y - x) := by abel
              rw [this]; exact hSrem_symm _ h⟩
            loopless := ⟨fun x h => by rw [sub_self] at h; exact hSrem_0 h⟩ }
        have hcov : ∀ u v, G.Adj u v → G1.Adj u v ∨ H2.Adj u v := by
          intro u v huv
          have hSmem : v - u ∈ S := (hadj_iff u v).mp huv
          by_cases hodd : v - u ∈ Sodd
          · exact Or.inl (Or.inl hodd)
          · by_cases hteq : v - u = t
            · left; right
              by_cases hu0 : φ u = 0
              · left; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu0⟩, by rw [← hteq]; abel⟩
              · right
                have hu1 : φ u = 1 := by
                  have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
                  exact this (φ u) hu0
                have hv0' : φ v = 0 := by
                  have : v = u + t := by rw [← hteq]; abel
                  rw [this, map_add, hu1, hφt1]; decide
                refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0'⟩, ?_⟩
                have hv_eq : v = u + t := by rw [← hteq]; abel
                rw [hv_eq, add_assoc]
                have ht2 : t + t = 0 := by
                  have := congrArg (t + ·) ht_inv
                  simpa using this
                rw [ht2, add_zero]
            · right
              exact Finset.mem_sdiff.mpr ⟨hSmem, by simp [hteq, hodd]⟩
        have hdisj : ∀ u v, ¬ (G1.Adj u v ∧ H2.Adj u v) := by
          intro u v ⟨h1, h2⟩
          change v - u ∈ Srem at h2
          rw [Finset.mem_sdiff, Finset.mem_insert] at h2
          rcases h1 with hodd | ⟨_, hv⟩ | ⟨_, hu⟩
          · exact h2.2 (Or.inr hodd)
          · exact h2.2 (Or.inl (by rw [hv]; abel))
          · have : v - u = -t := by rw [hu]; abel
            exact h2.2 (Or.inl (by rw [this, ← ht_inv]))
        obtain ⟨cAll, hsAll, hpAll⟩ := union_proper G G1 H2 hcov hdisj c1 hs1 hp1 c2 hs2 hp2
        have hcard_all : Fintype.card (Fin (Sodd.card + 1) ⊕ Col2) = k := by
          rw [Fintype.card_sum, Fintype.card_fin, hCol2_card, hSrem_card, hS_card]
          have hsub : insert t Sodd ⊆ S :=
            Finset.insert_subset_iff.mpr ⟨htS, Finset.filter_subset _ S⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem ht_not_odd, hS_card] at hle
          omega
        exact OMA.R_wp_1_factorization_conjecture_R1.coloring_fin _ hcard_all
          (OMA.R_wp_1_factorization_conjecture_R1.coloring_of_pair G cAll hsAll hpAll)
      · have hSrem_empty : Srem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSrem_ne
        have hG_le : ∀ u v, G.Adj u v → G1.Adj u v := by
          intro u v huv
          have hSmem : v - u ∈ S := (hadj_iff u v).mp huv
          by_cases hodd : v - u ∈ Sodd
          · exact Or.inl hodd
          · have hteq : v - u = t := by
              by_contra hne
              have hmem : v - u ∈ Srem := Finset.mem_sdiff.mpr ⟨hSmem, by simp [hne, hodd]⟩
              rw [hSrem_empty] at hmem
              exact Finset.notMem_empty _ hmem
            right
            by_cases hu0 : φ u = 0
            · left; exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu0⟩, by rw [← hteq]; abel⟩
            · right
              have hu1 : φ u = 1 := by
                have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
                exact this (φ u) hu0
              have hv0' : φ v = 0 := by
                have : v = u + t := by rw [← hteq]; abel
                rw [this, map_add, hu1, hφt1]; decide
              refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0'⟩, ?_⟩
              have hv_eq : v = u + t := by rw [← hteq]; abel
              rw [hv_eq, add_assoc]
              have ht2 : t + t = 0 := by
                have := congrArg (t + ·) ht_inv
                simpa using this
              rw [ht2, add_zero]
        have hcard1 : Fintype.card (Fin (Sodd.card + 1)) = k := by
          rw [Fintype.card_fin]
          have hsub : insert t Sodd ⊆ S :=
            Finset.insert_subset_iff.mpr ⟨htS, Finset.filter_subset _ S⟩
          have hle := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem ht_not_odd, hS_card] at hle
          have h0c : Srem.card = 0 := by rw [hSrem_empty]; rfl
          omega
        exact OMA.R_wp_1_factorization_conjecture_R1.coloring_fin _ hcard1
          (OMA.R_wp_1_factorization_conjecture_R1.coloring_of_pair G c1 hs1
            (fun v u1 u2 h1 h2 heq => hp1 v u1 u2 (hG_le v u1 h1) (hG_le v u2 h2) heq))
    · let M2 : SimpleGraph A :=
        { Adj := fun x y => (x ∈ A0 ∧ y = x - t) ∨ (y ∈ A0 ∧ x = y - t)
          symm := ⟨fun _ _ h => h.symm⟩
          loopless := ⟨fun x h => by
            rcases h with ⟨_, h1⟩ | ⟨_, h1⟩
            · have ht0 : t = 0 := by
                have := congrArg (fun z => x - z) h1
                simpa using this.symm
              exact hφt (by rw [ht0, map_zero])
            · have ht0 : t = 0 := by
                have := congrArg (fun z => x - z) h1
                simpa using this.symm
              exact hφt (by rw [ht0, map_zero])⟩ }
      have hpM2 : Proper M2 (fun _ _ => ()) := by
        intro v u1 u2 h1 h2 _
        rcases h1 with ⟨hv, hu1⟩ | ⟨hu1A, hv1⟩ <;> rcases h2 with ⟨hv2', hu2⟩ | ⟨hu2A, hv2⟩
        · exact hu1.trans hu2.symm
        · exfalso
          have hv0 : φ v = 0 := (Finset.mem_filter.mp hv).2
          have hu20 : φ u2 = 0 := (Finset.mem_filter.mp hu2A).2
          rw [hv2, map_sub, hu20, zero_sub, hφ_neg, hφt1] at hv0
          exact absurd hv0 (by decide)
        · exfalso
          have hv0 : φ v = 0 := (Finset.mem_filter.mp hv2').2
          have hu10 : φ u1 = 0 := (Finset.mem_filter.mp hu1A).2
          rw [hv1, map_sub, hu10, zero_sub, hφ_neg, hφt1] at hv0
          exact absurd hv0 (by decide)
        · have : u1 - t = u2 - t := hv1.symm.trans hv2
          exact sub_left_inj.mp this
      let T2 : Finset A := insert t (insert (-t) Sodd)
      have hT2_sub : T2 ⊆ S :=
        Finset.insert_subset_iff.mpr ⟨htS,
          Finset.insert_subset_iff.mpr ⟨hS_symm t htS, Finset.filter_subset _ S⟩⟩
      have hT2_card : T2.card = Sodd.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [ht_inv, ht_not_odd]),
            Finset.card_insert_of_notMem hnt_not_odd]
      let Srem : Finset A := S \ T2
      have hSrem_card : Srem.card = S.card - (Sodd.card + 2) := by
        rw [Finset.card_sdiff_of_subset hT2_sub, hT2_card]
      have hSrem_0 : (0 : A) ∉ Srem := fun h => h0_not_S (Finset.mem_sdiff.mp h).1
      have hSrem_symm : ∀ s ∈ Srem, -s ∈ Srem := by
        intro s hs
        rw [Finset.mem_sdiff] at hs ⊢
        refine ⟨hS_symm s hs.1, ?_⟩
        intro hmem
        apply hs.2
        simp only [T2, Finset.mem_insert] at hmem ⊢
        rcases hmem with h1 | h2 | h3
        · right; left; exact neg_eq_iff_eq_neg.mp h1
        · left; exact neg_injective h2
        · right; right; simpa using hSodd_symm (-s) h3
      have hSrem_even : ∀ s ∈ Srem, Even (addOrderOf s) := by
        intro s hs
        rw [Finset.mem_sdiff] at hs
        by_contra hne
        exact hs.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨hs.1, Nat.not_even_iff_odd.mp hne⟩)))
      let G12 : SimpleGraph A := G1 ⊔ M2
      have hdisj12 : ∀ u v, ¬ (G1.Adj u v ∧ M2.Adj u v) := by
        intro u v ⟨h1, h2⟩
        rcases h1 with hodd | ⟨huA, hv⟩ | ⟨hvA, hu⟩ <;> rcases h2 with ⟨huA2, hv2⟩ | ⟨hvA2, hu2⟩
        · have hv0 : φ (v - u) = 0 := hφ_odd _ hodd
          rw [hv2] at hv0
          have : u - t - u = -t := by abel
          rw [this, map_neg, hφ_neg, hφt1] at hv0
          exact absurd hv0 (by decide)
        · have hv0 : φ (v - u) = 0 := hφ_odd _ hodd
          rw [hu2] at hv0
          have : v - (v - t) = t := by abel
          rw [this, hφt1] at hv0
          exact absurd hv0 (by decide)
        · have hEq : u + t = u - t := hv.symm.trans hv2
          have : t = -t := by
            have := congrArg (fun z => z - u) hEq
            simpa using this
          exact ht_inv this
        · have hu0 : φ u = 0 := (Finset.mem_filter.mp huA).2
          have hv0 : φ v = 0 := (Finset.mem_filter.mp hvA2).2
          rw [hv, map_add, hu0, zero_add, hφt1] at hv0
          exact absurd hv0 (by decide)
        · have hv0 : φ v = 0 := (Finset.mem_filter.mp hvA).2
          have hu0 : φ u = 0 := (Finset.mem_filter.mp huA2).2
          rw [hu, map_add, hv0, zero_add, hφt1] at hu0
          exact absurd hu0 (by decide)
        · have hEq : v + t = v - t := hu.symm.trans hu2
          have : t = -t := by
            have := congrArg (fun z => z - v) hEq
            simpa using this
          exact ht_inv this
      obtain ⟨c12, hs12, hp12⟩ := union_proper G12 G1 M2 (fun _ _ h => h) hdisj12
        c1 hs1 hp1 (fun _ _ => ()) (fun _ _ => rfl) hpM2
      by_cases hSrem_ne : Srem.Nonempty
      · obtain ⟨Col3, _, hCol3_card, c3, hs3, hp3⟩ :=
          even_order_cayley_coloring Srem hSrem_ne hSrem_0 hSrem_symm hSrem_even
        let H3 : SimpleGraph A :=
          { Adj := fun x y => y - x ∈ Srem
            symm := ⟨fun x y h => by
              have : x - y = -(y - x) := by abel
              rw [this]; exact hSrem_symm _ h⟩
            loopless := ⟨fun x h => by rw [sub_self] at h; exact hSrem_0 h⟩ }
        have hcov : ∀ u v, G.Adj u v → G12.Adj u v ∨ H3.Adj u v := by
          intro u v huv
          have hSmem : v - u ∈ S := (hadj_iff u v).mp huv
          by_cases hodd : v - u ∈ Sodd
          · exact Or.inl (Or.inl (Or.inl hodd))
          · by_cases hteq : v - u = t
            · left
              by_cases hu0 : φ u = 0
              · exact Or.inl (Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu0⟩,
                  by rw [← hteq]; abel⟩))
              · have hu1 : φ u = 1 := by
                  have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
                  exact this (φ u) hu0
                have hv0' : φ v = 0 := by
                  have : v = u + t := by rw [← hteq]; abel
                  rw [this, map_add, hu1, hφt1]; decide
                exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0'⟩,
                  by rw [← hteq]; abel⟩)
            · by_cases hnteq : v - u = -t
              · left
                by_cases hu0 : φ u = 0
                · exact Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu0⟩,
                    by rw [← neg_neg t, ← hnteq]; abel⟩)
                · have hu1 : φ u = 1 := by
                    have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
                    exact this (φ u) hu0
                  have hv0' : φ v = 0 := by
                    have : v = u - t := by rw [← neg_neg t, ← hnteq]; abel
                    rw [this, map_sub, hu1, hφt1, sub_self]
                  exact Or.inl (Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0'⟩,
                    by rw [← neg_neg t, ← hnteq]; abel⟩))
              · right
                exact Finset.mem_sdiff.mpr ⟨hSmem, by simp [T2, hteq, hnteq, hodd]⟩
        have hdisj : ∀ u v, ¬ (G12.Adj u v ∧ H3.Adj u v) := by
          intro u v ⟨h12, h3⟩
          change v - u ∈ Srem at h3
          rw [Finset.mem_sdiff] at h3
          apply h3.2
          simp only [T2, Finset.mem_insert]
          rcases h12 with (hodd | ⟨_, hv⟩ | ⟨_, hu⟩) | (⟨_, hv⟩ | ⟨_, hu⟩)
          · exact Or.inr (Or.inr hodd)
          · left; rw [hv]; abel
          · right; left; rw [hu]; abel
          · right; left; rw [hv]; abel
          · left; rw [hu]; abel
        obtain ⟨cAll, hsAll, hpAll⟩ := union_proper G G12 H3 hcov hdisj c12 hs12 hp12 c3 hs3 hp3
        have hcard_all : Fintype.card ((Fin (Sodd.card + 1) ⊕ Unit) ⊕ Col3) = k := by
          rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
              hCol3_card, hSrem_card, hS_card]
          have hle := Finset.card_le_card hT2_sub
          rw [hT2_card, hS_card] at hle
          omega
        exact OMA.R_wp_1_factorization_conjecture_R1.coloring_fin _ hcard_all
          (OMA.R_wp_1_factorization_conjecture_R1.coloring_of_pair G cAll hsAll hpAll)
      · have hSrem_empty : Srem = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSrem_ne
        have hG_le : ∀ u v, G.Adj u v → G12.Adj u v := by
          intro u v huv
          have hSmem : v - u ∈ S := (hadj_iff u v).mp huv
          by_cases hodd : v - u ∈ Sodd
          · exact Or.inl (Or.inl hodd)
          · by_cases hteq : v - u = t
            · by_cases hu0 : φ u = 0
              · exact Or.inl (Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu0⟩,
                  by rw [← hteq]; abel⟩))
              · have hu1 : φ u = 1 := by
                  have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
                  exact this (φ u) hu0
                have hv0' : φ v = 0 := by
                  have : v = u + t := by rw [← hteq]; abel
                  rw [this, map_add, hu1, hφt1]; decide
                exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0'⟩,
                  by rw [← hteq]; abel⟩)
            · have hnteq : v - u = -t := by
                by_contra hne
                have hmem : v - u ∈ Srem := Finset.mem_sdiff.mpr ⟨hSmem, by simp [T2, hteq, hne, hodd]⟩
                rw [hSrem_empty] at hmem
                exact Finset.notMem_empty _ hmem
              by_cases hu0 : φ u = 0
              · exact Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu0⟩,
                  by rw [← neg_neg t, ← hnteq]; abel⟩)
              · have hu1 : φ u = 1 := by
                  have : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
                  exact this (φ u) hu0
                have hv0' : φ v = 0 := by
                  have : v = u - t := by rw [← neg_neg t, ← hnteq]; abel
                  rw [this, map_sub, hu1, hφt1, sub_self]
                exact Or.inl (Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0'⟩,
                  by rw [← neg_neg t, ← hnteq]; abel⟩))
        have hcard12 : Fintype.card (Fin (Sodd.card + 1) ⊕ Unit) = k := by
          rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
          have hle := Finset.card_le_card hT2_sub
          rw [hT2_card, hS_card] at hle
          have h0c : Srem.card = 0 := by rw [hSrem_empty]; rfl
          omega
        exact OMA.R_wp_1_factorization_conjecture_R1.coloring_fin _ hcard12
          (OMA.R_wp_1_factorization_conjecture_R1.coloring_of_pair G c12 hs12
            (fun v u1 u2 h1 h2 heq => hp12 v u1 u2 (hG_le v u1 h1) (hG_le v u2 h2) heq))

end OMA.H1_wp_1_factorization

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n k _ _ _ hk2 _ G _ hreg hconn _ hfam
  rcases hfam with hprism | hcay
  · obtain ⟨A, σ, hinv, hswap, hauto, hrung, honly⟩ := hprism
    obtain ⟨c, hs, hp⟩ := OMA.H1_wp_1_factorization.prism_coloring G k (by omega)
      (fun v => le_of_eq (hreg v)) A σ hinv hswap hauto hrung honly
    exact OMA.R_wp_1_factorization_conjecture_R1.coloring_of_pair G c hs hp
  · obtain ⟨A, hGrp, e, hinv⟩ := hcay
    let _ : AddCommGroup A := hGrp
    let _ : Fintype A := Fintype.ofEquiv (Fin (2 * n)) e
    let _ : DecidableEq A := Classical.decEq A
    let G' : SimpleGraph A :=
      { Adj := fun u v => G.Adj (e.symm u) (e.symm v)
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun u h => G.loopless.irrefl (e.symm u) h⟩ }
    have hcardA : Fintype.card A = 2 * n := by
      rw [← Fintype.card_congr e, Fintype.card_fin]
    have hevenA : Even (Fintype.card A) := ⟨n, by omega⟩
    have hG'_reg : G'.IsRegularOfDegree k := by
      intro u
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hcard_eq : (G'.neighborFinset u).card = (G.neighborFinset (e.symm u)).card := by
        refine Finset.card_bij (fun v _ => e.symm v) ?_ ?_ ?_
        · intro v hv
          exact (G.mem_neighborFinset _ _).mpr ((G'.mem_neighborFinset u v).mp hv)
        · intro v1 _ v2 _ h; exact e.symm.injective h
        · intro w hw
          refine ⟨e w, ?_, e.symm_apply_apply w⟩
          rw [G'.mem_neighborFinset]
          simpa [G'] using (G.mem_neighborFinset _ _).mp hw
      rw [hcard_eq, SimpleGraph.card_neighborFinset_eq_degree, hreg (e.symm u)]
    have hG'_conn : G'.Connected := by
      have hneA : Nonempty A := ⟨e ⟨0, by omega⟩⟩
      refine ⟨fun u v => ?_⟩
      obtain ⟨p⟩ := hconn (e.symm u) (e.symm v)
      have hmap : ∀ {x y : Fin (2 * n)}, G.Walk x y → G'.Reachable (e x) (e y) := by
        intro x y q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons x1 y1 z1 hxy _ ih =>
          have h' : G'.Adj (e x1) (e y1) := by simpa [G'] using hxy
          exact h'.reachable.trans ih
      simpa using hmap p
    have hG'_inv : ∀ a u v : A, G'.Adj (u + a) (v + a) ↔ G'.Adj u v := by
      intro a u v
      have h := hinv a (e.symm u) (e.symm v)
      simpa [G'] using h
    obtain ⟨C'⟩ := OMA.H1_wp_1_factorization.abelian_cayley_coloring G' k (by omega) hevenA hG'_reg hG'_conn hG'_inv
    have : Inhabited (Fin k) := ⟨⟨0, by omega⟩⟩
    obtain ⟨c', hs', hp'⟩ := OMA.H1_wp_1_factorization.pair_of_coloring G' C'
    refine OMA.R_wp_1_factorization_conjecture_R1.coloring_of_pair G (fun x y => c' (e x) (e y))
      (fun x y => hs' (e x) (e y)) ?_
    intro v u1 u2 h1 h2 heq
    have h1' : G'.Adj (e v) (e u1) := by simpa [G'] using h1
    have h2' : G'.Adj (e v) (e u2) := by simpa [G'] using h2
    exact e.injective (hp' (e v) (e u1) (e u2) h1' h2' heq)
