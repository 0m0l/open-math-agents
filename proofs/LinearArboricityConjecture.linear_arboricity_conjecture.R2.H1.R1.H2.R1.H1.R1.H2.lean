import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1

open Finset SimpleGraph LinearArboricityConjecture

namespace OMA.Proof_LinearArboricityConjecture_R2_H1_R1_H2_R1_H1_R1_H2

private lemma isLinearForest_of_pos {V : Type*} [Fintype V] (F : SimpleGraph V)
    (pos : V → ℕ) (hpos : Function.Injective pos)
    (hadj : ∀ u v, F.Adj u v → pos u + 1 = pos v ∨ pos v + 1 = pos u) :
    IsLinearForest F := by
  classical
  constructor
  · intro v c hc
    have hne : c.support.toFinset.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨m, hmS, hmax⟩ := Finset.exists_max_image c.support.toFinset pos hne
    have hm : m ∈ c.support := List.mem_toFinset.mp hmS
    let c' := c.rotate m hm
    have hc' : c'.IsCycle := hc.rotate hm
    have hlen : 3 ≤ c'.length := hc'.three_le_length
    have hnodup : c'.edges.Nodup := hc'.edges_nodup
    have hsub : ∀ x ∈ c'.support, pos x ≤ pos m := fun x hx =>
      hmax x (List.mem_toFinset.mpr ((Walk.mem_support_rotate_iff c m hm).mp hx))
    cases hc'eq : c' with
    | nil =>
      simp [hc'eq] at hlen
    | @cons _ u1 _ h1 p =>
      rw [hc'eq] at hlen hnodup
      simp only [Walk.edges_cons, List.nodup_cons] at hnodup
      have hp_pos : 0 < p.length := by simp at hlen; omega
      cases hprev : p.reverse with
      | nil =>
        have : p.reverse.length = 0 := by rw [hprev]; rfl
        rw [Walk.length_reverse] at this
        omega
      | @cons _ u2 _ h2 q =>
        have hu1_mem : u1 ∈ c'.support := by
          rw [hc'eq]
          exact List.mem_cons_of_mem _ p.start_mem_support
        have hu2_mem : u2 ∈ c'.support := by
          rw [hc'eq]
          apply List.mem_cons_of_mem
          have : u2 ∈ p.reverse.support := by
            rw [hprev]
            exact List.mem_cons_of_mem _ q.start_mem_support
          rwa [Walk.support_reverse, List.mem_reverse] at this
        have hle1 : pos u1 ≤ pos m := hsub u1 hu1_mem
        have hle2 : pos u2 ≤ pos m := hsub u2 hu2_mem
        have hne1 : pos u1 ≠ pos m := fun h => h1.ne (hpos h).symm
        have hne2 : pos u2 ≠ pos m := fun h => h2.ne (hpos h).symm
        have hp1 : pos u1 + 1 = pos m := by
          rcases hadj m u1 h1 with h | h <;> omega
        have hp2 : pos u2 + 1 = pos m := by
          rcases hadj m u2 h2 with h | h <;> omega
        have hu12 : u1 = u2 := hpos (by omega)
        have hedge_rev : s(m, u2) ∈ p.reverse.edges := by
          rw [hprev]
          exact List.mem_cons_self ..
        have hedge : s(m, u2) ∈ p.edges := by
          rw [Walk.edges_reverse, List.mem_reverse] at hedge_rev
          exact hedge_rev
        rw [← hu12] at hedge
        exact hnodup.1 hedge
  · intro v
    have hsub : pos '' F.neighborSet v ⊆ ({pos v - 1, pos v + 1} : Set ℕ) := by
      rintro _ ⟨w, hw, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hadj v w hw with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    have hfin : ({pos v - 1, pos v + 1} : Set ℕ).Finite :=
      Set.Finite.insert _ (Set.finite_singleton _)
    calc (F.neighborSet v).ncard
        = (pos '' F.neighborSet v).ncard := (Set.ncard_image_of_injective _ hpos).symm
      _ ≤ ({pos v - 1, pos v + 1} : Set ℕ).ncard := Set.ncard_le_ncard hsub hfin
      _ ≤ 2 := by
        calc ({pos v - 1, pos v + 1} : Set ℕ).ncard
            ≤ ({pos v + 1} : Set ℕ).ncard + 1 := Set.ncard_insert_le _ _
          _ = 2 := by simp

end OMA.Proof_LinearArboricityConjecture_R2_H1_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro V _ G _ k hk hcard hconn hbip hreg
  obtain ⟨Aset, Bset, hb'⟩ := hbip.exists_isBipartiteWith
  have hd : 0 < 2 * k := by omega
  have hBset : Bset = Asetᶜ := by
    ext v
    constructor
    · intro hv
      exact hb'.disjoint.subset_compl_left hv
    · intro hn
      obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (by rw [hreg]; exact hd)
      rcases hb'.mem_of_adj hw with h | h
      · exact (hn h.1).elim
      · exact h.1
  subst Bset
  let A : Finset V := Aset.toFinset
  let B : Finset V := (Asetᶜ : Set V).toFinset
  have hB_eq : B = Aᶜ := by
    ext v
    simp [A, B]
  have hAB_mem : ∀ v : V, v ∈ A ↔ v ∉ B := by
    intro v
    rw [hB_eq, mem_compl]
    exact not_not.symm
  have hG_bip : ∀ {u v : V}, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (v ∈ A ∧ u ∈ B) := by
    intro u v huv
    rcases hb'.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨Set.mem_toFinset.mpr hu, Set.mem_toFinset.mpr hv⟩
    · exact Or.inr ⟨Set.mem_toFinset.mpr hv, Set.mem_toFinset.mpr hu⟩
  have hb_fin : G.IsBipartiteWith (A : Set V) (B : Set V) := by
    simpa only [A, B, Set.coe_toFinset] using hb'
  have hsum := G.isBipartiteWith_sum_degrees_eq hb_fin
  simp only [hreg, sum_const, Nat.nsmul_eq_mul] at hsum
  have hAeqB : A.card = B.card := Nat.eq_of_mul_eq_mul_right hd hsum
  have hAB_sum : A.card + B.card = Fintype.card V := by
    rw [hB_eq, card_add_card_compl]
  let n : ℕ := 2 * k + 2
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨by omega⟩
  have hA_card : A.card = n := by omega
  have hB_card : B.card = n := by omega
  -- 2-regular bipartite complement H between A and B
  let nhA : V → Finset V := fun a => B.filter (fun b => ¬ G.Adj a b)
  let nhB : V → Finset V := fun b => A.filter (fun a => ¬ G.Adj a b)
  have hnhA_card : ∀ a ∈ A, (nhA a).card = 2 := by
    intro a ha
    have hsub : G.neighborFinset a ⊆ B := by
      intro b hb
      rw [mem_neighborFinset] at hb
      rcases hG_bip hb with ⟨_, h⟩ | ⟨_, h⟩
      · exact h
      · exact ((hAB_mem a).mp ha h).elim
    have hdisj : Disjoint (G.neighborFinset a) (nhA a) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      rw [mem_neighborFinset] at hb1
      simp only [nhA, mem_filter] at hb2
      exact hb2.2 hb1
    have hunion : G.neighborFinset a ∪ nhA a = B := by
      ext b
      simp only [mem_union, mem_neighborFinset, nhA, mem_filter]
      constructor
      · rintro (h | ⟨hb, _⟩)
        · exact hsub ((G.mem_neighborFinset a b).mpr h)
        · exact hb
      · intro hb
        by_cases h : G.Adj a b
        · exact Or.inl h
        · exact Or.inr ⟨hb, h⟩
    have hcard_u := card_union_of_disjoint hdisj
    rw [hunion, hB_card, G.card_neighborFinset_eq_degree, hreg a] at hcard_u
    omega
  have hnhB_card : ∀ b ∈ B, (nhB b).card = 2 := by
    intro b hb
    have hsub : G.neighborFinset b ⊆ A := by
      intro a ha
      rw [mem_neighborFinset] at ha
      rcases hG_bip ha with ⟨h, _⟩ | ⟨h, _⟩
      · exact ((hAB_mem b).mp h hb).elim
      · exact h
    have hdisj : Disjoint (G.neighborFinset b) (nhB b) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rw [mem_neighborFinset] at ha1
      simp only [nhB, mem_filter] at ha2
      exact ha2.2 ha1.symm
    have hunion : G.neighborFinset b ∪ nhB b = A := by
      ext a
      simp only [mem_union, mem_neighborFinset, nhB, mem_filter]
      constructor
      · rintro (h | ⟨ha, _⟩)
        · exact hsub ((G.mem_neighborFinset b a).mpr h)
        · exact ha
      · intro ha
        by_cases h : G.Adj a b
        · exact Or.inl h.symm
        · exact Or.inr ⟨ha, h⟩
    have hcard_u := card_union_of_disjoint hdisj
    rw [hunion, hA_card, G.card_neighborFinset_eq_degree, hreg b] at hcard_u
    omega
  -- Hall's marriage theorem gives a perfect matching f : A -> B in H
  have hhall : ∀ s : Finset {a // a ∈ A}, s.card ≤ (s.biUnion (fun a => nhA a.1)).card := by
    intro s
    have h1 : 2 * s.card = ∑ a ∈ s, (nhA a.1).card := by
      rw [sum_congr rfl (fun a _ => hnhA_card a.1 a.2), sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ a ∈ s, (nhA a.1).card =
        ∑ b ∈ s.biUnion (fun a => nhA a.1), (s.filter (fun a => b ∈ nhA a.1)).card := by
      have hswap : ∑ a ∈ s, (nhA a.1).card =
          ∑ a ∈ s, ∑ b ∈ s.biUnion (fun a => nhA a.1), (if b ∈ nhA a.1 then 1 else 0) := by
        apply sum_congr rfl
        intro a ha
        rw [← card_filter]
        congr 1
        ext b
        simp only [mem_filter, mem_biUnion]
        exact ⟨fun hb => ⟨⟨a, ha, hb⟩, hb⟩, fun h => h.2⟩
      rw [hswap, sum_comm]
      apply sum_congr rfl
      intro b _
      rw [← card_filter]
    have h3 : ∑ b ∈ s.biUnion (fun a => nhA a.1), (s.filter (fun a => b ∈ nhA a.1)).card ≤
        2 * (s.biUnion (fun a => nhA a.1)).card := by
      calc ∑ b ∈ s.biUnion (fun a => nhA a.1), (s.filter (fun a => b ∈ nhA a.1)).card
          ≤ ∑ b ∈ s.biUnion (fun a => nhA a.1), 2 := by
            apply sum_le_sum
            intro b hb
            rw [mem_biUnion] at hb
            rcases hb with ⟨a0, _, hb0⟩
            have hbB : b ∈ B := (mem_filter.mp hb0).1
            have hinj : ((s.filter (fun a => b ∈ nhA a.1)).image Subtype.val).card =
                (s.filter (fun a => b ∈ nhA a.1)).card :=
              card_image_of_injective _ Subtype.val_injective
            rw [← hinj, ← hnhB_card b hbB]
            apply card_le_card
            intro x hx
            rw [mem_image] at hx
            rcases hx with ⟨a, ha, rfl⟩
            rw [mem_filter] at ha
            simp only [nhA, nhB, mem_filter] at ha ⊢
            exact ⟨a.2, ha.2.2⟩
        _ = 2 * (s.biUnion (fun a => nhA a.1)).card := by
            rw [sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun a : {a // a ∈ A} => nhA a.1)).mp hhall
  let fB_fun : {a // a ∈ A} → {b // b ∈ B} := fun a => ⟨f a, (mem_filter.mp (hf_mem a)).1⟩
  have hfB_inj : Function.Injective fB_fun := fun a1 a2 h =>
    hf_inj (congrArg Subtype.val h)
  have hfB_bij : Function.Bijective fB_fun :=
    (Fintype.bijective_iff_injective_and_card fB_fun).mpr
      ⟨hfB_inj, by simp [Fintype.card_coe, hA_card, hB_card]⟩
  let fB : {a // a ∈ A} ≃ {b // b ∈ B} := Equiv.ofBijective fB_fun hfB_bij
  have hfB_not_adj : ∀ a : {a // a ∈ A}, ¬ G.Adj a.1 (fB a).1 := fun a =>
    (mem_filter.mp (hf_mem a)).2
  -- Reindex A and B by ZMod n with eB i = fB (eA (-i))
  let eA : ZMod n ≃ {a // a ∈ A} :=
    Fintype.equivOfCardEq (by simp [ZMod.card, Fintype.card_coe, hA_card])
  let eB : ZMod n ≃ {b // b ∈ B} := (Equiv.neg (ZMod n)).trans (eA.trans fB)
  have heAB_not_adj : ∀ i : ZMod n, ¬ G.Adj (eA i).1 (eB (-i)).1 := by
    intro i
    have : eB (-i) = fB (eA i) := by simp [eB]
    rw [this]
    exact hfB_not_adj (eA i)
  -- Define the k + 1 linear forests D j
  let D : Fin (k + 1) → SimpleGraph V := fun j =>
    { Adj := fun u v => G.Adj u v ∧
        ((∃ (hu : u ∈ A) (hv : v ∈ B),
            (eB.symm ⟨v, hv⟩ - eA.symm ⟨u, hu⟩).val / 2 = j.val) ∨
         (∃ (hv : v ∈ A) (hu : u ∈ B),
            (eB.symm ⟨u, hu⟩ - eA.symm ⟨v, hv⟩).val / 2 = j.val))
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  refine ⟨D, ?_, ?_⟩
  · intro j
    refine ⟨?_, fun u v h => h.1⟩
    let pos : V → ℕ := fun u =>
      if hu : u ∈ A then
        2 * (eA.symm ⟨u, hu⟩ + (j.val : ZMod n)).val
      else
        2 * (eB.symm ⟨u, (by rw [hB_eq, mem_compl]; exact hu)⟩ - (j.val : ZMod n) - 1).val + 1
    have hpos_inj : Function.Injective pos := by
      intro u v huv
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
      · simp only [pos, dif_pos hu, dif_pos hv] at huv
        have hval : (eA.symm ⟨u, hu⟩ + (j.val : ZMod n)).val =
            (eA.symm ⟨v, hv⟩ + (j.val : ZMod n)).val := by omega
        have hzm : eA.symm ⟨u, hu⟩ + (j.val : ZMod n) =
            eA.symm ⟨v, hv⟩ + (j.val : ZMod n) := ZMod.val_injective n hval
        have heq : eA.symm ⟨u, hu⟩ = eA.symm ⟨v, hv⟩ := add_right_cancel hzm
        exact congrArg Subtype.val (eA.symm.injective heq)
      · simp only [pos, dif_pos hu, dif_neg hv] at huv
        omega
      · simp only [pos, dif_neg hu, dif_pos hv] at huv
        omega
      · simp only [pos, dif_neg hu, dif_neg hv] at huv
        have huB : u ∈ B := (by rw [hB_eq, mem_compl]; exact hu)
        have hvB : v ∈ B := (by rw [hB_eq, mem_compl]; exact hv)
        have hval : (eB.symm ⟨u, huB⟩ - (j.val : ZMod n) - 1).val =
            (eB.symm ⟨v, hvB⟩ - (j.val : ZMod n) - 1).val := by omega
        have hzm : eB.symm ⟨u, huB⟩ - (j.val : ZMod n) - 1 =
            eB.symm ⟨v, hvB⟩ - (j.val : ZMod n) - 1 := ZMod.val_injective n hval
        have heq : eB.symm ⟨u, huB⟩ = eB.symm ⟨v, hvB⟩ := by
          have := sub_left_inj.mp hzm
          exact sub_left_inj.mp this
        exact congrArg Subtype.val (eB.symm.injective heq)
    have hstep : ∀ u v, G.Adj u v → (hu : u ∈ A) → (hv : v ∈ B) →
        (eB.symm ⟨v, hv⟩ - eA.symm ⟨u, hu⟩).val / 2 = j.val →
        pos u + 1 = pos v ∨ pos v + 1 = pos u := by
      intro u v huv hu hv hdiv
      have hvA : v ∉ A := fun h => (hAB_mem v).mp h hv
      simp only [pos, dif_pos hu, dif_neg hvA]
      set i := eA.symm ⟨u, hu⟩
      set r := eB.symm ⟨v, hv⟩
      have hri_lt : (r - i).val < n := ZMod.val_lt (r - i)
      have hri_cases : (r - i).val = 2 * j.val ∨ (r - i).val = 2 * j.val + 1 := by omega
      set t := (i + (j.val : ZMod n)).val
      have ht_lt : t < n := ZMod.val_lt _
      have ht_cast : (t : ZMod n) = i + (j.val : ZMod n) := ZMod.natCast_zmod_val _
      rcases hri_cases with heven | hodd
      · right
        have hri_z : r - i = ((2 * j.val : ℕ) : ZMod n) := by
          rw [← heven, ZMod.natCast_zmod_val]
        have hr_eq : r = i + (j.val : ZMod n) + (j.val : ZMod n) := by
          have : ((2 * j.val : ℕ) : ZMod n) = (j.val : ZMod n) + (j.val : ZMod n) := by
            push_cast; ring
          rw [this] at hri_z
          calc r = (r - i) + i := by ring
            _ = (j.val : ZMod n) + (j.val : ZMod n) + i := by rw [hri_z]
            _ = i + (j.val : ZMod n) + (j.val : ZMod n) := by ring
        have ht_ne : t ≠ 0 := by
          intro ht0
          have hij0 : i + (j.val : ZMod n) = 0 := by
            rw [← ht_cast, ht0]; simp
          have hri_neg : r = -i := by
            calc r = (i + (j.val : ZMod n)) + (j.val : ZMod n) := hr_eq
              _ = 0 + (j.val : ZMod n) := by rw [hij0]
              _ = -i := by
                have := eq_neg_of_add_eq_zero_right hij0
                simpa using this
          have hu_eq : (eA i).1 = u := congrArg Subtype.val (eA.apply_symm_apply ⟨u, hu⟩)
          have hv_eq : (eB (-i)).1 = v := by
            rw [← hri_neg]
            exact congrArg Subtype.val (eB.apply_symm_apply ⟨v, hv⟩)
          exact heAB_not_adj i (by rw [hu_eq, hv_eq]; exact huv)
        have hsub_eq : r - (j.val : ZMod n) - 1 = ((t - 1 : ℕ) : ZMod n) := by
          have : r - (j.val : ZMod n) - 1 = (t : ZMod n) - 1 := by
            rw [hr_eq, ht_cast]; ring
          rw [this, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
        rw [hsub_eq, ZMod.val_natCast_of_lt (by omega : t - 1 < n)]
        omega
      · left
        have hri_z : r - i = ((2 * j.val + 1 : ℕ) : ZMod n) := by
          rw [← hodd, ZMod.natCast_zmod_val]
        have hsub_eq : r - (j.val : ZMod n) - 1 = i + (j.val : ZMod n) := by
          have : ((2 * j.val + 1 : ℕ) : ZMod n) = (j.val : ZMod n) + (j.val : ZMod n) + 1 := by
            push_cast; ring
          rw [this] at hri_z
          calc r - (j.val : ZMod n) - 1 = (r - i) + i - (j.val : ZMod n) - 1 := by ring
            _ = (j.val : ZMod n) + (j.val : ZMod n) + 1 + i - (j.val : ZMod n) - 1 := by rw [hri_z]
            _ = i + (j.val : ZMod n) := by ring
        rw [hsub_eq]
    exact OMA.Proof_LinearArboricityConjecture_R2_H1_R1_H2_R1_H1_R1_H2.isLinearForest_of_pos
      (D j) pos hpos_inj fun u v ⟨huv, hor⟩ => by
        rcases hor with ⟨hu, hv, hdiv⟩ | ⟨hv, hu, hdiv⟩
        · exact hstep u v huv hu hv hdiv
        · exact (hstep v u huv.symm hv hu hdiv).symm
  · intro u v
    constructor
    · intro huv
      rcases hG_bip huv with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · set d := (eB.symm ⟨v, hv⟩ - eA.symm ⟨u, hu⟩).val
        have hd_lt : d < 2 * k + 2 := ZMod.val_lt _
        refine ⟨⟨d / 2, by omega⟩, ⟨huv, Or.inl ⟨hu, hv, rfl⟩⟩, ?_⟩
        intro j ⟨_, hor⟩
        ext
        rcases hor with ⟨_, _, hdiv⟩ | ⟨hvA, _, _⟩
        · exact hdiv.symm
        · exact ((hAB_mem v).mp hvA hv).elim
      · set d := (eB.symm ⟨u, hu⟩ - eA.symm ⟨v, hv⟩).val
        have hd_lt : d < 2 * k + 2 := ZMod.val_lt _
        refine ⟨⟨d / 2, by omega⟩, ⟨huv, Or.inr ⟨hv, hu, rfl⟩⟩, ?_⟩
        intro j ⟨_, hor⟩
        ext
        rcases hor with ⟨huA, _, _⟩ | ⟨_, _, hdiv⟩
        · exact ((hAB_mem u).mp huA hu).elim
        · exact hdiv.symm
    · rintro ⟨j, ⟨huv, _⟩, _⟩
      exact huv
