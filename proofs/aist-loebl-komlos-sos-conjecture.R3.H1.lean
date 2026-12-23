import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R3
import Mathlib

open SimpleGraph Finset

private lemma path_length_eq_dist {V : Type*} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (p : T.Walk u v) (hp : p.IsPath) : p.length = T.dist u v := by
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist u v
  have huniq := (hT.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q.bypass, q.bypass_isPath⟩
  have hpeq : p = q.bypass := congrArg Subtype.val huniq
  have hle1 : T.dist u v ≤ p.length := SimpleGraph.dist_le p
  have hle2 : p.length ≤ T.dist u v := by
    rw [hpeq, ← hq]
    exact Walk.length_bypass_le_length q
  omega

private lemma exists_first_mem {V : Type*} [DecidableEq V] {T : SimpleGraph V} {x r : V}
    (q : T.Walk x r) (S : Set V) (hr : r ∈ S) :
    ∃ (y : V) (hy : y ∈ q.support), y ∈ S ∧
      ∀ z ∈ (q.takeUntil y hy).support, z ∈ S → z = y := by
  classical
  induction q with
  | nil =>
    exact ⟨_, Walk.start_mem_support _, hr, fun z hz _ => by
      simpa using hz⟩
  | @cons u v w huv q' ih =>
    by_cases hu : u ∈ S
    · refine ⟨u, Walk.start_mem_support _, hu, fun z hz _ => ?_⟩
      simpa using hz
    · obtain ⟨y, hy, hyS, hmin⟩ := ih hr
      have huy : u ≠ y := fun h => hu (h ▸ hyS)
      have hy' : y ∈ (Walk.cons huv q').support := List.mem_cons_of_mem u hy
      refine ⟨y, hy', hyS, fun z hz hzS => ?_⟩
      have htake : (Walk.cons huv q').takeUntil y hy' =
          Walk.cons huv (q'.takeUntil y hy) := by
        simp [Walk.takeUntil, huy]
      rw [htake] at hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact False.elim (hu hzS)
      · exact hmin z hz' hzS

private lemma isPath_append_of_inter {V : Type*} {T : SimpleGraph V} {u v w : V}
    {w₁ : T.Walk u v} {w₂ : T.Walk v w} (h₁ : w₁.IsPath) (h₂ : w₂.IsPath)
    (hinter : ∀ z ∈ w₁.support, z ∈ w₂.support → z = v) :
    (w₁.append w₂).IsPath := by
  rw [Walk.isPath_def] at h₁ h₂ ⊢
  have hlast : w₁.support.dropLast ++ [v] = w₁.support := by
    have h := List.dropLast_append_getLast (Walk.support_ne_nil w₁)
    rw [Walk.getLast_support w₁] at h
    exact h
  have hsupp : (w₁.append w₂).support = w₁.support.dropLast ++ w₂.support := by
    have htail : w₂.support = v :: w₂.support.tail := by
      cases w₂ <;> rfl
    rw [Walk.support_append]
    conv_lhs => rw [← hlast]
    rw [List.append_assoc, List.singleton_append, ← htail]
  rw [hsupp, List.nodup_append]
  refine ⟨h₁.sublist (List.dropLast_sublist _), h₂, fun z₁ hz₁ z₂ hz₂ hzeq => ?_⟩
  subst hzeq
  have hz₁' : z₁ ∈ w₁.support := (List.dropLast_sublist _).subset hz₁
  have hzv : z₁ = v := hinter z₁ hz₁' hz₂
  subst hzv
  rw [← hlast, List.nodup_append] at h₁
  exact h₁.2.2 z₁ hz₁ z₁ (List.mem_singleton_self z₁) rfl

private lemma exists_center_dist_le_two {k : ℕ} {T : SimpleGraph (Fin (k + 1))}
    (hT : T.IsTree) (hdiam : T.diam ≤ 4) :
    ∃ r : Fin (k + 1), ∀ x : Fin (k + 1), T.dist r x ≤ 2 := by
  classical
  have hne : (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).Nonempty :=
    ⟨(⟨0, Nat.succ_pos k⟩, ⟨0, Nat.succ_pos k⟩), Finset.mem_univ _⟩
  obtain ⟨⟨a, b⟩, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1)))
      (fun p => T.dist p.1 p.2) hne
  have hd_le_diam : T.dist a b ≤ T.diam := by
    have hed : T.edist a b ≤ T.ediam := SimpleGraph.edist_le_ediam
    have hne_top : T.ediam ≠ ⊤ :=
      T.connected_iff_ediam_ne_top.mp hT.connected
    have hdist_eq : T.dist a b = (T.edist a b).toNat := rfl
    have hdiam_eq : T.diam = T.ediam.toNat := rfl
    rw [hdist_eq, hdiam_eq]
    exact ENat.toNat_le_toNat hed hne_top
  set d := T.dist a b with hd_def
  have hd4 : d ≤ 4 := le_trans hd_le_diam hdiam
  have hmax' : ∀ u v : Fin (k + 1), T.dist u v ≤ d := fun u v =>
    hmax (u, v) (Finset.mem_univ _)
  by_cases hd2 : d ≤ 2
  · exact ⟨a, fun x => le_trans (hmax' a x) hd2⟩
  · have hd3 : 3 ≤ d := by omega
    obtain ⟨p0, _⟩ := hT.connected.exists_walk_length_eq_dist a b
    obtain ⟨p, hp, hplen⟩ : ∃ p : T.Walk a b, p.IsPath ∧ p.length = d :=
      ⟨p0.bypass, p0.bypass_isPath, path_length_eq_dist hT _ p0.bypass_isPath⟩
    cases p with
    | nil =>
      simp at hplen
      omega
    | @cons _ v1 _ h1 p' =>
      cases p' with
      | nil =>
        simp at hplen
        omega
      | @cons _ r _ h2 p_rb =>
        refine ⟨r, fun x => ?_⟩
        let p_full : T.Walk a b := Walk.cons h1 (Walk.cons h2 p_rb)
        let p_ar : T.Walk a r := Walk.cons h1 (Walk.cons h2 Walk.nil)
        have hp_app : p_full = p_ar.append p_rb := rfl
        have hp_full : p_full.IsPath := hp
        have hpar_path : p_ar.IsPath := (hp_app ▸ hp_full).of_append_left
        have hprb_path : p_rb.IsPath := (hp_app ▸ hp_full).of_append_right
        have hpar_len : p_ar.length = 2 := rfl
        have hprb_len : p_rb.length = d - 2 := by
          have hlen : p_full.length = p_ar.length + p_rb.length := by
            rw [hp_app, Walk.length_append]
          change p_full.length = d at hplen
          omega
        have hr_mem : r ∈ p_full.support := by
          rw [hp_app, Walk.support_append]
          exact List.mem_append_left _ (by simp [p_ar])
        obtain ⟨q0, _⟩ := hT.connected.exists_walk_length_eq_dist x r
        let q : T.Walk x r := q0.toPath.1
        have hq : q.IsPath := q0.toPath.2
        obtain ⟨y, hy_q, hy_p, hmin⟩ := exists_first_mem q {v | v ∈ p_full.support} hr_mem
        let q1 : T.Walk x y := q.takeUntil y hy_q
        have hq1_path : q1.IsPath := hq.takeUntil hy_q
        let p1 : T.Walk a y := p_full.takeUntil y hy_p
        let p2 : T.Walk y b := p_full.dropUntil y hy_p
        have hp1_path : p1.IsPath := hp.takeUntil hy_p
        have hp2_path : p2.IsPath := hp.dropUntil hy_p
        have hp12_len : p1.length + p2.length = d := by
          have hspec := Walk.take_spec p_full hy_p
          have hlen := congrArg Walk.length hspec
          rw [Walk.length_append] at hlen
          change p1.length + p2.length = p_full.length at hlen
          change p_full.length = d at hplen
          omega
        have hq1p1 : q1.length + p1.length ≤ d := by
          have hpath : (q1.append p1.reverse).IsPath := by
            refine isPath_append_of_inter hq1_path hp1_path.reverse (fun z hz1 hz2 => ?_)
            rw [Walk.support_reverse, List.mem_reverse] at hz2
            exact hmin z hz1 (Walk.support_takeUntil_subset_support p_full hy_p hz2)
          have hlen := path_length_eq_dist hT _ hpath
          rw [Walk.length_append, Walk.length_reverse] at hlen
          exact hlen.symm ▸ hmax' x a
        have hq1p2 : q1.length + p2.length ≤ d := by
          have hpath : (q1.append p2).IsPath := by
            refine isPath_append_of_inter hq1_path hp2_path (fun z hz1 hz2 => ?_)
            exact hmin z hz1 (Walk.support_dropUntil_subset_support p_full hy_p hz2)
          have hlen := path_length_eq_dist hT _ hpath
          rw [Walk.length_append] at hlen
          exact hlen.symm ▸ hmax' x b
        have htri : T.dist r x ≤ T.dist y r + q1.length := by
          rw [SimpleGraph.dist_comm]
          obtain ⟨wyr, hwyr⟩ := hT.connected.exists_walk_length_eq_dist y r
          have hle := SimpleGraph.dist_le (q1.append wyr)
          rw [Walk.length_append, hwyr] at hle
          omega
        have hy_or : y ∈ p_ar.support ∨ y ∈ p_rb.support := by
          rw [hp_app, Walk.support_append] at hy_p
          rcases List.mem_append.mp hy_p with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_of_mem_tail h)
        rcases hy_or with hy_ar | hy_rb
        · let pay := p_ar.takeUntil y hy_ar
          let pyr := p_ar.dropUntil y hy_ar
          have hpay_eq : pay = p1 :=
            congrArg Subtype.val ((hT.isAcyclic.subsingleton_path a y).elim ⟨pay, hpar_path.takeUntil hy_ar⟩ ⟨p1, hp1_path⟩)
          have hsum : pay.length + pyr.length = 2 := by
            have hspec := congrArg Walk.length (Walk.take_spec p_ar hy_ar)
            rw [Walk.length_append, hpar_len] at hspec
            exact hspec
          have hdyr : T.dist y r ≤ pyr.length := SimpleGraph.dist_le pyr
          rw [hpay_eq] at hsum
          omega
        · let pry := p_rb.takeUntil y hy_rb
          let pyb := p_rb.dropUntil y hy_rb
          have hpyb_eq : pyb = p2 :=
            congrArg Subtype.val ((hT.isAcyclic.subsingleton_path y b).elim ⟨pyb, hprb_path.dropUntil hy_rb⟩ ⟨p2, hp2_path⟩)
          have hsum : pry.length + pyb.length = d - 2 := by
            have hspec := congrArg Walk.length (Walk.take_spec p_rb hy_rb)
            rw [Walk.length_append, hprb_len] at hspec
            exact hspec
          have hdyr : T.dist y r ≤ pry.length := by
            rw [SimpleGraph.dist_comm]
            exact SimpleGraph.dist_le pry
          rw [hpyb_eq] at hsum
          omega

private lemma exists_good_root {n k m t : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hL : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (hmt : m + t ≤ k) (htm : t ≤ m) :
    ∃ v0 : Fin n, m ≤ G.degree v0 ∧
      t ≤ (G.neighborFinset v0 ∩ Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card := by
  set L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  set S : Finset (Fin n) := Finset.univ \ L
  have hLpos : 0 < L.card := by omega
  have hSL : S.card ≤ L.card := by
    have hcard : L.card + S.card = n := by
      have hsub : L ⊆ Finset.univ := Finset.subset_univ L
      have hs : S.card = (Finset.univ : Finset (Fin n)).card - L.card :=
        Finset.card_sdiff_of_subset hsub
      simp only [Finset.card_univ, Fintype.card_fin] at hs
      have hle : L.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ L
      omega
    omega
  by_cases ht0 : t = 0
  · obtain ⟨v0, hv0⟩ := Finset.card_pos.mp hLpos
    have hdeg : k ≤ G.degree v0 := (Finset.mem_filter.mp hv0).2
    exact ⟨v0, by omega, by omega⟩
  · by_contra hno
    push Not at hno
    have hL_bound : ∀ v ∈ L, (G.neighborFinset v ∩ L).card ≤ t - 1 := by
      intro v hv
      have hdeg : m ≤ G.degree v := le_trans (by omega) (Finset.mem_filter.mp hv).2
      have hlt := hno v hdeg
      omega
    have hS_bound : ∀ v ∈ S, (G.neighborFinset v ∩ L).card ≤ m - 1 := by
      intro v _
      by_cases hdeg : m ≤ G.degree v
      · have hlt := hno v hdeg
        omega
      · have hsub : (G.neighborFinset v ∩ L).card ≤ (G.neighborFinset v).card :=
          Finset.card_le_card Finset.inter_subset_left
        rw [SimpleGraph.card_neighborFinset_eq_degree] at hsub
        omega
    have hdouble : ∑ x ∈ L, G.degree x = ∑ v : Fin n, (G.neighborFinset v ∩ L).card := by
      have h1 : ∀ x : Fin n, G.degree x = ∑ v : Fin n, if G.Adj x v then 1 else 0 := by
        intro x
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones]
        rw [← Finset.sum_filter]
        congr 1
        ext v
        simp [SimpleGraph.mem_neighborFinset]
      have h2 : ∀ v : Fin n, (G.neighborFinset v ∩ L).card =
          ∑ x ∈ L, if G.Adj x v then 1 else 0 := by
        intro v
        rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun ⟨hvx, hxL⟩ => ⟨hxL, hvx.symm⟩, fun ⟨hxL, hxv⟩ => ⟨hxv.symm, hxL⟩⟩
      calc ∑ x ∈ L, G.degree x
          = ∑ x ∈ L, ∑ v : Fin n, (if G.Adj x v then 1 else 0) :=
              Finset.sum_congr rfl (fun x _ => h1 x)
        _ = ∑ v : Fin n, ∑ x ∈ L, (if G.Adj x v then 1 else 0) := Finset.sum_comm
        _ = ∑ v : Fin n, (G.neighborFinset v ∩ L).card :=
              Finset.sum_congr rfl (fun v _ => (h2 v).symm)
    have hlower : L.card * k ≤ ∑ x ∈ L, G.degree x := by
      calc L.card * k = ∑ _x ∈ L, k := by simp
        _ ≤ ∑ x ∈ L, G.degree x :=
            Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2)
    have hsplit : ∑ v : Fin n, (G.neighborFinset v ∩ L).card =
        (∑ v ∈ L, (G.neighborFinset v ∩ L).card) +
        (∑ v ∈ S, (G.neighborFinset v ∩ L).card) := by
      have hunion : L ∪ S = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ L)
      have hdisj : Disjoint L S := Finset.disjoint_sdiff
      rw [← hunion, Finset.sum_union hdisj]
    have hupper : ∑ v : Fin n, (G.neighborFinset v ∩ L).card ≤
        L.card * (t - 1) + S.card * (m - 1) := by
      rw [hsplit]
      refine Nat.add_le_add ?_ ?_
      · calc ∑ v ∈ L, (G.neighborFinset v ∩ L).card
            ≤ ∑ _v ∈ L, (t - 1) := Finset.sum_le_sum hL_bound
          _ = L.card * (t - 1) := by simp
      · calc ∑ v ∈ S, (G.neighborFinset v ∩ L).card
            ≤ ∑ _v ∈ S, (m - 1) := Finset.sum_le_sum hS_bound
          _ = S.card * (m - 1) := by simp
    have hupper2 : L.card * (t - 1) + S.card * (m - 1) ≤ L.card * (t - 1 + (m - 1)) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right (m - 1) hSL) _
    have hcomb : L.card * k ≤ L.card * (t - 1 + (m - 1)) :=
      le_trans hlower (by rw [hdouble]; exact le_trans hupper hupper2)
    have hk_le : k ≤ t - 1 + (m - 1) := Nat.le_of_mul_le_mul_left hcomb hLpos
    omega

private lemma exists_inj_of_card_le {α β : Type*} [DecidableEq β] [Nonempty β]
    (A : Finset α) (B : Finset β) (h : A.card ≤ B.card) :
    ∃ f : α → β, (∀ a ∈ A, f a ∈ B) ∧ Set.InjOn f A := by
  classical
  induction A using Finset.induction_on generalizing B with
  | empty =>
    exact ⟨fun _ => Classical.arbitrary β, by simp, by simp⟩
  | @insert a s ha ih =>
    have hBpos : 0 < B.card := by
      rw [Finset.card_insert_of_notMem ha] at h
      omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hBpos
    have hs : s.card ≤ (B.erase b).card := by
      rw [Finset.card_insert_of_notMem ha] at h
      rw [Finset.card_erase_of_mem hb]
      omega
    obtain ⟨f, hfB, hfinj⟩ := ih (B.erase b) hs
    refine ⟨Function.update f a b, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hxs
      · rw [hxa]; simpa using hb
      · have hne : x ≠ a := fun h' => ha (h' ▸ hxs)
        simpa [Function.update_of_ne hne] using Finset.mem_of_mem_erase (hfB x hxs)
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxa | hxs <;>
      rcases Finset.mem_insert.mp hy with hya | hys
      · rw [hxa, hya]
      · have hne : y ≠ a := fun h' => ha (h' ▸ hys)
        rw [hxa, Function.update_self, Function.update_of_ne hne] at hxy
        exact False.elim ((Finset.mem_erase.mp (hfB y hys)).1 hxy.symm)
      · have hne : x ≠ a := fun h' => ha (h' ▸ hxs)
        rw [hya, Function.update_self, Function.update_of_ne hne] at hxy
        exact False.elim ((Finset.mem_erase.mp (hfB x hxs)).1 hxy)
      · have hne1 : x ≠ a := fun h' => ha (h' ▸ hxs)
        have hne2 : y ≠ a := fun h' => ha (h' ▸ hys)
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2] at hxy
        exact hfinj hxs hys hxy

private lemma extend_leaves {n k : ℕ} [Nonempty (Fin n)] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (children : Fin (k + 1) → Finset (Fin (k + 1)))
    (hdisj_children : ∀ u v, u ≠ v → Disjoint (children u) (children v))
    (L_list : List (Fin (k + 1))) (hnd : L_list.Nodup)
    (A : Finset (Fin (k + 1)))
    (hA_disj : ∀ u ∈ L_list, Disjoint A (children u))
    (hA_mem : ∀ u ∈ L_list, u ∈ A)
    (hsum : A.card + (L_list.map (fun u => (children u).card)).sum ≤ k + 1)
    (f : Fin (k + 1) → Fin n) (hfinj : Set.InjOn f A)
    (hdeg : ∀ u ∈ L_list, k ≤ G.degree (f u)) :
    ∃ g : Fin (k + 1) → Fin n,
      (∀ x ∈ A, g x = f x) ∧
      Set.InjOn g ((A ∪ L_list.toFinset.biUnion children : Finset (Fin (k + 1))) : Set (Fin (k + 1))) ∧
      (∀ u ∈ L_list, ∀ w ∈ children u, G.Adj (f u) (g w)) := by
  classical
  induction L_list generalizing A f with
  | nil =>
    exact ⟨f, fun _ _ => rfl, by simpa using hfinj, by simp⟩
  | cons u us ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hu_not_us, hnd_us⟩ := hnd
    have huA : u ∈ A := hA_mem u (by simp)
    have hdisj_u : Disjoint A (children u) := hA_disj u (by simp)
    have hdeg_u : k ≤ G.degree (f u) := hdeg u (by simp)
    set used : Finset (Fin n) := A.image f
    have hfu_used : f u ∈ used := Finset.mem_image_of_mem f huA
    have hfu_not_nb : f u ∉ G.neighborFinset (f u) := fun h =>
      G.loopless.irrefl (f u) ((SimpleGraph.mem_neighborFinset G (f u) (f u)).mp h)
    set avail : Finset (Fin n) := G.neighborFinset (f u) \ used
    have havail_card : (children u).card ≤ avail.card := by
      have hcard_used : used.card = A.card := Finset.card_image_of_injOn hfinj
      have hsub : G.neighborFinset (f u) ∩ used ⊆ used.erase (f u) := by
        intro z hz
        obtain ⟨hzn, hzu⟩ := Finset.mem_inter.mp hz
        exact Finset.mem_erase.mpr ⟨fun h => hfu_not_nb (h ▸ hzn), hzu⟩
      have hinter_le : (G.neighborFinset (f u) ∩ used).card ≤ used.card - 1 := by
        calc (G.neighborFinset (f u) ∩ used).card
            ≤ (used.erase (f u)).card := Finset.card_le_card hsub
          _ = used.card - 1 := Finset.card_erase_of_mem hfu_used
      have hused_pos : 1 ≤ used.card := Finset.card_pos.mpr ⟨f u, hfu_used⟩
      have hsdiff : avail.card + (G.neighborFinset (f u) ∩ used).card =
          (G.neighborFinset (f u)).card :=
        Finset.card_sdiff_add_card_inter (G.neighborFinset (f u)) used
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hsdiff
      simp only [List.map_cons, List.sum_cons] at hsum
      omega
    obtain ⟨h_u, h_u_mem, h_u_inj⟩ := exists_inj_of_card_le (children u) avail havail_card
    let f' : Fin (k + 1) → Fin n := fun x => if x ∈ children u then h_u x else f x
    let A' : Finset (Fin (k + 1)) := A ∪ children u
    have hf'_on_A : ∀ x ∈ A, f' x = f x := by
      intro x hx
      have hxnot : x ∉ children u := Finset.disjoint_left.mp hdisj_u hx
      simp [f', hxnot]
    have hf'_inj : Set.InjOn f' A' := by
      intro x hx y hy hxy
      rcases Finset.mem_union.mp hx with hxA | hxu <;>
      rcases Finset.mem_union.mp hy with hyA | hyu
      · rw [hf'_on_A x hxA, hf'_on_A y hyA] at hxy
        exact hfinj hxA hyA hxy
      · rw [hf'_on_A x hxA] at hxy
        simp only [f', hyu, ↓reduceIte] at hxy
        have hy_av := Finset.mem_sdiff.mp (h_u_mem y hyu)
        exact False.elim (hy_av.2 (hxy ▸ Finset.mem_image_of_mem f hxA))
      · rw [hf'_on_A y hyA] at hxy
        simp only [f', hxu, ↓reduceIte] at hxy
        have hx_av := Finset.mem_sdiff.mp (h_u_mem x hxu)
        exact False.elim (hx_av.2 (hxy.symm ▸ Finset.mem_image_of_mem f hyA))
      · simp only [f', hxu, hyu, ↓reduceIte] at hxy
        exact h_u_inj hxu hyu hxy
    have hA'_disj : ∀ v ∈ us, Disjoint A' (children v) := by
      intro v hv
      refine Finset.disjoint_union_left.mpr ⟨hA_disj v (List.mem_cons_of_mem u hv), ?_⟩
      exact hdisj_children u v (fun h => hu_not_us (h ▸ hv))
    have hA'_mem : ∀ v ∈ us, v ∈ A' := fun v hv =>
      Finset.mem_union_left _ (hA_mem v (List.mem_cons_of_mem u hv))
    have hA'_sum : A'.card + (us.map (fun v => (children v).card)).sum ≤ k + 1 := by
      rw [Finset.card_union_of_disjoint hdisj_u]
      simp only [List.map_cons, List.sum_cons] at hsum
      omega
    have hdeg' : ∀ v ∈ us, k ≤ G.degree (f' v) := by
      intro v hv
      have hvA : v ∈ A := hA_mem v (List.mem_cons_of_mem u hv)
      rw [hf'_on_A v hvA]
      exact hdeg v (List.mem_cons_of_mem u hv)
    obtain ⟨g, hgA', hginj, hgadj⟩ :=
      ih hnd_us A' hA'_disj hA'_mem hA'_sum f' hf'_inj hdeg'
    refine ⟨g, ?_, ?_, ?_⟩
    · intro x hx
      rw [hgA' x (Finset.mem_union_left _ hx), hf'_on_A x hx]
    · have heq_set : (A ∪ (u :: us).toFinset.biUnion children : Finset (Fin (k + 1))) =
          A' ∪ us.toFinset.biUnion children := by
        ext x
        simp only [Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset, List.mem_cons, A']
        constructor
        · rintro (hA | ⟨a, rfl | ha, hxa⟩)
          · exact Or.inl (Or.inl hA)
          · exact Or.inl (Or.inr hxa)
          · exact Or.inr ⟨a, ha, hxa⟩
        · rintro ((hA | hxu) | ⟨a, ha, hxa⟩)
          · exact Or.inl hA
          · exact Or.inr ⟨u, Or.inl rfl, hxu⟩
          · exact Or.inr ⟨a, Or.inr ha, hxa⟩
      rw [heq_set]
      exact hginj
    · intro v hv w hw
      rcases List.mem_cons.mp hv with hvu | hv_us
      · subst hvu
        rw [hgA' w (Finset.mem_union_right _ hw)]
        simp only [f', hw, ↓reduceIte]
        have hmem := (Finset.mem_sdiff.mp (h_u_mem w hw)).1
        exact (SimpleGraph.mem_neighborFinset G (f v) (h_u w)).mp hmem
      · have hvA : v ∈ A := hA_mem v (List.mem_cons_of_mem u hv_us)
        have hfv : f' v = f v := hf'_on_A v hvA
        rw [← hfv]
        exact hgadj v hv_us w hw

theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R3.H1 := by
  classical
  intro n k hn G _ hL T hT hdiam
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r, hr_dist⟩ := exists_center_dist_le_two hT hdiam
  set U : Finset (Fin (k + 1)) := T.neighborFinset r
  set W : Finset (Fin (k + 1)) := Finset.univ.filter fun x => T.dist r x = 2
  set children : Fin (k + 1) → Finset (Fin (k + 1)) := fun u => W.filter fun w => T.Adj u w
  have hdist_cases : ∀ x : Fin (k + 1), x = r ∨ x ∈ U ∨ x ∈ W := by
    intro x
    have hle := hr_dist x
    have h0 : T.dist r x = 0 ∨ T.dist r x = 1 ∨ T.dist r x = 2 := by omega
    rcases h0 with h0 | h1 | h2
    · left
      exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).mp h0).resolve_right
        (not_not.mpr (hT.connected r x)) |>.symm
    · right; left
      exact (SimpleGraph.mem_neighborFinset T r x).mpr (SimpleGraph.dist_eq_one_iff_adj.mp h1)
    · right; right
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, h2⟩
  have hW_parent_exists : ∀ w ∈ W, ∃ u ∈ U, T.Adj u w := by
    intro w hw
    have hd2 : T.dist r w = 2 := (Finset.mem_filter.mp hw).2
    obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist r w
    rw [hd2] at hp
    match p with
    | Walk.cons h1 (Walk.cons h2 Walk.nil) =>
      exact ⟨_, (SimpleGraph.mem_neighborFinset T r _).mpr h1, h2⟩
  have hW_parent_unique : ∀ w ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U, T.Adj u₁ w → T.Adj u₂ w → u₁ = u₂ := by
    intro w hw u₁ hu₁ u₂ hu₂ h₁ h₂
    have hru₁ : T.Adj r u₁ := (SimpleGraph.mem_neighborFinset T r u₁).mp hu₁
    have hru₂ : T.Adj r u₂ := (SimpleGraph.mem_neighborFinset T r u₂).mp hu₂
    have hrw : r ≠ w := by
      intro h
      have hd2 := (Finset.mem_filter.mp hw).2
      subst h
      simp at hd2
    let p₁ : T.Walk r w := Walk.cons hru₁ (Walk.cons h₁ Walk.nil)
    let p₂ : T.Walk r w := Walk.cons hru₂ (Walk.cons h₂ Walk.nil)
    have hp₁ : p₁.IsPath := by
      rw [Walk.isPath_def]
      simp [p₁, hru₁.ne, h₁.ne, hrw]
    have hp₂ : p₂.IsPath := by
      rw [Walk.isPath_def]
      simp [p₂, hru₂.ne, h₂.ne, hrw]
    have heq := congrArg Subtype.val ((hT.isAcyclic.subsingleton_path r w).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩)
    have hsupp := congrArg Walk.support heq
    simp [p₁, p₂] at hsupp
    exact hsupp
  have hno_edge_UU : ∀ u₁ ∈ U, ∀ u₂ ∈ U, ¬ T.Adj u₁ u₂ := by
    intro u₁ hu₁ u₂ hu₂ hadj
    have hru₁ : T.Adj r u₁ := (SimpleGraph.mem_neighborFinset T r u₁).mp hu₁
    have hru₂ : T.Adj r u₂ := (SimpleGraph.mem_neighborFinset T r u₂).mp hu₂
    let p₁ : T.Walk r u₂ := Walk.cons hru₂ Walk.nil
    let p₂ : T.Walk r u₂ := Walk.cons hru₁ (Walk.cons hadj Walk.nil)
    have hp₁ : p₁.IsPath := by rw [Walk.isPath_def]; simp [p₁, hru₂.ne]
    have hp₂ : p₂.IsPath := by rw [Walk.isPath_def]; simp [p₂, hru₁.ne, hadj.ne, hru₂.ne]
    have heq := congrArg Walk.length
      (congrArg Subtype.val ((hT.isAcyclic.subsingleton_path r u₂).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩))
    simp [p₁, p₂] at heq
  have hno_edge_WW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ¬ T.Adj w₁ w₂ := by
    intro w₁ hw₁ w₂ hw₂ hadj
    obtain ⟨u₁, hu₁, hu₁w₁⟩ := hW_parent_exists w₁ hw₁
    obtain ⟨u₂, hu₂, hu₂w₂⟩ := hW_parent_exists w₂ hw₂
    have hru₁ : T.Adj r u₁ := (SimpleGraph.mem_neighborFinset T r u₁).mp hu₁
    have hru₂ : T.Adj r u₂ := (SimpleGraph.mem_neighborFinset T r u₂).mp hu₂
    have hrw₁ : r ≠ w₁ := by
      intro h; have := (Finset.mem_filter.mp hw₁).2; subst h; simp at this
    have hrw₂ : r ≠ w₂ := by
      intro h; have := (Finset.mem_filter.mp hw₂).2; subst h; simp at this
    by_cases hu12 : u₁ = u₂
    · subst hu12
      let p₁ : T.Walk u₁ w₂ := Walk.cons hu₂w₂ Walk.nil
      let p₂ : T.Walk u₁ w₂ := Walk.cons hu₁w₁ (Walk.cons hadj Walk.nil)
      have hp₁ : p₁.IsPath := by rw [Walk.isPath_def]; simp [p₁, hu₂w₂.ne]
      have hp₂ : p₂.IsPath := by rw [Walk.isPath_def]; simp [p₂, hu₁w₁.ne, hadj.ne, hu₂w₂.ne]
      have heq := congrArg Walk.length
        (congrArg Subtype.val ((hT.isAcyclic.subsingleton_path u₁ w₂).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩))
      simp [p₁, p₂] at heq
    · have hu₁w₂ : u₁ ≠ w₂ := by
        intro h
        have hd1 : T.dist r u₁ = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hru₁
        have hd2 : T.dist r w₂ = 2 := (Finset.mem_filter.mp hw₂).2
        rw [h] at hd1; omega
      let p₁ : T.Walk r w₂ := Walk.cons hru₂ (Walk.cons hu₂w₂ Walk.nil)
      let p₂ : T.Walk r w₂ := Walk.cons hru₁ (Walk.cons hu₁w₁ (Walk.cons hadj Walk.nil))
      have hp₁ : p₁.IsPath := by rw [Walk.isPath_def]; simp [p₁, hru₂.ne, hu₂w₂.ne, hrw₂]
      have hp₂ : p₂.IsPath := by
        rw [Walk.isPath_def]
        simp [p₂, hru₁.ne, hu₁w₁.ne, hadj.ne, hrw₁, hrw₂, hu₁w₂]
      have heq := congrArg Walk.length
        (congrArg Subtype.val ((hT.isAcyclic.subsingleton_path r w₂).elim ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩))
      simp [p₁, p₂] at heq
  have hdisj_rU : r ∉ U := fun h =>
    T.loopless.irrefl r ((SimpleGraph.mem_neighborFinset T r r).mp h)
  have hdisj_rW : r ∉ W := by
    intro hrW
    have := (Finset.mem_filter.mp hrW).2
    simp at this
  have hdisj_UW : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    have hd1 : T.dist r x = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr ((SimpleGraph.mem_neighborFinset T r x).mp hxU)
    have hd2 : T.dist r x = 2 := (Finset.mem_filter.mp hxW).2
    omega
  have hW_eq_biUnion : W = U.biUnion children := by
    ext w
    simp only [Finset.mem_biUnion, children, Finset.mem_filter]
    constructor
    · intro hw
      obtain ⟨u, hu, huw⟩ := hW_parent_exists w hw
      exact ⟨u, hu, hw, huw⟩
    · rintro ⟨_, _, hw, _⟩
      exact hw
  have hdisj_children_U : Set.PairwiseDisjoint (U : Set (Fin (k + 1))) children := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    have hw₁' := Finset.mem_filter.mp hw₁
    have hw₂' := Finset.mem_filter.mp hw₂
    exact hne (hW_parent_unique w hw₁'.1 u₁ hu₁ u₂ hu₂ hw₁'.2 hw₂'.2)
  have hcard_total : 1 + U.card + ∑ u ∈ U, (children u).card = k + 1 := by
    have huniv : (Finset.univ : Finset (Fin (k + 1))) = insert r (U ∪ W) := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, true_iff]
      exact hdist_cases x
    have h1 : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := by simp
    rw [huniv, Finset.card_insert_of_notMem (by simp [hdisj_rU, hdisj_rW]),
        Finset.card_union_of_disjoint hdisj_UW, hW_eq_biUnion,
        Finset.card_biUnion hdisj_children_U] at h1
    omega
  set U1 : Finset (Fin (k + 1)) := U.filter fun u => 0 < (children u).card
  set U0 : Finset (Fin (k + 1)) := U.filter fun u => (children u).card = 0
  have hU1_sub : U1 ⊆ U := Finset.filter_subset _ U
  have hU0_sub : U0 ⊆ U := Finset.filter_subset _ U
  have hU_disj : Disjoint U1 U0 := by
    rw [Finset.disjoint_left]
    intro u hu1 hu0
    have h1 := (Finset.mem_filter.mp hu1).2
    have h0 := (Finset.mem_filter.mp hu0).2
    omega
  have hU_union : U1 ∪ U0 = U := by
    ext u
    simp only [Finset.mem_union, U1, U0, Finset.mem_filter]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      by_cases hc : (children u).card = 0
      · exact Or.inr ⟨hu, hc⟩
      · exact Or.inl ⟨hu, Nat.pos_of_ne_zero hc⟩
  have hU_card : U1.card + U0.card = U.card := by
    rw [← Finset.card_union_of_disjoint hU_disj, hU_union]
  have hU1_le_sum : U1.card ≤ ∑ u ∈ U, (children u).card := by
    calc U1.card = ∑ _u ∈ U1, 1 := by simp
      _ ≤ ∑ u ∈ U1, (children u).card :=
          Finset.sum_le_sum (fun u hu => (Finset.mem_filter.mp hu).2)
      _ ≤ ∑ u ∈ U, (children u).card :=
          Finset.sum_le_sum_of_subset hU1_sub
  have hmt : U.card + U1.card ≤ k := by omega
  have htm : U1.card ≤ U.card := Finset.card_le_card hU1_sub
  obtain ⟨v0, hv0_deg, hv0_L⟩ := exists_good_root hn G hL hmt htm
  set L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
  obtain ⟨f1, hf1_mem, hf1_inj⟩ := exists_inj_of_card_le U1 (G.neighborFinset v0 ∩ L) hv0_L
  have hU0_le : U0.card ≤ (G.neighborFinset v0 \ U1.image f1).card := by
    have himg_sub : U1.image f1 ⊆ G.neighborFinset v0 := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_inter.mp (hf1_mem u hu)).1
    rw [Finset.card_sdiff_of_subset himg_sub, Finset.card_image_of_injOn hf1_inj,
        SimpleGraph.card_neighborFinset_eq_degree]
    omega
  obtain ⟨f0, hf0_mem, hf0_inj⟩ :=
    exists_inj_of_card_le U0 (G.neighborFinset v0 \ U1.image f1) hU0_le
  let f_base : Fin (k + 1) → Fin n := fun x =>
    if x = r then v0 else if x ∈ U1 then f1 x else f0 x
  set A0 : Finset (Fin (k + 1)) := insert r U
  have hf_base_r : f_base r = v0 := by simp [f_base]
  have hf_base_U1 : ∀ u ∈ U1, f_base u = f1 u := by
    intro u hu
    have hur : u ≠ r := fun h => hdisj_rU (h ▸ hU1_sub hu)
    simp [f_base, hur, hu]
  have hf_base_U0 : ∀ u ∈ U0, f_base u = f0 u := by
    intro u hu
    have hur : u ≠ r := fun h => hdisj_rU (h ▸ hU0_sub hu)
    have hu1 : u ∉ U1 := Finset.disjoint_right.mp hU_disj hu
    simp [f_base, hur, hu1]
  have hf_base_adj_r : ∀ u ∈ U, G.Adj v0 (f_base u) := by
    intro u hu
    rw [← hU_union] at hu
    rcases Finset.mem_union.mp hu with hu1 | hu0
    · rw [hf_base_U1 u hu1]
      exact (SimpleGraph.mem_neighborFinset G v0 _).mp (Finset.mem_inter.mp (hf1_mem u hu1)).1
    · rw [hf_base_U0 u hu0]
      exact (SimpleGraph.mem_neighborFinset G v0 _).mp (Finset.mem_sdiff.mp (hf0_mem u hu0)).1
  have hf_base_inj : Set.InjOn f_base A0 := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hxU <;>
    rcases Finset.mem_insert.mp hy with rfl | hyU
    · rfl
    · rw [hf_base_r] at hxy
      exact False.elim ((hf_base_adj_r y hyU).ne hxy)
    · rw [hf_base_r] at hxy
      exact False.elim ((hf_base_adj_r x hxU).ne hxy.symm)
    · rw [← hU_union] at hxU hyU
      rcases Finset.mem_union.mp hxU with hx1 | hx0 <;>
      rcases Finset.mem_union.mp hyU with hy1 | hy0
      · rw [hf_base_U1 x hx1, hf_base_U1 y hy1] at hxy
        exact hf1_inj hx1 hy1 hxy
      · rw [hf_base_U1 x hx1, hf_base_U0 y hy0] at hxy
        have hy_s := Finset.mem_sdiff.mp (hf0_mem y hy0)
        exact False.elim (hy_s.2 (hxy ▸ Finset.mem_image_of_mem f1 hx1))
      · rw [hf_base_U0 x hx0, hf_base_U1 y hy1] at hxy
        have hx_s := Finset.mem_sdiff.mp (hf0_mem x hx0)
        exact False.elim (hx_s.2 (hxy.symm ▸ Finset.mem_image_of_mem f1 hy1))
      · rw [hf_base_U0 x hx0, hf_base_U0 y hy0] at hxy
        exact hf0_inj hx0 hy0 hxy
  let L_list : List (Fin (k + 1)) := U1.toList
  have hL_nd : L_list.Nodup := Finset.nodup_toList U1
  have hL_toFinset : L_list.toFinset = U1 := Finset.toList_toFinset U1
  have hchildren_disj_all : ∀ u ∈ U1, ∀ v ∈ U1, u ≠ v → Disjoint (children u) (children v) :=
    fun u hu v hv hne => hdisj_children_U (hU1_sub hu) (hU1_sub hv) hne
  let children1 : Fin (k + 1) → Finset (Fin (k + 1)) := fun u =>
    if u ∈ U1 then children u else ∅
  have hchildren1_disj : ∀ u v, u ≠ v → Disjoint (children1 u) (children1 v) := by
    intro u v hne
    by_cases hu : u ∈ U1 <;> by_cases hv : v ∈ U1
    · simp only [children1, hu, hv, ↓reduceIte]
      exact hchildren_disj_all u hu v hv hne
    · simp [children1, hv]
    · simp [children1, hu]
    · simp [children1, hu]
  have hA0_disj : ∀ u ∈ L_list, Disjoint A0 (children1 u) := by
    intro u hu
    have hu1 : u ∈ U1 := Finset.mem_toList.mp hu
    simp only [children1, hu1, ↓reduceIte]
    rw [Finset.disjoint_left]
    intro x hxA hxc
    have hxW : x ∈ W := (Finset.mem_filter.mp hxc).1
    rcases Finset.mem_insert.mp hxA with rfl | hxU
    · exact hdisj_rW hxW
    · exact Finset.disjoint_left.mp hdisj_UW hxU hxW
  have hA0_mem : ∀ u ∈ L_list, u ∈ A0 := fun u hu =>
    Finset.mem_insert_of_mem (hU1_sub (Finset.mem_toList.mp hu))
  have hA0_sum : A0.card + (L_list.map (fun u => (children1 u).card)).sum ≤ k + 1 := by
    have hA0_card : A0.card = 1 + U.card := by
      rw [Finset.card_insert_of_notMem hdisj_rU]; omega
    have hlist_sum : (L_list.map (fun u => (children1 u).card)).sum =
        ∑ u ∈ U1, (children u).card := by
      rw [← hL_toFinset, List.sum_toFinset _ hL_nd]
      congr 1
      refine List.map_congr_left (fun u hu => ?_)
      have hu1 : u ∈ U1 := Finset.mem_toList.mp hu
      simp [children1, hu1]
    have hsum_U1 : ∑ u ∈ U1, (children u).card ≤ ∑ u ∈ U, (children u).card :=
      Finset.sum_le_sum_of_subset hU1_sub
    omega
  have hdeg_L : ∀ u ∈ L_list, k ≤ G.degree (f_base u) := by
    intro u hu
    have hu1 : u ∈ U1 := Finset.mem_toList.mp hu
    rw [hf_base_U1 u hu1]
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hf1_mem u hu1)).2).2
  obtain ⟨g, hgA0, hginj, hgadj⟩ :=
    extend_leaves G children1 hchildren1_disj L_list hL_nd A0 hA0_disj hA0_mem hA0_sum
      f_base hf_base_inj hdeg_L
  have hdom : A0 ∪ L_list.toFinset.biUnion children1 = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, hL_toFinset, Finset.mem_univ, iff_true]
    rcases hdist_cases x with hxr | hxU | hxW
    · exact Or.inl (hxr ▸ Finset.mem_insert_self r U)
    · exact Or.inl (Finset.mem_insert_of_mem hxU)
    · right
      obtain ⟨u, hu, hux⟩ := hW_parent_exists x hxW
      have hxc : x ∈ children u := Finset.mem_filter.mpr ⟨hxW, hux⟩
      have hu1 : u ∈ U1 := Finset.mem_filter.mpr ⟨hu, Finset.card_pos.mpr ⟨x, hxc⟩⟩
      exact ⟨u, hu1, by simp [children1, hu1, hxc]⟩
  have hginj_all : Function.Injective g := by
    intro x y hxy
    have hx : x ∈ (A0 ∪ L_list.toFinset.biUnion children1 : Finset (Fin (k + 1))) := by
      rw [hdom]; exact Finset.mem_univ x
    have hy : y ∈ (A0 ∪ L_list.toFinset.biUnion children1 : Finset (Fin (k + 1))) := by
      rw [hdom]; exact Finset.mem_univ y
    exact hginj hx hy hxy
  have hg_hom : ∀ {x y : Fin (k + 1)}, T.Adj x y → G.Adj (g x) (g y) := by
    have hdir : ∀ x y : Fin (k + 1), T.Adj x y →
        (x = r ∧ y ∈ U) ∨ (y = r ∧ x ∈ U) ∨
        (x ∈ U ∧ y ∈ W) ∨ (y ∈ U ∧ x ∈ W) := by
      intro x y hxy
      rcases hdist_cases x with hxr | hxU | hxW <;>
      rcases hdist_cases y with hyr | hyU | hyW
      · rw [hxr, hyr] at hxy
        exact False.elim (T.loopless.irrefl r hxy)
      · exact Or.inl ⟨hxr, hyU⟩
      · have hd1 : T.dist r y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hxr ▸ hxy)
        have hd2 : T.dist r y = 2 := (Finset.mem_filter.mp hyW).2
        omega
      · exact Or.inr (Or.inl ⟨hyr, hxU⟩)
      · exact False.elim (hno_edge_UU x hxU y hyU hxy)
      · exact Or.inr (Or.inr (Or.inl ⟨hxU, hyW⟩))
      · have hd1 : T.dist r x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (hyr ▸ hxy.symm)
        have hd2 : T.dist r x = 2 := (Finset.mem_filter.mp hxW).2
        omega
      · exact Or.inr (Or.inr (Or.inr ⟨hyU, hxW⟩))
      · exact False.elim (hno_edge_WW x hxW y hyW hxy)
    intro x y hxy
    rcases hdir x y hxy with ⟨hxr, hyU⟩ | ⟨hyr, hxU⟩ | ⟨hxU, hyW⟩ | ⟨hyU, hxW⟩
    · rw [hxr, hgA0 r (Finset.mem_insert_self r U), hgA0 y (Finset.mem_insert_of_mem hyU), hf_base_r]
      exact hf_base_adj_r y hyU
    · rw [hyr, hgA0 x (Finset.mem_insert_of_mem hxU), hgA0 r (Finset.mem_insert_self r U), hf_base_r]
      exact (hf_base_adj_r x hxU).symm
    · have hyc : y ∈ children x := Finset.mem_filter.mpr ⟨hyW, hxy⟩
      have hx1 : x ∈ U1 := Finset.mem_filter.mpr ⟨hxU, Finset.card_pos.mpr ⟨y, hyc⟩⟩
      rw [hgA0 x (Finset.mem_insert_of_mem hxU)]
      exact hgadj x (Finset.mem_toList.mpr hx1) y (by simp [children1, hx1, hyc])
    · have hxc : x ∈ children y := Finset.mem_filter.mpr ⟨hxW, hxy.symm⟩
      have hy1 : y ∈ U1 := Finset.mem_filter.mpr ⟨hyU, Finset.card_pos.mpr ⟨x, hxc⟩⟩
      rw [hgA0 y (Finset.mem_insert_of_mem hyU)]
      exact (hgadj y (Finset.mem_toList.mpr hy1) x (by simp [children1, hy1, hxc])).symm
  exact ⟨SimpleGraph.Copy.mk ⟨g, hg_hom⟩ hginj_all⟩
