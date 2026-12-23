import OMAReductions.R_aist_loebl_komlos_sos_conjecture_R3
import Mathlib

/-
# Loebl-Komlos-Sos Conjecture for Trees of Diameter at Most 5 (Piguet-Stein 2008)

We formalize Theorem 2 of Piguet and Stein (arXiv:0712.3382 / Electron. J. Combin. 15, 2008, R106):
if a finite graph `G` on `n ≥ 1` vertices has at least `n / 2` vertices of degree at least `k`,
then every tree `T` on `k + 1` vertices with diameter at most `5` embeds as a subgraph of `G`.
-/

namespace OMA.PiguetStein5

open Classical SimpleGraph Finset

/- ### Basic tree distance and central edge decomposition -/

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
  induction q with
  | nil =>
    exact ⟨_, Walk.start_mem_support _, hr, fun z hz _ => by simpa using hz⟩
  | @cons u v w huv q' ih =>
    by_cases hu : u ∈ S
    · exact ⟨u, Walk.start_mem_support _, hu, fun z hz _ => by simpa using hz⟩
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

private lemma tree_dist_adj_diff {V : Type*} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) (x : V) :
    T.dist v x = T.dist u x + 1 ∨ T.dist u x = T.dist v x + 1 := by
  obtain ⟨q0, _⟩ := hT.connected.exists_walk_length_eq_dist u x
  let p : T.Walk u x := q0.toPath.1
  have hp : p.IsPath := q0.toPath.2
  have hplen : p.length = T.dist u x := path_length_eq_dist hT p hp
  by_cases hv : v ∈ p.support
  · right
    have hdrop : (p.dropUntil v hv).IsPath := hp.dropUntil hv
    have htake : (p.takeUntil v hv).IsPath := hp.takeUntil hv
    have hspec := Walk.take_spec p hv
    have hlen_app := congrArg Walk.length hspec
    rw [Walk.length_append] at hlen_app
    have h1 : (p.takeUntil v hv).length = 1 := by
      have huv_path : (Walk.cons huv Walk.nil).IsPath := by
        rw [Walk.isPath_def]
        simp [T.ne_of_adj huv]
      have huniq := (hT.isAcyclic.subsingleton_path u v).elim
        ⟨p.takeUntil v hv, htake⟩ ⟨Walk.cons huv Walk.nil, huv_path⟩
      have heq : p.takeUntil v hv = Walk.cons huv Walk.nil := congrArg Subtype.val huniq
      simp [heq]
    have h2 : (p.dropUntil v hv).length = T.dist v x := path_length_eq_dist hT _ hdrop
    omega
  · left
    have hcons : (Walk.cons huv.symm p).IsPath := by
      rw [Walk.isPath_def]
      exact List.nodup_cons.mpr ⟨hv, hp.support_nodup⟩
    have hlen := path_length_eq_dist hT _ hcons
    simp only [Walk.length_cons] at hlen
    omega

private lemma tree_unique_parent {V : Type*} [DecidableEq V] {T : SimpleGraph V} (hT : T.IsTree)
    {r x p1 p2 : V} (h1 : T.Adj x p1) (h2 : T.Adj x p2)
    (hd1 : T.dist r p1 < T.dist r x) (hd2 : T.dist r p2 < T.dist r x) : p1 = p2 := by
  obtain ⟨w1, hw1⟩ := hT.connected.exists_walk_length_eq_dist p1 r
  obtain ⟨w2, hw2⟩ := hT.connected.exists_walk_length_eq_dist p2 r
  have hd_eq1 : T.dist r x = T.dist r p1 + 1 := by
    have := tree_dist_adj_diff hT h1 r
    rw [SimpleGraph.dist_comm (u := x) (v := r), SimpleGraph.dist_comm (u := p1) (v := r)] at this
    omega
  have hd_eq2 : T.dist r x = T.dist r p2 + 1 := by
    have := tree_dist_adj_diff hT h2 r
    rw [SimpleGraph.dist_comm (u := x) (v := r), SimpleGraph.dist_comm (u := p2) (v := r)] at this
    omega
  have hlen1 : (Walk.cons h1 w1).length = T.dist x r := by
    simp only [Walk.length_cons, hw1]
    rw [SimpleGraph.dist_comm (u := x) (v := r), SimpleGraph.dist_comm (u := p1) (v := r)]
    omega
  have hlen2 : (Walk.cons h2 w2).length = T.dist x r := by
    simp only [Walk.length_cons, hw2]
    rw [SimpleGraph.dist_comm (u := x) (v := r), SimpleGraph.dist_comm (u := p2) (v := r)]
    omega
  have hpath1 : (Walk.cons h1 w1.bypass).IsPath := by
    rw [Walk.isPath_def]
    refine List.nodup_cons.mpr ⟨?_, w1.bypass_isPath.support_nodup⟩
    intro hx
    have hle1 : T.dist x r ≤ (w1.bypass.dropUntil x hx).length := SimpleGraph.dist_le _
    have hle2 : (w1.bypass.dropUntil x hx).length ≤ w1.bypass.length := Walk.length_dropUntil_le_length _ hx
    have hle3 : w1.bypass.length ≤ w1.length := Walk.length_bypass_le_length w1
    rw [SimpleGraph.dist_comm (u := x) (v := r)] at hle1
    rw [hw1, SimpleGraph.dist_comm (u := p1) (v := r)] at hle3
    omega
  have hpath2 : (Walk.cons h2 w2.bypass).IsPath := by
    rw [Walk.isPath_def]
    refine List.nodup_cons.mpr ⟨?_, w2.bypass_isPath.support_nodup⟩
    intro hx
    have hle1 : T.dist x r ≤ (w2.bypass.dropUntil x hx).length := SimpleGraph.dist_le _
    have hle2 : (w2.bypass.dropUntil x hx).length ≤ w2.bypass.length := Walk.length_dropUntil_le_length _ hx
    have hle3 : w2.bypass.length ≤ w2.length := Walk.length_bypass_le_length w2
    rw [SimpleGraph.dist_comm (u := x) (v := r)] at hle1
    rw [hw2, SimpleGraph.dist_comm (u := p2) (v := r)] at hle3
    omega
  have huniq := (hT.isAcyclic.subsingleton_path x r).elim
    ⟨Walk.cons h1 w1.bypass, hpath1⟩ ⟨Walk.cons h2 w2.bypass, hpath2⟩
  simpa using congrArg (fun w : {w : T.Walk x r // w.IsPath} => w.1.snd) huniq

private lemma exists_central_edge {k : ℕ} (hk : 1 ≤ k) {T : SimpleGraph (Fin (k + 1))}
    (hT : T.IsTree) (hdiam : ∀ u v : Fin (k + 1), T.dist u v ≤ 5) :
    ∃ r1 r2 : Fin (k + 1), T.Adj r1 r2 ∧
      ∀ x : Fin (k + 1), T.dist r1 x ≤ 2 ∨ T.dist r2 x ≤ 2 := by
  have hne : (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).Nonempty :=
    ⟨(⟨0, Nat.succ_pos k⟩, ⟨0, Nat.succ_pos k⟩), Finset.mem_univ _⟩
  obtain ⟨⟨a, b⟩, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1)))
      (fun p => T.dist p.1 p.2) hne
  set d := T.dist a b with hd_def
  have hd5 : d ≤ 5 := hdiam a b
  have hmax' : ∀ u v : Fin (k + 1), T.dist u v ≤ d := fun u v =>
    hmax (u, v) (Finset.mem_univ _)
  have hex_adj : ∀ r : Fin (k + 1), ∃ r', T.Adj r r' := by
    intro r
    have hex_ne : ∃ u : Fin (k + 1), u ≠ r := by
      by_cases h0 : r = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by subst h0; intro heq; exact absurd (congrArg Fin.val heq) (by simp)⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    obtain ⟨u, hur⟩ := hex_ne
    obtain ⟨w, _⟩ := hT.connected.exists_walk_length_eq_dist r u
    cases w with
    | nil => exact (hur rfl).elim
    | cons hadj _ => exact ⟨_, hadj⟩
  by_cases hd2 : d ≤ 2
  · obtain ⟨r2, hr12⟩ := hex_adj a
    exact ⟨a, r2, hr12, fun x => Or.inl (le_trans (hmax' a x) hd2)⟩
  · have hd3 : 3 ≤ d := by omega
    obtain ⟨p0, _⟩ := hT.connected.exists_walk_length_eq_dist a b
    obtain ⟨p, hp, hplen⟩ : ∃ p : T.Walk a b, p.IsPath ∧ p.length = d :=
      ⟨p0.bypass, p0.bypass_isPath, path_length_eq_dist hT _ p0.bypass_isPath⟩
    cases p with
    | nil => simp at hplen; omega
    | @cons _ v1 _ h1 p' =>
      cases p' with
      | nil => simp at hplen; omega
      | @cons _ r1 _ h2 p'' =>
        cases p'' with
        | nil => simp at hplen; omega
        | @cons _ r2 _ h3 p_r2b =>
          refine ⟨r1, r2, h3, fun x => ?_⟩
          let p_full : T.Walk a b := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 p_r2b))
          let p_ar1 : T.Walk a r1 := Walk.cons h1 (Walk.cons h2 Walk.nil)
          let p_r1b : T.Walk r1 b := Walk.cons h3 p_r2b
          have hp_app : p_full = p_ar1.append p_r1b := rfl
          have hp_full : p_full.IsPath := hp
          have hpar1_path : p_ar1.IsPath := (hp_app ▸ hp_full).of_append_left
          have hpr1b_path : p_r1b.IsPath := (hp_app ▸ hp_full).of_append_right
          have hpr2b_path : p_r2b.IsPath := hpr1b_path.of_cons
          have hr1_mem : r1 ∈ p_full.support := by
            rw [hp_app, Walk.support_append]
            exact List.mem_append_left _ (by simp [p_ar1])
          obtain ⟨q0, _⟩ := hT.connected.exists_walk_length_eq_dist x r1
          let q : T.Walk x r1 := q0.toPath.1
          have hq : q.IsPath := q0.toPath.2
          obtain ⟨y, hy_q, hy_p, hmin⟩ := exists_first_mem q {v | v ∈ p_full.support} hr1_mem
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
          have htri : ∀ r : Fin (k + 1), T.dist r x ≤ T.dist y r + q1.length := by
            intro r
            rw [SimpleGraph.dist_comm]
            obtain ⟨wyr, hwyr⟩ := hT.connected.exists_walk_length_eq_dist y r
            have hle := SimpleGraph.dist_le (q1.append wyr)
            rw [Walk.length_append, hwyr] at hle
            omega
          have hy_or : y ∈ p_ar1.support ∨ y ∈ p_r2b.support := by
            have hsupp : p_full.support = a :: v1 :: r1 :: p_r2b.support := rfl
            rw [hsupp] at hy_p
            simp only [List.mem_cons] at hy_p
            rcases hy_p with rfl | rfl | rfl | hy2
            · exact Or.inl (by simp [p_ar1])
            · exact Or.inl (by simp [p_ar1])
            · exact Or.inl (by simp [p_ar1])
            · exact Or.inr hy2
          rcases hy_or with hy1 | hy2
          · left
            have hdyr1 : T.dist y r1 + p1.length = 2 := by
              have hlen1 : p1.length = T.dist a y := path_length_eq_dist hT p1 hp1_path
              have ht := path_length_eq_dist hT (p_ar1.takeUntil y hy1) (hpar1_path.takeUntil hy1)
              have hd := path_length_eq_dist hT (p_ar1.dropUntil y hy1) (hpar1_path.dropUntil hy1)
              have hspec := congrArg Walk.length (Walk.take_spec p_ar1 hy1)
              rw [Walk.length_append] at hspec
              change (p_ar1.takeUntil y hy1).length + (p_ar1.dropUntil y hy1).length = 2 at hspec
              omega
            have := htri r1
            omega
          · right
            have hpr2b_len : p_r2b.length = d - 3 := by
              change p_full.length = d at hplen
              have : p_full.length = 3 + p_r2b.length := by simp [p_full]; omega
              omega
            have hdyr2 : T.dist r2 y + p2.length = d - 3 := by
              have hlen2 : p2.length = T.dist y b := path_length_eq_dist hT p2 hp2_path
              have ht := path_length_eq_dist hT (p_r2b.takeUntil y hy2) (hpr2b_path.takeUntil hy2)
              have hd := path_length_eq_dist hT (p_r2b.dropUntil y hy2) (hpr2b_path.dropUntil hy2)
              have hspec := congrArg Walk.length (Walk.take_spec p_r2b hy2)
              rw [Walk.length_append] at hspec
              omega
            have := htri r2
            rw [SimpleGraph.dist_comm] at hdyr2
            omega

/- ### Greedy embedding primitives -/

private lemma greedy_extend_leaves {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {T : SimpleGraph (Fin (k + 1))}
    (U : Finset (Fin (k + 1))) (φ : Fin (k + 1) → Fin n)
    (hinj : Set.InjOn φ U)
    (hadj : ∀ x ∈ U, ∀ y ∈ U, T.Adj x y → G.Adj (φ x) (φ y))
    (hleaf : ∀ x ∉ U, ∃ p ∈ U, T.Adj x p ∧ (∀ y, T.Adj x y → y = p) ∧ k ≤ G.degree (φ p)) :
    Nonempty (T.Copy G) := by
  suffices h : ∀ m (U : Finset (Fin (k + 1))) (φ : Fin (k + 1) → Fin n),
      (Finset.univ \ U).card = m →
      Set.InjOn φ U →
      (∀ x ∈ U, ∀ y ∈ U, T.Adj x y → G.Adj (φ x) (φ y)) →
      (∀ x ∉ U, ∃ p ∈ U, T.Adj x p ∧ (∀ y, T.Adj x y → y = p) ∧ k ≤ G.degree (φ p)) →
      Nonempty (T.Copy G) by
    exact h (Finset.univ \ U).card U φ rfl hinj hadj hleaf
  intro m
  induction m with
  | zero =>
    intro U φ hcard hinj hadj _
    have hU : U = Finset.univ := by
      have hs := Finset.card_sdiff_of_subset (Finset.subset_univ U)
      have hle : U.card ≤ k + 1 := by simpa using Finset.card_le_univ U
      rw [hcard] at hs
      exact Finset.eq_univ_of_card U (by simp at hs ⊢; omega)
    have hinj' : Function.Injective φ := fun a b hab => hinj (by simp [hU]) (by simp [hU]) hab
    have hadj' : ∀ {a b}, T.Adj a b → G.Adj (φ a) (φ b) := fun h =>
      hadj _ (by simp [hU]) _ (by simp [hU]) h
    exact ⟨SimpleGraph.Copy.mk ⟨φ, hadj'⟩ hinj'⟩
  | succ m ih =>
    intro U φ hcard hinj hadj hleaf
    have hne : (Finset.univ \ U).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hne
    have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
    obtain ⟨p, hpU, hxp, huniq, hdegp⟩ := hleaf x hxU
    have hUcard : U.card ≤ k := by
      have hs := Finset.card_sdiff_of_subset (Finset.subset_univ U)
      simp at hs
      omega
    have hfree : (G.neighborFinset (φ p) \ U.image φ).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : G.neighborFinset (φ p) ∩ U.image φ ⊆ (U.image φ).erase (φ p) := by
        intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        exact Finset.mem_erase.mpr ⟨G.ne_of_adj hw.1.symm, hw.2⟩
      have hfp_mem : φ p ∈ U.image φ := Finset.mem_image_of_mem φ hpU
      have hinter_le : (G.neighborFinset (φ p) ∩ U.image φ).card ≤ U.card - 1 := by
        calc (G.neighborFinset (φ p) ∩ U.image φ).card
            ≤ ((U.image φ).erase (φ p)).card := Finset.card_le_card hsub
          _ = (U.image φ).card - 1 := Finset.card_erase_of_mem hfp_mem
          _ ≤ U.card - 1 := Nat.sub_le_sub_right Finset.card_image_le 1
      have hsd := Finset.card_sdiff_add_card_inter (G.neighborFinset (φ p)) (U.image φ)
      have hdeg_eq : (G.neighborFinset (φ p)).card = G.degree (φ p) := rfl
      have hUpos : 1 ≤ U.card := Finset.card_pos.mpr ⟨p, hpU⟩
      omega
    obtain ⟨w, hw⟩ := hfree
    rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
    obtain ⟨hfpw, hwnU⟩ := hw
    let φ' : Fin (k + 1) → Fin n := Function.update φ x w
    have hφ'_eq : ∀ z, z ≠ x → φ' z = φ z := fun z hz => Function.update_of_ne hz w φ
    have hφ'_x : φ' x = w := Function.update_self x w φ
    refine ih (insert x U) φ' ?_ ?_ ?_ ?_
    · have hsub : Finset.univ \ insert x U = (Finset.univ \ U).erase x := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase]; tauto
      rw [hsub, Finset.card_erase_of_mem hx, hcard]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with hax | haU <;> rcases hb with hbx | hbU
      · exact hax.trans hbx.symm
      · exfalso
        have hne : b ≠ x := fun h => hxU (h ▸ hbU)
        rw [hax, hφ'_x, hφ'_eq b hne] at hab
        exact hwnU (hab ▸ Finset.mem_image_of_mem φ hbU)
      · exfalso
        have hne : a ≠ x := fun h => hxU (h ▸ haU)
        rw [hbx, hφ'_x, hφ'_eq a hne] at hab
        exact hwnU (hab.symm ▸ Finset.mem_image_of_mem φ haU)
      · have hne1 : a ≠ x := fun h => hxU (h ▸ haU)
        have hne2 : b ≠ x := fun h => hxU (h ▸ hbU)
        rw [hφ'_eq a hne1, hφ'_eq b hne2] at hab
        exact hinj haU hbU hab
    · intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with hax | haU <;> rcases hb with hbx | hbU
      · exact (T.ne_of_adj hab (hax.trans hbx.symm)).elim
      · have hbp : b = p := huniq b (hax ▸ hab)
        subst hbp
        have hpx : b ≠ x := fun h => hxU (h ▸ hpU)
        rw [hax, hφ'_x, hφ'_eq b hpx]
        exact hfpw.symm
      · have hap : a = p := huniq a (hbx ▸ hab.symm)
        subst hap
        have hpx : a ≠ x := fun h => hxU (h ▸ hpU)
        rw [hbx, hφ'_x, hφ'_eq a hpx]
        exact hfpw
      · have hne1 : a ≠ x := fun h => hxU (h ▸ haU)
        have hne2 : b ≠ x := fun h => hxU (h ▸ hbU)
        rw [hφ'_eq a hne1, hφ'_eq b hne2]
        exact hadj a haU b hbU hab
    · intro z hz
      have hzx : z ≠ x := fun h => hz (h ▸ Finset.mem_insert_self x U)
      have hzU : z ∉ U := fun h => hz (Finset.mem_insert_of_mem h)
      obtain ⟨pz, hpzU, hzpz, huniqz, hdegpz⟩ := hleaf z hzU
      have hpzx : pz ≠ x := fun h => hxU (h ▸ hpzU)
      exact ⟨pz, Finset.mem_insert_of_mem hpzU, hzpz, huniqz, by rw [hφ'_eq pz hpzx]; exact hdegpz⟩

private lemma greedy_all_high_degree {n k : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, k ≤ G.degree v)
    {T : SimpleGraph (Fin (k + 1))} (hT : T.IsTree) :
    Nonempty (T.Copy G) := by
  let r0 : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  let g0 : Fin n := ⟨0, by omega⟩
  suffices h : ∀ m ≤ k, ∃ (U : Finset (Fin (k + 1))) (φ : Fin (k + 1) → Fin n),
      U.card = m + 1 ∧ r0 ∈ U ∧
      (∀ x ∈ U, ∀ y, T.Adj x y → T.dist r0 y < T.dist r0 x → y ∈ U) ∧
      Set.InjOn φ U ∧
      (∀ x ∈ U, ∀ y ∈ U, T.Adj x y → G.Adj (φ x) (φ y)) by
    obtain ⟨U, φ, hcard, _, _, hinj, hadj⟩ := h k le_rfl
    have hU : U = Finset.univ := Finset.eq_univ_of_card U (by simp [hcard])
    exact ⟨SimpleGraph.Copy.mk ⟨φ, fun hab => hadj _ (by simp [hU]) _ (by simp [hU]) hab⟩
      (fun a b hab => hinj (by simp [hU]) (by simp [hU]) hab)⟩
  intro m hm
  induction m with
  | zero =>
    refine ⟨{r0}, fun _ => g0, by simp, by simp, ?_, ?_, ?_⟩
    · intro x hx y _ hlt
      simp only [Finset.mem_singleton] at hx; subst hx
      simp at hlt
    · intro a ha b hb _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact ha.trans hb.symm
    · intro a ha b hb hab
      simp only [Finset.mem_singleton] at ha hb
      subst ha; subst hb
      exact (T.ne_of_adj hab rfl).elim
  | succ m ih =>
    obtain ⟨U, φ, hUcard, hr0U, hdown, hinj, hadj⟩ := ih (by omega)
    have hne : (Finset.univ \ U).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ U)]
      simp [hUcard]; omega
    obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image (Finset.univ \ U) (fun v => T.dist r0 v) hne
    have hxU : x ∉ U := (Finset.mem_sdiff.mp hx).2
    have hxr0 : x ≠ r0 := fun h => hxU (h ▸ hr0U)
    obtain ⟨p0, hp0⟩ := hT.connected.exists_walk_length_eq_dist x r0
    cases p0 with
    | nil => exact (hxr0 rfl).elim
    | @cons _ p _ hxp q' =>
      have hdist_p : T.dist r0 p < T.dist r0 x := by
        have h1 : T.dist r0 p ≤ q'.length := by
          rw [SimpleGraph.dist_comm]; exact SimpleGraph.dist_le q'
        have h2 : T.dist r0 x = q'.length + 1 := by
          rw [SimpleGraph.dist_comm, ← hp0]; simp
        omega
      have hpU : p ∈ U := by
        by_contra hpnot
        have := hxmin p (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hpnot⟩)
        omega
      have huniq_U : ∀ y ∈ U, T.Adj x y → y = p := by
        intro y hyU hxy
        rcases tree_dist_adj_diff hT hxy r0 with hd | hd
        · have hlt : T.dist r0 x < T.dist r0 y := by
            rw [SimpleGraph.dist_comm (u := x) (v := r0), SimpleGraph.dist_comm (u := y) (v := r0)] at hd; omega
          exact (hxU (hdown y hyU x hxy.symm hlt)).elim
        · have hlt : T.dist r0 y < T.dist r0 x := by
            rw [SimpleGraph.dist_comm (u := x) (v := r0), SimpleGraph.dist_comm (u := y) (v := r0)] at hd; omega
          exact tree_unique_parent hT hxy hxp hlt hdist_p
      have hfree : (G.neighborFinset (φ p) \ U.image φ).Nonempty := by
        rw [← Finset.card_pos]
        have hsub : G.neighborFinset (φ p) ∩ U.image φ ⊆ (U.image φ).erase (φ p) := by
          intro w hw
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
          exact Finset.mem_erase.mpr ⟨G.ne_of_adj hw.1.symm, hw.2⟩
        have hfp_mem : φ p ∈ U.image φ := Finset.mem_image_of_mem φ hpU
        have hinter_le : (G.neighborFinset (φ p) ∩ U.image φ).card ≤ U.card - 1 := by
          calc (G.neighborFinset (φ p) ∩ U.image φ).card
              ≤ ((U.image φ).erase (φ p)).card := Finset.card_le_card hsub
            _ = (U.image φ).card - 1 := Finset.card_erase_of_mem hfp_mem
            _ ≤ U.card - 1 := Nat.sub_le_sub_right Finset.card_image_le 1
        have hsd := Finset.card_sdiff_add_card_inter (G.neighborFinset (φ p)) (U.image φ)
        have hdegp : k ≤ (G.neighborFinset (φ p)).card := hdeg (φ p)
        omega
      obtain ⟨w, hw⟩ := hfree
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
      obtain ⟨hfpw, hwnU⟩ := hw
      let φ' : Fin (k + 1) → Fin n := Function.update φ x w
      have hφ'_eq : ∀ z, z ≠ x → φ' z = φ z := fun z hz => Function.update_of_ne hz w φ
      have hφ'_x : φ' x = w := Function.update_self x w φ
      refine ⟨insert x U, φ', by rw [Finset.card_insert_of_notMem hxU, hUcard],
        Finset.mem_insert_of_mem hr0U, ?_, ?_, ?_⟩
      · intro a ha y hay hlt
        rcases Finset.mem_insert.mp ha with rfl | haU
        · by_contra hyIns
          have hyU : y ∉ U := fun h => hyIns (Finset.mem_insert_of_mem h)
          have := hxmin y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyU⟩)
          omega
        · exact Finset.mem_insert_of_mem (hdown a haU y hay hlt)
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with hax | haU <;> rcases hb with hbx | hbU
        · exact hax.trans hbx.symm
        · exfalso
          have hne : b ≠ x := fun h => hxU (h ▸ hbU)
          rw [hax, hφ'_x, hφ'_eq b hne] at hab
          exact hwnU (hab ▸ Finset.mem_image_of_mem φ hbU)
        · exfalso
          have hne : a ≠ x := fun h => hxU (h ▸ haU)
          rw [hbx, hφ'_x, hφ'_eq a hne] at hab
          exact hwnU (hab.symm ▸ Finset.mem_image_of_mem φ haU)
        · have hne1 : a ≠ x := fun h => hxU (h ▸ haU)
          have hne2 : b ≠ x := fun h => hxU (h ▸ hbU)
          rw [hφ'_eq a hne1, hφ'_eq b hne2] at hab
          exact hinj haU hbU hab
      · intro a ha b hb hab
        rw [Finset.mem_insert] at ha hb
        rcases ha with hax | haU <;> rcases hb with hbx | hbU
        · exact (T.ne_of_adj hab (hax.trans hbx.symm)).elim
        · have hbp : b = p := huniq_U b hbU (hax ▸ hab)
          subst hbp
          have hpx : b ≠ x := fun h => hxU (h ▸ hpU)
          rw [hax, hφ'_x, hφ'_eq b hpx]
          exact hfpw.symm
        · have hap : a = p := huniq_U a haU (hbx ▸ hab.symm)
          subst hap
          have hpx : a ≠ x := fun h => hxU (h ▸ hpU)
          rw [hbx, hφ'_x, hφ'_eq a hpx]
          exact hfpw
        · have hne1 : a ≠ x := fun h => hxU (h ▸ haU)
          have hne2 : b ≠ x := fun h => hxU (h ▸ hbU)
          rw [hφ'_eq a hne1, hφ'_eq b hne2]
          exact hadj a haU b hbU hab

private lemma greedy_attach {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U Z : Finset α) (φ : α → β) (target : α → Finset β)
    (hdisj : Disjoint U Z) (hinj : Set.InjOn φ U)
    (hcap : ∀ z ∈ Z, Z.card ≤ (target z \ U.image φ).card) :
    ∃ φ' : α → β,
      (∀ u ∈ U, φ' u = φ u) ∧
      Set.InjOn φ' ((U ∪ Z : Finset α) : Set α) ∧
      (∀ z ∈ Z, φ' z ∈ target z) := by
  induction Z using Finset.induction_on generalizing U φ with
  | empty =>
    exact ⟨φ, fun _ _ => rfl, by simpa using hinj, by simp⟩
  | @insert z Z hz ih =>
    have hdisj_z : z ∉ U := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self z Z)
    have hdisj' : Disjoint U Z := Finset.disjoint_of_subset_right (Finset.subset_insert z Z) hdisj
    have hfree : (target z \ U.image φ).Nonempty := by
      rw [← Finset.card_pos]
      have h1 := hcap z (Finset.mem_insert_self z Z)
      rw [Finset.card_insert_of_notMem hz] at h1
      omega
    obtain ⟨w, hw⟩ := hfree
    rw [Finset.mem_sdiff] at hw
    obtain ⟨hwT, hwnU⟩ := hw
    let φ1 : α → β := Function.update φ z w
    have hφ1_eq : ∀ u, u ≠ z → φ1 u = φ u := fun u hu => Function.update_of_ne hu w φ
    have hφ1_z : φ1 z = w := Function.update_self z w φ
    have hinj1 : Set.InjOn φ1 ((insert z U : Finset α) : Set α) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with haz | haU <;> rcases hb with hbz | hbU
      · exact haz.trans hbz.symm
      · exfalso
        have hne : b ≠ z := fun h => hdisj_z (h ▸ hbU)
        rw [haz, hφ1_z, hφ1_eq b hne] at hab
        exact hwnU (hab ▸ Finset.mem_image_of_mem φ hbU)
      · exfalso
        have hne : a ≠ z := fun h => hdisj_z (h ▸ haU)
        rw [hbz, hφ1_z, hφ1_eq a hne] at hab
        exact hwnU (hab.symm ▸ Finset.mem_image_of_mem φ haU)
      · have hne1 : a ≠ z := fun h => hdisj_z (h ▸ haU)
        have hne2 : b ≠ z := fun h => hdisj_z (h ▸ hbU)
        rw [hφ1_eq a hne1, hφ1_eq b hne2] at hab
        exact hinj haU hbU hab
    have himg1 : (insert z U).image φ1 = insert w (U.image φ) := by
      ext b
      simp only [Finset.mem_image, Finset.mem_insert]
      constructor
      · rintro ⟨a, rfl | haU, rfl⟩
        · exact Or.inl hφ1_z
        · have haz : a ≠ z := fun h => hdisj_z (h ▸ haU)
          exact Or.inr ⟨a, haU, (hφ1_eq a haz).symm⟩
      · rintro (rfl | ⟨a, haU, rfl⟩)
        · exact ⟨z, Or.inl rfl, hφ1_z⟩
        · have haz : a ≠ z := fun h => hdisj_z (h ▸ haU)
          exact ⟨a, Or.inr haU, hφ1_eq a haz⟩
    have hdisj1 : Disjoint (insert z U) Z :=
      Finset.disjoint_insert_left.mpr ⟨hz, hdisj'⟩
    have hcap1 : ∀ y ∈ Z, Z.card ≤ (target y \ (insert z U).image φ1).card := by
      intro y hy
      have hy_ins := hcap y (Finset.mem_insert_of_mem hy)
      rw [Finset.card_insert_of_notMem hz] at hy_ins
      rw [himg1]
      have hsub : target y \ insert w (U.image φ) = (target y \ U.image φ).erase w := by
        ext b; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [hsub]
      have hle := Finset.card_erase_le (s := target y \ U.image φ) (a := w)
      by_cases hwm : w ∈ target y \ U.image φ
      · rw [Finset.card_erase_of_mem hwm]; omega
      · rw [Finset.erase_eq_of_notMem hwm]; omega
    obtain ⟨φ', hagree, hinj', hmem'⟩ := ih (insert z U) φ1 hdisj1 hinj1 hcap1
    refine ⟨φ', ?_, ?_, ?_⟩
    · intro u hu
      have huz : u ≠ z := fun h => hdisj_z (h ▸ hu)
      rw [hagree u (Finset.mem_insert_of_mem hu), hφ1_eq u huz]
    · have hun : U ∪ insert z Z = insert z U ∪ Z := by
        ext a; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rwa [hun]
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hyZ
      · rw [hagree y (Finset.mem_insert_self y U), hφ1_z]; exact hwT
      · exact hmem' y hyZ

/- ### Double-counting helper -/

private lemma edge_count_symm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V) :
    ∑ x ∈ X, (G.neighborFinset x ∩ Y).card = ∑ y ∈ Y, (G.neighborFinset y ∩ X).card := by
  have h1 : ∀ A B : Finset V,
      ∑ a ∈ A, (G.neighborFinset a ∩ B).card =
      ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card := by
    intro A B
    have hcard : ∀ a : V, (G.neighborFinset a ∩ B).card =
        (B.filter fun b => G.Adj a b).card := by
      intro a
      congr 1; ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
    simp_rw [hcard]
    rw [Finset.card_filter, Finset.sum_product]
    congr 1; ext a; rw [Finset.card_filter]
  rw [h1 X Y, h1 Y X]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h ⊢
    exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩
  · intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.2 heq.1
  · intro ⟨y, x⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1.2, h.1.1⟩, h.2.symm⟩, rfl⟩

/- ### Piguet-Stein Context Structure -/

private structure PS5Ctx (n k : ℕ) where
  hn : 1 ≤ n
  hk : 1 ≤ k
  G : SimpleGraph (Fin n)
  T : SimpleGraph (Fin (k + 1))
  hT : T.IsTree
  r1 : Fin (k + 1)
  r2 : Fin (k + 1)
  hr12 : T.Adj r1 r2
  hdist2 : ∀ x : Fin (k + 1), T.dist r1 x ≤ 2 ∨ T.dist r2 x ≤ 2
  hL_half : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card
  hS_indep : ∀ u v : Fin n, G.degree u < k → G.degree v < k → ¬ G.Adj u v
  hS_ne : ∃ v : Fin n, G.degree v < k
  hno : ¬ Nonempty (T.Copy G)

namespace PS5Ctx

variable {n k : ℕ} (c : PS5Ctx n k)

noncomputable def L : Finset (Fin n) := Finset.univ.filter fun v => k ≤ c.G.degree v
noncomputable def S : Finset (Fin n) := Finset.univ.filter fun v => c.G.degree v < k
noncomputable def degIn (v : Fin n) (X : Finset (Fin n)) : ℕ := (c.G.neighborFinset v ∩ X).card
noncomputable def A : Finset (Fin n) := c.L.filter fun v => 2 * c.degIn v c.L < k
noncomputable def B : Finset (Fin n) := c.L.filter fun v => k ≤ 2 * c.degIn v c.L
noncomputable def C : Finset (Fin n) := c.S.filter fun v => k ≤ 2 * c.degIn v c.L
noncomputable def D : Finset (Fin n) := c.S.filter fun v => 2 * c.degIn v c.L < k
noncomputable def NB : Finset (Fin n) := c.L.filter fun v => ∃ b ∈ c.B, c.G.Adj v b
noncomputable def Xset : Finset (Fin n) := c.L.filter fun v => k ≤ 2 * c.degIn v (c.C ∪ c.L)
noncomputable def Ntilde : Finset (Fin n) := c.L.filter fun v => ∃ u ∈ c.B ∪ c.C, c.G.Adj v u

noncomputable def V1 : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun x => c.T.Adj c.r1 x ∧ x ≠ c.r2
noncomputable def V2 : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun x => c.T.Adj c.r2 x ∧ x ≠ c.r1
noncomputable def W1 : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun x => x ≠ c.r1 ∧ ∃ v ∈ c.V1, c.T.Adj v x
noncomputable def W2 : Finset (Fin (k + 1)) :=
  Finset.univ.filter fun x => x ≠ c.r2 ∧ ∃ v ∈ c.V2, c.T.Adj v x
noncomputable def V1' : Finset (Fin (k + 1)) :=
  c.V1.filter fun v => ∃ w ∈ c.W1, c.T.Adj v w
noncomputable def V2' : Finset (Fin (k + 1)) :=
  c.V2.filter fun v => ∃ w ∈ c.W2, c.T.Adj v w

/- Tree layer characterizations via (dist r1 x, dist r2 x) -/

lemma dist_r1_r2 : c.T.dist c.r1 c.r2 = 1 := by
  have h1 : c.T.dist c.r1 c.r2 ≤ 1 := SimpleGraph.dist_le (Walk.cons c.hr12 Walk.nil)
  have h0 : c.T.dist c.r1 c.r2 ≠ 0 := by
    intro h
    have heq := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h).resolve_right
      (fun hnr => hnr (c.hT.connected c.r1 c.r2))
    exact c.T.ne_of_adj c.hr12 heq
  omega

lemma layer_dists (x : Fin (k + 1)) :
    (x = c.r1 ∧ c.T.dist c.r1 x = 0 ∧ c.T.dist c.r2 x = 1) ∨
    (x = c.r2 ∧ c.T.dist c.r1 x = 1 ∧ c.T.dist c.r2 x = 0) ∨
    (x ∈ c.V1 ∧ c.T.dist c.r1 x = 1 ∧ c.T.dist c.r2 x = 2) ∨
    (x ∈ c.V2 ∧ c.T.dist c.r1 x = 2 ∧ c.T.dist c.r2 x = 1) ∨
    (x ∈ c.W1 ∧ c.T.dist c.r1 x = 2 ∧ c.T.dist c.r2 x = 3) ∨
    (x ∈ c.W2 ∧ c.T.dist c.r1 x = 3 ∧ c.T.dist c.r2 x = 2) := by
  have hdiff := tree_dist_adj_diff c.hT c.hr12 x
  have hd2 := c.hdist2 x
  have hdist1 : ∀ {u y : Fin (k + 1)}, c.T.dist u y = 1 → c.T.Adj u y := by
    intro u y h1
    obtain ⟨w, hw⟩ := c.hT.connected.exists_walk_length_eq_dist u y
    rw [h1] at hw
    cases w with
    | nil => simp at hw
    | cons hadj w' =>
      cases w' with
      | nil => exact hadj
      | cons _ _ => simp at hw
  have hdist0 : ∀ {u y : Fin (k + 1)}, c.T.dist u y = 0 → y = u := by
    intro u y h0
    exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
      (fun hnr => hnr (c.hT.connected u y))).symm
  have hdist2_adj : ∀ {u y : Fin (k + 1)}, c.T.dist u y = 2 → ∃ z, c.T.Adj u z ∧ c.T.Adj z y := by
    intro u y h2
    obtain ⟨w, hw⟩ := c.hT.connected.exists_walk_length_eq_dist u y
    rw [h2] at hw
    cases w with
    | nil => simp at hw
    | cons h1 w' =>
      cases w' with
      | nil => simp at hw
      | cons h2' w'' =>
        cases w'' with
        | nil => exact ⟨_, h1, h2'⟩
        | cons _ _ => simp at hw
  rcases hdiff with hgt | hlt
  · -- dist r2 x = dist r1 x + 1, so dist r1 x ≤ 2
    have hd1 : c.T.dist c.r1 x ≤ 2 := by omega
    by_cases h0 : c.T.dist c.r1 x = 0
    · exact Or.inl ⟨hdist0 h0, h0, by omega⟩
    · by_cases h1 : c.T.dist c.r1 x = 1
      · have hadj : c.T.Adj c.r1 x := hdist1 h1
        have hne : x ≠ c.r2 := by rintro rfl; simp at hgt
        exact Or.inr (Or.inr (Or.inl ⟨by simp [V1, hadj, hne], h1, by omega⟩))
      · have h2 : c.T.dist c.r1 x = 2 := by omega
        obtain ⟨z, hz1, hzx⟩ := hdist2_adj h2
        have hne1 : x ≠ c.r1 := by rintro rfl; simp at h2
        have hz_ne2 : z ≠ c.r2 := by
          rintro rfl
          have : c.T.dist c.r2 x ≤ 1 := SimpleGraph.dist_le (Walk.cons hzx Walk.nil)
          omega
        have hzV1 : z ∈ c.V1 := by simp [V1, hz1, hz_ne2]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [W1, hne1]; exact ⟨z, hzV1, hzx⟩, h2, by omega⟩))))
  · -- dist r1 x = dist r2 x + 1, so dist r2 x ≤ 2
    have hd2' : c.T.dist c.r2 x ≤ 2 := by omega
    by_cases h0 : c.T.dist c.r2 x = 0
    · exact Or.inr (Or.inl ⟨hdist0 h0, by omega, h0⟩)
    · by_cases h1 : c.T.dist c.r2 x = 1
      · have hadj : c.T.Adj c.r2 x := hdist1 h1
        have hne : x ≠ c.r1 := by rintro rfl; simp at hlt
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [V2, hadj, hne], by omega, h1⟩)))
      · have h2 : c.T.dist c.r2 x = 2 := by omega
        obtain ⟨z, hz2, hzx⟩ := hdist2_adj h2
        have hne2 : x ≠ c.r2 := by rintro rfl; simp at h2
        have hz_ne1 : z ≠ c.r1 := by
          rintro rfl
          have : c.T.dist c.r1 x ≤ 1 := SimpleGraph.dist_le (Walk.cons hzx Walk.nil)
          omega
        have hzV2 : z ∈ c.V2 := by simp [V2, hz2, hz_ne1]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [W2, hne2]; exact ⟨z, hzV2, hzx⟩, by omega, h2⟩))))

lemma dist_of_V1 {x : Fin (k + 1)} (hx : x ∈ c.V1) :
    c.T.dist c.r1 x = 1 ∧ c.T.dist c.r2 x = 2 := by
  simp only [V1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have h1 : c.T.dist c.r1 x = 1 := by
    have hle : c.T.dist c.r1 x ≤ 1 := SimpleGraph.dist_le (Walk.cons hx.1 Walk.nil)
    have hne : c.T.dist c.r1 x ≠ 0 := fun h0 =>
      c.T.ne_of_adj hx.1 ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (fun hnr => hnr (c.hT.connected c.r1 x)))
    omega
  have hdiff := tree_dist_adj_diff c.hT c.hr12 x
  rcases hdiff with h | h
  · exact ⟨h1, by omega⟩
  · have h0 : c.T.dist c.r2 x = 0 := by omega
    have heq := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
      (fun hnr => hnr (c.hT.connected c.r2 x))
    exact (hx.2 heq.symm).elim

lemma dist_of_V2 {x : Fin (k + 1)} (hx : x ∈ c.V2) :
    c.T.dist c.r1 x = 2 ∧ c.T.dist c.r2 x = 1 := by
  simp only [V2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have h1 : c.T.dist c.r2 x = 1 := by
    have hle : c.T.dist c.r2 x ≤ 1 := SimpleGraph.dist_le (Walk.cons hx.1 Walk.nil)
    have hne : c.T.dist c.r2 x ≠ 0 := fun h0 =>
      c.T.ne_of_adj hx.1 ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (fun hnr => hnr (c.hT.connected c.r2 x)))
    omega
  have hdiff := tree_dist_adj_diff c.hT c.hr12 x
  rcases hdiff with h | h
  · have h0 : c.T.dist c.r1 x = 0 := by omega
    have heq := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
      (fun hnr => hnr (c.hT.connected c.r1 x))
    exact (hx.2 heq.symm).elim
  · exact ⟨by omega, h1⟩

lemma dist_of_W1 {x : Fin (k + 1)} (hx : x ∈ c.W1) :
    c.T.dist c.r1 x = 2 ∧ c.T.dist c.r2 x = 3 := by
  simp only [W1, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨hne1, v, hvV1, hvx⟩ := hx
  obtain ⟨hv1, hv2⟩ := c.dist_of_V1 hvV1
  have hd1 := tree_dist_adj_diff c.hT hvx c.r1
  rw [SimpleGraph.dist_comm (u := v) (v := c.r1), SimpleGraph.dist_comm (u := x) (v := c.r1)] at hd1
  have hd2 := tree_dist_adj_diff c.hT hvx c.r2
  rw [SimpleGraph.dist_comm (u := v) (v := c.r2), SimpleGraph.dist_comm (u := x) (v := c.r2)] at hd2
  have hx1 : c.T.dist c.r1 x = 2 := by
    rcases hd1 with h | h
    · omega
    · have h0 : c.T.dist c.r1 x = 0 := by omega
      have heq := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (fun hnr => hnr (c.hT.connected c.r1 x))
      exact (hne1 heq.symm).elim
  have hdiff := tree_dist_adj_diff c.hT c.hr12 x
  rcases hdiff with h | h
  · exact ⟨hx1, by omega⟩
  · -- dist r2 x = 1 would mean x ∈ V2, contradicting dist r2 x = 3 or 1 with hv2 = 2
    -- wait: if dist r2 x = 1, then r1 - v - x - r2 - r1 is a 4-cycle!
    have hx2 : c.T.dist c.r2 x = 1 := by omega
    have hdiff_v := tree_dist_adj_diff c.hT hvx c.r2
    -- Actually path r1 - v - x has length 2 and r1 - r2 - x has length 2, wait: unique parent of x from r1!
    have hvr1 : c.T.Adj c.r1 v := (Finset.mem_filter.mp hvV1).2.1
    have hxr2 : c.T.Adj c.r2 x := by
      obtain ⟨w, hw⟩ := c.hT.connected.exists_walk_length_eq_dist c.r2 x
      rw [hx2] at hw
      cases w with
      | nil => simp at hw
      | cons ha w' => cases w' with | nil => exact ha | cons _ _ => simp at hw
    have hv_eq_r2 := tree_unique_parent (r := c.r1) c.hT hvx.symm hxr2.symm
      (by omega) (by rw [c.dist_r1_r2]; omega)
    exact ((Finset.mem_filter.mp hvV1).2.2 hv_eq_r2).elim

lemma dist_of_W2 {x : Fin (k + 1)} (hx : x ∈ c.W2) :
    c.T.dist c.r1 x = 3 ∧ c.T.dist c.r2 x = 2 := by
  simp only [W2, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨hne2, v, hvV2, hvx⟩ := hx
  obtain ⟨hv1, hv2⟩ := c.dist_of_V2 hvV2
  have hd2 := tree_dist_adj_diff c.hT hvx c.r2
  rw [SimpleGraph.dist_comm (u := v) (v := c.r2), SimpleGraph.dist_comm (u := x) (v := c.r2)] at hd2
  have hx2 : c.T.dist c.r2 x = 2 := by
    rcases hd2 with h | h
    · omega
    · have h0 : c.T.dist c.r2 x = 0 := by omega
      have heq := (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
        (fun hnr => hnr (c.hT.connected c.r2 x))
      exact (hne2 heq.symm).elim
  have hdiff := tree_dist_adj_diff c.hT c.hr12 x
  rcases hdiff with h | h
  · have hx1 : c.T.dist c.r1 x = 1 := by omega
    have hxr1 : c.T.Adj c.r1 x := by
      obtain ⟨w, hw⟩ := c.hT.connected.exists_walk_length_eq_dist c.r1 x
      rw [hx1] at hw
      cases w with
      | nil => simp at hw
      | cons ha w' => cases w' with | nil => exact ha | cons _ _ => simp at hw
    have hv_eq_r1 := tree_unique_parent (r := c.r2) c.hT hvx.symm hxr1.symm
      (by omega) (by rw [SimpleGraph.dist_comm, c.dist_r1_r2]; omega)
    exact ((Finset.mem_filter.mp hvV2).2.2 hv_eq_r1).elim
  · exact ⟨by omega, hx2⟩

lemma W1_unique_adj {w : Fin (k + 1)} (hw : w ∈ c.W1) :
    ∃ v ∈ c.V1', c.T.Adj w v ∧ ∀ y, c.T.Adj w y → y = v := by
  obtain ⟨hw1, hw2⟩ := c.dist_of_W1 hw
  obtain ⟨_, v, hvV1, hvw⟩ := (Finset.mem_filter.mp hw).2
  have hvV1' : v ∈ c.V1' := Finset.mem_filter.mpr ⟨hvV1, w, hw, hvw⟩
  refine ⟨v, hvV1', hvw.symm, fun y hwy => ?_⟩
  have hd1 := tree_dist_adj_diff c.hT hwy c.r1
  rw [SimpleGraph.dist_comm (u := w) (v := c.r1), SimpleGraph.dist_comm (u := y) (v := c.r1)] at hd1
  have hd2 := tree_dist_adj_diff c.hT hwy c.r2
  rw [SimpleGraph.dist_comm (u := w) (v := c.r2), SimpleGraph.dist_comm (u := y) (v := c.r2)] at hd2
  rcases c.hdist2 y with hy1 | hy2
  · exact tree_unique_parent (r := c.r1) c.hT hwy hvw.symm (by omega) (by rw [(c.dist_of_V1 hvV1).1]; omega)
  · exact tree_unique_parent (r := c.r2) c.hT hwy hvw.symm (by omega) (by rw [(c.dist_of_V1 hvV1).2]; omega)

lemma W2_unique_adj {w : Fin (k + 1)} (hw : w ∈ c.W2) :
    ∃ v ∈ c.V2', c.T.Adj w v ∧ ∀ y, c.T.Adj w y → y = v := by
  obtain ⟨hw1, hw2⟩ := c.dist_of_W2 hw
  obtain ⟨_, v, hvV2, hvw⟩ := (Finset.mem_filter.mp hw).2
  have hvV2' : v ∈ c.V2' := Finset.mem_filter.mpr ⟨hvV2, w, hw, hvw⟩
  refine ⟨v, hvV2', hvw.symm, fun y hwy => ?_⟩
  have hd1 := tree_dist_adj_diff c.hT hwy c.r1
  rw [SimpleGraph.dist_comm (u := w) (v := c.r1), SimpleGraph.dist_comm (u := y) (v := c.r1)] at hd1
  have hd2 := tree_dist_adj_diff c.hT hwy c.r2
  rw [SimpleGraph.dist_comm (u := w) (v := c.r2), SimpleGraph.dist_comm (u := y) (v := c.r2)] at hd2
  rcases c.hdist2 y with hy1 | hy2
  · exact tree_unique_parent (r := c.r1) c.hT hwy hvw.symm (by omega) (by rw [(c.dist_of_V2 hvV2).1]; omega)
  · exact tree_unique_parent (r := c.r2) c.hT hwy hvw.symm (by omega) (by rw [(c.dist_of_V2 hvV2).2]; omega)

lemma V1_leaf_of_not_V1' {v : Fin (k + 1)} (hv : v ∈ c.V1) (hnp : v ∉ c.V1') :
    c.T.Adj v c.r1 ∧ ∀ y, c.T.Adj v y → y = c.r1 := by
  have hvr1 : c.T.Adj v c.r1 := (Finset.mem_filter.mp hv).2.1.symm
  refine ⟨hvr1, fun y hvy => ?_⟩
  by_contra hne1
  have hyW1 : y ∈ c.W1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1, v, hv, hvy⟩
  exact hnp (Finset.mem_filter.mpr ⟨hv, y, hyW1, hvy⟩)

lemma V2_leaf_of_not_V2' {v : Fin (k + 1)} (hv : v ∈ c.V2) (hnp : v ∉ c.V2') :
    c.T.Adj v c.r2 ∧ ∀ y, c.T.Adj v y → y = c.r2 := by
  have hvr2 : c.T.Adj v c.r2 := (Finset.mem_filter.mp hv).2.1.symm
  refine ⟨hvr2, fun y hvy => ?_⟩
  by_contra hne2
  have hyW2 : y ∈ c.W2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne2, v, hv, hvy⟩
  exact hnp (Finset.mem_filter.mpr ⟨hv, y, hyW2, hvy⟩)

lemma card_V1'_le_W1 : c.V1'.card ≤ c.W1.card := by
  have hchild : ∀ v ∈ c.V1', ∃ w ∈ c.W1, c.T.Adj v w := fun v hv => (Finset.mem_filter.mp hv).2
  choose ch hchW hchAdj using hchild
  refine Finset.card_le_card_of_injOn (fun v => if hv : v ∈ c.V1' then ch v hv else c.r1) ?_ ?_
  · intro v hv
    simp only [Finset.mem_coe] at hv ⊢
    simp only [hv, ↓reduceDIte]
    exact hchW v hv
  · intro v1 hv1 v2 hv2 heq
    simp only [Finset.mem_coe] at hv1 hv2
    simp only [hv1, hv2, ↓reduceDIte] at heq
    obtain ⟨p, _, _, huniq⟩ := c.W1_unique_adj (hchW v1 hv1)
    have h1 := huniq v1 (hchAdj v1 hv1).symm
    have h2 := huniq v2 (heq ▸ (hchAdj v2 hv2).symm)
    exact h1.trans h2.symm

lemma card_subset_V1'_le_children (T1 : Finset (Fin (k + 1))) (hsub : T1 ⊆ c.V1') :
    T1.card ≤ (c.W1.filter fun w => ∃ v ∈ T1, c.T.Adj v w).card := by
  have hchild : ∀ v ∈ T1, ∃ w ∈ c.W1, c.T.Adj v w := fun v hv =>
    (Finset.mem_filter.mp (hsub hv)).2
  choose ch hchW hchAdj using hchild
  refine Finset.card_le_card_of_injOn (fun v => if hv : v ∈ T1 then ch v hv else c.r1) ?_ ?_
  · intro v hv
    simp only [Finset.mem_coe] at hv ⊢
    simp only [hv, ↓reduceDIte, Finset.mem_filter]
    exact ⟨hchW v hv, v, hv, hchAdj v hv⟩
  · intro v1 hv1 v2 hv2 heq
    simp only [Finset.mem_coe] at hv1 hv2
    simp only [hv1, hv2, ↓reduceDIte] at heq
    obtain ⟨p, _, _, huniq⟩ := c.W1_unique_adj (hchW v1 hv1)
    have h1 := huniq v1 (hchAdj v1 hv1).symm
    have h2 := huniq v2 (heq ▸ (hchAdj v2 hv2).symm)
    exact h1.trans h2.symm

lemma card_subset_V2'_le_children (T2 : Finset (Fin (k + 1))) (hsub : T2 ⊆ c.V2') :
    T2.card ≤ (c.W2.filter fun w => ∃ v ∈ T2, c.T.Adj v w).card := by
  have hchild : ∀ v ∈ T2, ∃ w ∈ c.W2, c.T.Adj v w := fun v hv =>
    (Finset.mem_filter.mp (hsub hv)).2
  choose ch hchW hchAdj using hchild
  refine Finset.card_le_card_of_injOn (fun v => if hv : v ∈ T2 then ch v hv else c.r2) ?_ ?_
  · intro v hv
    simp only [Finset.mem_coe] at hv ⊢
    simp only [hv, ↓reduceDIte, Finset.mem_filter]
    exact ⟨hchW v hv, v, hv, hchAdj v hv⟩
  · intro v1 hv1 v2 hv2 heq
    simp only [Finset.mem_coe] at hv1 hv2
    simp only [hv1, hv2, ↓reduceDIte] at heq
    obtain ⟨p, _, _, huniq⟩ := c.W2_unique_adj (hchW v1 hv1)
    have h1 := huniq v1 (hchAdj v1 hv1).symm
    have h2 := huniq v2 (heq ▸ (hchAdj v2 hv2).symm)
    exact h1.trans h2.symm

lemma total_layer_card :
    c.V1.card + c.V2.card + c.W1.card + c.W2.card + 2 = k + 1 := by
  have hdisj_all : ∀ x : Fin (k + 1),
      (if x = c.r1 then 1 else 0) + (if x = c.r2 then 1 else 0) +
      (if x ∈ c.V1 then 1 else 0) + (if x ∈ c.V2 then 1 else 0) +
      (if x ∈ c.W1 then 1 else 0) + (if x ∈ c.W2 then 1 else 0) = 1 := by
    intro x
    have hr12_ne : c.r1 ≠ c.r2 := c.T.ne_of_adj c.hr12
    have h := c.layer_dists x
    have hV1 : x ∈ c.V1 → c.T.dist c.r1 x = 1 ∧ c.T.dist c.r2 x = 2 := c.dist_of_V1
    have hV2 : x ∈ c.V2 → c.T.dist c.r1 x = 2 ∧ c.T.dist c.r2 x = 1 := c.dist_of_V2
    have hW1 : x ∈ c.W1 → c.T.dist c.r1 x = 2 ∧ c.T.dist c.r2 x = 3 := c.dist_of_W1
    have hW2 : x ∈ c.W2 → c.T.dist c.r1 x = 3 ∧ c.T.dist c.r2 x = 2 := c.dist_of_W2
    rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩ <;>
    · split_ifs <;> simp_all
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin (k + 1)))) rfl
    (fun x _ => hdisj_all x)
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.filter_eq',
    Finset.mem_univ, ↓reduceIte, Finset.card_singleton, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_fin] at hsum
  have h1 : (Finset.univ.filter fun x => x ∈ c.V1).card = c.V1.card := by simp
  have h2 : (Finset.univ.filter fun x => x ∈ c.V2).card = c.V2.card := by simp
  have h3 : (Finset.univ.filter fun x => x ∈ c.W1).card = c.W1.card := by simp
  have h4 : (Finset.univ.filter fun x => x ∈ c.W2).card = c.W2.card := by simp
  rw [h1, h2, h3, h4] at hsum
  omega

lemma no_adj_V1_V1 {x y : Fin (k + 1)} (hx : x ∈ c.V1) (hy : y ∈ c.V1) : ¬ c.T.Adj x y := by
  intro hadj
  have hd := tree_dist_adj_diff c.hT hadj c.r1
  rw [SimpleGraph.dist_comm (u := x) (v := c.r1), SimpleGraph.dist_comm (u := y) (v := c.r1),
    (c.dist_of_V1 hx).1, (c.dist_of_V1 hy).1] at hd
  omega

lemma no_adj_V2_V2 {x y : Fin (k + 1)} (hx : x ∈ c.V2) (hy : y ∈ c.V2) : ¬ c.T.Adj x y := by
  intro hadj
  have hd := tree_dist_adj_diff c.hT hadj c.r2
  rw [SimpleGraph.dist_comm (u := x) (v := c.r2), SimpleGraph.dist_comm (u := y) (v := c.r2),
    (c.dist_of_V2 hx).2, (c.dist_of_V2 hy).2] at hd
  omega

lemma no_adj_V1_V2 {x y : Fin (k + 1)} (hx : x ∈ c.V1) (hy : y ∈ c.V2) : ¬ c.T.Adj x y := by
  intro hadj
  have hd1 := tree_dist_adj_diff c.hT hadj c.r1
  have hd2 := tree_dist_adj_diff c.hT hadj c.r2
  rw [SimpleGraph.dist_comm (u := x) (v := c.r1), SimpleGraph.dist_comm (u := y) (v := c.r1),
    (c.dist_of_V1 hx).1, (c.dist_of_V2 hy).1] at hd1
  rw [SimpleGraph.dist_comm (u := x) (v := c.r2), SimpleGraph.dist_comm (u := y) (v := c.r2),
    (c.dist_of_V1 hx).2, (c.dist_of_V2 hy).2] at hd2
  -- Wait: dist r1 goes 1 -> 2, dist r2 goes 2 -> 1! That's a 4-cycle r1 - x - y - r2 - r1!
  have hxr1 : c.T.Adj c.r1 x := (Finset.mem_filter.mp hx).2.1
  have hyr2 : c.T.Adj c.r2 y := (Finset.mem_filter.mp hy).2.1
  have hx_eq_r2 := tree_unique_parent c.hT hadj.symm hyr2.symm
    (by rw [(c.dist_of_V1 hx).1, (c.dist_of_V2 hy).1]; omega)
    (by rw [c.dist_r1_r2, (c.dist_of_V2 hy).1]; omega)
  exact (Finset.mem_filter.mp hx).2.2 hx_eq_r2

lemma no_adj_r1_V2 {y : Fin (k + 1)} (hy : y ∈ c.V2) : ¬ c.T.Adj c.r1 y := by
  intro hadj
  have hle : c.T.dist c.r1 y ≤ 1 := SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
  have := (c.dist_of_V2 hy).1
  omega

lemma no_adj_r2_V1 {x : Fin (k + 1)} (hx : x ∈ c.V1) : ¬ c.T.Adj c.r2 x := by
  intro hadj
  have hle : c.T.dist c.r2 x ≤ 1 := SimpleGraph.dist_le (Walk.cons hadj Walk.nil)
  have := (c.dist_of_V1 hx).2
  omega

/- ### Piguet-Stein Main Theorem under WLOG `2 * (|V2| + |W1|) < k` -/

lemma L_S_partition :
    Disjoint c.L c.S ∧ c.L ∪ c.S = Finset.univ ∧ c.S.card ≤ c.L.card := by
  have hd : Disjoint c.L c.S := by
    simp only [L, S, Finset.disjoint_filter]; intro v _ h1 h2; omega
  have hu : c.L ∪ c.S = Finset.univ := by
    ext v; simp only [L, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hsum : c.L.card + c.S.card = n := by
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
  have hh := c.hL_half
  change n ≤ 2 * c.L.card at hh
  exact ⟨hd, hu, by omega⟩

lemma deg_split (v : Fin n) : c.degIn v c.L + c.degIn v c.S = c.G.degree v := by
  have hd : Disjoint (c.G.neighborFinset v ∩ c.L) (c.G.neighborFinset v ∩ c.S) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right c.L_S_partition.1
  rw [degIn, degIn, ← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left,
    c.L_S_partition.2.1, Finset.inter_univ]
  rfl

lemma degS_eq_zero_of_S {v : Fin n} (hv : v ∈ c.S) : c.degIn v c.S = 0 := by
  rw [degIn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
  exact c.hS_indep v w (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw.2).2 hw.1

lemma degL_eq_deg_of_S {v : Fin n} (hv : v ∈ c.S) : c.degIn v c.L = c.G.degree v := by
  have := c.deg_split v
  have := c.degS_eq_zero_of_S hv
  omega

lemma A_B_partition : Disjoint c.A c.B ∧ c.A ∪ c.B = c.L := by
  refine ⟨by simp only [A, B, Finset.disjoint_filter]; intro v _ h1 h2; omega, ?_⟩
  ext v; simp only [A, B, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hv; by_cases h : 2 * c.degIn v c.L < k
    · exact Or.inl ⟨hv, h⟩
    · exact Or.inr ⟨hv, by omega⟩

lemma C_D_partition : Disjoint c.C c.D ∧ c.C ∪ c.D = c.S := by
  refine ⟨by simp only [C, D, Finset.disjoint_filter]; intro v _ h1 h2; omega, ?_⟩
  ext v; simp only [C, D, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro hv; by_cases h : k ≤ 2 * c.degIn v c.L
    · exact Or.inl ⟨hv, h⟩
    · exact Or.inr ⟨hv, by omega⟩

/- Step (eq:B): B is independent -/
lemma B_indep (hRQ : 2 * (c.V2.card + c.W1.card) < k) :
    ∀ u ∈ c.B, ∀ v ∈ c.B, ¬ c.G.Adj u v := by
  intro u huB v hvB huv
  have huL : u ∈ c.L := (Finset.mem_filter.mp huB).1
  have hvL : v ∈ c.L := (Finset.mem_filter.mp hvB).1
  have hdu : k ≤ 2 * c.degIn u c.L := (Finset.mem_filter.mp huB).2
  have hdv : k ≤ 2 * c.degIn v c.L := (Finset.mem_filter.mp hvB).2
  have hV1'_le := c.card_V1'_le_W1
  have hPQ : 2 * (c.V1'.card + c.V2.card) < k := by omega
  let U0 : Finset (Fin (k + 1)) := {c.r1, c.r2}
  let φ0 : Fin (k + 1) → Fin n := fun x => if x = c.r1 then u else v
  have hr12_ne : c.r1 ≠ c.r2 := c.T.ne_of_adj c.hr12
  have huv_ne : u ≠ v := c.G.ne_of_adj huv
  have hinj0 : Set.InjOn φ0 U0 := by
    intro a ha b hb hab
    simp only [U0, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [φ0, hr12_ne, hr12_ne.symm] at hab ⊢
    · exact (huv_ne hab).elim
    · exact (huv_ne hab.symm).elim
  let Z : Finset (Fin (k + 1)) := c.V1' ∪ c.V2
  have hdisj_V1'V2 : Disjoint c.V1' c.V2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (c.dist_of_V1 (Finset.mem_filter.mp hx1).1).1
    have h2 := (c.dist_of_V2 hx2).1
    omega
  have hZcard : Z.card = c.V1'.card + c.V2.card := Finset.card_union_of_disjoint hdisj_V1'V2
  have hdisj0 : Disjoint U0 Z := by
    rw [Finset.disjoint_left]
    intro x hxU hxZ
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hxU
    rcases Finset.mem_union.mp hxZ with hx1 | hx2
    · have := (c.dist_of_V1 (Finset.mem_filter.mp hx1).1)
      rcases hxU with rfl | rfl <;> simp at this
    · have := c.dist_of_V2 hx2
      rcases hxU with rfl | rfl <;> simp at this
  let target : Fin (k + 1) → Finset (Fin n) := fun z =>
    if z ∈ c.V1' then c.G.neighborFinset u ∩ c.L else c.G.neighborFinset v ∩ c.L
  have himg0 : U0.image φ0 = {u, v} := by
    ext w; simp [U0, φ0, hr12_ne.symm, eq_comm]
  have hcap : ∀ z ∈ Z, Z.card ≤ (target z \ U0.image φ0).card := by
    intro z hz
    rw [himg0]
    by_cases hz1 : z ∈ c.V1'
    · simp only [target, hz1, ↓reduceIte]
      have hsub : (c.G.neighborFinset u ∩ c.L) ∩ {u, v} ⊆ {v} := by
        intro w hw
        rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw.2 with rfl | rfl
        · exact (c.G.ne_of_adj hw.1.1 rfl).elim
        · exact Finset.mem_singleton_self _
      have hinter := Finset.card_le_card hsub; rw [Finset.card_singleton] at hinter
      have hsd := Finset.card_sdiff_add_card_inter (c.G.neighborFinset u ∩ c.L) {u, v}
      change ((c.G.neighborFinset u ∩ c.L) \ {u, v}).card + ((c.G.neighborFinset u ∩ c.L) ∩ {u, v}).card =
        c.degIn u c.L at hsd
      omega
    · simp only [target, hz1, ↓reduceIte]
      have hsub : (c.G.neighborFinset v ∩ c.L) ∩ {u, v} ⊆ {u} := by
        intro w hw
        rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw.2 with rfl | rfl
        · exact Finset.mem_singleton_self _
        · exact (c.G.ne_of_adj hw.1.1 rfl).elim
      have hinter := Finset.card_le_card hsub; rw [Finset.card_singleton] at hinter
      have hsd := Finset.card_sdiff_add_card_inter (c.G.neighborFinset v ∩ c.L) {u, v}
      change ((c.G.neighborFinset v ∩ c.L) \ {u, v}).card + ((c.G.neighborFinset v ∩ c.L) ∩ {u, v}).card =
        c.degIn v c.L at hsd
      omega
  obtain ⟨φ, hagree, hinj, hmem⟩ := greedy_attach U0 Z φ0 target hdisj0 hinj0 hcap
  apply c.hno
  refine greedy_extend_leaves (U0 ∪ Z) φ hinj ?_ ?_
  · intro x hx y hy hxy
    have hφr1 : φ c.r1 = u := by rw [hagree c.r1 (by simp [U0])]; simp [φ0]
    have hφr2 : φ c.r2 = v := by rw [hagree c.r2 (by simp [U0])]; simp [φ0, hr12_ne.symm]
    have hmem' : ∀ z ∈ Z, (z ∈ c.V1' ∧ c.G.Adj u (φ z) ∧ φ z ∈ c.L) ∨
        (z ∈ c.V2 ∧ c.G.Adj v (φ z) ∧ φ z ∈ c.L) := by
      intro z hz
      have htz := hmem z hz
      by_cases hz1 : z ∈ c.V1'
      · simp only [target, hz1, ↓reduceIte, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at htz
        exact Or.inl ⟨hz1, htz.1, htz.2⟩
      · have hz2 : z ∈ c.V2 := (Finset.mem_union.mp hz).resolve_left hz1
        simp only [target, hz1, ↓reduceIte, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at htz
        exact Or.inr ⟨hz2, htz.1, htz.2⟩
    rcases Finset.mem_union.mp hx with hxU | hxZ <;> rcases Finset.mem_union.mp hy with hyU | hyZ
    · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hxU hyU
      rcases hxU with rfl | rfl <;> rcases hyU with rfl | rfl
      · exact (c.T.ne_of_adj hxy rfl).elim
      · rw [hφr1, hφr2]; exact huv
      · rw [hφr1, hφr2]; exact huv.symm
      · exact (c.T.ne_of_adj hxy rfl).elim
    · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hxU
      rcases hxU with rfl | rfl
      · rw [hφr1]
        rcases hmem' y hyZ with ⟨_, hadj, _⟩ | ⟨hy2, _, _⟩
        · exact hadj
        · exact (c.no_adj_r1_V2 hy2 hxy).elim
      · rw [hφr2]
        rcases hmem' y hyZ with ⟨hy1, _, _⟩ | ⟨_, hadj, _⟩
        · exact (c.no_adj_r2_V1 (Finset.mem_filter.mp hy1).1 hxy).elim
        · exact hadj
    · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hyU
      rcases hyU with rfl | rfl
      · rw [hφr1]
        rcases hmem' x hxZ with ⟨_, hadj, _⟩ | ⟨hx2, _, _⟩
        · exact hadj.symm
        · exact (c.no_adj_r1_V2 hx2 hxy.symm).elim
      · rw [hφr2]
        rcases hmem' x hxZ with ⟨hx1, _, _⟩ | ⟨_, hadj, _⟩
        · exact (c.no_adj_r2_V1 (Finset.mem_filter.mp hx1).1 hxy.symm).elim
        · exact hadj.symm
    · rcases hmem' x hxZ with ⟨hx1, _, _⟩ | ⟨hx2, _, _⟩ <;>
      rcases hmem' y hyZ with ⟨hy1, _, _⟩ | ⟨hy2, _, _⟩
      · exact (c.no_adj_V1_V1 (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hy1).1 hxy).elim
      · exact (c.no_adj_V1_V2 (Finset.mem_filter.mp hx1).1 hy2 hxy).elim
      · exact (c.no_adj_V1_V2 (Finset.mem_filter.mp hy1).1 hx2 hxy.symm).elim
      · exact (c.no_adj_V2_V2 hx2 hy2 hxy).elim
  · intro x hx
    have hφL : ∀ p ∈ U0 ∪ Z, k ≤ c.G.degree (φ p) := by
      intro p hp
      rcases Finset.mem_union.mp hp with hpU | hpZ
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hpU
        rcases hpU with rfl | rfl
        · rw [hagree c.r1 (by simp [U0])]
          change k ≤ c.G.degree (if c.r1 = c.r1 then u else v)
          rw [if_pos rfl]
          exact (Finset.mem_filter.mp huL).2
        · rw [hagree c.r2 (by simp [U0])]
          change k ≤ c.G.degree (if c.r2 = c.r1 then u else v)
          rw [if_neg hr12_ne.symm]
          exact (Finset.mem_filter.mp hvL).2
      · have htz := hmem p hpZ
        by_cases hp1 : p ∈ c.V1'
        · simp only [target, hp1, ↓reduceIte, Finset.mem_inter] at htz
          exact (Finset.mem_filter.mp htz.2).2
        · simp only [target, hp1, ↓reduceIte, Finset.mem_inter] at htz
          exact (Finset.mem_filter.mp htz.2).2
    rcases c.layer_dists x with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hxV1, _, _⟩ | ⟨hxV2, _, _⟩ | ⟨hxW1, _, _⟩ | ⟨hxW2, _, _⟩
    · exact (hx (Finset.mem_union_left _ (by simp [U0]))).elim
    · exact (hx (Finset.mem_union_left _ (by simp [U0]))).elim
    · have hxnp : x ∉ c.V1' := fun h => hx (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      obtain ⟨hxr1, huniq⟩ := c.V1_leaf_of_not_V1' hxV1 hxnp
      exact ⟨c.r1, Finset.mem_union_left _ (by simp [U0]), hxr1, huniq,
        hφL c.r1 (Finset.mem_union_left _ (by simp [U0]))⟩
    · exact (hx (Finset.mem_union_right _ (Finset.mem_union_right _ hxV2))).elim
    · obtain ⟨p, hpV1', hxp, huniq⟩ := c.W1_unique_adj hxW1
      have hpU : p ∈ U0 ∪ Z := Finset.mem_union_right _ (Finset.mem_union_left _ hpV1')
      exact ⟨p, hpU, hxp, huniq, hφL p hpU⟩
    · obtain ⟨p, hpV2', hxp, huniq⟩ := c.W2_unique_adj hxW2
      have hpU : p ∈ U0 ∪ Z :=
        Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mp hpV2').1)
      exact ⟨p, hpU, hxp, huniq, hφL p hpU⟩

/- Step (eq:deg_B>k/4) and (eq:N): for every v ∈ NB, 4 * deg_B(v) < k, hence 2 * |B| ≤ |NB| -/
lemma degB_lt_quarter (hRQ : 2 * (c.V2.card + c.W1.card) < k) :
    ∀ v ∈ c.NB, 4 * c.degIn v c.B < k := by
  have hBind := c.B_indep hRQ
  have hV1'_le := c.card_V1'_le_W1
  have hV2'_le : c.V2'.card ≤ c.V2.card := Finset.card_filter_le _ _
  have hsum_lt : 2 * (c.V1'.card + c.V2'.card) < k := by omega
  intro v hvNB
  by_contra hge
  push Not at hge
  have hvL : v ∈ c.L := (Finset.mem_filter.mp hvNB).1
  -- Either 4 * |V1'| < k or 4 * |V2'| < k; handle both via one symmetric lemma!
  have hsym : ∀ (ra rb : Fin (k + 1)) (Va' Vb' Wa Wb Va Vb : Finset (Fin (k + 1))),
      c.T.Adj ra rb →
      4 * Va'.card < k → 2 * Vb'.card < k →
      Va' ⊆ Va → Vb' ⊆ Vb →
      (∀ x ∈ Va', c.T.Adj ra x ∧ ¬ c.T.Adj rb x) →
      (∀ x ∈ Vb', c.T.Adj rb x ∧ ¬ c.T.Adj ra x) →
      (∀ x ∈ Va', ∀ y ∈ Va', ¬ c.T.Adj x y) →
      (∀ x ∈ Vb', ∀ y ∈ Vb', ¬ c.T.Adj x y) →
      (∀ x ∈ Va', ∀ y ∈ Vb', ¬ c.T.Adj x y) →
      ra ∉ Va' → rb ∉ Va' → ra ∉ Vb' → rb ∉ Vb' → Disjoint Va' Vb' →
      (∀ x : Fin (k + 1), x ∉ ({ra, rb} : Finset _) ∪ (Va' ∪ Vb') →
        ∃ p ∈ ({ra, rb} : Finset _) ∪ (Va' ∪ Vb'), c.T.Adj x p ∧ ∀ y, c.T.Adj x y → y = p) →
      False := by
    intro ra rb Va' Vb' _ _ _ _ hrab hVa4 hVb2 _ _ hVa_adj hVb_adj hVa_ind hVb_ind hVab_ind
      hraVa hrbVa hraVb hrbVb hdisj_ab hleaves
    have hrab_ne : ra ≠ rb := c.T.ne_of_adj hrab
    let U0 : Finset (Fin (k + 1)) := {ra}
    let φ0 : Fin (k + 1) → Fin n := fun _ => v
    let Z1 : Finset (Fin (k + 1)) := insert rb Va'
    have hdisj01 : Disjoint U0 Z1 := by
      rw [Finset.disjoint_singleton_left, Finset.mem_insert]
      rintro (h | h)
      · exact hrab_ne h
      · exact hraVa h
    have hZ1card : Z1.card = Va'.card + 1 := by rw [Finset.card_insert_of_notMem hrbVa]
    have hcap1 : ∀ z ∈ Z1, Z1.card ≤ ((c.G.neighborFinset v ∩ c.B) \ U0.image φ0).card := by
      intro z _
      have himg : U0.image φ0 = {v} := by simp [U0, φ0]
      rw [himg]
      have hnv : v ∉ c.G.neighborFinset v ∩ c.B := fun h =>
        c.G.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp h).1) rfl
      rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnv, hZ1card]
      change Va'.card + 1 ≤ c.degIn v c.B
      omega
    obtain ⟨φ1, hagree1, hinj1, hmem1⟩ :=
      greedy_attach U0 Z1 φ0 (fun _ => c.G.neighborFinset v ∩ c.B) hdisj01 (by simp [U0]) hcap1
    let U1 := U0 ∪ Z1
    let u := φ1 rb
    have huB : u ∈ c.B := (Finset.mem_inter.mp (hmem1 rb (Finset.mem_insert_self rb Va'))).2
    have hdu : k ≤ 2 * c.degIn u c.L := (Finset.mem_filter.mp huB).2
    have hdisj12 : Disjoint U1 Vb' := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_union.mp hx1 with hx0 | hxZ1
      · simp only [U0, Finset.mem_singleton] at hx0; exact hraVb (hx0 ▸ hx2)
      · rcases Finset.mem_insert.mp hxZ1 with rfl | hxVa
        · exact hrbVb hx2
        · exact Finset.disjoint_left.mp hdisj_ab hxVa hx2
    have hcap2 : ∀ z ∈ Vb', Vb'.card ≤ ((c.G.neighborFinset u ∩ c.L) \ U1.image φ1).card := by
      intro z _
      have hsub : (c.G.neighborFinset u ∩ c.L) ∩ U1.image φ1 ⊆ {v} := by
        intro w hw
        rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          Finset.mem_image] at hw
        obtain ⟨⟨huw, _⟩, a, haU1, rfl⟩ := hw
        rcases Finset.mem_union.mp haU1 with ha0 | haZ1
        · simp only [U0, Finset.mem_singleton] at ha0; subst ha0
          rw [hagree1 a (by simp [U0])]; simp [φ0]
        · have haB : φ1 a ∈ c.B := (Finset.mem_inter.mp (hmem1 a haZ1)).2
          exact (hBind u huB (φ1 a) haB huw).elim
      have hinter := Finset.card_le_card hsub; rw [Finset.card_singleton] at hinter
      have hsd := Finset.card_sdiff_add_card_inter (c.G.neighborFinset u ∩ c.L) (U1.image φ1)
      change ((c.G.neighborFinset u ∩ c.L) \ U1.image φ1).card +
        ((c.G.neighborFinset u ∩ c.L) ∩ U1.image φ1).card = c.degIn u c.L at hsd
      omega
    obtain ⟨φ, hagree2, hinj2, hmem2⟩ :=
      greedy_attach U1 Vb' φ1 (fun _ => c.G.neighborFinset u ∩ c.L) hdisj12 hinj1 hcap2
    have hUeq : U1 ∪ Vb' = ({ra, rb} : Finset _) ∪ (Va' ∪ Vb') := by
      ext x; simp only [U1, U0, Z1, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    have hφra : φ ra = v := by
      rw [hagree2 ra (Finset.mem_union_left _ (by simp [U0])), hagree1 ra (by simp [U0])]
    have hφrb : φ rb = u := hagree2 rb (Finset.mem_union_right _ (Finset.mem_insert_self rb Va'))
    apply c.hno
    refine greedy_extend_leaves (U1 ∪ Vb') φ hinj2 ?_ ?_
    · intro x hx y hy hxy
      rw [hUeq] at hx hy
      have hφVa : ∀ z ∈ Va', c.G.Adj v (φ z) := fun z hz => by
        rw [hagree2 z (Finset.mem_union_right _ (Finset.mem_insert_of_mem hz))]
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem1 z (Finset.mem_insert_of_mem hz))).1
      have hφVb : ∀ z ∈ Vb', c.G.Adj u (φ z) := fun z hz =>
        (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem2 z hz)).1
      have hvu : c.G.Adj v u :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem1 rb (Finset.mem_insert_self rb Va'))).1
      rcases Finset.mem_union.mp hx with hx0 | hxab <;> rcases Finset.mem_union.mp hy with hy0 | hyab
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hy0
        rcases hx0 with rfl | rfl <;> rcases hy0 with rfl | rfl
        · exact (c.T.ne_of_adj hxy rfl).elim
        · rw [hφra, hφrb]; exact hvu
        · rw [hφra, hφrb]; exact hvu.symm
        · exact (c.T.ne_of_adj hxy rfl).elim
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
        rcases hx0 with rfl | rfl <;> rcases Finset.mem_union.mp hyab with hyVa | hyVb
        · rw [hφra]; exact hφVa y hyVa
        · exact ((hVb_adj y hyVb).2 hxy).elim
        · exact ((hVa_adj y hyVa).2 hxy).elim
        · rw [hφrb]; exact hφVb y hyVb
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy0
        rcases hy0 with rfl | rfl <;> rcases Finset.mem_union.mp hxab with hxVa | hxVb
        · rw [hφra]; exact (hφVa x hxVa).symm
        · exact ((hVb_adj x hxVb).2 hxy.symm).elim
        · exact ((hVa_adj x hxVa).2 hxy.symm).elim
        · rw [hφrb]; exact (hφVb x hxVb).symm
      · rcases Finset.mem_union.mp hxab with hxVa | hxVb <;>
        rcases Finset.mem_union.mp hyab with hyVa | hyVb
        · exact (hVa_ind x hxVa y hyVa hxy).elim
        · exact (hVab_ind x hxVa y hyVb hxy).elim
        · exact (hVab_ind y hyVa x hxVb hxy.symm).elim
        · exact (hVb_ind x hxVb y hyVb hxy).elim
    · intro x hx
      rw [hUeq] at hx
      obtain ⟨p, hp, hxp, huniq⟩ := hleaves x hx
      have hpL : φ p ∈ c.L := by
        rcases Finset.mem_union.mp hp with hp0 | hpab
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hp0
          rcases hp0 with rfl | rfl
          · rw [hφra]; exact hvL
          · rw [hφrb]; exact (Finset.mem_filter.mp huB).1
        · rcases Finset.mem_union.mp hpab with hpVa | hpVb
          · rw [hagree2 p (Finset.mem_union_right _ (Finset.mem_insert_of_mem hpVa))]
            exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hmem1 p (Finset.mem_insert_of_mem hpVa))).2).1
          · exact (Finset.mem_inter.mp (hmem2 p hpVb)).2
      exact ⟨p, hUeq ▸ hp, hxp, huniq, (Finset.mem_filter.mp hpL).2⟩
  have hleaves12 : ∀ x : Fin (k + 1), x ∉ ({c.r1, c.r2} : Finset _) ∪ (c.V1' ∪ c.V2') →
      ∃ p ∈ ({c.r1, c.r2} : Finset _) ∪ (c.V1' ∪ c.V2'), c.T.Adj x p ∧ ∀ y, c.T.Adj x y → y = p := by
    intro x hx
    rcases c.layer_dists x with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hxV1, _, _⟩ | ⟨hxV2, _, _⟩ | ⟨hxW1, _, _⟩ | ⟨hxW2, _, _⟩
    · exact (hx (by simp)).elim
    · exact (hx (by simp)).elim
    · have hnp : x ∉ c.V1' := fun h => hx (Finset.mem_union_right _ (Finset.mem_union_left _ h))
      obtain ⟨ha, hu⟩ := c.V1_leaf_of_not_V1' hxV1 hnp
      exact ⟨c.r1, by simp, ha, hu⟩
    · have hnp : x ∉ c.V2' := fun h => hx (Finset.mem_union_right _ (Finset.mem_union_right _ h))
      obtain ⟨ha, hu⟩ := c.V2_leaf_of_not_V2' hxV2 hnp
      exact ⟨c.r2, by simp, ha, hu⟩
    · obtain ⟨p, hp, ha, hu⟩ := c.W1_unique_adj hxW1
      exact ⟨p, Finset.mem_union_right _ (Finset.mem_union_left _ hp), ha, hu⟩
    · obtain ⟨p, hp, ha, hu⟩ := c.W2_unique_adj hxW2
      exact ⟨p, Finset.mem_union_right _ (Finset.mem_union_right _ hp), ha, hu⟩
  have hdisj12 : Disjoint c.V1' c.V2' := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (c.dist_of_V1 (Finset.mem_filter.mp hx1).1).1
    have h2 := (c.dist_of_V2 (Finset.mem_filter.mp hx2).1).1
    omega
  by_cases h1 : 4 * c.V1'.card < k
  · exact hsym c.r1 c.r2 c.V1' c.V2' c.W1 c.W2 c.V1 c.V2 c.hr12 h1 (by omega)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun x hx => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1,
        c.no_adj_r2_V1 (Finset.mem_filter.mp hx).1⟩)
      (fun x hx => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1,
        c.no_adj_r1_V2 (Finset.mem_filter.mp hx).1⟩)
      (fun x hx y hy => c.no_adj_V1_V1 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1)
      (fun x hx y hy => c.no_adj_V2_V2 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1)
      (fun x hx y hy => c.no_adj_V1_V2 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1)
      (fun h => by have := (c.dist_of_V1 (Finset.mem_filter.mp h).1).1; simp at this)
      (fun h => by have := (c.dist_of_V1 (Finset.mem_filter.mp h).1).2; simp at this)
      (fun h => by have := (c.dist_of_V2 (Finset.mem_filter.mp h).1).1; simp at this)
      (fun h => by have := (c.dist_of_V2 (Finset.mem_filter.mp h).1).2; simp at this)
      hdisj12 hleaves12
  · have h2 : 4 * c.V2'.card < k := by omega
    have heq_set : ({c.r2, c.r1} : Finset _) ∪ (c.V2' ∪ c.V1') =
        ({c.r1, c.r2} : Finset _) ∪ (c.V1' ∪ c.V2') := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
    exact hsym c.r2 c.r1 c.V2' c.V1' c.W2 c.W1 c.V2 c.V1 c.hr12.symm h2 (by omega)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun x hx => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1,
        c.no_adj_r1_V2 (Finset.mem_filter.mp hx).1⟩)
      (fun x hx => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2.1,
        c.no_adj_r2_V1 (Finset.mem_filter.mp hx).1⟩)
      (fun x hx y hy => c.no_adj_V2_V2 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1)
      (fun x hx y hy => c.no_adj_V1_V1 (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1)
      (fun x hx y hy hadj => c.no_adj_V1_V2 (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hx).1 hadj.symm)
      (fun h => by have := (c.dist_of_V2 (Finset.mem_filter.mp h).1).2; simp at this)
      (fun h => by have := (c.dist_of_V2 (Finset.mem_filter.mp h).1).1; simp at this)
      (fun h => by have := (c.dist_of_V1 (Finset.mem_filter.mp h).1).2; simp at this)
      (fun h => by have := (c.dist_of_V1 (Finset.mem_filter.mp h).1).1; simp at this)
      hdisj12.symm (fun x hx => by
        rw [heq_set] at hx ⊢
        exact hleaves12 x hx)

lemma two_B_le_NB (hRQ : 2 * (c.V2.card + c.W1.card) < k) : 2 * c.B.card ≤ c.NB.card := by
  have hdegB := c.degB_lt_quarter hRQ
  have h1 : c.B.card * k ≤ 2 * ∑ b ∈ c.B, c.degIn b c.NB := by
    have hle : ∑ b ∈ c.B, k ≤ ∑ b ∈ c.B, 2 * c.degIn b c.NB := by
      refine Finset.sum_le_sum fun b hb => ?_
      have hsub : c.G.neighborFinset b ∩ c.L ⊆ c.G.neighborFinset b ∩ c.NB := by
        intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw ⊢
        exact ⟨hw.1, Finset.mem_filter.mpr ⟨hw.2, b, hb, hw.1.symm⟩⟩
      have hcle : c.degIn b c.L ≤ c.degIn b c.NB := Finset.card_le_card hsub
      have hb2 : k ≤ 2 * c.degIn b c.L := (Finset.mem_filter.mp hb).2
      omega
    simpa [Finset.sum_const, smul_eq_mul, Finset.mul_sum] using hle
  have h2 : 4 * ∑ v ∈ c.NB, c.degIn v c.B ≤ c.NB.card * k := by
    have hle : ∑ v ∈ c.NB, 4 * c.degIn v c.B ≤ ∑ _v ∈ c.NB, k :=
      Finset.sum_le_sum fun v hv => le_of_lt (hdegB v hv)
    simpa [Finset.sum_const, smul_eq_mul, Finset.mul_sum] using hle
  have hsym := edge_count_symm c.G c.B c.NB
  change ∑ b ∈ c.B, c.degIn b c.NB = ∑ v ∈ c.NB, c.degIn v c.B at hsym
  have hkpos := c.hk
  nlinarith

/- Step (eq:X-C_edge): no edges between Xset and C -/
lemma no_edge_X_C (hRQ : 2 * (c.V2.card + c.W1.card) < k) :
    ∀ u ∈ c.Xset, ∀ v ∈ c.C, ¬ c.G.Adj u v := by
  intro u huX v hvC huv
  have huL : u ∈ c.L := (Finset.mem_filter.mp huX).1
  have hdu : k ≤ 2 * c.degIn u (c.C ∪ c.L) := (Finset.mem_filter.mp huX).2
  have hvS : v ∈ c.S := (Finset.mem_filter.mp hvC).1
  have hdv : k ≤ 2 * c.degIn v c.L := (Finset.mem_filter.mp hvC).2
  have hV1'_le := c.card_V1'_le_W1
  have hV1'_lt : 2 * c.V1'.card < k := by omega
  have hr12_ne : c.r1 ≠ c.r2 := c.T.ne_of_adj c.hr12
  have huv_ne : u ≠ v := c.G.ne_of_adj huv
  let U0 : Finset (Fin (k + 1)) := {c.r1, c.r2}
  let φ0 : Fin (k + 1) → Fin n := fun x => if x = c.r1 then u else v
  have hinj0 : Set.InjOn φ0 U0 := by
    intro a ha b hb hab
    simp only [U0, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [φ0, hr12_ne, hr12_ne.symm] at hab ⊢
    · exact (huv_ne hab).elim
    · exact (huv_ne hab.symm).elim
  have hdisj01 : Disjoint U0 c.V1' := by
    rw [Finset.disjoint_left]
    intro x hxU hx1
    have hd := c.dist_of_V1 (Finset.mem_filter.mp hx1).1
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hxU
    rcases hxU with rfl | rfl <;> simp at hd
  have himg0 : U0.image φ0 = {u, v} := by
    ext w; simp [U0, φ0, hr12_ne.symm, eq_comm]
  have hcap1 : ∀ z ∈ c.V1', c.V1'.card ≤ ((c.G.neighborFinset u ∩ (c.C ∪ c.L)) \ U0.image φ0).card := by
    intro z _
    rw [himg0]
    have hsub : (c.G.neighborFinset u ∩ (c.C ∪ c.L)) ∩ {u, v} ⊆ {v} := by
      intro w hw
      rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw.2 with rfl | rfl
      · exact (c.G.ne_of_adj hw.1.1 rfl).elim
      · exact Finset.mem_singleton_self _
    have hinter := Finset.card_le_card hsub; rw [Finset.card_singleton] at hinter
    have hsd := Finset.card_sdiff_add_card_inter (c.G.neighborFinset u ∩ (c.C ∪ c.L)) {u, v}
    change ((c.G.neighborFinset u ∩ (c.C ∪ c.L)) \ {u, v}).card +
      ((c.G.neighborFinset u ∩ (c.C ∪ c.L)) ∩ {u, v}).card = c.degIn u (c.C ∪ c.L) at hsd
    omega
  obtain ⟨φ1, hagree1, hinj1, hmem1⟩ :=
    greedy_attach U0 c.V1' φ0 (fun _ => c.G.neighborFinset u ∩ (c.C ∪ c.L)) hdisj01 hinj0 hcap1
  let U1 := U0 ∪ c.V1'
  let V1C : Finset (Fin (k + 1)) := c.V1'.filter fun x => φ1 x ∈ c.C
  let V1L : Finset (Fin (k + 1)) := c.V1'.filter fun x => φ1 x ∈ c.L
  let W1C : Finset (Fin (k + 1)) := c.W1.filter fun w => ∃ x ∈ V1C, c.T.Adj x w
  have hdisj_CL : Disjoint c.C c.L :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _) c.L_S_partition.1.symm
  have hV1CL_part : Disjoint V1C V1L ∧ V1C ∪ V1L = c.V1' := by
    refine ⟨by rw [Finset.disjoint_filter]; intro x _ h1 h2; exact Finset.disjoint_left.mp hdisj_CL h1 h2, ?_⟩
    ext x
    simp only [V1C, V1L, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      have hm := (Finset.mem_inter.mp (hmem1 x hx)).2
      rcases Finset.mem_union.mp hm with hC | hL
      · exact Or.inl ⟨hx, hC⟩
      · exact Or.inr ⟨hx, hL⟩
  have hV1L_le : V1L.card + W1C.card ≤ c.W1.card := by
    let W1L : Finset (Fin (k + 1)) := c.W1.filter fun w => ∃ x ∈ V1L, c.T.Adj x w
    have hdisj_W : Disjoint W1C W1L := by
      rw [Finset.disjoint_filter]
      intro w hw ⟨x1, hx1, hadj1⟩ ⟨x2, hx2, hadj2⟩
      obtain ⟨p, _, _, huniq⟩ := c.W1_unique_adj hw
      have heq : x1 = x2 := (huniq x1 hadj1.symm).trans (huniq x2 hadj2.symm).symm
      exact Finset.disjoint_left.mp hV1CL_part.1 hx1 (heq ▸ hx2)
    have hsub_W : W1C ∪ W1L ⊆ c.W1 := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle1 : V1L.card ≤ W1L.card := c.card_subset_V1'_le_children V1L (Finset.filter_subset _ _)
    have hle2 := Finset.card_le_card hsub_W
    rw [Finset.card_union_of_disjoint hdisj_W] at hle2
    omega
  -- Parent function on W1C ∪ V2 into {r2} ∪ V1C (all mapped to C!)
  let par : Fin (k + 1) → Fin (k + 1) := fun z =>
    if hz : z ∈ c.W1 then (c.W1_unique_adj hz).choose else c.r2
  have hpar_spec : ∀ z ∈ W1C ∪ c.V2,
      (z ∈ W1C ∧ par z ∈ V1C ∧ c.T.Adj z (par z)) ∨
      (z ∈ c.V2 ∧ par z = c.r2 ∧ c.T.Adj z c.r2) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzW | hzV
    · have hzW1 : z ∈ c.W1 := (Finset.mem_filter.mp hzW).1
      obtain ⟨x, hxC, hxz⟩ := (Finset.mem_filter.mp hzW).2
      have hspec := (c.W1_unique_adj hzW1).choose_spec
      have heq : x = (c.W1_unique_adj hzW1).choose := hspec.2.2 x hxz.symm
      refine Or.inl ⟨hzW, ?_, ?_⟩
      · simp only [par, hzW1, ↓reduceDIte]; exact heq ▸ hxC
      · simp only [par, hzW1, ↓reduceDIte]; exact hspec.2.1
    · have hznW1 : z ∉ c.W1 := fun h => by
        have h1 := (c.dist_of_W1 h).1
        have h2 := (c.dist_of_V2 hzV).2
        have h3 := (c.dist_of_W1 h).2
        omega
      refine Or.inr ⟨hzV, by simp [par, hznW1], (Finset.mem_filter.mp hzV).2.1.symm⟩
  let Z2 : Finset (Fin (k + 1)) := W1C ∪ c.V2
  have hdisj_W1CV2 : Disjoint W1C c.V2 := by
    rw [Finset.disjoint_left]
    intro x hxW hxV
    have h1 := (c.dist_of_W1 (Finset.mem_filter.mp hxW).1).2
    have h2 := (c.dist_of_V2 hxV).2
    omega
  have hZ2card : Z2.card = W1C.card + c.V2.card := Finset.card_union_of_disjoint hdisj_W1CV2
  have hdisj12 : Disjoint U1 Z2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_union.mp hx1 with hx0 | hxV1'
    · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hx0
      rcases Finset.mem_union.mp hx2 with hxW | hxV2
      · have hd := c.dist_of_W1 (Finset.mem_filter.mp hxW).1
        rcases hx0 with rfl | rfl <;> simp at hd
      · have hd := c.dist_of_V2 hxV2
        rcases hx0 with rfl | rfl <;> simp at hd
    · have hd1 := c.dist_of_V1 (Finset.mem_filter.mp hxV1').1
      rcases Finset.mem_union.mp hx2 with hxW | hxV2
      · have hd2 := c.dist_of_W1 (Finset.mem_filter.mp hxW).1; omega
      · have hd2 := c.dist_of_V2 hxV2; omega
  let target2 : Fin (k + 1) → Finset (Fin n) := fun z => c.G.neighborFinset (φ1 (par z)) ∩ c.L
  have hcap2 : ∀ z ∈ Z2, Z2.card ≤ (target2 z \ U1.image φ1).card := by
    intro z hz
    have hparC : φ1 (par z) ∈ c.C := by
      rcases hpar_spec z hz with ⟨_, hpC, _⟩ | ⟨_, hpr2, _⟩
      · exact (Finset.mem_filter.mp hpC).2
      · rw [hpr2, hagree1 c.r2 (by simp [U0])]; simp [φ0, hr12_ne.symm, hvC]
    have hdeg_par : k ≤ 2 * c.degIn (φ1 (par z)) c.L := (Finset.mem_filter.mp hparC).2
    have hsub : target2 z ∩ U1.image φ1 ⊆ insert u (V1L.image φ1) := by
      intro w hw
      rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_image] at hw
      obtain ⟨⟨_, hwL⟩, a, haU1, rfl⟩ := hw
      rcases Finset.mem_union.mp haU1 with ha0 | haV1'
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ha0
        rcases ha0 with rfl | rfl
        · rw [hagree1 c.r1 (by simp [U0])]; simp [φ0]
        · rw [hagree1 c.r2 (by simp [U0])] at hwL; simp [φ0, hr12_ne.symm] at hwL
          exact (Finset.disjoint_left.mp hdisj_CL hvC hwL).elim
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ1 (Finset.mem_filter.mpr ⟨haV1', hwL⟩))
    have hinter : (target2 z ∩ U1.image φ1).card ≤ V1L.card + 1 := by
      calc (target2 z ∩ U1.image φ1).card
          ≤ (insert u (V1L.image φ1)).card := Finset.card_le_card hsub
        _ ≤ (V1L.image φ1).card + 1 := Finset.card_insert_le _ _
        _ ≤ V1L.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    have hsd := Finset.card_sdiff_add_card_inter (target2 z) (U1.image φ1)
    change (target2 z \ U1.image φ1).card + (target2 z ∩ U1.image φ1).card =
      c.degIn (φ1 (par z)) c.L at hsd
    omega
  obtain ⟨φ, hagree2, hinj2, hmem2⟩ := greedy_attach U1 Z2 φ1 target2 hdisj12 hinj1 hcap2
  have hφr1 : φ c.r1 = u := by
    rw [hagree2 c.r1 (Finset.mem_union_left _ (by simp [U0])), hagree1 c.r1 (by simp [U0])]; simp [φ0]
  have hφr2 : φ c.r2 = v := by
    rw [hagree2 c.r2 (Finset.mem_union_left _ (by simp [U0])), hagree1 c.r2 (by simp [U0])]; simp [φ0, hr12_ne.symm]
  apply c.hno
  refine greedy_extend_leaves (U1 ∪ Z2) φ hinj2 ?_ ?_
  · intro x hx y hy hxy
    have hU1_adj : ∀ a ∈ U1, ∀ b ∈ U1, c.T.Adj a b → c.G.Adj (φ a) (φ b) := by
      intro a ha b hb hab
      rcases Finset.mem_union.mp ha with ha0 | ha1 <;> rcases Finset.mem_union.mp hb with hb0 | hb1
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ha0 hb0
        rcases ha0 with rfl | rfl <;> rcases hb0 with rfl | rfl
        · exact (c.T.ne_of_adj hab rfl).elim
        · rw [hφr1, hφr2]; exact huv
        · rw [hφr1, hφr2]; exact huv.symm
        · exact (c.T.ne_of_adj hab rfl).elim
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ha0
        rcases ha0 with rfl | rfl
        · rw [hφr1, hagree2 b (Finset.mem_union_right _ hb1)]
          exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem1 b hb1)).1
        · exact (c.no_adj_r2_V1 (Finset.mem_filter.mp hb1).1 hab).elim
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hb0
        rcases hb0 with rfl | rfl
        · rw [hφr1, hagree2 a (Finset.mem_union_right _ ha1)]
          exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem1 a ha1)).1).symm
        · exact (c.no_adj_r2_V1 (Finset.mem_filter.mp ha1).1 hab.symm).elim
      · exact (c.no_adj_V1_V1 (Finset.mem_filter.mp ha1).1 (Finset.mem_filter.mp hb1).1 hab).elim
    have hZ2_adj : ∀ z ∈ Z2, ∀ a ∈ U1 ∪ Z2, c.T.Adj z a → a = par z := by
      intro z hz a ha hza
      rcases hpar_spec z hz with ⟨hzW, _, _⟩ | ⟨hzV, hpr2, _⟩
      · obtain ⟨p, _, _, huniq⟩ := c.W1_unique_adj (Finset.mem_filter.mp hzW).1
        have h1 := huniq a hza
        have h2 := huniq (par z) (by
          rcases hpar_spec z hz with ⟨_, _, ha'⟩ | ⟨hzV', _, _⟩
          · exact ha'
          · exact (Finset.disjoint_left.mp hdisj_W1CV2 hzW hzV').elim)
        exact h1.trans h2.symm
      · rw [hpr2]
        have hd_z := c.dist_of_V2 hzV
        rcases Finset.mem_union.mp ha with ha1 | ha2
        · rcases Finset.mem_union.mp ha1 with ha0 | haV1'
          · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ha0
            rcases ha0 with rfl | rfl
            · exact (c.no_adj_r1_V2 hzV hza.symm).elim
            · rfl
          · exact (c.no_adj_V1_V2 (Finset.mem_filter.mp haV1').1 hzV hza.symm).elim
        · rcases Finset.mem_union.mp ha2 with haW | haV2
          · obtain ⟨p, hp, _, huniq⟩ := c.W1_unique_adj (Finset.mem_filter.mp haW).1
            have hzp : z = p := huniq z hza.symm
            have := (c.dist_of_V1 (Finset.mem_filter.mp hp).1).1
            rw [← hzp] at this; omega
          · exact (c.no_adj_V2_V2 hzV haV2 hza).elim
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact hU1_adj x hx1 y hy1 hxy
      · have hxp : x = par y := hZ2_adj y hy2 x hx hxy.symm
        subst hxp
        rw [hagree2 (par y) hx1]
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem2 y hy2)).1
    · have hyp : y = par x := hZ2_adj x hx2 y hy hxy
      subst hyp
      have hparU1 : par x ∈ U1 := by
        rcases hpar_spec x hx2 with ⟨_, hpC, _⟩ | ⟨_, hpr2, _⟩
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp hpC).1
        · rw [hpr2]; exact Finset.mem_union_left _ (by simp [U0])
      rw [hagree2 (par x) hparU1]
      exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem2 x hx2)).1).symm
  · intro x hx
    rcases c.layer_dists x with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hxV1, _, _⟩ | ⟨hxV2, _, _⟩ | ⟨hxW1, _, _⟩ | ⟨hxW2, _, _⟩
    · exact (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [U0])))).elim
    · exact (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [U0])))).elim
    · have hnp : x ∉ c.V1' := fun h => hx (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      obtain ⟨hxr1, huniq⟩ := c.V1_leaf_of_not_V1' hxV1 hnp
      exact ⟨c.r1, Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [U0])), hxr1, huniq,
        by rw [hφr1]; exact (Finset.mem_filter.mp huL).2⟩
    · exact (hx (Finset.mem_union_right _ (Finset.mem_union_right _ hxV2))).elim
    · obtain ⟨p, hpV1', hxp, huniq⟩ := c.W1_unique_adj hxW1
      have hpL : p ∈ V1L := by
        have hnpC : p ∉ V1C := fun hpC =>
          hx (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hxW1, p, hpC, hxp.symm⟩)))
        have hpU : p ∈ V1C ∪ V1L := hV1CL_part.2.symm ▸ hpV1'
        exact (Finset.mem_union.mp hpU).resolve_left hnpC
      have hpU1 : p ∈ U1 := Finset.mem_union_right _ hpV1'
      exact ⟨p, Finset.mem_union_left _ hpU1, hxp, huniq,
        by rw [hagree2 p hpU1]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hpL).2).2⟩
    · obtain ⟨p, hpV2', hxp, huniq⟩ := c.W2_unique_adj hxW2
      have hpV2 : p ∈ c.V2 := (Finset.mem_filter.mp hpV2').1
      have hpZ2 : p ∈ Z2 := Finset.mem_union_right _ hpV2
      exact ⟨p, Finset.mem_union_right _ hpZ2, hxp, huniq,
        (Finset.mem_filter.mp (Finset.mem_inter.mp (hmem2 p hpZ2)).2).2⟩

lemma Xset_eq_B (hRQ : 2 * (c.V2.card + c.W1.card) < k) : c.Xset = c.B := by
  have hno := c.no_edge_X_C hRQ
  ext v
  simp only [Xset, B, Finset.mem_filter]
  constructor
  · rintro ⟨hvL, hdeg⟩
    refine ⟨hvL, ?_⟩
    have hvX : v ∈ c.Xset := Finset.mem_filter.mpr ⟨hvL, hdeg⟩
    have heq : c.G.neighborFinset v ∩ (c.C ∪ c.L) = c.G.neighborFinset v ∩ c.L := by
      ext w
      simp only [Finset.mem_inter, Finset.mem_union, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨hvw, hwC | hwL⟩
        · exact (hno v hvX w hwC hvw).elim
        · exact ⟨hvw, hwL⟩
      · rintro ⟨hvw, hwL⟩; exact ⟨hvw, Or.inr hwL⟩
    change k ≤ 2 * (c.G.neighborFinset v ∩ (c.C ∪ c.L)).card at hdeg
    rw [heq] at hdeg
    exact hdeg
  · rintro ⟨hvL, hdeg⟩
    refine ⟨hvL, ?_⟩
    have hle : c.degIn v c.L ≤ c.degIn v (c.C ∪ c.L) :=
      Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_right)
    omega

lemma no_edge_B_C (hRQ : 2 * (c.V2.card + c.W1.card) < k) :
    ∀ u ∈ c.B, ∀ v ∈ c.C, ¬ c.G.Adj u v := by
  rw [← c.Xset_eq_B hRQ]
  exact c.no_edge_X_C hRQ

/- Step (eq:D): D is nonempty -/
lemma D_nonempty (hRQ : 2 * (c.V2.card + c.W1.card) < k) : c.D.Nonempty := by
  by_contra hDe
  rw [Finset.not_nonempty_iff_eq_empty] at hDe
  obtain ⟨s0, hs0⟩ := c.hS_ne
  have hs0S : s0 ∈ c.S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0⟩
  have hs0C : s0 ∈ c.C := by
    have : s0 ∈ c.C ∪ c.D := c.C_D_partition.2.symm ▸ hs0S
    rw [hDe, Finset.union_empty] at this
    exact this
  have hdegC : k ≤ 2 * c.degIn s0 c.L := (Finset.mem_filter.mp hs0C).2
  have hneL : (c.G.neighborFinset s0 ∩ c.L).Nonempty :=
    Finset.card_pos.mp (by change 0 < c.degIn s0 c.L; have := c.hk; omega)
  obtain ⟨a0, ha0⟩ := hneL
  rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha0
  have ha0A : a0 ∈ c.A := by
    have ha0nB : a0 ∉ c.B := fun hB => c.no_edge_B_C hRQ a0 hB s0 hs0C ha0.1.symm
    have : a0 ∈ c.A ∪ c.B := c.A_B_partition.2.symm ▸ ha0.2
    exact (Finset.mem_union.mp this).resolve_right ha0nB
  have ha0nX : a0 ∉ c.Xset := by rw [c.Xset_eq_B hRQ]; exact Finset.disjoint_left.mp c.A_B_partition.1 ha0A
  have hdegCL : 2 * c.degIn a0 (c.C ∪ c.L) < k := by
    by_contra hge
    exact ha0nX (Finset.mem_filter.mpr ⟨ha0.2, by omega⟩)
  have hCL_univ : c.C ∪ c.L = Finset.univ := by
    have hCS : c.C = c.S := by rw [← c.C_D_partition.2, hDe, Finset.union_empty]
    rw [hCS, Finset.union_comm, c.L_S_partition.2.1]
  have hdeg_all : c.degIn a0 (c.C ∪ c.L) = c.G.degree a0 := by
    rw [degIn, hCL_univ, Finset.inter_univ]; rfl
  have hge_k : k ≤ c.G.degree a0 := (Finset.mem_filter.mp ha0.2).2
  have := c.hk
  omega

/- Step (eq:config-1): there exists w ∈ NB with 4 * deg_{C ∪ L}(w) ≥ k -/
lemma exists_w_in_NB (hRQ : 2 * (c.V2.card + c.W1.card) < k) :
    ∃ w ∈ c.NB, k ≤ 4 * c.degIn w (c.C ∪ c.L) := by
  by_contra hno
  push Not at hno
  have hXeq := c.Xset_eq_B hRQ
  have hNB_sub_A : c.NB ⊆ c.A := by
    intro v hv
    obtain ⟨hvL, b, hbB, hvb⟩ := Finset.mem_filter.mp hv
    have hvnB : v ∉ c.B := fun hvB => c.B_indep hRQ v hvB b hbB hvb
    exact (Finset.mem_union.mp (c.A_B_partition.2.symm ▸ hvL)).resolve_right hvnB
  have hdeg_split_CDL : ∀ v : Fin n, c.degIn v (c.C ∪ c.L) + c.degIn v c.D = c.G.degree v := by
    intro v
    have hd : Disjoint (c.G.neighborFinset v ∩ (c.C ∪ c.L)) (c.G.neighborFinset v ∩ c.D) := by
      refine Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right ?_
      rw [Finset.disjoint_union_left]
      exact ⟨c.C_D_partition.1, Finset.disjoint_of_subset_right (Finset.filter_subset _ _) c.L_S_partition.1⟩
    rw [degIn, degIn, ← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left]
    have hun : (c.C ∪ c.L) ∪ c.D = Finset.univ := by
      ext x
      have h1 := c.L_S_partition.2.1
      have h2 := c.C_D_partition.2
      have hx : x ∈ c.L ∪ (c.C ∪ c.D) := by rw [h2, h1]; exact Finset.mem_univ x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hx ⊢
      tauto
    rw [hun, Finset.inter_univ]; rfl
  have hlow : (c.A \ c.NB).card * (2 * k) + c.NB.card * (3 * k) ≤ 4 * ∑ a ∈ c.A, c.degIn a c.D := by
    have hpart : c.A = (c.A \ c.NB) ∪ c.NB := (Finset.sdiff_union_of_subset hNB_sub_A).symm
    have hdisj : Disjoint (c.A \ c.NB) c.NB := Finset.sdiff_disjoint
    conv_rhs => rw [hpart, Finset.sum_union hdisj, mul_add]
    refine Nat.add_le_add ?_ ?_
    · have hle : ∑ a ∈ c.A \ c.NB, 2 * k ≤ ∑ a ∈ c.A \ c.NB, 4 * c.degIn a c.D := by
        refine Finset.sum_le_sum fun a ha => ?_
        have haA : a ∈ c.A := (Finset.mem_sdiff.mp ha).1
        have haL : a ∈ c.L := (Finset.mem_filter.mp haA).1
        have hanX : a ∉ c.Xset := by rw [hXeq]; exact Finset.disjoint_left.mp c.A_B_partition.1 haA
        have hlt : 2 * c.degIn a (c.C ∪ c.L) < k := by
          by_contra hge; exact hanX (Finset.mem_filter.mpr ⟨haL, by omega⟩)
        have hsp := hdeg_split_CDL a
        have hgk : k ≤ c.G.degree a := (Finset.mem_filter.mp haL).2
        omega
      simpa [Finset.sum_const, smul_eq_mul, Finset.mul_sum] using hle
    · have hle : ∑ a ∈ c.NB, 3 * k ≤ ∑ a ∈ c.NB, 4 * c.degIn a c.D := by
        refine Finset.sum_le_sum fun a ha => ?_
        have haL : a ∈ c.L := (Finset.mem_filter.mp ha).1
        have hlt := hno a ha
        have hsp := hdeg_split_CDL a
        have hgk : k ≤ c.G.degree a := (Finset.mem_filter.mp haL).2
        omega
      simpa [Finset.sum_const, smul_eq_mul, Finset.mul_sum] using hle
  have hup : 4 * ∑ d ∈ c.D, c.degIn d c.A < c.D.card * (2 * k) := by
    have hlt : ∑ d ∈ c.D, 4 * c.degIn d c.A < ∑ _d ∈ c.D, 2 * k := by
      refine Finset.sum_lt_sum_of_nonempty (c.D_nonempty hRQ) fun d hd => ?_
      have hdlt : 2 * c.degIn d c.L < k := (Finset.mem_filter.mp hd).2
      have hsub : c.degIn d c.A ≤ c.degIn d c.L :=
        Finset.card_le_card (Finset.inter_subset_inter_left (Finset.filter_subset _ _))
      omega
    simpa [Finset.sum_const, smul_eq_mul, Finset.mul_sum] using hlt
  have hsym := edge_count_symm c.G c.A c.D
  change ∑ a ∈ c.A, c.degIn a c.D = ∑ d ∈ c.D, c.degIn d c.A at hsym
  have hAsplit : (c.A \ c.NB).card + c.NB.card = c.A.card := Finset.card_sdiff_add_card_eq_card hNB_sub_A
  have h2B := c.two_B_le_NB hRQ
  have hDleS : c.D.card ≤ c.S.card := Finset.card_filter_le _ _
  have hSleL : c.S.card ≤ c.L.card := c.L_S_partition.2.2
  have hLcard : c.L.card = c.A.card + c.B.card := by
    rw [← c.A_B_partition.2, Finset.card_union_of_disjoint c.A_B_partition.1]
  have hkpos := c.hk
  nlinarith

/- Step (eq:B-C): 4 * |V1'| ≥ k -/
lemma four_V1'_ge_k (hRQ : 2 * (c.V2.card + c.W1.card) < k) : k ≤ 4 * c.V1'.card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨w, hwNB, hdw⟩ := c.exists_w_in_NB hRQ
  obtain ⟨hwL, u, huB, hwu⟩ := Finset.mem_filter.mp hwNB
  have huL : u ∈ c.L := (Finset.mem_filter.mp huB).1
  have hdu : k ≤ 2 * c.degIn u c.L := (Finset.mem_filter.mp huB).2
  have hnoBC := c.no_edge_B_C hRQ
  have hdisj_CL : Disjoint c.C c.L :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _) c.L_S_partition.1.symm
  have hr12_ne : c.r1 ≠ c.r2 := c.T.ne_of_adj c.hr12
  have hwu_ne : w ≠ u := c.G.ne_of_adj hwu
  let U0 : Finset (Fin (k + 1)) := {c.r1, c.r2}
  let φ0 : Fin (k + 1) → Fin n := fun x => if x = c.r1 then w else u
  have hinj0 : Set.InjOn φ0 U0 := by
    intro a ha b hb hab
    simp only [U0, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [φ0, hr12_ne, hr12_ne.symm] at hab ⊢
    · exact (hwu_ne hab).elim
    · exact (hwu_ne hab.symm).elim
  have hdisj01 : Disjoint U0 c.V1' := by
    rw [Finset.disjoint_left]
    intro x hxU hx1
    have hd := c.dist_of_V1 (Finset.mem_filter.mp hx1).1
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hxU
    rcases hxU with rfl | rfl <;> simp at hd
  have himg0 : U0.image φ0 = {w, u} := by ext z; simp [U0, φ0, hr12_ne.symm, eq_comm]
  have hcap1 : ∀ z ∈ c.V1', c.V1'.card ≤ ((c.G.neighborFinset w ∩ (c.C ∪ c.L)) \ U0.image φ0).card := by
    intro z _
    rw [himg0]
    have hsub : (c.G.neighborFinset w ∩ (c.C ∪ c.L)) ∩ {w, u} ⊆ {u} := by
      intro x hx
      rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx.2 with rfl | rfl
      · exact (c.G.ne_of_adj hx.1.1 rfl).elim
      · exact Finset.mem_singleton_self _
    have hinter := Finset.card_le_card hsub; rw [Finset.card_singleton] at hinter
    have hsd := Finset.card_sdiff_add_card_inter (c.G.neighborFinset w ∩ (c.C ∪ c.L)) {w, u}
    change ((c.G.neighborFinset w ∩ (c.C ∪ c.L)) \ {w, u}).card +
      ((c.G.neighborFinset w ∩ (c.C ∪ c.L)) ∩ {w, u}).card = c.degIn w (c.C ∪ c.L) at hsd
    omega
  obtain ⟨φ1, hagree1, hinj1, hmem1⟩ :=
    greedy_attach U0 c.V1' φ0 (fun _ => c.G.neighborFinset w ∩ (c.C ∪ c.L)) hdisj01 hinj0 hcap1
  let U1 := U0 ∪ c.V1'
  let V1C : Finset (Fin (k + 1)) := c.V1'.filter fun x => φ1 x ∈ c.C
  let V1L : Finset (Fin (k + 1)) := c.V1'.filter fun x => φ1 x ∈ c.L
  let W1C : Finset (Fin (k + 1)) := c.W1.filter fun z => ∃ x ∈ V1C, c.T.Adj x z
  have hV1CL_part : Disjoint V1C V1L ∧ V1C ∪ V1L = c.V1' := by
    refine ⟨by rw [Finset.disjoint_filter]; intro x _ h1 h2; exact Finset.disjoint_left.mp hdisj_CL h1 h2, ?_⟩
    ext x
    simp only [V1C, V1L, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      rcases Finset.mem_union.mp (Finset.mem_inter.mp (hmem1 x hx)).2 with hC | hL
      · exact Or.inl ⟨hx, hC⟩
      · exact Or.inr ⟨hx, hL⟩
  have hV1L_le : V1L.card + W1C.card ≤ c.W1.card := by
    let W1L : Finset (Fin (k + 1)) := c.W1.filter fun z => ∃ x ∈ V1L, c.T.Adj x z
    have hdisj_W : Disjoint W1C W1L := by
      rw [Finset.disjoint_filter]
      intro z hz ⟨x1, hx1, hadj1⟩ ⟨x2, hx2, hadj2⟩
      obtain ⟨p, _, _, huniq⟩ := c.W1_unique_adj hz
      have heq : x1 = x2 := (huniq x1 hadj1.symm).trans (huniq x2 hadj2.symm).symm
      exact Finset.disjoint_left.mp hV1CL_part.1 hx1 (heq ▸ hx2)
    have hle1 : V1L.card ≤ W1L.card := c.card_subset_V1'_le_children V1L (Finset.filter_subset _ _)
    have hle2 := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) : W1C ∪ W1L ⊆ c.W1)
    rw [Finset.card_union_of_disjoint hdisj_W] at hle2
    omega
  let par : Fin (k + 1) → Fin (k + 1) := fun z =>
    if hz : z ∈ c.W1 then (c.W1_unique_adj hz).choose else c.r2
  have hpar_spec : ∀ z ∈ W1C ∪ c.V2,
      (z ∈ W1C ∧ par z ∈ V1C ∧ c.T.Adj z (par z)) ∨
      (z ∈ c.V2 ∧ par z = c.r2 ∧ c.T.Adj z c.r2) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzW | hzV
    · have hzW1 : z ∈ c.W1 := (Finset.mem_filter.mp hzW).1
      obtain ⟨x, hxC, hxz⟩ := (Finset.mem_filter.mp hzW).2
      have hspec := (c.W1_unique_adj hzW1).choose_spec
      have heq : x = (c.W1_unique_adj hzW1).choose := hspec.2.2 x hxz.symm
      refine Or.inl ⟨hzW, ?_, ?_⟩
      · simp only [par, hzW1, ↓reduceDIte]; exact heq ▸ hxC
      · simp only [par, hzW1, ↓reduceDIte]; exact hspec.2.1
    · have hznW1 : z ∉ c.W1 := fun h => by
        have := (c.dist_of_W1 h).2; have := (c.dist_of_V2 hzV).2; omega
      refine Or.inr ⟨hzV, by simp [par, hznW1], (Finset.mem_filter.mp hzV).2.1.symm⟩
  let Z2 : Finset (Fin (k + 1)) := W1C ∪ c.V2
  have hdisj_W1CV2 : Disjoint W1C c.V2 := by
    rw [Finset.disjoint_left]
    intro x hxW hxV
    have := (c.dist_of_W1 (Finset.mem_filter.mp hxW).1).2; have := (c.dist_of_V2 hxV).2; omega
  have hZ2card : Z2.card = W1C.card + c.V2.card := Finset.card_union_of_disjoint hdisj_W1CV2
  have hdisj12 : Disjoint U1 Z2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_union.mp hx1 with hx0 | hxV1'
    · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hx0
      rcases Finset.mem_union.mp hx2 with hxW | hxV2
      · have hd := c.dist_of_W1 (Finset.mem_filter.mp hxW).1; rcases hx0 with rfl | rfl <;> simp at hd
      · have hd := c.dist_of_V2 hxV2; rcases hx0 with rfl | rfl <;> simp at hd
    · have hd1 := c.dist_of_V1 (Finset.mem_filter.mp hxV1').1
      rcases Finset.mem_union.mp hx2 with hxW | hxV2
      · have hd2 := c.dist_of_W1 (Finset.mem_filter.mp hxW).1; omega
      · have hd2 := c.dist_of_V2 hxV2; omega
  let target2 : Fin (k + 1) → Finset (Fin n) := fun z => c.G.neighborFinset (φ1 (par z)) ∩ c.L
  have hcap2 : ∀ z ∈ Z2, Z2.card ≤ (target2 z \ U1.image φ1).card := by
    intro z hz
    have hdeg_par : k ≤ 2 * c.degIn (φ1 (par z)) c.L := by
      rcases hpar_spec z hz with ⟨_, hpC, _⟩ | ⟨_, hpr2, _⟩
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hpC).2).2
      · rw [hpr2, hagree1 c.r2 (by simp [U0])]; simp [φ0, hr12_ne.symm, hdu]
    have hnu : u ∉ target2 z := by
      intro huT
      have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp huT).1
      rcases hpar_spec z hz with ⟨_, hpC, _⟩ | ⟨_, hpr2, _⟩
      · exact hnoBC u huB (φ1 (par z)) (Finset.mem_filter.mp hpC).2 hadj.symm
      · rw [hpr2, hagree1 c.r2 (by simp [U0])] at hadj
        simp only [φ0, hr12_ne.symm, ↓reduceIte] at hadj
        exact c.G.ne_of_adj hadj rfl
    have hsub : target2 z ∩ U1.image φ1 ⊆ insert w (V1L.image φ1) := by
      intro y hy
      rw [Finset.mem_inter, Finset.mem_image] at hy
      obtain ⟨hyT, a, haU1, rfl⟩ := hy
      have hyL : φ1 a ∈ c.L := (Finset.mem_inter.mp hyT).2
      rcases Finset.mem_union.mp haU1 with ha0 | haV1'
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ha0
        rcases ha0 with rfl | rfl
        · rw [hagree1 c.r1 (by simp [U0])]; simp [φ0]
        · rw [hagree1 c.r2 (by simp [U0])] at hyT; simp [φ0, hr12_ne.symm] at hyT
          exact (hnu hyT).elim
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ1 (Finset.mem_filter.mpr ⟨haV1', hyL⟩))
    have hinter : (target2 z ∩ U1.image φ1).card ≤ V1L.card + 1 := by
      calc (target2 z ∩ U1.image φ1).card
          ≤ (insert w (V1L.image φ1)).card := Finset.card_le_card hsub
        _ ≤ (V1L.image φ1).card + 1 := Finset.card_insert_le _ _
        _ ≤ V1L.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    have hsd := Finset.card_sdiff_add_card_inter (target2 z) (U1.image φ1)
    change (target2 z \ U1.image φ1).card + (target2 z ∩ U1.image φ1).card =
      c.degIn (φ1 (par z)) c.L at hsd
    omega
  obtain ⟨φ, hagree2, hinj2, hmem2⟩ := greedy_attach U1 Z2 φ1 target2 hdisj12 hinj1 hcap2
  have hφr1 : φ c.r1 = w := by
    rw [hagree2 c.r1 (Finset.mem_union_left _ (by simp [U0])), hagree1 c.r1 (by simp [U0])]; simp [φ0]
  have hφr2 : φ c.r2 = u := by
    rw [hagree2 c.r2 (Finset.mem_union_left _ (by simp [U0])), hagree1 c.r2 (by simp [U0])]; simp [φ0, hr12_ne.symm]
  apply c.hno
  refine greedy_extend_leaves (U1 ∪ Z2) φ hinj2 ?_ ?_
  · intro x hx y hy hxy
    have hU1_adj : ∀ a ∈ U1, ∀ b ∈ U1, c.T.Adj a b → c.G.Adj (φ a) (φ b) := by
      intro a ha b hb hab
      rcases Finset.mem_union.mp ha with ha0 | ha1 <;> rcases Finset.mem_union.mp hb with hb0 | hb1
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ha0 hb0
        rcases ha0 with rfl | rfl <;> rcases hb0 with rfl | rfl
        · exact (c.T.ne_of_adj hab rfl).elim
        · rw [hφr1, hφr2]; exact hwu
        · rw [hφr1, hφr2]; exact hwu.symm
        · exact (c.T.ne_of_adj hab rfl).elim
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ha0
        rcases ha0 with rfl | rfl
        · rw [hφr1, hagree2 b (Finset.mem_union_right _ hb1)]
          exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem1 b hb1)).1
        · exact (c.no_adj_r2_V1 (Finset.mem_filter.mp hb1).1 hab).elim
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hb0
        rcases hb0 with rfl | rfl
        · rw [hφr1, hagree2 a (Finset.mem_union_right _ ha1)]
          exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem1 a ha1)).1).symm
        · exact (c.no_adj_r2_V1 (Finset.mem_filter.mp ha1).1 hab.symm).elim
      · exact (c.no_adj_V1_V1 (Finset.mem_filter.mp ha1).1 (Finset.mem_filter.mp hb1).1 hab).elim
    have hZ2_adj : ∀ z ∈ Z2, ∀ a ∈ U1 ∪ Z2, c.T.Adj z a → a = par z := by
      intro z hz a ha hza
      rcases hpar_spec z hz with ⟨hzW, _, _⟩ | ⟨hzV, hpr2, _⟩
      · obtain ⟨p, _, _, huniq⟩ := c.W1_unique_adj (Finset.mem_filter.mp hzW).1
        have h1 := huniq a hza
        have h2 := huniq (par z) (by
          rcases hpar_spec z hz with ⟨_, _, ha'⟩ | ⟨hzV', _, _⟩
          · exact ha'
          · exact (Finset.disjoint_left.mp hdisj_W1CV2 hzW hzV').elim)
        exact h1.trans h2.symm
      · rw [hpr2]
        have hd_z := c.dist_of_V2 hzV
        rcases Finset.mem_union.mp ha with ha1 | ha2
        · rcases Finset.mem_union.mp ha1 with ha0 | haV1'
          · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ha0
            rcases ha0 with rfl | rfl
            · exact (c.no_adj_r1_V2 hzV hza.symm).elim
            · rfl
          · exact (c.no_adj_V1_V2 (Finset.mem_filter.mp haV1').1 hzV hza.symm).elim
        · rcases Finset.mem_union.mp ha2 with haW | haV2
          · obtain ⟨p, hp, _, huniq⟩ := c.W1_unique_adj (Finset.mem_filter.mp haW).1
            have hzp : z = p := huniq z hza.symm
            have := (c.dist_of_V1 (Finset.mem_filter.mp hp).1).1
            rw [← hzp] at this; omega
          · exact (c.no_adj_V2_V2 hzV haV2 hza).elim
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_union.mp hy with hy1 | hy2
      · exact hU1_adj x hx1 y hy1 hxy
      · have hxp : x = par y := hZ2_adj y hy2 x hx hxy.symm
        subst hxp
        rw [hagree2 (par y) hx1]
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem2 y hy2)).1
    · have hyp : y = par x := hZ2_adj x hx2 y hy hxy
      subst hyp
      have hparU1 : par x ∈ U1 := by
        rcases hpar_spec x hx2 with ⟨_, hpC, _⟩ | ⟨_, hpr2, _⟩
        · exact Finset.mem_union_right _ (Finset.mem_filter.mp hpC).1
        · rw [hpr2]; exact Finset.mem_union_left _ (by simp [U0])
      rw [hagree2 (par x) hparU1]
      exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem2 x hx2)).1).symm
  · intro x hx
    rcases c.layer_dists x with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hxV1, _, _⟩ | ⟨hxV2, _, _⟩ | ⟨hxW1, _, _⟩ | ⟨hxW2, _, _⟩
    · exact (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [U0])))).elim
    · exact (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [U0])))).elim
    · have hnp : x ∉ c.V1' := fun h => hx (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      obtain ⟨hxr1, huniq⟩ := c.V1_leaf_of_not_V1' hxV1 hnp
      exact ⟨c.r1, Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [U0])), hxr1, huniq,
        by rw [hφr1]; exact (Finset.mem_filter.mp hwL).2⟩
    · exact (hx (Finset.mem_union_right _ (Finset.mem_union_right _ hxV2))).elim
    · obtain ⟨p, hpV1', hxp, huniq⟩ := c.W1_unique_adj hxW1
      have hpL : p ∈ V1L := by
        have hnpC : p ∉ V1C := fun hpC =>
          hx (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hxW1, p, hpC, hxp.symm⟩)))
        exact (Finset.mem_union.mp (hV1CL_part.2.symm ▸ hpV1')).resolve_left hnpC
      have hpU1 : p ∈ U1 := Finset.mem_union_right _ hpV1'
      exact ⟨p, Finset.mem_union_left _ hpU1, hxp, huniq,
        by rw [hagree2 p hpU1]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hpL).2).2⟩
    · obtain ⟨p, hpV2', hxp, huniq⟩ := c.W2_unique_adj hxW2
      have hpZ2 : p ∈ Z2 := Finset.mem_union_right _ (Finset.mem_filter.mp hpV2').1
      exact ⟨p, Finset.mem_union_right _ hpZ2, hxp, huniq,
        (Finset.mem_filter.mp (Finset.mem_inter.mp (hmem2 p hpZ2)).2).2⟩

/- Step (eq:P'US): 2 * (|V1'| + |W2|) ≥ k -/
lemma two_V1'_W2_ge_k (hRQ : 2 * (c.V2.card + c.W1.card) < k) :
    k ≤ 2 * (c.V1'.card + c.W2.card) := by
  by_contra hlt
  push Not at hlt
  have h4V1' := c.four_V1'_ge_k hRQ
  have hV1'_le := c.card_V1'_le_W1
  have h4V2 : 4 * c.V2.card < k := by omega
  obtain ⟨w, hwNB, hdw⟩ := c.exists_w_in_NB hRQ
  obtain ⟨hwL, u, huB, hwu⟩ := Finset.mem_filter.mp hwNB
  have huL : u ∈ c.L := (Finset.mem_filter.mp huB).1
  have hdu : k ≤ 2 * c.degIn u c.L := (Finset.mem_filter.mp huB).2
  have hnoBC := c.no_edge_B_C hRQ
  have hdisj_CL : Disjoint c.C c.L :=
    Finset.disjoint_of_subset_left (Finset.filter_subset _ _) c.L_S_partition.1.symm
  have hr12_ne : c.r1 ≠ c.r2 := c.T.ne_of_adj c.hr12
  have hwu_ne : w ≠ u := c.G.ne_of_adj hwu
  let U0 : Finset (Fin (k + 1)) := {c.r1, c.r2}
  let φ0 : Fin (k + 1) → Fin n := fun x => if x = c.r1 then u else w
  have hinj0 : Set.InjOn φ0 U0 := by
    intro a ha b hb hab
    simp only [U0, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [φ0, hr12_ne, hr12_ne.symm] at hab ⊢
    · exact (hwu_ne hab.symm).elim
    · exact (hwu_ne hab).elim
  -- Constructive split V2 = V2C ⊔ V2L prioritizing V2 \ V2' into V2C!
  let TC : Finset (Fin n) := c.G.neighborFinset w ∩ c.C
  let TL : Finset (Fin n) := (c.G.neighborFinset w ∩ c.L).erase u
  have hdisj_TCTL : Disjoint TC TL :=
    Disjoint.mono Finset.inter_subset_right
      ((Finset.erase_subset _ _).trans Finset.inter_subset_right) hdisj_CL
  have hTCTL_card : c.V2.card ≤ TC.card + TL.card := by
    have hun : TC ∪ (c.G.neighborFinset w ∩ c.L) = c.G.neighborFinset w ∩ (c.C ∪ c.L) := by
      rw [← Finset.inter_union_distrib_left]
    have hdisj0 : Disjoint TC (c.G.neighborFinset w ∩ c.L) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_CL
    have hsum : TC.card + (c.G.neighborFinset w ∩ c.L).card = c.degIn w (c.C ∪ c.L) := by
      rw [← Finset.card_union_of_disjoint hdisj0, hun]; rfl
    have huL_in : u ∈ c.G.neighborFinset w ∩ c.L :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwu, huL⟩
    have her : TL.card = (c.G.neighborFinset w ∩ c.L).card - 1 := Finset.card_erase_of_mem huL_in
    have hpos : 1 ≤ (c.G.neighborFinset w ∩ c.L).card := Finset.card_pos.mpr ⟨u, huL_in⟩
    omega
  let s : ℕ := c.V2.card - TL.card
  have hs_le_TC : s ≤ TC.card := by omega
  have hs_le_V2 : s ≤ c.V2.card := Nat.sub_le _ _
  have hex_split : ∃ V2C : Finset (Fin (k + 1)),
      V2C ⊆ c.V2 ∧ V2C.card = s ∧ (V2C ⊆ c.V2 \ c.V2' ∨ c.V2 \ V2C ⊆ c.V2') := by
    by_cases hle : s ≤ (c.V2 \ c.V2').card
    · obtain ⟨V2C, hsub, hcard⟩ := Finset.exists_subset_card_eq hle
      exact ⟨V2C, hsub.trans Finset.sdiff_subset, hcard, Or.inl hsub⟩
    · have hsub_le : s - (c.V2 \ c.V2').card ≤ c.V2'.card := by
        have hV2_sub : c.V2' ⊆ c.V2 := Finset.filter_subset _ _
        have hadd := Finset.card_sdiff_add_card_eq_card hV2_sub
        omega
      obtain ⟨P2, hP2sub, hP2card⟩ := Finset.exists_subset_card_eq hsub_le
      have hdisj_P : Disjoint (c.V2 \ c.V2') P2 :=
        Finset.disjoint_of_subset_right hP2sub Finset.sdiff_disjoint
      refine ⟨(c.V2 \ c.V2') ∪ P2,
        Finset.union_subset Finset.sdiff_subset (hP2sub.trans (Finset.filter_subset _ _)),
        by rw [Finset.card_union_of_disjoint hdisj_P, hP2card]; omega, Or.inr ?_⟩
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_union] at hx
      by_contra hnp
      exact hx.2 (Or.inl (Finset.mem_sdiff.mpr ⟨hx.1, hnp⟩))
  obtain ⟨V2C, hV2C_sub, hV2C_card, hV2C_prop⟩ := hex_split
  let V2L : Finset (Fin (k + 1)) := c.V2 \ V2C
  have hV2L_card : V2L.card ≤ TL.card := by
    have hadd := Finset.card_sdiff_add_card_eq_card hV2C_sub
    change V2L.card + V2C.card = c.V2.card at hadd
    omega
  have himg0 : U0.image φ0 = {u, w} := by ext z; simp [U0, φ0, hr12_ne.symm, eq_comm]
  have hdisj0C : Disjoint U0 V2C := by
    rw [Finset.disjoint_left]
    intro x hx0 hxC
    have hd := c.dist_of_V2 (hV2C_sub hxC)
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hx0
    rcases hx0 with rfl | rfl <;> simp at hd
  have hcapC : ∀ z ∈ V2C, V2C.card ≤ (TC \ U0.image φ0).card := by
    intro z _
    have hdisj_TC0 : Disjoint TC (U0.image φ0) := by
      rw [himg0, Finset.disjoint_right]
      intro y hy hyTC
      have hyC : y ∈ c.C := (Finset.mem_inter.mp hyTC).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.disjoint_left.mp hdisj_CL hyC huL
      · exact Finset.disjoint_left.mp hdisj_CL hyC hwL
    rw [Finset.sdiff_eq_self_of_disjoint hdisj_TC0]
    omega
  obtain ⟨φ1, hagree1, hinj1, hmem1⟩ := greedy_attach U0 V2C φ0 (fun _ => TC) hdisj0C hinj0 hcapC
  let U1 := U0 ∪ V2C
  have hdisj1L : Disjoint U1 V2L := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, Finset.disjoint_sdiff⟩
    rw [Finset.disjoint_left]
    intro x hx0 hxL
    have hd := c.dist_of_V2 (Finset.sdiff_subset hxL)
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hx0
    rcases hx0 with rfl | rfl <;> simp at hd
  have hcapL : ∀ z ∈ V2L, V2L.card ≤ (TL \ U1.image φ1).card := by
    intro z _
    have hdisj_TL1 : Disjoint TL (U1.image φ1) := by
      rw [Finset.disjoint_right]
      intro y hy hyTL
      obtain ⟨a, haU1, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_union.mp haU1 with ha0 | haC
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ha0
        rcases ha0 with rfl | rfl
        · rw [hagree1 c.r1 (by simp [U0])] at hyTL
          simp only [φ0, ↓reduceIte, TL, Finset.mem_erase] at hyTL
          exact hyTL.1 rfl
        · rw [hagree1 c.r2 (by simp [U0])] at hyTL
          simp only [φ0, hr12_ne.symm, ↓reduceIte, TL, Finset.mem_erase, Finset.mem_inter,
            SimpleGraph.mem_neighborFinset] at hyTL
          exact c.G.ne_of_adj hyTL.2.1 rfl
      · exact Finset.disjoint_left.mp hdisj_TCTL (hmem1 a haC) hyTL
    rw [Finset.sdiff_eq_self_of_disjoint hdisj_TL1]
    exact hV2L_card
  obtain ⟨φ2, hagree2, hinj2, hmem2⟩ := greedy_attach U1 V2L φ1 (fun _ => TL) hdisj1L hinj1 hcapL
  let U2 := U1 ∪ V2L
  let W2C : Finset (Fin (k + 1)) := c.W2.filter fun z => ∃ x ∈ V2C, c.T.Adj x z
  have hV2L_W2C : 2 * (V2L.card + W2C.card + c.V1'.card) < k := by
    rcases hV2C_prop with hleafC | hV2L_sub
    · have hW2Ce : W2C = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨hzW2, x, hxC, hxz⟩ := Finset.mem_filter.mp hz
        have hxs := Finset.mem_sdiff.mp (hleafC hxC)
        exact hxs.2 (Finset.mem_filter.mpr ⟨hxs.1, z, hzW2, hxz⟩)
      have hV2L_le : V2L.card ≤ c.V2.card := Finset.card_le_card Finset.sdiff_subset
      rw [hW2Ce, Finset.card_empty]
      omega
    · let W2L : Finset (Fin (k + 1)) := c.W2.filter fun z => ∃ x ∈ V2L, c.T.Adj x z
      have hdisj_W : Disjoint W2C W2L := by
        rw [Finset.disjoint_filter]
        intro z hz ⟨x1, hx1, hadj1⟩ ⟨x2, hx2, hadj2⟩
        obtain ⟨p, _, _, huniq⟩ := c.W2_unique_adj hz
        have heq : x1 = x2 := (huniq x1 hadj1.symm).trans (huniq x2 hadj2.symm).symm
        exact (Finset.mem_sdiff.mp (heq ▸ hx2)).2 hx1
      have hle1 : V2L.card ≤ W2L.card := c.card_subset_V2'_le_children V2L hV2L_sub
      have hle2 := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) : W2C ∪ W2L ⊆ c.W2)
      rw [Finset.card_union_of_disjoint hdisj_W] at hle2
      omega
  let par : Fin (k + 1) → Fin (k + 1) := fun z =>
    if hz : z ∈ c.W2 then (c.W2_unique_adj hz).choose else c.r1
  have hpar_spec : ∀ z ∈ W2C ∪ c.V1',
      (z ∈ W2C ∧ par z ∈ V2C ∧ c.T.Adj z (par z)) ∨
      (z ∈ c.V1' ∧ par z = c.r1 ∧ c.T.Adj z c.r1) := by
    intro z hz
    rcases Finset.mem_union.mp hz with hzW | hzV
    · have hzW2 : z ∈ c.W2 := (Finset.mem_filter.mp hzW).1
      obtain ⟨x, hxC, hxz⟩ := (Finset.mem_filter.mp hzW).2
      have hspec := (c.W2_unique_adj hzW2).choose_spec
      have heq : x = (c.W2_unique_adj hzW2).choose := hspec.2.2 x hxz.symm
      refine Or.inl ⟨hzW, ?_, ?_⟩
      · simp only [par, hzW2, ↓reduceDIte]; exact heq ▸ hxC
      · simp only [par, hzW2, ↓reduceDIte]; exact hspec.2.1
    · have hznW2 : z ∉ c.W2 := fun h => by
        have := (c.dist_of_W2 h).1; have := (c.dist_of_V1 (Finset.mem_filter.mp hzV).1).1; omega
      refine Or.inr ⟨hzV, by simp [par, hznW2], (Finset.mem_filter.mp (Finset.mem_filter.mp hzV).1).2.1.symm⟩
  let Z3 : Finset (Fin (k + 1)) := W2C ∪ c.V1'
  have hdisj_W2CV1' : Disjoint W2C c.V1' := by
    rw [Finset.disjoint_left]
    intro x hxW hxV
    have := (c.dist_of_W2 (Finset.mem_filter.mp hxW).1).1
    have := (c.dist_of_V1 (Finset.mem_filter.mp hxV).1).1; omega
  have hZ3card : Z3.card = W2C.card + c.V1'.card := Finset.card_union_of_disjoint hdisj_W2CV1'
  have hU2eq : U2 = U0 ∪ c.V2 := by
    ext x
    simp only [U2, U1, V2L, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ((h | h) | ⟨h, _⟩)
      · exact Or.inl h
      · exact Or.inr (hV2C_sub h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases hxC : x ∈ V2C
        · exact Or.inl (Or.inr hxC)
        · exact Or.inr ⟨h, hxC⟩
  have hdisj23 : Disjoint U2 Z3 := by
    rw [hU2eq, Finset.disjoint_left]
    intro x hx2 hx3
    rcases Finset.mem_union.mp hx2 with hx0 | hxV2
    · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hx0
      rcases Finset.mem_union.mp hx3 with hxW | hxV1'
      · have hd := c.dist_of_W2 (Finset.mem_filter.mp hxW).1; rcases hx0 with rfl | rfl <;> simp at hd
      · have hd := c.dist_of_V1 (Finset.mem_filter.mp hxV1').1; rcases hx0 with rfl | rfl <;> simp at hd
    · have hd2 := c.dist_of_V2 hxV2
      rcases Finset.mem_union.mp hx3 with hxW | hxV1'
      · have hd3 := c.dist_of_W2 (Finset.mem_filter.mp hxW).1; omega
      · have hd3 := c.dist_of_V1 (Finset.mem_filter.mp hxV1').1; omega
  let target3 : Fin (k + 1) → Finset (Fin n) := fun z => c.G.neighborFinset (φ2 (par z)) ∩ c.L
  have hφ2_r1 : φ2 c.r1 = u := by
    rw [hagree2 c.r1 (Finset.mem_union_left _ (by simp [U0])), hagree1 c.r1 (by simp [U0])]; simp [φ0]
  have hφ2_r2 : φ2 c.r2 = w := by
    rw [hagree2 c.r2 (Finset.mem_union_left _ (by simp [U0])), hagree1 c.r2 (by simp [U0])]; simp [φ0, hr12_ne.symm]
  have hcap3 : ∀ z ∈ Z3, Z3.card ≤ (target3 z \ U2.image φ2).card := by
    intro z hz
    have hdeg_par : k ≤ 2 * c.degIn (φ2 (par z)) c.L := by
      rcases hpar_spec z hz with ⟨_, hpC, _⟩ | ⟨_, hpr1, _⟩
      · rw [hagree2 (par z) (Finset.mem_union_right _ hpC)]
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hmem1 (par z) hpC)).2).2
      · rw [hpr1, hφ2_r1]; exact hdu
    have hnu : u ∉ target3 z := by
      intro huT
      have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp huT).1
      rcases hpar_spec z hz with ⟨_, hpC, _⟩ | ⟨_, hpr1, _⟩
      · rw [hagree2 (par z) (Finset.mem_union_right _ hpC)] at hadj
        exact hnoBC u huB (φ1 (par z)) (Finset.mem_inter.mp (hmem1 (par z) hpC)).2 hadj.symm
      · rw [hpr1, hφ2_r1] at hadj
        exact c.G.ne_of_adj hadj rfl
    have hsub : target3 z ∩ U2.image φ2 ⊆ insert w (V2L.image φ2) := by
      intro y hy
      rw [Finset.mem_inter, Finset.mem_image] at hy
      obtain ⟨hyT, a, haU2, rfl⟩ := hy
      have hyL : φ2 a ∈ c.L := (Finset.mem_inter.mp hyT).2
      rcases Finset.mem_union.mp haU2 with ha1 | haL
      · rcases Finset.mem_union.mp ha1 with ha0 | haC
        · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ha0
          rcases ha0 with rfl | rfl
          · rw [hφ2_r1] at hyT; exact (hnu hyT).elim
          · rw [hφ2_r2]; exact Finset.mem_insert_self _ _
        · rw [hagree2 a (Finset.mem_union_right _ haC)] at hyL
          exact (Finset.disjoint_left.mp hdisj_CL (Finset.mem_inter.mp (hmem1 a haC)).2 hyL).elim
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ2 haL)
    have hinter : (target3 z ∩ U2.image φ2).card ≤ V2L.card + 1 := by
      calc (target3 z ∩ U2.image φ2).card
          ≤ (insert w (V2L.image φ2)).card := Finset.card_le_card hsub
        _ ≤ (V2L.image φ2).card + 1 := Finset.card_insert_le _ _
        _ ≤ V2L.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    have hsd := Finset.card_sdiff_add_card_inter (target3 z) (U2.image φ2)
    change (target3 z \ U2.image φ2).card + (target3 z ∩ U2.image φ2).card =
      c.degIn (φ2 (par z)) c.L at hsd
    have := hV2L_W2C
    omega
  obtain ⟨φ, hagree3, hinj3, hmem3⟩ := greedy_attach U2 Z3 φ2 target3 hdisj23 hinj2 hcap3
  have hφr1 : φ c.r1 = u := by rw [hagree3 c.r1 (by rw [hU2eq]; simp [U0]), hφ2_r1]
  have hφr2 : φ c.r2 = w := by rw [hagree3 c.r2 (by rw [hU2eq]; simp [U0]), hφ2_r2]
  apply c.hno
  refine greedy_extend_leaves (U2 ∪ Z3) φ hinj3 ?_ ?_
  · intro x hx y hy hxy
    have hU2_adj : ∀ a ∈ U2, ∀ b ∈ U2, c.T.Adj a b → c.G.Adj (φ a) (φ b) := by
      intro a ha b hb hab
      rw [hU2eq] at ha hb
      have hV2_adj : ∀ v ∈ c.V2, c.G.Adj w (φ v) := by
        intro v hv
        by_cases hvC : v ∈ V2C
        · rw [hagree3 v (Finset.mem_union_left _ (Finset.mem_union_right _ hvC)),
            hagree2 v (Finset.mem_union_right _ hvC)]
          exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem1 v hvC)).1
        · have hvL : v ∈ V2L := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
          rw [hagree3 v (Finset.mem_union_right _ hvL)]
          exact (SimpleGraph.mem_neighborFinset _ _ _).mp
            (Finset.mem_inter.mp (Finset.mem_erase.mp (hmem2 v hvL)).2).1
      rcases Finset.mem_union.mp ha with ha0 | ha2 <;> rcases Finset.mem_union.mp hb with hb0 | hb2
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ha0 hb0
        rcases ha0 with rfl | rfl <;> rcases hb0 with rfl | rfl
        · exact (c.T.ne_of_adj hab rfl).elim
        · rw [hφr1, hφr2]; exact hwu.symm
        · rw [hφr1, hφr2]; exact hwu
        · exact (c.T.ne_of_adj hab rfl).elim
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ha0
        rcases ha0 with rfl | rfl
        · exact (c.no_adj_r1_V2 hb2 hab).elim
        · rw [hφr2]; exact hV2_adj b hb2
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hb0
        rcases hb0 with rfl | rfl
        · exact (c.no_adj_r1_V2 ha2 hab.symm).elim
        · rw [hφr2]; exact (hV2_adj a ha2).symm
      · exact (c.no_adj_V2_V2 ha2 hb2 hab).elim
    have hZ3_adj : ∀ z ∈ Z3, ∀ a ∈ U2 ∪ Z3, c.T.Adj z a → a = par z := by
      intro z hz a ha hza
      rcases hpar_spec z hz with ⟨hzW, _, _⟩ | ⟨hzV, hpr1, _⟩
      · obtain ⟨p, _, _, huniq⟩ := c.W2_unique_adj (Finset.mem_filter.mp hzW).1
        have h1 := huniq a hza
        have h2 := huniq (par z) (by
          rcases hpar_spec z hz with ⟨_, _, ha'⟩ | ⟨hzV', _, _⟩
          · exact ha'
          · exact (Finset.disjoint_left.mp hdisj_W2CV1' hzW hzV').elim)
        exact h1.trans h2.symm
      · rw [hpr1]
        have hzV1 : z ∈ c.V1 := (Finset.mem_filter.mp hzV).1
        rcases Finset.mem_union.mp ha with ha2 | ha3
        · rw [hU2eq] at ha2
          rcases Finset.mem_union.mp ha2 with ha0 | haV2
          · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ha0
            rcases ha0 with rfl | rfl
            · rfl
            · exact (c.no_adj_r2_V1 hzV1 hza.symm).elim
          · exact (c.no_adj_V1_V2 hzV1 haV2 hza).elim
        · rcases Finset.mem_union.mp ha3 with haW | haV1'
          · obtain ⟨p, hp, _, huniq⟩ := c.W2_unique_adj (Finset.mem_filter.mp haW).1
            have hzp : z = p := huniq z hza.symm
            have := (c.dist_of_V2 (Finset.mem_filter.mp hp).1).1
            have := (c.dist_of_V1 hzV1).1
            rw [← hzp] at *; omega
          · exact (c.no_adj_V1_V1 hzV1 (Finset.mem_filter.mp haV1').1 hza).elim
    rcases Finset.mem_union.mp hx with hx2 | hx3
    · rcases Finset.mem_union.mp hy with hy2 | hy3
      · exact hU2_adj x hx2 y hy2 hxy
      · have hxp : x = par y := hZ3_adj y hy3 x hx hxy.symm
        subst hxp
        rw [hagree3 (par y) hx2]
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem3 y hy3)).1
    · have hyp : y = par x := hZ3_adj x hx3 y hy hxy
      subst hyp
      have hparU2 : par x ∈ U2 := by
        rcases hpar_spec x hx3 with ⟨_, hpC, _⟩ | ⟨_, hpr1, _⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hpC)
        · rw [hpr1, hU2eq]; simp [U0]
      rw [hagree3 (par x) hparU2]
      exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem3 x hx3)).1).symm
  · intro x hx
    rcases c.layer_dists x with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hxV1, _, _⟩ | ⟨hxV2, _, _⟩ | ⟨hxW1, _, _⟩ | ⟨hxW2, _, _⟩
    · exact (hx (Finset.mem_union_left _ (by rw [hU2eq]; simp [U0]))).elim
    · exact (hx (Finset.mem_union_left _ (by rw [hU2eq]; simp [U0]))).elim
    · have hnp : x ∉ c.V1' := fun h => hx (Finset.mem_union_right _ (Finset.mem_union_right _ h))
      obtain ⟨hxr1, huniq⟩ := c.V1_leaf_of_not_V1' hxV1 hnp
      exact ⟨c.r1, Finset.mem_union_left _ (by rw [hU2eq]; simp [U0]), hxr1, huniq,
        by rw [hφr1]; exact (Finset.mem_filter.mp huL).2⟩
    · exact (hx (Finset.mem_union_left _ (by rw [hU2eq]; exact Finset.mem_union_right _ hxV2))).elim
    · obtain ⟨p, hpV1', hxp, huniq⟩ := c.W1_unique_adj hxW1
      have hpZ3 : p ∈ Z3 := Finset.mem_union_right _ hpV1'
      exact ⟨p, Finset.mem_union_right _ hpZ3, hxp, huniq,
        (Finset.mem_filter.mp (Finset.mem_inter.mp (hmem3 p hpZ3)).2).2⟩
    · obtain ⟨p, hpV2', hxp, huniq⟩ := c.W2_unique_adj hxW2
      have hpV2 : p ∈ c.V2 := (Finset.mem_filter.mp hpV2').1
      have hpL : p ∈ V2L := by
        have hnpC : p ∉ V2C := fun hpC =>
          hx (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hxW2, p, hpC, hxp.symm⟩)))
        exact Finset.mem_sdiff.mpr ⟨hpV2, hnpC⟩
      have hpU2 : p ∈ U2 := Finset.mem_union_right _ hpL
      exact ⟨p, Finset.mem_union_left _ hpU2, hxp, huniq, by
        rw [hagree3 p hpU2]
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_erase.mp (hmem2 p hpL)).2).2).2⟩

/- Step (eq:QP): 2 * (|V1| + |V2|) < k -/
lemma two_V1_V2_lt_k (hRQ : 2 * (c.V2.card + c.W1.card) < k) :
    2 * (c.V1.card + c.V2.card) < k := by
  have h1 := c.two_V1'_W2_ge_k hRQ
  have h2 := c.card_V1'_le_W1
  have htot := c.total_layer_card
  have hV1'_le_V1 : c.V1'.card ≤ c.V1.card := Finset.card_filter_le _ _
  omega

/- Step (eq:no-vertex): for every v ∈ Ntilde, 4 * deg_L(v) < k -/
lemma degL_Ntilde_lt_quarter (hRQ : 2 * (c.V2.card + c.W1.card) < k) :
    ∀ v ∈ c.Ntilde, 4 * c.degIn v c.L < k := by
  have h4V1' := c.four_V1'_ge_k hRQ
  have hV1'_le := c.card_V1'_le_W1
  have h4V2 : 4 * c.V2.card < k := by omega
  have h2V1V2 := c.two_V1_V2_lt_k hRQ
  intro v hvN
  by_contra hge
  push Not at hge
  obtain ⟨hvL, u, huBC, hvu⟩ := Finset.mem_filter.mp hvN
  have hdu : k ≤ 2 * c.degIn u c.L := by
    rcases Finset.mem_union.mp huBC with huB | huC
    · exact (Finset.mem_filter.mp huB).2
    · exact (Finset.mem_filter.mp huC).2
  have hr12_ne : c.r1 ≠ c.r2 := c.T.ne_of_adj c.hr12
  have hvu_ne : v ≠ u := c.G.ne_of_adj hvu
  let U0 : Finset (Fin (k + 1)) := {c.r1, c.r2}
  let φ0 : Fin (k + 1) → Fin n := fun x => if x = c.r1 then u else v
  have hinj0 : Set.InjOn φ0 U0 := by
    intro a ha b hb hab
    simp only [U0, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [φ0, hr12_ne, hr12_ne.symm] at hab ⊢
    · exact (hvu_ne hab.symm).elim
    · exact (hvu_ne hab).elim
  have hdisj0V2 : Disjoint U0 c.V2 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx2
    have hd := c.dist_of_V2 hx2
    simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hx0
    rcases hx0 with rfl | rfl <;> simp at hd
  have himg0 : U0.image φ0 = {u, v} := by ext z; simp [U0, φ0, hr12_ne.symm, eq_comm]
  have hcap1 : ∀ z ∈ c.V2, c.V2.card ≤ ((c.G.neighborFinset v ∩ c.L) \ U0.image φ0).card := by
    intro z _
    rw [himg0]
    have hsub : (c.G.neighborFinset v ∩ c.L) ∩ {u, v} ⊆ {u} := by
      intro y hy
      rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy.2 with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exact (c.G.ne_of_adj hy.1.1 rfl).elim
    have hinter := Finset.card_le_card hsub; rw [Finset.card_singleton] at hinter
    have hsd := Finset.card_sdiff_add_card_inter (c.G.neighborFinset v ∩ c.L) {u, v}
    change ((c.G.neighborFinset v ∩ c.L) \ {u, v}).card +
      ((c.G.neighborFinset v ∩ c.L) ∩ {u, v}).card = c.degIn v c.L at hsd
    omega
  obtain ⟨φ1, hagree1, hinj1, hmem1⟩ :=
    greedy_attach U0 c.V2 φ0 (fun _ => c.G.neighborFinset v ∩ c.L) hdisj0V2 hinj0 hcap1
  let U1 := U0 ∪ c.V2
  have hdisj1V1 : Disjoint U1 c.V1 := by
    rw [Finset.disjoint_left]
    intro x hx1 hxV1
    have hd1 := c.dist_of_V1 hxV1
    rcases Finset.mem_union.mp hx1 with hx0 | hxV2
    · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hx0
      rcases hx0 with rfl | rfl <;> simp at hd1
    · have hd2 := c.dist_of_V2 hxV2; omega
  have hcap2 : ∀ z ∈ c.V1, c.V1.card ≤ ((c.G.neighborFinset u ∩ c.L) \ U1.image φ1).card := by
    intro z _
    have hsub : (c.G.neighborFinset u ∩ c.L) ∩ U1.image φ1 ⊆ insert v (c.V2.image φ1) := by
      intro y hy
      rw [Finset.mem_inter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_image] at hy
      obtain ⟨⟨huy, _⟩, a, haU1, rfl⟩ := hy
      rcases Finset.mem_union.mp haU1 with ha0 | haV2
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at ha0
        rcases ha0 with rfl | rfl
        · rw [hagree1 c.r1 (by simp [U0])] at huy; simp only [φ0, ↓reduceIte] at huy
          exact (c.G.ne_of_adj huy rfl).elim
        · rw [hagree1 c.r2 (by simp [U0])]; simp [φ0, hr12_ne.symm]
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ1 haV2)
    have hinter : ((c.G.neighborFinset u ∩ c.L) ∩ U1.image φ1).card ≤ c.V2.card + 1 := by
      calc ((c.G.neighborFinset u ∩ c.L) ∩ U1.image φ1).card
          ≤ (insert v (c.V2.image φ1)).card := Finset.card_le_card hsub
        _ ≤ (c.V2.image φ1).card + 1 := Finset.card_insert_le _ _
        _ ≤ c.V2.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    have hsd := Finset.card_sdiff_add_card_inter (c.G.neighborFinset u ∩ c.L) (U1.image φ1)
    change ((c.G.neighborFinset u ∩ c.L) \ U1.image φ1).card +
      ((c.G.neighborFinset u ∩ c.L) ∩ U1.image φ1).card = c.degIn u c.L at hsd
    omega
  obtain ⟨φ, hagree2, hinj2, hmem2⟩ :=
    greedy_attach U1 c.V1 φ1 (fun _ => c.G.neighborFinset u ∩ c.L) hdisj1V1 hinj1 hcap2
  have hφr1 : φ c.r1 = u := by
    rw [hagree2 c.r1 (Finset.mem_union_left _ (by simp [U0])), hagree1 c.r1 (by simp [U0])]; simp [φ0]
  have hφr2 : φ c.r2 = v := by
    rw [hagree2 c.r2 (Finset.mem_union_left _ (by simp [U0])), hagree1 c.r2 (by simp [U0])]; simp [φ0, hr12_ne.symm]
  apply c.hno
  refine greedy_extend_leaves (U1 ∪ c.V1) φ hinj2 ?_ ?_
  · intro x hx y hy hxy
    have hV2_adj : ∀ z ∈ c.V2, c.G.Adj v (φ z) := fun z hz => by
      rw [hagree2 z (Finset.mem_union_right _ hz)]
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem1 z hz)).1
    have hV1_adj : ∀ z ∈ c.V1, c.G.Adj u (φ z) := fun z hz =>
      (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hmem2 z hz)).1
    rcases Finset.mem_union.mp hx with hx1 | hxV1 <;> rcases Finset.mem_union.mp hy with hy1 | hyV1
    · rcases Finset.mem_union.mp hx1 with hx0 | hxV2 <;> rcases Finset.mem_union.mp hy1 with hy0 | hyV2
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hx0 hy0
        rcases hx0 with rfl | rfl <;> rcases hy0 with rfl | rfl
        · exact (c.T.ne_of_adj hxy rfl).elim
        · rw [hφr1, hφr2]; exact hvu.symm
        · rw [hφr1, hφr2]; exact hvu
        · exact (c.T.ne_of_adj hxy rfl).elim
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hx0
        rcases hx0 with rfl | rfl
        · exact (c.no_adj_r1_V2 hyV2 hxy).elim
        · rw [hφr2]; exact hV2_adj y hyV2
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hy0
        rcases hy0 with rfl | rfl
        · exact (c.no_adj_r1_V2 hxV2 hxy.symm).elim
        · rw [hφr2]; exact (hV2_adj x hxV2).symm
      · exact (c.no_adj_V2_V2 hxV2 hyV2 hxy).elim
    · rcases Finset.mem_union.mp hx1 with hx0 | hxV2
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hx0
        rcases hx0 with rfl | rfl
        · rw [hφr1]; exact hV1_adj y hyV1
        · exact (c.no_adj_r2_V1 hyV1 hxy).elim
      · exact (c.no_adj_V1_V2 hyV1 hxV2 hxy.symm).elim
    · rcases Finset.mem_union.mp hy1 with hy0 | hyV2
      · simp only [U0, Finset.mem_insert, Finset.mem_singleton] at hy0
        rcases hy0 with rfl | rfl
        · rw [hφr1]; exact (hV1_adj x hxV1).symm
        · exact (c.no_adj_r2_V1 hxV1 hxy.symm).elim
      · exact (c.no_adj_V1_V2 hxV1 hyV2 hxy).elim
    · exact (c.no_adj_V1_V1 hxV1 hyV1 hxy).elim
  · intro x hx
    rcases c.layer_dists x with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨hxV1, _, _⟩ | ⟨hxV2, _, _⟩ | ⟨hxW1, _, _⟩ | ⟨hxW2, _, _⟩
    · exact (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [U0])))).elim
    · exact (hx (Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [U0])))).elim
    · exact (hx (Finset.mem_union_right _ hxV1)).elim
    · exact (hx (Finset.mem_union_left _ (Finset.mem_union_right _ hxV2))).elim
    · obtain ⟨p, hpV1', hxp, huniq⟩ := c.W1_unique_adj hxW1
      have hpV1 : p ∈ c.V1 := (Finset.mem_filter.mp hpV1').1
      exact ⟨p, Finset.mem_union_right _ hpV1, hxp, huniq,
        (Finset.mem_filter.mp (Finset.mem_inter.mp (hmem2 p hpV1)).2).2⟩
    · obtain ⟨p, hpV2', hxp, huniq⟩ := c.W2_unique_adj hxW2
      have hpV2 : p ∈ c.V2 := (Finset.mem_filter.mp hpV2').1
      have hpU1 : p ∈ U1 := Finset.mem_union_right _ hpV2
      exact ⟨p, Finset.mem_union_left _ hpU1, hxp, huniq,
        by rw [hagree2 p hpU1]; exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hmem1 p hpV2)).2).2⟩

/- Final double-counting contradiction under WLOG `2 * (|V2| + |W1|) < k` -/
lemma contradiction_of_RQ (hRQ : 2 * (c.V2.card + c.W1.card) < k) : False := by
  have hBind := c.B_indep hRQ
  have hXeq := c.Xset_eq_B hRQ
  have hnoBC := c.no_edge_B_C hRQ
  have hNt := c.degL_Ntilde_lt_quarter hRQ
  have hDne := c.D_nonempty hRQ
  have hNt_sub_A : c.Ntilde ⊆ c.A := by
    intro v hv
    obtain ⟨hvL, u, huBC, hvu⟩ := Finset.mem_filter.mp hv
    have hvnB : v ∉ c.B := fun hvB => by
      rcases Finset.mem_union.mp huBC with huB | huC
      · exact hBind v hvB u huB hvu
      · exact hnoBC v hvB u huC hvu
    exact (Finset.mem_union.mp (c.A_B_partition.2.symm ▸ hvL)).resolve_right hvnB
  have hdisj_BC : Disjoint c.B c.C :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) c.L_S_partition.1
  have hdeg_split_AS : ∀ a ∈ c.A, c.degIn a c.C + c.degIn a c.D = c.degIn a c.S := by
    intro a _
    rw [degIn, degIn, degIn, ← Finset.card_union_of_disjoint
      (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right c.C_D_partition.1),
      ← Finset.inter_union_distrib_left, c.C_D_partition.2]
  -- Bound 1: 4 * e(D, L) ≤ 2 * |D| * k
  have hED_up : 4 * ∑ d ∈ c.D, c.degIn d c.L ≤ c.D.card * (2 * k) := by
    have hle : ∑ d ∈ c.D, 4 * c.degIn d c.L ≤ ∑ _d ∈ c.D, 2 * k :=
      Finset.sum_le_sum fun d hd => by have := (Finset.mem_filter.mp hd).2; omega
    simpa [Finset.sum_const, smul_eq_mul, Finset.mul_sum] using hle
  -- Bound 2: lower bound on 4 * e(D, L) = 4 * e(A \ Ntilde, D) + 4 * e(Ntilde, D) + 4 * e(B, D)
  have hED_low : (c.A \ c.Ntilde).card * (2 * k) + c.Ntilde.card * (3 * k) + c.B.card * (4 * k) ≤
      4 * ∑ x ∈ c.L, c.degIn x c.D + 4 * ∑ x ∈ c.Ntilde, c.degIn x (c.B ∪ c.C) := by
    have hLpart : c.L = c.A ∪ c.B := c.A_B_partition.2.symm
    have hApart : c.A = (c.A \ c.Ntilde) ∪ c.Ntilde := (Finset.sdiff_union_of_subset hNt_sub_A).symm
    have hsumL : ∑ x ∈ c.L, c.degIn x c.D =
        ∑ x ∈ c.A \ c.Ntilde, c.degIn x c.D + ∑ x ∈ c.Ntilde, c.degIn x c.D +
        ∑ x ∈ c.B, c.degIn x c.D := by
      conv_lhs => rw [hLpart, Finset.sum_union c.A_B_partition.1, hApart,
        Finset.sum_union Finset.sdiff_disjoint]
    have hsumBC : ∑ x ∈ c.Ntilde, c.degIn x (c.B ∪ c.C) =
        ∑ x ∈ c.Ntilde, c.degIn x c.B + ∑ x ∈ c.Ntilde, c.degIn x c.C := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [degIn, degIn, degIn, Finset.inter_union_distrib_left,
        Finset.card_union_of_disjoint
          (Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_BC)]
    have hsym_BNt : ∑ b ∈ c.B, c.degIn b c.Ntilde = ∑ x ∈ c.Ntilde, c.degIn x c.B :=
      edge_count_symm c.G c.B c.Ntilde
    -- For a ∈ A \ Ntilde: deg_C(a) = 0, deg_L(a) < k/2, so 4 * deg_D(a) ≥ 2 * k
    have h1 : (c.A \ c.Ntilde).card * (2 * k) ≤ 4 * ∑ a ∈ c.A \ c.Ntilde, c.degIn a c.D := by
      have hle : ∑ a ∈ c.A \ c.Ntilde, 2 * k ≤ ∑ a ∈ c.A \ c.Ntilde, 4 * c.degIn a c.D := by
        refine Finset.sum_le_sum fun a ha => ?_
        have haA : a ∈ c.A := (Finset.mem_sdiff.mp ha).1
        have hanN : a ∉ c.Ntilde := (Finset.mem_sdiff.mp ha).2
        have haL : a ∈ c.L := (Finset.mem_filter.mp haA).1
        have hdegC0 : c.degIn a c.C = 0 := by
          rw [degIn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro u hu
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
          exact hanN (Finset.mem_filter.mpr ⟨haL, u, Finset.mem_union_right _ hu.2, hu.1⟩)
        have hsp := c.deg_split a
        have hsp2 := hdeg_split_AS a haA
        have ha_lt : 2 * c.degIn a c.L < k := (Finset.mem_filter.mp haA).2
        have ha_gk : k ≤ c.G.degree a := (Finset.mem_filter.mp haL).2
        omega
      simpa [Finset.sum_const, smul_eq_mul, Finset.mul_sum] using hle
    -- For a ∈ Ntilde: 4 * deg_L(a) < k, so 4 * (deg_D(a) + deg_C(a)) ≥ 3 * k
    have h2 : c.Ntilde.card * (3 * k) ≤
        4 * ∑ a ∈ c.Ntilde, c.degIn a c.D + 4 * ∑ a ∈ c.Ntilde, c.degIn a c.C := by
      have hle : ∑ a ∈ c.Ntilde, 3 * k ≤ ∑ a ∈ c.Ntilde, (4 * c.degIn a c.D + 4 * c.degIn a c.C) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have haA : a ∈ c.A := hNt_sub_A ha
        have haL : a ∈ c.L := (Finset.mem_filter.mp ha).1
        have hlt := hNt a ha
        have hsp := c.deg_split a
        have hsp2 := hdeg_split_AS a haA
        have ha_gk : k ≤ c.G.degree a := (Finset.mem_filter.mp haL).2
        omega
      simpa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.mul_sum] using hle
    -- For b ∈ B: N(b) ⊆ Ntilde ∪ D, so deg_D(b) + deg_Ntilde(b) ≥ k
    have h3 : c.B.card * (4 * k) ≤
        4 * ∑ b ∈ c.B, c.degIn b c.D + 4 * ∑ b ∈ c.B, c.degIn b c.Ntilde := by
      have hle : ∑ b ∈ c.B, 4 * k ≤ ∑ b ∈ c.B, (4 * c.degIn b c.D + 4 * c.degIn b c.Ntilde) := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hbL : b ∈ c.L := (Finset.mem_filter.mp hb).1
        have hsub : c.G.neighborFinset b ⊆ (c.G.neighborFinset b ∩ c.D) ∪ (c.G.neighborFinset b ∩ c.Ntilde) := by
          intro w hw
          have hbw : c.G.Adj b w := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          rcases Finset.mem_union.mp (c.L_S_partition.2.1.symm ▸ Finset.mem_univ w) with hwL | hwS
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr
              ⟨hw, Finset.mem_filter.mpr ⟨hwL, b, Finset.mem_union_left _ hb, hbw.symm⟩⟩)
          · rcases Finset.mem_union.mp (c.C_D_partition.2.symm ▸ hwS) with hwC | hwD
            · exact (hnoBC b hb w hwC hbw).elim
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hw, hwD⟩)
        have hcle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hgk : k ≤ (c.G.neighborFinset b).card := (Finset.mem_filter.mp hbL).2
        change (c.G.neighborFinset b).card ≤ c.degIn b c.D + c.degIn b c.Ntilde at hcle
        omega
      simpa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.mul_sum] using hle
    rw [hsumL, hsumBC, ← hsym_BNt]
    omega
  -- Bound 3: for x ∈ Ntilde ⊆ A = L \ Xset, 2 * deg_{B ∪ C}(x) < k, so 4 * e(Ntilde, B ∪ C) ≤ 2 * |Ntilde| * k
  have hBC_up : 4 * ∑ x ∈ c.Ntilde, c.degIn x (c.B ∪ c.C) ≤ c.Ntilde.card * (2 * k) := by
    have hle : ∑ x ∈ c.Ntilde, 4 * c.degIn x (c.B ∪ c.C) ≤ ∑ _x ∈ c.Ntilde, 2 * k := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hxA : x ∈ c.A := hNt_sub_A hx
      have hxL : x ∈ c.L := (Finset.mem_filter.mp hx).1
      have hxnX : x ∉ c.Xset := by rw [hXeq]; exact Finset.disjoint_left.mp c.A_B_partition.1 hxA
      have hlt : 2 * c.degIn x (c.C ∪ c.L) < k := by
        by_contra hge; exact hxnX (Finset.mem_filter.mpr ⟨hxL, by omega⟩)
      have hsub : c.B ∪ c.C ⊆ c.C ∪ c.L :=
        Finset.union_subset ((Finset.filter_subset _ _).trans Finset.subset_union_right) Finset.subset_union_left
      have hcle : c.degIn x (c.B ∪ c.C) ≤ c.degIn x (c.C ∪ c.L) :=
        Finset.card_le_card (Finset.inter_subset_inter_left hsub)
      omega
    simpa [Finset.sum_const, smul_eq_mul, Finset.mul_sum] using hle
  have hsym_DL : ∑ x ∈ c.L, c.degIn x c.D = ∑ d ∈ c.D, c.degIn d c.L :=
    edge_count_symm c.G c.L c.D
  have hAsplit : (c.A \ c.Ntilde).card + c.Ntilde.card = c.A.card :=
    Finset.card_sdiff_add_card_eq_card hNt_sub_A
  have hLcard : c.L.card = c.A.card + c.B.card := by
    rw [← c.A_B_partition.2, Finset.card_union_of_disjoint c.A_B_partition.1]
  have hScard : c.S.card = c.C.card + c.D.card := by
    rw [← c.C_D_partition.2, Finset.card_union_of_disjoint c.C_D_partition.1]
  have hSleL : c.S.card ≤ c.L.card := c.L_S_partition.2.2
  have hkpos := c.hk
  have hNt_ge : 2 * (c.B.card + c.C.card) ≤ c.Ntilde.card := by
    have hmul : (2 * (c.B.card + c.C.card)) * k ≤ c.Ntilde.card * k := by nlinarith
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  -- Final double counting on 4 * e(A, S):
  have hAS_low : (c.A \ c.Ntilde).card * (2 * k) + c.Ntilde.card * (3 * k) ≤
      4 * ∑ a ∈ c.A, c.degIn a c.S := by
    have hApart : c.A = (c.A \ c.Ntilde) ∪ c.Ntilde := (Finset.sdiff_union_of_subset hNt_sub_A).symm
    conv_rhs => rw [hApart, Finset.sum_union Finset.sdiff_disjoint, mul_add]
    refine Nat.add_le_add ?_ ?_
    · have hle : ∑ a ∈ c.A \ c.Ntilde, 2 * k ≤ ∑ a ∈ c.A \ c.Ntilde, 4 * c.degIn a c.S := by
        refine Finset.sum_le_sum fun a ha => ?_
        have haA : a ∈ c.A := (Finset.mem_sdiff.mp ha).1
        have haL : a ∈ c.L := (Finset.mem_filter.mp haA).1
        have hsp := c.deg_split a
        have ha_lt : 2 * c.degIn a c.L < k := (Finset.mem_filter.mp haA).2
        have ha_gk : k ≤ c.G.degree a := (Finset.mem_filter.mp haL).2
        omega
      simpa [Finset.sum_const, smul_eq_mul, Finset.mul_sum] using hle
    · have hle : ∑ a ∈ c.Ntilde, 3 * k ≤ ∑ a ∈ c.Ntilde, 4 * c.degIn a c.S := by
        refine Finset.sum_le_sum fun a ha => ?_
        have haL : a ∈ c.L := (Finset.mem_filter.mp ha).1
        have hlt := hNt a ha
        have hsp := c.deg_split a
        have ha_gk : k ≤ c.G.degree a := (Finset.mem_filter.mp haL).2
        omega
      simpa [Finset.sum_const, smul_eq_mul, Finset.mul_sum] using hle
  have hAS_up : 4 * ∑ s ∈ c.S, c.degIn s c.A < c.D.card * (2 * k) + c.C.card * (4 * k) := by
    have hSpart : c.S = c.C ∪ c.D := c.C_D_partition.2.symm
    rw [hSpart, Finset.sum_union c.C_D_partition.1, mul_add]
    have hD_lt : 4 * ∑ d ∈ c.D, c.degIn d c.A < c.D.card * (2 * k) := by
      have hlt : ∑ d ∈ c.D, 4 * c.degIn d c.A < ∑ _d ∈ c.D, 2 * k := by
        refine Finset.sum_lt_sum_of_nonempty hDne fun d hd => ?_
        have hdlt : 2 * c.degIn d c.L < k := (Finset.mem_filter.mp hd).2
        have hsub : c.degIn d c.A ≤ c.degIn d c.L :=
          Finset.card_le_card (Finset.inter_subset_inter_left (Finset.filter_subset _ _))
        omega
      simpa [Finset.sum_const, smul_eq_mul, Finset.mul_sum] using hlt
    have hC_le : 4 * ∑ u ∈ c.C, c.degIn u c.A ≤ c.C.card * (4 * k) := by
      have hle : ∑ u ∈ c.C, 4 * c.degIn u c.A ≤ ∑ _u ∈ c.C, 4 * k := by
        refine Finset.sum_le_sum fun u hu => ?_
        have huS : u ∈ c.S := (Finset.mem_filter.mp hu).1
        have hult : c.G.degree u < k := (Finset.mem_filter.mp huS).2
        have hsub : c.degIn u c.A ≤ c.G.degree u := Finset.card_le_card Finset.inter_subset_left
        omega
      simpa [Finset.sum_const, smul_eq_mul, Finset.mul_sum] using hle
    omega
  have hsym_AS : ∑ a ∈ c.A, c.degIn a c.S = ∑ s ∈ c.S, c.degIn s c.A :=
    edge_count_symm c.G c.A c.S
  nlinarith

end PS5Ctx

theorem lks_diam_le_five {n k : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hS : n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G.degree v).card)
    (T : SimpleGraph (Fin (k + 1))) (hT : T.IsTree)
    (hdiam : ∀ u v : Fin (k + 1), T.dist u v ≤ 5) : Nonempty (T.Copy G) := by
  by_cases hk0 : k = 0
  · subst hk0
    let g0 : Fin n := ⟨0, by omega⟩
    exact ⟨SimpleGraph.Copy.mk ⟨fun _ => g0, fun {a b} hab => (T.ne_of_adj hab (Fin.ext (by omega))).elim⟩
      (fun a b _ => Fin.ext (by omega))⟩
  · have hk : 1 ≤ k := by omega
    by_cases hSne : ∃ v : Fin n, G.degree v < k
    · -- Delete edges inside S = {v | deg v < k} to make S independent without lowering deg in L
      let G' : SimpleGraph (Fin n) :=
        { Adj := fun u v => G.Adj u v ∧ (k ≤ G.degree u ∨ k ≤ G.degree v)
          symm := ⟨fun u v h => ⟨h.1.symm, h.2.symm⟩⟩
          loopless := ⟨fun u h => G.ne_of_adj h.1 rfl⟩ }
      have hG'le : G' ≤ G := fun _ _ h => h.1
      have hdeg_L : ∀ v : Fin n, k ≤ G.degree v → G'.degree v = G.degree v := by
        intro v hv
        have heq : G'.neighborFinset v = G.neighborFinset v := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, G']
          exact ⟨fun h => h.1, fun h => ⟨h, Or.inl hv⟩⟩
        change (G'.neighborFinset v).card = (G.neighborFinset v).card
        rw [heq]
      have hdeg_le : ∀ v : Fin n, G'.degree v ≤ G.degree v := fun v =>
        Finset.card_le_card (fun w hw => by
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw.1)
      have hL_eq : (Finset.univ.filter fun v : Fin n => k ≤ G'.degree v) =
          (Finset.univ.filter fun v : Fin n => k ≤ G.degree v) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h; exact le_trans h (hdeg_le v)
        · intro h; rw [hdeg_L v h]; exact h
      have hS_indep' : ∀ u v : Fin n, G'.degree u < k → G'.degree v < k → ¬ G'.Adj u v := by
        intro u v hu hv hadj
        rcases hadj.2 with h1 | h2
        · rw [hdeg_L u h1] at hu; omega
        · rw [hdeg_L v h2] at hv; omega
      have hS_ne' : ∃ v : Fin n, G'.degree v < k := by
        obtain ⟨v, hv⟩ := hSne
        exact ⟨v, lt_of_le_of_lt (hdeg_le v) hv⟩
      suffices hcopy' : Nonempty (T.Copy G') by
        obtain ⟨f⟩ := hcopy'
        exact ⟨SimpleGraph.Copy.mk ⟨f.toHom.toFun, fun hadj => hG'le (f.toHom.map_rel' hadj)⟩ f.injective'⟩
      by_contra hno
      obtain ⟨r1, r2, hr12, hdist2⟩ := exists_central_edge hk hT hdiam
      let c1 : PS5Ctx n k :=
        ⟨hn, hk, G', T, hT, r1, r2, hr12, hdist2,
          by convert (show n ≤ 2 * (Finset.univ.filter fun v : Fin n => k ≤ G'.degree v).card by
            rw [hL_eq]; exact hS),
          by convert hS_indep', by convert hS_ne', hno⟩
      have htot := c1.total_layer_card
      by_cases hRQ : 2 * (c1.V2.card + c1.W1.card) < k
      · exact c1.contradiction_of_RQ hRQ
      · -- Swap r1 and r2!
        let c2 : PS5Ctx n k :=
          ⟨hn, hk, G', T, hT, r2, r1, hr12.symm, fun x => (hdist2 x).symm,
            c1.hL_half, c1.hS_indep, c1.hS_ne, hno⟩
        have hV2_eq : c2.V2 = c1.V1 := by ext x; simp [PS5Ctx.V2, PS5Ctx.V1, c1, c2]
        have hW1_eq : c2.W1 = c1.W2 := by
          ext x
          simp only [PS5Ctx.W1, PS5Ctx.W2, PS5Ctx.V1, PS5Ctx.V2, c1, c2, Finset.mem_filter,
            Finset.mem_univ, true_and]
        have hRQ2 : 2 * (c2.V2.card + c2.W1.card) < k := by
          rw [hV2_eq, hW1_eq]; omega
        exact c2.contradiction_of_RQ hRQ2
    · push Not at hSne
      exact greedy_all_high_degree hn hSne hT

end OMA.PiguetStein5

theorem OMA.solution : OMA.R_aist_loebl_komlos_sos_conjecture_R3.H2 := by
  intro n k hn G _ hS T hT hdiam
  refine OMA.PiguetStein5.lks_diam_le_five hn G hS T hT (fun u v => ?_)
  have hed : T.edist u v ≤ T.ediam := SimpleGraph.edist_le_ediam
  have hne_top : T.ediam ≠ ⊤ := T.connected_iff_ediam_ne_top.mp hT.connected
  have hle : T.dist u v ≤ T.diam := ENat.toNat_le_toNat hed hne_top
  omega
