import FormalConjectures.ErdosProblems.«639»
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

open Finset SimpleGraph
open scoped Sym2

namespace OMA639

private def ClearEdge {V : Type} (C : Sym2 V → Fin 2) (a b : V) : Prop :=
  a ≠ b ∧ ¬ ∃ t, t ≠ a ∧ t ≠ b ∧ C s(a, t) = C s(a, b) ∧ C s(b, t) = C s(a, b)

private lemma clear_symm {V : Type} {C : Sym2 V → Fin 2} {a b : V} (h : ClearEdge C a b) : ClearEdge C b a :=
  ⟨h.1.symm, fun ⟨t, htb, hta, hbt, hat⟩ => h.2 ⟨t, hta, htb, hat.trans (congrArg C Sym2.eq_swap), hbt.trans (congrArg C Sym2.eq_swap)⟩⟩

private def uncoveredGraph {V : Type} (C : Sym2 V → Fin 2) : SimpleGraph V where
  Adj := ClearEdge C
  symm.symm _ _ := clear_symm
  loopless := ⟨fun _ h => h.1 rfl⟩

private noncomputable instance {V : Type} (C : Sym2 V → Fin 2) : DecidableRel (uncoveredGraph C).Adj := Classical.decRel _

private lemma color_symm {V : Type} (C : Sym2 V → Fin 2) (a b : V) : C s(a, b) = C s(b, a) := congrArg C Sym2.eq_swap
private lemma color_ne (r b c : Fin 2) (hrb : r ≠ b) (hcr : c ≠ r) : c = b :=
  (by decide : ∀ r b c : Fin 2, r ≠ b → c ≠ r → c = b) r b c hrb hcr
private lemma color_or (r b c : Fin 2) (hrb : r ≠ b) : c = r ∨ c = b :=
  (by decide : ∀ r b c : Fin 2, r ≠ b → c = r ∨ c = b) r b c hrb
private lemma no_clear {V : Type} {C : Sym2 V → Fin 2} {a b t : V} {k : Fin 2}
    (hta : t ≠ a) (htb : t ≠ b) (hab : C s(a, b) = k) (hat : C s(a, t) = k) (hbt : C s(b, t) = k) : ¬ ClearEdge C a b :=
  fun h => h.2 ⟨t, hta, htb, hat.trans hab.symm, hbt.trans hab.symm⟩
private lemma forces {V : Type} {C : Sym2 V → Fin 2} {a b t : V} {r k : Fin 2}
    (h : ClearEdge C a b) (hta : t ≠ a) (htb : t ≠ b) (hab : C s(a, b) = r) (hat : C s(a, t) = r) (hrk : r ≠ k) : C s(b, t) = k :=
  color_ne r k _ hrk fun hbt => no_clear hta htb hab hat hbt h

private lemma uncovered_ncard {n : ℕ} (C : Sym2 (Fin n) → Fin 2) :
    (Erdos639.uncoveredEdges C).ncard = (uncoveredGraph C).edgeFinset.card := by
  have h : Erdos639.uncoveredEdges C = (uncoveredGraph C).edgeSet := by
    ext e; induction e using Sym2.inductionOn with
    | _ a b =>
      change (¬ s(a, b).IsDiag ∧ ∀ x y, s(a, b) = s(x, y) → ¬ ∃ t, t ≠ x ∧ t ≠ y ∧ C s(x, t) = C s(a, b) ∧ C s(y, t) = C s(a, b)) ↔ ClearEdge C a b
      rw [Sym2.mk_isDiag_iff]
      exact ⟨fun h => ⟨h.1, h.2 a b rfl⟩, fun h => ⟨h.1, fun x y hxy => (Sym2.eq_iff.1 hxy).elim
        (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ h.2) fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ fun ⟨t, htb, hta, hbt, hat⟩ => h.2 ⟨t, hta, htb, hat, hbt⟩⟩⟩
  rw [h, ← coe_edgeFinset, Set.ncard_coe_finset]

private lemma clear_pull {V W : Type} {C : Sym2 V → Fin 2} (f : W ↪ V) {a b : W} (h : ClearEdge C (f a) (f b)) :
    ClearEdge (C ∘ Sym2.map f) a b :=
  ⟨fun hab => h.1 (congrArg f hab), fun ⟨t, hta, htb, hat, hbt⟩ => h.2 ⟨f t, fun ht => hta (f.injective ht), fun ht => htb (f.injective ht), hat, hbt⟩⟩

private def cycleFiveColor (e : Sym2 (Fin 5)) : Fin 2 :=
  if e ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0)} : Finset _) then 0 else 1

private instance {V : Type} [Fintype V] [DecidableEq V] (C : Sym2 V → Fin 2) (a b : V) :
    Decidable (ClearEdge C a b) := inferInstanceAs (Decidable (_ ∧ ¬ ∃ _t : V, _))

private lemma small_attained (n : ℕ) (hn : n ≤ 5) : ∃ C : Sym2 (Fin n) → Fin 2, (Erdos639.uncoveredEdges C).ncard = n.choose 2 := by
  classical
  have hc5 : ∀ a b : Fin 5, a ≠ b → ClearEdge cycleFiveColor a b := by decide
  let f : Fin n ↪ Fin 5 := Fin.castLEEmb hn; let C := cycleFiveColor ∘ Sym2.map f
  refine ⟨C, ?_⟩; rw [uncovered_ncard]
  have h : uncoveredGraph C = ⊤ := by ext a b; exact ⟨fun h => h.1, fun hne => clear_pull f (hc5 _ _ (f.injective.ne hne))⟩
  rw [edgeFinset_inj.2 h, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma apex_color {V : Type} {C : Sym2 V → Fin 2} {x y z v : V} {r b : Fin 2}
    (hxy : ClearEdge C x y) (hxz : ClearEdge C x z) (hyz : ClearEdge C y z)
    (cxy : C s(x, y) = r) (cxz : C s(x, z) = r) (cyz : C s(y, z) = b) (hrb : r ≠ b)
    (hvx : v ≠ x) (hvy : v ≠ y) (hvz : v ≠ z) : C s(x, v) = b :=
  color_ne r b _ hrb fun cxv => no_clear hvy hvz cyz (forces hxy hvx hvy cxy cxv hrb) (forces hxz hvx hvz cxz cxv hrb) hyz

private lemma outside_one {V : Type} {C : Sym2 V → Fin 2} {a b u v : V} {r k : Fin 2} (hrk : r ≠ k)
    (hva : v ≠ a) (hvb : v ≠ b) (huv : u ≠ v) (cau : C s(a, u) = r) (cav : C s(a, v) = r)
    (cbu : C s(b, u) = k) (cbv : C s(b, v) = k) : ¬ (ClearEdge C a u ∧ ClearEdge C b u) := fun ⟨hau, hbu⟩ =>
  (color_or r k _ hrk).elim (fun c => no_clear hva huv.symm cau cav c hau) fun c => no_clear hvb huv.symm cbu cbv c hbu

private lemma four_core_oriented {V : Type} [Fintype V] {C : Sym2 V → Fin 2} {x y z t : V} {r b : Fin 2}
    (hn : 6 ≤ Fintype.card V) (hxy : ClearEdge C x y) (hxz : ClearEdge C x z) (hyz : ClearEdge C y z)
    (hxt : ClearEdge C x t) (hty : t ≠ y) (htz : t ≠ z) (cxy : C s(x, y) = r) (cxz : C s(x, z) = r)
    (cyz : C s(y, z) = b) (cyt : C s(y, t) = r) (hrb : r ≠ b) :
    (uncoveredGraph C).edgeFinset.card ≤ 2 * (Fintype.card V - 4) + 6 := by
  classical
  let G := uncoveredGraph C; let S : Finset V := {x, y, z, t}; let U : Finset V := Sᶜ
  have hS : S.card = 4 := by simp [S, card_insert_of_notMem, hxy.1, hxz.1, hyz.1, hxt.1, hty.symm, htz.symm]
  have hU : U.card = Fintype.card V - 4 := by rw [show U = Sᶜ from rfl, card_compl, hS]
  have outside (s : V) (hs : s ∈ U) : s ≠ x ∧ s ≠ y ∧ s ≠ z ∧ s ≠ t := by simpa [U, S] using hs
  have cxt := apex_color hxy hxz hyz cxy cxz cyz hrb hxt.1.symm hty htz
  have colors (s : V) (hs : s ∈ U) : C s(x, s) = b ∧ C s(t, s) = r :=
    have ⟨hsx, hsy, hsz, hst⟩ := outside s hs
    have cxs := apex_color hxy hxz hyz cxy cxz cyz hrb hsx hsy hsz
    ⟨cxs, forces hxt hsx hst cxt cxs hrb.symm⟩
  have no_inside (s : V) (hs : s ∈ U) (v : V) (hv : v ∈ U) : ¬ G.Adj s v := by
    obtain ⟨hsx, _, _, hst⟩ := outside s hs; obtain ⟨hvx, _, _, hvt⟩ := outside v hv
    obtain ⟨cxs, cts⟩ := colors s hs; obtain ⟨cxv, ctv⟩ := colors v hv
    exact (color_or r b _ hrb).elim (fun c => no_clear hst.symm hvt.symm c ((color_symm C s t).trans cts) ((color_symm C v t).trans ctv))
      fun c => no_clear hsx.symm hvx.symm c ((color_symm C s x).trans cxs) ((color_symm C v x).trans cxv)
  have other (s : V) : ∃ u ∈ U, s ≠ u := by
    by_contra! h; have hle := card_le_card (fun u hu => mem_singleton.2 (h u hu).symm : U ⊆ {s}); simp at hle; omega
  let exc (s : V) := ClearEdge C y s ∧ ClearEdge C z s; let E := U.filter exc
  have exc_colors (s : V) (hs : s ∈ U) (he : exc s) : C s(y, s) = b ∧ C s(z, s) = r := by
    obtain ⟨_, hsy, hsz, hst⟩ := outside s hs
    have cys : C s(y, s) = b := color_ne r b _ hrb fun cys => no_clear hty hst.symm cys cyt ((color_symm C s t).trans (colors s hs).2) he.1
    exact ⟨cys, forces hyz hsy hsz cyz cys hrb.symm⟩
  have exc_red (s : V) (hs : s ∈ U) (he : exc s) (u : V) (hu : u ∈ U) (hsu : s ≠ u) : C s(y, u) = r := by
    obtain ⟨_, huy, huz, _⟩ := outside u hu; obtain ⟨cys, czs⟩ := exc_colors s hs he
    exact color_ne b r _ hrb.symm fun cyu => outside_one hrb.symm huy huz hsu cys cyu czs (forces hyz huy huz cyz cyu hrb.symm) he
  have hE : E.card ≤ 1 := card_le_one.2 fun s hs u hu => by
    by_contra hsu; obtain ⟨hs, he⟩ := mem_filter.1 hs; obtain ⟨hu, he'⟩ := mem_filter.1 hu
    exact hrb ((exc_red s hs he u hu hsu).symm.trans (exc_colors u hu he').1)
  have hcore_sum : (G.edgeFinset ∩ S.sym2).card + E.card ≤ 6 := by
    have hcore : (G.edgeFinset ∩ S.sym2).card ≤ 6 := by
      rw [← G.filter_edgeFinset_toFinset_subset S, G.card_filter_edgeFinset_toFinset_subset S, show 6 = (Fintype.card S).choose 2 by rw [Fintype.card_coe, hS]; rfl]
      exact card_edgeFinset_le_card_choose_two
    by_cases he : E.Nonempty
    · obtain ⟨s, hs⟩ := he; obtain ⟨hs, hes⟩ := mem_filter.1 hs; obtain ⟨u, hu, hsu⟩ := other s
      have ht : ¬ G.Adj y t := no_clear (outside u hu).2.1 (outside u hu).2.2.2 cyt (exc_red s hs hes u hu hsu) (colors u hu).2
      have hcore' : (G.edgeFinset ∩ S.sym2).card < 6 := by
        rw [← G.filter_edgeFinset_toFinset_subset S, G.card_filter_edgeFinset_toFinset_subset S,
          show 6 = (Fintype.card S).choose 2 by rw [Fintype.card_coe, hS]; rfl, ← card_edgeFinset_top_eq_card_choose_two]
        apply Finset.card_lt_card; rw [edgeFinset_ssubset_edgeFinset, lt_top_iff_ne_top]
        intro h; apply ht
        have h' : (G.induce (S : Set V)).Adj ⟨y, by simp [S]⟩ ⟨t, by simp [S]⟩ := by rw [h]; exact fun he => hty.symm (congrArg Subtype.val he)
        exact h'
      omega
    · rw [not_nonempty_iff_eq_empty.1 he, card_empty, Nat.add_zero]; exact hcore
  have hdeg (s : V) (hs : s ∈ U) : (G.neighborFinset s ∩ S).card ≤ 2 + if exc s then 1 else 0 := by
    have hf : G.neighborFinset s ∩ S = S.filter fun a => ClearEdge C a s := by
      ext a; simp only [mem_inter, mem_neighborFinset, mem_filter]
      exact ⟨fun h => ⟨h.2, clear_symm h.1⟩, fun h => ⟨clear_symm h.2, h.1⟩⟩
    rw [hf, card_filter]
    simp only [S, sum_insert (show x ∉ ({y, z, t} : Finset V) by simp [hxy.1, hxz.1, hxt.1]),
      sum_insert (show y ∉ ({z, t} : Finset V) by simp [hyz.1, hty.symm]), sum_insert (show z ∉ ({t} : Finset V) by simp [htz.symm]), sum_singleton]
    obtain ⟨u, hu, hsu⟩ := other s
    have hxt' := outside_one hrb.symm (outside u hu).1 (outside u hu).2.2.2 hsu (colors s hs).1 (colors u hu).1 (colors s hs).2 (colors u hu).2
    by_cases a : ClearEdge C x s <;> by_cases b : ClearEdge C t s <;> by_cases c : ClearEdge C y s <;> by_cases d : ClearEdge C z s <;>
      simp [a, b, c, d, exc] at hxt' ⊢
  have hsum : (∑ s ∈ U, (G.neighborFinset s ∩ S).card) ≤ 2 * U.card + E.card :=
    (sum_le_sum hdeg).trans_eq (by rw [sum_add_distrib, ← card_filter]; simp [E, Nat.mul_comm])
  let crossing (a : V) := (G.neighborFinset a ∩ S).image fun b => s(a, b)
  have hcut : G.edgeFinset.card ≤ (G.edgeFinset ∩ S.sym2).card + ∑ a ∈ U, (G.neighborFinset a ∩ S).card := by
    have hs : G.edgeFinset ⊆ (G.edgeFinset ∩ S.sym2) ∪ U.biUnion crossing := fun e he => by
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hab : G.Adj a b := mem_edgeFinset.1 he
        by_cases ha : a ∈ S
        · by_cases hb : b ∈ S
          · exact mem_union_left _ (mem_inter.2 ⟨he, Finset.mk_mem_sym2_iff.2 ⟨ha, hb⟩⟩)
          · exact mem_union_right _ (mem_biUnion.2 ⟨b, mem_compl.2 hb, mem_image.2 ⟨a, mem_inter.2 ⟨(G.mem_neighborFinset b a).2 hab.symm, ha⟩, Sym2.eq_swap⟩⟩)
        · have hb : b ∈ S := by by_contra hb; exact no_inside a (mem_compl.2 ha) b (mem_compl.2 hb) hab
          exact mem_union_right _ (mem_biUnion.2 ⟨a, mem_compl.2 ha, mem_image.2 ⟨b, mem_inter.2 ⟨(G.mem_neighborFinset a b).2 hab, hb⟩, rfl⟩⟩)
    exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)) _))
  rw [hU] at hsum; change G.edgeFinset.card ≤ 2 * (Fintype.card V - 4) + 6; omega

private def MonoTriangle {V : Type} (C : Sym2 V → Fin 2) (a b c : V) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ k, C s(a, b) = k ∧ C s(a, c) = k ∧ C s(b, c) = k

private lemma six_upper {V : Type} [Fintype V] (hV : Fintype.card V = 6) (C : Sym2 V → Fin 2) :
    (uncoveredGraph C).edgeFinset.card ≤ 10 := by
  classical
  have ⟨a, b, c, ht⟩ : ∃ a b c, MonoTriangle C a b c := by
    let x : V := Classical.choice (Fintype.card_pos_iff.1 (by omega))
    let U : Set V := {x}ᶜ
    let f : Fin 5 ≃ U := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; change 5 = Fintype.card ↥(({x} : Set V)ᶜ); rw [Fintype.card_compl_set, hV, Fintype.card_unique])
    have hp : ∀ k : Fin 5 → Fin 2, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ k a = k b ∧ k a = k c := by decide
    obtain ⟨i, j, l, hij, hil, hjl, cij, cil⟩ := hp fun i => C s(x, (f i : V))
    have hxy (i : Fin 5) : x ≠ (f i : V) := Ne.symm (f i).2
    have hne {i j : Fin 5} (h : i ≠ j) : (f i : V) ≠ (f j : V) := fun he => h (f.injective (Subtype.ext he))
    by_cases cab : C s((f i : V), (f j : V)) = C s(x, (f i : V))
    · exact ⟨x, f i, f j, hxy i, hxy j, hne hij, _, rfl, cij.symm, cab⟩
    by_cases cac : C s((f i : V), (f l : V)) = C s(x, (f i : V))
    · exact ⟨x, f i, f l, hxy i, hxy l, hne hil, _, rfl, cil.symm, cac⟩
    by_cases cbc : C s((f j : V), (f l : V)) = C s(x, (f i : V))
    · exact ⟨x, f j, f l, hxy j, hxy l, hne hjl, _, cij.symm, cil.symm, cbc⟩
    exact ⟨f i, f j, f l, hne hij, hne hil, hne hjl, C s((f i : V), (f j : V)), rfl,
      color_ne _ _ _ (Ne.symm cab) cac, color_ne _ _ _ (Ne.symm cab) cbc⟩
  obtain ⟨hab, hac, hbc, r, cab, cac, cbc⟩ := ht
  have ⟨d, e, f, hda, hdb, hdc, hde, hdf, hef, k, cde, cdf, cef⟩ : ∃ d e f, d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ MonoTriangle C d e f := by
    let U : Finset V := ({a, b, c} : Finset V)ᶜ
    have hU : U.card = 3 := by rw [show U = ({a, b, c} : Finset V)ᶜ from rfl, card_compl, hV]; simp [card_insert_of_notMem, hab, hac, hbc]
    have hout (d : V) (hd : d ∈ U) : d ≠ a ∧ d ≠ b ∧ d ≠ c := by simpa [U] using hd
    by_contra hnone
    have hno (d e f : V) (hd : d ∈ U) : ¬ MonoTriangle C d e f := fun ht =>
      have ⟨hda, hdb, hdc⟩ := hout d hd; hnone ⟨d, e, f, hda, hdb, hdc, ht⟩
    have am1 (d : V) (hd : d ∈ U) : ¬ (C s(d, a) = r ∧ C s(d, b) = r) ∧ ¬ (C s(d, a) = r ∧ C s(d, c) = r) ∧ ¬ (C s(d, b) = r ∧ C s(d, c) = r) :=
      have ⟨hda, hdb, hdc⟩ := hout d hd
      ⟨fun ⟨cda, cdb⟩ => hno d a b hd ⟨hda, hdb, hab, r, cda, cdb, cab⟩,
       fun ⟨cda, cdc⟩ => hno d a c hd ⟨hda, hdc, hac, r, cda, cdc, cac⟩,
       fun ⟨cdb, cdc⟩ => hno d b c hd ⟨hdb, hdc, hbc, r, cdb, cdc, cbc⟩⟩
    have cout (d e : V) (hd : d ∈ U) (he : e ∈ U) (hne : d ≠ e) : C s(d, e) = r := by
      by_contra hk; obtain ⟨hda, hdb, hdc⟩ := hout d hd; obtain ⟨hea, heb, hec⟩ := hout e he
      have hc (v : V) (hdv : d ≠ v) (hev : e ≠ v) (cdv : C s(d, v) ≠ r) (cev : C s(e, v) ≠ r) : False :=
        hno d e v hd ⟨hne, hdv, hev, C s(d, e), rfl, color_ne r _ _ (Ne.symm hk) cdv, color_ne r _ _ (Ne.symm hk) cev⟩
      have hsh : (C s(d, a) ≠ r ∧ C s(e, a) ≠ r) ∨ (C s(d, b) ≠ r ∧ C s(e, b) ≠ r) ∨ (C s(d, c) ≠ r ∧ C s(e, c) ≠ r) := by
        have := am1 d hd; have := am1 e he; tauto
      rcases hsh with ha | hb | hc'
      · exact hc a hda hea ha.1 ha.2
      · exact hc b hdb heb hb.1 hb.2
      · exact hc c hdc hec hc'.1 hc'.2
    obtain ⟨d, e, f, hde, hdf, hef, hUE⟩ := card_eq_three.1 hU
    exact hno d e f (by simp [hUE]) ⟨hde, hdf, hef, r, cout d e (by simp [hUE]) (by simp [hUE]) hde,
      cout d f (by simp [hUE]) (by simp [hUE]) hdf, cout e f (by simp [hUE]) (by simp [hUE]) hef⟩
  let D : Finset (Sym2 V) := {s(a, b), s(a, c), s(b, c), s(d, e), s(d, f)}; let G := uncoveredGraph C
  have hD : D.card = 5 := by simp [D, card_insert_of_notMem, hab, hac, hbc, hda.symm, hdb.symm, hdc.symm, hdf, hef]
  have hDsub : D ⊆ (⊤ : SimpleGraph V).edgeFinset := fun g hg => by
    simp only [D, mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp [hab, hac, hbc, hde, hdf]
  have hdisj : Disjoint G.edgeFinset D := disjoint_left.2 fun g hg hDg => by
    simp only [D, mem_insert, mem_singleton] at hDg
    rcases hDg with rfl | rfl | rfl | rfl | rfl
    · exact no_clear hac.symm hbc.symm cab cac cbc (mem_edgeFinset.1 hg)
    · exact no_clear hab.symm hbc cac cab ((color_symm C c b).trans cbc) (mem_edgeFinset.1 hg)
    · exact no_clear hab hac cbc ((color_symm C b a).trans cab) ((color_symm C c a).trans cac) (mem_edgeFinset.1 hg)
    · exact no_clear hdf.symm hef.symm cde cdf cef (mem_edgeFinset.1 hg)
    · exact no_clear hde.symm hef cdf cde ((color_symm C f e).trans cef) (mem_edgeFinset.1 hg)
  have hle := card_le_card (union_subset (edgeFinset_mono (le_top : G ≤ ⊤)) hDsub)
  rw [card_union_of_disjoint hdisj, hD, card_edgeFinset_top_eq_card_choose_two, hV] at hle
  change G.edgeFinset.card + 5 ≤ 15 at hle; change G.edgeFinset.card ≤ 10; omega

private theorem upper_from_six (n : ℕ) : 6 ≤ n → ∀ (V : Type) [Fintype V], Fintype.card V = n → ∀ C : Sym2 V → Fin 2,
    (uncoveredGraph C).edgeFinset.card ≤ if n = 6 then 10 else n ^ 2 / 4 := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn V _ hV C
    by_cases h6 : n = 6
    · simpa only [h6, if_true] using six_upper (hV.trans h6) C
    rw [if_neg h6]; let G := uncoveredGraph C
    by_cases hf : G.CliqueFree 3
    · have hb := hf.card_edgeFinset_le (r := 2)
      have hz : (Fintype.card V % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp only [Nat.reduceSub, Nat.mul_one, Nat.reduceMul, hz, Nat.add_zero] at hb
      exact (hb.trans (Nat.div_le_div_right (Nat.sub_le _ _))).trans_eq (by rw [hV])
    have ⟨x, y, z, hxy, hxz, hyz, hsame, hdiff⟩ : ∃ x y z, ClearEdge C x y ∧ ClearEdge C x z ∧ ClearEdge C y z ∧
        C s(x, y) = C s(x, z) ∧ C s(x, y) ≠ C s(y, z) := by
      unfold SimpleGraph.CliqueFree at hf; push Not at hf; obtain ⟨T, hT⟩ := hf
      obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.1 hT
      have hnot : ¬ (C s(a, b) = C s(a, c) ∧ C s(a, b) = C s(b, c)) := fun ⟨h1, h2⟩ => no_clear hac.1.symm hbc.1.symm rfl h1.symm h2.symm hab
      have hmix : ∀ p q r : Fin 2, ¬ (p = q ∧ p = r) → (p = q ∧ p ≠ r) ∨ (p = r ∧ p ≠ q) ∨ (q = r ∧ q ≠ p) := by decide
      rcases hmix _ _ _ hnot with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨a, b, c, hab, hac, hbc, h₁, h₂⟩
      · exact ⟨b, a, c, clear_symm hab, hbc, hac, (color_symm C b a).trans h₁, fun he => h₂ ((color_symm C a b).trans he)⟩
      · exact ⟨c, a, b, clear_symm hac, clear_symm hbc, hab, (color_symm C c a).trans (h₁.trans (color_symm C b c)), fun he => h₂ ((color_symm C a c).trans he)⟩
    by_cases he : ∃ t, ClearEdge C x t ∧ t ≠ y ∧ t ≠ z
    · obtain ⟨t, hxt, hty, htz⟩ := he
      have h : G.edgeFinset.card ≤ 2 * (n - 4) + 6 := by
        rw [← hV]
        by_cases c : C s(y, t) = C s(x, y)
        · exact four_core_oriented (hV ▸ hn) hxy hxz hyz hxt hty htz rfl hsame.symm rfl c hdiff
        · exact four_core_oriented (hV ▸ hn) hxz hxy (clear_symm hyz) hxt htz hty hsame.symm rfl ((color_symm C z y).trans rfl)
            (forces hyz hty htz rfl (color_ne _ _ _ hdiff c) hdiff.symm) hdiff
      have hfc : 4 * (2 * (n - 4) + 6) ≤ (n - 4 + 4) ^ 2 := by nlinarith [Nat.mul_le_mul (show 3 ≤ n - 4 by omega) (show 3 ≤ n - 4 by omega)]
      have hfc' : 2 * (n - 4) + 6 ≤ n ^ 2 / 4 := by rw [show n - 4 + 4 = n by omega] at hfc; omega
      exact h.trans hfc'
    · have hdegree : G.degree x ≤ 2 := by
        rw [← G.card_neighborFinset_eq_degree]
        have hsub : G.neighborFinset x ⊆ {y, z} := fun t ht => by by_contra h; exact he ⟨t, (G.mem_neighborFinset x t).1 ht, by simpa using h⟩
        exact (card_le_card hsub).trans (by simp [card_insert_of_notMem, hyz.1])
      let S : Set V := {x}ᶜ; let f : S ↪ V := Function.Embedding.subtype _; let D : Sym2 S → Fin 2 := C ∘ Sym2.map f
      have hS : Fintype.card S = n - 1 := by change Fintype.card ↥(({x} : Set V)ᶜ) = n - 1; rw [Fintype.card_compl_set, hV, Fintype.card_unique]
      have hrestrict : G.induce S ≤ uncoveredGraph D := fun _ _ hab => clear_pull f hab
      have hle := card_le_card (edgeFinset_mono hrestrict)
      have hdel := G.card_edgeFinset_induce_compl_singleton x; rw [G.card_edgeFinset_deleteIncidenceSet] at hdel
      change (G.induce S).edgeFinset.card = G.edgeFinset.card - G.degree x at hdel
      have hprev := ih (n - 1) (by omega) (by omega) S hS D
      have henough : (if n - 1 = 6 then 10 else (n - 1) ^ 2 / 4) + 2 ≤ n ^ 2 / 4 := by
        by_cases h7 : n - 1 = 6
        · have : n = 7 := by omega
          norm_num [this]
        · rw [if_neg h7]
          have : (n - 1) ^ 2 + 8 ≤ (n - 1 + 1) ^ 2 := by nlinarith [show 4 ≤ n - 1 by omega]
          rw [show n - 1 + 1 = n by omega] at this; omega
      change G.edgeFinset.card ≤ n ^ 2 / 4; omega

private lemma split_attained_lower (n : ℕ) : ∃ C : Sym2 (Fin n) → Fin 2, n ^ 2 / 4 ≤ (Erdos639.uncoveredEdges C).ncard := by
  classical
  let left (a : Fin n) : Prop := a.val < n / 2; let color (a b : Fin n) : Fin 2 := if (left a ↔ left b) then 0 else 1
  have hsymm (a b : Fin n) : color a b = color b a := by
    by_cases h : left a ↔ left b
    · exact (if_pos h).trans (if_pos h.symm).symm
    · exact (if_neg h).trans (if_neg fun he => h he.symm).symm
  let C := Sym2.lift ⟨color, hsymm⟩; refine ⟨C, ?_⟩; rw [uncovered_ncard]
  have hsp : n ^ 2 / 4 = (n / 2) * (n - n / 2) := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show 2 * m / 2 = m by omega, show 2 * m - m = m by omega]
      have : (2 * m) ^ 2 = 4 * (m * m) := by ring
      omega
    · rw [show (2 * m + 1) / 2 = m by omega, show 2 * m + 1 - m = m + 1 by omega]
      have : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
      omega
  rw [hsp]
  have hclear (a b : Fin n) (ha : left a) (hb : ¬ left b) : ClearEdge C a b :=
    ⟨fun h => hb (h ▸ ha), fun ⟨t, _, _, hat, hbt⟩ => by
      change color a t = color a b at hat; change color b t = color a b at hbt
      have hab : ¬ (left a ↔ left b) := fun h => hb (h.1 ha)
      by_cases ht : left t
      · dsimp only [color] at hat; rw [if_pos ⟨fun _ => ht, fun _ => ha⟩, if_neg hab] at hat; exact (by decide : (0 : Fin 2) ≠ 1) hat
      · dsimp only [color] at hbt; rw [if_pos ⟨fun hh => (hb hh).elim, fun hh => (ht hh).elim⟩, if_neg hab] at hbt; exact (by decide : (0 : Fin 2) ≠ 1) hbt⟩
  let L (a : Fin (n / 2)) : Fin n := ⟨a.val, by omega⟩; let R (b : Fin (n - n / 2)) : Fin n := ⟨n / 2 + b.val, by omega⟩
  let f : Fin (n / 2) × Fin (n - n / 2) ↪ (uncoveredGraph C).edgeFinset :=
    ⟨fun p => ⟨s(L p.1, R p.2), mem_edgeFinset.2 (hclear _ _ p.1.isLt (by change ¬ n / 2 + p.2.val < n / 2; omega))⟩, fun p q he => by
      rcases Sym2.eq_iff.1 (congrArg Subtype.val he) with ⟨hl, hr⟩ | ⟨hl, _⟩
      · exact Prod.ext (Fin.ext (by have := congrArg Fin.val hl; dsimp [L] at this; exact this)) (Fin.ext (by have := congrArg Fin.val hr; dsimp [R] at this; omega))
      · exact ((by change ¬ n / 2 + q.2.val < n / 2; omega : ¬ left (R q.2)) (hl ▸ p.1.isLt)).elim⟩
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_embedding f

end OMA639

theorem OMA.solution : type_of% @Erdos639.erdos_639.variants.exact := fun n => by
  classical
  by_cases hsmall : n ≤ 5
  · rw [if_pos hsmall]; obtain ⟨C, hC⟩ := OMA639.small_attained n hsmall
    refine ⟨⟨C, hC⟩, fun _ ⟨D, hD⟩ => hD ▸ ?_⟩
    change (Erdos639.uncoveredEdges D).ncard ≤ n.choose 2
    rw [OMA639.uncovered_ncard]; simpa only [Fintype.card_fin] using (card_edgeFinset_le_card_choose_two (G := OMA639.uncoveredGraph D))
  rw [if_neg hsmall]
  have hUpper (C : Sym2 (Fin n) → Fin 2) : (Erdos639.uncoveredEdges C).ncard ≤ if n = 6 then 10 else n ^ 2 / 4 := by
    rw [OMA639.uncovered_ncard]; exact OMA639.upper_from_six n (by omega) (Fin n) (Fintype.card_fin n) C
  refine ⟨?_, fun _ ⟨D, hD⟩ => hD ▸ hUpper D⟩
  by_cases hn : n = 6
  · subst n; obtain ⟨C, hC, _⟩ := Erdos639.erdos_639.variants.six_vertices; exact ⟨C, hC⟩
  · obtain ⟨C, hC⟩ := OMA639.split_attained_lower n; exact ⟨C, (hUpper C).antisymm (by simpa only [if_neg hn] using hC)⟩
