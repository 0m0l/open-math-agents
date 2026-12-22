import OMAStatements.S_mo_203288

namespace OMA.S_mo_203288

open Finset
open scoped BigOperators

variable {L : Type} [CompleteLattice L] [DecidableEq L] [DecidableLE L] [DecidableLT L]

private theorem atom_join_cover (hs : IsUpperSemimodular L) {p x : L}
    (hp : IsAtom p) (hpx : ¬ p ≤ x) : x ⋖ x ⊔ p := by
  have hinf : p ⊓ x = ⊥ := by
    rcases hp.le_iff.1 (inf_le_left : p ⊓ x ≤ p) with h | h
    · exact h
    · exact (hpx (h ▸ inf_le_right)).elim
  simpa only [sup_comm] using hs p x (hinf.symm ▸ hp.bot_covBy)

private noncomputable def joins (S : Finset L) : Finset L := S.powerset.image (fun U => U.sup id)

private theorem mem_joins {S : Finset L} {h : L} : h ∈ joins S ↔ ∃ U ⊆ S, U.sup id = h := by
  simp [joins]

private theorem bot_joins (S : Finset L) : ⊥ ∈ joins S :=
  mem_joins.2 ⟨∅, empty_subset _, rfl⟩

private theorem sup_joins {S : Finset L} {x y : L} (hx : x ∈ joins S) (hy : y ∈ joins S) :
    x ⊔ y ∈ joins S := by
  obtain ⟨X, hX, rfl⟩ := mem_joins.1 hx
  obtain ⟨Y, hY, rfl⟩ := mem_joins.1 hy
  exact mem_joins.2 ⟨X ∪ Y, union_subset hX hY, Finset.sup_union⟩

private theorem mem_single_join {S : Finset L} {p : L} (hp : p ∈ S) : p ∈ joins S :=
  mem_joins.2 ⟨{p}, singleton_subset_iff.mpr hp, by simp⟩

private theorem joins_le {S : Finset L} {x : L} (hx : x ∈ joins S) : x ≤ S.sup id := by
  obtain ⟨U, hU, rfl⟩ := mem_joins.1 hx
  exact Finset.sup_mono hU

private theorem joins_mono {S T : Finset L} (h : S ⊆ T) : joins S ⊆ joins T := by
  intro x hx
  obtain ⟨U, hU, hu⟩ := mem_joins.1 hx
  exact mem_joins.2 ⟨U, hU.trans h, hu⟩

private theorem restrict_span {S : Finset L} {h : L} (hh : h ∈ joins S) :
    (S.filter fun p => p ≤ h).sup id = h := by
  apply le_antisymm (Finset.sup_le fun p hp => (mem_filter.1 hp).2)
  obtain ⟨U, hU, hu⟩ := mem_joins.1 hh
  rw [← hu]
  apply Finset.sup_mono
  intro p hp
  exact mem_filter.2 ⟨hU hp, hu ▸ Finset.le_sup (f := id) hp⟩

private theorem cover_from_max {S : Finset L} (hat : ∀ p ∈ S, IsAtom p)
    (hs : IsUpperSemimodular L) {h : L} (hh : h ∈ joins S)
    (hlt : h < S.sup id) (hmax : ∀ x ∈ joins S, h < x → ¬ x < S.sup id) :
    h ⋖ S.sup id := by
  have hex : ∃ p ∈ S, ¬ p ≤ h := by
    by_contra! h
    exact hlt.not_ge (Finset.sup_le h)
  obtain ⟨p, hp, hn⟩ := hex
  have hc := atom_join_cover hs (hat p hp) hn
  have hl : h ⊔ p ≤ S.sup id := sup_le hlt.le (Finset.le_sup (f := id) hp)
  have he : h ⊔ p = S.sup id := by
    exact hl.eq_of_not_lt (hmax _ (sup_joins hh (mem_single_join hp)) hc.lt)
  simpa only [he] using hc

private theorem exists_cover_above {S : Finset L} (hat : ∀ p ∈ S, IsAtom p)
    (hs : IsUpperSemimodular L) {x : L} (hx : x ∈ joins S) (hxt : x < S.sup id) :
    ∃ h ∈ joins S, x ≤ h ∧ h ⋖ S.sup id := by
  let F := (joins S).filter fun h => x ≤ h ∧ h < S.sup id
  obtain ⟨h, hh⟩ := F.exists_maximal ⟨x, mem_filter.2 ⟨hx, le_rfl, hxt⟩⟩
  have hh' := mem_filter.1 hh.prop
  refine ⟨h, hh'.1, hh'.2.1, cover_from_max hat hs hh'.1 hh'.2.2 ?_⟩
  intro y hy hhy hyt
  exact hhy.not_ge (hh.le_of_ge (mem_filter.2 ⟨hy, hh'.2.1.trans hhy.le, hyt⟩) hhy.le)

private theorem exists_cover_avoiding {S : Finset L} (hat : ∀ p ∈ S, IsAtom p)
    (hs : IsUpperSemimodular L) {p : L} (hp : p ∈ S) :
    ∃ h ∈ joins S, (¬ p ≤ h) ∧ h ⋖ S.sup id := by
  classical
  let F := (joins S).filter fun h => ¬ p ≤ h
  obtain ⟨h, hh⟩ := F.exists_maximal ⟨⊥, mem_filter.2 ⟨bot_joins _, (hat p hp).bot_lt.not_ge⟩⟩
  have hdata := mem_filter.1 hh.prop
  have hc := atom_join_cover hs (hat p hp) hdata.2
  have he : h ⊔ p = S.sup id := by
    apply le_antisymm (sup_le (joins_le hdata.1) (Finset.le_sup (f := id) hp))
    apply Finset.sup_le
    intro q hq
    by_contra hn
    have hq' := atom_join_cover hs (hat q hq) (fun le => hn (le.trans le_sup_left))
    have hp' : ¬ p ≤ h ⊔ q := by
      intro hle
      rcases hq'.eq_or_eq le_sup_left (sup_le le_sup_left hle) with he | he
      · exact hdata.2 (he ▸ le_sup_right)
      · exact hn (he.symm ▸ le_sup_right)
    have hmem : h ⊔ q ∈ F := mem_filter.2 ⟨sup_joins hdata.1 (mem_single_join hq), hp'⟩
    exact hq'.lt.not_ge (hh.le_of_ge hmem le_sup_left)
  exact ⟨h, hdata.1, hdata.2, he ▸ hc⟩

private noncomputable def planes (S : Finset L) : Finset L := by
  classical
  exact (joins S).filter fun h => h ⋖ S.sup id

private theorem mem_planes {S : Finset L} {h : L} : h ∈ planes S ↔ h ∈ joins S ∧ h ⋖ S.sup id := by
  classical
  simp [planes]

private theorem lift_plane (hs : IsUpperSemimodular L) {p h x c : L} (hp : IsAtom p)
    (hph : ¬ p ≤ h) (hpc : p ≤ c) (hht : h ⋖ c) (hxh : x ⋖ h) :
    (x ⊔ p) ⊓ h = x ∧ (x ⊔ p) ⋖ c := by
  have hxc := atom_join_cover hs hp (fun h => hph (h.trans hxh.le))
  have hmeet : (x ⊔ p) ⊓ h = x := by
    rcases hxh.eq_or_eq (le_inf le_sup_left hxh.le) inf_le_right with he | he
    · exact he
    · have hle : h ≤ x ⊔ p := he ▸ inf_le_left
      rcases hxc.eq_or_eq hxh.le hle with he' | he'
      · exact (hxh.lt.ne he'.symm).elim
      · exact (hph (he'.symm ▸ le_sup_right)).elim
  have hsup : h ⊔ (x ⊔ p) = c := by
    rcases hht.eq_or_eq le_sup_left (sup_le hht.le (sup_le (hxh.le.trans hht.le) hpc)) with he | he
    · exact (hph (he ▸ le_sup_right.trans le_sup_right)).elim
    · exact he
  refine ⟨hmeet, ?_⟩
  have hc := hs h (x ⊔ p) (by rwa [inf_comm, hmeet])
  rwa [hsup] at hc

private theorem finite_incidence {A B : Type} (P : Finset A) (H : Finset B)
    (R : A → B → Prop) [DecidableRel R]
    (hne : P.Nonempty)
    (hmissP : ∀ p ∈ P, ∃ h ∈ H, ¬ R p h)
    (hmissH : ∀ h ∈ H, ∃ p ∈ P, ¬ R p h)
    (hpoint : P.card > H.card → ∀ p ∈ P, ∃ h ∈ H, R p h)
    (hcompare : ∀ p ∈ P, ∀ h ∈ H, ¬ R p h →
      (P.filter fun q => R q h).card ≤ (H.filter fun k => R p k).card) :
    P.card ≤ H.card := by
  classical
  by_contra! hlt
  let dp (p : A) := (H.filter fun h => R p h).card
  let dh (h : B) := (P.filter fun p => R p h).card
  let mp (p : A) := (H.filter fun h => ¬ R p h).card
  let mh (h : B) := (P.filter fun p => ¬ R p h).card
  have hp (p : A) : dp p + mp p = H.card := Finset.card_filter_add_card_filter_not _
  have hh (h : B) : dh h + mh h = P.card := Finset.card_filter_add_card_filter_not _
  let N := (P ×ˢ H).filter fun z => ¬ R z.1 z.2
  have hN : N.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    obtain ⟨h, hh, hn⟩ := hmissP p hp
    exact ⟨(p,h), mem_filter.2 ⟨mem_product.2 ⟨hp,hh⟩, hn⟩⟩
  have hp0 (p : A) (hp : p ∈ P) : 0 < (mp p : ℚ) := by
    obtain ⟨h, hh, hn⟩ := hmissP p hp
    exact_mod_cast card_pos.mpr ⟨h, mem_filter.2 ⟨hh, hn⟩⟩
  have hh0 (h : B) (hh : h ∈ H) : 0 < (mh h : ℚ) := by
    obtain ⟨p, hp, hn⟩ := hmissH h hh
    exact_mod_cast card_pos.mpr ⟨p, mem_filter.2 ⟨hp, hn⟩⟩
  have hi0 (p : A) (hp : p ∈ P) : 0 < (dp p : ℚ) := by
    obtain ⟨h, hh, hi⟩ := hpoint hlt p hp
    exact_mod_cast card_pos.mpr ⟨h, mem_filter.2 ⟨hh, hi⟩⟩
  have hstrict : (∑ z ∈ N, (dh z.2 : ℚ) / (mh z.2 : ℚ)) <
      ∑ z ∈ N, (dp z.1 : ℚ) / (mp z.1 : ℚ) := by
    apply Finset.sum_lt_sum_of_nonempty hN
    rintro ⟨p,h⟩ hz
    obtain ⟨hm, hnot⟩ := mem_filter.1 hz
    obtain ⟨hmP, hmH⟩ := mem_product.1 hm
    have hb : (dh h : ℚ) ≤ dp p := by exact_mod_cast hcompare p hmP h hmH hnot
    have hdiff : (mp p : ℚ) < mh h := by
      have hp' : (dp p : ℚ) + mp p = H.card := by exact_mod_cast hp p
      have hh' : (dh h : ℚ) + mh h = P.card := by exact_mod_cast hh h
      have hlt' : (H.card : ℚ) < P.card := by exact_mod_cast hlt
      linarith
    apply (div_lt_div_iff₀ (hh0 h hmH) (hp0 p hmP)).2
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb (hp0 p hmP).le)
      (mul_lt_mul_of_pos_left hdiff (hi0 p hmP))
  have hl : (∑ z ∈ N, (dp z.1 : ℚ) / (mp z.1 : ℚ)) = ∑ p ∈ P, (dp p : ℚ) := by
    rw [show N = (P ×ˢ H).filter (fun z => ¬ R z.1 z.2) from rfl, Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.sum_filter]
    change (∑ _h ∈ H.filter (fun h => ¬ R p h), (dp p : ℚ) / (mp p : ℚ)) = _
    rw [Finset.sum_const, nsmul_eq_mul]
    change (mp p : ℚ) * ((dp p : ℚ) / (mp p : ℚ)) = _
    field_simp [(hp0 p hp).ne']
  have hr : (∑ z ∈ N, (dh z.2 : ℚ) / (mh z.2 : ℚ)) = ∑ h ∈ H, (dh h : ℚ) := by
    rw [show N = (P ×ˢ H).filter (fun z => ¬ R z.1 z.2) from rfl, Finset.sum_filter, Finset.sum_product,
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h hh
    rw [← Finset.sum_filter]
    change (∑ _p ∈ P.filter (fun p => ¬ R p h), (dh h : ℚ) / (mh h : ℚ)) = _
    rw [Finset.sum_const, nsmul_eq_mul]
    change (mh h : ℚ) * ((dh h : ℚ) / (mh h : ℚ)) = _
    field_simp [(hh0 h hh).ne']
  have hcount : (∑ p ∈ P, (dp p : ℚ)) = ∑ h ∈ H, (dh h : ℚ) := by
    simp only [dp, dh, ← Finset.sum_boole (R := ℚ)]
    exact Finset.sum_comm
  rw [hl, hr, hcount] at hstrict
  exact (lt_irrefl _) hstrict

private theorem generated_count (hs : IsUpperSemimodular L) (S : Finset L)
    (hat : ∀ p ∈ S, IsAtom p) : S.card ≤ (planes S).card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    rw [← hcard]
    by_cases hS : S.Nonempty
    · apply finite_incidence S (planes S) (· ≤ ·) hS
      · intro p hp
        obtain ⟨x, hx, hp', hc⟩ := exists_cover_avoiding hat hs hp
        exact ⟨x, mem_planes.2 ⟨hx,hc⟩, hp'⟩
      · intro h hh
        by_contra! hn
        exact (mem_planes.1 hh).2.lt.not_ge (Finset.sup_le hn)
      · intro hlt p hp
        have he : p < S.sup id := by
          refine lt_of_le_of_ne (Finset.le_sup (f := id) hp) ?_
          intro h
          have he : S ⊆ {p} := by
            intro q hq
            apply mem_singleton.mpr
            rcases (hat p hp).le_iff.1 (h.symm ▸ Finset.le_sup (f := id) hq) with hq' | hq'
            · exact ((hat q hq).ne_bot hq').elim
            · exact hq'
          obtain ⟨y, hy, _, hc⟩ := exists_cover_avoiding hat hs hp
          have hsmall := Finset.card_le_card he
          have hpos : 0 < (planes S).card := card_pos.mpr ⟨y, mem_planes.2 ⟨hy,hc⟩⟩
          simp only [card_singleton] at hsmall
          omega
        obtain ⟨h, hh, hp', hc⟩ := exists_cover_above hat hs (mem_single_join hp) he
        exact ⟨h, mem_planes.2 ⟨hh,hc⟩, hp'⟩
      · intro p hp h hh hph
        let U := S.filter fun q => q ≤ h
        have hU : U ⊆ S := filter_subset _ _
        have hlt : U.card < S.card := card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hU, fun he => hph ((mem_filter.1 (show p ∈ U by rw [he]; exact hp)).2)⟩)
        have hu : U.sup id = h := restrict_span (mem_planes.1 hh).1
        have hcount := ih U.card (hcard ▸ hlt) U (fun x hx => hat x (hU hx)) rfl
        refine hcount.trans (Finset.card_le_card_of_injOn (fun x => x ⊔ p) ?_ ?_)
        · intro x hx
          have hx' := mem_planes.1 (show x ∈ planes U from hx)
          rw [hu] at hx'
          have hl := lift_plane hs (hat p hp) hph (Finset.le_sup (f := id) hp) (mem_planes.1 hh).2 hx'.2
          exact mem_filter.2 ⟨mem_planes.2 ⟨sup_joins (joins_mono hU hx'.1) (mem_single_join hp), hl.2⟩,
            le_sup_right⟩
        · intro x hx y hy he
          have hx' := mem_planes.1 (show x ∈ planes U from hx)
          have hy' := mem_planes.1 (show y ∈ planes U from hy)
          rw [hu] at hx' hy'
          have hlx := (lift_plane hs (hat p hp) hph (Finset.le_sup (f := id) hp) (mem_planes.1 hh).2 hx'.2).1
          have hly := (lift_plane hs (hat p hp) hph (Finset.le_sup (f := id) hp) (mem_planes.1 hh).2 hy'.2).1
          change x ⊔ p = y ⊔ p at he
          rw [← hlx, ← hly, he]
    · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

private theorem finite_span [IsAtomistic L] {r : ℕ}
    (hr : ∀ C : Set L, IsMaximalChain C → C.encard = ((r + 1 : ℕ) : ENat)) (a : Atom L) :
    ∃ S : Finset L, (∀ p ∈ S, IsAtom p) ∧ S.sup id = ⊤ ∧ a.1 ∈ S := by
  classical
  let F : Set L := {x | ∃ S : Finset L, (∀ p ∈ S, IsAtom p) ∧ S.sup id = x}
  have hbot : (⊥ : L) ∈ F := ⟨∅, by simp, rfl⟩
  have hb (C : Set L) (hC : C ⊆ F) (hch : IsChain (· ≤ ·) C) :
      ∃ ub ∈ F, ∀ z ∈ C, z ≤ ub := by
    obtain ⟨M, hM, hCM⟩ := hch.exists_maxChain
    have hMc : IsMaximalChain M := ⟨hM.1, fun C hC hMC => (hM.2 hC hMC).symm⟩
    have hMf := Set.finite_of_encard_eq_coe (hr M hMc)
    have hCf := hMf.subset hCM
    by_cases hne : C.Nonempty
    · obtain ⟨x, hx⟩ := hCf.exists_maximal hne
      refine ⟨x, hC hx.prop, ?_⟩
      intro z hz
      by_cases he : z = x
      · exact he.le
      rcases hch hz hx.prop he with h | h
      · exact h
      · exact hx.le_of_ge hz h
    · exact ⟨⊥, hbot, fun z hz => (hne ⟨z,hz⟩).elim⟩
  obtain ⟨x, hx⟩ := zorn_le₀ F hb
  obtain ⟨S, hS, hsup⟩ := hx.prop
  have htop : x = ⊤ := by
    by_contra hn
    have he : ∃ p : L, IsAtom p ∧ ¬ p ≤ x := by
      by_contra! hh
      have h := sSup_le (s := {p : L | IsAtom p}) (fun p hp => hh p hp)
      rw [sSup_atoms_eq_top] at h
      exact hn (top_le_iff.mp h)
    obtain ⟨p, hp, hn⟩ := he
    have hx' : x ⊔ p ∈ F := by
      refine ⟨insert p S, ?_, ?_⟩
      · intro q hq
        rcases mem_insert.1 hq with rfl | hq
        · exact hp
        · exact hS q hq
      · rw [Finset.sup_insert, hsup, sup_comm]; rfl
    exact hn (le_sup_right.trans (hx.le_of_ge hx' le_sup_left))
  refine ⟨insert a.1 S, ?_, ?_, mem_insert_self _ _⟩
  · intro p hp
    rcases mem_insert.1 hp with rfl | hp
    · exact a.2
    · exact hS p hp
  · rw [Finset.sup_insert, hsup, htop, sup_top_eq]

private def pathLength {α : Type} (V : ℕ → Finset α) (R : α → α → Prop) :
    ℕ → ℕ → α → Prop
  | 0, n, x => x ∈ V n
  | d + 1, n, x => x ∈ V n ∧ ∃ y, R x y ∧ pathLength V R d (n + 1) y

private theorem path_mem {α : Type} (V : ℕ → Finset α) (R : α → α → Prop)
    (d n : ℕ) (x : α) (h : pathLength V R d n x) : x ∈ V n := by
  cases d with
  | zero => exact h
  | succ d => exact h.1

private theorem path_antitone {α : Type} (V : ℕ → Finset α) (R : α → α → Prop)
    (n : ℕ) (x : α) : Antitone (fun d => pathLength V R d n x) := by
  apply antitone_nat_of_succ_le
  intro d
  induction d generalizing n x with
  | zero => exact fun h => h.1
  | succ d ih =>
    rintro ⟨h, y, hxy, hy⟩
    exact ⟨h, y, hxy, ih (n + 1) y hy⟩

private theorem finite_unbounded {α : Type} (s : Finset α) (P : α → ℕ → Prop)
    (hanti : ∀ x, Antitone (P x)) (h : ∀ n, ∃ x ∈ s, P x n) :
    ∃ x ∈ s, ∀ n, P x n := by
  classical
  have bounded (t : Finset α) (ht : ∀ x ∈ t, ∃ n, ¬ P x n) :
      ∃ n, ∀ x ∈ t, ¬ P x n := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a t hat ih =>
      obtain ⟨m, hm⟩ := ht a (mem_insert_self _ _)
      obtain ⟨n, hn⟩ := ih (fun x hx => ht x (mem_insert_of_mem hx))
      refine ⟨max m n, ?_⟩
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact fun h => hm (hanti _ (le_max_left _ _) h)
      · exact fun h => hn _ hx (hanti _ (le_max_right _ _) h)
  by_contra! hneg
  obtain ⟨n, hn⟩ := bounded s hneg
  obtain ⟨x, hx, hp⟩ := h n
  exact hn x hx hp

private theorem infinite_path {α : Type} (V : ℕ → Finset α) (R : α → α → Prop)
    (hne : ∀ n, (V n).Nonempty)
    (hparent : ∀ n y, y ∈ V (n+1) → ∃ x ∈ V n, R x y) :
    ∃ f : ℕ → α, (∀ n, f n ∈ V n) ∧ ∀ n, R (f n) (f (n+1)) := by
  classical
  have hx (d n : ℕ) : ∃ x, pathLength V R d n x := by
    induction d generalizing n with
    | zero => exact hne n
    | succ d ih =>
      obtain ⟨y, hy⟩ := ih (n+1)
      obtain ⟨x, hx, hxy⟩ := hparent n y (path_mem V R d (n+1) y hy)
      exact ⟨x, hx, y, hxy, hy⟩
  let E (n : ℕ) := {x : α // ∀ d, pathLength V R d n x}
  have hbase : Nonempty (E 0) := by
    obtain ⟨x, _, hx⟩ := finite_unbounded (V 0) (fun x d => pathLength V R d 0 x)
      (path_antitone V R 0) (fun d => by
        obtain ⟨x, hx⟩ := hx d 0
        exact ⟨x, path_mem V R d 0 x hx, hx⟩)
    exact ⟨⟨x, hx⟩⟩
  have hstep (n : ℕ) (x : E n) : ∃ y : E (n+1), R x.1 y.1 := by
    obtain ⟨y, hy, hh⟩ := finite_unbounded ((V (n+1)).filter (R x.1))
      (fun y d => pathLength V R d (n+1) y) (path_antitone V R (n+1)) (fun d => by
        obtain ⟨_, y, hr, hy⟩ := x.2 (d+1)
        exact ⟨y, mem_filter.2 ⟨path_mem V R d (n+1) y hy, hr⟩, hy⟩)
    exact ⟨⟨y, hh⟩, (mem_filter.1 hy).2⟩
  let f : ∀ n, E n := Nat.rec (Classical.choice hbase) (fun n x => (hstep n x).choose)
  exact ⟨fun n => (f n).1, fun n => (f n).2 0, fun n => (hstep n (f n)).choose_spec⟩

private theorem shift_ray {α : Type} (R : α → α → Prop) (hdiag : ∀ x, R x x)
    (f : ℕ → α) (hf : Function.Injective f) (hstep : ∀ n, R (f n) (f (n+1))) :
    ∃ t : α → α, Function.Injective t ∧ (∀ x, R x (t x)) ∧ ¬ Function.Surjective t := by
  classical
  let t (x : α) := if h : x ∈ Set.range f then f (h.choose + 1) else x
  have ht (i : ℕ) : t (f i) = f (i + 1) := by
    have hi : f i ∈ Set.range f := ⟨i, rfl⟩
    change (if h : f i ∈ Set.range f then f (h.choose + 1) else f i) = _
    rw [dif_pos hi, hf hi.choose_spec]
  have hnot {x : α} (hx : x ∉ Set.range f) : t x = x := dif_neg hx
  refine ⟨t, ?_, ?_, ?_⟩
  · intro x y he
    by_cases hx : x ∈ Set.range f <;> by_cases hy : y ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, rfl⟩ := hy
      rw [ht, ht] at he
      exact congrArg f (Nat.succ.inj (hf he))
    · obtain ⟨i, rfl⟩ := hx
      rw [ht, hnot hy] at he
      exact (hy ⟨i+1, he⟩).elim
    · obtain ⟨j, rfl⟩ := hy
      rw [hnot hx, ht] at he
      exact (hx ⟨j+1, he.symm⟩).elim
    · simpa only [hnot hx, hnot hy] using he
  · intro x
    by_cases hx : x ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hx
      rw [ht]
      exact hstep i
    · rw [hnot hx]
      exact hdiag x
  · intro hs
    obtain ⟨x, hx⟩ := hs (f 0)
    by_cases h : x ∈ Set.range f
    · obtain ⟨i, rfl⟩ := h
      rw [ht] at hx
      exact Nat.succ_ne_zero i (hf hx)
    · rw [hnot h] at hx
      exact h ⟨0,hx.symm⟩

variable {a : Atom L} {m : AtomWithout L a → Coatom L}

private noncomputable def grow (hm : Function.Injective m) (S : Finset L) : Finset L :=
  S ∪ ((joins S).preimage (fun b => (m b).1) (Subtype.val_injective.comp hm).injOn).image Subtype.val

private theorem mem_grow (hm : Function.Injective m) {S : Finset L} {x : L} : x ∈ grow hm S ↔
    x ∈ S ∨ ∃ b : AtomWithout L a, (m b).1 ∈ joins S ∧ b.1 = x := by
  simp [grow]

private theorem grow_lt (hs : IsUpperSemimodular L) (hm : Function.Injective m)
    (hsurj : Function.Surjective m) {S : Finset L} (hat : ∀ p ∈ S, IsAtom p)
    (ht : S.sup id = ⊤) (ha : a.1 ∈ S) : S ⊂ grow hm S := by
  classical
  let e := Equiv.ofBijective m ⟨hm, hsurj⟩
  refine Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => (mem_grow hm).2 (.inl hx), ?_⟩
  intro he
  have hct (x : L) (hx : x ∈ planes S) : IsCoatom x := by
    have h := (mem_planes.1 hx).2
    rw [ht] at h
    exact covBy_top_iff.1 h
  have hc : (planes S).card ≤ (S.erase a.1).card := by
    let f (x : L) := if hx : x ∈ planes S then (e.symm ⟨x,hct x hx⟩).1 else x
    apply card_le_card_of_injOn f
    · intro x hx
      have hx' : x ∈ planes S := hx
      change f x ∈ S.erase a.1
      dsimp only [f]
      rw [dif_pos hx']
      apply mem_erase.2
      refine ⟨(e.symm ⟨x,hct x hx'⟩).2.2, ?_⟩
      rw [he]
      apply (mem_grow hm).2
      right
      refine ⟨e.symm ⟨x,hct x hx'⟩, ?_, rfl⟩
      change (e (e.symm ⟨x,hct x hx'⟩)).1 ∈ joins S
      rw [e.apply_symm_apply]
      exact (mem_planes.1 hx').1
    · intro x hx y hy hxy
      have hx' : x ∈ planes S := hx
      have hy' : y ∈ planes S := hy
      change f x = f y at hxy
      dsimp only [f] at hxy
      rw [dif_pos hx', dif_pos hy'] at hxy
      exact congrArg Subtype.val (e.symm.injective (Subtype.ext hxy))
  have hle := (generated_count hs S hat).trans hc
  exact ((Finset.card_erase_lt_of_mem ha).not_ge hle)

private theorem contradiction [IsAtomistic L] {r : ℕ}
    (hr : ∀ C : Set L, IsMaximalChain C → C.encard = ((r + 1 : ℕ) : ENat))
    (hs : IsUpperSemimodular L) (a : Atom L) (m : AtomWithout L a → Coatom L)
    (hm : Function.Injective m) (hle : ∀ b, b.1 ≤ (m b).1)
    (hall : ∀ n : AtomWithout L a → Coatom L, Function.Injective n →
      (∀ b, b.1 ≤ (n b).1) → Function.Surjective n) : False := by
  classical
  obtain ⟨S₀, ha₀, ht₀, hmem₀⟩ := finite_span hr a
  let S : ℕ → Finset L := Nat.rec S₀ (fun _ s => grow hm s)
  have hsstep (n : ℕ) : S n ⊆ S (n+1) := fun x hx => (mem_grow hm).2 (.inl hx)
  have hsmono : Monotone S := monotone_nat_of_le_succ hsstep
  have hmem (n : ℕ) : a.1 ∈ S n := hsmono (Nat.zero_le n) hmem₀
  have ht (n : ℕ) : (S n).sup id = ⊤ := by
    apply top_le_iff.1
    rw [← ht₀]
    exact Finset.sup_mono (hsmono (Nat.zero_le n))
  have hat (n : ℕ) : ∀ p ∈ S n, IsAtom p := by
    induction n with
    | zero => exact ha₀
    | succ n ih =>
      intro p hp
      rcases (mem_grow hm).1 hp with hp | ⟨b, _, rfl⟩
      · exact ih p hp
      · exact b.2.1
  let V (n : ℕ) := S (n+1) \ S n
  have hne (n : ℕ) : (V n).Nonempty := by
    obtain ⟨x, hx, hx'⟩ := Finset.exists_of_ssubset (grow_lt hs hm (hall m hm hle) (hat n) (ht n) (hmem n))
    exact ⟨x, mem_sdiff.2 ⟨hx,hx'⟩⟩
  let R (x y : L) := ∃ b : AtomWithout L a, b.1 = y ∧ x ≤ (m b).1
  have hparent (n : ℕ) (y : L) (hy : y ∈ V (n+1)) : ∃ x ∈ V n, R x y := by
    obtain ⟨hy₁, hy₀⟩ := mem_sdiff.1 hy
    change y ∈ grow hm (S (n+1)) at hy₁
    rcases (mem_grow hm).1 hy₁ with hy' | ⟨b, hb, rfl⟩
    · exact (hy₀ hy').elim
    obtain ⟨U, hU, hjoin⟩ := mem_joins.1 hb
    have hmiss : ∃ x ∈ U, x ∉ S n := by
      by_contra! hsub
      exact hy₀ ((mem_grow hm).2 (.inr ⟨b, mem_joins.2 ⟨U,hsub,hjoin⟩, rfl⟩))
    obtain ⟨x, hx, hx'⟩ := hmiss
    exact ⟨x, mem_sdiff.2 ⟨hU hx,hx'⟩, b, rfl, hjoin ▸ Finset.le_sup (f := id) hx⟩
  obtain ⟨f, hf, hR⟩ := infinite_path V R hne hparent
  have hlt (i j : ℕ) (hij : i < j) : f i ≠ f j := by
    intro he
    exact (mem_sdiff.1 (hf j)).2 (he ▸ hsmono (show i + 1 ≤ j from hij) (mem_sdiff.1 (hf i)).1)
  let ray (n : ℕ) : AtomWithout L a := ⟨f n, hat (n+1) _ (mem_sdiff.1 (hf n)).1,
    fun he => (mem_sdiff.1 (hf n)).2 (he.symm ▸ hmem n)⟩
  have hri : Function.Injective ray := by
    intro i j he
    have hfij : f i = f j := congrArg Subtype.val he
    exact le_antisymm (le_of_not_gt (fun h => hlt j i h hfij.symm))
      (le_of_not_gt (fun h => hlt i j h hfij))
  have hrc (n : ℕ) : (ray n).1 ≤ (m (ray (n+1))).1 := by
    obtain ⟨b, hb, hh⟩ := hR n
    have he : b = ray (n+1) := Subtype.ext hb
    simpa only [he] using hh
  obtain ⟨t, hti, htc, htn⟩ := shift_ray (fun x y : AtomWithout L a => x.1 ≤ (m y).1) hle ray hri hrc
  exact htn (fun b => by
    obtain ⟨x, hx⟩ := hall (m ∘ t) (hm.comp hti) htc (m b)
    exact ⟨x, hm hx⟩)

end OMA.S_mo_203288

open OMA.S_mo_203288 in
theorem OMA.solution : type_of% @OMA.S_mo_203288.main := by
  classical
  intro L _ _ _ r _ hg a m hm hle hall
  letI : IsAtomistic L := hg.1
  exact contradiction hg.2.2 hg.2.1 a m hm hle hall
