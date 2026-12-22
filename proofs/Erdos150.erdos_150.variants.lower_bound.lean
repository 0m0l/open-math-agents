import FormalConjectures.ErdosProblems.«150»

open Filter Finset SimpleGraph
open scoped Topology

private abbrev Row := {r : Finset (Fin 9) // r.card = 4}
private abbrev Vt (m : ℕ) := Bool ⊕ (Fin m × (Bool × Fin 9 ⊕ Row × Fin 3))
private def tm {m : ℕ} (b : Bool) : Vt m := Sum.inl b
private def pt {m : ℕ} (c : Fin m) (b : Bool) (i : Fin 9) : Vt m := Sum.inr (c, Sum.inl (b, i))
private def ln {m : ℕ} (c : Fin m) (r : Row) (i : Fin 3) : Vt m := Sum.inr (c, Sum.inr (r, i))
private def eIdx (b : Bool) : Fin 3 := if b then 2 else 0

private def fwd {m : ℕ} : Vt m → Vt m → Prop
  | .inl b, .inr (_, .inl (d, _)) => b = d
  | .inr (c, .inl (b, j)), .inr (d, .inr (r, i)) => c = d ∧ j ∈ r.1 ∧ i = eIdx b
  | .inr (c, .inr (r, i)), .inr (d, .inr (s, j)) => c = d ∧ r = s ∧ i.val + 1 = j.val
  | _, _ => False

private def gr (m : ℕ) : SimpleGraph (Vt m) := SimpleGraph.fromRel fwd

private lemma fwd_adj {m : ℕ} {x y : Vt m} (h : fwd x y) : (gr m).Adj x y :=
  ⟨fun e => by subst e; rcases x with b | ⟨c, (⟨b, i⟩ | ⟨r, j⟩)⟩ <;> simp [fwd] at h, Or.inl h⟩

private def BOpen (P Q : Finset (Fin 9)) (r : Row) : Prop := ¬r.1 ⊆ P ∧ ¬r.1 ⊆ Q
private instance (P Q : Finset (Fin 9)) (r : Row) : Decidable (BOpen P Q r) := by unfold BOpen; infer_instance

private structure Pat where
  L : Finset (Fin 9)
  R : Finset (Fin 9)
  hL : L.card = 0 ∨ L.card = 4 ∨ L.card = 5
  hR : R.card = 0 ∨ R.card = 4 ∨ R.card = 5
  hI : (L ∩ R).card < 4
  cut : {r : Row // BOpen L R r} → Fin 3

private def Pat.pts (P : Pat) (b : Bool) : Finset (Fin 9) := if b then P.R else P.L
private lemma Pat.sOpen (P : Pat) (r : Row) (h : r.1 ⊆ P.L) : ¬r.1 ⊆ P.R := fun h' => by
  have := Finset.card_le_card (Finset.subset_inter h h'); have := P.hI; have := r.2; omega

private def isRem {m : ℕ} (F : Fin m → Pat) : Vt m → Prop
  | .inl _ => False
  | .inr (c, .inl (b, i)) => i ∈ (F c).pts b
  | .inr (c, .inr (r, i)) => ∃ h : BOpen (F c).L (F c).R r, i = (F c).cut ⟨r, h⟩

private def sLab {m : ℕ} (F : Fin m → Pat) : Vt m → Bool
  | .inl b => b
  | .inr (_, .inl (b, _)) => b
  | .inr (c, .inr (r, i)) =>
    if h : BOpen (F c).L (F c).R r then decide ((F c).cut ⟨r, h⟩ < i) else decide (r.1 ⊆ (F c).L)

private def cSet {m : ℕ} (F : Fin m → Pat) : Set (Vt m) := {x | isRem F x}

private lemma lab_fwd {m : ℕ} (F : Fin m → Pat) {x y : Vt m}
    (h : fwd x y) (hx : ¬isRem F x) (hy : ¬isRem F y) : sLab F x = sLab F y := by
  rcases x with b | ⟨c, (⟨b, j⟩ | ⟨r, i⟩)⟩ <;> rcases y with d | ⟨d, (⟨s, k⟩ | ⟨s, j'⟩)⟩ <;> try contradiction
  · exact h
  · obtain ⟨rfl, hjr, rfl⟩ := h
    have hj : j ∉ (F c).pts b := hx
    change b = sLab F (ln c s (eIdx b))
    cases b
    · have hl : ¬s.1 ⊆ (F c).L := fun hs => hj (hs hjr)
      by_cases h : BOpen (F c).L (F c).R s <;> simp [sLab, ln, eIdx, h, hl]
    · have hr : ¬s.1 ⊆ (F c).R := fun hs => hj (hs hjr)
      by_cases h : BOpen (F c).L (F c).R s
      · have he : (F c).cut ⟨s, h⟩ ≠ 2 := fun e => hy ⟨h, e.symm⟩
        simp [sLab, ln, eIdx, h, show (F c).cut ⟨s, h⟩ < 2 by omega]
      · have ht : s.1 ⊆ (F c).L := by by_contra hn; exact h ⟨hn, hr⟩
        simp [sLab, ln, eIdx, h, ht]
  · obtain ⟨rfl, rfl, hij⟩ := h
    by_cases h : BOpen (F c).L (F c).R r
    · have h1 : i ≠ (F c).cut ⟨r, h⟩ := fun e => hx ⟨h, e⟩
      have h2 : j' ≠ (F c).cut ⟨r, h⟩ := fun e => hy ⟨h, e⟩
      simp [sLab, h, show ((F c).cut ⟨r, h⟩ < i) ↔ ((F c).cut ⟨r, h⟩ < j') by omega]
    · simp [sLab, h]

private lemma flw {m : ℕ} (F : Fin m → Pat) {x y : Vt m} (hx : x ∉ cSet F) (hy : y ∉ cSet F)
    (h : (gr m).Adj x y) : ((gr m).induce (cSet F)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
  (show ((gr m).induce (cSet F)ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from h).reachable

private lemma surv_reach {m : ℕ} (F : Fin m → Pat) (x : Vt m) (hx : x ∉ cSet F) :
    ((gr m).induce (cSet F)ᶜ).Reachable ⟨x, hx⟩ ⟨tm (sLab F x), by simp [tm, cSet, isRem]⟩ := by
  rcases x with b | ⟨c, (⟨b, j⟩ | ⟨r, i⟩)⟩
  · exact Reachable.rfl
  · exact flw F hx (by simp [tm, cSet, isRem]) (fwd_adj (by rfl : fwd (tm b) (pt c b j))).symm
  · let b := sLab F (ln c r i)
    change ((gr m).induce (cSet F)ᶜ).Reachable ⟨ln c r i, hx⟩ ⟨tm b, _⟩
    have hsf : ¬r.1 ⊆ (F c).pts b ∧ ∀ j : Fin 3, (if b then i ≤ j else j ≤ i) → ln c r j ∉ cSet F := by
      by_cases h : BOpen (F c).L (F c).R r
      · have hne : i ≠ (F c).cut ⟨r, h⟩ := fun e => hx ⟨h, e⟩
        by_cases hi : (F c).cut ⟨r, h⟩ < i
        · rw [show b = true by simp [b, sLab, ln, h, hi]]
          exact ⟨h.2, fun j hj ⟨_, he⟩ => by change i ≤ j at hj; omega⟩
        · rw [show b = false by simp [b, sLab, ln, h, hi]]
          exact ⟨h.1, fun j hj ⟨_, he⟩ => by change j ≤ i at hj; omega⟩
      · have hs (j : Fin 3) : ln c r j ∉ cSet F := fun h' => h h'.1
        by_cases hl : r.1 ⊆ (F c).L
        · rw [show b = true by simp [b, sLab, ln, h, hl]]; exact ⟨(F c).sOpen r hl, fun j _ => hs j⟩
        · rw [show b = false by simp [b, sLab, ln, h, hl]]; exact ⟨hl, fun j _ => hs j⟩
    obtain ⟨j, hjr, hj⟩ := by simpa only [Finset.subset_iff, not_forall] using hsf.1
    have hE : ln c r (eIdx b) ∉ cSet F := hsf.2 _ (by cases b <;> first | exact Fin.zero_le _ | exact Fin.le_last i)
    have h2e : ∀ (d : Bool) (hd : ∀ k : Fin 3, (if d then i ≤ k else k ≤ i) → ln c r k ∉ cSet F),
        ((gr m).induce (cSet F)ᶜ).Reachable ⟨ln c r i, hd i (by cases d <;> simp)⟩
          ⟨ln c r (eIdx d), hd _ (by cases d <;> first | exact Fin.zero_le _ | exact Fin.le_last i)⟩ := fun d hd => by
      have s01 (h0 : ln c r 0 ∉ cSet F) (h1 : ln c r 1 ∉ cSet F) := flw F h0 h1 (fwd_adj (x := ln c r 0) (y := ln c r 1) ⟨rfl, rfl, rfl⟩)
      have s12 (h1 : ln c r 1 ∉ cSet F) (h2 : ln c r 2 ∉ cSet F) := flw F h1 h2 (fwd_adj (x := ln c r 1) (y := ln c r 2) ⟨rfl, rfl, rfl⟩)
      cases d <;> fin_cases i
      · exact Reachable.rfl
      · exact (s01 (hd 0 (by decide)) (hd 1 (by decide))).symm
      · exact ((s01 (hd 0 (by decide)) (hd 1 (by decide))).trans (s12 (hd 1 (by decide)) (hd 2 (by decide)))).symm
      · exact (s01 (hd 0 (by decide)) (hd 1 (by decide))).trans (s12 (hd 1 (by decide)) (hd 2 (by decide)))
      · exact s12 (hd 1 (by decide)) (hd 2 (by decide))
      · exact Reachable.rfl
    exact (h2e b hsf.2).trans ((flw F hE hj (fwd_adj (x := pt c b j) (y := ln c r (eIdx b)) ⟨rfl, hjr, rfl⟩).symm).trans
      (flw F hj (by simp [tm, cSet, isRem]) (fwd_adj (x := tm b) (y := pt c b j) rfl).symm))

private lemma gr_cut {m : ℕ} (F : Fin m → Pat) : Erdos150.IsMinimalCut (gr m) (cSet F) := by
  have hsep {x y : Vt m} (h : (gr m).Adj x y) (hx : x ∉ cSet F) (hy : y ∉ cSet F) : sLab F x = sLab F y :=
    h.2.elim (fun h' => lab_fwd F h' hx hy) (fun h' => (lab_fwd F h' hy hx).symm)
  have htouch (x : Vt m) (hx : x ∈ cSet F) (d : Bool) : ∃ y ∉ cSet F, sLab F y = d ∧ (gr m).Adj x y := by
    rcases x with b | ⟨c, (⟨b, j⟩ | ⟨r, i⟩)⟩
    · contradiction
    · by_cases hd : d = b
      · subst d; exact ⟨tm b, by simp [tm, cSet, isRem], rfl, (fwd_adj (by rfl : fwd (tm b) (pt c b j))).symm⟩
      · have : d = !b := by cases d <;> cases b <;> simp_all
        subst d
        have hsz : 4 ≤ ((F c).pts b).card := by
          have hp := Finset.card_pos.mpr ⟨j, hx⟩
          cases b
          · have := (F c).hL; change 0 < (F c).L.card at hp; change 4 ≤ (F c).L.card; omega
          · have := (F c).hR; change 0 < (F c).R.card at hp; change 4 ≤ (F c).R.card; omega
        obtain ⟨R, hR, hcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ (((F c).pts b).erase j).card by rw [Finset.card_erase_of_mem hx]; omega)
        have hjR : j ∉ R := fun h => (Finset.mem_erase.mp (hR h)).1 rfl
        let r : Row := ⟨insert j R, by rw [Finset.card_insert_of_notMem hjR, hcard]⟩
        have hsub : r.1 ⊆ (F c).pts b := Finset.insert_subset hx (hR.trans (Finset.erase_subset _ _))
        refine ⟨ln c r (eIdx b), fun ⟨h, _⟩ => by cases b <;> first | exact h.1 hsub | exact h.2 hsub, ?_,
          fwd_adj (⟨rfl, Finset.mem_insert_self j R, rfl⟩ : fwd (pt c b j) (ln c r (eIdx b)))⟩
        cases b
        · have hn : ¬BOpen (F c).L (F c).R r := fun h => h.1 hsub
          simp [sLab, ln, hn, show r.1 ⊆ (F c).L from hsub]
        · have hn : ¬BOpen (F c).L (F c).R r := fun h => h.2 hsub
          have hl : ¬r.1 ⊆ (F c).L := fun h => (F c).sOpen r h hsub
          simp [sLab, ln, hn, hl]
    · obtain ⟨h, rfl⟩ := hx
      let i := (F c).cut ⟨r, h⟩
      by_cases hi : i = eIdx d
      · have hb : ¬r.1 ⊆ (F c).pts d := by cases d <;> first | exact h.1 | exact h.2
        obtain ⟨j, hjr, hj⟩ := by simpa only [Finset.subset_iff, not_forall] using hb
        exact ⟨pt c d j, hj, rfl, show (gr m).Adj (ln c r i) (pt c d j) from hi.symm ▸ (fwd_adj (x := pt c d j) (y := ln c r (eIdx d)) ⟨rfl, hjr, rfl⟩).symm⟩
      · cases d
        · have hi' : i.val ≠ 0 := fun e => hi (Fin.ext e)
          let j : Fin 3 := ⟨i.val - 1, by omega⟩
          have hj : j < i := by change i.val - 1 < i.val; omega
          exact ⟨ln c r j, fun ⟨_, he⟩ => hj.ne he, by simp [sLab, ln, h, not_lt_of_ge hj.le, i],
            (fwd_adj (x := ln c r j) (y := ln c r i) ⟨rfl, rfl, by change i.val - 1 + 1 = i.val; omega⟩).symm⟩
        · have hi' : i.val ≠ 2 := fun e => hi (Fin.ext e)
          let j : Fin 3 := ⟨i.val + 1, by omega⟩
          have hj : i < j := by change i.val < i.val + 1; omega
          exact ⟨ln c r j, fun ⟨_, he⟩ => hj.ne he.symm, by simpa [sLab, ln, h, i] using hj,
            fwd_adj (⟨rfl, rfl, rfl⟩ : fwd (ln c r i) (ln c r j))⟩
  refine ⟨fun h => ?_, fun S hST => ?_⟩
  · have sl {x y : ↥(cSet F)ᶜ} (w : ((gr m).induce (cSet F)ᶜ).Walk x y) : sLab F x.1 = sLab F y.1 := by
      induction w with | nil => rfl | @cons a b c ha _ ih => exact (hsep ha a.2 b.2).trans ih
    obtain ⟨w⟩ := h ⟨tm false, by simp [tm, cSet, isRem]⟩ ⟨tm true, by simp [tm, cSet, isRem]⟩
    simpa [sLab, tm] using sl w
  · obtain ⟨z, hzT, hzS⟩ := Set.exists_of_ssubset hST
    let tmS (b : Bool) : ↥Sᶜ := ⟨tm b, fun h => by simp [tm, cSet, isRem] at hST; exact (by simp [tm, cSet, isRem] : tm b ∉ cSet F) (hST.le h)⟩
    let g : (gr m).induce (cSet F)ᶜ →g (gr m).induce Sᶜ := (SimpleGraph.induceHomOfLE (gr m) (Set.compl_subset_compl.mpr hST.le)).toHom
    have old (x : Vt m) (hx : x ∉ cSet F) : ((gr m).induce Sᶜ).Reachable ⟨x, fun h => hx (hST.le h)⟩ (tmS (sLab F x)) :=
      (surv_reach F x hx).map g
    have rst (x : Vt m) (hxT : x ∈ cSet F) (hxS : x ∉ S) (b : Bool) : ((gr m).induce Sᶜ).Reachable ⟨x, hxS⟩ (tmS b) := by
      obtain ⟨y, hy, hl, hxy⟩ := htouch x hxT b
      exact (show ((gr m).induce Sᶜ).Adj ⟨x, hxS⟩ ⟨y, fun h => hy (hST.le h)⟩ from hxy).reachable.trans (hl ▸ old y hy)
    have hb := (rst z hzT hzS true).symm.trans (rst z hzT hzS false)
    have all (x : ↥Sᶜ) : ((gr m).induce Sᶜ).Reachable x (tmS false) := by
      by_cases hx : x.1 ∈ cSet F
      · exact rst _ hx x.2 false
      · have hh := old x.1 hx
        cases h : sLab F x.1
        · simpa only [h] using hh
        · exact (show ((gr m).induce Sᶜ).Reachable x (tmS true) by simpa only [h] using hh).trans hb
    exact fun x y => (all x).trans (all y).symm

private abbrev Pts (k : ℕ) := ↥((univ : Finset (Fin 9)).powersetCard k)
private def sz (i : Fin 3) : ℕ := ![0, 4, 5] i
private abbrev VR (P : Finset (Fin 9)) (q : ℕ) := {Q : Pts q // (P ∩ Q.1).card < 4}
private def canP (p : ℕ) : Finset (Fin 9) := univ.filter fun i => i.val < p
private def rCnt (i j : Fin 3) : ℕ := (![![1, 126, 126], ![1, 125, 121], ![1, 121, 105]] : Fin 3 → Fin 3 → ℕ) i j

private lemma card_right (i j : Fin 3) (P : Pts (sz i)) : Fintype.card (VR P.1 (sz j)) = rCnt i j := by
  classical
  have hc : P.1.card = (canP (sz i)).card :=
    (Finset.mem_powersetCard.mp P.2).2.trans (by fin_cases i <;> decide +kernel : sz i = (canP (sz i)).card)
  let s := Finset.equivOfCardEq hc
  let f (x : Fin 9) : Fin 9 := if hx : x ∈ P.1 then (s ⟨x, hx⟩).1 else 0
  have hinj : Set.InjOn f P.1 := fun a ha b hb h => by
    simp only [f, dif_pos (show a ∈ P.1 from ha), dif_pos (show b ∈ P.1 from hb)] at h
    exact congrArg Subtype.val (s.injective (Subtype.ext h))
  obtain ⟨e0, he0⟩ := Finset.exists_equiv_extend_of_card_eq (t := (univ : Finset (Fin 9))) (by simp) (subset_univ (P.1.image f)) hinj
  let e : Equiv.Perm (Fin 9) := e0.trans ⟨Subtype.val, fun x => ⟨x, mem_univ _⟩, fun _ => Subtype.ext rfl, fun _ => rfl⟩
  have he : P.1.map e.toEmbedding = canP (sz i) := Finset.eq_of_subset_of_card_le (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx; change (e0 y).1 ∈ canP (sz i); rw [he0 _ hy]; simp [f, hy]) (by simp [hc])
  have cM (X : Finset (Fin 9)) (g : Equiv.Perm (Fin 9)) (hX : X ∈ (univ : Finset (Fin 9)).powersetCard (sz j)) :
      X.map g.toEmbedding ∈ (univ : Finset (Fin 9)).powersetCard (sz j) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simpa using (Finset.mem_powersetCard.mp hX).2⟩
  have eM (X : Finset (Fin 9)) (g : Equiv.Perm (Fin 9)) : (X.map g.toEmbedding).map g.symm.toEmbedding = X := by
    rw [Finset.map_map, show g.toEmbedding.trans g.symm.toEmbedding = Function.Embedding.refl _ from
      Function.Embedding.ext fun x => g.symm_apply_apply x, map_refl]
  have he' : (canP (sz i)).map e.symm.toEmbedding = P.1 := by rw [← he, eM]
  have vld (g : Equiv.Perm (Fin 9)) (R S X : Finset (Fin 9)) (hRS : R.map g.toEmbedding = S) (hX : (R ∩ X).card < 4) :
      (S ∩ X.map g.toEmbedding).card < 4 := by rw [← hRS, ← map_inter, card_map]; exact hX
  let eqv : VR P.1 (sz j) ≃ VR (canP (sz i)) (sz j) :=
    ⟨fun T => ⟨⟨T.1.1.map e.toEmbedding, cM _ _ T.1.2⟩, vld _ _ _ _ he T.2⟩,
     fun T => ⟨⟨T.1.1.map e.symm.toEmbedding, cM _ _ T.1.2⟩, vld _ _ _ _ he' T.2⟩,
     fun _ => Subtype.ext (Subtype.ext (eM _ e)), fun _ => Subtype.ext (Subtype.ext (eM _ e.symm))⟩
  rw [Fintype.card_congr eqv]; fin_cases i <;> fin_cases j <;> decide +kernel

private abbrev Data := Σ i : Fin 3 × Fin 3, Σ P : Pts (sz i.1), Σ Q : VR P.1 (sz i.2), {r : Row // BOpen P.1 Q.1.1 r} → Fin 3

private lemma sz_ok (i : Fin 3) : sz i = 0 ∨ sz i = 4 ∨ sz i = 5 := by fin_cases i <;> decide

private def fromData (x : Data) : Pat :=
  ⟨x.2.1.1, x.2.2.1.1.1,
   (Finset.mem_powersetCard.mp x.2.1.2).2.symm ▸ sz_ok x.1.1,
   (Finset.mem_powersetCard.mp x.2.2.1.1.2).2.symm ▸ sz_ok x.1.2,
   x.2.2.1.2, x.2.2.2⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
private lemma card_data : Fintype.card Data =
    3 ^ 126 + 252 * 3 ^ 125 + 252 * 3 ^ 121 + 15750 * 3 ^ 124 + 30492 * 3 ^ 120 + 13230 * 3 ^ 116 := by
  classical
  have cSub (P : Finset (Fin 9)) : Fintype.card {r : Row // r.1 ⊆ P} = P.card.choose 4 := by
    let e : {r : Row // r.1 ⊆ P} ≃ ↥(P.powersetCard 4) :=
      ⟨fun r => ⟨r.1.1, Finset.mem_powersetCard.mpr ⟨r.2, r.1.2⟩⟩,
       fun r => ⟨⟨r.1, (Finset.mem_powersetCard.mp r.2).2⟩, (Finset.mem_powersetCard.mp r.2).1⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard]
  have cRow : Fintype.card Row = 126 := by
    let e : Row ≃ Pts 4 := ⟨fun r => ⟨r.1, mem_powersetCard.mpr ⟨subset_univ _, r.2⟩⟩,
      fun r => ⟨r.1, (Finset.mem_powersetCard.mp r.2).2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e]; simp [Pts]; decide
  have cOpen (p q : ℕ) (P : Pts p) (Q : VR P.1 q) : Fintype.card {r : Row // BOpen P.1 Q.1.1 r} = 126 - (p.choose 4 + q.choose 4) := by
    let e := Equiv.subtypeEquivRight fun r : Row => show BOpen P.1 Q.1.1 r ↔ ¬(r.1 ⊆ P.1 ∨ r.1 ⊆ Q.1.1) from not_or.symm
    have hd : Disjoint (fun r : Row => r.1 ⊆ P.1) (fun r : Row => r.1 ⊆ Q.1.1) := fun _ hP hQ r hr => by
      have := Finset.card_le_card (Finset.subset_inter (hP r hr) (hQ r hr)); have := Q.2; have := r.2; omega
    rw [Fintype.card_congr e, Fintype.card_subtype_compl, cRow, Fintype.card_subtype_or_disjoint _ _ hd,
      cSub, cSub, (Finset.mem_powersetCard.mp P.2).2, (Finset.mem_powersetCard.mp Q.1.2).2]
  simp only [Data, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
  simp_rw [cOpen]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_right, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]
  rw [Fintype.sum_prod_type]; simp only [Fin.sum_univ_three]; decide +kernel

private lemma cut_count (m : ℕ) : (Fintype.card Data) ^ m ≤ Erdos150.maxMinimalCuts (396 * m + 2) := by
  classical
  let n := 396 * m + 2
  have hc : Fintype.card (Vt m) = n := by simp [Vt, Fintype.card_prod, n, show Nat.choose 9 4 = 126 by decide]; omega
  let e : Fin n ≃ Vt m := (Fintype.equivFinOfCardEq hc).symm
  let G := (gr m).comap e
  let rInd (S : Set (Vt m)) : (G.induce (e ⁻¹' S)ᶜ) ≃g (gr m).induce Sᶜ := ⟨e.subtypeEquiv fun _ => Iff.rfl, by intros; rfl⟩
  let fam : Set (Set (Fin n)) := {T | Erdos150.IsMinimalCut G T}
  let f (F : Fin m → Data) : fam := ⟨e ⁻¹' cSet (fun c => fromData (F c)),
    ⟨fun h => (gr_cut _).1 ((rInd _).preconnected_iff.mp h), fun S hST => by
      have hpre : e ⁻¹' (e '' S) = S := Set.preimage_image_eq _ e.injective
      have hss : e '' S ⊂ cSet (fun c => fromData (F c)) := lt_of_le_of_ne (Set.image_subset_iff.mpr hST.le) fun h' => hST.ne (by rw [← h', hpre])
      rw [← hpre]; exact (rInd _).preconnected_iff.mpr ((gr_cut _).2 _ hss)⟩⟩
  have hinj : Function.Injective f := fun F H h => by
    have hset := Set.preimage_injective.mpr e.surjective (congrArg Subtype.val h)
    have hsz : Function.Injective sz := by decide +kernel
    funext c
    have hmem (x : Vt m) : x ∈ cSet (fun c => fromData (F c)) ↔ x ∈ cSet (fun c => fromData (H c)) := Set.ext_iff.mp hset x
    have hP : (fromData (F c)).L = (fromData (H c)).L := by ext i; exact hmem (pt c false i)
    have hQ : (fromData (F c)).R = (fromData (H c)).R := by ext i; exact hmem (pt c true i)
    have hcut : fromData (F c) = fromData (H c) := by
      generalize hFc : fromData (F c) = p at hP hQ ⊢
      generalize hHc : fromData (H c) = q at hP hQ ⊢
      rcases p with ⟨P, Q, l, r, hi, f1⟩; rcases q with ⟨P', Q', l', r', hi', f2⟩
      change P = P' at hP; change Q = Q' at hQ; subst P'; subst Q'
      suffices f1 = f2 by subst f2; rfl
      funext ⟨R, hR⟩
      have hh := hmem (ln c R (f1 ⟨R, hR⟩))
      change (∃ h : BOpen (fromData (F c)).L (fromData (F c)).R R, f1 ⟨R, hR⟩ = (fromData (F c)).cut ⟨R, h⟩) ↔
        (∃ h : BOpen (fromData (H c)).L (fromData (H c)).R R, f1 ⟨R, hR⟩ = (fromData (H c)).cut ⟨R, h⟩) at hh
      rw [hFc, hHc] at hh; exact (hh.mp ⟨hR, rfl⟩).2
    rcases hF : F c with ⟨⟨i, j⟩, P, Q, g1⟩; rcases hH : H c with ⟨⟨i', j'⟩, P', Q', g2⟩
    rw [hF, hH] at hcut
    have hp : P.1 = P'.1 := congrArg Pat.L hcut; have hq : Q.1.1 = Q'.1.1 := congrArg Pat.R hcut
    have hi : i = i' := hsz ((Finset.mem_powersetCard.mp P.2).2.symm.trans ((congrArg Finset.card hp).trans (Finset.mem_powersetCard.mp P'.2).2))
    have hj : j = j' := hsz ((Finset.mem_powersetCard.mp Q.1.2).2.symm.trans ((congrArg Finset.card hq).trans (Finset.mem_powersetCard.mp Q'.1.2).2))
    subst i'; subst j'; have : P = P' := Subtype.ext hp; subst P'; have : Q = Q' := Subtype.ext (Subtype.ext hq); subst Q'
    change Pat.mk P.1 Q.1.1 _ _ _ g1 = Pat.mk P.1 Q.1.1 _ _ _ g2 at hcut; cases hcut; rfl
  have hcnt := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_fun, Nat.card_fin, Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hcnt
  exact hcnt.trans (le_csSup ⟨Nat.card (Set (Fin n)), fun _ ⟨_, h⟩ => h ▸ Set.ncard_le_card _⟩ ⟨G, rfl⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private lemma base_lt : (1.4457 : ℝ) ^ (396 : ℕ) < (Fintype.card Data : ℝ) := by
  rw [card_data, show (1.4457 : ℝ) = 14457 / 10000 by norm_num, div_pow, div_lt_iff₀ (by positivity)]
  exact_mod_cast (by decide +kernel : (14457 : ℕ) ^ 396 <
    (3 ^ 126 + 252 * 3 ^ 125 + 252 * 3 ^ 121 + 15750 * 3 ^ 124 + 30492 * 3 ^ 120 + 13230 * 3 ^ 116) * 10000 ^ 396)

theorem OMA.solution : type_of% @Erdos150.erdos_150.variants.lower_bound := by
  intro α hα; by_contra! hb
  let b : ℝ := 1.4457; let c : ℝ := (Fintype.card Data : ℝ); let n (m : ℕ) := 396 * m + 2
  have hrat : 1 < c / b ^ 396 := (one_lt_div (by positivity)).mpr base_lt
  have hn : Tendsto n atTop atTop := tendsto_atTop_atTop.mpr fun N => ⟨N, fun m hm => by dsimp [n]; omega⟩
  obtain ⟨m, hN, hF⟩ := (((hα.comp hn).eventually (Iio_mem_nhds hb)).and
    ((tendsto_pow_atTop_atTop_of_one_lt hrat).eventually (eventually_gt_atTop (b ^ 2)))).exists
  change (Erdos150.maxMinimalCuts (n m) : ℝ) ^ (1 / (n m : ℝ)) < b at hN
  have hpow : (Erdos150.maxMinimalCuts (n m) : ℝ) < b ^ (n m) := by
    have h0 : n m ≠ 0 := by dsimp [n]; omega
    have hh := pow_lt_pow_left₀ hN (by positivity) h0
    rwa [← Real.rpow_mul_natCast (by positivity), one_div_mul_cancel (by exact_mod_cast h0), Real.rpow_one] at hh
  have hcB : c ^ m ≤ (Erdos150.maxMinimalCuts (n m) : ℝ) := by dsimp [c, n]; exact_mod_cast cut_count m
  rw [div_pow, lt_div_iff₀ (by positivity : 0 < (b ^ 396) ^ m)] at hF
  have hbB : b ^ (n m) < c ^ m := by dsimp [n]; rwa [pow_add, pow_mul, mul_comm]
  exact lt_irrefl _ ((hcB.trans_lt hpow).trans hbB)
