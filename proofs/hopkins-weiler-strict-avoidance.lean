import OMAStatements.S_hopkins_weiler_strict_avoidance

open OMA.S_hopkins_weiler_strict_avoidance

namespace OMA_Helpers

variable {P : Type*} [PartialOrder P] {n : ℕ}
variable {w : Fin n ≃ P} {i j k : Fin n}

def Good (w : Fin n ≃ P) : Prop :=
  ∀ p q r a b c, OccursA w p q r → OccursB w a b c → r ≤ c

def BestB (w : Fin n ≃ P) (j k : Fin n) : Prop :=
  (∃ i, OccursB w i j k) ∧
  (∀ a b c, OccursB w a b c → k ≤ c ∧ (c = k → j ≤ b))

def BestA (w : Fin n ≃ P) (j k : Fin n) : Prop :=
  (∃ i, OccursA w i j k) ∧
  (∀ a b c, OccursA w a b c → c ≤ k ∧ (c = k → b ≤ j))

def sw (w : Fin n ≃ P) (j k : Fin n) : Fin n ≃ P :=
  (Equiv.swap j k).trans w

section
omit [PartialOrder P]
@[simp] lemma sw_left : sw w j k j = w k := by simp [sw]
@[simp] lemma sw_right : sw w j k k = w j := by simp [sw]
lemma sw_other {p : Fin n} (hp : p ≠ j) (hq : p ≠ k) :
    sw w j k p = w p := by simp [sw, Equiv.swap_apply_of_ne_of_ne hp hq]

lemma sw_twice : sw (sw w j k) j k = w := by
  simp [sw, ← Equiv.trans_assoc, Equiv.swap_swap]

end

lemma getBest (h : ∃ i j k, OccursB w i j k) : ∃ j k, BestB w j k := by
  obtain ⟨k, hk, hmin⟩ := wellFounded_lt.has_min {k | ∃ i j, OccursB w i j k}
    (by obtain ⟨i,j,k,h⟩ := h; exact ⟨k,i,j,h⟩)
  obtain ⟨j, hj, hjmin⟩ := wellFounded_lt.has_min {j | ∃ i, OccursB w i j k}
    (by obtain ⟨i,j,h⟩ := hk; exact ⟨j,i,h⟩)
  refine ⟨j,k,hj,fun a b c hc => ⟨le_of_not_gt (hmin c ⟨a,b,hc⟩), ?_⟩⟩
  rintro rfl
  exact le_of_not_gt (hjmin b ⟨a,hc⟩)

lemma swap_best (hg : Good w) (hb : BestB w j k) :
    Good (sw w j k) ∧ BestA (sw w j k) j k := by
  obtain ⟨⟨i, hi⟩, hmin⟩ := hb
  have hij := hi.1
  have hjk := hi.2.1
  have hik := hij.trans hjk
  have wi := hi.2.2.1
  have wj := hi.2.2.2.1
  have inc := hi.2.2.2.2
  have oldA : ∀ p q r, k < r → ¬ OccursA w p q r :=
    fun p q r hr ha => (not_le_of_gt hr) (hg p q r i j k ha hi)
  have oldB : ∀ p q r, r < k → ¬ OccursB w p q r :=
    fun p q r hr ha => (not_le_of_gt hr) (hmin p q r ha).1
  have laterB : ∀ p q r, OccursB (sw w j k) p q r → k ≤ r := by
    intro p q r hh
    by_contra! hr
    obtain ⟨hpq,hqr,hp,hq,hinc⟩ := hh
    have hpk : p ≠ k := (hpq.trans (hqr.trans hr)).ne
    have hqk : q ≠ k := (hqr.trans hr).ne
    have hrk : r ≠ k := hr.ne
    by_cases hrj : r = j
    · subst r
      rw [sw_other (hpq.trans hqr).ne hpk, sw_left] at hp
      rw [sw_other hqr.ne hqk, sw_left] at hq
      rw [sw_other (hpq.trans hqr).ne hpk, sw_other hqr.ne hqk] at hinc
      exact (not_le_of_gt hqr) ((hmin p q k ⟨hpq,hqr.trans hjk,hp,hq,hinc⟩).2 rfl)
    rw [sw_other hrj hrk] at hp hq
    by_cases hpj : p = j
    · subst p
      rw [sw_left] at hp
      exact oldB i j r hr ⟨hij,hpq.trans hqr,wi.trans hp,wj.trans hp,inc⟩
    by_cases hqj : q = j
    · subst q
      rw [sw_left] at hq
      exact oldB i j r hr ⟨hij,hqr,wi.trans hq,wj.trans hq,inc⟩
    rw [sw_other hpj hpk] at hp
    rw [sw_other hqj hqk] at hq
    rw [sw_other hpj hpk, sw_other hqj hqk] at hinc
    exact oldB p q r hr ⟨hpq,hqr,hp,hq,hinc⟩
  have earlierA : ∀ p q r, OccursA (sw w j k) p q r → r ≤ k := by
    intro p q r hh
    by_contra! hr
    obtain ⟨hpq,hqr,hp,hq,hinc⟩ := hh
    rw [sw_other (hjk.trans hr).ne.symm hr.ne.symm] at hq hinc
    by_cases hqj : q = j
    · subst q
      rw [sw_other hpq.ne (hpq.trans hjk).ne, sw_left] at hp
      rw [sw_left] at hq
      rw [sw_other hpq.ne (hpq.trans hjk).ne] at hinc
      exact oldA p k r hr ⟨hpq.trans hjk,hr,hp,hq,hinc⟩
    by_cases hqk : q = k
    · subst q
      rw [sw_right] at hp hq
      by_cases hpj : p = j
      · subst p
        rw [sw_left] at hp
        exact (lt_asymm hp wj)
      rw [sw_other hpj hpq.ne] at hp hinc
      exact oldA p k r hr ⟨hpq,hr,hp.trans wj,hq.trans wj,hinc⟩
    rw [sw_other hqj hqk] at hp hq
    by_cases hpj : p = j
    · subst p
      rw [sw_left] at hp hinc
      rcases lt_or_gt_of_ne hqk with hlt | hgt
      · exact oldB i j q hlt ⟨hij,hpq,wi.trans hp,wj.trans hp,inc⟩
      · exact oldA k q r hr ⟨hgt,hqr,hp,hq,hinc⟩
    by_cases hpk : p = k
    · subst p
      rw [sw_right] at hp hinc
      exact oldA j q r hr ⟨hjk.trans hpq,hqr,hp,hq,hinc⟩
    rw [sw_other hpj hpk] at hp hinc
    exact oldA p q r hr ⟨hpq,hqr,hp,hq,hinc⟩
  refine ⟨fun p q r a b c ha hb => (earlierA p q r ha).trans (laterB a b c hb),
    ⟨i, hij,hjk,?_,?_,?_⟩, fun p q r ha => ⟨earlierA p q r ha,?_⟩⟩
  · simpa [sw_other hij.ne hik.ne] using wi
  · simpa using wj
  · simpa [sw_other hij.ne hik.ne] using inc
  rintro rfl
  by_contra! h
  obtain ⟨hpq,hqk,hp,hq,hinc⟩ := ha
  rw [sw_other h.ne.symm hqk.ne, sw_right] at hq
  rw [sw_other h.ne.symm hqk.ne] at hp
  rw [sw_right] at hinc
  by_cases hpj : p = j
  · subst p
    rw [sw_left] at hp
    exact oldB i j q hqk ⟨hij,h,wi.trans hp,wj.trans hp,inc⟩
  rw [sw_other hpj (hpq.trans hqk).ne] at hp hinc
  rcases lt_or_gt_of_ne hpj with hlt | hgt
  · exact oldB p j q hqk ⟨hlt,h,hp,hq,hinc⟩
  · exact oldB j p q hqk ⟨hgt,hpq,hq,hp,hinc.2,hinc.1⟩

lemma uniqueA {j' k' : Fin n} (h : BestA w j k) (h' : BestA w j' k') :
    j = j' ∧ k = k' := by
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨i',hi'⟩ := h'.1
  have e := le_antisymm (h'.2 i j k hi).1 (h.2 i' j' k' hi').1
  exact ⟨le_antisymm ((h'.2 i j k hi).2 e) ((h.2 i' j' k' hi').2 e.symm),e⟩

lemma getBestA (h : ∃ i j k, OccursA w i j k) : ∃ j k, BestA w j k := by
  obtain ⟨k, hk, hmin⟩ := (wellFounded_gt (α := Fin n)).has_min {k | ∃ i j, OccursA w i j k}
    (by obtain ⟨i,j,k,h⟩ := h; exact ⟨k,i,j,h⟩)
  obtain ⟨j, hj, hjmin⟩ := (wellFounded_gt (α := Fin n)).has_min {j | ∃ i, OccursA w i j k}
    (by obtain ⟨i,j,h⟩ := hk; exact ⟨j,i,h⟩)
  refine ⟨j,k,hj,fun a b c hc => ⟨le_of_not_gt (hmin c ⟨a,b,hc⟩), ?_⟩⟩
  rintro rfl
  exact le_of_not_gt (hjmin b ⟨a,hc⟩)

lemma uniqueB {j' k' : Fin n} (h : BestB w j k) (h' : BestB w j' k') :
    j = j' ∧ k = k' := by
  obtain ⟨i,hi⟩ := h.1
  obtain ⟨i',hi'⟩ := h'.1
  have e := le_antisymm (h.2 i' j' k' hi').1 (h'.2 i j k hi).1
  exact ⟨le_antisymm ((h.2 i' j' k' hi').2 e.symm) ((h'.2 i j k hi).2 e),e⟩

lemma swap_back (h1 : ¬ ContainsR1 P) (h2 : ¬ ContainsR2 P) (hg : Good w) (hb : BestA w j k) :
    Good (sw w j k) ∧ BestB (sw w j k) j k := by
  have F1 : ∀ c u x y : P, c < u → u < y → x < y → (¬ c ≤ x ∧ ¬ x ≤ c) →
      (¬ u ≤ x ∧ ¬ x ≤ u) → False := fun c u x y a b c' d e => h1 ⟨c,u,x,y,a,b,c',d,e⟩
  obtain ⟨⟨i, hi⟩, hmax⟩ := hb
  obtain ⟨hij,hjk,wi,wk,inc⟩ := id hi
  have inc1 := inc.1
  have inc2 := inc.2
  have hik := hij.trans hjk
  have oldA : ∀ p q r, k < r → ¬ OccursA w p q r :=
    fun p q r hr ha => (not_le_of_gt hr) (hmax p q r ha).1
  have oldA' : ∀ p q, j < q → ¬ OccursA w p q k :=
    fun p q hr ha => (not_le_of_gt hr) ((hmax p q k ha).2 rfl)
  have oldB : ∀ p q r, r < k → ¬ OccursB w p q r :=
    fun p q r hr ha => (not_le_of_gt hr) (hg i j k p q r hi ha)
  have laterB : ∀ p q r, OccursB (sw w j k) p q r → k ≤ r := by
    intro p q r hh
    by_contra! hr
    obtain ⟨hpq,hqr,hp,hq,hinc⟩ := hh
    have hpk : p ≠ k := (hpq.trans (hqr.trans hr)).ne
    have hqk : q ≠ k := (hqr.trans hr).ne
    have hrk : r ≠ k := hr.ne
    by_cases hrj : r = j
    · subst r
      rw [sw_other (hpq.trans hqr).ne hpk, sw_left] at hp
      rw [sw_other hqr.ne hqk, sw_left] at hq
      rw [sw_other (hpq.trans hqr).ne hpk, sw_other hqr.ne hqk] at hinc
      exact oldB p q j hjk ⟨hpq,hqr,hp.trans wk,hq.trans wk,hinc⟩
    rw [sw_other hrj hrk] at hp hq
    by_cases hpj : p = j
    · subst p
      rw [sw_left] at hp hinc
      rw [sw_other hpq.ne' hqk] at hq hinc
      exact oldA' q r (hpq.trans hqr) ⟨hqr,hr,hq,hp,hinc.2,hinc.1⟩
    by_cases hqj : q = j
    · subst q
      rw [sw_left] at hq hinc
      rw [sw_other hpj hpk] at hp hinc
      exact oldA' p r hqr ⟨hpq.trans hqr,hr,hp,hq,hinc⟩
    rw [sw_other hpj hpk] at hp
    rw [sw_other hqj hqk] at hq
    rw [sw_other hpj hpk, sw_other hqj hqk] at hinc
    exact oldB p q r hr ⟨hpq,hqr,hp,hq,hinc⟩
  have earlierA : ∀ p q r, OccursA (sw w j k) p q r → r ≤ k := by
    intro p q r hh
    by_contra! hr
    obtain ⟨hpq,hqr,hp,hq,hinc⟩ := hh
    have hir : w i ≠ w r := fun h => (hik.trans hr).ne (w.injective h)
    have hkr : w k ≠ w r := fun h => hr.ne (w.injective h)
    rw [sw_other (hjk.trans hr).ne.symm hr.ne.symm] at hq hinc
    have cmp : w r < w j → w i < w r ∨ w r < w i := by
      intro h
      by_contra! hc
      exact oldA i j r hr ⟨hij, hjk.trans hr, wi, h, fun h => hc.1 (lt_of_le_of_ne h hir),
        fun h => hc.2 (lt_of_le_of_ne h hir.symm)⟩
    by_cases hqj : q = j
    · subst q
      rw [sw_other hpq.ne (hpq.trans hjk).ne, sw_left] at hp
      rw [sw_left] at hq
      rw [sw_other hpq.ne (hpq.trans hjk).ne] at hinc
      exact oldA p j r hr ⟨hpq,hqr,hp.trans wk,hq.trans wk,hinc⟩
    by_cases hqk : q = k
    · subst q
      rw [sw_right] at hp hq
      by_cases hpj : p = j
      · subst p
        rw [sw_left] at hp hinc
        rcases cmp hq with h | h
        · exact F1 _ _ _ _ h hq wk inc ⟨hinc.2,hinc.1⟩
        · exact F1 _ _ _ _ h wi wk ⟨hinc.2,hinc.1⟩ inc
      rw [sw_other hpj hpq.ne] at hp hinc
      rcases lt_or_gt_of_ne hpj with hlt | hgt
      · exact oldA p j r hr ⟨hlt,hjk.trans hr,hp,hq,hinc⟩
      have hi1 := hinc.1
      have hi2 := hinc.2
      have hip : w i ≠ w p := fun h => (hij.trans hgt).ne (w.injective h)
      have hkp : w k ≠ w p := fun h => hpq.ne' (w.injective h)
      rcases cmp hq with h | h
      · have a1 : w k < w r := by
          by_contra hc
          exact F1 _ _ _ _ h hq wk inc ⟨fun h' => inc1 (h.le.trans h'),
            fun h' => hc (lt_of_le_of_ne h' hkr)⟩
        have a2 : w i < w p := by
          by_contra hc
          exact F1 _ _ _ _ h hq hp ⟨fun h' => hc (lt_of_le_of_ne h' hip),
            fun h' => hi1 (h'.trans h.le)⟩ ⟨hi2,hi1⟩
        have a3 : w k < w p := by
          by_contra hc
          exact F1 _ _ _ _ a1 hq hp ⟨fun h' => hc (lt_of_le_of_ne h' hkp),
            fun h' => hi1 (h'.trans a1.le)⟩ ⟨hi2,hi1⟩
        exact oldA' i p hgt ⟨hij.trans hgt,hpq,a2,a3,inc⟩
      · have a1 : w r < w k := by
          by_contra hc
          exact F1 _ _ _ _ h wi wk ⟨fun h' => hc (lt_of_le_of_ne h' hkr.symm),
            fun h' => inc2 (h'.trans h.le)⟩ inc
        have a3 : w p < w k := by
          by_contra hc
          exact F1 _ _ _ _ a1 wk hp ⟨hi2,hi1⟩ ⟨fun h' => hi2 (a1.le.trans h'),
            fun h' => hc (lt_of_le_of_ne h' hkp.symm)⟩
        exact oldA p k r hr ⟨hpq,hr,a3,a1,hinc⟩
    rw [sw_other hqj hqk] at hp hq
    by_cases hpj : p = j
    · subst p
      rw [sw_left] at hp hinc
      rcases lt_or_gt_of_ne hqk with hlt | hgt
      · have b1 : ¬ w i ≤ w q := fun h => oldA' i q hpq ⟨hij.trans hpq,hlt,
          lt_of_le_of_ne h (fun h => (hij.trans hpq).ne (w.injective h)),hp,inc⟩
        have b2 : ¬ w q ≤ w i := fun h => inc2 (hp.le.trans h)
        have b3 : ¬ w i ≤ w r := fun h => b1 (h.trans hq.le)
        have b4 : ¬ w r ≤ w i := fun h =>
          F1 _ _ _ _ (lt_of_le_of_ne h hir.symm) wi wk ⟨hinc.2,hinc.1⟩ inc
        have b5 : ¬ w j ≤ w q := fun h => b1 (wi.le.trans h)
        have b6 : ¬ w q ≤ w j := fun h =>
          F1 _ _ _ _ hq (lt_of_le_not_ge h b5) wi ⟨b4,b3⟩ ⟨b2,b1⟩
        have b7 : ¬ w r ≤ w j := fun h => oldA i j r hr ⟨hij,hjk.trans hr,wi,
          lt_of_le_of_ne h (fun h => (hjk.trans hr).ne' (w.injective h)),b3,b4⟩
        have b8 : ¬ w j ≤ w r := fun h => b3 (wi.le.trans h)
        exact h2 ⟨w i,w k,w r,w j,w q,wi,wk,hp,hq,inc,⟨b3,b4⟩,hinc,⟨b1,b2⟩,⟨b7,b8⟩,⟨b5,b6⟩⟩
      · exact oldA k q r hr ⟨hgt,hqr,hp,hq,hinc⟩
    by_cases hpk : p = k
    · subst p
      rw [sw_right] at hp hinc
      exact oldA j q r hr ⟨hjk.trans hpq,hqr,hp,hq,hinc⟩
    rw [sw_other hpj hpk] at hp hinc
    exact oldA p q r hr ⟨hpq,hqr,hp,hq,hinc⟩
  refine ⟨fun p q r a b c ha hb => (earlierA p q r ha).trans (laterB a b c hb),
    ⟨i, hij,hjk,?_,?_,?_⟩, fun p q r ha => ⟨laterB p q r ha,?_⟩⟩
  · simpa [sw_other hij.ne hik.ne] using wi
  · simpa using wk
  · simpa [sw_other hij.ne hik.ne] using inc
  rintro rfl
  by_contra! h
  obtain ⟨hpq,hqk,hp,hq,hinc⟩ := ha
  rw [sw_other h.ne hqk.ne, sw_right] at hq
  rw [sw_other (hpq.trans h).ne (hpq.trans hqk).ne] at hp hinc
  rw [sw_right] at hp
  rw [sw_other h.ne hqk.ne] at hinc
  exact oldB p q j hjk ⟨hpq,h,hp,hq,hinc⟩

variable [Fintype P]

omit [PartialOrder P] in
lemma sortedWord {L : Type*} [LinearOrder L] (g : P → L) (hg : Function.Injective g) :
    ∃ w : Fin (Fintype.card P) ≃ P, ∀ i j, i < j → g (w i) < g (w j) := by
  let := LinearOrder.lift' g hg
  let e := Fintype.orderIsoFinOfCardEq P rfl
  exact ⟨e.toEquiv, fun i j h => e.strictMono h⟩

lemma word (κ : P → ℕ) : ∃ w : Fin (Fintype.card P) ≃ P,
    ∀ i j, i < j → κ (w i) ≤ κ (w j) ∧ (w i < w j → κ (w i) < κ (w j)) := by
  classical
  let g : P → ℕ ×ₗ LinearExtension Pᵒᵈ :=
    fun a => toLex (κ a, toLinearExtension (OrderDual.toDual a))
  have hg : Function.Injective g := by
    intro a b h
    exact congrArg (fun z => (ofLex z).2) h
  obtain ⟨w, hw⟩ := sortedWord g hg
  refine ⟨w, fun i j hij => ?_⟩
  have h := hw i j hij
  rw [Prod.Lex.lt_iff] at h
  rcases h with h | ⟨h,hh⟩
  · exact ⟨le_of_lt h, fun _ => h⟩
  · refine ⟨le_of_eq h, fun hlt => False.elim (not_le_of_gt hh ?_)⟩
    exact toLinearExtension.monotone (OrderDual.toDual_le_toDual.mpr hlt.le)

def Gap (P : Type*) [Fintype P] [PartialOrder P] : Prop :=
  ∃ (w : Fin (Fintype.card P) ≃ P), ∃ j k, Good w ∧ BestA w j k ∧ ¬ Good (sw w j k)

lemma makeGap {u x c y v : P} (uy : u < y) (xy : x < y) (xv : x < v) (cv : c < v)
    (ux : IncompRel (· ≤ ·) u x) (xc : IncompRel (· ≤ ·) x c)
    (shape : (c < u ∧ v = y) ∨ (¬ u ≤ v ∧ ¬ c ≤ y))
    (minimal : ∀ z, u < z → x < z → ¬ z < y) : Gap P := by
  classical
  let D (z : P) := z ≤ y ∨ z ≤ v
  have bound {z : P} (dz : D z) (uz : u < z) : z ≤ y := by
    rcases dz with h | h
    · exact h
    rcases shape with h' | h'
    · exact h'.2 ▸ h
    · exact (h'.1 (uz.le.trans h)).elim
  have uc : u ≠ c := by
    rcases shape with h | h
    · exact h.1.ne'
    · exact fun e => h.2 (e ▸ uy.le)
  have yc : y ≠ c := fun e => xc.1 (xy.le.trans_eq e)
  have xu : x ≠ u := fun e => ux.2 (le_of_eq e)
  have xnc : x ≠ c := fun e => xc.1 (le_of_eq e)
  let κ (z : P) : ℕ := if z = c then 5 else if z = x then 4 else
    if z = u then 1 else if z = y then 2 else if D z then 3 else 0
  have ku : κ u = 1 := by simp [κ, uc, xu.symm]
  have ky : κ y = 2 := by simp [κ, yc, xy.ne', uy.ne']
  have kx : κ x = 4 := by simp [κ, xnc]
  have kc : κ c = 5 := by simp [κ]
  obtain ⟨w, hw⟩ := word κ
  let i := w.symm u
  let j := w.symm y
  let k := w.symm x
  let l := w.symm c
  have wi : w i = u := w.apply_symm_apply _
  have wj : w j = y := w.apply_symm_apply _
  have wk : w k = x := w.apply_symm_apply _
  have wl : w l = c := w.apply_symm_apply _
  have ord {p q} (h : κ (w p) < κ (w q)) : p < q :=
    lt_of_not_ge fun h' => h'.eq_or_lt.elim (fun e => h.ne (congrArg (κ ∘ w) e.symm))
      (fun h'' => h.not_ge (hw _ _ h'').1)
  have ij : i < j := ord (by rw [wi, wj, ku, ky]; decide)
  have jk : j < k := ord (by rw [wj, wk, ky, kx]; decide)
  have kl : k < l := ord (by rw [wk, wl, kx, kc]; decide)
  have before {q} (hq : q < k) : κ (w q) < 4 := by
    have le := (hw _ _ hq).1
    rw [wk, kx] at le
    have neq : w q ≠ x := fun e => hq.ne (w.injective (e.trans wk.symm))
    have nc : w q ≠ c := fun e => (hq.trans kl).ne (w.injective (e.trans wl.symm))
    simp only [κ, if_neg nc, if_neg neq]
    split_ifs <;> omega
  have after {r} (hr : k < r) : w r = c := by
    have le := (hw _ _ hr).1
    rw [wk, kx] at le
    have neq : w r ≠ x := fun e => hr.ne' (w.injective (e.trans wk.symm))
    by_contra hn
    simp only [κ, if_neg hn, if_neg neq] at le
    split_ifs at le <;> omega
  have asc {p q} (hpq : p < q) (hq : q < k) (h : w p < w q) :
      w p = u ∧ w q ≤ y := by
    have lt := (hw _ _ hpq).2 h
    have b := before hq
    have dq : D (w q) := by
      by_contra hn
      have nu : w q ≠ u := fun e => hn (Or.inl (e.le.trans uy.le))
      have ny : w q ≠ y := fun e => hn (Or.inl e.le)
      have pos := Nat.zero_lt_of_lt lt
      simp only [κ, if_neg nu, if_neg ny, if_neg hn] at b pos
      split_ifs at b pos <;> omega
    have dp : D (w p) := dq.imp (h.le.trans ·) (h.le.trans ·)
    have ny : w p ≠ y := by
      intro e
      rw [e] at h
      exact h.not_ge (bound dq (uy.trans h))
    have pu : w p = u := by
      by_contra hn
      have hp : κ (w p) < 3 := by omega
      simp only [κ, if_neg hn, if_neg ny, if_pos dp] at hp
      split_ifs at hp <;> omega
    exact ⟨pu, bound dq (pu ▸ h)⟩
  have ba : BestA w j k := by
    refine ⟨⟨i,ij,jk,by rw [wi,wj]; exact uy,by rw [wk,wj]; exact xy,
      by rw [wi,wk]; exact ux⟩, ?_⟩
    rintro p q r ⟨hpq,hqr,hp,hr,inc⟩
    have hq : q < k := by
      by_contra! h
      rw [after (h.trans_lt hqr)] at hr
      have eq : w q = x ∨ w q = c := h.eq_or_lt.imp (fun e : k = q => (congrArg w e.symm).trans wk) (fun h => after h)
      exact eq.elim (fun e => xc.2 (hr.le.trans_eq e)) (fun e => hr.ne e.symm)
    obtain ⟨pu,qy⟩ := asc hpq hq hp
    rw [pu] at hp inc
    constructor
    · by_contra! h
      rw [after h] at hr inc
      exact shape.elim (fun a => inc.2 a.1.le) (fun a => a.2 (hr.le.trans qy))
    · rintro rfl
      rw [wk] at hr
      exact le_of_eq (w.injective ((qy.eq_or_lt.resolve_right (minimal _ hp hr)).trans wj.symm))
  have gd : Good w := by
    rintro p q r a b d ha ⟨hab,hbd,ha',hb',_⟩
    apply (ba.2 p q r ha).1.trans
    by_contra! hd
    exact hab.ne (w.injective ((asc (hab.trans hbd) hd ha').1.trans (asc hbd hd hb').1.symm))
  refine ⟨w,j,k,gd,ba,fun bad => ?_⟩
  have si : sw w j k i = u := (sw_other ij.ne (ij.trans jk).ne).trans wi
  have sj : sw w j k j = x := sw_left.trans wk
  have sk : sw w j k k = y := sw_right.trans wj
  have sl : sw w j k l = c := (sw_other (jk.trans kl).ne' kl.ne').trans wl
  have pos : ∃ t, j < t ∧ t < l ∧ sw w j k t = v := by
    rcases shape with h | h
    · exact ⟨k,jk,kl,sk.trans h.2.symm⟩
    let t := w.symm v
    have wt : w t = v := w.apply_symm_apply _
    have vu : v ≠ u := fun e => h.1 e.ge
    have vy : v ≠ y := fun e => h.1 (uy.le.trans_eq e.symm)
    have kv : κ v = 3 := by simp [κ, cv.ne', xv.ne', vu, vy, D]
    have jt : j < t := ord (by rw [wj, wt, ky, kv]; decide)
    have tk : t < k := ord (by rw [wt, wk, kv, kx]; decide)
    exact ⟨t,jt,tk.trans kl,(sw_other jt.ne' tk.ne).trans wt⟩
  obtain ⟨t,jt,tl,st⟩ := pos
  apply kl.not_ge
  apply bad j t l i j k
  · exact ⟨jt,tl,by rw [sj,st]; exact xv,by rw [sl,st]; exact cv,by rw [sj,sl]; exact xc⟩
  · exact ⟨ij,jk,by rw [si,sk]; exact uy,by rw [sj,sk]; exact xy,by rw [si,sj]; exact ux⟩

lemma gap_of_shape (h : ContainsR1 P ∨ ContainsR2 P) : Gap P := by
  have chooseY (u x y : P) (hu : u < y) (hx : x < y) :
      ∃ z, u < z ∧ x < z ∧ z ≤ y ∧ ∀ t, u < t → x < t → ¬ t < z := by
    obtain ⟨z,⟨a,b,d⟩,m⟩ := wellFounded_lt.has_min {z | u < z ∧ x < z ∧ z ≤ y}
      ⟨y,hu,hx,le_rfl⟩
    exact ⟨z,a,b,d,fun t f g e => m t ⟨f,g,e.le.trans d⟩ e⟩
  rcases h with ⟨c,u,x,y,cu,uy,xy,cx,ux⟩ | ⟨u,x,c,y,v,uy,xy,xv,cv,ux,_,xc,uv,cy,_⟩
  · obtain ⟨z,uz,xz,_,m⟩ := chooseY u x y uy xy
    exact makeGap uz xz xz (cu.trans uz) ux ⟨cx.2,cx.1⟩ (.inl ⟨cu,rfl⟩) m
  · obtain ⟨z,uz,xz,zy,m⟩ := chooseY u x y uy xy
    exact makeGap uz xz xv cv ux xc (.inr ⟨uv.1,fun e => cy.1 (e.trans zy)⟩) m

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_hopkins_weiler_strict_avoidance.main := by
  intro P _ _
  classical
  let W := Fin (Fintype.card P) ≃ P
  let G := {w : W // Good w}
  let a : G → Prop := fun w => ∀ i j k, ¬ OccursA w.val i j k
  let b : G → Prop := fun w => ∀ i j k, ¬ OccursB w.val i j k
  have ex (w : {w : G // ¬ b w}) : ∃ j k, BestB w.val.val j k := by
    apply getBest
    simpa [b] using w.property
  choose j k h using ex
  let f : {w : G // ¬ b w} → {w : G // ¬ a w} := fun w =>
    ⟨⟨sw w.val.val (j w) (k w), (swap_best w.val.property (h w)).1⟩,
     fun hn => by
       obtain ⟨i,hi⟩ := (swap_best w.val.property (h w)).2.1
       exact hn i (j w) (k w) hi⟩
  have inj : Function.Injective f := by
    intro u v e
    have eq : sw u.val.val (j u) (k u) = sw v.val.val (j v) (k v) :=
      congrArg (fun x => x.val.val) e
    have hu := (swap_best u.val.property (h u)).2
    have hv := (swap_best v.val.property (h v)).2
    rw [← eq] at hv
    obtain ⟨ej,ek⟩ := uniqueA hu hv
    rw [ej,ek] at eq
    exact Subtype.ext (Subtype.ext (by
      have he := congrArg (fun w => sw w (j v) (k v)) eq
      simpa only [sw_twice] using he))
  have ca : Fintype.card {w : G // a w} ≤ Fintype.card G :=
    Fintype.card_le_of_injective _ Subtype.coe_injective
  have cb : Fintype.card {w : G // b w} ≤ Fintype.card G :=
    Fintype.card_le_of_injective _ Subtype.coe_injective
  have ea : {w : W // ∀ i j k, ¬ OccursA w i j k} ≃ {w : G // a w} :=
    ⟨fun w => ⟨⟨w.val, fun p q r _ _ _ ha _ => (w.property p q r ha).elim⟩,w.property⟩,
     fun w => ⟨w.val.val,w.property⟩, fun _ => rfl, fun _ => rfl⟩
  have eb : {w : W // ∀ i j k, ¬ OccursB w i j k} ≃ {w : G // b w} :=
    ⟨fun w => ⟨⟨w.val, fun _ _ _ p q r _ hb => (w.property p q r hb).elim⟩,w.property⟩,
     fun w => ⟨w.val.val,w.property⟩, fun _ => rfl, fun _ => rfl⟩
  simp only [avA, avB, Nat.card_eq_fintype_card]
  rw [Fintype.card_congr ea, Fintype.card_congr eb]
  suffices strict : Fintype.card {w : G // ¬ b w} < Fintype.card {w : G // ¬ a w} ↔
      ContainsR1 P ∨ ContainsR2 P by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl] at strict
    rw [← strict]
    omega
  constructor
  · intro lt
    by_contra! no
    have surj : Function.Surjective f := by
      intro v
      have exA : ∃ i j k, OccursA v.val.val i j k := by simpa [a] using v.property
      obtain ⟨p,q,ha⟩ := getBestA exA
      obtain ⟨good,hb⟩ := swap_back no.1 no.2 v.val.property ha
      obtain ⟨i,hi⟩ := hb.1
      let u : {w : G // ¬ b w} := ⟨⟨sw v.val.val p q,good⟩,fun hn => hn i p q hi⟩
      obtain ⟨ej,ek⟩ := uniqueB (h u) hb
      refine ⟨u,Subtype.ext (Subtype.ext ?_)⟩
      change sw u.val.val (j u) (k u) = v.val.val
      rw [ej,ek]
      exact sw_twice
    exact lt.not_ge (Fintype.card_le_of_surjective f surj)
  · intro yes
    apply Fintype.card_lt_of_injective_not_surjective f inj
    intro surj
    obtain ⟨w,p,q,good,ha,bad⟩ := gap_of_shape yes
    obtain ⟨i,hi⟩ := ha.1
    let v : {w : G // ¬ a w} := ⟨⟨w,good⟩,fun hn => hn i p q hi⟩
    obtain ⟨u,hu⟩ := surj v
    have eq : sw u.val.val (j u) (k u) = w := congrArg (fun z => z.val.val) hu
    have best := (swap_best u.val.property (h u)).2
    rw [eq] at best
    obtain ⟨ej,ek⟩ := uniqueA best ha
    rw [ej,ek] at eq
    apply bad
    rw [← eq,sw_twice]
    exact u.val.property
