import OMAStatements.S_mo_132705

open OMA.S_mo_132705
open Set

namespace OMA.P_mo_132705

def Rel (k : ℕ) (a b : ℕ∞) : Prop := a = b ∨ (k : ℕ∞) ≤ a ∧ (k : ℕ∞) ≤ b

theorem relSymm {k a b} (h : Rel k a b) : Rel k b a := by unfold Rel at *; tauto

theorem relDown {k l a b} (h : Rel k a b) (hl : l ≤ k) : Rel l a b := by
  rcases h with h|⟨h,j⟩
  · exact Or.inl h
  · exact Or.inr ⟨(ENat.natCast_le_natCast.mpr hl).trans h, (ENat.natCast_le_natCast.mpr hl).trans j⟩

theorem small {k : ℕ} {a b : ℕ∞} (h : Rel k a b) (ha : a < k) : a = b := by
  rcases h with h|h
  · exact h
  · exact (not_le_of_gt ha h.1).elim

theorem splitNum (k : ℕ) (a b c : ℕ∞) (h : Rel (k+k) (a+b) c) :
    (∃ d : ℕ∞, d ≤ c ∧ d ≠ ⊤ ∧ Rel k a d ∧ Rel k b (c-d)) ∨
    (∃ d : ℕ∞, d ≤ c ∧ d ≠ ⊤ ∧ Rel k b d ∧ Rel k a (c-d)) := by
  unfold Rel at *
  by_cases ha : a ≤ k
  · left
    refine ⟨a, ?_, ne_top_of_le_ne_top (ENat.natCast_ne_top _) ha, Or.inl rfl, ?_⟩ <;> enat_to_nat <;> (try simp_all) <;> omega
  · by_cases hb : b ≤ k
    · right
      refine ⟨b, ?_, ne_top_of_le_ne_top (ENat.natCast_ne_top _) hb, Or.inl rfl, ?_⟩ <;> enat_to_nat <;> (try simp_all) <;> omega
    · left
      refine ⟨(k : ℕ∞), ?_, ENat.natCast_ne_top _, Or.inr ⟨le_of_not_ge ha, le_rfl⟩, ?_⟩ <;> enat_to_nat <;> (try simp_all) <;> omega

def cell {α : Type} {n : ℕ} (v : Fin n → α → Bool) (t : Fin n → Bool) : Set α :=
  {x | (fun i => v i x) = t}

def Match {α β : Type} {n : ℕ} (k : ℕ) (v : Fin n → α → Bool) (w : Fin n → β → Bool) : Prop :=
  ∀ t, Rel k (cell v t).encard (cell w t).encard

theorem cut {α β : Type} (k : ℕ) (s : Set α) (t : Set β) (p : Set α)
    (h : Rel (k+k) s.encard t.encard) :
    ∃ u ⊆ t, Rel k (s ∩ p).encard u.encard ∧ Rel k (s \ p).encard (t \ u).encard := by
  rw [← encard_sdiff_add_encard_inter s p] at h
  rw [add_comm (s \ p).encard] at h
  rcases splitNum k _ _ _ h with ⟨d, hd, hf, ha, hb⟩|⟨d, hd, hf, ha, hb⟩
  · obtain ⟨u, hu, he⟩ := exists_subset_encard_eq hd
    refine ⟨u, hu, ?_, ?_⟩
    · simpa [he] using ha
    · simpa [encard_sdiff hu (encard_ne_top_iff.mp (he ▸ hf)), he] using hb
  · obtain ⟨u, hu, he⟩ := exists_subset_encard_eq hd
    have hh : (t \ u).encard = t.encard - d := by rw [encard_sdiff hu (encard_ne_top_iff.mp (he ▸ hf)), he]
    refine ⟨t \ u, sdiff_subset, ?_, ?_⟩
    · simpa [hh] using hb
    · have : t \ (t \ u) = u := by ext x; simp; tauto_set
      simpa [this, he] using ha

theorem cell_ext {α : Type} {n : ℕ} (v : Fin n → α → Bool) (p : α → Bool) (t : Fin n → Bool) (b : Bool) :
    cell (extend p v) (Fin.cons b t) = {x ∈ cell v t | p x = b} := by
  ext x
  simp only [cell, mem_setOf_eq, extend, mem_sep_iff, funext_iff]
  constructor
  · intro h
    exact ⟨fun i => by simpa using h i.succ, by simpa using h 0⟩
  · rintro ⟨h, j⟩ i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [h, j]

theorem liftMatch {α β : Type} {n k : ℕ} {v : Fin n → α → Bool} {w : Fin n → β → Bool}
    (h : Match (k+k) v w) (p : α → Bool) : ∃ q : β → Bool, Match k (extend p v) (extend q w) := by
  classical
  choose u hu ha hb using fun t => cut k (cell v t) (cell w t) {x | p x = true} (h t)
  let q : β → Bool := fun y => decide (y ∈ u (fun i => w i y))
  refine ⟨q, fun r => ?_⟩
  rw [← Fin.cons_self_tail r, cell_ext, cell_ext]
  cases h0 : r 0
  · have e1 : {x ∈ cell v (Fin.tail r) | p x = false} = cell v (Fin.tail r) \ {x | p x = true} := by ext x; simp
    have e2 : {x ∈ cell w (Fin.tail r) | q x = false} = cell w (Fin.tail r) \ u (Fin.tail r) := by
      ext x; simp only [mem_sep_iff, mem_sdiff, q, decide_eq_false_iff_not, cell, mem_setOf_eq]; grind
    rw [e1,e2]; exact hb _
  · have e1 : {x ∈ cell v (Fin.tail r) | p x = true} = cell v (Fin.tail r) ∩ {x | p x = true} := rfl
    have e2 : {x ∈ cell w (Fin.tail r) | q x = true} = u (Fin.tail r) := by
      ext x; simp only [mem_sep_iff, q, decide_eq_true_eq, cell, mem_setOf_eq]
      constructor
      · rintro ⟨h1,h2⟩; simpa [h1] using h2
      · intro h1; have h2 := hu (Fin.tail r) h1; exact ⟨h2, by change (fun i => w i x) = Fin.tail r at h2; rw [h2]; exact h1⟩
    rw [e1,e2]; exact ha _

theorem cellNonempty {α β : Type} {n k : ℕ} {v : Fin n → α → Bool} {w : Fin n → β → Bool}
    (h : Match k v w) (hk : 0 < k) (t : Fin n → Bool) :
    (cell v t).Nonempty ↔ (cell w t).Nonempty := by
  rw [← encard_pos, ← encard_pos]
  rcases h t with h|⟨a,b⟩
  · rw [h]
  · exact iff_of_true ((ENat.natCast_lt_natCast.mpr hk).trans_le a) ((ENat.natCast_lt_natCast.mpr hk).trans_le b)

theorem singleTransfer {α β : Type} {n k : ℕ} {v : Fin n → α → Bool} {w : Fin n → β → Bool}
    {p : α → Bool} {q : β → Bool} (h : Match k (extend p v) (extend q w)) (hk : 2 ≤ k)
    (hp : Single p) : Single q := by
  obtain ⟨x,hx,hs⟩ := hp
  let t := fun i => extend p v i x
  have e : cell (extend p v) t = {x} := by
    ext y; constructor
    · intro hy; exact hs y (by have h0 := congrFun hy 0; simpa [t, extend, hx] using h0)
    · intro hy; simpa [cell, t, mem_singleton_iff.mp hy]
  have h1 := h t
  rw [e, encard_singleton] at h1
  have h2 : (cell (extend q w) t).encard = 1 := (small h1 (ENat.natCast_lt_natCast.mpr (by omega))).symm
  obtain ⟨y,hy⟩ := encard_eq_one.mp h2
  have hy0 : y ∈ cell (extend q w) t := by simp [hy]
  refine ⟨y, ?_, fun z hz => ?_⟩
  · simpa [t, extend, hx] using congrFun hy0 0
  · let r := fun i => extend q w i z
    have hz0 : z ∈ cell (extend q w) r := rfl
    obtain ⟨a,ha⟩ := (cellNonempty h (by omega) r).mpr ⟨z,hz0⟩
    have hax : a = x := hs a (by simpa [r, extend, hz] using congrFun ha 0)
    have : r = t := by simpa [hax, t] using ha.symm
    have hz1 : z ∈ cell (extend q w) t := this ▸ hz0
    simpa [hy] using hz1

theorem boundGe {n : ℕ} (f : Formula n) : 2 ≤ f.bound := by
  induction f <;> simp_all [Formula.bound] <;> omega

theorem matchHolds {n : ℕ} (f : Formula n) {α β : Type} (v : Fin n → α → Bool) (w : Fin n → β → Bool)
    (h : Match f.bound v w) : f.Holds v ↔ f.Holds w := by
  induction f generalizing α β with
  | incl i j =>
    simp only [Formula.Holds]
    constructor <;> intro h0 x hx
    · obtain ⟨y,hy⟩ := (cellNonempty h (by simp [Formula.bound]) (fun i => w i x)).mpr ⟨x,rfl⟩
      rw [← congrFun hy j]; exact h0 y (by rw [congrFun hy i]; exact hx)
    · obtain ⟨y,hy⟩ := (cellNonempty h (by simp [Formula.bound]) (fun i => v i x)).mp ⟨x,rfl⟩
      rw [← congrFun hy j]; exact h0 y (by rw [congrFun hy i]; exact hx)
  | neg f ih => exact not_congr (ih v w h)
  | conj f g ih jh =>
    exact and_congr (ih v w fun t => relDown (h t) (le_max_left _ _)) (jh v w fun t => relDown (h t) (le_max_right _ _))
  | exSet f ih =>
    constructor <;> rintro ⟨p,hp⟩
    · obtain ⟨q,hq⟩ := liftMatch h p; exact ⟨q,(ih _ _ hq).mp hp⟩
    · obtain ⟨q,hq⟩ := liftMatch (fun t => relSymm (h t)) p; exact ⟨q,(ih _ _ hq).mp hp⟩
  | exElem f ih =>
    constructor <;> rintro ⟨p,hs,hp⟩
    · obtain ⟨q,hq⟩ := liftMatch h p; exact ⟨q,singleTransfer hq (boundGe f) hs,(ih _ _ hq).mp hp⟩
    · obtain ⟨q,hq⟩ := liftMatch (fun t => relSymm (h t)) p; exact ⟨q,singleTransfer hq (boundGe f) hs,(ih _ _ hq).mp hp⟩

theorem evalHolds {m n : ℕ} (f : Formula n) (v : Fin n → Fin m → Bool) : f.eval v = true ↔ f.Holds v := by
  induction f with
  | incl => simp [Formula.eval, Formula.Holds]
  | neg f ih => simp [Formula.eval, Formula.Holds, ← ih]
  | conj f g ih jh => simp [Formula.eval, Formula.Holds, ih, jh]
  | exElem f ih => simp [Formula.eval, Formula.Holds, Single, ih]
  | exSet f ih => simp [Formula.eval, Formula.Holds, ih]

theorem formulaSat (f : Formula 0) : f.satCheck = true ↔ ∃ (α : Type) (_ : Nonempty α), f.Holds (emptyValuation (α := α)) := by
  classical
  simp only [Formula.satCheck, List.any_eq_true, List.mem_range, evalHolds]
  constructor
  · rintro ⟨k,hk,h⟩; exact ⟨Fin (k+1), inferInstance,h⟩
  · rintro ⟨α,hn,h⟩
    let c := ENat.card α
    have hc : 0 < c := by dsimp [c]; rw [← encard_univ, encard_pos]; exact ⟨Classical.choice hn,mem_univ _⟩
    let m := (min c (f.bound : ℕ∞)).toNat
    have hm : (m : ℕ∞) = min c (f.bound : ℕ∞) := ENat.coe_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (min_le_right _ _))
    have hm0 : 0 < m := by
      have hh : (0 : ℕ∞) < m := by
        rw [hm]; exact lt_min hc (ENat.natCast_lt_natCast.mpr (by have := boundGe f; omega))
      exact ENat.natCast_lt_natCast.mp hh
    have hm1 : m ≤ f.bound := ENat.natCast_le_natCast.mp (hm ▸ min_le_right c (f.bound : ℕ∞))
    refine ⟨m-1, by omega, ?_⟩
    have he : m-1+1 = m := by omega
    apply (matchHolds f (α := α) (β := Fin (m-1+1)) _ _ ?_).mp h
    intro t
    have e {γ : Type} : cell (emptyValuation (α := γ)) t = univ := by ext x; simp [cell, funext_iff, Fin.elim0]
    rw [e,e,encard_univ,encard_univ, he]
    rw [show ENat.card (Fin m) = (m : ℕ∞) by simp [ENat.card_eq_coe_fintype_card], hm]
    change Rel f.bound c _
    unfold Rel
    rcases le_total c (f.bound : ℕ∞) with hc|hc
    · exact Or.inl (min_eq_left hc).symm
    · exact Or.inr ⟨hc, by rw [min_eq_right hc]⟩

theorem encodeHolds {α : Type} {m n : ℕ} (f : Monadic m n) {k : ℕ}
    (a : Fin m → Fin k) (b : Fin n → Fin k) (v : Fin k → α → Bool)
    (x : Fin m → α) (p : Fin n → α → Bool)
    (ha : ∀ i y, v (a i) y = true ↔ y = x i)
    (hb : ∀ i, v (b i) = p i) : (f.encode a b).Holds v ↔ f.Holds x p := by
  classical
  induction f generalizing k with
  | equal i j =>
    simp only [Monadic.encode, Formula.Holds, Monadic.Holds, ha]
    constructor
    · rintro ⟨h,_⟩; exact h _ rfl
    · intro h; subst_vars; grind
  | pred i j =>
    simp only [Monadic.encode, Formula.Holds, Monadic.Holds, hb, ha]
    exact ⟨fun h => h _ rfl, fun h y hy => hy.symm ▸ h⟩
  | neg f ih => exact not_congr (ih _ _ _ _ _ ha hb)
  | conj f g ih jh => exact and_congr (ih _ _ _ _ _ ha hb) (jh _ _ _ _ _ ha hb)
  | exElem f ih =>
    simp only [Monadic.encode, Formula.Holds, Monadic.Holds]
    constructor
    · rintro ⟨q,⟨y,hy,hs⟩,h⟩
      refine ⟨y,(ih _ _ _ (Fin.cons y x) p ?_ ?_).mp h⟩
      · intro i z; refine Fin.cases ?_ (fun i => ?_) i
        · simpa [extend] using (show q z = true ↔ z = y from ⟨hs z, fun h => h.symm ▸ hy⟩)
        · simpa [extend] using ha i z
      · intro i; simpa [extend] using hb i
    · rintro ⟨y,h⟩
      let q : α → Bool := fun z => decide (z = y)
      refine ⟨q,⟨y,by simp [q],by simp [q]⟩,(ih _ _ _ (Fin.cons y x) p ?_ ?_).mpr h⟩
      · intro i z; refine Fin.cases ?_ (fun i => ?_) i <;> simp [extend, q, ha]
      · intro i; simpa [extend] using hb i
  | exPred f ih =>
    simp only [Monadic.encode, Formula.Holds, Monadic.Holds]
    apply exists_congr
    intro q
    apply ih
    · intro i z; simpa [extend] using ha i z
    · intro i; refine Fin.cases ?_ (fun i => ?_) i <;> simp [extend, hb]

theorem closeElemH {α : Type} {n : ℕ} (m : ℕ) (f : Monadic m n) (p : Fin n → α → Bool) :
    (Monadic.closeElem m f).Holds Fin.elim0 p ↔ ∃ x, f.Holds x p := by
  induction m with
  | zero => exact ⟨fun h => ⟨_,h⟩, fun ⟨x,h⟩ => by have : x = Fin.elim0 := Subsingleton.elim _ _; rwa [← this]⟩
  | succ m ih =>
    rw [Monadic.closeElem, ih]; simp only [Monadic.Holds]
    exact ⟨fun ⟨x,y,h⟩ => ⟨Fin.cons y x,h⟩, fun ⟨x,h⟩ => ⟨Fin.tail x,x 0,by simpa using h⟩⟩

theorem closePredH {α : Type} {m : ℕ} (n : ℕ) (f : Monadic m n) (x : Fin m → α) :
    (Monadic.closePred n f).Holds x Fin.elim0 ↔ ∃ p, f.Holds x p := by
  induction n with
  | zero => exact ⟨fun h => ⟨_,h⟩, fun ⟨p,h⟩ => by have : p = Fin.elim0 := Subsingleton.elim _ _; rwa [← this]⟩
  | succ n ih =>
    rw [Monadic.closePred, ih]; simp only [Monadic.Holds]
    exact ⟨fun ⟨p,q,h⟩ => ⟨extend q p,h⟩, fun ⟨p,h⟩ => ⟨Fin.tail p,p 0,by simpa [extend] using h⟩⟩

end OMA.P_mo_132705
open OMA.P_mo_132705

theorem OMA.solution : type_of% @OMA.S_mo_132705.main := by
  intro m n f
  unfold Monadic.satCheck
  rw [formulaSat]
  constructor
  · rintro ⟨α,hn,h⟩
    have hh := (encodeHolds _ Fin.elim0 Fin.elim0 emptyValuation Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)).mp h
    obtain ⟨p,hp⟩ := (closePredH n _ _).mp hh
    obtain ⟨x,hx⟩ := (closeElemH m f p).mp hp
    exact ⟨α,hn,x,p,hx⟩
  · rintro ⟨α,hn,x,p,h⟩
    refine ⟨α,hn,?_⟩
    apply (encodeHolds _ Fin.elim0 Fin.elim0 emptyValuation Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)).mpr
    exact (closePredH n _ _).mpr ⟨p,(closeElemH m f p).mpr ⟨x,h⟩⟩
