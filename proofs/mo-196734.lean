import OMAStatements.S_mo_196734
import Mathlib

-- Credit: @Blueteeth0711


namespace MO196734
open Finset

section gen
variable {α : Type*} [LinearOrder α]

def Valid (p : α → α) : Prop :=
  (∀ i, p i ≤ i) ∧ (∀ i j, p i = i → i ≤ j) ∧
  (∀ a b c, a ≠ b → b ≠ c → a ≠ c → p a < a → p b < b → p c < c → p a = p b → p b = p c → False)

lemma valid_iso_of {β : Type*} [LinearOrder β] (e : α ≃o β) (p : α → α) (hp : Valid p) :
    Valid (e ∘ p ∘ e.symm) := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨fun i => ?_, fun i j h => ?_, fun a b c hab hbc hac ha hb hc e1 e2 => ?_⟩
  · exact (e.le_symm_apply).1 (h1 (e.symm i))
  · simp only [Function.comp] at h
    have : p (e.symm i) = e.symm i := by have := congrArg e.symm h; simpa using this
    exact (e.symm.le_iff_le).1 (h2 _ (e.symm j) this)
  · simp only [Function.comp] at ha hb hc e1 e2
    refine h3 (e.symm a) (e.symm b) (e.symm c) (by simpa using hab) (by simpa using hbc)
      (by simpa using hac) ((e.lt_symm_apply).2 ha) ((e.lt_symm_apply).2 hb)
      ((e.lt_symm_apply).2 hc) (e.injective e1) (e.injective e2)

lemma valid_iso {β : Type*} [LinearOrder β] (e : α ≃o β) (p : α → α) :
    Valid p ↔ Valid (e ∘ p ∘ e.symm) := by
  refine ⟨valid_iso_of e p, fun h => ?_⟩
  have := valid_iso_of e.symm _ h
  convert this using 1
  funext x; simp

lemma card_iso {β : Type*} [LinearOrder β] (e : α ≃o β) :
    Nat.card {p : α → α // Valid p} = Nat.card {q : β → β // Valid q} :=
  Nat.card_congr (Equiv.subtypeEquiv (e.toEquiv.arrowCongr e.toEquiv) (fun p => by
    rw [valid_iso e p]; rfl))

end gen

lemma count_eq (n : ℕ) : OMA.S_mo_196734.count n = Nat.card {p : Fin n → Fin n // Valid p} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, OMA.S_mo_196734.count]
  congr 1
  apply Finset.filter_congr
  intro p _
  constructor
  · rintro ⟨h0, hlt, hch⟩
    have hle : ∀ i, p i ≤ i := by
      intro i
      rcases Nat.eq_zero_or_pos i.val with h | h
      · exact (h0 i h).le
      · exact (hlt i h).le
    refine ⟨hle, fun i j h => ?_, fun a b c hab hbc hac ha hb hc e1 e2 => ?_⟩
    · rcases Nat.eq_zero_or_pos i.val with h' | h'
      · rw [Fin.le_def, h']; exact Nat.zero_le _
      · exact absurd h (hlt i h').ne
    · have hpos : ∀ x : Fin n, p x < x → 0 < (x : ℕ) := fun x hx => by
        have := Fin.lt_def.1 hx; omega
      have := hch (p a)
      rw [OMA.S_mo_196734.numChildren] at this
      have h2 : 2 < (Finset.univ.filter (fun i : Fin n => 0 < (i : ℕ) ∧ p i = p a)).card := by
        rw [Finset.two_lt_card]
        exact ⟨a, by simp [hpos a ha], b, by simp [hpos b hb, e1], c, by simp [hpos c hc, e1, e2],
          hab, hac, hbc⟩
      omega
  · rintro ⟨hle, hmin, h3⟩
    have hlt : ∀ i : Fin n, 0 < (i : ℕ) → p i < i := by
      intro i hi
      rcases (hle i).lt_or_eq with h | h
      · exact h
      · have := hmin i ⟨0, by omega⟩ h
        rw [Fin.le_def] at this; simp at this; omega
    refine ⟨fun i hi => ?_, hlt, fun v => ?_⟩
    · have := hle i
      rw [Fin.le_def, hi] at this
      exact Fin.ext (by omega)
    · rw [OMA.S_mo_196734.numChildren]
      by_contra hc
      rw [not_le] at hc
      obtain ⟨a, ha, b, hb, c, hc', hab, hac, hbc⟩ := Finset.two_lt_card.1 hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc'
      exact h3 a b c hab hbc hac (hlt a ha.1) (hlt b hb.1) (hlt c hc'.1) (ha.2.trans hb.2.symm)
        (hb.2.trans hc'.2.symm)


section top
variable {m : ℕ}

def top (p : Fin m → Fin m) (i : Fin m) : Fin m :=
  if h : p i < i ∧ (p i).val ≠ 0 then top p (p i) else i
termination_by i.val
decreasing_by exact h.1

lemma top_eq (p : Fin m → Fin m) (i : Fin m) :
    top p i = if p i < i ∧ (p i).val ≠ 0 then top p (p i) else i := by
  rw [top]; simp only [dite_eq_ite]

lemma valid_lt {p : Fin m → Fin m} (hv : Valid p) {i : Fin m} (hi : i.val ≠ 0) : p i < i := by
  rcases (hv.1 i).lt_or_eq with h | h
  · exact h
  · have := hv.2.1 i ⟨0, by omega⟩ h
    rw [Fin.le_def] at this; simp at this; omega

lemma top_spec {p : Fin m → Fin m} (hv : Valid p) :
    ∀ k, ∀ i : Fin m, i.val = k → i.val ≠ 0 →
      (top p i).val ≠ 0 ∧ (p (top p i)).val = 0 ∧ top p i ≤ i := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hk hi
    rw [top_eq]
    split_ifs with h
    · have hlt := Fin.lt_def.1 h.1
      obtain ⟨a, b, c⟩ := ih _ (hk ▸ hlt) (p i) rfl h.2
      exact ⟨a, b, c.trans h.1.le⟩
    · have := valid_lt hv hi
      exact ⟨hi, by by_contra h'; exact h ⟨this, h'⟩, le_rfl⟩

lemma top_ne_zero {p : Fin m → Fin m} (hv : Valid p) {i : Fin m} (hi : i.val ≠ 0) :
    (top p i).val ≠ 0 := (top_spec hv _ i rfl hi).1

lemma top_par_zero {p : Fin m → Fin m} (hv : Valid p) {i : Fin m} (hi : i.val ≠ 0) :
    (p (top p i)).val = 0 := (top_spec hv _ i rfl hi).2.1

lemma top_le {p : Fin m → Fin m} (hv : Valid p) {i : Fin m} (hi : i.val ≠ 0) :
    top p i ≤ i := (top_spec hv _ i rfl hi).2.2

lemma top_of_par_zero (p : Fin m → Fin m) {i : Fin m} (h : (p i).val = 0) : top p i = i := by
  rw [top_eq, if_neg]; rintro ⟨_, h'⟩; exact h' h

lemma top_par {p : Fin m → Fin m} (hv : Valid p) {i : Fin m} (hi : i.val ≠ 0)
    (hpi : (p i).val ≠ 0) : top p (p i) = top p i := by
  conv_rhs => rw [top_eq]
  rw [if_pos ⟨valid_lt hv hi, hpi⟩]

end top


section decomp
variable (N : ℕ)

def one : Fin (N+2) := ⟨1, by omega⟩
def zero : Fin (N+2) := ⟨0, by omega⟩

variable {N}

def Aset (p : Fin (N+2) → Fin (N+2)) : Finset (Fin (N+2)) :=
  univ.filter (fun i => i.val ≠ 0 ∧ top p i = one N)

def Bset (A : Finset (Fin (N+2))) : Finset (Fin (N+2)) :=
  univ.filter (fun i => i.val ≠ 0 ∧ i ∉ A)

def Good (A : Finset (Fin (N+2))) : Prop := (∀ x ∈ A, x.val ≠ 0) ∧ one N ∈ A

lemma zero_le' (i : Fin (N+2)) : zero N ≤ i := by rw [Fin.le_def]; simp [zero]

lemma eq_zero_of_val {i : Fin (N+2)} (h : i.val = 0) : i = zero N := Fin.ext h

lemma val_par_one {p : Fin (N+2) → Fin (N+2)} (hv : Valid p) : (p (one N)).val = 0 := by
  have := Fin.lt_def.1 (valid_lt hv (i := one N) (by simp [one]))
  have h1 : (one N).val = 1 := rfl
  omega

lemma one_mem_Aset {p : Fin (N+2) → Fin (N+2)} (hv : Valid p) : one N ∈ Aset p := by
  simp only [Aset, mem_filter, mem_univ, true_and]
  exact ⟨by simp [one], top_of_par_zero p (val_par_one hv)⟩

lemma good_Aset {p : Fin (N+2) → Fin (N+2)} (hv : Valid p) : Good (Aset p) :=
  ⟨fun x hx => (mem_filter.1 hx).2.1, one_mem_Aset hv⟩

lemma mem_B {A : Finset (Fin (N+2))} {i : Fin (N+2)} : i ∈ Bset A ↔ i.val ≠ 0 ∧ i ∉ A := by
  simp [Bset]

variable (A : Finset (Fin (N+2)))

def toQ (p : Fin (N+2) → Fin (N+2)) (x : {x // x ∈ A}) : {x // x ∈ A} :=
  if h : p x.1 ∈ A then ⟨p x.1, h⟩ else x

def toR (p : Fin (N+2) → Fin (N+2)) (x : {x // x ∈ Bset A}) : {x // x ∈ Bset A} :=
  if h : p x.1 ∈ Bset A then ⟨p x.1, h⟩ else x

def ofQR (q : {x // x ∈ A} → {x // x ∈ A}) (r : {x // x ∈ Bset A} → {x // x ∈ Bset A})
    (i : Fin (N+2)) : Fin (N+2) :=
  if h : i ∈ A then (if q ⟨i, h⟩ = ⟨i, h⟩ then zero N else (q ⟨i, h⟩).1)
  else if h' : i ∈ Bset A then (if r ⟨i, h'⟩ = ⟨i, h'⟩ then zero N else (r ⟨i, h'⟩).1)
  else zero N

variable {A}

/-! Facts about a valid `p` with `Aset p = A`. -/
section fwd
variable {p : Fin (N+2) → Fin (N+2)} (hv : Valid p) (hA : Aset p = A)
include hv hA

lemma memA_iff {x : Fin (N+2)} : x ∈ A ↔ x.val ≠ 0 ∧ top p x = one N := by
  rw [← hA]; simp [Aset]

lemma F1 {x : Fin (N+2)} (hx : x ∈ A) : p x ∈ A ↔ (p x).val ≠ 0 := by
  have hx' := (memA_iff hv hA).1 hx
  constructor
  · intro h; exact ((memA_iff hv hA).1 h).1
  · intro h; exact (memA_iff hv hA).2 ⟨h, (top_par hv hx'.1 h).trans hx'.2⟩

lemma F2 {x : Fin (N+2)} (hx : x ∈ Bset A) : p x ∈ Bset A ↔ (p x).val ≠ 0 := by
  rw [mem_B] at hx
  constructor
  · intro h; exact (mem_B.1 h).1
  · intro h
    refine mem_B.2 ⟨h, fun hm => hx.2 ?_⟩
    have := ((memA_iff hv hA).1 hm).2
    rw [top_par hv hx.1 h] at this
    exact (memA_iff hv hA).2 ⟨hx.1, this⟩

lemma validQ : Valid (toQ A p) := by
  refine ⟨fun x => ?_, fun x y h => ?_, fun a b c hab hbc hac ha hb hc e1 e2 => ?_⟩
  · unfold toQ; split_ifs
    · exact hv.1 x.1
    · exact le_rfl
  · unfold toQ at h
    split_ifs at h with h1
    · exact absurd (congrArg Subtype.val h) (valid_lt hv ((memA_iff hv hA).1 x.2).1).ne
    · have h0 : (p x.1).val = 0 := by
        by_contra h'; exact h1 ((F1 hv hA x.2).2 h')
      have hx := ((memA_iff hv hA).1 x.2).2
      rw [top_of_par_zero p h0] at hx
      show x.1 ≤ y.1
      rw [hx, Fin.le_def]
      have := ((memA_iff hv hA).1 y.2).1
      simp [one]; omega
  · have key : ∀ z : {x // x ∈ A}, toQ A p z < z → (toQ A p z).1 = p z.1 ∧ p z.1 < z.1 := by
      intro z hz
      unfold toQ at hz ⊢
      split_ifs at hz ⊢ with h1
      · exact ⟨rfl, hz⟩
      · exact absurd hz (lt_irrefl _)
    obtain ⟨ka, la⟩ := key a ha
    obtain ⟨kb, lb⟩ := key b hb
    obtain ⟨kc, lc⟩ := key c hc
    refine hv.2.2 a.1 b.1 c.1 (fun h => hab (Subtype.ext h)) (fun h => hbc (Subtype.ext h))
      (fun h => hac (Subtype.ext h)) la lb lc ?_ ?_
    · rw [← ka, ← kb, e1]
    · rw [← kb, ← kc, e2]

lemma validR : Valid (toR A p) := by
  refine ⟨fun x => ?_, fun x y h => ?_, fun a b c hab hbc hac ha hb hc e1 e2 => ?_⟩
  · unfold toR; split_ifs
    · exact hv.1 x.1
    · exact le_rfl
  · unfold toR at h
    have hxB := mem_B.1 x.2
    split_ifs at h with h1
    · exact absurd (congrArg Subtype.val h) (valid_lt hv hxB.1).ne
    · have h0 : (p x.1).val = 0 := by
        by_contra h'; exact h1 ((F2 hv hA x.2).2 h')
      have hyB := mem_B.1 y.2
      set t := top p y.1 with ht
      have t0 := top_ne_zero hv hyB.1
      have tp := top_par_zero hv hyB.1
      have tle := top_le hv hyB.1
      have tne : t ≠ one N := fun h => hyB.2 ((memA_iff hv hA).2 ⟨hyB.1, h⟩)
      have xne : x.1 ≠ one N := fun h => hxB.2 (by rw [h, ← hA]; exact one_mem_Aset hv)
      have hxt : x.1 = t := by
        by_contra hxt
        refine hv.2.2 x.1 t (one N) hxt tne xne (valid_lt hv hxB.1) (valid_lt hv t0)
          (valid_lt hv (by simp [one])) (Fin.ext (by rw [h0, tp])) (Fin.ext ?_)
        rw [tp, val_par_one hv]
      show x.1 ≤ y.1
      rw [hxt]; exact tle
  · have key : ∀ z : {x // x ∈ Bset A}, toR A p z < z → (toR A p z).1 = p z.1 ∧ p z.1 < z.1 := by
      intro z hz
      unfold toR at hz ⊢
      split_ifs at hz ⊢ with h1
      · exact ⟨rfl, hz⟩
      · exact absurd hz (lt_irrefl _)
    obtain ⟨ka, la⟩ := key a ha
    obtain ⟨kb, lb⟩ := key b hb
    obtain ⟨kc, lc⟩ := key c hc
    refine hv.2.2 a.1 b.1 c.1 (fun h => hab (Subtype.ext h)) (fun h => hbc (Subtype.ext h))
      (fun h => hac (Subtype.ext h)) la lb lc ?_ ?_
    · rw [← ka, ← kb, e1]
    · rw [← kb, ← kc, e2]

lemma R1 : ofQR A (toQ A p) (toR A p) = p := by
  funext i
  unfold ofQR
  by_cases hi : i ∈ A
  · rw [dif_pos hi]
    unfold toQ
    by_cases h1 : p i ∈ A
    · rw [dif_pos h1, if_neg]
      intro h; exact (valid_lt hv ((memA_iff hv hA).1 hi).1).ne (congrArg Subtype.val h)
    · rw [dif_neg h1, if_pos rfl]
      have : (p i).val = 0 := by by_contra h'; exact h1 ((F1 hv hA hi).2 h')
      exact (eq_zero_of_val this).symm
  · rw [dif_neg hi]
    by_cases hb : i ∈ Bset A
    · rw [dif_pos hb]
      unfold toR
      by_cases h1 : p i ∈ Bset A
      · rw [dif_pos h1, if_neg]
        intro h; exact (valid_lt hv (mem_B.1 hb).1).ne (congrArg Subtype.val h)
      · rw [dif_neg h1, if_pos rfl]
        have : (p i).val = 0 := by by_contra h'; exact h1 ((F2 hv hA hb).2 h')
        exact (eq_zero_of_val this).symm
    · rw [dif_neg hb]
      have hi0 : i.val = 0 := by
        by_contra h; exact hb (mem_B.2 ⟨h, hi⟩)
      have := hv.1 i
      rw [Fin.le_def, hi0] at this
      exact (eq_zero_of_val (by omega)).symm

end fwd

section bwd
variable (hG : Good A) {q : {x // x ∈ A} → {x // x ∈ A}} {r : {x // x ∈ Bset A} → {x // x ∈ Bset A}}
  (hq : Valid q) (hr : Valid r)
include hG

omit hG in
lemma ofQR_A {i : Fin (N+2)} (h : i ∈ A) :
    ofQR A q r i = if q ⟨i, h⟩ = ⟨i, h⟩ then zero N else (q ⟨i, h⟩).1 := by
  unfold ofQR; rw [dif_pos h]

omit hG in
lemma ofQR_B {i : Fin (N+2)} (h : i ∈ Bset A) :
    ofQR A q r i = if r ⟨i, h⟩ = ⟨i, h⟩ then zero N else (r ⟨i, h⟩).1 := by
  unfold ofQR; rw [dif_neg (mem_B.1 h).2, dif_pos h]

omit hG in
lemma ofQR_O {i : Fin (N+2)} (h : i ∉ A) (h' : i ∉ Bset A) : ofQR A q r i = zero N := by
  unfold ofQR; rw [dif_neg h, dif_neg h']

lemma zero_notin_A : zero N ∉ A := fun h => hG.1 _ h rfl

omit hG in
lemma zero_notin_B : zero N ∉ Bset A := fun h => (mem_B.1 h).1 rfl

omit hG in
lemma val0_of_notin {i : Fin (N+2)} (h : i ∉ A) (h' : i ∉ Bset A) : i.val = 0 := by
  by_contra h0; exact h' (mem_B.2 ⟨h0, h⟩)

include hq in
lemma qroot {x : {x // x ∈ A}} (h : q x = x) : x.1 = one N := by
  have h1 : x ≤ ⟨one N, hG.2⟩ := hq.2.1 x _ h
  have h2 : (one N) ≤ x.1 := by
    rw [Fin.le_def]; have := hG.1 _ x.2; simp [one]; omega
  exact le_antisymm h1 h2

omit hG in
include hr in
lemma rroot {x y : {x // x ∈ Bset A}} (hx : r x = x) (hy : r y = y) : x = y :=
  le_antisymm (hr.2.1 x y hx) (hr.2.1 y x hy)

include hq hr in
lemma validP : Valid (ofQR A q r) := by
  refine ⟨fun i => ?_, fun i j h => ?_, fun a b c hab hbc hac ha hb hc e1 e2 => ?_⟩
  · by_cases hi : i ∈ A
    · rw [ofQR_A hi]; split_ifs
      · exact zero_le' i
      · exact hq.1 ⟨i, hi⟩
    · by_cases hb : i ∈ Bset A
      · rw [ofQR_B hb]; split_ifs
        · exact zero_le' i
        · exact hr.1 ⟨i, hb⟩
      · rw [ofQR_O hi hb]; exact zero_le' i
  · by_cases hi : i ∈ A
    · rw [ofQR_A hi] at h; split_ifs at h with h1
      · exact absurd h.symm (fun e => zero_notin_A hG (e ▸ hi))
      · exact absurd (Subtype.ext h) h1
    · by_cases hb : i ∈ Bset A
      · rw [ofQR_B hb] at h; split_ifs at h with h1
        · exact absurd h.symm (fun e => zero_notin_B (e ▸ hb))
        · exact absurd (Subtype.ext h) h1
      · rw [Fin.le_def, val0_of_notin hi hb]; exact Nat.zero_le _
  · -- classify a vertex with p z < z
    set p := ofQR A q r with hp
    -- each such vertex lies in A or B
    have inAB : ∀ z, p z < z → z ∈ A ∨ z ∈ Bset A := by
      intro z hz
      by_contra h; push Not at h
      rw [hp, ofQR_O h.1 h.2] at hz
      have hz0 := val0_of_notin h.1 h.2
      rw [Fin.lt_def, hz0] at hz
      exact absurd hz (by simp [zero])
    by_cases hv0 : p a = zero N
    · -- all three are roots of their parts
      have rt : ∀ z, p z < z → p z = zero N → z = one N ∨ ∃ hz : z ∈ Bset A, r ⟨z, hz⟩ = ⟨z, hz⟩ := by
        intro z hz hz0
        rcases inAB z hz with h | h
        · left
          rw [hp, ofQR_A h] at hz0
          split_ifs at hz0 with h1
          · exact qroot hG hq h1
          · exact absurd (hz0 ▸ (q ⟨z, h⟩).2) (zero_notin_A hG)
        · right
          refine ⟨h, ?_⟩
          rw [hp, ofQR_B h] at hz0
          split_ifs at hz0 with h1
          · exact h1
          · exact absurd (hz0 ▸ (r ⟨z, h⟩).2) zero_notin_B
      have hb0 : p b = zero N := e1 ▸ hv0
      have hc0 : p c = zero N := e2 ▸ hb0
      rcases rt a ha hv0 with h1 | ⟨h1, k1⟩ <;> rcases rt b hb hb0 with h2 | ⟨h2, k2⟩ <;>
        rcases rt c hc hc0 with h3 | ⟨h3, k3⟩
      · exact hab (h1.trans h2.symm)
      · exact hab (h1.trans h2.symm)
      · exact hac (h1.trans h3.symm)
      · exact hbc (congrArg Subtype.val (rroot hr k2 k3))
      · exact hbc (h2.trans h3.symm)
      · exact hac (congrArg Subtype.val (rroot hr k1 k3))
      · exact hab (congrArg Subtype.val (rroot hr k1 k2))
      · exact hab (congrArg Subtype.val (rroot hr k1 k2))
    · -- inner vertices: all in the same part as `p a`
      have innerA : ∀ z, (hz : z ∈ A) → p z ≠ zero N →
          q ⟨z, hz⟩ ≠ ⟨z, hz⟩ ∧ p z = (q ⟨z, hz⟩).1 := by
        intro z hz h0
        rw [hp, ofQR_A hz] at h0 ⊢
        split_ifs at h0 ⊢ with h1
        · exact absurd rfl h0
        · exact ⟨h1, rfl⟩
      have innerB : ∀ z, (hz : z ∈ Bset A) → p z ≠ zero N →
          r ⟨z, hz⟩ ≠ ⟨z, hz⟩ ∧ p z = (r ⟨z, hz⟩).1 := by
        intro z hz h0
        rw [hp, ofQR_B hz] at h0 ⊢
        split_ifs at h0 ⊢ with h1
        · exact absurd rfl h0
        · exact ⟨h1, rfl⟩
      have hb0 : p b ≠ zero N := e1 ▸ hv0
      have hc0 : p c ≠ zero N := e2 ▸ hb0
      have disj : ∀ z, z ∈ A → z ∈ Bset A → False := fun z h1 h2 => (mem_B.1 h2).2 h1
      rcases inAB a ha with h1 | h1
      · obtain ⟨n1, k1⟩ := innerA a h1 hv0
        have vA : p a ∈ A := k1 ▸ (q _).2
        have hbA : b ∈ A := by
          rcases inAB b hb with h | h
          · exact h
          · exact absurd ((innerB b h hb0).2 ▸ (r _).2) (fun hh => disj _ (e1 ▸ vA) hh)
        have hcA : c ∈ A := by
          rcases inAB c hc with h | h
          · exact h
          · exact absurd ((innerB c h hc0).2 ▸ (r _).2) (fun hh => disj _ (e2 ▸ e1 ▸ vA) hh)
        obtain ⟨n2, k2⟩ := innerA b hbA hb0
        obtain ⟨n3, k3⟩ := innerA c hcA hc0
        refine hq.2.2 ⟨a, h1⟩ ⟨b, hbA⟩ ⟨c, hcA⟩ (fun h => hab (congrArg Subtype.val h))
          (fun h => hbc (congrArg Subtype.val h)) (fun h => hac (congrArg Subtype.val h))
          (lt_of_le_of_ne (hq.1 _) n1) (lt_of_le_of_ne (hq.1 _) n2) (lt_of_le_of_ne (hq.1 _) n3)
          (Subtype.ext (k1 ▸ k2 ▸ e1)) (Subtype.ext (k2 ▸ k3 ▸ e2))
      · obtain ⟨n1, k1⟩ := innerB a h1 hv0
        have vB : p a ∈ Bset A := k1 ▸ (r _).2
        have hbB : b ∈ Bset A := by
          rcases inAB b hb with h | h
          · exact absurd ((innerA b h hb0).2 ▸ (q _).2) (fun hh => disj _ hh (e1 ▸ vB))
          · exact h
        have hcB : c ∈ Bset A := by
          rcases inAB c hc with h | h
          · exact absurd ((innerA c h hc0).2 ▸ (q _).2) (fun hh => disj _ hh (e2 ▸ e1 ▸ vB))
          · exact h
        obtain ⟨n2, k2⟩ := innerB b hbB hb0
        obtain ⟨n3, k3⟩ := innerB c hcB hc0
        refine hr.2.2 ⟨a, h1⟩ ⟨b, hbB⟩ ⟨c, hcB⟩ (fun h => hab (congrArg Subtype.val h))
          (fun h => hbc (congrArg Subtype.val h)) (fun h => hac (congrArg Subtype.val h))
          (lt_of_le_of_ne (hr.1 _) n1) (lt_of_le_of_ne (hr.1 _) n2) (lt_of_le_of_ne (hr.1 _) n3)
          (Subtype.ext (k1 ▸ k2 ▸ e1)) (Subtype.ext (k2 ▸ k3 ▸ e2))

include hq hr in
lemma topAB : ∀ k, ∀ i : Fin (N+2), i.val = k →
    (i ∈ A → top (ofQR A q r) i = one N) ∧ (i ∈ Bset A → top (ofQR A q r) i ∈ Bset A) := by
  have hv := validP hG hq hr
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hk
    constructor
    · intro hi
      have hpi := ofQR_A (q := q) (r := r) hi
      by_cases h1 : q ⟨i, hi⟩ = ⟨i, hi⟩
      · rw [if_pos h1] at hpi
        rw [top_of_par_zero _ (by rw [hpi]; rfl)]
        exact qroot hG hq h1
      · rw [if_neg h1] at hpi
        have hmem : ofQR A q r i ∈ A := hpi ▸ (q _).2
        have hne : (ofQR A q r i).val ≠ 0 := hG.1 _ hmem
        rw [← top_par hv (hG.1 i hi) hne]
        have hlt := Fin.lt_def.1 (valid_lt hv (hG.1 i hi))
        exact (ih _ (hk ▸ hlt) _ rfl).1 hmem
    · intro hi
      have hpi := ofQR_B (q := q) (r := r) hi
      by_cases h1 : r ⟨i, hi⟩ = ⟨i, hi⟩
      · rw [if_pos h1] at hpi
        rw [top_of_par_zero _ (by rw [hpi]; rfl)]
        exact hi
      · rw [if_neg h1] at hpi
        have hmem : ofQR A q r i ∈ Bset A := hpi ▸ (r _).2
        have hne : (ofQR A q r i).val ≠ 0 := (mem_B.1 hmem).1
        rw [← top_par hv (mem_B.1 hi).1 hne]
        have hlt := Fin.lt_def.1 (valid_lt hv (mem_B.1 hi).1)
        exact (ih _ (hk ▸ hlt) _ rfl).2 hmem

include hq hr in
lemma AsetP : Aset (ofQR A q r) = A := by
  ext i
  simp only [Aset, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h0, ht⟩
    by_contra hi
    have hb : i ∈ Bset A := mem_B.2 ⟨h0, hi⟩
    have := (topAB hG hq hr _ i rfl).2 hb
    rw [ht] at this
    exact (mem_B.1 this).2 hG.2
  · intro hi
    exact ⟨hG.1 i hi, (topAB hG hq hr _ i rfl).1 hi⟩

lemma R2q : toQ A (ofQR A q r) = q := by
  funext x
  unfold toQ
  have hpx := ofQR_A (q := q) (r := r) x.2
  by_cases h1 : q x = x
  · rw [if_pos h1] at hpx
    rw [dif_neg (by rw [hpx]; exact zero_notin_A hG), h1]
  · rw [if_neg h1] at hpx
    rw [dif_pos (by rw [hpx]; exact (q x).2)]
    exact Subtype.ext hpx

lemma R2r : toR A (ofQR A q r) = r := by
  funext x
  unfold toR
  have hpx := ofQR_B (q := q) (r := r) x.2
  by_cases h1 : r x = x
  · rw [if_pos h1] at hpx
    rw [dif_neg (by rw [hpx]; exact zero_notin_B), h1]
  · rw [if_neg h1] at hpx
    rw [dif_pos (by rw [hpx]; exact (r x).2)]
    exact Subtype.ext hpx

end bwd

def fiberEquiv (hG : Good A) :
    {p : Fin (N+2) → Fin (N+2) // Valid p ∧ Aset p = A} ≃
      {q : {x // x ∈ A} → {x // x ∈ A} // Valid q} ×
        {r : {x // x ∈ Bset A} → {x // x ∈ Bset A} // Valid r} where
  toFun p := (⟨toQ A p.1, validQ p.2.1 p.2.2⟩, ⟨toR A p.1, validR p.2.1 p.2.2⟩)
  invFun qr := ⟨ofQR A qr.1.1 qr.2.1, validP hG qr.1.2 qr.2.2, AsetP hG qr.1.2 qr.2.2⟩
  left_inv p := Subtype.ext (R1 p.2.1 p.2.2)
  right_inv qr := Prod.ext (Subtype.ext (R2q hG)) (Subtype.ext (R2r hG))

end decomp

open OMA.S_mo_196734 in
lemma count_sub {N : ℕ} (A : Finset (Fin (N+2))) :
    Nat.card {q : {x // x ∈ A} → {x // x ∈ A} // Valid q} = count A.card := by
  rw [count_eq, card_iso (A.orderIsoOfFin rfl)]

def sset (N : ℕ) : Finset (Fin (N+2)) := (univ : Finset (Fin N)).map (Fin.addNatEmb 2)

lemma mem_sset {N : ℕ} {i : Fin (N+2)} : i ∈ sset N ↔ 2 ≤ i.val := by
  simp only [sset, mem_map, mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩; simp
  · intro h; exact ⟨⟨i.val - 2, by omega⟩, Fin.ext (by simp; omega)⟩

lemma card_sset (N : ℕ) : (sset N).card = N := by simp [sset]

open OMA.S_mo_196734 in
lemma count_rec (N : ℕ) :
    count (N+2) = ∑ m ∈ range (N+1), N.choose m * (count (m+1) * count (N-m)) := by
  classical
  rw [count_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card_eq_sum_card_fiberwise (f := Aset) (t := univ.filter (Good (N := N)))
    (fun p hp => by
      simp only [coe_filter, mem_univ, true_and] at hp ⊢
      exact good_Aset hp)]
  have hterm : ∀ A ∈ univ.filter (Good (N := N)),
      ({p ∈ (univ : Finset (Fin (N+2) → Fin (N+2))).filter Valid | Aset p = A}).card = count A.card * count (Bset A).card := by
    intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA
    rw [filter_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr (fiberEquiv hA), Nat.card_prod, count_sub, count_sub]
  rw [sum_congr rfl hterm]
  have hone : one N ∉ sset N := by rw [mem_sset]; simp [one]
  rw [← sum_bij' (s := (sset N).powerset) (t := univ.filter (Good (N := N)))
    (f := fun t => count (t.card + 1) * count (N - t.card))
    (g := fun A => count A.card * count (Bset A).card)
    (fun t _ => insert (one N) t) (fun A _ => A.erase (one N))
    (fun t ht => by
      simp only [mem_powerset] at ht
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun x hx => ?_, mem_insert_self _ _⟩
      rcases mem_insert.1 hx with h | h
      · rw [h]; simp [one]
      · have := mem_sset.1 (ht h); omega)
    (fun A hA => by
      simp only [mem_filter, mem_univ, true_and] at hA
      simp only [mem_powerset]
      intro x hx
      rw [mem_erase] at hx
      rw [mem_sset]
      have h0 := hA.1 x hx.2
      have h1 : x.val ≠ 1 := fun h => hx.1 (Fin.ext (by simp [one, h]))
      omega)
    (fun t ht => by
      simp only [mem_powerset] at ht
      exact erase_insert (fun h => hone (ht h)))
    (fun A hA => by
      simp only [mem_filter, mem_univ, true_and] at hA
      exact insert_erase hA.2)
    (fun t ht => by
      simp only [mem_powerset] at ht
      have hnt : one N ∉ t := fun h => hone (ht h)
      rw [card_insert_of_notMem hnt]
      congr 2
      have : Bset (insert (one N) t) = sset N \ t := by
        ext i
        simp only [mem_B, mem_insert, mem_sdiff, mem_sset, not_or]
        constructor
        · rintro ⟨h0, h1, h2⟩
          refine ⟨?_, h2⟩
          have : i.val ≠ 1 := fun h => h1 (Fin.ext (by simp [one, h]))
          omega
        · rintro ⟨h0, h2⟩
          refine ⟨by omega, fun h => ?_, h2⟩
          rw [h] at h0; simp [one] at h0
      rw [this, card_sdiff_of_subset ht, card_sset])]
  rw [sum_powerset_apply_card (fun m => count (m + 1) * count (N - m)), card_sset]
  simp only [smul_eq_mul]

lemma alg (c : ℕ → ℕ) (h0 : c 0 = 1) (N : ℕ) :
    ∑ k ∈ range (N + 1 + 1), (N + 1).choose k * c k * c (N + 1 - k) =
      2 * ∑ m ∈ range (N+1), N.choose m * (c (m+1) * c (N-m)) := by
  set S := ∑ m ∈ range (N+1), N.choose m * (c (m+1) * c (N-m)) with hSdef
  have hS : S = ∑ j ∈ range (N+1), N.choose j * (c j * c (N+1-j)) := by
    rw [hSdef, ← sum_range_reflect]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    have e1 : N + 1 - 1 - j = N - j := by omega
    rw [e1, Nat.choose_symm (by omega), show N - (N - j) = j by omega,
      show N - j + 1 = N + 1 - j by omega, mul_comm (c (N + 1 - j))]
  have hT : ∑ j ∈ range (N+1), N.choose (j+1) * (c (j+1) * c (N-j)) + c (N+1) = S := by
    rw [hS, sum_range_succ' (fun j => N.choose j * (c j * c (N+1-j))),
      sum_range_succ (fun j => N.choose (j+1) * (c (j+1) * c (N-j)))]
    simp only [Nat.choose_succ_self, zero_mul, add_zero, Nat.choose_zero_right, h0, one_mul,
      Nat.sub_zero]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [show N + 1 - (j + 1) = N - j by omega]
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ', add_mul, sum_add_distrib, Nat.choose_zero_right, h0,
    one_mul, Nat.sub_zero, show ∀ j, N + 1 - (j + 1) = N - j from fun j => by omega]
  have hS' : ∑ i ∈ range (N + 1), N.choose i * c (i + 1) * c (N - i) = S := by
    rw [hSdef]; apply sum_congr rfl; intro i _; ring
  have hT' : ∑ i ∈ range (N + 1), N.choose (i + 1) * c (i + 1) * c (N - i) =
      ∑ j ∈ range (N+1), N.choose (j+1) * (c (j+1) * c (N-j)) := by
    apply sum_congr rfl; intro i _; ring
  rw [hS', hT']
  omega

end MO196734

open OMA.S_mo_196734 in
theorem OMA.solution : type_of% @OMA.S_mo_196734.main := by
  have hc0 : count 0 = 1 := by decide
  have hE : (fun n => if n = 0 then 1 else count n) = count := by
    funext n
    split_ifs with h
    · subst h; exact hc0.symm
    · rfl
  show IsZigzag _
  rw [hE]
  refine ⟨hc0, by decide, fun n hn => ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [MO196734.alg count hc0 N, show N + 1 + 1 = N + 2 from rfl, MO196734.count_rec N]
