import OMAStatements.S_miura_subleading_laurent

open OMA.S_miura_subleading_laurent

namespace OMA.Aux

open Finset

abbrev W (q : ℕ) := Fin q → Bool
abbrev S (q : ℕ) := Fin (q + 1) → Bool

def Val {q : ℕ} (w0 : W q) (s : S q) (w : W q) : Prop :=
  ∀ e : Fin q, (s e.castSucc = s e.succ ∧ w e = w0 e) ∨
    (s e.castSucc ≠ s e.succ ∧ w0 e = s e.castSucc ∧ w e = s e.succ)

def Ext {q : ℕ} (w : W q) (i : Fin (q + 1)) (b : Bool) : Prop :=
  (∀ e : Fin q, e.castSucc = i → w e = b) ∧ (∀ e : Fin q, e.succ = i → w e = !b)

instance {q : ℕ} (w0 : W q) (s : S q) (w : W q) : Decidable (Val w0 s w) := by
  unfold Val; infer_instance
instance {q : ℕ} (w : W q) (i : Fin (q + 1)) (b : Bool) : Decidable (Ext w i b) := by
  unfold Ext; infer_instance

def cost {q : ℕ} (w : W q) (s s' : S q) : ℕ :=
  (univ.filter fun i => s i ≠ s' i ∧ Ext w i (s' i)).card
def ka {q : ℕ} (w : W q) (b : Bool) : ℕ := (univ.filter fun i => Ext w i b).card
def st {q : ℕ} (w : W q) (s : S q) : ℕ := (univ.filter fun i => Ext w i (s i)).card
def en {q : ℕ} (w : W q) (s : S q) : ℕ := (univ.filter fun i => Ext w i (!(s i))).card

def cs (q : ℕ) (a : Bool) : S q := fun _ => a
def cw (q : ℕ) (a : Bool) : W q := fun _ => a

def ht {q : ℕ} (w : W q) (b : Bool) (i : Fin (q + 1)) : ℤ :=
  ∑ e : Fin q, if e.castSucc < i then (if w e = b then 1 else -1) else 0

lemma ht_succ {q : ℕ} (w : W q) (b : Bool) (e : Fin q) :
    ht w b e.succ = ht w b e.castSucc + (if w e = b then 1 else -1) := by
  unfold ht
  have : (if w e = b then (1:ℤ) else -1) = ∑ x : Fin q, if x = e then (if w x = b then (1:ℤ) else -1) else 0 := by
    simp
  rw [this, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases lt_trichotomy x e with h | h | h
  · have h1 : x.castSucc < e.succ := by rw [Fin.lt_def] at *; simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have h2 : x.castSucc < e.castSucc := by simpa using h
    simp [h1, h2, h.ne]
  · subst h
    simp [Fin.lt_def]
  · have h1 : ¬ x.castSucc < e.succ := by rw [Fin.lt_def] at *; simp only [Fin.val_castSucc, Fin.val_succ]; omega
    have h2 : ¬ x.castSucc < e.castSucc := by rw [Fin.lt_def] at *; simp only [Fin.val_castSucc]; omega
    simp only [h1, h2, h.ne', if_false, add_zero]

lemma climb {q : ℕ} (w : W q) (b : Bool) (D : Fin (q + 1) → Prop) (hne : ∃ i, D i)
    (h1 : ∀ e : Fin q, D e.castSucc → w e ≠ b → D e.succ)
    (h2 : ∀ e : Fin q, D e.succ → w e = b → D e.castSucc) : ∃ i, D i ∧ Ext w i b := by
  classical
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (univ.filter D) (ht w b) ⟨i0, by simp [hi0]⟩
  simp only [mem_filter, mem_univ, true_and] at hi hmin
  refine ⟨i, hi, ?_, ?_⟩
  · intro e he
    by_contra hw
    subst he
    have := hmin _ (h1 e hi hw)
    rw [ht_succ] at this
    simp [hw] at this
  · intro e he
    subst he
    by_contra hw
    have hw' : w e = b := by cases h : w e <;> cases b <;> simp_all
    have := hmin _ (h2 e hi hw')
    rw [ht_succ] at this
    simp [hw'] at this

lemma val_rev {q : ℕ} {w0 : W q} {s : S q} {w : W q} (h : Val w0 s w) :
    Val w (fun i => !(s i)) w0 := by
  intro e
  have := h e
  change (((!(s e.castSucc)) = !(s e.succ)) ∧ _) ∨ (((!(s e.castSucc)) ≠ !(s e.succ)) ∧ _ = (!(s e.castSucc)) ∧ _ = !(s e.succ))
  revert this
  cases s e.castSucc <;> cases s e.succ <;> cases w0 e <;> cases w e <;> simp

lemma cost_pos {q : ℕ} {w0 w w1 : W q} {s s' : S q} (h : Val w0 s w) (h' : Val w s' w1)
    (hs : s ≠ s') : 1 ≤ cost w s s' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  obtain ⟨j, hj, hj'⟩ := climb w (s' i) (fun j => s j ≠ s' j ∧ s' j = s' i) ⟨i, hi, rfl⟩
    (by
      intro e
      have a := h e; have b := h' e
      revert a b
      cases s e.castSucc <;> cases s e.succ <;> cases w0 e <;> cases w e <;> cases w1 e <;>
        cases s' e.castSucc <;> cases s' e.succ <;> cases s' i <;> simp)
    (by
      intro e
      have a := h e; have b := h' e
      revert a b
      cases s e.castSucc <;> cases s e.succ <;> cases w0 e <;> cases w e <;> cases w1 e <;>
        cases s' e.castSucc <;> cases s' e.succ <;> cases s' i <;> simp)
  exact Finset.card_pos.2 ⟨j, by simp only [mem_filter, mem_univ, true_and]; exact ⟨hj.1, hj.2 ▸ hj'⟩⟩

lemma st_ex {q : ℕ} {w w1 : W q} {s : S q} (h : Val w s w1) (i : Fin (q + 1)) :
    ∃ j, s j = s i ∧ Ext w j (s i) := by
  refine climb w (s i) (fun j => s j = s i) ⟨i, rfl⟩ ?_ ?_ <;>
  · intro e
    have a := h e
    revert a
    cases s e.castSucc <;> cases s e.succ <;> cases w e <;> cases w1 e <;> cases s i <;> simp

lemma st_pos {q : ℕ} {w w1 : W q} {s : S q} (h : Val w s w1) : 1 ≤ st w s := by
  obtain ⟨j, hj, hj'⟩ := st_ex h 0
  exact Finset.card_pos.2 ⟨j, by simp only [mem_filter, mem_univ, true_and]; exact hj ▸ hj'⟩

lemma nonunif {q : ℕ} {s : S q} (hs : ∀ a, s ≠ cs q a) : ∃ i j, s i = true ∧ s j = false := by
  have h1 : ∃ i, s i = true := by
    by_contra h; push Not at h
    exact hs false (funext fun i => by simpa [cs] using h i)
  have h2 : ∃ i, s i = false := by
    by_contra h; push Not at h
    exact hs true (funext fun i => by simpa [cs] using h i)
  obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2
  exact ⟨i, j, hi, hj⟩

lemma st_two {q : ℕ} {w w1 : W q} {s : S q} (h : Val w s w1) (hs : ∀ a, s ≠ cs q a) :
    2 ≤ st w s := by
  obtain ⟨i, j, hi, hj⟩ := nonunif hs
  obtain ⟨i', hi', hi2⟩ := st_ex h i
  obtain ⟨j', hj', hj2⟩ := st_ex h j
  have hne : i' ≠ j' := by rintro rfl; rw [hi', hi] at hj'; rw [hj] at hj'; simp at hj'
  rw [← Finset.card_pair hne]
  apply Finset.card_le_card
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  simp only [mem_filter, mem_univ, true_and]
  rcases hx with rfl | rfl
  · exact hi' ▸ hi2
  · exact hj' ▸ hj2

lemma en_eq {q : ℕ} (w : W q) (s : S q) : en w s = st w (fun i => !(s i)) := rfl

lemma en_pos {q : ℕ} {w w1 : W q} {s : S q} (h : Val w s w1) : 1 ≤ en w1 s := by
  rw [en_eq]; exact st_pos (val_rev h)

lemma en_two {q : ℕ} {w w1 : W q} {s : S q} (h : Val w s w1) (hs : ∀ a, s ≠ cs q a) :
    2 ≤ en w1 s := by
  rw [en_eq]
  refine st_two (val_rev h) fun a ha => hs (!a) (funext fun i => ?_)
  have := congrFun ha i
  simp only [cs] at this ⊢
  rw [← this]; simp

lemma val_cs {q : ℕ} (w w1 : W q) (a : Bool) : Val w (cs q a) w1 ↔ w1 = w := by
  simp [Val, cs, funext_iff]

lemma cost_cs {q : ℕ} (w : W q) (a : Bool) : cost w (cs q (!a)) (cs q a) = ka w a := by
  simp [cost, cs, ka]
lemma st_cs {q : ℕ} (w : W q) (a : Bool) : st w (cs q a) = ka w a := rfl
lemma en_cs {q : ℕ} (w : W q) (a : Bool) : en w (cs q a) = ka w (!a) := rfl

lemma not_self {q : ℕ} {w w1 w2 : W q} {s : S q} (h : Val w s w1) (h' : Val w1 s w2) :
    ∃ a, s = cs q a := by
  by_contra hs
  push Not at hs
  apply hs (s 0)
  funext i
  induction i using Fin.induction with
  | zero => rfl
  | succ e ih =>
    simp only [cs] at *
    rw [← ih]
    have a := h e; have b := h' e
    revert a b
    cases s e.castSucc <;> cases s e.succ <;> cases w e <;> cases w1 e <;> cases w2 e <;> simp

lemma ext_cw {q : ℕ} (hq : 1 ≤ q) (c b : Bool) (i : Fin (q + 1)) :
    Ext (cw q c) i b ↔ (i = 0 ∧ b = c) ∨ (i = Fin.last q ∧ b = !c) := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  unfold Ext cw
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h0 : i = 0
    · left; refine ⟨h0, ?_⟩; exact (h1 0 (by simp [h0])).symm
    · obtain ⟨e, rfl⟩ := Fin.exists_succ_eq.2 h0
      have := h2 e rfl
      right
      refine ⟨?_, by simp [this]⟩
      by_contra hl
      obtain ⟨f, hf⟩ := Fin.exists_castSucc_eq.2 hl
      have := h1 f hf
      simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨fun _ _ => rfl, fun e he => absurd he (Fin.succ_ne_zero e)⟩
    · exact ⟨fun e he => absurd he (Fin.castSucc_lt_last e).ne, fun _ _ => by simp⟩

lemma ka_cw {q : ℕ} (hq : 1 ≤ q) (c b : Bool) : ka (cw q c) b = 1 := by
  unfold ka
  rw [Finset.card_eq_one]
  by_cases h : b = c
  · refine ⟨0, ?_⟩
    ext i; subst h; simp [ext_cw hq]
  · refine ⟨Fin.last q, ?_⟩
    have : b = !c := by cases b <;> cases c <;> simp_all
    ext i; subst this; simp [ext_cw hq]

lemma ka_one_unique {q : ℕ} {w : W q} {b : Bool} (h : ka w b = 1) {i j : Fin (q + 1)}
    (hi : Ext w i b) (hj : Ext w j b) : i = j :=
  Finset.card_le_one.1 h.le i (by simpa using hi) j (by simpa using hj)

lemma mono_of {q : ℕ} (hq : 1 ≤ q) {w : W q} {a : Bool} (h1 : ka w a = 1) (h2 : ka w (!a) = 1) :
    ∃ c, w = cw q c := by
  have hall : ∀ b, ka w b = 1 := by intro b; cases a <;> cases b <;> simp_all
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  refine ⟨w 0, funext fun i => ?_⟩
  simp only [cw]
  induction i using Fin.induction with
  | zero => rfl
  | succ e ih =>
    by_contra hne
    have h0 : Ext w 0 (w 0) := ⟨fun f hf => by
      have : f = 0 := by simpa using hf
      rw [this], fun f hf => absurd hf (Fin.succ_ne_zero f)⟩
    have hm : Ext w e.succ.castSucc (w e.succ) := by
      refine ⟨fun f hf => by rw [Fin.castSucc_injective _ hf], fun f hf => ?_⟩
      have : f = e.castSucc := by
        apply Fin.succ_injective; rw [hf, Fin.succ_castSucc]
      rw [this, ih]
      revert hne; cases w e.succ <;> cases w 0 <;> simp
    have hl : Ext w (Fin.last _) (!(w (Fin.last r))) := by
      refine ⟨fun f hf => absurd hf (Fin.castSucc_lt_last f).ne, fun f hf => ?_⟩
      have : f = Fin.last r := by apply Fin.succ_injective; rw [hf]; simp
      rw [this]; simp
    by_cases hc : (!(w (Fin.last r))) = w 0
    · have := ka_one_unique (hall _) h0 (hc ▸ hl)
      simp [Fin.ext_iff] at this
    · have hc' : (!(w (Fin.last r))) = w e.succ := by
        revert hc hne; cases w e.succ <;> cases w 0 <;> cases w (Fin.last r) <;> simp
      have := ka_one_unique (hall _) hm (hc' ▸ hl)
      exact absurd this (Fin.castSucc_lt_last _).ne

/-- the eight-element family -/
def thr {q : ℕ} (c a : Bool) : S q := fun i =>
  if a = c then (if i = Fin.last q then !c else c) else (if i = 0 then c else !c)
def wthr {q : ℕ} (c a : Bool) : W q := fun e =>
  if a = c then (if e.succ = Fin.last q then !c else c) else (if e.castSucc = 0 then !c else c)

lemma zero_ne_last {q : ℕ} (hq : 1 ≤ q) : (0 : Fin (q+1)) ≠ Fin.last q := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_zero, Fin.val_last] at this
  omega

lemma thr_ends {q : ℕ} (hq : 1 ≤ q) (c a : Bool) :
    thr (q := q) c a 0 = c ∧ thr (q := q) c a (Fin.last q) = !c := by
  have hne := zero_ne_last hq
  by_cases hac : a = c <;> simp [thr, hac, hne, hne.symm]

lemma thr_nonunif {q : ℕ} (hq : 1 ≤ q) (c a b : Bool) : thr (q := q) c a ≠ cs q b := by
  intro h
  obtain ⟨h0, h1⟩ := thr_ends hq c a
  rw [h] at h0 h1
  simp only [cs] at h0 h1
  rw [h0] at h1
  revert h1; cases c <;> simp

lemma val_thr {q : ℕ} (c a : Bool) : Val (cw q c) (thr c a) (wthr c a) := by
  intro e
  have h1 : e.castSucc ≠ Fin.last q := (Fin.castSucc_lt_last e).ne
  have h2 : e.succ ≠ 0 := Fin.succ_ne_zero e
  by_cases hac : a = c
  · by_cases h : e.succ = Fin.last q <;> simp [thr, wthr, cw, hac, h1, h]
  · by_cases h : e.castSucc = 0 <;> simp [thr, wthr, cw, hac, h2, h]

lemma prop_up {q : ℕ} {c : Bool} {s : S q} {w : W q} (h : Val (cw q c) s w) (i : Fin (q+1)) :
    ∀ j, i ≤ j → s i = (!c) → s j = !c := by
  intro j
  induction j using Fin.induction with
  | zero => intro h1 h2; rw [← h2]; congr 1; exact (Fin.le_zero_iff.1 h1).symm
  | succ e ih =>
    intro h1 h2
    rcases h1.eq_or_lt with h3 | h3
    · rw [← h3]; exact h2
    · have h4 := ih (by rw [Fin.lt_def] at h3; rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_succ] at *; omega) h2
      have a := h e
      revert a h4
      simp only [cw]
      cases s e.castSucc <;> cases s e.succ <;> cases w e <;> cases c <;> simp

lemma exists_edge {q : ℕ} {c : Bool} {s : S q} {w : W q} (h : Val (cw q c) s w)
    (hs : ∀ a, s ≠ cs q a) : ∃ e : Fin q, s e.castSucc = c ∧ s e.succ = !c := by
  by_contra hne
  push Not at hne
  apply hs (s 0)
  funext i
  induction i using Fin.induction with
  | zero => rfl
  | succ e ih =>
    simp only [cs] at *
    rw [← ih]
    have a := h e; have b := hne e
    revert a b
    simp only [cw]
    cases s e.castSucc <;> cases s e.succ <;> cases w e <;> cases c <;> simp

lemma edge_vals {q : ℕ} {c : Bool} {s : S q} {w : W q} (h : Val (cw q c) s w) {e : Fin q}
    (h1 : s e.castSucc = c) (h2 : s e.succ = !c) :
    (∀ i, i ≤ e.castSucc → s i = c) ∧ (∀ i, e.succ ≤ i → s i = !c) := by
  constructor
  · intro i hi
    by_contra hc
    have : s i = !c := by revert hc; cases s i <;> cases c <;> simp
    have := prop_up h i _ hi this
    rw [h1] at this; revert this; cases c <;> simp
  · intro i hi; exact prop_up h _ _ hi h2

lemma w_vals {q : ℕ} {c : Bool} {s : S q} {w : W q} (h : Val (cw q c) s w) {e : Fin q}
    (h1 : s e.castSucc = c) (h2 : s e.succ = !c) (f : Fin q) :
    w f = if f = e then !c else c := by
  have a := h f
  obtain ⟨u1, u2⟩ := edge_vals h h1 h2
  rcases lt_trichotomy f e with hf | hf | hf
  · have x1 := u1 f.castSucc (by simpa using hf.le)
    have x2 := u1 f.succ (by rw [Fin.lt_def] at hf; rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_succ]; omega)
    rw [x1, x2] at a; simp [cw] at a; simp [a, hf.ne]
  · subst hf; rw [h1, h2] at a; simp [cw] at a; simp [a]
  · have x1 := u2 f.castSucc (by rw [Fin.lt_def] at hf; rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_succ]; omega)
    have x2 := u2 f.succ (by simpa using hf.le)
    rw [x1, x2] at a; simp [cw] at a; simp [a, hf.ne']

/-- extremal rows of a profile which is constant except on one edge -/
lemma ext_edge {q : ℕ} {c : Bool} {w : W q} {e : Fin q}
    (hw : ∀ f, w f = if f = e then !c else c) :
    Ext w e.castSucc (!c) ∧ Ext w e.succ c ∧ (Ext w 0 c ∨ e.castSucc = 0) ∧
      (Ext w (Fin.last q) (!c) ∨ e.succ = Fin.last q) := by
  refine ⟨⟨fun f hf => ?_, fun f hf => ?_⟩, ⟨fun f hf => ?_, fun f hf => ?_⟩, ?_, ?_⟩
  · rw [hw, Fin.castSucc_injective _ hf]; simp
  · have : f ≠ e := by
      rintro rfl; simp [Fin.ext_iff] at hf
    rw [hw]; simp [this]
  · have : f ≠ e := by
      rintro rfl; simp [Fin.ext_iff] at hf
    rw [hw]; simp [this]
  · rw [hw, Fin.succ_injective _ hf]; simp
  · by_cases h : e.castSucc = 0
    · exact Or.inr h
    · left
      refine ⟨fun f hf => ?_, fun f hf => absurd hf (Fin.succ_ne_zero f)⟩
      have : f ≠ e := by rintro rfl; exact h hf
      rw [hw]; simp [this]
  · by_cases h : e.succ = Fin.last q
    · exact Or.inr h
    · left
      refine ⟨fun f hf => absurd hf (Fin.castSucc_lt_last f).ne, fun f hf => ?_⟩
      have : f ≠ e := by rintro rfl; exact h hf
      rw [hw]; simp [this]

lemma uniq {q : ℕ} {c a : Bool} {s : S q} {w : W q} (h : Val (cw q c) s w)
    (hs : ∀ a, s ≠ cs q a) (hk : ka w (!a) = 1) : s = thr c a ∧ w = wthr c a := by
  obtain ⟨e, h1, h2⟩ := exists_edge h hs
  have hw := w_vals h h1 h2
  obtain ⟨u1, u2⟩ := edge_vals h h1 h2
  obtain ⟨x1, x2, x3, x4⟩ := ext_edge hw
  by_cases hac : a = c
  · subst hac
    have hl : e.succ = Fin.last q := by
      rcases x4 with x4 | x4
      · exact absurd (ka_one_unique hk x1 x4) (Fin.castSucc_lt_last e).ne
      · exact x4
    constructor
    · funext i
      simp only [thr, if_true]
      split_ifs with hi
      · rw [hi, ← hl]; exact h2
      · apply u1
        have : i.val < q := by
          have := i.2; have h' : i.val ≠ q := fun h => hi (Fin.ext h)
          omega
        have h3 := congrArg Fin.val hl
        rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at *; omega
    · funext f
      simp only [wthr, if_true]
      rw [hw, ← hl]; simp
  · have hac' : (!a) = c := by revert hac; cases a <;> cases c <;> simp
    rw [hac'] at hk
    have hl : e.castSucc = 0 := by
      rcases x3 with x3 | x3
      · exact absurd (ka_one_unique hk x2 x3) (Fin.succ_ne_zero e)
      · exact x3
    constructor
    · funext i
      simp only [thr, hac, if_false]
      split_ifs with hi
      · rw [hi, ← hl]; exact h1
      · apply u2
        have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        have h3 := congrArg Fin.val hl
        rw [Fin.le_def]; simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero] at *; omega
    · funext f
      simp only [wthr, hac, if_false]
      rw [hw, ← hl]; simp

lemma cost_thr1 {q : ℕ} (hq : 1 ≤ q) (c a a' : Bool) :
    cost (cw q c) (cs q a') (thr c a) = 1 := by
  obtain ⟨h0, h1⟩ := thr_ends hq c a
  unfold cost
  rw [Finset.card_eq_one]
  by_cases h : a' = c
  · refine ⟨Fin.last q, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton, ext_cw hq, cs]
    constructor
    · rintro ⟨x, ⟨rfl, y⟩ | ⟨y, _⟩⟩
      · exact absurd (h.trans y.symm) x
      · exact y
    · rintro rfl
      rw [h1, h]; exact ⟨by simp, Or.inr ⟨rfl, rfl⟩⟩
  · refine ⟨0, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton, ext_cw hq, cs]
    constructor
    · rintro ⟨x, ⟨y, _⟩ | ⟨rfl, y⟩⟩
      · exact y
      · rw [y] at x; exact absurd (by revert h; cases a' <;> cases c <;> simp) x
    · rintro rfl
      rw [h0]; exact ⟨h, Or.inl ⟨rfl, rfl⟩⟩

lemma wthr_ext {q : ℕ} (hq : 2 ≤ q) (c a : Bool) (i : Fin (q+1)) :
    (Ext (wthr (q := q) c a) i (!a) ↔ i.val = if a = c then q - 1 else 1) := by
  by_cases hac : a = c
  · subst hac
    simp only [if_true]
    have hw : ∀ f : Fin q, wthr a a f = if f = (⟨q-1, by omega⟩ : Fin q) then !a else a := by
      intro f; simp only [wthr, if_true]; congr 1; simp only [Fin.ext_iff, Fin.val_succ, Fin.val_last, eq_iff_iff]; omega
    constructor
    · intro h
      by_contra hne
      by_cases hl : i.val = q
      · have := h.2 ⟨q-1, by omega⟩ (by simp only [Fin.ext_iff, Fin.val_succ]; omega)
        rw [hw] at this; simp at this
      · have hi := i.2
        have := h.1 ⟨i.val, by omega⟩ (by simp [Fin.ext_iff])
        rw [hw] at this; simp [Fin.ext_iff, hne] at this
    · intro h
      have := (ext_edge hw).1
      convert this using 1
      simp [Fin.ext_iff, h]
  · simp only [hac, if_false]
    have hac' : (!a) = c := by revert hac; cases a <;> cases c <;> simp
    rw [hac']
    have hw : ∀ f : Fin q, wthr c a f = if f = (⟨0, by omega⟩ : Fin q) then !c else c := by
      intro f; simp only [wthr, hac, if_false]; congr 1; simp [Fin.ext_iff]
    constructor
    · intro h
      by_contra hne
      by_cases hl : i.val = 0
      · have := h.1 ⟨0, by omega⟩ (by simp [Fin.ext_iff, hl])
        rw [hw] at this; simp at this
      · have hi := i.2
        have := h.2 ⟨i.val - 1, by omega⟩ (by simp only [Fin.ext_iff, Fin.val_succ]; omega)
        rw [hw] at this
        have h2 : i.val - 1 ≠ 0 := by omega
        simp [Fin.ext_iff, h2] at this
    · intro h
      have := (ext_edge hw).2.1
      convert this using 1
      simp [Fin.ext_iff, h]

lemma ka_wthr {q : ℕ} (hq : 2 ≤ q) (c a : Bool) : ka (wthr (q := q) c a) (!a) = 1 := by
  unfold ka
  rw [Finset.card_eq_one]
  refine ⟨⟨if a = c then q - 1 else 1, by split_ifs <;> omega⟩, ?_⟩
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton, wthr_ext hq, Fin.ext_iff]

lemma cost_thr2 {q : ℕ} (c a : Bool) :
    cost (wthr (q := q) c a) (thr c a) (cs q a) = 1 := by
  unfold cost
  rw [Finset.card_eq_one]
  by_cases hac : a = c
  · subst hac
    refine ⟨Fin.last q, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton, cs, thr, if_true]
    constructor
    · rintro ⟨h, _⟩; by_contra h'; simp [h'] at h
    · rintro rfl
      refine ⟨by simp, fun f hf => absurd hf (Fin.castSucc_lt_last f).ne, fun f hf => ?_⟩
      simp [wthr, hf]
  · refine ⟨0, ?_⟩
    have hac' : c = !a := by revert hac; cases a <;> cases c <;> simp
    subst hac'
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton, cs, thr, hac, if_false]
    constructor
    · rintro ⟨h, _⟩; by_contra h'; simp [h'] at h
    · rintro rfl
      refine ⟨by simp, fun f hf => ?_, fun f hf => absurd hf (Fin.succ_ne_zero f)⟩
      simp [wthr, hf]

lemma no_mono {q : ℕ} (hq : 2 ≤ q) {c c' : Bool} {s : S q} (h : Val (cw q c) s (cw q c')) :
    ∃ a, s = cs q a := by
  by_contra hs
  push Not at hs
  obtain ⟨e, h1, h2⟩ := exists_edge h hs
  have hw := w_vals h h1 h2
  have a := hw e
  simp only [cw, if_true] at a
  obtain ⟨f, hf⟩ : ∃ f : Fin q, f ≠ e := by
    by_cases he : e.val = 0
    · exact ⟨⟨1, by omega⟩, by simp [Fin.ext_iff, he]⟩
    · exact ⟨⟨0, by omega⟩, by simp only [ne_eq, Fin.ext_iff]; omega⟩
  have b := hw f
  simp only [cw, hf, if_false] at b
  rw [b] at a; revert a; cases c <;> simp

/-- the final-side paths: `(profile, a', s, w, a)` -/
def Q2 (q : ℕ) : Finset (((W q × Bool) × S q) × (W q × Bool)) :=
  univ.filter fun p => ka p.1.1.1 p.1.1.2 = 1 ∧ ka p.1.1.1 (!p.1.1.2) = 1 ∧ (∀ a, p.1.2 ≠ cs q a) ∧
    cost p.1.1.1 (cs q p.1.1.2) p.1.2 = 1 ∧ Val p.1.1.1 p.1.2 p.2.1 ∧
    cost p.2.1 p.1.2 (cs q p.2.2) = 1 ∧ ka p.2.1 (!p.2.2) = 1

def Q1 (q : ℕ) : Finset (((W q × Bool) × S q) × (W q × Bool)) :=
  univ.filter fun p => ka p.1.1.1 p.1.1.2 = 1 ∧ (∀ a, p.1.2 ≠ cs q a) ∧
    cost p.1.1.1 (cs q p.1.1.2) p.1.2 = 1 ∧ Val p.1.1.1 p.1.2 p.2.1 ∧
    cost p.2.1 p.1.2 (cs q p.2.2) = 1 ∧ ka p.2.1 (!p.2.2) = 1 ∧ ka p.2.1 p.2.2 = 1

lemma card_Q2 {q : ℕ} (hq : 2 ≤ q) : (Q2 q).card = 8 := by
  have : Q2 q = univ.image (fun x : Bool × Bool × Bool =>
      (((cw q x.1, x.2.1), thr x.1 x.2.2), (wthr x.1 x.2.2, x.2.2))) := by
    ext ⟨⟨⟨w0, a'⟩, s⟩, ⟨w, a⟩⟩
    simp only [Q2, mem_filter, mem_univ, true_and, mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      obtain ⟨c, rfl⟩ := mono_of (by omega) h1 h2
      obtain ⟨u1, u2⟩ := uniq h5 h3 h7
      exact ⟨c, a', a, ⟨⟨rfl, rfl⟩, u1.symm⟩, u2.symm, rfl⟩
    · rintro ⟨c, x, y, ⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
      exact ⟨ka_cw (by omega) _ _, ka_cw (by omega) _ _, thr_nonunif (by omega) _ _,
        cost_thr1 (by omega) _ _ _, val_thr _ _, cost_thr2 _ _, ka_wthr hq _ _⟩
  rw [this, Finset.card_image_of_injective]
  · simp
  · rintro ⟨c, x, y⟩ ⟨c', x', y'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨⟨h1, h2⟩, _⟩, _, h3⟩ := h
    have := congrFun h1 ⟨0, by omega⟩
    simp only [cw] at this
    simp [this, h2, h3]

lemma cost_rev {q : ℕ} (w : W q) (s : S q) (a : Bool) :
    cost w (cs q (!a)) (fun i => !(s i)) = cost w s (cs q a) := by
  unfold cost cs
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  cases h : s i <;> cases a <;> simp

lemma card_Q1 {q : ℕ} (hq : 2 ≤ q) : (Q1 q).card = 8 := by
  rw [← card_Q2 hq]
  have key : ∀ s : S q, (∀ a, s ≠ cs q a) → ∀ a, (fun i => !(s i)) ≠ cs q a := by
    intro s hs a h
    apply hs (!a); funext i
    have := congrFun h i
    simp only [cs] at *; rw [← this]; simp
  have hr : ∀ (w : W q) (s : S q) (a : Bool), cost w (fun i => !(s i)) (cs q (!a)) = cost w (cs q a) s := by
    intro w s a
    have := cost_rev w (fun i => !(s i)) (!a)
    simp only [Bool.not_not] at this
    exact this.symm
  refine Finset.card_nbij' (fun p => (((p.2.1, !p.2.2), fun i => !(p.1.2 i)), (p.1.1.1, !p.1.1.2)))
    (fun p => (((p.2.1, !p.2.2), fun i => !(p.1.2 i)), (p.1.1.1, !p.1.1.2))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨⟨w0, a'⟩, s⟩, ⟨w, a⟩⟩ h
    simp only [Q1, Q2, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, Bool.not_not] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h6, h7, key s h2, (cost_rev _ _ _).trans h5, val_rev h4, (hr _ _ _).trans h3, h1⟩
  · rintro ⟨⟨⟨w0, a'⟩, s⟩, ⟨w, a⟩⟩ h
    simp only [Q1, Q2, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq, Bool.not_not] at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h7, key s h3, (cost_rev _ _ _).trans h6, val_rev h5, (hr _ _ _).trans h4, h1, h2⟩
  · rintro ⟨⟨⟨w0, a'⟩, s⟩, ⟨w, a⟩⟩ _; simp
  · rintro ⟨⟨⟨w0, a'⟩, s⟩, ⟨w, a⟩⟩ _; simp

open PowerSeries in
/-- `f = a (1-X)^(-k) + b (1-X)^(-(k-1)) + P (1-X)^(-(k-2))`, with denominators cleared. -/
def Has (k : ℕ) (f : PowerSeries ℚ) (a b : ℚ) : Prop :=
  ∃ P : Polynomial ℚ, (1 - PowerSeries.X) ^ k * f =
    PowerSeries.C a + PowerSeries.C b * (1 - PowerSeries.X) + (1 - PowerSeries.X) ^ 2 * (P : PowerSeries ℚ)

lemma has_zero (k : ℕ) : Has k 0 0 0 := ⟨0, by simp⟩

lemma has_add {k : ℕ} {f g : PowerSeries ℚ} {a b a' b' : ℚ} (h : Has k f a b) (h' : Has k g a' b') :
    Has k (f + g) (a + a') (b + b') := by
  obtain ⟨P, hP⟩ := h; obtain ⟨Q, hQ⟩ := h'
  refine ⟨P + Q, ?_⟩
  rw [mul_add, hP, hQ, map_add, map_add, Polynomial.coe_add]; ring

lemma has_sum {ι : Type*} (s : Finset ι) {k : ℕ} {f : ι → PowerSeries ℚ} {a b : ι → ℚ}
    (h : ∀ i, Has k (f i) (a i) (b i)) : Has k (∑ i ∈ s, f i) (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using has_zero k
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    exact has_add (h i) ih

lemma has_up {k : ℕ} {f : PowerSeries ℚ} {a b : ℚ} (h : Has k f a b) : Has (k + 1) f 0 a := by
  obtain ⟨P, hP⟩ := h
  refine ⟨Polynomial.C b + (1 - Polynomial.X) * P, ?_⟩
  rw [pow_succ', mul_assoc, hP]
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, Polynomial.coe_C, map_zero]
  ring

lemma has_up2 {k : ℕ} {f : PowerSeries ℚ} {a b : ℚ} (h : Has k f a b) (j : ℕ) :
    Has (k + 2 + j) f 0 0 := by
  induction j with
  | zero => exact has_up (has_up h)
  | succ j ih => exact has_up ih

lemma has_X {k : ℕ} {f : PowerSeries ℚ} {a b : ℚ} (h : Has k f a b) :
    Has k (PowerSeries.X * f) a (b - a) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P - Polynomial.C b - (1 - Polynomial.X) * P, ?_⟩
  rw [mul_left_comm, hP]
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, Polynomial.coe_C, map_sub]
  ring

lemma has_div {k : ℕ} {f g : PowerSeries ℚ} {a b : ℚ} (h : Has k f a b)
    (hg : (1 - PowerSeries.X) * g = f) : Has (k + 1) g a b := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P, by rw [pow_succ, mul_assoc, hg, hP]⟩

lemma has_const (d n : ℕ) : Has d (PowerSeries.C (if n = d + 1 then (1:ℚ) else 0))
    (if d = 0 ∧ n = 1 then 1 else 0) (if d = 1 ∧ n = 2 then 1 else 0) := by
  have h0 : ∀ c : ℚ, Has 0 (PowerSeries.C c) c 0 := fun c => ⟨0, by simp⟩
  match d with
  | 0 => simpa using h0 (if n = 1 then 1 else 0)
  | 1 => simpa using has_up (h0 (if n = 2 then 1 else 0))
  | d + 2 =>
    have := has_up2 (h0 (if n = d + 2 + 1 then 1 else 0)) d
    rw [show 0 + 2 + d = d + 2 by ring] at this
    simpa using this

abbrev Sta (q : ℕ) := W q × S q

def T {q : ℕ} (k : ℕ) (y x : Sta q) : Prop :=
  Val y.1 y.2 x.1 ∧ y.2 ≠ x.2 ∧ cost x.1 y.2 x.2 = k
def Un {q : ℕ} (x : Sta q) : Prop := ∃ a, x.2 = cs q a
def Comp {q : ℕ} (x : Sta q) : Prop := ∃ w, Val x.1 x.2 w

instance {q : ℕ} (k : ℕ) (y x : Sta q) : Decidable (T k y x) := by unfold T; infer_instance
instance {q : ℕ} (x : Sta q) : Decidable (Un x) := by unfold Un; infer_instance

def al {q : ℕ} : ℕ → Sta q → ℚ
  | 0, _ => 0
  | d + 1, x => if Un x then (if d = 0 ∧ st x.1 x.2 = 1 then 1 else 0) +
      ∑ y, (if T 1 y x then al d y else 0) else 0

def be {q : ℕ} : ℕ → Sta q → ℚ
  | 0, _ => 0
  | 1, x => if Un x then 0 else if st x.1 x.2 = 1 then 1 else 0
  | d + 2, x => if Un x then (if d = 0 ∧ st x.1 x.2 = 2 then 1 else 0) +
        (∑ y, ((if T 1 y x then be (d + 1) y else 0) + (if T 2 y x then al d y else 0)) -
          ∑ y, (if T 1 y x then al (d + 1) y else 0))
      else ∑ y, (if T 1 y x then al (d + 1) y else 0)

/-- the transfer recursion for the generating functions of partial paths -/
def Rec {q : ℕ} (A : ℕ → Sta q → PowerSeries ℚ) : Prop :=
  ∀ d x, A d x = PowerSeries.C (if st x.1 x.2 = d then (1:ℚ) else 0) +
    PowerSeries.X * ∑ y : Sta q, if Val y.1 y.2 x.1 ∧ cost x.1 y.2 x.2 ≤ d
      then A (d - cost x.1 y.2 x.2) y else 0

noncomputable def rhs {q : ℕ} (A : ℕ → Sta q → PowerSeries ℚ) (d : ℕ) (x : Sta q) : PowerSeries ℚ :=
  PowerSeries.C (if st x.1 x.2 = d then (1:ℚ) else 0) +
    PowerSeries.X * ∑ y : Sta q, if Val y.1 y.2 x.1 ∧ y.2 ≠ x.2 ∧ cost x.1 y.2 x.2 ≤ d
      then A (d - cost x.1 y.2 x.2) y else 0

lemma cost_self {q : ℕ} (w : W q) (s : S q) : cost w s s = 0 := by simp [cost]

lemma rec_un {q : ℕ} {A : ℕ → Sta q → PowerSeries ℚ} (hA : Rec A) (d : ℕ) (x : Sta q)
    (hx : Un x) : (1 - PowerSeries.X) * A d x = rhs A d x := by
  have key : (∑ y : Sta q, if Val y.1 y.2 x.1 ∧ cost x.1 y.2 x.2 ≤ d
      then A (d - cost x.1 y.2 x.2) y else 0) = A d x +
      ∑ y : Sta q, if Val y.1 y.2 x.1 ∧ y.2 ≠ x.2 ∧ cost x.1 y.2 x.2 ≤ d
      then A (d - cost x.1 y.2 x.2) y else 0 := by
    have : A d x = ∑ y : Sta q, if y = x then A d y else 0 := by simp
    rw [this, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    rintro ⟨w, s⟩ _
    obtain ⟨w', s'⟩ := x
    obtain ⟨a, ha⟩ := hx
    simp only at ha
    subst ha
    by_cases hs : s = cs q a
    · subst hs
      simp only [val_cs, cost_self, Prod.mk.injEq, and_true, ne_eq, not_true, false_and, and_false,
        if_false, add_zero, zero_le, Nat.sub_zero, eq_comm]
    · simp [hs]
  have h := hA d x
  rw [key] at h
  unfold rhs
  linear_combination h

lemma rec_non {q : ℕ} {A : ℕ → Sta q → PowerSeries ℚ} (hA : Rec A) (d : ℕ) (x : Sta q)
    (hc : Comp x) (hx : ¬ Un x) : A d x = rhs A d x := by
  rw [hA d x]
  unfold rhs
  congr 2
  apply Finset.sum_congr rfl
  intro y _
  by_cases hv : Val y.1 y.2 x.1
  · have : y.2 ≠ x.2 := by
      intro h
      obtain ⟨w, hw⟩ := hc
      exact hx (not_self (h ▸ hv) hw)
    simp [hv, this]
  · simp [hv]

lemma rhs_zero {q : ℕ} {A : ℕ → Sta q → PowerSeries ℚ} (x : Sta q) (hc : Comp x) :
    rhs A 0 x = 0 := by
  obtain ⟨w, hw⟩ := hc
  unfold rhs
  have h1 := st_pos hw
  rw [if_neg (by omega), Finset.sum_eq_zero, map_zero, mul_zero, add_zero]
  intro y _
  apply if_neg
  rintro ⟨h2, h3, h4⟩
  have := cost_pos h2 hw h3
  omega

lemma one_sub_X_ne : (1 - PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.coeff 0) h
  simp at this

lemma A_zero {q : ℕ} {A : ℕ → Sta q → PowerSeries ℚ} (hA : Rec A) (x : Sta q) (hc : Comp x) :
    A 0 x = 0 := by
  by_cases hx : Un x
  · have := rec_un hA 0 x hx
    rw [rhs_zero x hc] at this
    exact (mul_eq_zero.1 this).resolve_left one_sub_X_ne
  · rw [rec_non hA 0 x hc hx, rhs_zero x hc]

/-- one summand: a path piece of cost `c ≥ 1` followed by lower-order data -/
lemma has_term {q : ℕ} {A : ℕ → Sta q → PowerSeries ℚ} {d : ℕ} (y : Sta q)
    (ih : ∀ k ≤ d, Has k (A k y) (al k y) (be k y)) (c : ℕ) (hc : 1 ≤ c) :
    Has d (if c ≤ d + 1 then A (d + 1 - c) y else 0) (if c = 1 then al d y else 0)
      ((if c = 1 then be d y else 0) + (if c = 2 then al (d - 1) y else 0)) := by
  by_cases h1 : c = 1
  · subst h1; simpa using ih d le_rfl
  by_cases h2 : c = 2
  · subst h2
    rcases d with _ | d
    · simpa [al] using has_zero 0
    · simpa using has_up (ih d (by omega))
  simp only [h1, h2, if_false, add_zero]
  split_ifs with h
  · obtain ⟨j, hj⟩ : ∃ j, c = j + 3 := ⟨c - 3, by omega⟩
    have := has_up2 (ih (d + 1 - c) (by omega)) j
    rwa [show d + 1 - c + 2 + j = d by omega] at this
  · exact has_zero d

lemma has_rhs {q : ℕ} {A : ℕ → Sta q → PowerSeries ℚ} {d : ℕ} (x : Sta q) (hx : Comp x)
    (ih : ∀ k ≤ d, ∀ y, Comp y → Has k (A k y) (al k y) (be k y)) :
    Has d (rhs A (d + 1) x)
      ((if d = 0 ∧ st x.1 x.2 = 1 then 1 else 0) + ∑ y, (if T 1 y x then al d y else 0))
      ((if d = 1 ∧ st x.1 x.2 = 2 then 1 else 0) +
        (∑ y, ((if T 1 y x then be d y else 0) + (if T 2 y x then al (d - 1) y else 0)) -
          ∑ y, (if T 1 y x then al d y else 0))) := by
  unfold rhs
  refine has_add (has_const d _) (has_X (has_sum _ fun y => ?_))
  by_cases hv : Val y.1 y.2 x.1 ∧ y.2 ≠ x.2
  · obtain ⟨w, hw⟩ := hx
    have := has_term y (fun k hk => ih k hk y ⟨_, hv.1⟩) _ (cost_pos hv.1 hw hv.2)
    simpa [T, hv.1, hv.2] using this
  · have h1 : ∀ k, ¬ T k y x := fun k h => hv ⟨h.1, h.2.1⟩
    have h2 : ¬ (Val y.1 y.2 x.1 ∧ y.2 ≠ x.2 ∧ cost x.1 y.2 x.2 ≤ d + 1) := fun h => hv ⟨h.1, h.2.1⟩
    simp only [h1, h2, if_false, add_zero]
    exact has_zero d

lemma has_A {q : ℕ} {A : ℕ → Sta q → PowerSeries ℚ} (hA : Rec A) (d : ℕ) :
    ∀ x, Comp x → Has d (A d x) (al d x) (be d x) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro x hx
    rcases d with _ | d
    · rw [A_zero hA x hx]; simpa [al, be] using has_zero 0
    have h := has_rhs x hx (fun k hk => ih k (Nat.lt_succ_of_le hk))
    by_cases hu : Un x
    · have h' := has_div h (rec_un hA (d + 1) x hu)
      rcases d with _ | d
      · simpa [al, be, hu] using h'
      · simpa [al, be, hu] using h'
    · rw [rec_non hA (d + 1) x hx hu]
      have h' := has_up h
      rcases d with _ | d
      · simpa [al, be, hu] using h'
      · simpa [al, be, hu] using h'

noncomputable def tot {q : ℕ} (A : ℕ → Sta q → PowerSeries ℚ) (d : ℕ) : PowerSeries ℚ :=
  ∑ y : Sta q, ∑ w : W q, if Val y.1 y.2 w ∧ en w y.2 ≤ d then A (d - en w y.2) y else 0

lemma has_tot {q : ℕ} {A : ℕ → Sta q → PowerSeries ℚ} (hA : Rec A) (d : ℕ) :
    Has d (tot A (d + 1))
      (∑ y : Sta q, ∑ w : W q, if Val y.1 y.2 w ∧ en w y.2 = 1 then al d y else 0)
      (∑ y : Sta q, ∑ w : W q, ((if Val y.1 y.2 w ∧ en w y.2 = 1 then be d y else 0) +
        (if Val y.1 y.2 w ∧ en w y.2 = 2 then al (d - 1) y else 0))) := by
  refine has_sum _ fun y => has_sum _ fun w => ?_
  by_cases hv : Val y.1 y.2 w
  · have := has_term y (fun k _ => has_A hA k y ⟨_, hv⟩) (d := d) _ (en_pos hv)
    simpa [hv] using this
  · simpa [hv] using has_zero d

lemma cs_inj {q : ℕ} : Function.Injective (cs q) := fun _ _ h => congrFun h 0
lemma cw_inj {q : ℕ} (hq : 1 ≤ q) : Function.Injective (cw q) := fun _ _ h => congrFun h ⟨0, by omega⟩

lemma sum_un {q : ℕ} (f : Sta q → ℚ) (hf : ∀ y, ¬ Un y → f y = 0) :
    ∑ y, f y = ∑ w, ∑ a, f (w, cs q a) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.sum_image (s := univ) (g := cs q) (f := fun s => f (w, s)) (fun _ _ _ _ h => cs_inj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro s _ hs
  apply hf
  rintro ⟨a, ha⟩
  exact hs (by simp only [mem_image, mem_univ, true_and]; exact ⟨a, ha.symm⟩)

lemma sum_mono {q : ℕ} (hq : 1 ≤ q) (f : W q → Bool → ℚ) :
    ∑ w, ∑ a, (if ka w a = 1 ∧ ka w (!a) = 1 then f w a else 0) = ∑ c, ∑ a, f (cw q c) a := by
  have : ∑ c, ∑ a, f (cw q c) a =
      ∑ c, (fun w => ∑ a, (if ka w a = 1 ∧ ka w (!a) = 1 then f w a else 0)) (cw q c) := by
    simp [ka_cw hq]
  rw [this, ← Finset.sum_image (s := univ) (g := cw q)
    (f := fun w => ∑ a, (if ka w a = 1 ∧ ka w (!a) = 1 then f w a else 0)) (fun _ _ _ _ h => cw_inj hq h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro w _ hs
  apply Finset.sum_eq_zero
  intro a _
  apply if_neg
  rintro ⟨h1, h2⟩
  obtain ⟨c, rfl⟩ := mono_of hq h1 h2
  exact hs (Finset.mem_image_of_mem _ (Finset.mem_univ c))

lemma T_un {q : ℕ} (k : ℕ) (w w' : W q) (a a' : Bool) :
    T k (w', cs q a') (w, cs q a) ↔ w' = w ∧ a' = (!a) ∧ ka w a = k := by
  unfold T
  simp only [val_cs, ne_eq, cs_inj.eq_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have : a' = !a := by revert h2; cases a <;> cases a' <;> simp
    subst this
    rw [cost_cs] at h3
    exact ⟨h1.symm, rfl, h3⟩
  · rintro ⟨rfl, rfl, h⟩
    exact ⟨rfl, by simp, by rw [cost_cs]; exact h⟩

lemma sum_T {q : ℕ} (k : ℕ) (w : W q) (a : Bool) (f : Sta q → ℚ) :
    ∑ y, (if T k y (w, cs q a) then f y else 0) = (if ka w a = k then f (w, cs q (!a)) else 0) +
      ∑ y, (if ¬ Un y ∧ T k y (w, cs q a) then f y else 0) := by
  have h1 : ∑ y, (if T k y (w, cs q a) then f y else 0) =
      ∑ y, (if Un y ∧ T k y (w, cs q a) then f y else 0) +
      ∑ y, (if ¬ Un y ∧ T k y (w, cs q a) then f y else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : Un y <;> simp [h]
  rw [h1, sum_un _ (fun y hy => by simp [hy])]
  congr 1
  have hu : ∀ (w' : W q) (a' : Bool), Un (w', cs q a') := fun _ a' => ⟨a', rfl⟩
  simp only [hu, true_and, T_un]
  rw [Finset.sum_eq_single w, Finset.sum_eq_single (!a)]
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma un_cs {q : ℕ} (w : W q) (a : Bool) : Un (w, cs q a) := ⟨a, rfl⟩

lemma al_non {q : ℕ} (d : ℕ) (x : Sta q) (h : ¬ Un x) : al d x = 0 := by
  cases d <;> simp [al, h]

lemma al_un {q : ℕ} (d : ℕ) (w : W q) (a : Bool) : al (d + 1) (w, cs q a) =
    (if d = 0 ∧ ka w a = 1 then 1 else 0) + (if ka w a = 1 then al d (w, cs q (!a)) else 0) := by
  rw [al, if_pos (un_cs w a), sum_T]
  rw [Finset.sum_eq_zero (s := univ) (f := fun y => if ¬ Un y ∧ T 1 y (w, cs q a) then al d y else 0)]
  · rw [show st (w, cs q a).1 (w, cs q a).2 = ka w a from rfl, add_zero]
  · intro y _
    split_ifs with h
    · exact al_non d y h.1
    · rfl

lemma al_one {q : ℕ} (w : W q) (a : Bool) : al 1 (w, cs q a) = if ka w a = 1 then 1 else 0 := by
  rw [al_un]; simp [al]

lemma al_two {q : ℕ} (d : ℕ) (w : W q) (a : Bool) : al (d + 2) (w, cs q a) =
    if ka w a = 1 ∧ ka w (!a) = 1 then 1 else 0 := by
  induction d generalizing a with
  | zero => rw [al_un, al_one]; by_cases h : ka w a = 1 <;> simp [h]
  | succ d ih =>
    rw [al_un, ih]
    by_cases h : ka w a = 1 <;> simp [h]

lemma al_cw {q : ℕ} (hq : 1 ≤ q) (d : ℕ) (c a : Bool) : al (d + 1) (cw q c, cs q a) = 1 := by
  cases d with
  | zero => rw [al_one]; simp [ka_cw hq]
  | succ d => rw [al_two]; simp [ka_cw hq]

def R {q : ℕ} (d : ℕ) (w : W q) (a : Bool) : ℚ :=
  ∑ y, (if ¬ Un y ∧ T 1 y (w, cs q a) then be d y else 0)

lemma be_un {q : ℕ} (d : ℕ) (w : W q) (a : Bool) : be (d + 2) (w, cs q a) =
    (if d = 0 ∧ ka w a = 2 then 1 else 0) + (if ka w a = 1 then be (d + 1) (w, cs q (!a)) else 0)
      + R (d + 1) w a + (if ka w a = 2 then al d (w, cs q (!a)) else 0)
      - (if ka w a = 1 then al (d + 1) (w, cs q (!a)) else 0) := by
  have hz : ∀ k e, ∑ y, (if ¬ Un y ∧ T k y (w, cs q a) then al e y else 0) = 0 := by
    intro k e
    apply Finset.sum_eq_zero
    intro y _
    split_ifs with h
    · exact al_non e y h.1
    · rfl
  rw [be, if_pos (un_cs w a), Finset.sum_add_distrib, sum_T, sum_T, sum_T, hz, hz]
  rw [show st (w, cs q a).1 (w, cs q a).2 = ka w a from rfl]
  unfold R
  ring

lemma be_non {q : ℕ} (d : ℕ) (y : Sta q) (hy : ¬ Un y) : be (d + 2) y =
    ∑ a, (if cost y.1 (cs q a) y.2 = 1 then al (d + 1) (y.1, cs q a) else 0) := by
  rw [be, if_neg hy, sum_un _ (fun z hz => by simp [al_non _ z hz])]
  rw [Finset.sum_eq_single y.1]
  · apply Finset.sum_congr rfl
    intro a _
    have : cs q a ≠ y.2 := fun h => hy ⟨a, h.symm⟩
    simp [T, val_cs, this]
  · intro w _ hw
    apply Finset.sum_eq_zero
    intro a _
    apply if_neg
    rintro ⟨h, _⟩
    exact hw ((val_cs _ _ _).1 h).symm
  · simp

lemma R_one {q : ℕ} (w : W q) (a : Bool) : R 1 w a = 0 := by
  apply Finset.sum_eq_zero
  intro y _
  split_ifs with h
  · have := st_two h.2.1 (fun a ha => h.1 ⟨a, ha⟩)
    rw [be, if_neg h.1, if_neg (by omega)]
  · rfl

lemma R_three {q : ℕ} (hq : 2 ≤ q) (d : ℕ) (c a : Bool) : R (d + 3) (cw q c) a = 0 := by
  apply Finset.sum_eq_zero
  intro y _
  split_ifs with h
  · rw [be_non _ _ h.1]
    apply Finset.sum_eq_zero
    intro b _
    rw [al_two]
    split_ifs with h1 h2
    · exfalso
      obtain ⟨c', hc'⟩ := mono_of (by omega) h2.1 h2.2
      have hv := h.2.1
      rw [hc'] at hv
      exact h.1 (no_mono hq hv)
    · rfl
    · rfl
  · rfl

lemma reorder {q : ℕ} (G : (((W q × Bool) × S q) × (W q × Bool)) → ℚ) :
    ∑ p, G p = ∑ w, ∑ a, ∑ y : Sta q, ∑ a', G (((y.1, a'), y.2), (w, a)) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro w _
  apply Finset.sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro w0 _
  rw [Finset.sum_comm]

lemma sum_R2 {q : ℕ} (hq : 2 ≤ q) : ∑ c, ∑ a, R 2 (cw q c) a = 8 := by
  rw [← sum_mono (by omega) (fun w a => R 2 w a)]
  have : ((Q1 q).card : ℚ) = 8 := by rw [card_Q1 hq]; norm_num
  rw [← this, Q1, Finset.card_filter, Nat.cast_sum, reorder]
  apply Finset.sum_congr rfl; intro w _
  apply Finset.sum_congr rfl; intro a _
  unfold R
  by_cases hk : ka w a = 1 ∧ ka w (!a) = 1
  · rw [if_pos hk]
    apply Finset.sum_congr rfl; intro y _
    by_cases h : ¬ Un y ∧ T 1 y (w, cs q a)
    · rw [if_pos h, be_non 0 y h.1]
      apply Finset.sum_congr rfl; intro b _
      have h1 : ∀ a, y.2 ≠ cs q a := fun a ha => h.1 ⟨a, ha⟩
      rw [al_one]
      simp only [hk.1, hk.2, h1, h.2.1, h.2.2.2, ne_eq, not_false_iff, implies_true, true_and, and_true,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      by_cases h3 : ka y.1 b = 1 <;> simp [h3]
    · rw [if_neg h]
      symm; apply Finset.sum_eq_zero; intro b _
      rw [if_neg, Nat.cast_zero]
      rintro ⟨_, h2, _, h4, h5, _⟩
      exact h ⟨fun ⟨a, ha⟩ => h2 a ha, h4, h2 a, h5⟩
  · rw [if_neg hk]
    symm; apply Finset.sum_eq_zero; intro y _
    apply Finset.sum_eq_zero; intro b _
    rw [if_neg, Nat.cast_zero]
    rintro ⟨_, _, _, _, _, h6, h7⟩
    exact hk ⟨h7, h6⟩

lemma sum_R3 {q : ℕ} (hq : 2 ≤ q) (d : ℕ) :
    ∑ w : W q, ∑ a, (if ka w (!a) = 1 then R (d + 3) w a else 0) = 8 := by
  have : ((Q2 q).card : ℚ) = 8 := by rw [card_Q2 hq]; norm_num
  rw [← this, Q2, Finset.card_filter, Nat.cast_sum, reorder]
  apply Finset.sum_congr rfl; intro w _
  apply Finset.sum_congr rfl; intro a _
  unfold R
  by_cases hk : ka w (!a) = 1
  · rw [if_pos hk]
    apply Finset.sum_congr rfl; intro y _
    by_cases h : ¬ Un y ∧ T 1 y (w, cs q a)
    · rw [if_pos h, be_non _ y h.1]
      apply Finset.sum_congr rfl; intro b _
      have h1 : ∀ a, y.2 ≠ cs q a := fun a ha => h.1 ⟨a, ha⟩
      rw [al_two]
      simp only [hk, h1, h.2.1, h.2.2.2, ne_eq, not_false_iff, implies_true, true_and, and_true,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      by_cases h3 : ka y.1 b = 1 <;> by_cases h4 : ka y.1 (!b) = 1 <;> simp [h3, h4]
    · rw [if_neg h]
      symm; apply Finset.sum_eq_zero; intro b _
      rw [if_neg, Nat.cast_zero]
      rintro ⟨_, _, h2, _, h4, h5, _⟩
      exact h ⟨fun ⟨a, ha⟩ => h2 a ha, h4, h2 a, h5⟩
  · rw [if_neg hk]
    symm; apply Finset.sum_eq_zero; intro y _
    apply Finset.sum_eq_zero; intro b _
    rw [if_neg, Nat.cast_zero]
    rintro ⟨_, _, _, _, _, _, h7⟩
    exact hk h7

lemma be_cw {q : ℕ} (hq : 1 ≤ q) (d : ℕ) (c a : Bool) : be (d + 2) (cw q c, cs q a) =
    be (d + 1) (cw q c, cs q (!a)) + R (d + 1) (cw q c) a - 1 := by
  rw [be_un, al_cw hq]; simp [ka_cw hq]

lemma smono_step {q : ℕ} (hq : 1 ≤ q) (d : ℕ) :
    ∑ c, ∑ a, be (d + 2) (cw q c, cs q a) =
      ∑ c, ∑ a, be (d + 1) (cw q c, cs q a) + ∑ c, ∑ a, R (d + 1) (cw q c) a - 4 := by
  simp only [be_cw hq, Fintype.sum_bool, Bool.not_true, Bool.not_false]
  ring

lemma smono {q : ℕ} (hq : 2 ≤ q) (d : ℕ) :
    ∑ c, ∑ a, be (d + 3) (cw q c, cs q a) = -4 * (d : ℚ) := by
  induction d with
  | zero =>
    rw [smono_step (by omega) 1, sum_R2 hq, smono_step (by omega) 0]
    have : ∀ c a, be 1 (cw q c, cs q a) = 0 := fun c a => by rw [be, if_pos (un_cs _ _)]
    simp only [zero_add, this, R_one]
    norm_num
  | succ d ih =>
    rw [show d + 1 + 3 = (d + 2) + 2 by ring, smono_step (by omega) (d + 2), ih]
    simp only [R_three hq]
    push_cast; simp; ring

lemma tot_lead {q : ℕ} (hq : 2 ≤ q) (d : ℕ) :
    (∑ y : Sta q, ∑ w : W q, if Val y.1 y.2 w ∧ en w y.2 = 1 then al (d + 4) y else 0) = 4 := by
  rw [sum_un _ (fun y hy => by simp [al_non _ y hy])]
  have : ∀ (w : W q) (a : Bool), (∑ w' : W q, if Val w (cs q a) w' ∧ en w' (cs q a) = 1
      then al (d + 4) (w, cs q a) else 0) = if ka w a = 1 ∧ ka w (!a) = 1 then 1 else 0 := by
    intro w a
    rw [Finset.sum_eq_single w]
    · rw [al_two, en_cs]; simp only [val_cs, true_and]
      by_cases h : ka w (!a) = 1 <;> simp [h]
    · intro b _ hb; simp [val_cs, hb]
    · simp
  simp only [this]
  rw [sum_mono (by omega) (fun _ _ => 1)]
  norm_num

lemma tot_second {q : ℕ} (hq : 2 ≤ q) (d : ℕ) :
    (∑ y : Sta q, ∑ w : W q, ((if Val y.1 y.2 w ∧ en w y.2 = 1 then be (d + 4) y else 0) +
        (if Val y.1 y.2 w ∧ en w y.2 = 2 then al (d + 4 - 1) y else 0))) = 4 - 4 * (d : ℚ) := by
  rw [sum_un]
  · have : ∀ (w : W q) (a : Bool), (∑ w' : W q, ((if Val w (cs q a) w' ∧ en w' (cs q a) = 1
        then be (d + 4) (w, cs q a) else 0) + (if Val w (cs q a) w' ∧ en w' (cs q a) = 2
        then al (d + 4 - 1) (w, cs q a) else 0))) =
        (if ka w a = 1 ∧ ka w (!a) = 1 then be (d + 4) (w, cs q a) - R (d + 3) w a else 0) +
          (if ka w (!a) = 1 then R (d + 3) w a else 0) := by
      intro w a
      rw [Finset.sum_eq_single w]
      · rw [show d + 4 - 1 = (d + 1) + 2 by omega, al_two, en_cs]; simp only [val_cs, true_and]
        by_cases h : ka w (!a) = 1
        · by_cases h' : ka w a = 1
          · simp [h, h']
          · rw [be_un, al_two]; simp [h, h']
        · simp [h]
      · intro b _ hb; simp [val_cs, hb]
      · simp
    simp only [this, Finset.sum_add_distrib]
    rw [sum_R3 hq, sum_mono (by omega) (fun w a => be (d + 4) (w, cs q a) - R (d + 3) w a)]
    simp only [R_three hq, sub_zero]
    rw [show d + 4 = (d + 1) + 3 by ring, smono hq]
    push_cast; ring
  · intro y hy
    apply Finset.sum_eq_zero
    intro w _
    rw [al_non _ y hy, if_neg]
    · simp
    · rintro ⟨h1, h2⟩
      have := en_two h1 (fun a ha => hy ⟨a, ha⟩)
      omega

/-- the Laurent data of `X^2 * tot`, with `d = e + 5` -/
lemma has_final {q : ℕ} (hq : 2 ≤ q) {A : ℕ → Sta q → PowerSeries ℚ} (hA : Rec A) (e : ℕ) :
    Has (e + 4) (PowerSeries.X * (PowerSeries.X * tot A (e + 5))) 4 (-4 * ((e : ℚ) + 1)) := by
  have h := has_tot hA (e + 4)
  rw [tot_lead hq, tot_second hq] at h
  have h2 := has_X (has_X h)
  convert h2 using 1
  ring

/-- profiles of all columns, and steps between consecutive columns -/
abbrev Dat (q k : ℕ) := (Fin (k + 2) → W q) × (Fin (k + 1) → S q)

def toMV {q k : ℕ} (p : Dat q k) : MV (q + 1) (k + 2) := fun c =>
  match c with
  | Sum.inl (i, j) => p.1 j i
  | Sum.inr (i, j) => if i.val % 2 = 0 then p.2 j i else !(p.2 j i)

def ofMV {q k : ℕ} (μ : MV (q + 1) (k + 2)) : Dat q k :=
  (fun j i => μ (Sum.inl (i, j)), fun j i => if i.val % 2 = 0 then μ (Sum.inr (i, j)) else !(μ (Sum.inr (i, j))))

def eqMV (q k : ℕ) : Dat q k ≃ MV (q + 1) (k + 2) where
  toFun := toMV
  invFun := ofMV
  left_inv := by
    rintro ⟨w, s⟩
    refine Prod.ext rfl ?_
    funext j i
    simp only [ofMV, toMV]
    split_ifs <;> simp
  right_inv := by
    intro μ
    funext c
    rcases c with ⟨i, j⟩ | ⟨i, j⟩
    · rfl
    · simp only [ofMV, toMV]
      split_ifs <;> simp

def Good {q k : ℕ} (p : Dat q k) : Prop := ∀ j : Fin (k + 1), Val (p.1 j.castSucc) (p.2 j) (p.1 j.succ)
instance {q k : ℕ} (p : Dat q k) : Decidable (Good p) := by unfold Good; infer_instance

def num {q k : ℕ} (p : Dat q k) : ℕ :=
  st (p.1 0) (p.2 0) + ∑ j : Fin k, cost (p.1 j.succ.castSucc) (p.2 j.castSucc) (p.2 j.succ) +
    en (p.1 (Fin.last _)) (p.2 (Fin.last _))

lemma bl0 : ∀ p l r u d : Bool,
    (((l.toNat + r.toNat + (if p then u else !u).toNat + (if p then !d else d).toNat = 1 ∨
      l.toNat + r.toNat + (if p then u else !u).toNat + (if p then !d else d).toNat = 3) ∧
      ¬ ((if p then u else !u) = (if p then r else l) ∧ (if p then r else l) = (if p then !d else d))) ↔
    ((u = d ∧ r = l) ∨ (u ≠ d ∧ l = u ∧ r = d))) := by decide

lemma parity_succ (i : ℕ) (b : Bool) :
    (if (i + 1) % 2 = 0 then b else !b) = (if i % 2 = 0 then !b else b) := by
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg (by omega)]

lemma good_iff {q k : ℕ} (p : Dat q k) : LocallyFlatFoldable (toMV p) ↔ Good p := by
  unfold LocallyFlatFoldable Good Val
  rw [forall_comm]
  refine forall_congr' fun j => forall_congr' fun e => ?_
  have hl : toMV p (left e j) = p.1 j.castSucc e := rfl
  have hr : toMV p (right e j) = p.1 j.succ e := rfl
  have hu : toMV p (up e j) = if e.val % 2 = 0 then p.2 j e.castSucc else !(p.2 j e.castSucc) := rfl
  have hd : toMV p (down e j) = if e.val % 2 = 0 then !(p.2 j e.succ) else (p.2 j e.succ) :=
    parity_succ e.val (p.2 j e.succ)
  have ha : toMV p (acute e j) = if e.val % 2 = 0 then p.1 j.succ e else p.1 j.castSucc e := by
    unfold acute
    split_ifs
    · exact hr
    · exact hl
  unfold FlatFoldableAt
  rw [ha, hl, hr, hu, hd]
  have := bl0 (decide (e.val % 2 = 0)) (p.1 j.castSucc e) (p.1 j.succ e) (p.2 j e.castSucc) (p.2 j e.succ)
  simp only [decide_eq_true_eq] at this
  exact this

lemma bl1 : ∀ p a1 a2 b1 b2 l r u d : Bool, (a1 && a2) = false → (b1 && b2) = false →
    ((u = d ∧ r = l) ∨ (u ≠ d ∧ l = u ∧ r = d)) →
    ((((xor (b1 && (a1 || a2)) l).toNat + (xor (b2 && (a1 || a2)) r).toNat +
        (xor (a1 && (b1 || b2)) (if p then u else !u)).toNat +
        (xor (a2 && (b1 || b2)) (if p then !d else d)).toNat = 1 ∨
      (xor (b1 && (a1 || a2)) l).toNat + (xor (b2 && (a1 || a2)) r).toNat +
        (xor (a1 && (b1 || b2)) (if p then u else !u)).toNat +
        (xor (a2 && (b1 || b2)) (if p then !d else d)).toNat = 3) ∧
      ¬ ((xor (a1 && (b1 || b2)) (if p then u else !u)) =
          (if p then (xor (b2 && (a1 || a2)) r) else (xor (b1 && (a1 || a2)) l)) ∧
        (if p then (xor (b2 && (a1 || a2)) r) else (xor (b1 && (a1 || a2)) l)) =
          (xor (a2 && (b1 || b2)) (if p then !d else d)))) ↔
    ((a1 = true → b1 = true → l = u) ∧ (a1 = true → b2 = true → r = !u) ∧
      (a2 = true → b1 = true → l = !d) ∧ (a2 = true → b2 = true → r = d))) := by
  intro p a1 a2 b1 b2 l r u d
  cases p <;> cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases l <;> cases r <;>
    cases u <;> cases d <;> decide

/-- the face `(i, c)` is a local extremum -/
def Leg {q k : ℕ} (p : Dat q k) (i : Fin (q + 1)) (c : Fin (k + 2)) : Prop :=
  ∀ (e : Fin q) (j : Fin (k + 1)),
    (i = e.castSucc → c = j.castSucc → p.1 c e = p.2 j i) ∧
    (i = e.castSucc → c = j.succ → p.1 c e = !(p.2 j i)) ∧
    (i = e.succ → c = j.castSucc → p.1 c e = !(p.2 j i)) ∧
    (i = e.succ → c = j.succ → p.1 c e = p.2 j i)

lemma flip_val {m n : ℕ} (μ : MV m n) (f : Face m n) (c : Crease m n) (b : Bool)
    (h : Borders c f ↔ b = true) : flip μ f c = xor b (μ c) := by
  unfold OMA.S_miura_subleading_laurent.flip
  by_cases hb : Borders c f
  · rw [if_pos hb, h.1 hb]; simp
  · rw [if_neg hb]
    have : b = false := by cases b <;> simp_all
    rw [this]; simp

lemma leg_iff {q k : ℕ} (p : Dat q k) (hp : Good p) (i : Fin (q + 1)) (c : Fin (k + 2)) :
    LocallyFlatFoldable (flip (toMV p) (i, c)) ↔ Leg p i c := by
  unfold LocallyFlatFoldable Leg
  refine forall_congr' fun e => forall_congr' fun j => ?_
  have hl : flip (toMV p) (i, c) (left e j) =
      xor (decide (c = j.castSucc) && (decide (i = e.castSucc) || decide (i = e.succ))) (p.1 j.castSucc e) := by
    refine flip_val _ _ _ _ ?_
    simp only [left, Borders, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
  have hr : flip (toMV p) (i, c) (right e j) =
      xor (decide (c = j.succ) && (decide (i = e.castSucc) || decide (i = e.succ))) (p.1 j.succ e) := by
    refine flip_val _ _ _ _ ?_
    simp only [right, Borders, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
  have hu : flip (toMV p) (i, c) (up e j) =
      xor (decide (i = e.castSucc) && (decide (c = j.castSucc) || decide (c = j.succ)))
        (if e.val % 2 = 0 then p.2 j e.castSucc else !(p.2 j e.castSucc)) := by
    refine flip_val _ _ _ _ ?_
    simp only [up, Borders, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
  have hd : flip (toMV p) (i, c) (down e j) =
      xor (decide (i = e.succ) && (decide (c = j.castSucc) || decide (c = j.succ)))
        (if e.val % 2 = 0 then !(p.2 j e.succ) else (p.2 j e.succ)) := by
    rw [← parity_succ e.val (p.2 j e.succ)]
    refine flip_val _ _ _ _ ?_
    simp only [down, Borders, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff,
      Fin.val_castSucc, Fin.val_succ]
  have ha : flip (toMV p) (i, c) (acute e j) = if e.val % 2 = 0
      then flip (toMV p) (i, c) (right e j) else flip (toMV p) (i, c) (left e j) := by
    unfold acute; split_ifs <;> rfl
  unfold FlatFoldableAt
  rw [ha, hl, hr, hu, hd]
  have := bl1 (decide (e.val % 2 = 0)) (decide (i = e.castSucc)) (decide (i = e.succ))
    (decide (c = j.castSucc)) (decide (c = j.succ))
    (p.1 j.castSucc e) (p.1 j.succ e) (p.2 j e.castSucc) (p.2 j e.succ)
    (by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, Fin.ext_iff, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ]; omega)
    (by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not, Fin.ext_iff, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_succ]; omega) (hp j e)
  simp only [decide_eq_true_eq] at this
  refine this.trans ?_
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)) <;>
  · refine forall_congr' fun h1 => forall_congr' fun h2 => ?_
    rw [h1, h2]

lemma leg_first {q k : ℕ} (p : Dat q k) (i : Fin (q + 1)) :
    Leg p i 0 ↔ Ext (p.1 0) i (p.2 0 i) := by
  constructor
  · intro h
    exact ⟨fun e he => (h e 0).1 he.symm rfl, fun e he => (h e 0).2.2.1 he.symm rfl⟩
  · rintro ⟨h1, h2⟩ e j
    refine ⟨fun a b => ?_, fun a b => absurd b.symm (Fin.succ_ne_zero j), fun a b => ?_,
      fun a b => absurd b.symm (Fin.succ_ne_zero j)⟩
    · have : j = 0 := by apply Fin.castSucc_injective; rw [← b]; rfl
      rw [this]; exact h1 e a.symm
    · have : j = 0 := by apply Fin.castSucc_injective; rw [← b]; rfl
      rw [this]; exact h2 e a.symm

lemma leg_last {q k : ℕ} (p : Dat q k) (i : Fin (q + 1)) :
    Leg p i (Fin.last _) ↔ Ext (p.1 (Fin.last _)) i (!(p.2 (Fin.last _) i)) := by
  constructor
  · intro h
    exact ⟨fun e he => (h e (Fin.last _)).2.1 he.symm rfl,
      fun e he => by rw [(h e (Fin.last _)).2.2.2 he.symm rfl]; simp⟩
  · rintro ⟨h1, h2⟩ e j
    refine ⟨fun a b => absurd b.symm (Fin.castSucc_lt_last j).ne, fun a b => ?_,
      fun a b => absurd b.symm (Fin.castSucc_lt_last j).ne, fun a b => ?_⟩
    · have : j = Fin.last _ := by apply Fin.succ_injective; rw [← b]; rfl
      rw [this]; exact h1 e a.symm
    · have : j = Fin.last _ := by apply Fin.succ_injective; rw [← b]; rfl
      rw [this, h2 e a.symm]; simp

lemma leg_mid {q k : ℕ} (hq : 1 ≤ q) (p : Dat q k) (i : Fin (q + 1)) (j : Fin k) :
    Leg p i j.castSucc.succ ↔
      (p.2 j.castSucc i ≠ p.2 j.succ i ∧ Ext (p.1 j.succ.castSucc) i (p.2 j.succ i)) := by
  have hc : j.castSucc.succ = j.succ.castSucc := rfl
  constructor
  · intro h
    refine ⟨?_, fun e he => (h e j.succ).1 he.symm rfl, fun e he => (h e j.succ).2.2.1 he.symm rfl⟩
    by_cases hi : i.val < q
    · have h1 := (h ⟨i.val, hi⟩ j.succ).1 rfl rfl
      have h2 := (h ⟨i.val, hi⟩ j.castSucc).2.1 rfl rfl
      rw [h1] at h2; rw [h2]; simp
    · have hi2 := i.2
      have he : i = (⟨i.val - 1, by omega⟩ : Fin q).succ := by
        rw [Fin.ext_iff, Fin.val_succ]; simp only; omega
      have h1 := (h ⟨i.val - 1, by omega⟩ j.succ).2.2.1 he rfl
      have h2 := (h ⟨i.val - 1, by omega⟩ j.castSucc).2.2.2 he rfl
      rw [h1] at h2; rw [← h2]; simp
  · rintro ⟨h0, h1, h2⟩ e j'
    have h0' : p.2 j.succ i = !(p.2 j.castSucc i) := by
      revert h0; cases p.2 j.succ i <;> cases p.2 j.castSucc i <;> simp
    refine ⟨fun a b => ?_, fun a b => ?_, fun a b => ?_, fun a b => ?_⟩
    · have : j' = j.succ := (Fin.castSucc_injective _ (hc.symm.trans b)).symm
      rw [this]; exact h1 e a.symm
    · have : j' = j.castSucc := (Fin.succ_injective _ b).symm
      rw [this, ← h0']; exact h1 e a.symm
    · have : j' = j.succ := (Fin.castSucc_injective _ (hc.symm.trans b)).symm
      rw [this]; exact h2 e a.symm
    · have : j' = j.castSucc := (Fin.succ_injective _ b).symm
      have h3 := h2 e a.symm
      rw [h0', Bool.not_not] at h3
      rw [this]; exact h3

lemma legal_eq {q k : ℕ} (hq : 1 ≤ q) (p : Dat q k) (hp : Good p) : legalFlips (toMV p) = num p := by
  classical
  unfold legalFlips
  have h1 : (univ.filter fun f : Face (q + 1) (k + 2) => LocallyFlatFoldable (OMA.S_miura_subleading_laurent.flip (toMV p) f)).card =
      ∑ c : Fin (k + 2), (univ.filter fun i : Fin (q + 1) => Leg p i c).card := by
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [leg_iff p hp]
  have h2 : (univ.filter fun i : Fin (q + 1) => Leg p i 0).card = st (p.1 0) (p.2 0) := by
    unfold st; congr 1; ext i; simp only [mem_filter, mem_univ, true_and, leg_first]
  have h3 : (univ.filter fun i : Fin (q + 1) => Leg p i (Fin.last _)).card =
      en (p.1 (Fin.last _)) (p.2 (Fin.last _)) := by
    unfold en; congr 1; ext i; simp only [mem_filter, mem_univ, true_and, leg_last]
  have h4 : ∀ j : Fin k, (univ.filter fun i : Fin (q + 1) => Leg p i j.castSucc.succ).card =
      cost (p.1 j.succ.castSucc) (p.2 j.castSucc) (p.2 j.succ) := by
    intro j
    unfold cost; congr 1; ext i; simp only [mem_filter, mem_univ, true_and, leg_mid hq]
  refine Eq.trans ?_ (h1.trans ?_)
  · congr
  · rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, h2, Fin.succ_last, h3]
    simp only [h4]
    unfold num; ring

lemma E_eq {q k d : ℕ} (hq : 1 ≤ q) : E d (q + 1) (k + 2) =
    (univ.filter fun p : Dat q k => Good p ∧ num p = d).card := by
  classical
  unfold E
  symm
  refine Finset.card_equiv (eqMV q k) fun p => ?_
  simp only [mem_filter, mem_univ, true_and]
  change _ ↔ LocallyFlatFoldable (toMV p) ∧ legalFlips (toMV p) = d
  rw [good_iff]
  exact and_congr_right fun h => by rw [legal_eq hq p h]

/-- weight of one transition -/
noncomputable def K {q : ℕ} (y x : Sta q) : Polynomial ℚ :=
  if Val y.1 y.2 x.1 then Polynomial.X ^ cost x.1 y.2 x.2 else 0

/-- generating polynomial, by cost, of the partial paths with `k` transitions ending at a state -/
noncomputable def pre {q : ℕ} : ℕ → Sta q → Polynomial ℚ
  | 0, x => Polynomial.X ^ st x.1 x.2
  | k + 1, x => ∑ y, K y x * pre k y

noncomputable def AA {q : ℕ} (d : ℕ) (x : Sta q) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (pre k x).coeff d

lemma coeff_ite {P : Prop} [Decidable P] (c d : ℕ) (f : Polynomial ℚ) :
    ((if P then Polynomial.X ^ c else 0) * f).coeff d = if P ∧ c ≤ d then f.coeff (d - c) else 0 := by
  by_cases h : P
  · simp only [h, if_true, true_and, Polynomial.coeff_X_pow_mul']
  · simp [h]

lemma rec_AA {q : ℕ} : Rec (AA (q := q)) := by
  intro d x
  ext k
  cases k with
  | zero =>
    simp only [AA, PowerSeries.coeff_mk, pre, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
      Polynomial.coeff_X_pow, PowerSeries.coeff_C, if_true, eq_comm]
  | succ k =>
    simp only [AA, PowerSeries.coeff_mk, pre, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C, Nat.succ_ne_zero, if_false, zero_add, Polynomial.finsetSum_coeff, map_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [K, coeff_ite]
    split_ifs <;> simp

lemma path_sum {q : ℕ} (k : ℕ) : ∀ g : Sta q → Polynomial ℚ,
    ∑ σ : Fin (k + 1) → Sta q, Polynomial.X ^ st (σ 0).1 (σ 0).2 *
      (∏ i : Fin k, K (σ i.castSucc) (σ i.succ)) * g (σ (Fin.last k)) = ∑ x, pre k x * g x := by
  induction k with
  | zero =>
    intro g
    rw [← (Equiv.funUnique (Fin 1) (Sta q)).symm.sum_comp]
    simp [pre]
  | succ k ih =>
    intro g
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 2) => Sta q)).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    have h := ih (fun y => K y x * g x)
    simp only [pre]
    rw [Finset.sum_mul]
    have h' : ∀ y, K y x * pre k y * g x = pre k y * (K y x * g x) := fun y => by ring
    simp only [h']
    rw [← h]
    apply Finset.sum_congr rfl
    intro τ _
    rw [Fin.prod_univ_castSucc]
    have e1 : ∀ i : Fin (k + 1), (Fin.snocEquiv (fun _ : Fin (k + 2) => Sta q)) (x, τ) i.castSucc = τ i := by
      intro i; exact Fin.snoc_castSucc (α := fun _ => Sta q) x τ i
    have e2 : (Fin.snocEquiv (fun _ : Fin (k + 2) => Sta q)) (x, τ) (Fin.last (k + 1)) = x :=
      Fin.snoc_last (α := fun _ => Sta q) x τ
    have e3 : (Fin.snocEquiv (fun _ : Fin (k + 2) => Sta q)) (x, τ) 0 = τ 0 := e1 0
    have e4 : ∀ i : Fin k, (Fin.snocEquiv (fun _ : Fin (k + 2) => Sta q)) (x, τ) i.castSucc.succ = τ i.succ :=
      fun i => e1 i.succ
    rw [Fin.succ_last, e2, e3, e1]
    simp only [e1, e4]
    ring

def eqDat (q k : ℕ) : (Fin (k + 1) → Sta q) × W q ≃ Dat q k where
  toFun x := (Fin.snoc (α := fun _ => W q) (fun j => (x.1 j).1) x.2, fun j => (x.1 j).2)
  invFun p := (fun j => (p.1 j.castSucc, p.2 j), p.1 (Fin.last _))
  left_inv := by
    rintro ⟨σ, w⟩
    refine Prod.ext ?_ ?_
    · funext j
      refine Prod.ext ?_ rfl
      exact Fin.snoc_castSucc (α := fun _ => W q) w (fun j => (σ j).1) j
    · exact Fin.snoc_last (α := fun _ => W q) w (fun j => (σ j).1)
  right_inv := by
    rintro ⟨w, s⟩
    refine Prod.ext ?_ rfl
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact Fin.snoc_last (α := fun _ => W q) (w (Fin.last _)) (fun j => w j.castSucc)
    · exact Fin.snoc_castSucc (α := fun _ => W q) (w (Fin.last _)) (fun j => w j.castSucc) i

lemma weight {q k : ℕ} (σ : Fin (k + 1) → Sta q) (w : W q) :
    (if Good (eqDat q k (σ, w)) then (Polynomial.X : Polynomial ℚ) ^ num (eqDat q k (σ, w)) else 0) =
      Polynomial.X ^ st (σ 0).1 (σ 0).2 * (∏ i : Fin k, K (σ i.castSucc) (σ i.succ)) *
        (if Val (σ (Fin.last k)).1 (σ (Fin.last k)).2 w
          then Polynomial.X ^ en w (σ (Fin.last k)).2 else 0) := by
  have e1 : ∀ i : Fin (k + 1), (eqDat q k (σ, w)).1 i.castSucc = (σ i).1 := fun i =>
    Fin.snoc_castSucc (α := fun _ => W q) w (fun j => (σ j).1) i
  have e2 : (eqDat q k (σ, w)).1 (Fin.last _) = w :=
    Fin.snoc_last (α := fun _ => W q) w (fun j => (σ j).1)
  have e3 : (eqDat q k (σ, w)).1 0 = (σ 0).1 := e1 0
  have e4 : ∀ i : Fin (k + 1), (eqDat q k (σ, w)).2 i = (σ i).2 := fun _ => rfl
  have e5 : ∀ i : Fin k, (eqDat q k (σ, w)).1 i.castSucc.succ = (σ i.succ).1 := fun i => e1 i.succ
  have hg : Good (eqDat q k (σ, w)) ↔ (∀ i : Fin k, Val (σ i.castSucc).1 (σ i.castSucc).2 (σ i.succ).1) ∧
      Val (σ (Fin.last k)).1 (σ (Fin.last k)).2 w := by
    unfold Good
    rw [Fin.forall_fin_succ']
    simp only [e1, e4, e5, Fin.succ_last, e2]
  have hn : num (eqDat q k (σ, w)) = st (σ 0).1 (σ 0).2 +
      ∑ j : Fin k, cost (σ j.succ).1 (σ j.castSucc).2 (σ j.succ).2 + en w (σ (Fin.last k)).2 := by
    unfold num
    simp only [e1, e4, e2, e3]
  unfold K
  rw [Fintype.prod_ite_zero, hn, Finset.prod_pow_eq_pow_sum]
  by_cases h1 : ∀ i : Fin k, Val (σ i.castSucc).1 (σ i.castSucc).2 (σ i.succ).1
  · by_cases h2 : Val (σ (Fin.last k)).1 (σ (Fin.last k)).2 w
    · rw [if_pos (hg.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, pow_add, pow_add]
    · rw [if_neg (fun h => h2 (hg.1 h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (hg.1 h).1), if_neg h1, mul_zero, zero_mul]

lemma E_coeff {q : ℕ} (hq : 1 ≤ q) (d k : ℕ) :
    (E d (q + 1) (k + 2) : ℚ) = PowerSeries.coeff k (tot (AA (q := q)) d) := by
  have h1 : (E d (q + 1) (k + 2) : ℚ) =
      (∑ p : Dat q k, if Good p then (Polynomial.X : Polynomial ℚ) ^ num p else 0).coeff d := by
    rw [E_eq hq, Finset.card_filter, Nat.cast_sum, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : Good p
    · simp [h, Polynomial.coeff_X_pow, eq_comm]
    · simp [h]
  have h2 := path_sum k (fun x : Sta q => ∑ w, if Val x.1 x.2 w then (Polynomial.X : Polynomial ℚ) ^ en w x.2 else 0)
  rw [h1, ← (eqDat q k).sum_comp, Fintype.sum_prod_type]
  simp only [weight, ← Finset.mul_sum]
  rw [h2]
  simp only [tot, map_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro w _
  rw [mul_comm, coeff_ite]
  split_ifs <;> simp [AA]

lemma genFun_eq {q : ℕ} (hq : 1 ≤ q) (d : ℕ) :
    genFun d (q + 1) = PowerSeries.X * (PowerSeries.X * tot (AA (q := q)) d) := by
  ext n
  unfold genFun
  rw [PowerSeries.coeff_mk]
  match n with
  | 0 => simp
  | 1 => rw [show (1:ℕ) = 0 + 1 by rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]; simp
  | k + 2 =>
    rw [show k + 2 = (k + 1) + 1 by rfl, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      if_pos (by omega), ← E_coeff hq]

open Filter Topology in
lemma choose_lim (r : ℕ) :
    Tendsto (fun n : ℕ => ((r + n).choose r : ℝ) / (n : ℝ) ^ r) atTop (𝓝 (1 / (r.factorial : ℝ))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : Tendsto (fun n : ℕ => (1 + ((r : ℝ) + 1) / (n : ℝ)) / ((r : ℝ) + 1)) atTop
        (𝓝 ((1 + 0) / ((r : ℝ) + 1))) :=
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)).div_const _
    have h2 := ih.mul h1
    have e : 1 / (r.factorial : ℝ) * ((1 + 0) / ((r : ℝ) + 1)) = 1 / ((r + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast
      have : (r.factorial : ℝ) ≠ 0 := by positivity
      have : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [e] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hr : (r : ℝ) + 1 ≠ 0 := by positivity
    have h3 := Nat.add_one_mul_choose_eq (r + n) r
    have h4 : ((r : ℝ) + n + 1) * ((r + n).choose r : ℝ) = ((r + 1 + n).choose (r + 1) : ℝ) * (r + 1) := by
      rw [show r + 1 + n = r + n + 1 by ring]
      exact_mod_cast h3
    have h5 : ((r + 1 + n).choose (r + 1) : ℝ) = ((r : ℝ) + n + 1) * ((r + n).choose r : ℝ) / (r + 1) := by
      rw [h4]; field_simp
    rw [h5]
    field_simp
    ring

lemma inv_pow_coeff (r n : ℕ) : PowerSeries.coeff n ((PowerSeries.mk (1 : ℕ → ℚ)) ^ (r + 1)) =
    ((r + n).choose r : ℚ) := by
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk]

lemma poly_bound (r : ℕ) (P : Polynomial ℚ) : ∃ B : ℚ, ∀ n : ℕ,
    |PowerSeries.coeff n ((PowerSeries.mk (1 : ℕ → ℚ)) ^ (r + 1) * (P : PowerSeries ℚ))| ≤
      B * ((r + n).choose r : ℚ) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨B, hB⟩ := hP; obtain ⟨C, hC⟩ := hQ
    refine ⟨B + C, fun n => ?_⟩
    rw [Polynomial.coe_add, mul_add, map_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hB n) (hC n))
  | monomial b a =>
    refine ⟨|a|, fun n => ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
      Polynomial.coe_C, ← mul_assoc, PowerSeries.coeff_mul_X_pow']
    split_ifs with h
    · rw [PowerSeries.coeff_mul_C, inv_pow_coeff, abs_mul, mul_comm, Nat.abs_cast]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg a)
      exact_mod_cast Nat.choose_le_choose r (by omega)
    · rw [abs_zero]; positivity

open Filter Topology in
lemma limit_of {e : ℕ} {f : PowerSeries ℚ} {c : ℚ} (h : Has (e + 4) f 4 c) :
    Tendsto (fun n : ℕ => (((PowerSeries.coeff n f : ℚ) : ℝ) - 4 * ((n + e + 3).choose (e + 3) : ℝ)) /
      (n : ℝ) ^ (e + 2)) atTop (𝓝 ((c : ℝ) / ((e + 2).factorial : ℝ))) := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨B, hB⟩ := poly_bound (e + 1) P
  set I : PowerSeries ℚ := PowerSeries.mk (1 : ℕ → ℚ) with hI
  have hI1 : I * (1 - PowerSeries.X) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one ℚ
  have hf : f = PowerSeries.C 4 * I ^ (e + 3 + 1) + PowerSeries.C c * I ^ (e + 2 + 1) +
      I ^ (e + 1 + 1) * (P : PowerSeries ℚ) := by
    have h1 : f = I ^ (e + 4) * ((1 - PowerSeries.X) ^ (e + 4) * f) := by
      rw [← mul_assoc, ← mul_pow, hI1, one_pow, one_mul]
    rw [h1, hP]
    calc _ = PowerSeries.C 4 * I ^ (e + 4) + PowerSeries.C c * I ^ (e + 3) * (I * (1 - PowerSeries.X)) +
          I ^ (e + 2) * (I * (1 - PowerSeries.X)) ^ 2 * (P : PowerSeries ℚ) := by ring
      _ = _ := by rw [hI1]; ring
  have hco : ∀ n, PowerSeries.coeff n f = 4 * ((e + 3 + n).choose (e + 3) : ℚ) +
      c * ((e + 2 + n).choose (e + 2) : ℚ) + PowerSeries.coeff n (I ^ (e + 1 + 1) * (P : PowerSeries ℚ)) := by
    intro n
    conv_lhs => rw [hf]
    rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, inv_pow_coeff, inv_pow_coeff]
  have hz : Tendsto (fun n : ℕ => ((PowerSeries.coeff n (I ^ (e + 1 + 1) * (P : PowerSeries ℚ)) : ℚ) : ℝ) /
      (n : ℝ) ^ (e + 2)) atTop (𝓝 0) := by
    have h1 := ((choose_lim (e + 1)).mul (tendsto_const_div_atTop_nhds_zero_nat (B : ℝ)))
    rw [mul_zero] at h1
    refine squeeze_zero_norm (fun n => ?_) h1
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ) ^ (e + 2)),
      div_mul_div_comm, ← pow_succ]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [mul_comm (((e + 1 + n).choose (e + 1) : ℕ) : ℝ)]
    exact_mod_cast hB n
  have hm := ((choose_lim (e + 2)).const_mul (c : ℝ)).add hz
  rw [add_zero, mul_one_div] at hm
  refine hm.congr fun n => ?_
  rw [hco, show n + e + 3 = e + 3 + n by ring]
  push_cast
  ring

end OMA.Aux

open OMA.Aux in
open Filter Topology in
private theorem expansion_and_limit (d m : ℕ) (hd : 5 ≤ d) (hm : 3 ≤ m) :
    (∃ P : Polynomial ℚ,
      (1 - PowerSeries.X) ^ (d - 1) * genFun d m =
        PowerSeries.C (4 : ℚ) + PowerSeries.C (-4 * ((d : ℚ) - 4)) * (1 - PowerSeries.X)
          + (1 - PowerSeries.X) ^ 2 * (P : PowerSeries ℚ)) ∧
    Tendsto (fun n : ℕ =>
        ((E d m n : ℝ) - 4 * ((n + d - 2).choose (d - 2) : ℝ)) / (n : ℝ) ^ (d - 3))
      atTop (𝓝 (-4 * ((d : ℝ) - 4) / ((d - 3).factorial : ℝ))) := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 5 := ⟨d - 5, by omega⟩
  have h := has_final (q := q) (by omega) rec_AA e
  rw [← genFun_eq (by omega)] at h
  constructor
  · obtain ⟨P, hP⟩ := h
    refine ⟨P, ?_⟩
    have h1 : -4 * (((e + 5 : ℕ) : ℚ) - 4) = -4 * ((e : ℚ) + 1) := by push_cast; ring
    rw [h1]
    exact hP
  · have h2 := limit_of h
    have h1 : -4 * (((e + 5 : ℕ) : ℝ) - 4) / ((e + 5 - 3).factorial : ℝ) =
        ((-4 * ((e : ℚ) + 1) : ℚ) : ℝ) / ((e + 2).factorial : ℝ) := by
      rw [show e + 5 - 3 = e + 2 by omega]
      push_cast
      ring
    rw [h1]
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [genFun, PowerSeries.coeff_mk, if_pos hn]
    rw [show n + (e + 5) - 2 = n + e + 3 by omega, show e + 5 - 2 = e + 3 by omega,
      show e + 5 - 3 = e + 2 by omega]
    push_cast
    rfl

theorem OMA.solution : type_of% @OMA.S_miura_subleading_laurent.main := by
  exact fun d m hd hm => (expansion_and_limit d m hd hm).2
