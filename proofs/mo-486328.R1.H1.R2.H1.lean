import OMAReductions.R_mo_486328_R1_H1_R2

-- Step mo-486328.R1.H1.R2.H1: hypothesis H1 of reduction mo-486328.R1.H1.R2
-- Credit: @open-math-agents

namespace OMA.Sol_mo_486328_R1_H1_R2_H1

open Polynomial Finset Filter OMA.S_mo_486328
open scoped BigOperators

private abbrev L := List ℕ
private abbrev T := ℕ × L
private abbrev P := List T

private def encL : L → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 fun i _ n => Nat.pair i n + 1

private def encP : P → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 fun t _ n => Nat.pair (Nat.pair t.1 (encL t.2)) n + 1

private def insL (x : ℕ) : L → L :=
  List.rec (motive := fun _ => L) [x] fun y l r =>
    if x ≤ y then x :: y :: l else y :: r

private def insT (x : T) (p : P) : P :=
  @ite P (x.1 = 0) (Nat.decEq x.1 0) p
    (@List.rec T (fun _ => P) [x] (fun y l r =>
      @ite P (encL x.2 = encL y.2) (Nat.decEq _ _) ((x.1 + y.1, y.2) :: l)
        (@ite P (encL x.2 ≤ encL y.2) (Nat.decLe _ _) (x :: y :: l) (y :: r))) p)

private def addP (p q : P) : P :=
  p.foldl (flip insT) q

private def mulP (p q : P) : P :=
  p.foldl (fun l x =>
    addP l (q.foldl (fun r y => insT (x.1 * y.1, x.2.foldl (flip insL) y.2) r) [])) []

private def factP (p : P) : P :=
  let c := (p.filter fun x => x.2.isEmpty).foldl (fun n x => n + x.1) 0
  let r := p.filter fun x => !x.2.isEmpty
  List.casesOn (motive := fun _ => P) r [(c.factorial, [])] fun _ _ =>
    Nat.rec [(1, [2 * encP r + 1])] (fun k => mulP (insT (k + 1, []) r)) c

private noncomputable def normT : Term → P :=
  Term.rec [] [(1, [])] (fun x => [(1, [2 * x])])
    (fun _ _ => addP) (fun _ _ => mulP) fun _ => factP

private def validT : Term → Prop :=
  Term.rec True True (· = 0) (fun _ _ => And) (fun _ _ => And) fun _ => id

/-! ### Injectivity and size bounds for encodings -/

private lemma encL_inj : Function.Injective encL := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp [encL] at h
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp [encL] at h
    | cons b l₂ =>
      simp only [encL, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      rw [h.1, ih h.2]

private lemma encP_inj : Function.Injective encP := by
  intro p₁ p₂ h
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons _ _ => simp [encP] at h
  | cons a p₁ ih =>
    cases p₂ with
    | nil => simp [encP] at h
    | cons b p₂ =>
      simp only [encP, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      have ha : a = b := by
        cases a; cases b
        simp only [Prod.mk.injEq]
        exact ⟨h.1.1, encL_inj h.1.2⟩
      rw [ha, ih h.2]

private lemma mem_encL_lt {x : ℕ} {l : L} (hx : x ∈ l) : x < encL l := by
  induction l with
  | nil => cases hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.lt_succ_of_le (Nat.left_le_pair x (encL l))
    · exact Nat.lt_succ_of_le ((ih hx).le.trans (Nat.right_le_pair a (encL l)))

private lemma mem_encP_lt {t : T} {p : P} (ht : t ∈ p) : encL t.2 < encP p := by
  induction p with
  | nil => cases ht
  | cons a p ih =>
    rcases List.mem_cons.mp ht with rfl | ht
    · exact Nat.lt_succ_of_le ((Nat.right_le_pair t.1 (encL t.2)).trans (Nat.left_le_pair _ _))
    · exact Nat.lt_succ_of_le ((ih ht).le.trans (Nat.right_le_pair _ _))

private lemma atom_lt_encP {p : P} {t : T} {a : ℕ} (ht : t ∈ p) (ha : a ∈ t.2) :
    a < encP p :=
  (mem_encL_lt ha).trans (mem_encP_lt ht)

/-! ### Basic properties of `insL` and `mrgL` -/

private lemma mem_insL {a x : ℕ} {l : L} : a ∈ insL x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp [insL]
  | cons y l ih =>
    simp only [insL]
    split_ifs <;> simp [ih] <;> tauto

private lemma pairwise_insL {x : ℕ} {l : L} (hl : l.Pairwise (· ≤ ·)) :
    (insL x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insL]
  | cons y l ih =>
    simp only [insL]
    split_ifs with hxy
    · rw [List.pairwise_cons]
      refine ⟨?_, hl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact hxy.trans ((List.pairwise_cons.mp hl).1 z hz)
    · rw [List.pairwise_cons]
      refine ⟨?_, ih (List.pairwise_cons.mp hl).2⟩
      intro z hz
      change z ∈ insL x l at hz
      rw [mem_insL] at hz
      rcases hz with rfl | hz
      · omega
      · exact (List.pairwise_cons.mp hl).1 z hz

private lemma mem_mrgL {a : ℕ} {l₁ l₂ : L} :
    a ∈ l₁.foldl (flip insL) l₂ ↔ a ∈ l₁ ∨ a ∈ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons x l₁ ih =>
    simp only [List.foldl_cons, flip, ih, mem_insL, List.mem_cons]
    tauto

private lemma pairwise_mrgL {l₁ l₂ : L} (h₂ : l₂.Pairwise (· ≤ ·)) :
    (l₁.foldl (flip insL) l₂).Pairwise (· ≤ ·) := by
  induction l₁ generalizing l₂ with
  | nil => exact h₂
  | cons x l₁ ih => exact ih (pairwise_insL h₂)

private lemma sorted_eq_replicate_append_filter {l : L} (hl : l.Pairwise (· ≤ ·)) :
    l = List.replicate (l.count 0) 0 ++ l.filter (· ≠ 0) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ⟨hx, ht⟩ := List.pairwise_cons.mp hl
    by_cases hx0 : x = 0
    · subst hx0
      simp only [List.count_cons_self, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.replicate_succ, List.cons_append]
      congr 1
      exact ih ht
    · have h0 : ∀ y ∈ l, y ≠ 0 := by
        intro y hy
        have := hx y hy
        omega
      have hc : l.count 0 = 0 := List.count_eq_zero.mpr (fun h => h0 0 h rfl)
      have hf : l.filter (· ≠ 0) = l := List.filter_eq_self.mpr (fun y hy => by simpa using h0 y hy)
      rw [List.count_cons_of_ne hx0, hc, List.replicate_zero, List.nil_append,
          List.filter_cons_of_pos (p := fun y => decide (y ≠ 0)) (decide_eq_true hx0), hf]

private lemma eq_of_count_eq_sorted {l₁ l₂ : L}
    (h₁ : l₁.Pairwise (· ≤ ·)) (h₂ : l₂.Pairwise (· ≤ ·))
    (hc : ∀ a, l₁.count a = l₂.count a) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y ys =>
      have := hc y
      simp at this
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      have := hc x
      simp at this
    | cons y ys =>
      have ⟨hxh, hxt⟩ := List.pairwise_cons.mp h₁
      have ⟨hyh, hyt⟩ := List.pairwise_cons.mp h₂
      have hxy : x = y := by
        rcases lt_trichotomy x y with hlt | heq | hgt
        · have : (y :: ys).count x = 0 :=
            List.count_eq_zero.mpr (fun hm => by
              rcases List.mem_cons.mp hm with rfl | hm
              · exact lt_irrefl _ hlt
              · have := hyh x hm; omega)
          have hcx := hc x
          rw [this, List.count_cons_self] at hcx
          omega
        · exact heq
        · have : (x :: xs).count y = 0 :=
            List.count_eq_zero.mpr (fun hm => by
              rcases List.mem_cons.mp hm with rfl | hm
              · exact lt_irrefl _ hgt
              · have := hxh y hm; omega)
          have hcy := hc y
          rw [this, List.count_cons_self] at hcy
          omega
      subst hxy
      congr 1
      apply ih hxt hyt
      intro a
      have ha := hc a
      simp only [List.count_cons] at ha
      omega

/-! ### Formal coefficient map and `GoodP` invariant -/

private def coeff (p : P) (l : L) : ℕ :=
  match p with
  | [] => 0
  | t :: rest => (if t.2 = l then t.1 else 0) + coeff rest l

private lemma coeff_eq_zero_of_not_mem {p : P} {l : L} (h : ∀ t ∈ p, t.2 ≠ l) :
    coeff p l = 0 := by
  induction p with
  | nil => rfl
  | cons t rest ih =>
    simp only [coeff, h t (List.mem_cons_self ..), ↓reduceIte, zero_add]
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu))

private lemma exists_mem_of_coeff_pos {p : P} {l : L} (h : 0 < coeff p l) :
    ∃ t ∈ p, t.2 = l ∧ 0 < t.1 := by
  induction p with
  | nil => simp [coeff] at h
  | cons t rest ih =>
    simp only [coeff] at h
    by_cases htl : t.2 = l
    · by_cases ht0 : 0 < t.1
      · exact ⟨t, List.mem_cons_self .., htl, ht0⟩
      · have h0 : t.1 = 0 := by omega
        simp [htl, h0] at h
        obtain ⟨u, hu, he, hp⟩ := ih h
        exact ⟨u, List.mem_cons_of_mem _ hu, he, hp⟩
    · simp [htl] at h
      obtain ⟨u, hu, he, hp⟩ := ih h
      exact ⟨u, List.mem_cons_of_mem _ hu, he, hp⟩

private lemma eq_of_coeff_eq {p q : P}
    (hsp : p.Pairwise (fun x y => encL x.2 < encL y.2))
    (hsq : q.Pairwise (fun x y => encL x.2 < encL y.2))
    (hpp : ∀ t ∈ p, 0 < t.1) (hpq : ∀ t ∈ q, 0 < t.1)
    (hc : ∀ l, coeff p l = coeff q l) : p = q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => rfl
    | cons y rest =>
      have h := hc y.2
      simp only [coeff, ↓reduceIte] at h
      have hy := hpq y (List.mem_cons_self ..)
      omega
  | cons x p ih =>
    cases q with
    | nil =>
      have h := hc x.2
      simp only [coeff, ↓reduceIte] at h
      have hx := hpp x (List.mem_cons_self ..)
      omega
    | cons y q =>
      have ⟨hxh, hxt⟩ := List.pairwise_cons.mp hsp
      have ⟨hyh, hyt⟩ := List.pairwise_cons.mp hsq
      rcases lt_trichotomy (encL x.2) (encL y.2) with hlt | heq | hgt'
      · have hx := hpp x (List.mem_cons_self ..)
        have h := hc x.2
        simp only [coeff, ↓reduceIte] at h
        have hne : y.2 ≠ x.2 := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
        rw [if_neg hne, zero_add,
          coeff_eq_zero_of_not_mem (fun b hb e => by have := hxh b hb; rw [e] at this; exact lt_irrefl _ this),
          coeff_eq_zero_of_not_mem (fun b hb e => by have := hlt.trans (hyh b hb); rw [e] at this; exact lt_irrefl _ this)] at h
        omega
      · have hxy : x.2 = y.2 := encL_inj heq
        have h := hc x.2
        simp only [coeff, ↓reduceIte, hxy.symm] at h
        rw [coeff_eq_zero_of_not_mem (fun b hb e => by have := hxh b hb; rw [e] at this; exact lt_irrefl _ this),
          coeff_eq_zero_of_not_mem (fun b hb e => by have := hyh b hb; rw [e, hxy] at this; exact lt_irrefl _ this)] at h
        have hx_eq : x = y := Prod.ext (by omega) hxy
        subst hx_eq
        congr 1
        apply ih hxt hyt (fun t ht => hpp t (List.mem_cons_of_mem _ ht))
          (fun t ht => hpq t (List.mem_cons_of_mem _ ht))
        intro l
        have hl := hc l
        simp only [coeff] at hl
        omega
      · have hy := hpq y (List.mem_cons_self ..)
        have h := hc y.2
        simp only [coeff, ↓reduceIte] at h
        have hne : x.2 ≠ y.2 := fun e => by rw [e] at hgt'; exact lt_irrefl _ hgt'
        rw [if_neg hne, zero_add,
          coeff_eq_zero_of_not_mem (fun b hb e => by have := hgt'.trans (hxh b hb); rw [e] at this; exact lt_irrefl _ this),
          coeff_eq_zero_of_not_mem (fun b hb e => by have := hyh b hb; rw [e] at this; exact lt_irrefl _ this)] at h
        omega

/-! ### `GoodAtom`, `GoodP`, and closure under operations -/

private def GoodAtom (a : ℕ) : Prop :=
  a = 0 ∨ ∃ t : Term, validT t ∧ normT t ≠ [] ∧ (∀ c, (c, []) ∉ normT t) ∧
    a = 2 * encP (normT t) + 1

private structure GoodP (p : P) : Prop where
  sorted : p.Pairwise (fun x y => encL x.2 < encL y.2)
  pos : ∀ t ∈ p, 0 < t.1
  mono_sorted : ∀ t ∈ p, t.2.Pairwise (· ≤ ·)
  atoms : ∀ t ∈ p, ∀ a ∈ t.2, GoodAtom a

private lemma goodP_nil : GoodP [] :=
  ⟨List.Pairwise.nil, by simp, by simp, by simp⟩

private lemma insT_rec_lt (x : T) (rest : P) (bound : ℕ)
    (hxb : bound < encL x.2) (hrb : ∀ z ∈ rest, bound < encL z.2) :
    ∀ z ∈ (@List.rec T (fun _ => P) [x]
      (fun y' l r =>
        @ite P (encL x.2 = encL y'.2) (Nat.decEq _ _) ((x.1 + y'.1, y'.2) :: l)
          (@ite P (encL x.2 ≤ encL y'.2) (Nat.decLe _ _) (x :: y' :: l) (y' :: r))) rest),
      bound < encL z.2 := by
  induction rest with
  | nil =>
    intro z hz
    simp at hz
    subst hz
    exact hxb
  | cons w ws ihw =>
    dsimp only [List.rec]
    intro z hz
    by_cases he : encL x.2 = encL w.2
    · simp only [he, ↓reduceIte] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hrb w (List.mem_cons_self ..)
      · exact hrb z (List.mem_cons_of_mem _ hz)
    · simp only [he, ↓reduceIte] at hz
      by_cases hle : encL x.2 ≤ encL w.2
      · simp only [hle, ↓reduceIte] at hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxb
        · exact hrb z hz
      · simp only [hle, ↓reduceIte] at hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hrb z (List.mem_cons_self ..)
        · exact ihw (fun u hu => hrb u (List.mem_cons_of_mem _ hu)) z hz

private lemma goodP_insT {x : T} {p : P} (hp : GoodP p)
    (hx_sorted : x.2.Pairwise (· ≤ ·))
    (hx_atoms : ∀ a ∈ x.2, GoodAtom a) : GoodP (insT x p) := by
  unfold insT
  by_cases hx0 : x.1 = 0
  · simp [hx0]; exact hp
  · simp only [hx0, ↓reduceIte]
    induction p with
    | nil =>
      refine ⟨List.pairwise_singleton _ _, ?_, ?_, ?_⟩
      · intro t ht; simp at ht; subst ht; omega
      · intro t ht; simp at ht; subst ht; exact hx_sorted
      · intro t ht; simp at ht; subst ht; exact hx_atoms
    | cons y rest ih =>
      have ⟨hyh, hyt⟩ := List.pairwise_cons.mp hp.sorted
      have hy_pos : 0 < y.1 := hp.pos y (List.mem_cons_self ..)
      have hy_ms : y.2.Pairwise (· ≤ ·) := hp.mono_sorted y (List.mem_cons_self ..)
      have hy_at : ∀ a ∈ y.2, GoodAtom a := hp.atoms y (List.mem_cons_self ..)
      have hrest : GoodP rest :=
        ⟨hyt, fun t ht => hp.pos t (List.mem_cons_of_mem _ ht),
         fun t ht => hp.mono_sorted t (List.mem_cons_of_mem _ ht),
         fun t ht => hp.atoms t (List.mem_cons_of_mem _ ht)⟩
      have ih' := ih hrest
      dsimp only [List.rec]
      by_cases he : encL x.2 = encL y.2
      · simp only [he, ↓reduceIte]
        have hxy : x.2 = y.2 := encL_inj he
        refine ⟨List.pairwise_cons.mpr ⟨fun z hz => by simpa [hxy] using hyh z hz, hyt⟩, ?_, ?_, ?_⟩
        · intro t ht; rcases List.mem_cons.mp ht with rfl | ht
          · omega
          · exact hrest.pos t ht
        · intro t ht; rcases List.mem_cons.mp ht with rfl | ht
          · exact hy_ms
          · exact hrest.mono_sorted t ht
        · intro t ht; rcases List.mem_cons.mp ht with rfl | ht
          · exact hy_at
          · exact hrest.atoms t ht
      · simp only [he, ↓reduceIte]
        by_cases hle : encL x.2 ≤ encL y.2
        · simp only [hle, ↓reduceIte]
          have hlt : encL x.2 < encL y.2 := lt_of_le_of_ne hle he
          refine ⟨List.pairwise_cons.mpr ⟨fun z hz => ?_, hp.sorted⟩, ?_, ?_, ?_⟩
          · rcases List.mem_cons.mp hz with rfl | hz
            · exact hlt
            · exact hlt.trans (hyh z hz)
          · intro t ht; rcases List.mem_cons.mp ht with rfl | ht
            · omega
            · exact hp.pos t ht
          · intro t ht; rcases List.mem_cons.mp ht with rfl | ht
            · exact hx_sorted
            · exact hp.mono_sorted t ht
          · intro t ht; rcases List.mem_cons.mp ht with rfl | ht
            · exact hx_atoms
            · exact hp.atoms t ht
        · simp only [hle, ↓reduceIte]
          have hlt : encL y.2 < encL x.2 := Nat.lt_of_not_ge hle
          refine ⟨List.pairwise_cons.mpr ⟨insT_rec_lt x rest (encL y.2) hlt hyh, ih'.sorted⟩,
            ?_, ?_, ?_⟩
          · intro t ht; rcases List.mem_cons.mp ht with rfl | ht
            · exact hy_pos
            · exact ih'.pos t ht
          · intro t ht; rcases List.mem_cons.mp ht with rfl | ht
            · exact hy_ms
            · exact ih'.mono_sorted t ht
          · intro t ht; rcases List.mem_cons.mp ht with rfl | ht
            · exact hy_at
            · exact ih'.atoms t ht

private lemma goodP_addP {p q : P} (hp : GoodP p) (hq : GoodP q) : GoodP (addP p q) := by
  unfold addP
  induction p generalizing q with
  | nil => exact hq
  | cons x p ih =>
    have hp' : GoodP p :=
      ⟨(List.pairwise_cons.mp hp.sorted).2,
       fun t ht => hp.pos t (List.mem_cons_of_mem _ ht),
       fun t ht => hp.mono_sorted t (List.mem_cons_of_mem _ ht),
       fun t ht => hp.atoms t (List.mem_cons_of_mem _ ht)⟩
    exact ih hp' (goodP_insT hq (hp.mono_sorted x (List.mem_cons_self ..))
      (hp.atoms x (List.mem_cons_self ..)))

private lemma goodP_mulP {p q : P} (hp : GoodP p) (hq : GoodP q) : GoodP (mulP p q) := by
  unfold mulP
  have hfold_inner (x : T) (hx_at : ∀ a ∈ x.2, GoodAtom a) (q' : P) (hq' : GoodP q') (acc : P) (ha : GoodP acc) :
      GoodP (q'.foldl (fun r y => insT (x.1 * y.1, x.2.foldl (flip insL) y.2) r) acc) := by
    induction q' generalizing acc with
    | nil => exact ha
    | cons y q' ih =>
      have hq'' : GoodP q' :=
        ⟨(List.pairwise_cons.mp hq'.sorted).2,
         fun t ht => hq'.pos t (List.mem_cons_of_mem _ ht),
         fun t ht => hq'.mono_sorted t (List.mem_cons_of_mem _ ht),
         fun t ht => hq'.atoms t (List.mem_cons_of_mem _ ht)⟩
      refine ih hq'' _ (goodP_insT ha (pairwise_mrgL (hq'.mono_sorted y (List.mem_cons_self ..))) ?_)
      intro a ha'
      rw [mem_mrgL] at ha'
      rcases ha' with h | h
      · exact hx_at a h
      · exact hq'.atoms y (List.mem_cons_self ..) a h
  have hfold_outer (p' : P) (hp' : GoodP p') (acc : P) (ha : GoodP acc) :
      GoodP (p'.foldl (fun l x =>
        addP l (q.foldl (fun r y => insT (x.1 * y.1, x.2.foldl (flip insL) y.2) r) [])) acc) := by
    induction p' generalizing acc with
    | nil => exact ha
    | cons x p' ih =>
      have hp'' : GoodP p' :=
        ⟨(List.pairwise_cons.mp hp'.sorted).2,
         fun t ht => hp'.pos t (List.mem_cons_of_mem _ ht),
         fun t ht => hp'.mono_sorted t (List.mem_cons_of_mem _ ht),
         fun t ht => hp'.atoms t (List.mem_cons_of_mem _ ht)⟩
      exact ih hp'' _ (goodP_addP ha (hfold_inner x (hp'.atoms x (List.mem_cons_self ..)) q hq [] goodP_nil))
  exact hfold_outer p hp [] goodP_nil

private lemma goodP_filter {p : P} (hp : GoodP p) (pred : T → Bool) : GoodP (p.filter pred) :=
  ⟨hp.sorted.filter pred,
   fun t ht => hp.pos t (List.mem_of_mem_filter ht),
   fun t ht => hp.mono_sorted t (List.mem_of_mem_filter ht),
   fun t ht => hp.atoms t (List.mem_of_mem_filter ht)⟩

private lemma term_of_goodAtom {a : ℕ} (ha : GoodAtom a) :
    ∃ t : Term, validT t ∧ normT t = [(1, [a])] := by
  rcases ha with rfl | ⟨t, hv, hne, hnc, rfl⟩
  · exact ⟨.var 0, rfl, rfl⟩
  · refine ⟨.factorial t, hv, ?_⟩
    change factP (normT t) = [(1, [2 * encP (normT t) + 1])]
    unfold factP
    have hf_empty : (normT t).filter (fun x => x.2.isEmpty) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      cases x with
      | mk c l =>
        cases l with
        | nil => exact (hnc c hx).elim
        | cons _ _ => simp
    have hf_nonempty : (normT t).filter (fun x => !x.2.isEmpty) = normT t := by
      apply List.filter_eq_self.mpr
      intro x hx
      cases x with
      | mk c l =>
        cases l with
        | nil => exact (hnc c hx).elim
        | cons _ _ => simp
    rw [hf_empty, hf_nonempty]
    simp only [List.foldl_nil]
    cases h : normT t with
    | nil => exact (hne h).elim
    | cons _ _ => rfl

private lemma term_of_mono {l : L} (hs : l.Pairwise (· ≤ ·)) (ha : ∀ a ∈ l, GoodAtom a) :
    ∃ t : Term, validT t ∧ normT t = [(1, l)] := by
  induction l with
  | nil => exact ⟨.one, trivial, rfl⟩
  | cons a l ih =>
    have ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    obtain ⟨ta, hva, hna⟩ := term_of_goodAtom (ha a (List.mem_cons_self ..))
    obtain ⟨tl, hvl, hnl⟩ := ih htail (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    refine ⟨.mul ta tl, ⟨hva, hvl⟩, ?_⟩
    change mulP (normT ta) (normT tl) = [(1, a :: l)]
    rw [hna, hnl]
    have hins : insL a l = a :: l := by
      cases l with
      | nil => rfl
      | cons b bs =>
        simp only [insL]
        rw [if_pos (hhead b (List.mem_cons_self ..))]
    simp [mulP, addP, insT, hins, flip]

private lemma term_of_const {c : ℕ} (hc : 0 < c) :
    ∃ t : Term, validT t ∧ normT t = [(c, [])] := by
  induction c with
  | zero => omega
  | succ c ih =>
    cases c with
    | zero => exact ⟨.one, trivial, rfl⟩
    | succ c =>
      obtain ⟨t, hv, hn⟩ := ih (by omega)
      refine ⟨.add .one t, ⟨trivial, hv⟩, ?_⟩
      change addP [(1, [])] (normT t) = [(c + 1 + 1, [])]
      rw [hn]
      simp [addP, insT, encL, flip, Nat.add_comm]

private lemma term_of_goodP {p : P} (hp : GoodP p) :
    ∃ t : Term, validT t ∧ normT t = p := by
  induction p with
  | nil => exact ⟨.zero, trivial, rfl⟩
  | cons x rest ih =>
    have ⟨hhead, htail⟩ := List.pairwise_cons.mp hp.sorted
    have hrest : GoodP rest :=
      ⟨htail, fun t ht => hp.pos t (List.mem_cons_of_mem _ ht),
       fun t ht => hp.mono_sorted t (List.mem_cons_of_mem _ ht),
       fun t ht => hp.atoms t (List.mem_cons_of_mem _ ht)⟩
    obtain ⟨trest, hvr, hnr⟩ := ih hrest
    obtain ⟨tc, hvc, hnc⟩ := term_of_const (hp.pos x (List.mem_cons_self ..))
    obtain ⟨tm, hvm, hnm⟩ := term_of_mono (hp.mono_sorted x (List.mem_cons_self ..))
      (hp.atoms x (List.mem_cons_self ..))
    refine ⟨.add (.mul tc tm) trest, ⟨⟨hvc, hvm⟩, hvr⟩, ?_⟩
    change addP (mulP (normT tc) (normT tm)) (normT trest) = x :: rest
    rw [hnc, hnm, hnr]
    have hx0 : x.1 ≠ 0 := (hp.pos x (List.mem_cons_self ..)).ne'
    have hmul_x : mulP [(x.1, [])] [(1, x.2)] = [(x.1, x.2)] := by
      simp [mulP, addP, insT, flip, hx0]
    rw [hmul_x]
    change insT x rest = x :: rest
    cases rest with
    | nil => simp [insT, hx0]
    | cons y ys =>
      have hlt : encL x.2 < encL y.2 := hhead y (List.mem_cons_self ..)
      simp [insT, hx0, hlt.ne, hlt.le]

private lemma goodP_factP {p : P} (hp : GoodP p) : GoodP (factP p) := by
  unfold factP
  set c := (p.filter fun x => x.2.isEmpty).foldl (fun n x => n + x.1) 0
  set r := p.filter fun x => !x.2.isEmpty
  have hr : GoodP r := goodP_filter hp _
  cases hrc : r with
  | nil =>
    refine ⟨List.pairwise_singleton _ _, ?_, ?_, ?_⟩
    · intro t ht; simp at ht; subst ht; exact Nat.factorial_pos c
    · intro t ht; simp at ht; subst ht; exact List.Pairwise.nil
    · intro t ht; simp at ht; subst ht; simp
  | cons y ys =>
    have hr_ne : r ≠ [] := by rw [hrc]; simp
    have hr_nc : ∀ d, (d, []) ∉ r := by
      intro d hd
      have := (List.mem_filter.mp hd).2
      simp at this
    obtain ⟨tr, hvtr, hntr⟩ := term_of_goodP hr
    have hatom : GoodAtom (2 * encP r + 1) :=
      Or.inr ⟨tr, hvtr, by rwa [hntr], by rwa [hntr], by rw [hntr]⟩
    have hbase : GoodP [(1, [2 * encP r + 1])] :=
      ⟨List.pairwise_singleton _ _,
       by intro t ht; simp at ht; subst ht; omega,
       by intro t ht; simp at ht; subst ht; exact List.pairwise_singleton _ _,
       by intro t ht a ha; simp at ht; subst ht; simp at ha; subst ha; exact hatom⟩
    clear hr_ne hr_nc tr hvtr hntr hatom
    have hrec : ∀ k : ℕ, GoodP (Nat.rec [(1, [2 * encP r + 1])] (fun j => mulP (insT (j + 1, []) r)) k) := by
      intro k
      induction k with
      | zero => exact hbase
      | succ j ih => exact goodP_mulP (goodP_insT hr List.Pairwise.nil (by simp)) ih
    have hgoal := hrec c
    have heq_case : (have c' := c; have r' := y :: ys;
        List.casesOn (motive := fun _ => P) r' [(c'.factorial, [])] fun _ _ =>
          Nat.rec [(1, [2 * encP r' + 1])] (fun k => mulP (insT (k + 1, []) r')) c') =
      Nat.rec [(1, [2 * encP r + 1])] (fun k => mulP (insT (k + 1, []) r)) c := by
      dsimp only
      rw [← hrc]
    change GoodP (have c' := c; have r' := y :: ys;
      List.casesOn (motive := fun _ => P) r' [(c'.factorial, [])] fun _ _ =>
        Nat.rec [(1, [2 * encP r' + 1])] (fun k => mulP (insT (k + 1, []) r')) c')
    rw [heq_case]
    exact hgoal

private lemma goodP_normT {t : Term} (ht : validT t) : GoodP (normT t) := by
  induction t with
  | zero => exact goodP_nil
  | one =>
    exact ⟨List.pairwise_singleton _ _, by simp [normT], by simp [normT], by simp [normT]⟩
  | var x =>
    have hx : x = 0 := ht
    subst hx
    exact ⟨List.pairwise_singleton _ _, by simp [normT], by simp [normT], by simp [normT, GoodAtom]⟩
  | add l r ihl ihr => exact goodP_addP (ihl ht.1) (ihr ht.2)
  | mul l r ihl ihr => exact goodP_mulP (ihl ht.1) (ihr ht.2)
  | factorial arg ih => exact goodP_factP (ih ht)

/-! ### Semantics: `evalL`, `evalP`, and well-founded `evalA` -/

private def evalL (φ : ℕ → ℕ) : L → ℕ
  | [] => 1
  | x :: l => φ x * evalL φ l

private def evalP (φ : ℕ → ℕ) : P → ℕ
  | [] => 0
  | t :: p => t.1 * evalL φ t.2 + evalP φ p

private lemma evalL_congr {φ ψ : ℕ → ℕ} {l : L} (h : ∀ a ∈ l, φ a = ψ a) :
    evalL φ l = evalL ψ l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [evalL, h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private lemma evalP_congr {φ ψ : ℕ → ℕ} {p : P} (h : ∀ t ∈ p, ∀ a ∈ t.2, φ a = ψ a) :
    evalP φ p = evalP ψ p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    simp only [evalP, evalL_congr (h t (List.mem_cons_self ..)),
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

private noncomputable def evalA (n : ℕ) (a : ℕ) : ℕ :=
  if a = 0 then n
  else
    let _ := Classical.propDecidable (∃ r : P, a = 2 * encP r + 1)
    if h : ∃ r : P, a = 2 * encP r + 1 then
      (evalP (fun x => if x < a then evalA n x else 0) (Classical.choose h)).factorial
    else 0
termination_by a

private lemma evalA_zero (n : ℕ) : evalA n 0 = n := by
  unfold evalA; simp

private lemma evalA_encP (n : ℕ) (r : P) :
    evalA n (2 * encP r + 1) = (evalP (evalA n) r).factorial := by
  have hne : 2 * encP r + 1 ≠ 0 := by omega
  conv_lhs => unfold evalA
  simp only [hne, ↓reduceIte]
  split_ifs with h
  · have hspec : 2 * encP r + 1 = 2 * encP (Classical.choose h) + 1 := Classical.choose_spec h
    have hr : Classical.choose h = r := (encP_inj (by omega)).symm
    rw [hr]
    congr 1
    apply evalP_congr
    intro t ht x hx
    have hlt : x < 2 * encP r + 1 := by
      have := atom_lt_encP ht hx
      omega
    simp [hlt]
  · exact (h ⟨r, rfl⟩).elim

private lemma evalL_insL (φ : ℕ → ℕ) (x : ℕ) (l : L) :
    evalL φ (insL x l) = φ x * evalL φ l := by
  induction l with
  | nil => simp [insL, evalL]
  | cons y l ih =>
    simp only [insL]
    split_ifs
    · rfl
    · change φ y * evalL φ (insL x l) = φ x * (φ y * evalL φ l)
      rw [ih]; ring

private lemma evalL_mrgL (φ : ℕ → ℕ) (l₁ l₂ : L) :
    evalL φ (l₁.foldl (flip insL) l₂) = evalL φ l₁ * evalL φ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp [evalL]
  | cons x l₁ ih =>
    simp only [List.foldl_cons, flip, ih, evalL_insL, evalL]
    ring

private lemma evalP_insT (φ : ℕ → ℕ) (x : T) (p : P) :
    evalP φ (insT x p) = x.1 * evalL φ x.2 + evalP φ p := by
  unfold insT
  by_cases hx0 : x.1 = 0
  · simp [hx0]
  · simp only [hx0, ↓reduceIte]
    induction p with
    | nil => simp [evalP]
    | cons y rest ih =>
      dsimp only [List.rec]
      by_cases he : encL x.2 = encL y.2
      · have hxy : x.2 = y.2 := encL_inj he
        simp only [he, ↓reduceIte, evalP, hxy]
        ring
      · simp only [he, ↓reduceIte]
        by_cases hle : encL x.2 ≤ encL y.2
        · simp only [hle, ↓reduceIte, evalP]
        · simp only [hle, ↓reduceIte, evalP, ih]
          ring

private lemma evalP_addP (φ : ℕ → ℕ) (p q : P) :
    evalP φ (addP p q) = evalP φ p + evalP φ q := by
  unfold addP
  induction p generalizing q with
  | nil => simp [evalP]
  | cons x p ih =>
    simp only [List.foldl_cons, flip, ih, evalP_insT, evalP]
    ring

private lemma evalP_mulP (φ : ℕ → ℕ) (p q : P) :
    evalP φ (mulP p q) = evalP φ p * evalP φ q := by
  unfold mulP
  have hinner (x : T) (q' acc : P) :
      evalP φ (q'.foldl (fun r y => insT (x.1 * y.1, x.2.foldl (flip insL) y.2) r) acc) =
        x.1 * evalL φ x.2 * evalP φ q' + evalP φ acc := by
    induction q' generalizing acc with
    | nil => simp [evalP]
    | cons y q' ih =>
      simp only [List.foldl_cons, ih, evalP_insT, evalL_mrgL, evalP]
      ring
  have houter (p' acc : P) :
      evalP φ (p'.foldl (fun l x =>
        addP l (q.foldl (fun r y => insT (x.1 * y.1, x.2.foldl (flip insL) y.2) r) [])) acc) =
        evalP φ acc + evalP φ p' * evalP φ q := by
    induction p' generalizing acc with
    | nil => simp [evalP]
    | cons x p' ih =>
      simp only [List.foldl_cons, ih, evalP_addP, hinner, evalP]
      ring
  rw [houter, evalP, zero_add]

private lemma evalP_filter_split (φ : ℕ → ℕ) (p : P) (pred : T → Bool) :
    evalP φ (p.filter pred) + evalP φ (p.filter fun x => !pred x) = evalP φ p := by
  induction p with
  | nil => rfl
  | cons t rest ih =>
    cases h : pred t <;> simp only [List.filter_cons, h, Bool.not_false, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true, evalP] <;> omega

private lemma evalP_empty_foldl (φ : ℕ → ℕ) (p : P) (init : ℕ) :
    evalP φ (p.filter fun x => x.2.isEmpty) + init =
      (p.filter fun x => x.2.isEmpty).foldl (fun n x => n + x.1) init := by
  induction p generalizing init with
  | nil => simp [evalP]
  | cons t rest ih =>
    cases h : t.2.isEmpty
    · simp only [List.filter_cons, h, Bool.false_eq_true, ↓reduceIte]
      exact ih init
    · have hl : t.2 = [] := List.isEmpty_iff.mp h
      rw [List.filter_cons_of_pos (p := fun x : T => x.2.isEmpty) h, List.foldl_cons, evalP, hl, evalL, mul_one]
      have := ih (init + t.1)
      omega

private lemma evalP_normT_sound (t : Term) (hv : validT t) (n : ℕ) :
    evalP (evalA n) (normT t) = t.eval (fun _ => n) := by
  induction t with
  | zero => rfl
  | one => simp [normT, evalP, evalL, Term.eval]
  | var x =>
    have hx : x = 0 := hv
    subst hx
    simp [normT, evalP, evalL, evalA_zero, Term.eval]
  | add l r ihl ihr =>
    change evalP (evalA n) (addP (normT l) (normT r)) = _
    rw [evalP_addP, ihl hv.1, ihr hv.2]; rfl
  | mul l r ihl ihr =>
    change evalP (evalA n) (mulP (normT l) (normT r)) = _
    rw [evalP_mulP, ihl hv.1, ihr hv.2]; rfl
  | factorial arg ih =>
    change evalP (evalA n) (factP (normT arg)) = (arg.eval (fun _ => n)).factorial
    rw [← ih hv]
    unfold factP
    set p := normT arg
    set c := (p.filter fun x => x.2.isEmpty).foldl (fun n x => n + x.1) 0
    set r := p.filter fun x => !x.2.isEmpty
    have hsplit : evalP (evalA n) p = evalP (evalA n) r + c := by
      have h1 := evalP_filter_split (evalA n) p (fun x => x.2.isEmpty)
      have h2 := evalP_empty_foldl (evalA n) p 0
      simp only [add_zero] at h2
      have hr_eq : p.filter (fun x => !x.2.isEmpty) = r := rfl
      rw [hr_eq] at h1
      omega
    rw [hsplit]
    cases hrc : r with
    | nil => simp [evalP, evalL]
    | cons y ys =>
      change evalP (evalA n) (Nat.rec [(1, [2 * encP (y :: ys) + 1])]
        (fun k => mulP (insT (k + 1, []) (y :: ys))) c) =
        (evalP (evalA n) (y :: ys) + c).factorial
      induction c with
      | zero => simp [evalP, evalL, evalA_encP]
      | succ k ihk =>
        change evalP (evalA n) (mulP (insT (k + 1, []) (y :: ys)) _) = _
        rw [evalP_mulP, evalP_insT, evalL, mul_one, ihk]
        rw [show evalP (evalA n) (y :: ys) + (k + 1) = (evalP (evalA n) (y :: ys) + k) + 1 by omega,
          Nat.factorial_succ]
        ring

/-! ### Growth bounds for valid non-constant constant-free terms -/

private lemma evalA_ge_n {n a : ℕ} (hn : 1 ≤ n) (ha : GoodAtom a) : n ≤ evalA n a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rcases ha with rfl | ⟨t, hv, hne, hnc, rfl⟩
    · rw [evalA_zero]
    · rw [evalA_encP]
      have hge : n ≤ evalP (evalA n) (normT t) := by
        cases h : normT t with
        | nil => exact (hne h).elim
        | cons u us =>
          have hg := goodP_normT hv
          have hu_mem : u ∈ normT t := by rw [h]; exact List.mem_cons_self ..
          have hu_pos : 1 ≤ u.1 := hg.pos u hu_mem
          have hu_ne : u.2 ≠ [] := by
            intro he
            exact hnc u.1 (by rwa [← he, Prod.eta])
          cases hu2 : u.2 with
          | nil => exact (hu_ne hu2).elim
          | cons b bs =>
            have hb_mem : b ∈ u.2 := by rw [hu2]; exact List.mem_cons_self ..
            have hb_lt : b < 2 * encP (normT t) + 1 := by
              have := atom_lt_encP hu_mem hb_mem; omega
            have hb_ge : n ≤ evalA n b := ih b hb_lt (hg.atoms u hu_mem b hb_mem)
            have hbs_pos : 1 ≤ evalL (evalA n) bs := by
              have hrest : ∀ z ∈ bs, GoodAtom z ∧ z < 2 * encP (normT t) + 1 := fun z hz =>
                have hzm : z ∈ u.2 := by rw [hu2]; exact List.mem_cons_of_mem _ hz
                ⟨hg.atoms u hu_mem z hzm, by have := atom_lt_encP hu_mem hzm; omega⟩
              clear hu_mem hu_pos hu_ne hu2 hb_mem hb_lt hb_ge
              induction bs with
              | nil => simp [evalL]
              | cons z zs ihz =>
                have ⟨hzg, hzl⟩ := hrest z (List.mem_cons_self ..)
                exact Nat.mul_pos (by have := ih z hzl hzg; omega)
                  (ihz (fun w hw => hrest w (List.mem_cons_of_mem _ hw)))
            simp only [evalP, hu2, evalL]
            calc
              n = 1 * (n * 1) := by ring
              _ ≤ u.1 * (evalA n b * evalL (evalA n) bs) :=
                Nat.mul_le_mul hu_pos (Nat.mul_le_mul hb_ge hbs_pos)
              _ ≤ u.1 * (evalA n b * evalL (evalA n) bs) + evalP (evalA n) us :=
                Nat.le_add_right _ _
      exact hge.trans (Nat.self_le_factorial _)

private lemma evalL_ge_one {n : ℕ} {l : L} (hn : 1 ≤ n) (hl : ∀ a ∈ l, GoodAtom a) :
    1 ≤ evalL (evalA n) l := by
  induction l with
  | nil => simp [evalL]
  | cons a l ih =>
    have ha := evalA_ge_n hn (hl a (List.mem_cons_self ..))
    have ht := ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    exact Nat.mul_pos (by omega) ht

private lemma linear_or_sq {t : Term} (hv : validT t)
    (hne : normT t ≠ []) (hnc : ∀ c, (c, []) ∉ normT t) :
    (∃ a : ℕ, 0 < a ∧ normT t = [(a, [0])]) ∨
    ∀ᶠ n in atTop, n ^ 2 ≤ t.eval (fun _ => n) := by
  have hg := goodP_normT hv
  by_cases hlin : ∃ u ∈ normT t, (∃ a ∈ u.2, a ≠ 0) ∨ 2 ≤ u.2.length
  · right
    obtain ⟨u, hu_mem, hcase⟩ := hlin
    have hu_pos : 1 ≤ u.1 := hg.pos u hu_mem
    have hterm_le : ∀ n, u.1 * evalL (evalA n) u.2 ≤ evalP (evalA n) (normT t) := by
      intro n
      suffices h : ∀ q : P, u ∈ q → u.1 * evalL (evalA n) u.2 ≤ evalP (evalA n) q from h (normT t) hu_mem
      intro q hq
      induction q with
      | nil => cases hq
      | cons w ws ih =>
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact Nat.le_add_right _ _
        · exact (ih hmem).trans (Nat.le_add_left _ _)
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [← evalP_normT_sound t hv n]
    refine le_trans ?_ (hterm_le n)
    refine le_trans ?_ (Nat.mul_le_mul_right _ hu_pos)
    rw [one_mul]
    rcases hcase with ⟨a, ha_mem, ha_ne⟩ | hlen
    · have ha_good : GoodAtom a := hg.atoms u hu_mem a ha_mem
      have ha_sq : n ^ 2 ≤ evalA n a := by
        rcases ha_good with rfl | ⟨t', hvt', hnet', hnct', rfl⟩
        · exact (ha_ne rfl).elim
        · rw [evalA_encP]
          have hge : n ≤ evalP (evalA n) (normT t') := by
            cases h' : normT t' with
            | nil => exact (hnet' h').elim
            | cons w ws =>
              have hgt' := goodP_normT hvt'
              have hwm : w ∈ normT t' := by rw [h']; exact List.mem_cons_self ..
              have hw_ne : w.2 ≠ [] := fun he => hnct' w.1 (by rwa [← he, Prod.eta])
              cases hw2 : w.2 with
              | nil => exact (hw_ne hw2).elim
              | cons b bs =>
                have hb_ge := evalA_ge_n (n := n) (by omega) (hgt'.atoms w hwm b (by rw [hw2]; exact List.mem_cons_self ..))
                have hbs_pos := evalL_ge_one (n := n) (by omega) (fun z hz => hgt'.atoms w hwm z (by rw [hw2]; exact List.mem_cons_of_mem _ hz))
                simp only [evalP, hw2, evalL]
                calc
                  n = 1 * (n * 1) := by ring
                  _ ≤ w.1 * (evalA n b * evalL (evalA n) bs) :=
                    Nat.mul_le_mul (hgt'.pos w hwm) (Nat.mul_le_mul hb_ge hbs_pos)
                  _ ≤ _ := Nat.le_add_right _ _
          have hfact_sq : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ m.factorial := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => decide
            | succ k hk ih =>
              rw [Nat.factorial_succ]
              nlinarith
          exact (hfact_sq n hn).trans (Nat.factorial_le hge)
      have hprod_ge : ∀ (l : L), (∀ z ∈ l, GoodAtom z) → a ∈ l → evalA n a ≤ evalL (evalA n) l := by
        intro l hl ham
        induction l with
        | nil => cases ham
        | cons z zs ihz =>
          rcases List.mem_cons.mp ham with rfl | ham
          · simp only [evalL]
            exact Nat.le_mul_of_pos_right _ (evalL_ge_one (n := n) (by omega) (fun w hw => hl w (List.mem_cons_of_mem _ hw)))
          · simp only [evalL]
            exact (ihz (fun w hw => hl w (List.mem_cons_of_mem _ hw)) ham).trans
              (Nat.le_mul_of_pos_left _ (by have := evalA_ge_n (n := n) (by omega) (hl z (List.mem_cons_self ..)); omega))
      exact ha_sq.trans (hprod_ge u.2 (hg.atoms u hu_mem) ha_mem)
    · cases hu2 : u.2 with
      | nil => simp [hu2] at hlen
      | cons a l1 =>
        cases l1 with
        | nil => simp [hu2] at hlen
        | cons b bs =>
          have ha_ge := evalA_ge_n (n := n) (by omega) (hg.atoms u hu_mem a (by rw [hu2]; exact List.mem_cons_self ..))
          have hb_ge := evalA_ge_n (n := n) (by omega) (hg.atoms u hu_mem b (by rw [hu2]; simp))
          have hbs_pos := evalL_ge_one (n := n) (by omega) (fun z hz => hg.atoms u hu_mem z (by rw [hu2]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
          simp only [evalL]
          rw [sq]
          calc
            n * n = n * (n * 1) := by ring
            _ ≤ evalA n a * (evalA n b * evalL (evalA n) bs) :=
              Nat.mul_le_mul ha_ge (Nat.mul_le_mul hb_ge hbs_pos)
  · left
    push Not at hlin
    have hmonos : ∀ u ∈ normT t, u.2 = [0] := by
      intro u hu
      have ⟨hall0, hlen⟩ := hlin u hu
      have hu_ne : u.2 ≠ [] := fun he => hnc u.1 (by rwa [← he, Prod.eta])
      cases hu2 : u.2 with
      | nil => exact (hu_ne hu2).elim
      | cons a bs =>
        have ha0 : a = 0 := hall0 a (by rw [hu2]; exact List.mem_cons_self ..)
        subst ha0
        cases bs with
        | nil => rfl
        | cons _ _ => simp [hu2] at hlen
    cases h : normT t with
    | nil => exact (hne h).elim
    | cons u us =>
      have hu_m : u.2 = [0] := hmonos u (by rw [h]; exact List.mem_cons_self ..)
      cases us with
      | nil =>
        refine ⟨u.1, hg.pos u (by rw [h]; exact List.mem_cons_self ..), ?_⟩
        cases u; simp_all
      | cons v vs =>
        have hv_m : v.2 = [0] := hmonos v (by rw [h]; simp)
        have hlt := (List.pairwise_cons.mp (by rw [h] at hg; exact hg.sorted)).1 v (List.mem_cons_self ..)
        rw [hu_m, hv_m] at hlt
        exact (lt_irrefl _ hlt).elim

/-! ### Main grouping theorem -/

private def isLinAtom (a : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ a = 2 * encP [(m, [0])] + 1

private noncomputable def linCoeff (a : ℕ) : ℕ := by
  classical
  exact if h : ∃ m : ℕ, 0 < m ∧ a = 2 * encP [(m, [0])] + 1 then Classical.choose h else 0

private lemma evalA_lin {n a m : ℕ} (ha : a = 2 * encP [(m, [0])] + 1) :
    evalA n a = (m * n).factorial := by
  subst ha
  rw [evalA_encP]
  simp [evalP, evalL, evalA_zero]

private lemma linCoeff_eq {m : ℕ} (hm : 0 < m) :
    linCoeff (2 * encP [(m, [0])] + 1) = m := by
  unfold linCoeff
  split_ifs with h
  · have hspec := Classical.choose_spec h
    have heq : ([(m, [0])] : P) = [(Classical.choose h, [0])] := encP_inj (by omega)
    exact (List.cons.inj heq).1 |> congrArg Prod.fst |>.symm
  · exact (h ⟨m, hm, rfl⟩).elim

private noncomputable def decSig (k : ℕ) : L := by
  classical
  exact if h : ∃ l : L, encL l = k then Classical.choose h else []

private lemma decSig_encL (l : L) : decSig (encL l) = l := by
  unfold decSig
  split_ifs with h
  · exact encL_inj (Classical.choose_spec h)
  · exact (h ⟨l, rfl⟩).elim

private lemma evalL_decompose (A B : Finset ℕ) (l : L) (n : ℕ)
    (hl_mem : ∀ a ∈ l, a = 0 ∨ (∃ m ∈ A, a = 2 * encP [(m, [0])] + 1) ∨
      (∃ b ∈ B, a = 2 * b + 1))
    (hAB_disj : ∀ m ∈ A, ∀ b ∈ B, encP [(m, [0])] ≠ b)
    (t : ℕ → Term)
    (ht_eq : ∀ b ∈ B, encP (normT (t b)) = b)
    (ht_val : ∀ b ∈ B, validT (t b)) :
    (evalL (evalA n) l : ℤ) =
      (n : ℤ) ^ l.count 0 *
      (∏ a ∈ A, ((a * n).factorial : ℤ) ^ l.count (2 * encP [(a, [0])] + 1)) *
      (∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ l.count (2 * b + 1)) := by
  induction l with
  | nil => simp [evalL]
  | cons x xs ih =>
    have ih' := ih (fun a ha => hl_mem a (List.mem_cons_of_mem _ ha))
    simp only [evalL, Nat.cast_mul, ih']
    rcases hl_mem x (List.mem_cons_self ..) with rfl | ⟨m, hmA, hxm⟩ | ⟨b, hbB, hxb⟩
    · rw [evalA_zero, List.count_cons_self, pow_succ']
      have hcA : ∀ a ∈ A, (0 :: xs).count (2 * encP [(a, [0])] + 1) = xs.count (2 * encP [(a, [0])] + 1) := by
        intro a _; exact List.count_cons_of_ne (by omega)
      have hcB : ∀ b ∈ B, (0 :: xs).count (2 * b + 1) = xs.count (2 * b + 1) := by
        intro b _; exact List.count_cons_of_ne (by omega)
      have hpA : (∏ a ∈ A, ((a * n).factorial : ℤ) ^ (0 :: xs).count (2 * encP [(a, [0])] + 1)) =
          ∏ a ∈ A, ((a * n).factorial : ℤ) ^ xs.count (2 * encP [(a, [0])] + 1) :=
        prod_congr rfl (fun a ha => by rw [hcA a ha])
      have hpB : (∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ (0 :: xs).count (2 * b + 1)) =
          ∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ xs.count (2 * b + 1) :=
        prod_congr rfl (fun b hb => by rw [hcB b hb])
      rw [hpA, hpB]
      ring
    · subst hxm
      rw [evalA_lin rfl]
      have hc0 : ((2 * encP [(m, [0])] + 1) :: xs).count 0 = xs.count 0 :=
        List.count_cons_of_ne (by omega)
      have hcB : ∀ b ∈ B, ((2 * encP [(m, [0])] + 1) :: xs).count (2 * b + 1) = xs.count (2 * b + 1) := by
        intro b hb
        exact List.count_cons_of_ne (fun e => hAB_disj m hmA b hb (by omega))
      have hcA : (∏ a ∈ A, ((a * n).factorial : ℤ) ^ ((2 * encP [(m, [0])] + 1) :: xs).count (2 * encP [(a, [0])] + 1)) =
          ((m * n).factorial : ℤ) *
          (∏ a ∈ A, ((a * n).factorial : ℤ) ^ xs.count (2 * encP [(a, [0])] + 1)) := by
        rw [← Finset.mul_prod_erase A _ hmA, ← Finset.mul_prod_erase A _ hmA]
        simp only [List.count_cons_self, pow_succ']
        have herase : ∀ a ∈ A.erase m,
            ((2 * encP [(m, [0])] + 1) :: xs).count (2 * encP [(a, [0])] + 1) =
            xs.count (2 * encP [(a, [0])] + 1) := by
          intro a ha
          have hne_am : a ≠ m := (mem_erase.mp ha).1
          apply List.count_cons_of_ne
          intro e
          have := encP_inj (by omega : encP [(a, [0])] = encP [(m, [0])])
          simp at this
          exact hne_am this
        rw [prod_congr rfl (fun a ha => by rw [herase a ha])]
        ring
      have hpB : (∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ ((2 * encP [(m, [0])] + 1) :: xs).count (2 * b + 1)) =
          ∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ xs.count (2 * b + 1) :=
        prod_congr rfl (fun b hb => by rw [hcB b hb])
      rw [hc0, hcA, hpB]
      ring
    · subst hxb
      have hev : evalA n (2 * b + 1) = ((t b).eval (fun _ => n)).factorial := by
        conv_lhs => rw [← ht_eq b hbB]
        rw [evalA_encP, evalP_normT_sound (t b) (ht_val b hbB) n]
      rw [hev]
      have hc0 : ((2 * b + 1) :: xs).count 0 = xs.count 0 := List.count_cons_of_ne (by omega)
      have hcA : ∀ a ∈ A, ((2 * b + 1) :: xs).count (2 * encP [(a, [0])] + 1) = xs.count (2 * encP [(a, [0])] + 1) := by
        intro a ha
        exact List.count_cons_of_ne (fun e => hAB_disj a ha b hbB (by omega))
      have hcB : (∏ b' ∈ B, (((t b').eval (fun _ => n)).factorial : ℤ) ^ ((2 * b + 1) :: xs).count (2 * b' + 1)) =
          (((t b).eval (fun _ => n)).factorial : ℤ) *
          (∏ b' ∈ B, (((t b').eval (fun _ => n)).factorial : ℤ) ^ xs.count (2 * b' + 1)) := by
        rw [← Finset.mul_prod_erase B _ hbB, ← Finset.mul_prod_erase B _ hbB]
        simp only [List.count_cons_self, pow_succ']
        have herase : ∀ b' ∈ B.erase b,
            ((2 * b + 1) :: xs).count (2 * b' + 1) = xs.count (2 * b' + 1) := by
          intro b' hb'
          have hne_bb : b' ≠ b := (mem_erase.mp hb').1
          exact List.count_cons_of_ne (by omega)
        rw [prod_congr rfl (fun b' hb' => by rw [herase b' hb'])]
        ring
      have hpA : (∏ a ∈ A, ((a * n).factorial : ℤ) ^ ((2 * b + 1) :: xs).count (2 * encP [(a, [0])] + 1)) =
          ∏ a ∈ A, ((a * n).factorial : ℤ) ^ xs.count (2 * encP [(a, [0])] + 1) :=
        prod_congr rfl (fun a ha => by rw [hcA a ha])
      rw [hc0, hcB, hpA]
      ring

private noncomputable def polyOf (q : P) (k : ℕ) : ℤ[X] :=
  match q with
  | [] => 0
  | t :: rest =>
    (if encL (t.2.filter (· ≠ 0)) = k then C (t.1 : ℤ) * X ^ (t.2.count 0) else 0) +
    polyOf rest k

private lemma eval_polyOf (q : P) (k n : ℕ) :
    eval (n : ℤ) (polyOf q k) =
      match q with
      | [] => 0
      | t :: rest =>
        (if encL (t.2.filter (· ≠ 0)) = k then (t.1 : ℤ) * (n : ℤ) ^ (t.2.count 0) else 0) +
        eval (n : ℤ) (polyOf rest k) := by
  cases q with
  | nil => simp [polyOf]
  | cons t rest =>
    simp only [polyOf, eval_add]
    split_ifs <;> simp

private lemma coeff_polyOf (q : P) (s_l : L) (d : ℕ) (hq : ∀ t ∈ q, t.2.Pairwise (· ≤ ·))
    (hs0 : ∀ a ∈ s_l, a ≠ 0) :
    (polyOf q (encL s_l)).coeff d = (coeff q (List.replicate d 0 ++ s_l) : ℤ) := by
  induction q with
  | nil => simp [polyOf, coeff]
  | cons t rest ih =>
    have ht_s := hq t (List.mem_cons_self ..)
    have hr_s := fun u hu => hq u (List.mem_cons_of_mem _ hu)
    simp only [polyOf, coeff_add, ih hr_s, coeff, Nat.cast_add]
    congr 1
    by_cases he : encL (t.2.filter (· ≠ 0)) = encL s_l
    · have hf : t.2.filter (· ≠ 0) = s_l := encL_inj he
      simp only [he, ↓reduceIte, coeff_C_mul, coeff_X_pow]
      by_cases hd : d = t.2.count 0
      · subst hd
        have hl : t.2 = List.replicate (t.2.count 0) 0 ++ s_l := by
          rw [← hf]; exact sorted_eq_replicate_append_filter ht_s
        rw [if_pos rfl, if_pos hl, mul_one]
      · have hl : t.2 ≠ List.replicate d 0 ++ s_l := by
          intro h
          have h1 := sorted_eq_replicate_append_filter ht_s
          rw [hf] at h1
          have := congrArg (List.count 0) (h1.symm.trans h)
          have hsc : s_l.count 0 = 0 := List.count_eq_zero.mpr (fun hm => hs0 0 hm rfl)
          rw [List.count_append, List.count_replicate_self, hsc, add_zero,
              List.count_append, List.count_replicate_self, hsc, add_zero] at this
          exact hd this.symm
        rw [if_neg hd, if_neg hl]
        simp
    · have hl : t.2 ≠ List.replicate d 0 ++ s_l := by
        intro h
        apply he
        congr 1
        rw [h, List.filter_append]
        have hf1 : (List.replicate d 0).filter (· ≠ 0) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro a ha
          have ha0 : a = 0 := (List.mem_replicate.mp ha).2
          simp [ha0]
        have hf2 : s_l.filter (· ≠ 0) = s_l :=
          List.filter_eq_self.mpr (fun a ha => by exact decide_eq_true (hs0 a ha))
        rw [hf1, hf2, List.nil_append]
      rw [if_neg he, if_neg hl, coeff_zero, Nat.cast_zero]

private lemma sum_polyOf_eq (q : P) (S : Finset ℕ) (n : ℕ)
    (hS : ∀ t ∈ q, encL (t.2.filter (· ≠ 0)) ∈ S)
    (A B : Finset ℕ)
    (hAB_disj : ∀ m ∈ A, ∀ b ∈ B, encP [(m, [0])] ≠ b)
    (t : ℕ → Term)
    (ht_eq : ∀ b ∈ B, encP (normT (t b)) = b)
    (ht_val : ∀ b ∈ B, validT (t b))
    (hq_mem : ∀ u ∈ q, ∀ a ∈ u.2, a = 0 ∨ (∃ m ∈ A, a = 2 * encP [(m, [0])] + 1) ∨
      (∃ b ∈ B, a = 2 * b + 1)) :
    ∑ k ∈ S, (eval (n : ℤ) (polyOf q k) *
        ∏ a ∈ A, ((a * n).factorial : ℤ) ^ (decSig k).count (2 * encP [(a, [0])] + 1)) *
      ∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ (decSig k).count (2 * b + 1) =
    (evalP (evalA n) q : ℤ) := by
  induction q with
  | nil => simp [polyOf, evalP]
  | cons u rest ih =>
    have hmem_u : encL (u.2.filter (· ≠ 0)) ∈ S := hS u (List.mem_cons_self ..)
    have hS_r : ∀ w ∈ rest, encL (w.2.filter (· ≠ 0)) ∈ S := fun w hw => hS w (List.mem_cons_of_mem _ hw)
    have hq_r := fun w hw => hq_mem w (List.mem_cons_of_mem _ hw)
    have ih' := ih hS_r hq_r
    simp only [evalP, Nat.cast_add, Nat.cast_mul]
    rw [← ih']
    have hsplit : ∀ k ∈ S,
        (eval (n : ℤ) (polyOf (u :: rest) k) *
          ∏ a ∈ A, ((a * n).factorial : ℤ) ^ (decSig k).count (2 * encP [(a, [0])] + 1)) *
          ∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ (decSig k).count (2 * b + 1) =
        ((if encL (u.2.filter (· ≠ 0)) = k then (u.1 : ℤ) * (n : ℤ) ^ u.2.count 0 else 0) *
          ∏ a ∈ A, ((a * n).factorial : ℤ) ^ (decSig k).count (2 * encP [(a, [0])] + 1)) *
          ∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ (decSig k).count (2 * b + 1) +
        (eval (n : ℤ) (polyOf rest k) *
          ∏ a ∈ A, ((a * n).factorial : ℤ) ^ (decSig k).count (2 * encP [(a, [0])] + 1)) *
          ∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ (decSig k).count (2 * b + 1) := by
      intro k _
      rw [eval_polyOf]
      ring
    rw [sum_congr rfl hsplit, sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single (encL (u.2.filter (· ≠ 0)))]
    · rw [if_pos rfl, decSig_encL]
      have hcntA : ∀ a ∈ A, (u.2.filter (· ≠ 0)).count (2 * encP [(a, [0])] + 1) =
          u.2.count (2 * encP [(a, [0])] + 1) := by
        intro a _
        rw [List.count_filter]
        simp
      have hcntB : ∀ b ∈ B, (u.2.filter (· ≠ 0)).count (2 * b + 1) =
          u.2.count (2 * b + 1) := by
        intro b _
        rw [List.count_filter]
        simp
      have hpA : (∏ a ∈ A, ((a * n).factorial : ℤ) ^ (u.2.filter (· ≠ 0)).count (2 * encP [(a, [0])] + 1)) =
          ∏ a ∈ A, ((a * n).factorial : ℤ) ^ u.2.count (2 * encP [(a, [0])] + 1) :=
        prod_congr rfl (fun a ha => by rw [hcntA a ha])
      have hpB : (∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ (u.2.filter (· ≠ 0)).count (2 * b + 1)) =
          ∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ u.2.count (2 * b + 1) :=
        prod_congr rfl (fun b hb => by rw [hcntB b hb])
      rw [hpA, hpB, evalL_decompose A B u.2 n (hq_mem u (List.mem_cons_self ..)) hAB_disj t ht_eq ht_val]
      ring
    · intro k _ hne
      rw [if_neg hne.symm, zero_mul, zero_mul]
    · intro hnot
      exact (hnot hmem_u).elim

theorem solve_H1 :
    ∀ x y, validT x → validT y → normT x ≠ normT y →
    ∃ (s A B : Finset ℕ) (u v : ℕ → ℕ → ℕ) (p : ℕ → ℤ[X]) (t : ℕ → Term),
      let g b n := (t b).eval (fun _ => n)
      s.Nonempty ∧ (∀ a ∈ A, 0 < a) ∧ (∀ k ∈ s, p k ≠ 0) ∧
      (∀ b ∈ B, validT (t b) ∧ (∀ c, (c, []) ∉ normT (t b)) ∧ ∀ᶠ n in atTop, n ^ 2 ≤ g b n) ∧
      Set.InjOn (normT ∘ t) ↑B ∧
      (∀ k ∈ s, ∀ l ∈ s, k ≠ l →
        (∃ a ∈ A, u k a ≠ u l a) ∨ ∃ b ∈ B, v k b ≠ v l b) ∧
      ∀ n : ℕ, (∑ k ∈ s, (eval (n : ℤ) (p k) * ∏ a ∈ A, ((a * n).factorial : ℤ) ^ u k a) *
        ∏ b ∈ B, ((g b n).factorial : ℤ) ^ v k b) =
        (x.eval (fun _ => n) : ℤ) - y.eval (fun _ => n) := by
  classical
  intro x y hx hy hne
  have hgx := goodP_normT hx
  have hgy := goodP_normT hy
  let atoms : Finset ℕ := ((normT x ++ normT y).flatMap Prod.snd).toFinset
  let A : Finset ℕ := (atoms.filter isLinAtom).image linCoeff
  let B : Finset ℕ := (atoms.filter (fun a => a ≠ 0 ∧ ¬ isLinAtom a)).image (· / 2)
  let t : ℕ → Term := fun b =>
    if h : ∃ tr : Term, validT tr ∧ normT tr ≠ [] ∧ (∀ c, (c, []) ∉ normT tr) ∧ encP (normT tr) = b
    then Classical.choose h else .zero
  have hB_spec : ∀ b ∈ B, validT (t b) ∧ normT (t b) ≠ [] ∧
      (∀ c, (c, []) ∉ normT (t b)) ∧ encP (normT (t b)) = b ∧
      ∀ᶠ n in atTop, n ^ 2 ≤ (t b).eval (fun _ => n) := by
    intro b hb
    obtain ⟨a, ha_f, rfl⟩ := mem_image.mp hb
    obtain ⟨ha_mem, ha_ne0, ha_nlin⟩ := mem_filter.mp ha_f
    have ha_in : a ∈ (normT x ++ normT y).flatMap Prod.snd := List.mem_toFinset.mp ha_mem
    obtain ⟨u, hu_mem, ha_u⟩ := List.mem_flatMap.mp ha_in
    have ha_good : GoodAtom a := by
      rcases List.mem_append.mp hu_mem with hux | huy
      · exact hgx.atoms u hux a ha_u
      · exact hgy.atoms u huy a ha_u
    rcases ha_good with rfl | ⟨tr, hvtr, hnetr, hnctr, ha_eq⟩
    · exact (ha_ne0 rfl).elim
    · have hb_eq : a / 2 = encP (normT tr) := by omega
      have hex : ∃ tr' : Term, validT tr' ∧ normT tr' ≠ [] ∧ (∀ c, (c, []) ∉ normT tr') ∧
          encP (normT tr') = a / 2 := ⟨tr, hvtr, hnetr, hnctr, hb_eq.symm⟩
      have hts : validT (t (a / 2)) ∧ normT (t (a / 2)) ≠ [] ∧ (∀ c, (c, []) ∉ normT (t (a / 2))) ∧
          encP (normT (t (a / 2))) = a / 2 := by
        simp only [t, hex, ↓reduceDIte]
        exact Classical.choose_spec hex
      have hsq : ∀ᶠ n in atTop, n ^ 2 ≤ (t (a / 2)).eval (fun _ => n) := by
        rcases linear_or_sq hts.1 hts.2.1 hts.2.2.1 with ⟨m, hm, hnorm⟩ | hsq
        · exfalso
          apply ha_nlin
          refine ⟨m, hm, ?_⟩
          have : encP (normT tr) = encP [(m, [0])] := by
            rw [← hb_eq, ← hts.2.2.2, hnorm]
          omega
        · exact hsq
      exact ⟨hts.1, hts.2.1, hts.2.2.1, hts.2.2.2, hsq⟩
  have hA_pos : ∀ a ∈ A, 0 < a := by
    intro m hm
    obtain ⟨a, ha_f, rfl⟩ := mem_image.mp hm
    obtain ⟨_, m', hm', ha_eq⟩ := mem_filter.mp ha_f
    rw [ha_eq, linCoeff_eq hm']
    exact hm'
  have hAB_disj : ∀ m ∈ A, ∀ b ∈ B, encP [(m, [0])] ≠ b := by
    intro m hm b hb heq
    obtain ⟨a, ha_f, rfl⟩ := mem_image.mp hb
    obtain ⟨_, _, ha_nlin⟩ := mem_filter.mp ha_f
    have hodd : a % 2 = 1 := by
      have ha_in := List.mem_toFinset.mp (mem_filter.mp ha_f).1
      obtain ⟨u, hu_mem, ha_u⟩ := List.mem_flatMap.mp ha_in
      have ha_good : GoodAtom a := by
        rcases List.mem_append.mp hu_mem with hux | huy
        · exact hgx.atoms u hux a ha_u
        · exact hgy.atoms u huy a ha_u
      rcases ha_good with rfl | ⟨_, _, _, _, ha_eq⟩
      · exact ((mem_filter.mp ha_f).2.1 rfl).elim
      · omega
    exact ha_nlin ⟨m, hA_pos m hm, by omega⟩
  have hatom_class : ∀ a ∈ atoms, a = 0 ∨ (∃ m ∈ A, a = 2 * encP [(m, [0])] + 1) ∨
      (∃ b ∈ B, a = 2 * b + 1) := by
    intro a ha
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · by_cases hlin : isLinAtom a
      · right; left
        obtain ⟨m, hm, ha_eq⟩ := hlin
        refine ⟨m, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, ⟨m, hm, ha_eq⟩⟩, ?_⟩, ha_eq⟩
        rw [ha_eq, linCoeff_eq hm]
      · right; right
        have ha_in := List.mem_toFinset.mp ha
        obtain ⟨u, hu_mem, ha_u⟩ := List.mem_flatMap.mp ha_in
        have ha_good : GoodAtom a := by
          rcases List.mem_append.mp hu_mem with hux | huy
          · exact hgx.atoms u hux a ha_u
          · exact hgy.atoms u huy a ha_u
        rcases ha_good with rfl | ⟨_, _, _, _, ha_eq⟩
        · exact (ha0 rfl).elim
        · exact ⟨a / 2, mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, ha0, hlin⟩, rfl⟩, by omega⟩
  let S_all : Finset ℕ := ((normT x ++ normT y).map (fun u => encL (u.2.filter (· ≠ 0)))).toFinset
  let p : ℕ → ℤ[X] := fun k => polyOf (normT x) k - polyOf (normT y) k
  let s : Finset ℕ := S_all.filter (fun k => p k ≠ 0)
  let u : ℕ → ℕ → ℕ := fun k a => (decSig k).count (2 * encP [(a, [0])] + 1)
  let v : ℕ → ℕ → ℕ := fun k b => (decSig k).count (2 * b + 1)
  refine ⟨s, A, B, u, v, p, t, ?_, hA_pos, ?_, ?_, ?_, ?_, ?_⟩
  · -- s.Nonempty
    have hdiff : ∃ l₀ : L, coeff (normT x) l₀ ≠ coeff (normT y) l₀ := by
      by_contra! hall
      exact hne (eq_of_coeff_eq hgx.sorted hgy.sorted hgx.pos hgy.pos hall)
    obtain ⟨l₀, hl₀⟩ := hdiff
    have hex_in : ∃ t₀ ∈ normT x ++ normT y, t₀.2 = l₀ := by
      by_cases hx0 : 0 < coeff (normT x) l₀
      · obtain ⟨t₀, ht₀, he, _⟩ := exists_mem_of_coeff_pos hx0
        exact ⟨t₀, List.mem_append_left _ ht₀, he⟩
      · have hy0 : 0 < coeff (normT y) l₀ := by omega
        obtain ⟨t₀, ht₀, he, _⟩ := exists_mem_of_coeff_pos hy0
        exact ⟨t₀, List.mem_append_right _ ht₀, he⟩
    obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hex_in
    have hl₀_sorted : l₀.Pairwise (· ≤ ·) := by
      rw [← ht₀_eq]
      rcases List.mem_append.mp ht₀_mem with htx | hty
      · exact hgx.mono_sorted t₀ htx
      · exact hgy.mono_sorted t₀ hty
    let s_l := l₀.filter (· ≠ 0)
    let k₀ := encL s_l
    have hk₀_mem : k₀ ∈ S_all := by
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨t₀, ht₀_mem, ?_⟩)
      simp [k₀, s_l, ht₀_eq]
    have hpk₀ : p k₀ ≠ 0 := by
      intro hz
      have hc := congrArg (fun q : ℤ[X] => q.coeff (l₀.count 0)) hz
      simp only [p, coeff_sub, coeff_zero] at hc
      have hs_nz : ∀ a ∈ s_l, a ≠ 0 := fun a ha => by simpa [s_l] using (List.mem_filter.mp ha).2
      have hx_c := coeff_polyOf (normT x) s_l (l₀.count 0) hgx.mono_sorted hs_nz
      have hy_c := coeff_polyOf (normT y) s_l (l₀.count 0) hgy.mono_sorted hs_nz
      rw [hx_c, hy_c, ← sorted_eq_replicate_append_filter hl₀_sorted] at hc
      have : coeff (normT x) l₀ = coeff (normT y) l₀ := by exact_mod_cast (sub_eq_zero.mp hc)
      exact hl₀ this
    exact ⟨k₀, mem_filter.mpr ⟨hk₀_mem, hpk₀⟩⟩
  · -- ∀ k ∈ s, p k ≠ 0
    intro k hk; exact (mem_filter.mp hk).2
  · -- B spec
    intro b hb
    obtain ⟨h1, _, h3, _, h5⟩ := hB_spec b hb
    exact ⟨h1, h3, h5⟩
  · -- InjOn (normT ∘ t) B
    intro b₁ hb₁ b₂ hb₂ heq
    have h1 := (hB_spec b₁ hb₁).2.2.2.1
    have h2 := (hB_spec b₂ hb₂).2.2.2.1
    rw [← h1, ← h2]
    exact congrArg encP heq
  · -- Distinct signatures differ on some exponent in A or B
    intro k hk l hl hkl
    have hk_S := (mem_filter.mp hk).1
    have hl_S := (mem_filter.mp hl).1
    obtain ⟨uk, huk_mem, huk_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hk_S)
    obtain ⟨ul, hul_mem, hul_eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hl_S)
    have hsk_sorted : (uk.2.filter (· ≠ 0)).Pairwise (· ≤ ·) := by
      rcases List.mem_append.mp huk_mem with h | h
      · exact (hgx.mono_sorted uk h).filter _
      · exact (hgy.mono_sorted uk h).filter _
    have hsl_sorted : (ul.2.filter (· ≠ 0)).Pairwise (· ≤ ·) := by
      rcases List.mem_append.mp hul_mem with h | h
      · exact (hgx.mono_sorted ul h).filter _
      · exact (hgy.mono_sorted ul h).filter _
    have hne_list : uk.2.filter (· ≠ 0) ≠ ul.2.filter (· ≠ 0) := by
      intro e
      apply hkl
      rw [← huk_eq, ← hul_eq, e]
    have hdiff_cnt : ∃ a₀ : ℕ,
        (uk.2.filter (· ≠ 0)).count a₀ ≠ (ul.2.filter (· ≠ 0)).count a₀ := by
      by_contra! hall
      exact hne_list (eq_of_count_eq_sorted hsk_sorted hsl_sorted hall)
    obtain ⟨a₀, ha₀_ne⟩ := hdiff_cnt
    have ha₀_atoms : a₀ ∈ atoms := by
      have hm : a₀ ∈ uk.2.filter (· ≠ 0) ∨ a₀ ∈ ul.2.filter (· ≠ 0) := by
        by_contra! h
        have h1 : (uk.2.filter (· ≠ 0)).count a₀ = 0 := List.count_eq_zero.mpr h.1
        have h2 : (ul.2.filter (· ≠ 0)).count a₀ = 0 := List.count_eq_zero.mpr h.2
        exact ha₀_ne (h1.trans h2.symm)
      apply List.mem_toFinset.mpr
      rcases hm with h | h
      · exact List.mem_flatMap.mpr ⟨uk, huk_mem, List.mem_of_mem_filter h⟩
      · exact List.mem_flatMap.mpr ⟨ul, hul_mem, List.mem_of_mem_filter h⟩
    have ha₀_ne0 : a₀ ≠ 0 := by
      by_contra h0
      subst h0
      have h1 : (uk.2.filter (· ≠ 0)).count 0 = 0 := List.count_eq_zero.mpr (by simp)
      have h2 : (ul.2.filter (· ≠ 0)).count 0 = 0 := List.count_eq_zero.mpr (by simp)
      exact ha₀_ne (h1.trans h2.symm)
    rcases (hatom_class a₀ ha₀_atoms).resolve_left ha₀_ne0 with ⟨m, hmA, rfl⟩ | ⟨b, hbB, rfl⟩
    · left
      refine ⟨m, hmA, ?_⟩
      change (decSig k).count (2 * encP [(m, [0])] + 1) ≠ (decSig l).count (2 * encP [(m, [0])] + 1)
      rw [← huk_eq, ← hul_eq, decSig_encL, decSig_encL]
      exact ha₀_ne
    · right
      refine ⟨b, hbB, ?_⟩
      change (decSig k).count (2 * b + 1) ≠ (decSig l).count (2 * b + 1)
      rw [← huk_eq, ← hul_eq, decSig_encL, decSig_encL]
      exact ha₀_ne
  · -- Pointwise sum identity for all n : ℕ
    intro n
    have hsum_eq_all :
        ∑ k ∈ s, (eval (n : ℤ) (p k) * ∏ a ∈ A, ((a * n).factorial : ℤ) ^ u k a) *
          ∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ v k b =
        ∑ k ∈ S_all, (eval (n : ℤ) (p k) * ∏ a ∈ A, ((a * n).factorial : ℤ) ^ u k a) *
          ∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ v k b := by
      apply Finset.sum_subset (filter_subset _ _)
      intro k hk hnot
      have hp0 : p k = 0 := by
        by_contra h
        exact hnot (mem_filter.mpr ⟨hk, h⟩)
      simp [hp0]
    rw [hsum_eq_all]
    have hsplit : ∀ k ∈ S_all,
        (eval (n : ℤ) (p k) * ∏ a ∈ A, ((a * n).factorial : ℤ) ^ u k a) *
          ∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ v k b =
        (eval (n : ℤ) (polyOf (normT x) k) * ∏ a ∈ A, ((a * n).factorial : ℤ) ^ u k a) *
          ∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ v k b -
        (eval (n : ℤ) (polyOf (normT y) k) * ∏ a ∈ A, ((a * n).factorial : ℤ) ^ u k a) *
          ∏ b ∈ B, (((t b).eval (fun _ => n)).factorial : ℤ) ^ v k b := by
      intro k _
      simp only [p, eval_sub]
      ring
    rw [sum_congr rfl hsplit, sum_sub_distrib]
    have hx_sum := sum_polyOf_eq (normT x) S_all n
      (fun w hw => List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, List.mem_append_left _ hw, rfl⟩))
      A B hAB_disj t (fun b hb => (hB_spec b hb).2.2.2.1) (fun b hb => (hB_spec b hb).1)
      (fun w hw a ha => hatom_class a (List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨w, List.mem_append_left _ hw, ha⟩)))
    have hy_sum := sum_polyOf_eq (normT y) S_all n
      (fun w hw => List.mem_toFinset.mpr (List.mem_map.mpr ⟨w, List.mem_append_right _ hw, rfl⟩))
      A B hAB_disj t (fun b hb => (hB_spec b hb).2.2.2.1) (fun b hb => (hB_spec b hb).1)
      (fun w hw a ha => hatom_class a (List.mem_toFinset.mpr
        (List.mem_flatMap.mpr ⟨w, List.mem_append_right _ hw, ha⟩)))
    rw [hx_sum, hy_sum, evalP_normT_sound x hx n, evalP_normT_sound y hy n]

end OMA.Sol_mo_486328_R1_H1_R2_H1

theorem OMA.solution : OMA.R_mo_486328_R1_H1_R2.H1 :=
  OMA.Sol_mo_486328_R1_H1_R2_H1.solve_H1
