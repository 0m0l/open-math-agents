import OMAStatements.S_mo_218028
import Mathlib
-- Credit: @pankajarm

namespace OMA.X245w1C
open OMA.S_mo_218028

def ind (R : Rect) (x y : Nat) : Nat :=
  if R.x0 ≤ x ∧ x < R.x1 ∧ R.y0 ≤ y ∧ y < R.y1 then 1 else 0

def cnt : List Rect → Nat → Nat → Nat
  | [], _, _ => 0
  | T :: l, x, y => ind T x y + cnt l x y

theorem ind_le (R : Rect) (x y : Nat) : ind R x y ≤ 1 := by
  unfold ind; split_ifs <;> omega

theorem ind_eq_one (R : Rect) (x y : Nat) : ind R x y = 1 ↔ R.contains x y := by
  unfold ind Rect.contains; split_ifs with h <;> simp [h]

theorem ind_eq_zero (R : Rect) (x y : Nat) : ind R x y = 0 ↔ ¬ R.contains x y := by
  unfold ind Rect.contains; split_ifs with h <;> simp [h]

@[simp] theorem cnt_nil (x y : Nat) : cnt [] x y = 0 := rfl
@[simp] theorem cnt_cons (T : Rect) (l : List Rect) (x y : Nat) :
    cnt (T :: l) x y = ind T x y + cnt l x y := rfl

theorem cnt_append (l1 l2 : List Rect) (x y : Nat) :
    cnt (l1 ++ l2) x y = cnt l1 x y + cnt l2 x y := by
  induction l1 with
  | nil => simp
  | cons a l ih => simp [ih]; omega

theorem cnt_perm {l1 l2 : List Rect} (h : List.Perm l1 l2) (x y : Nat) :
    cnt l1 x y = cnt l2 x y := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp; omega
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem cnt_eq_zero (l : List Rect) (x y : Nat) :
    cnt l x y = 0 ↔ ∀ T ∈ l, ¬ T.contains x y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [cnt_cons, List.mem_cons, forall_eq_or_imp]
    rw [← ih, ← ind_eq_zero]
    omega

theorem uniq_iff (l : List Rect) (x y : Nat) :
    (∃ i : Fin l.length, (l.get i).contains x y ∧
      ∀ j : Fin l.length, (l.get j).contains x y → j = i) ↔ cnt l x y = 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [cnt_cons]
    by_cases ha : a.contains x y
    · have h1 : ind a x y = 1 := (ind_eq_one a x y).2 ha
      rw [h1]
      constructor
      · rintro ⟨i, _, hu⟩
        have hi0 : i = ⟨0, by simp⟩ := (hu ⟨0, by simp⟩ ha).symm
        have : cnt l x y = 0 := by
          rw [cnt_eq_zero]
          intro T hT hT'
          obtain ⟨⟨k, hk⟩, rfl⟩ := List.get_of_mem hT
          have := hu ⟨k+1, by simp; omega⟩ hT'
          rw [hi0] at this
          simp [Fin.ext_iff] at this
        omega
      · intro h
        have h0 : cnt l x y = 0 := by omega
        rw [cnt_eq_zero] at h0
        refine ⟨⟨0, by simp⟩, ha, ?_⟩
        rintro ⟨_ | k, hk⟩ hj
        · rfl
        · exact absurd hj (h0 _ (List.get_mem l ⟨k, by simpa using hk⟩))
    · have h1 : ind a x y = 0 := (ind_eq_zero a x y).2 ha
      rw [h1, zero_add, ← ih]
      constructor
      · rintro ⟨⟨_ | k, hk⟩, hi, hu⟩
        · exact absurd hi ha
        · refine ⟨⟨k, by simpa using hk⟩, hi, ?_⟩
          intro j hj
          have := hu ⟨j.1+1, by simp⟩ hj
          simp [Fin.ext_iff] at this
          exact Fin.ext this
      · rintro ⟨⟨k, hk⟩, hi, hu⟩
        refine ⟨⟨k+1, by simpa using hk⟩, hi, ?_⟩
        rintro ⟨_ | j, hj⟩ hj'
        · exact absurd hj' ha
        · have := hu ⟨j, by simpa using hj⟩ hj'
          simp [Fin.ext_iff] at this
          simp [this]

theorem diss_iff (R : Rect) (Rs : List Rect) :
    IsDissection R Rs ↔ ∀ x y, cnt Rs x y = ind R x y := by
  constructor
  · rintro ⟨h1, h2⟩ x y
    by_cases hR : R.contains x y
    · rw [(ind_eq_one R x y).2 hR, ← uniq_iff]; exact h2 x y hR
    · rw [(ind_eq_zero R x y).2 hR, cnt_eq_zero]
      intro T hT hT'
      exact hR (h1 T hT x y hT')
  · intro h
    refine ⟨?_, ?_⟩
    · intro S hS x y hSc
      rw [← ind_eq_one, ← h x y]
      have : cnt Rs x y ≠ 0 := by
        rw [Ne, cnt_eq_zero]; push Not; exact ⟨S, hS, hSc⟩
      have := ind_le R x y
      rw [← h x y] at this
      omega
    · intro x y hR
      rw [uniq_iff, h, ind_eq_one]; exact hR

theorem cnt_split (l : List Rect) (i : Nat) (hi : i < l.length) (x y : Nat) :
    cnt l x y = cnt (l.take i) x y + ind (l.get ⟨i, hi⟩) x y + cnt (l.drop (i+1)) x y := by
  conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
  rw [cnt_append, cnt_cons]
  simp only [List.get_eq_getElem]
  omega

theorem op_unit (R : Rect) : IsDissection R [R] := by
  rw [diss_iff]; intro x y; simp

theorem op_closure (R : Rect) (Rs Ts : List Rect) (i : Nat) (hi : i < Rs.length) :
    IsDissection R Rs → IsDissection (Rs.get ⟨i, hi⟩) Ts →
      IsDissection R (substAt Rs i Ts) := by
  rw [diss_iff, diss_iff, diss_iff]
  intro h1 h2 x y
  rw [← h1, cnt_split Rs i hi, substAt, cnt_append, cnt_append, h2]

theorem op_perm (R : Rect) (Rs Rs' : List Rect) :
    IsDissection R Rs → List.Perm Rs Rs' → IsDissection R Rs' := by
  rw [diss_iff, diss_iff]
  intro h hp x y
  rw [← cnt_perm hp, h]

theorem exists_split {α : Type} (l : List α) (k : Nat) (hk : k < l.length) :
    ∃ A r B, l = A ++ r :: B ∧ A.length = k :=
  ⟨l.take k, l[k], l.drop (k+1), by rw [← List.drop_eq_getElem_cons hk, List.take_append_drop],
    by simp; omega⟩

theorem substAt_eq (A B T : List Rect) (r : Rect) (k : Nat) (hk : A.length = k) :
    substAt (A ++ r :: B) k T = A ++ T ++ B := by
  subst hk
  simp [substAt, List.drop_append]

theorem op_seq (Rs Ts Us : List Rect) (i j : Nat) :
    i < Rs.length → j < Ts.length →
      substAt (substAt Rs i Ts) (i + j) Us = substAt Rs i (substAt Ts j Us) := by
  intro hi hj
  obtain ⟨A, r, B, rfl, hA⟩ := exists_split Rs i hi
  obtain ⟨C, t, D, rfl, hC⟩ := exists_split Ts j hj
  rw [substAt_eq A B _ r i hA, substAt_eq C D _ t j hC, substAt_eq A B _ r i hA]
  have := substAt_eq (A ++ C) (D ++ B) Us t (i + j) (by simp; omega)
  simp only [List.append_assoc, List.cons_append] at this ⊢
  exact this

theorem op_par (Rs Ts Us : List Rect) (i j : Nat) :
    i < j → j < Rs.length →
      substAt (substAt Rs i Ts) (j - 1 + Ts.length) Us = substAt (substAt Rs j Us) i Ts := by
  intro hij hj
  obtain ⟨A, r, B', rfl, hA⟩ := exists_split Rs i (by omega)
  have hB' : j - i - 1 < B'.length := by simp at hj; omega
  obtain ⟨M, s, B, rfl, hM⟩ := exists_split B' (j - i - 1) hB'
  have e1 := substAt_eq A (M ++ s :: B) Ts r i hA
  have e2 := substAt_eq (A ++ Ts ++ M) B Us s (j - 1 + Ts.length) (by simp; omega)
  have e3 := substAt_eq (A ++ r :: M) B Us s j (by simp; omega)
  have e4 := substAt_eq A (M ++ Us ++ B) Ts r i hA
  simp only [List.append_assoc, List.cons_append] at e1 e2 e3 e4 ⊢
  rw [e1, e2, e3, e4]

theorem decomp_iff (R : Rect) (Rs : List Rect) :
    IsDissection R Rs → (IsDecomposable R Rs ↔ HasProperCoarsening R Rs) := by
  intro _
  constructor
  · rintro ⟨Ps, Ts, i, hi, hP, hT, hd1, hd2, hperm⟩
    refine ⟨Ps.get ⟨i, hi⟩, Ts, Ps.take i ++ Ps.drop (i+1), hT, by simp; omega, ?_, hd2, ?_⟩
    · refine List.Perm.trans ?_ hperm
      simp only [substAt]
      have := (List.perm_append_comm (l₁ := Ps.take i) (l₂ := Ts)).append_right (Ps.drop (i+1))
      simpa [List.append_assoc] using this.symm
    · refine op_perm R Ps _ hd1 ?_
      have e : Ps = Ps.take i ++ Ps.get ⟨i, hi⟩ :: Ps.drop (i+1) := by
        simp only [List.get_eq_getElem]
        rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
      conv_lhs => rw [e]
      exact List.perm_middle
  · rintro ⟨S, Ts, Us, hT, hU, hperm, hd1, hd2⟩
    refine ⟨S :: Us, Ts, 0, by simp, by simp; omega, hT, hd2, hd1, ?_⟩
    simpa [substAt] using hperm

theorem sign_eq (p q i : Nat) : stasheffSign p q i = (-1 : Int) ^ (i * (q - 1) + p) := by
  unfold stasheffSign
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.mpr h)]
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]

theorem pm_eq (n : Nat) : (if n % 2 = 0 then (1 : Int) else -1) = (-1 : Int) ^ n := by
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.mpr h)]
  · rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]

theorem mem_enumPQ (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (k : Nat) (hk : k ≤ p) (t : W2Tree) :
    t ∈ enumW2ForPQ p q hp hq k hk ↔ t.p = p ∧ t.q = q ∧ t.i < k := by
  induction k with
  | zero => simp [enumW2ForPQ]
  | succ k ih =>
    simp only [enumW2ForPQ, List.mem_cons, ih (Nat.le_of_lt hk)]
    constructor
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · simp
      · exact ⟨h1, h2, by omega⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases hik : t.i = k
      · left
        cases t; simp_all
      · right; exact ⟨h1, h2, by omega⟩

theorem nodup_enumPQ (p q : Nat) (hp : 2 ≤ p) (hq : 2 ≤ q) (k : Nat) (hk : k ≤ p) :
    (enumW2ForPQ p q hp hq k hk).Nodup := by
  induction k with
  | zero => simp [enumW2ForPQ]
  | succ k ih =>
    simp only [enumW2ForPQ, List.nodup_cons, mem_enumPQ]
    exact ⟨by simp, ih _⟩

theorem mem_aux (n k : Nat) (t : W2Tree) :
    t ∈ enumW2Aux n k ↔ t.p + t.q = n + 1 ∧ t.p < k + 2 := by
  induction k with
  | zero =>
    simp only [enumW2Aux, List.not_mem_nil, false_iff]
    have := t.hp; omega
  | succ k ih =>
    simp only [enumW2Aux]
    split_ifs with h
    · rw [List.mem_append, mem_enumPQ, ih]
      have := t.hp; have := t.hq; have := t.hi
      omega
    · rw [ih]
      have := t.hp; have := t.hq
      omega

theorem nodup_aux (n k : Nat) : (enumW2Aux n k).Nodup := by
  induction k with
  | zero => simp [enumW2Aux]
  | succ k ih =>
    simp only [enumW2Aux]
    split_ifs with h
    · rw [List.nodup_append]
      refine ⟨nodup_enumPQ _ _ _ _ _ _, ih, ?_⟩
      intro a ha b hb hab
      subst hab
      rw [mem_enumPQ] at ha
      rw [mem_aux] at hb
      omega
    · exact ih

theorem nodup_all (n : Nat) : (allW2Trees n).Nodup := nodup_aux n n

theorem mem_all (n : Nat) (t : W2Tree) :
    t ∈ allW2Trees n ↔ t.p + t.q = n + 1 := by
  unfold allW2Trees
  rw [mem_aux]
  have := t.hq
  omega

theorem intSum_eq (L : List W2Tree) (f : W2Tree → Int) : intSum (L.map f) = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons a l ih => simp [intSum, ih]

theorem sum_two (L : List W2Tree) (hL : L.Nodup) (f : W2Tree → Int) (x y : W2Tree) (hxy : x ≠ y)
    (hf : ∀ t, t ≠ x → t ≠ y → f t = 0) :
    (L.map f).sum = (if x ∈ L then f x else 0) + (if y ∈ L then f y else 0) := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.sum_cons, ih hL.2]
    simp only [List.mem_cons]
    by_cases hax : a = x
    · subst hax
      have : a ∉ l := hL.1
      simp [this, hxy, Ne.symm hxy]
    · by_cases hay : a = y
      · subst hay
        have : a ∉ l := hL.1
        simp [this, hxy, Ne.symm hxy]
        ring
      · rw [hf a hax hay]
        simp [Ne.symm hax, Ne.symm hay]

theorem w2_ext (t u : W2Tree) (h1 : t.p = u.p) (h2 : t.q = u.q) (h3 : t.i = u.i) : t = u := by
  cases t; cases u; simp_all

theorem dsq_zero (n : Nat) (u : W3Tree) : 2 ≤ n → dSquaredCoeff n u = 0 := by
  intro _
  unfold dSquaredCoeff
  rw [intSum_eq]
  cases u with
  | seq r s t' a b hr hs ht ha hb =>
    let tA : W2Tree := ⟨r + s - 1, t', a + b, by omega, ht, by omega⟩
    let tB : W2Tree := ⟨r, s + t' - 1, a, hr, by omega, ha⟩
    have hne : tA ≠ tB := by
      intro h; have := congrArg W2Tree.p h; simp [tA, tB] at this; omega
    rw [sum_two _ (nodup_all n) _ tA tB hne]
    · simp only [mem_all, tA, tB]
      by_cases hn : r + s - 1 + t' = n + 1
      · rw [if_pos hn, if_pos (by omega)]
        simp only [dMu, dW2, if_pos hn, if_pos (show r + (s + t' - 1) = n + 1 by omega)]
        simp only [true_and, and_true, and_self, if_true]
        rw [if_neg (by omega), if_neg (by omega)]
        simp only [sign_eq, pm_eq, add_zero, zero_add]
        obtain ⟨R, rfl⟩ : ∃ R, r = R + 2 := ⟨r - 2, by omega⟩
        obtain ⟨S, rfl⟩ : ∃ S, s = S + 2 := ⟨s - 2, by omega⟩
        obtain ⟨T, rfl⟩ : ∃ T, t' = T + 2 := ⟨t' - 2, by omega⟩
        have e1 : R + 2 + (S + 2) - 1 = R + S + 3 := by omega
        have e2 : S + 2 - 1 = S + 1 := by omega
        have e3 : T + 2 - 1 = T + 1 := by omega
        have e4 : S + 2 + (T + 2) - 1 - 1 = S + T + 2 := by omega
        have e5 : R + 2 - 2 = R := by omega
        rw [e1, e2, e3, e4, e5]
        have key : (a + b) * (T + 1) + (R + S + 3) + (a * (S + 1) + (R + 2)) =
            a * (S + T + 2) + (R + 2) + R + (b * (T + 1) + (S + 2)) + 1 := by ring
        rw [← pow_add, ← pow_add, key, pow_succ]
        ring
      · rw [if_neg hn, if_neg (by omega)]
        simp
    · intro t h1 h2
      simp only [dW2]
      rw [if_neg, if_neg, add_zero, mul_zero]
      · intro ⟨e1, e2, e3⟩; exact h2 (w2_ext _ _ e1 e2 e3)
      · intro ⟨e1, e2, e3⟩; exact h1 (w2_ext _ _ e1 e2 e3)
  | par r s t' a b hr hs ht ha hb =>
    let tA : W2Tree := ⟨r + s - 1, t', b + s - 1, by omega, ht, by omega⟩
    let tB : W2Tree := ⟨r + t' - 1, s, a, by omega, hs, by omega⟩
    have hne : tA ≠ tB := by
      intro h; have := congrArg W2Tree.i h; simp [tA, tB] at this; omega
    rw [sum_two _ (nodup_all n) _ tA tB hne]
    · simp only [mem_all, tA, tB]
      by_cases hn : r + s - 1 + t' = n + 1
      · rw [if_pos hn, if_pos (by omega)]
        simp only [dMu, dW2, if_pos hn, if_pos (show r + t' - 1 + s = n + 1 by omega)]
        simp only [and_self, if_true]
        rw [if_neg (by omega), if_neg (by omega)]
        simp only [sign_eq, pm_eq, add_zero, zero_add]
        obtain ⟨R, rfl⟩ : ∃ R, r = R + 2 := ⟨r - 2, by omega⟩
        obtain ⟨S, rfl⟩ : ∃ S, s = S + 2 := ⟨s - 2, by omega⟩
        obtain ⟨T, rfl⟩ : ∃ T, t' = T + 2 := ⟨t' - 2, by omega⟩
        have e1 : R + 2 + (S + 2) - 1 = R + S + 3 := by omega
        have e2 : S + 2 - 1 = S + 1 := by omega
        have e3 : T + 2 - 1 = T + 1 := by omega
        have e4 : R + 2 + (T + 2) - 1 = R + T + 3 := by omega
        have e5 : S + 2 - 2 = S := by omega
        have e6 : T + 2 - 2 = T := by omega
        have e7 : b + (S + 2) - 1 = b + S + 1 := by omega
        rw [e1, e2, e3, e4, e5, e6, e7]
        have key : (b + S + 1) * (T + 1) + (R + S + 3) + (a * (S + 1) + (R + 2)) =
            a * (S + 1) + (R + T + 3) + (S * T + (b * (T + 1) + (R + 2))) + 1 + 2 * S := by ring
        rw [← pow_add, ← pow_add, ← pow_add, key, pow_add, pow_succ, pow_mul]
        norm_num
      · rw [if_neg hn, if_neg (by omega)]
        simp
    · intro t h1 h2
      simp only [dW2]
      rw [if_neg, if_neg, add_zero, mul_zero]
      · intro ⟨e1, e2, e3⟩; exact h2 (w2_ext _ _ e1 e2 e3)
      · intro ⟨e1, e2, e3⟩; exact h1 (w2_ext _ _ e1 e2 e3)


theorem cnt_strips (x0 y0 h : Nat) (hh : 0 < h) (ws : List Nat) (hw : ∀ w ∈ ws, 0 < w)
    (x y : Nat) : ((x0 ≤ x ∧ x < x0 + natSum ws ∧ y0 ≤ y ∧ y < y0 + h) →
      cnt (horizStrips x0 y0 h hh ws hw) x y = 1) ∧
      (¬ (x0 ≤ x ∧ x < x0 + natSum ws ∧ y0 ≤ y ∧ y < y0 + h) →
      cnt (horizStrips x0 y0 h hh ws hw) x y = 0) := by
  induction ws generalizing x0 with
  | nil =>
    simp only [horizStrips, natSum, cnt_nil]
    constructor
    · intro; omega
    · intro; trivial
  | cons w ws ih =>
    simp only [horizStrips, cnt_cons, natSum, ind, mkStrip]
    obtain ⟨ih1, ih2⟩ := ih (x0 + w) (fun u hu => hw u (List.Mem.tail _ hu))
    by_cases hQ : x0 + w ≤ x ∧ x < x0 + w + natSum ws ∧ y0 ≤ y ∧ y < y0 + h
    · have := ih1 hQ
      constructor <;> intro hP <;> split_ifs <;> omega
    · have := ih2 hQ
      constructor <;> intro hP <;> split_ifs <;> omega

theorem strips_diss (x0 y0 h : Nat) (hh : 0 < h) (ws : List Nat) (hw : ∀ w ∈ ws, 0 < w)
    (hpos : 0 < natSum ws) :
    IsDissection (mkStrip x0 y0 (natSum ws) h hpos hh) (horizStrips x0 y0 h hh ws hw) := by
  rw [diss_iff]
  intro x y
  obtain ⟨h1, h2⟩ := cnt_strips x0 y0 h hh ws hw x y
  by_cases hP : x0 ≤ x ∧ x < x0 + natSum ws ∧ y0 ≤ y ∧ y < y0 + h
  · rw [h1 hP]; simp [ind, mkStrip, hP]
  · rw [h2 hP]; simp [ind, mkStrip, hP]

theorem diss_inside {R : Rect} {l : List Rect} (h : IsDissection R l) {T : Rect} (hT : T ∈ l) :
    R.x0 ≤ T.x0 ∧ T.x1 ≤ R.x1 ∧ R.y0 ≤ T.y0 ∧ T.y1 ≤ R.y1 := by
  have h1 := h.1 T hT T.x0 T.y0 ⟨le_refl _, T.hx, le_refl _, T.hy⟩
  have h2 := h.1 T hT (T.x1 - 1) (T.y1 - 1)
    ⟨by have := T.hx; omega, by have := T.hx; omega, by have := T.hy; omega,
     by have := T.hy; omega⟩
  unfold Rect.contains at h1 h2
  omega

theorem diss_cover {R : Rect} {l : List Rect} (h : IsDissection R l) (x y : Nat)
    (hc : R.contains x y) : ∃ T ∈ l, T.contains x y := by
  obtain ⟨i, hi, _⟩ := h.2 x y hc
  exact ⟨l.get i, List.get_mem l i, hi⟩

theorem diss_corner0 {R : Rect} {l : List Rect} (h : IsDissection R l) :
    ∃ T ∈ l, T.x0 = R.x0 ∧ T.y0 = R.y0 := by
  obtain ⟨T, hT, hc⟩ := diss_cover h R.x0 R.y0 ⟨le_refl _, R.hx, le_refl _, R.hy⟩
  have := diss_inside h hT
  unfold Rect.contains at hc
  exact ⟨T, hT, by omega, by omega⟩

theorem diss_corner1 {R : Rect} {l : List Rect} (h : IsDissection R l) :
    ∃ T ∈ l, T.x1 = R.x1 ∧ T.y1 = R.y1 := by
  obtain ⟨T, hT, hc⟩ := diss_cover h (R.x1 - 1) (R.y1 - 1)
    ⟨by have := R.hx; omega, by have := R.hx; omega, by have := R.hy; omega,
     by have := R.hy; omega⟩
  have := diss_inside h hT
  unfold Rect.contains at hc
  exact ⟨T, hT, by omega, by omega⟩

theorem diss_disj {R p q : Rect} (h : IsDissection R [p, q]) (x y : Nat)
    (hp : p.contains x y) : ¬ q.contains x y := by
  intro hq
  rw [diss_iff] at h
  have := h x y
  have h1 := (ind_eq_one p x y).2 hp
  have h2 := (ind_eq_one q x y).2 hq
  have h3 := ind_le R x y
  simp only [cnt_cons, cnt_nil] at this
  omega

theorem diss_cover2 {R p q : Rect} (h : IsDissection R [p, q]) (x y : Nat)
    (hc : R.contains x y) : p.contains x y ∨ q.contains x y := by
  obtain ⟨T, hT, hc⟩ := diss_cover h x y hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · exact Or.inl hc
  · exact Or.inr hc

theorem pin_diss : IsDissection square3x3 pinwheel5 := by
  rw [diss_iff]
  intro x y
  simp [pinwheel5, square3x3, cnt, ind]
  split_ifs <;> omega

theorem pin_key : ∀ l ∈ pinwheel5.sublists, 2 ≤ l.length → l.length ≤ 4 →
    ∀ T1 ∈ l, ∀ T2 ∈ l,
      (∀ T ∈ l, T1.x0 ≤ T.x0 ∧ T1.y0 ≤ T.y0 ∧ T.x1 ≤ T2.x1 ∧ T.y1 ≤ T2.y1) →
      ¬ (∀ x < 4, ∀ y < 4, cnt l x y =
          if T1.x0 ≤ x ∧ x < T2.x1 ∧ T1.y0 ≤ y ∧ y < T2.y1 then 1 else 0) := by
  decide

theorem pin_noC : ¬ HasProperCoarsening square3x3 pinwheel5 := by
  rintro ⟨S, Ts, Us, hT, hU, hperm, hd1, _⟩
  have hsub : List.Subperm Ts pinwheel5 :=
    (List.sublist_append_left Ts Us).subperm.trans hperm.subperm
  obtain ⟨l, hl, hls⟩ := hsub
  have hlen : l.length = Ts.length := hl.length_eq
  have hlen2 : (Ts ++ Us).length = 5 := by rw [hperm.length_eq]; rfl
  simp only [List.length_append] at hlen2
  have hd : IsDissection S l := op_perm _ _ _ hd1 hl.symm
  obtain ⟨T1, hT1, e1, e2⟩ := diss_corner0 hd
  obtain ⟨T2, hT2, e3, e4⟩ := diss_corner1 hd
  apply pin_key l (List.mem_sublists.2 hls) (by omega) (by omega) T1 hT1 T2 hT2
  · intro T hT
    have := diss_inside hd hT
    omega
  · intro x _ y _
    rw [(diss_iff _ _).1 hd x y, ind, e1, e2, e3, e4]

theorem pin_indec : ¬ IsDecomposable square3x3 pinwheel5 := by
  rw [decomp_iff _ _ pin_diss]
  exact pin_noC


section OpT
variable {Gen : Rect → List Rect → Type}

mutual
theorem optree_cnt (hG : ∀ c cs, Gen c cs → IsDissection c cs) :
    ∀ {c : Rect} (t : OpTree Gen c) (x y : Nat), cnt t.leaves x y = ind c x y
  | _, OpTree.leaf c, x, y => by simp [OpTree.leaves]
  | _, OpTree.node g _ ch, x, y => by
    rw [OpTree.leaves, optreelist_cnt hG ch x y]
    exact (diss_iff _ _).1 (hG _ _ g) x y

theorem optreelist_cnt (hG : ∀ c cs, Gen c cs → IsDissection c cs) :
    ∀ {cs : List Rect} (ch : OpTreeList Gen cs) (x y : Nat), cnt ch.leaves x y = cnt cs x y
  | _, OpTreeList.nil, x, y => by simp [OpTreeList.leaves]
  | _, OpTreeList.cons t ts, x, y => by
    rw [OpTreeList.leaves, cnt_append, optree_cnt hG t x y, optreelist_cnt hG ts x y]
    rfl
end

mutual
theorem optree_len : ∀ {c : Rect} (t : OpTree Gen c), 1 ≤ t.leaves.length
  | _, OpTree.leaf c => by simp [OpTree.leaves]
  | _, OpTree.node _ hge ch => by
    rw [OpTree.leaves]
    have := optreelist_len ch
    omega

theorem optreelist_len : ∀ {cs : List Rect} (ch : OpTreeList Gen cs),
    cs.length ≤ ch.leaves.length
  | _, OpTreeList.nil => by simp [OpTreeList.leaves]
  | _, OpTreeList.cons t ts => by
    rw [OpTreeList.leaves, List.length_append, List.length_cons]
    have := optree_len t
    have := optreelist_len ts
    omega
end

theorem optreelist_split (hG : ∀ c cs, Gen c cs → IsDissection c cs) :
    ∀ {cs : List Rect} (ch : OpTreeList Gen cs), ch.leaves = cs ∨
      ∃ (A Ts B : List Rect) (S : Rect), ch.leaves = A ++ Ts ++ B ∧ 2 ≤ Ts.length ∧
        IsDissection S Ts ∧ cs.length ≤ A.length + B.length + 1
  | _, OpTreeList.nil => Or.inl (by simp [OpTreeList.leaves])
  | _, OpTreeList.cons t ts => by
    match t with
    | OpTree.leaf c =>
      rcases optreelist_split hG ts with h | ⟨A, Ts, B, S, h1, h2, h3, h4⟩
      · left; rw [OpTreeList.leaves, h]; rfl
      · right
        refine ⟨c :: A, Ts, B, S, ?_, h2, h3, ?_⟩
        · rw [OpTreeList.leaves, h1]; rfl
        · simp; omega
    | OpTree.node (c := c) (cs := cs') g hge ch' =>
      right
      refine ⟨[], ch'.leaves, ts.leaves, c, ?_, ?_, ?_, ?_⟩
      · rw [OpTreeList.leaves]; rfl
      · have := optreelist_len ch'; omega
      · rw [diss_iff]; intro x y
        rw [optreelist_cnt hG ch' x y]
        exact (diss_iff _ _).1 (hG _ _ g) x y
      · have := optreelist_len ts; simp; omega

theorem pin_gen (hG : ∀ c cs, Gen c cs → IsDissection c cs)
    (hcov : ∀ c Rs, IsDissection c Rs → ∃ t : OpTree Gen c, List.Perm t.leaves Rs) :
    ∃ cs : List Rect, cs.length = 5 ∧ List.Perm cs pinwheel5 ∧ Nonempty (Gen square3x3 cs) := by
  obtain ⟨t, ht⟩ := hcov _ _ pin_diss
  match t, ht with
  | OpTree.leaf _, ht =>
    have := ht.length_eq
    simp [OpTree.leaves, pinwheel5] at this
  | OpTree.node (cs := cs) g hge ch, ht =>
    rw [OpTree.leaves] at ht
    rcases optreelist_split hG ch with h | ⟨A, Ts, B, S, h1, h2, h3, h4⟩
    · rw [h] at ht
      exact ⟨cs, by rw [ht.length_eq]; rfl, ht, ⟨g⟩⟩
    · exfalso
      apply pin_noC
      refine ⟨S, Ts, A ++ B, h2, by simp; omega, ?_, h3, ?_⟩
      · refine List.Perm.trans ?_ (h1 ▸ ht)
        have := (List.perm_append_comm (l₁ := A) (l₂ := Ts)).append_right B
        simpa [List.append_assoc] using this.symm
      · rw [diss_iff]; intro x y
        rw [cnt_cons, ← (diss_iff _ _).1 h3 x y, ← (diss_iff _ _).1 pin_diss x y,
          ← cnt_perm ht, h1, cnt_append, cnt_append, cnt_append]
        omega

end OpT


def row0 : Rect := ⟨0, 2, 0, 1, by omega, by omega⟩
def row1 : Rect := ⟨0, 2, 1, 2, by omega, by omega⟩
def col0 : Rect := ⟨0, 1, 0, 2, by omega, by omega⟩
def col1 : Rect := ⟨1, 2, 0, 2, by omega, by omega⟩
def cell (i j : Nat) : Rect := ⟨i, i + 1, j, j + 1, by omega, by omega⟩

def rootH : {c : Rect} → BinTree c → Prop
  | _, BinTree.leaf _ => False
  | _, @BinTree.bin _ c1 c2 _ _ _ => (c1 = row0 ∧ c2 = row1) ∨ (c1 = row1 ∧ c2 = row0)

theorem row_split {r a b : Rect} (hr : r = row0 ∨ r = row1) (h : IsDissection r [a, b]) :
    a.x1 = a.x0 + 1 ∧ a.y0 = r.y0 ∧ a.y1 = a.y0 + 1 ∧ a.x0 ≤ 1 ∧ a.y0 ≤ 1 := by
  have ha := diss_inside h (by simp : a ∈ [a, b])
  have hb := diss_inside h (by simp : b ∈ [a, b])
  have hd := diss_disj (h := op_perm _ _ _ h (List.Perm.swap b a [])) b.x0 b.y0
    ⟨le_refl _, b.hx, le_refl _, b.hy⟩
  have hra := a.hx
  have hrb := b.hx
  have hya := a.hy
  have hyb := b.hy
  unfold Rect.contains at hd
  rcases hr with rfl | rfl <;> simp only [row0, row1] at ha hb ⊢ <;> omega

theorem cell_contra {c a e : Rect} (h : IsDissection c [a, e])
    (hc : c.x0 ≤ 0 ∧ 2 ≤ c.x1 ∧ c.y0 ≤ 0 ∧ 2 ≤ c.y1)
    (ha : a.x1 = a.x0 + 1 ∧ a.y1 = a.y0 + 1 ∧ a.x0 ≤ 1 ∧ a.y0 ≤ 1) : False := by
  have p1 := diss_cover2 h (1 - a.x0) a.y0 (by unfold Rect.contains; omega)
  have p2 := diss_cover2 h a.x0 (1 - a.y0) (by unfold Rect.contains; omega)
  have p3 := diss_disj h a.x0 a.y0 (by unfold Rect.contains; omega)
  unfold Rect.contains at p1 p2 p3
  omega

theorem sq_of_rows {c c1 c2 : Rect} (h : IsDissection c [c1, c2])
    (hr : (c1 = row0 ∧ c2 = row1) ∨ (c1 = row1 ∧ c2 = row0)) :
    c.x0 ≤ 0 ∧ 2 ≤ c.x1 ∧ c.y0 ≤ 0 ∧ 2 ≤ c.y1 := by
  have h1 := diss_inside h (by simp : c1 ∈ [c1, c2])
  have h2 := diss_inside h (by simp : c2 ∈ [c1, c2])
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [row0, row1] at h1 h2 <;> omega

theorem step_pres : ∀ {c : Rect} {t t' : BinTree c}, QuadStep t t' → rootH t → rootH t' := by
  intro c t t' h
  match h with
  | QuadStep.swap t1 t2 =>
    simp only [rootH]; tauto
  | @QuadStep.assocL _ c1 c2 a b c2' hd hd1 hd' hd2 ta tb tc =>
    intro hr
    simp only [rootH] at hr
    have hc := sq_of_rows hd hr
    have hr' : c1 = row0 ∨ c1 = row1 := by rcases hr with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
    have := row_split hr' hd1
    exact (cell_contra hd' hc ⟨this.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩).elim
  | @QuadStep.assocR _ c1 c2 b d c1' hd hd2 hd' hd1 ta tb td =>
    intro hr
    simp only [rootH] at hr
    have hc := sq_of_rows hd hr
    have hr' : c2 = row0 ∨ c2 = row1 := by rcases hr with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
    have := row_split hr' (op_perm _ _ _ hd2 (List.Perm.swap d b []))
    exact (cell_contra (op_perm _ _ _ hd' (List.Perm.swap d c1' [])) hc
      ⟨this.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2⟩).elim
  | QuadStep.congrL h t2 => simp only [rootH]; exact id
  | QuadStep.congrR t1 h => simp only [rootH]; exact id

theorem equiv_pres {c : Rect} {t t' : BinTree c} (h : QuadEquiv t t') : rootH t → rootH t' := by
  induction h with
  | refl => exact id
  | step hs _ ih => exact fun h => ih (step_pres hs h)

theorem d_sq_rows : IsDissection square2x2 [row0, row1] := by
  rw [diss_iff]; intro x y
  simp [square2x2, row0, row1, cnt, ind]; split_ifs <;> omega
theorem d_sq_cols : IsDissection square2x2 [col0, col1] := by
  rw [diss_iff]; intro x y
  simp [square2x2, col0, col1, cnt, ind]; split_ifs <;> omega
theorem d_row (j : Nat) (r : Rect) (hr : r = ⟨0, 2, j, j + 1, by omega, by omega⟩) :
    IsDissection r [cell 0 j, cell 1 j] := by
  subst hr
  rw [diss_iff]; intro x y
  simp [cell, cnt, ind]; split_ifs <;> omega
theorem d_col (i : Nat) (r : Rect) (hr : r = ⟨i, i + 1, 0, 2, by omega, by omega⟩) :
    IsDissection r [cell i 0, cell i 1] := by
  subst hr
  rw [diss_iff]; intro x y
  simp [cell, cnt, ind]; split_ifs <;> omega

def tHV : BinTree square2x2 :=
  BinTree.bin d_sq_rows
    (BinTree.bin (d_row 0 row0 rfl) (BinTree.leaf _) (BinTree.leaf _))
    (BinTree.bin (d_row 1 row1 rfl) (BinTree.leaf _) (BinTree.leaf _))

def tVH : BinTree square2x2 :=
  BinTree.bin d_sq_cols
    (BinTree.bin (d_col 0 col0 rfl) (BinTree.leaf _) (BinTree.leaf _))
    (BinTree.bin (d_col 1 col1 rfl) (BinTree.leaf _) (BinTree.leaf _))

theorem grid_part : ∃ (tHV tVH : BinTree square2x2),
      List.Perm tHV.leaves grid4 ∧
      List.Perm tVH.leaves grid4 ∧
      ¬ QuadEquiv tHV tVH := by
  refine ⟨tHV, tVH, ?_, ?_, ?_⟩
  · simp only [tHV, BinTree.leaves]; decide
  · simp only [tVH, BinTree.leaves]; decide
  · intro h
    have := equiv_pres h (by simp [rootH, tHV])
    simp [rootH, tVH, col0, col1, row0, row1] at this


theorem solve :
    (∀ R : Rect, IsDissection R [R]) ∧
    (∀ (R : Rect) (Rs Ts : List Rect) (i : Nat) (hi : i < Rs.length),
      IsDissection R Rs → IsDissection (Rs.get ⟨i, hi⟩) Ts →
      IsDissection R (substAt Rs i Ts)) ∧
    (∀ (Rs Ts Us : List Rect) (i j : Nat),
      i < Rs.length → j < Ts.length →
      substAt (substAt Rs i Ts) (i + j) Us = substAt Rs i (substAt Ts j Us)) ∧
    (∀ (Rs Ts Us : List Rect) (i j : Nat),
      i < j → j < Rs.length →
      substAt (substAt Rs i Ts) (j - 1 + Ts.length) Us = substAt (substAt Rs j Us) i Ts) ∧
    (∀ (R : Rect) (Rs Rs' : List Rect),
      IsDissection R Rs → List.Perm Rs Rs' → IsDissection R Rs') ∧
    (∀ (R : Rect) (Rs : List Rect),
      IsDissection R Rs → (IsDecomposable R Rs ↔ HasProperCoarsening R Rs)) ∧
    (∀ (x0 y0 h : Nat) (hh : 0 < h) (ws : List Nat) (hw : ∀ w ∈ ws, 0 < w)
      (hne : ws ≠ []),
      IsDissection
        (mkStrip x0 y0 (natSum ws) h
          (by
            cases ws with
            | nil => exact False.elim (hne rfl)
            | cons w ws' =>
              have h1 := hw w (List.Mem.head _)
              simp only [natSum]
              omega)
          hh)
        (horizStrips x0 y0 h hh ws hw)) ∧
    (∀ (n : Nat) (u : W3Tree), 2 ≤ n → dSquaredCoeff n u = 0) ∧
    (dMu 3 ⟨2, 2, 0, by omega, by omega, by omega⟩ = 1 ∧
     dMu 3 ⟨2, 2, 1, by omega, by omega, by omega⟩ = -1) ∧
    IsDissection square3x3 pinwheel5 ∧
    ¬ IsDecomposable square3x3 pinwheel5 ∧
    (∀ (Gen : Rect → List Rect → Type),
      (∀ c cs, Gen c cs → IsDissection c cs) →
      (∀ c Rs, IsDissection c Rs → ∃ t : OpTree Gen c, List.Perm t.leaves Rs) →
      ∃ cs : List Rect, cs.length = 5 ∧ List.Perm cs pinwheel5 ∧ Nonempty (Gen square3x3 cs)) ∧
    (∃ (tHV tVH : BinTree square2x2),
      List.Perm tHV.leaves grid4 ∧
      List.Perm tVH.leaves grid4 ∧
      ¬ QuadEquiv tHV tVH) :=
  ⟨op_unit, op_closure, op_seq, op_par, op_perm, decomp_iff,
   fun x0 y0 h hh ws hw _ => strips_diss x0 y0 h hh ws hw _,
   dsq_zero, ⟨by decide, by decide⟩, pin_diss, pin_indec,
   fun _ hG hcov => pin_gen hG hcov, grid_part⟩

end OMA.X245w1C

theorem OMA.solution : type_of% @OMA.S_mo_218028.main := OMA.X245w1C.solve
