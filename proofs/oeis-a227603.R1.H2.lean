import OMAReductions.R_oeis_a227603_R1
import Mathlib

/-!
# A uniform bound for the step deficit

Encode each jump by the new value of its changing coordinate. The resulting word has
one letter per jump and its prefix counts satisfy the ballot inequalities up to an
error of at most the deficit. Prepending ballot words with sufficiently spaced row
counts absorbs this error. The hook formula for the two resulting shapes bounds the
ratio of their word counts by a polynomial in the deficit times its geometric weight.
-/

open OMA.S_oeis_a227603 OMA.R_oeis_a227603_R1
open Finset
open scoped Nat

namespace A227603

private abbrev Row := Fin 6

private def height {n : ℕ} (p : Fin n → ℕ) (i : Row) : ℕ :=
  (univ.filter fun j => p j ≤ i.val).card

private theorem height_mono {n : ℕ} (p : Fin n → ℕ) : Monotone (height p) :=
  fun _ _ h => card_le_card (fun _ hj => mem_filter.mpr
    ⟨mem_univ _, (mem_filter.mp hj).2.trans h⟩)

/-- The new value identifies the changing coordinate as the first one above it. -/
private noncomputable def letter {n : ℕ} (p q : Fin n → ℕ) : Row := by
  classical
  exact if h : Step p q then ⟨min 5 (q (Classical.choose h)), by omega⟩ else 0

private theorem letter_val {n : ℕ} {p q : Fin n → ℕ} {j : Fin n}
    (hj : q j < p j) (he : ∀ i, i ≠ j → q i = p i) (hp : p j ≤ 6) :
    (letter p q).val = q j := by
  classical
  have h : Step p q := ⟨j, hj, he⟩
  have ej : Classical.choose h = j := by
    by_contra hn
    have := (Classical.choose_spec h).1
    rw [he _ hn] at this
    exact (lt_irrefl _ this)
  simp [letter, dif_pos h, ej, min_eq_right (by omega : q j ≤ 5)]

private theorem letter_inj {n : ℕ} {p q r : Fin n → ℕ}
    (hq : Step p q) (hr : Step p r) (hqm : Monotone q) (hrm : Monotone r)
    (hp : ∀ j, p j ≤ 6) (h : letter p q = letter p r) : q = r := by
  obtain ⟨j, hj, hje⟩ := hq
  obtain ⟨k, hk, hke⟩ := hr
  have e := congrArg Fin.val h
  rw [letter_val hj hje (hp j), letter_val hk hke (hp k)] at e
  have hjk : j = k := by
    rcases lt_trichotomy j k with hlt | heq | hlt
    · have hle := hrm hlt.le
      rw [hke _ hlt.ne, ← e] at hle
      omega
    · exact heq
    · have hle := hqm hlt.le
      rw [hje _ hlt.ne, e] at hle
      omega
  subst k
  funext i
  by_cases hi : i = j
  · simpa [hi] using e
  · rw [hje _ hi, hke _ hi]

private theorem height_step {n : ℕ} {p q : Fin n → ℕ} (h : Step p q)
    (hp : ∀ j, p j ≤ 6) (i : Row) :
    height p i + (if letter p q = i then 1 else 0) ≤ height q i := by
  obtain ⟨j, hj, he⟩ := h
  have hs : (univ.filter fun k => p k ≤ i.val) ⊆ (univ.filter fun k => q k ≤ i.val) := by
    intro k hk
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hki := (mem_filter.mp hk).2
    by_cases hkj : k = j
    · subst k
      omega
    · rwa [he _ hkj]
  split_ifs with hi
  · have eq := letter_val hj he (hp j)
    have hval : i.val = q j := (congrArg Fin.val hi.symm).trans eq
    exact Nat.succ_le_of_lt (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hs, fun e => by
        have hmem : j ∈ univ.filter (fun k => q k ≤ i.val) := by simp [hval]
        rw [← e] at hmem
        have := (mem_filter.mp hmem).2
        omega⟩))
  · simpa [height] using card_le_card hs

private noncomputable def codeFrom {n : ℕ} (p : Fin n → ℕ) : List (Fin n → ℕ) → List Row
  | [] => []
  | q :: t => letter p q :: codeFrom q t

private noncomputable def code {n : ℕ} : List (Fin n → ℕ) → List Row
  | [] => []
  | p :: t => codeFrom p t

private theorem codeFrom_length {n : ℕ} (p : Fin n → ℕ) (t : List (Fin n → ℕ)) :
    (codeFrom p t).length = t.length := by
  induction t generalizing p with
  | nil => rfl
  | cons q t ih => simp [codeFrom, ih]

private theorem codeFrom_inj {n : ℕ} {p : Fin n → ℕ} {t u : List (Fin n → ℕ)}
    (ht : (p :: t).IsChain Step) (hu : (p :: u).IsChain Step)
    (hmt : ∀ q ∈ t, Monotone q) (hmu : ∀ q ∈ u, Monotone q)
    (hp : ∀ i, p i ≤ 6) (he : codeFrom p t = codeFrom p u) : t = u := by
  induction t generalizing p u with
  | nil => cases u <;> simp_all [codeFrom]
  | cons q t ih =>
    cases u with
    | nil => simp [codeFrom] at he
    | cons r u =>
      obtain ⟨hqt, ht⟩ := List.isChain_cons_cons.mp ht
      obtain ⟨hru, hu⟩ := List.isChain_cons_cons.mp hu
      simp only [codeFrom, List.cons.injEq] at he
      have eq := letter_inj hqt hru (hmt q (by simp)) (hmu r (by simp)) hp he.1
      subst r
      have hq : ∀ i, q i ≤ 6 := fun i =>
        ((path_bounds p (q :: t) (List.isChain_cons_cons.mpr ⟨hqt, ht⟩)).2 q (by simp) i).trans (hp i)
      exact congrArg (q :: ·) (ih ht hu (fun x hx => hmt x (by simp [hx]))
        (fun x hx => hmu x (by simp [hx])) hq he.2)

private theorem code_injOn (n : ℕ) : Set.InjOn (@code n) {L | IsPath n L} := by
  intro L hL M hM he
  change IsPath n L at hL
  change IsPath n M at hM
  cases L with
  | nil => simp [IsPath] at hL
  | cons p t =>
    cases M with
    | nil => simp [IsPath] at hM
    | cons q u =>
      obtain ⟨h, _, ht, hmt⟩ := hL
      obtain ⟨h', _, hu, hmu⟩ := hM
      simp only [List.head?_cons, Option.some.injEq] at h h'
      subst p q
      exact congrArg ((fun _ : Fin n => 6) :: ·) (codeFrom_inj ht hu
        (fun x hx => hmt x (by simp [hx])) (fun x hx => hmu x (by simp [hx]))
        (fun _ => le_rfl) he)

/-- The prefix and suffix counts fit below the corresponding increases in height. -/
private theorem height_split {n : ℕ} {p z : Fin n → ℕ} {t : List (Fin n → ℕ)}
    (ht : (p :: t).IsChain Step) (hz : (p :: t).getLast? = some z)
    (hb : ∀ v ∈ p :: t, ∀ i, v i ≤ 6) (k : ℕ) :
    ∃ r : Fin n → ℕ, ∀ i : Row,
      height p i + ((codeFrom p t).take k).count i ≤ height r i ∧
      height r i + ((codeFrom p t).drop k).count i ≤ height z i := by
  induction t generalizing p k with
  | nil =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hz
    subst z
    exact ⟨p, by simp [codeFrom]⟩
  | cons q t ih =>
    obtain ⟨he, ht'⟩ := List.isChain_cons_cons.mp ht
    have hz' : (q :: t).getLast? = some z := by simpa using hz
    have hb' : ∀ v ∈ q :: t, ∀ i, v i ≤ 6 := fun v hv => hb v (by simp [hv])
    have hs := height_step he (hb p (by simp))
    cases k with
    | zero =>
      obtain ⟨r, hr⟩ := ih ht' hz' hb' 0
      refine ⟨p, fun i => ⟨by simp, ?_⟩⟩
      have hi := hr i
      simp only [List.take_zero, List.drop_zero, List.count_nil, add_zero] at hi
      simp only [codeFrom, List.drop_zero, List.count_cons, beq_iff_eq]
      have hsi := hs i
      omega
    | succ k =>
      obtain ⟨r, hr⟩ := ih ht' hz' hb' k
      refine ⟨r, fun i => ⟨?_, ?_⟩⟩
      · simp only [codeFrom, List.take_succ_cons, List.count_cons, beq_iff_eq]
        have hsi := hs i
        have hi := (hr i).1
        omega
      · simpa [codeFrom] using (hr i).2

private theorem sum_counts (w : List Row) : ∑ i : Row, w.count i = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.count_cons, beq_iff_eq, sum_add_distrib, ih, List.length_cons]
    simp

private theorem code_properties {n m : ℕ} {L : List (Fin n → ℕ)}
    (hL : IsPath n L) (hm : 6 * n + 1 - L.length = m) :
    (code L).length + m = 6 * n ∧
    (∀ i : Row, (code L).count i ≤ n ∧ n ≤ (code L).count i + m) ∧
    ∀ k (i j : Row), i ≤ j → ((code L).take k).count i ≤ ((code L).take k).count j + m := by
  cases L with
  | nil => simp [IsPath] at hL
  | cons p t =>
    obtain ⟨hh, hz, hc, _⟩ := hL
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst p
    have hb := path_bounds (fun _ : Fin n => 6) t hc
    let w := codeFrom (fun _ : Fin n => 6) t
    change w.length + m = 6 * n ∧ _ ∧ _
    have hl : w.length + m = 6 * n := by
      have hn : t.length ≤ 6 * n := by simpa [mul_comm] using hb.1
      simp only [List.length_cons] at hm
      dsimp [w]
      rw [codeFrom_length]
      omega
    have hh6 (i : Row) : height (fun _ : Fin n => 6) i = 0 := by
      simp [height, show ¬ 6 ≤ i.val by omega]
    have hh0 (i : Row) : height (fun _ : Fin n => 0) i = n := by simp [height]
    have splitAt (k : ℕ) : ∃ r : Fin n → ℕ, ∀ i : Row,
        (w.take k).count i ≤ height r i ∧ height r i + (w.drop k).count i ≤ n := by
      obtain ⟨r, hr⟩ := height_split hc hz hb.2 k
      exact ⟨r, fun i => by simpa [w, hh6, hh0] using hr i⟩
    have hupper (i : Row) : w.count i ≤ n := by
      obtain ⟨r, hr⟩ := splitAt 0
      simpa using (le_trans (Nat.le_add_left _ _) (hr i).2)
    have hsum : ∑ i : Row, (n - w.count i) = m := by
      have he : (∑ i : Row, (n - w.count i)) + ∑ i : Row, w.count i = 6 * n := by
        rw [← sum_add_distrib]
        simp [Nat.sub_add_cancel (hupper _), mul_comm]
      rw [sum_counts] at he
      omega
    have hlower (i : Row) : n ≤ w.count i + m := by
      have hi := single_le_sum (f := fun i => n - w.count i) (fun _ _ => Nat.zero_le _)
        (mem_univ i)
      rw [hsum] at hi
      omega
    refine ⟨hl, fun i => ⟨hupper i, hlower i⟩, ?_⟩
    intro k i j hij
    change (w.take k).count i ≤ (w.take k).count j + m
    obtain ⟨r, hr⟩ := splitAt k
    have hi := (hr i).1
    have hj := (hr j).2
    have he : w.count j = (w.take k).count j + (w.drop k).count j := by
      rw [← List.count_append, List.take_append_drop]
    have hm := height_mono r hij
    have hn := hlower j
    omega

/-- A word stays in the chamber when started at the given row counts. -/
private def Good (d : Row → ℕ) (w : List Row) : Prop :=
  ∀ k, Monotone (fun i => d i + (w.take k).count i)

private def words (d : Row → ℕ) : Set (List Row) :=
  {w | Good 0 w ∧ ∀ i, w.count i = d i}

private theorem words_length {d : Row → ℕ} {w : List Row} (hw : w ∈ words d) :
    w.length = ∑ i, d i := by
  rw [← sum_counts, sum_congr rfl fun i _ => hw.2 i]

private theorem words_finite (d : Row → ℕ) : (words d).Finite :=
  (List.finite_length_le Row (∑ i, d i)).subset fun _ hw => (words_length hw).le

private theorem words_mono {d : Row → ℕ} {w : List Row} (hw : w ∈ words d) : Monotone d := by
  simpa [List.take_length, hw.2] using hw.1 w.length

private theorem good_append {a : Row → ℕ} {u w : List Row}
    (hu : u ∈ words a) (hw : Good a w) : Good 0 (u ++ w) := by
  intro k
  by_cases hk : k ≤ u.length
  · rw [List.take_append_of_le_length hk]
    exact hu.1 k
  · obtain ⟨j, rfl⟩ : ∃ j, k = u.length + j := ⟨k - u.length, by omega⟩
    simpa [List.take_length_add_append, List.count_append, hu.2] using hw j

private def dec (d : Row → ℕ) (i : Row) : Row → ℕ :=
  Function.update d i (d i - 1)

private theorem sum_dec {d : Row → ℕ} {i : Row} (hi : 0 < d i) :
    (∑ j, dec d i j) + 1 = ∑ j, d j := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase (f := d) _ (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, dec d i j = ∑ j ∈ univ.erase i, d j := by
    exact sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
  rw [he]
  simp [dec]
  omega

private theorem mem_words_snoc {d : Row → ℕ} {w : List Row} {i : Row}
    (hd : Monotone d) :
    w ++ [i] ∈ words d ↔ 0 < d i ∧ w ∈ words (dec d i) := by
  have hc (j : Row) : (w ++ [i]).count j =
      w.count j + (if i = j then 1 else 0) := by simp [List.count_cons]
  constructor
  · intro h
    have hdi := h.2 i
    rw [hc, if_pos rfl] at hdi
    refine ⟨by omega, ?_, ?_⟩
    · intro k
      by_cases hk : k ≤ w.length
      · simpa [List.take_append_of_le_length hk] using h.1 k
      · rw [List.take_of_length_le (by omega)]
        simpa [List.take_append_of_le_length (Nat.le_refl w.length)] using h.1 w.length
    · intro j
      have hh := h.2 j
      rw [hc] at hh
      by_cases he : j = i
      · subst j
        simp [dec]
        omega
      · simpa [dec, Function.update_of_ne he, Ne.symm he] using hh
  · rintro ⟨hi, hw⟩
    have hcount (j : Row) : (w ++ [i]).count j = d j := by
      rw [hc, hw.2]
      by_cases he : j = i
      · subst j
        simp [dec]
        omega
      · simp [dec, Function.update_of_ne he, Ne.symm he]
    refine ⟨?_, hcount⟩
    intro k
    by_cases hk : k ≤ w.length
    · simpa [List.take_append_of_le_length hk] using hw.1 k
    · rw [List.take_of_length_le (by simp; omega)]
      simpa [hcount] using hd

private theorem words_rec {d : Row → ℕ} (hd : Monotone d) (hp : 0 < ∑ i, d i) :
    (words d).ncard = ∑ i : Row,
      if 0 < d i ∧ Monotone (dec d i) then (words (dec d i)).ncard else 0 := by
  classical
  let S (i : Row) : Set (List Row) :=
    if 0 < d i ∧ Monotone (dec d i) then (fun w => w ++ [i]) '' words (dec d i) else ∅
  have hS (i : Row) (w : List Row) :
      w ∈ S i ↔ ∃ u, u ++ [i] = w ∧ w ∈ words d := by
    dsimp [S]
    constructor
    · split_ifs with h
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, rfl, (mem_words_snoc hd).2 ⟨h.1, hu⟩⟩
      · simp
    · rintro ⟨u, rfl, hu⟩
      obtain ⟨hi, hd'⟩ := (mem_words_snoc hd).1 hu
      rw [if_pos ⟨hi, words_mono hd'⟩]
      exact ⟨u, hd', rfl⟩
  have hfin (i : Row) : (S i).Finite :=
    (words_finite d).subset fun w hw => ((hS i w).1 hw).choose_spec.2
  have hdis : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro w hi hj
    obtain ⟨u, hu, _⟩ := (hS i w).1 hi
    obtain ⟨v, hv, _⟩ := (hS j w).1 hj
    have he := congrArg List.getLast? (hu.trans hv.symm)
    exact hij (by simpa using he)
  have he : words d = ⋃ i, S i := by
    ext w
    simp only [Set.mem_iUnion, hS]
    constructor
    · intro hw
      induction w using List.reverseRecOn with
      | nil => have := words_length hw; simp at this; omega
      | append_singleton u i _ => exact ⟨i, u, rfl, hw⟩
    · rintro ⟨_, _, _, hw⟩
      exact hw
  rw [he, Set.ncard_iUnion_of_finite hfin hdis, finsum_eq_sum_of_fintype]
  apply sum_congr rfl
  intro i _
  dsimp [S]
  split_ifs
  · exact Set.ncard_image_of_injective _ fun _ _ e => List.append_cancel_right e
  · simp

private noncomputable def invFac (x : ℤ) : ℝ :=
  if 0 ≤ x then ((x.toNat)! : ℝ)⁻¹ else 0

private theorem invFac_shift (x : ℤ) : invFac (x - 1) = (x : ℝ) * invFac x := by
  by_cases h : 0 < x
  · have h₀ : 0 ≤ x - 1 := by omega
    have he : x.toNat = (x - 1).toNat + 1 := by omega
    rw [invFac, invFac, if_pos h₀, if_pos h.le]
    conv_rhs => rw [he, Nat.factorial_succ]
    have hx : ((↑((x - 1).toNat + 1) : ℕ) : ℝ) = x := by
      rw [← he, ← Int.cast_natCast, Int.toNat_of_nonneg h.le]
    push_cast only [Nat.cast_mul]
    rw [hx]
    have hne : (x : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp
  · rcases eq_or_lt_of_le (le_of_not_gt h) with rfl | hn
    · norm_num [invFac]
    · have h' : ¬ 0 ≤ x - 1 := by omega
      rw [invFac, invFac, if_neg h', if_neg (not_le.mpr hn), mul_zero]

/-- The reciprocal factorial matrix for walks with shifted row counts. -/
private noncomputable def mat (x : Row → ℤ) : Matrix Row Row ℝ :=
  Matrix.of fun i j => invFac (x i - j.val)

private def down (x : Row → ℤ) (i : Row) : Row → ℤ :=
  Function.update x i (x i - 1)

private theorem sum_row_values : ∑ i : Row, (i.val : ℕ) = 15 := by decide

/-- Summing over the decremented rows gives the determinant recurrence for unit steps. -/
private theorem det_rec (x : Row → ℤ) :
    ∑ i, (mat (down x i)).det = ((∑ i, (x i : ℝ)) - 15) * (mat x).det := by
  have det_exp (y : Row → ℤ) : (mat y).det = ∑ σ : Equiv.Perm Row,
      (Equiv.Perm.sign σ : ℤ) • ∏ j, invFac (y j - (σ j).val) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  simp_rw [det_exp]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro σ _
  have update_prod (i : Row) :
      (∏ j, invFac (down x i j - (σ j).val)) =
        ((x i : ℝ) - (σ i).val) * ∏ j, invFac (x j - (σ j).val) := by
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase (f := fun j => invFac (x j - (σ j).val))
      _ (mem_univ i)]
    have he : (∏ j ∈ univ.erase i, invFac (down x i j - (σ j).val)) =
        ∏ j ∈ univ.erase i, invFac (x j - (σ j).val) :=
      prod_congr rfl fun j hj => by rw [down, Function.update_of_ne (mem_erase.mp hj).1]
    rw [he, down, Function.update_self, show x i - 1 - (σ i).val = (x i - (σ i).val) - 1 by ring,
      invFac_shift]
    push_cast
    ring
  simp_rw [update_prod, zsmul_eq_mul, ← mul_assoc, mul_comm ((Equiv.Perm.sign σ : ℤ) : ℝ),
    mul_assoc, ← sum_mul]
  rw [sum_sub_distrib, Equiv.sum_comp σ (fun i : Row => (i.val : ℝ))]
  have hv : ∑ i : Row, (i.val : ℝ) = 15 := by exact_mod_cast sum_row_values
  rw [hv]

private def coords (d : Row → ℕ) (i : Row) : ℤ := (d i : ℤ) + i.val

/-- An invalid decrement gives either a zero row or two equal rows. -/
private theorem det_invalid {d : Row → ℕ} (hd : Monotone d) (i : Row)
    (hi : ¬ (0 < d i ∧ Monotone (dec d i))) :
    (mat (down (coords d) i)).det = 0 := by
  by_cases hz : 0 < d i
  · have hn : ¬ Monotone (dec d i) := fun h => hi ⟨hz, h⟩
    simp only [Monotone, not_forall, not_le] at hn
    obtain ⟨a, b, hab, hlt⟩ := hn
    have hb : b = i := by
      by_contra hb
      rw [dec, Function.update_of_ne hb] at hlt
      by_cases ha : a = i
      · subst a
        rw [Function.update_self] at hlt
        exact (not_lt_of_ge ((Nat.sub_le _ _).trans (hd hab))) hlt
      · rw [Function.update_of_ne ha] at hlt
        exact (not_lt_of_ge (hd hab)) hlt
    subst b
    have ha : a < i := lt_of_le_of_ne hab (fun e => by subst a; exact (lt_irrefl _ hlt))
    rw [dec, Function.update_self, Function.update_of_ne ha.ne] at hlt
    let j : Row := ⟨i.val - 1, by omega⟩
    have haj : a ≤ j := by
      change a.val ≤ i.val - 1
      have : a.val < i.val := ha
      omega
    have hji : j < i := by
      change i.val - 1 < i.val
      have : a.val < i.val := ha
      omega
    have hj : d a ≤ d j := hd haj
    have hdji : d j ≤ d i := hd hji.le
    have ed : d j = d i := by omega
    have ej : j.val + 1 = i.val := by
      have : a.val < i.val := ha
      dsimp [j]
      omega
    apply Matrix.det_zero_of_row_eq hji.ne
    funext k
    simp only [mat, Matrix.of_apply, down, Function.update_of_ne hji.ne, Function.update_self]
    congr 2
    simp only [coords, ed]
    omega
  · have hdi : d i = 0 := by omega
    by_cases h0 : i.val = 0
    · apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      simp only [mat, Matrix.of_apply, down, Function.update_self, coords, hdi, h0,
        Nat.cast_zero, add_zero, zero_sub]
      exact if_neg (by omega)
    · let j : Row := ⟨i.val - 1, by omega⟩
      have hji : j < i := by change i.val - 1 < i.val; omega
      have hdj : d j ≤ d i := hd hji.le
      have ed : d j = d i := by omega
      have ej : j.val + 1 = i.val := by dsimp [j]; omega
      apply Matrix.det_zero_of_row_eq hji.ne
      funext k
      simp only [mat, Matrix.of_apply, down, Function.update_of_ne hji.ne, Function.update_self]
      congr 2
      simp only [coords, ed]
      omega

private theorem coords_dec {d : Row → ℕ} {i : Row} (hi : 0 < d i) :
    coords (dec d i) = down (coords d) i := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [coords, dec, down, Function.update_self]
    omega
  · simp [coords, dec, down, Function.update_of_ne h]

private theorem invFac_poch (x j : ℕ) :
    invFac ((x : ℤ) - j) =
      ((x ! : ℝ)⁻¹ * (descPochhammer ℝ j).eval (x : ℝ)) := by
  rw [descPochhammer_eval_eq_descFactorial]
  by_cases h : j ≤ x
  · have hn : 0 ≤ (x : ℤ) - j := by omega
    have ht : ((x : ℤ) - j).toNat = x - j := by omega
    rw [invFac, if_pos hn, ht, ← Nat.factorial_mul_descFactorial h]
    push_cast
    have hne : (x.descFactorial j : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_eq_zero_iff_lt.not.mpr (not_lt.mpr h))
    field_simp
  · have hn : ¬ 0 ≤ (x : ℤ) - j := by omega
    rw [invFac, if_neg hn, Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge h)]
    simp

private noncomputable def vand (d : Row → ℕ) : ℝ :=
  ∏ i : Row, ∏ j ∈ Ioi i, (((d j : ℝ) + j.val) - ((d i : ℝ) + i.val))

private noncomputable def denom (d : Row → ℕ) : ℝ :=
  ∏ i : Row, ((d i + i.val)! : ℝ)

private theorem denom_pos (d : Row → ℕ) : 0 < denom d := by
  unfold denom
  positivity

private theorem det_coords (d : Row → ℕ) :
    (mat (coords d)).det = vand d / denom d := by
  let v (i : Row) : ℝ := ((d i + i.val : ℕ) : ℝ)
  let A : Matrix Row Row ℝ := Matrix.of fun i j => (descPochhammer ℝ j.val).eval (v i)
  have he : mat (coords d) = Matrix.of (fun i j => ((d i + i.val)! : ℝ)⁻¹ * A i j) := by
    ext i j
    simpa [coords, mat, A, v, Nat.cast_add] using invFac_poch (d i + i.val) j.val
  rw [he, Matrix.det_mul_column, ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (p := fun j => descPochhammer ℝ j.val) v (fun i => descPochhammer_natDegree ℝ i.val)
    (fun i => monic_descPochhammer ℝ i.val), Matrix.det_vandermonde]
  simp [v, vand, denom, div_eq_mul_inv, prod_inv_distrib, mul_comm]

private theorem words_det (d : Row → ℕ) (hd : Monotone d) :
    ((words d).ncard : ℝ) = ((∑ i, d i)! : ℝ) * (mat (coords d)).det := by
  generalize hs : ∑ i, d i = s
  induction s generalizing d with
  | zero =>
    have hd0 : d = 0 := by
      funext i
      have hi := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ i)
      rw [hs] at hi
      exact Nat.eq_zero_of_le_zero hi
    subst d
    have hw : words 0 = {[]} := by
      ext w
      constructor
      · intro h
        have := words_length h
        simpa using this
      · intro h
        have : w = [] := h
        subst w
        simp [words, Good, monotone_const]
    have hm : (mat (coords 0)).det = 1 := by
      rw [Matrix.det_of_isLowerTriangular]
      · simp [mat, coords, invFac]
      · intro i j hij
        change i.val < j.val at hij
        change invFac ((0 : ℤ) + i.val - j.val) = 0
        exact if_neg (by omega)
    simp [hw, hm]
  | succ s ih =>
    classical
    rw [words_rec hd (by omega), Nat.cast_sum]
    simp_rw [Nat.cast_ite, Nat.cast_zero]
    have hr : ∑ i : Row, ((coords d i : ℤ) : ℝ) - 15 = (s + 1 : ℝ) := by
      simp only [coords, Int.cast_add, Int.cast_natCast, sum_add_distrib]
      have hv : ∑ i : Row, (i.val : ℝ) = 15 := by exact_mod_cast sum_row_values
      have hs' : ∑ i, (d i : ℝ) = (s : ℝ) + 1 := by exact_mod_cast hs
      rw [hv, hs']; ring
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      mul_comm ((s : ℝ) + 1) (s.factorial : ℝ), mul_assoc, ← hr, ← det_rec, mul_sum]
    apply sum_congr rfl
    intro i _
    split_ifs with hi
    · have hh := sum_dec hi.1
      rw [hs] at hh
      rw [ih _ hi.2 (by omega), coords_dec hi.1]
    · simp [det_invalid hd i hi]

private theorem words_hook (d : Row → ℕ) (hd : Monotone d) :
    ((words d).ncard : ℝ) = ((∑ i, d i)! : ℝ) * vand d / denom d := by
  rw [words_det d hd, det_coords, mul_div_assoc]

private theorem vand_zero :
    vand 0 = ∏ j ∈ range 6, (j ! : ℝ) := by
  have he := Matrix.det_vandermonde_id_eq_superFactorial (R := ℝ) 5
  rw [Matrix.det_vandermonde] at he
  calc
    vand 0 = ((5 : ℕ).superFactorial : ℝ) := by
      simpa only [vand, Pi.zero_apply, Nat.cast_zero, zero_add] using he
    _ = _ := by
      rw [← Nat.cast_prod]
      exact_mod_cast (show (5 : ℕ).superFactorial = (∏ j ∈ range 6, j.factorial) by decide)

private theorem one_le_vand_zero : 1 ≤ vand 0 := by
  rw [vand_zero]
  exact Finset.one_le_prod fun j _ => by exact_mod_cast Nat.factorial_pos j

private noncomputable def hook (r : ℕ) : ℝ :=
  ((6 * r)! : ℝ) * vand 0 / denom (fun _ => r)

private theorem hook_eq (r : ℕ) :
    hook r = ((6 * r)! : ℝ) * (∏ j ∈ range 6, (j ! : ℝ)) /
      ∏ j ∈ range 6, ((r + j)! : ℝ) := by
  rw [hook, vand_zero, denom, Fin.prod_univ_eq_prod_range (fun j => ((r + j)! : ℝ))]

private theorem hook_pos (r : ℕ) : 0 < hook r := by
  rw [hook_eq]
  positivity

private theorem hook_zero : hook 0 = 1 := by
  rw [hook_eq]
  simp
  positivity

private theorem factorial_split (a k : ℕ) :
    ((a + k)! : ℝ) = (a ! : ℝ) * ∏ i : Fin k, ((a : ℝ) + i.val + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a + k.succ = (a + k).succ by omega, Nat.factorial_succ, Nat.cast_mul,
      Fin.prod_univ_castSucc, ih]
    simp
    ring

private theorem hook_succ (n : ℕ) :
    hook (n + 1) = hook n * ∏ i : Row, (((6 : ℝ) * n + i.val + 1) / (n + i.val + 1)) := by
  have hD : denom (fun _ => n + 1) = denom (fun _ => n) *
      ∏ i : Row, ((n : ℝ) + i.val + 1) := by
    unfold denom
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [show n + 1 + i.val = (n + i.val).succ by omega, Nat.factorial_succ]
    push_cast
    ring
  unfold hook
  rw [hD, show 6 * (n + 1) = 6 * n + 6 by omega, factorial_split, prod_div_distrib]
  push_cast
  ring

private theorem hook_grow (n t : ℕ) : hook (n + t) ≤ hook n * (6 : ℝ) ^ (6 * t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show n + t.succ = n + t + 1 by omega, hook_succ,
      show 6 * t.succ = 6 * t + 6 by omega, pow_add, ← mul_assoc]
    have hprod :
        (∏ i : Row, ((6 : ℝ) * (n + t : ℕ) + i.val + 1) / ((n + t : ℕ) + i.val + 1)) ≤ 6 ^ 6 := by
      calc
        _ ≤ ∏ _i : Row, (6 : ℝ) := by
          apply prod_le_prod
          · intro i _
            positivity
          · intro i _
            apply (div_le_iff₀ (by positivity)).2
            have hi : (0 : ℝ) ≤ i.val := by positivity
            linarith
        _ = _ := by simp
    have hn := (hook_pos n).le
    exact mul_le_mul ih hprod (by positivity) (by positivity)

private def paddingProduct (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)

private theorem hook_lower_aux (n : ℕ) :
    (6 : ℝ) ^ (6 * n) ≤ hook n * (paddingProduct n)^6 := by
  induction n with
  | zero => norm_num [hook_zero, paddingProduct]
  | succ n ih =>
    have hprod : (6 * ((n : ℝ) + 1) / (n + 6)) ^ 6 ≤
        ∏ i : Row, (((6 : ℝ) * n + i.val + 1) / (n + i.val + 1)) := by
      calc
        _ = ∏ _i : Row, (6 * ((n : ℝ) + 1) / (n + 6)) := by
          rw [prod_const, card_univ, Fintype.card_fin]
        _ ≤ _ := by
          apply prod_le_prod
          · intro i _
            positivity
          · intro i _
            have hi : (i.val : ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
            have hn : (0 : ℝ) ≤ n := by positivity
            apply (div_le_div_iff₀ (by positivity) (by positivity)).2
            nlinarith [mul_nonneg hn (sub_nonneg.mpr hi)]
    have he : 6 * ((n : ℝ) + 1) / (n + 6) * paddingProduct (n + 1) =
        6 * paddingProduct n := by
      unfold paddingProduct
      push_cast
      field_simp
      ring
    calc
      (6 : ℝ) ^ (6 * (n + 1)) = (6 : ℝ) ^ (6 * n) * 6 ^ 6 := by rw [Nat.mul_add, pow_add, mul_one]
      _ ≤ hook n * (paddingProduct n)^6 * 6^6 := by gcongr
      _ = hook n * (6 * ((n : ℝ) + 1) / (n + 6)) ^ 6 * (paddingProduct (n + 1)) ^ 6 := by
        rw [mul_assoc, mul_assoc (hook n), ← mul_pow, ← mul_pow, he, mul_comm (paddingProduct n) 6]
      _ ≤ hook (n + 1) * (paddingProduct (n + 1)) ^ 6 := by
        rw [hook_succ]
        gcongr
        exact (hook_pos n).le

private theorem hook_lower (n : ℕ) :
    (6 : ℝ) ^ (6 * n) ≤ hook n * ((n : ℝ) + 5)^30 := by
  refine (hook_lower_aux n).trans ?_
  have hp : paddingProduct n ≤ ((n : ℝ) + 5)^5 := by
    unfold paddingProduct
    rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one]
    gcongr <;> linarith
  calc
    _ ≤ hook n * (((n : ℝ) + 5)^5)^6 := by
      have hn : 0 ≤ hook n := (hook_pos _).le
      have hpp : 0 ≤ paddingProduct n := by unfold paddingProduct; positivity
      gcongr
    _ = _ := by rw [← pow_mul]

private theorem factorial_bounds (r s : ℕ) {l u : ℝ} (hl0 : 0 ≤ l)
    (hl : l ≤ (r : ℝ) + 1) (hu : (r : ℝ) + s ≤ u) :
    ((r ! : ℝ) * l^s ≤ ((r + s)! : ℝ)) ∧ (((r + s)! : ℝ) ≤ (r ! : ℝ) * u^s) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs : (r : ℝ) + s ≤ u := by push_cast at hu; linarith
    obtain ⟨hl', hu'⟩ := ih hs
    have hu0 : 0 ≤ u := by linarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) s]
    rw [show r + s.succ = (r + s).succ by omega, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, Nat.cast_add, mul_comm ((r : ℝ) + s + 1), pow_succ, pow_succ,
      ← mul_assoc, ← mul_assoc]
    push_cast at hu
    exact ⟨mul_le_mul hl' (by linarith [Nat.cast_nonneg (α := ℝ) s]) hl0 (by positivity),
      mul_le_mul hu' (by linarith) (by positivity) (by positivity)⟩

private theorem ratio_power (a b s : ℕ) (ha : 0 < a) (hs : s * b ≤ a) :
    (((a : ℝ) + b) / a)^s ≤ Real.exp 1 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hs' : (s : ℝ) * b ≤ a := by exact_mod_cast hs
  have he : ((a : ℝ) + b) / a = 1 + (b : ℝ) / a := by
    rw [add_div, div_self ha'.ne']
  calc
    _ ≤ (Real.exp ((b : ℝ) / a))^s := by
      apply pow_le_pow_left₀ (by positivity)
      rw [he, add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp ((s : ℝ) * ((b : ℝ) / a)) := by rw [Real.exp_nat_mul]
    _ ≤ _ := by rw [Real.exp_le_exp, ← mul_div_assoc, div_le_one ha']; exact hs'

private theorem vand_bounds (r D : ℕ) (u : Row → ℕ) (hu : ∀ i, u i ≤ D)
    (hm : Monotone u) :
    vand 0 ≤ vand (fun i => r + u i) ∧
      vand (fun i => r + u i) ≤ vand 0 * ((D : ℝ) + 5)^15 := by
  have entry (i j : Row) (hij : i < j) : (j.val : ℝ) - i.val ≤
      ((r + u j : ℕ) : ℝ) + j.val - (((r + u i : ℕ) : ℝ) + i.val) ∧
      ((r + u j : ℕ) : ℝ) + j.val - (((r + u i : ℕ) : ℝ) + i.val) ≤ (D : ℝ) + 5 := by
    have hdu : (u i : ℝ) ≤ u j := by exact_mod_cast hm hij.le
    have hDj : (u j : ℝ) ≤ D := by exact_mod_cast hu j
    have hj5 : (j.val : ℝ) ≤ 5 := by exact_mod_cast (show j.val ≤ 5 by omega)
    push_cast
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (u i), Nat.cast_nonneg (α := ℝ) i.val]
  have nonneg_entry (i j : Row) (hij : i < j) :
      0 ≤ ((r + u j : ℕ) : ℝ) + j.val - (((r + u i : ℕ) : ℝ) + i.val) := by
    exact (sub_nonneg.mpr (by exact_mod_cast hij.le)).trans (entry i j hij).1
  constructor
  · unfold vand
    apply prod_le_prod
    · intro i _
      apply prod_nonneg
      intro j hj
      simpa using (sub_nonneg.mpr (by exact_mod_cast (mem_Ioi.mp hj).le) :
        0 ≤ (j.val : ℝ) - i.val)
    · intro i _
      apply prod_le_prod
      · intro j hj
        simpa using (sub_nonneg.mpr (by exact_mod_cast (mem_Ioi.mp hj).le) :
          0 ≤ (j.val : ℝ) - i.val)
      · intro j hj
        simpa using (entry i j (mem_Ioi.mp hj)).1
  · calc
      _ ≤ ∏ i : Row, ∏ _j ∈ Ioi i, ((D : ℝ) + 5) := by
        unfold vand
        apply prod_le_prod
        · intro i _
          exact prod_nonneg fun j hj => nonneg_entry i j (mem_Ioi.mp hj)
        · intro i _
          exact prod_le_prod (fun j hj => nonneg_entry i j (mem_Ioi.mp hj))
            (fun j hj => (entry i j (mem_Ioi.mp hj)).2)
      _ = ((D : ℝ) + 5)^15 := by
        simp only [prod_const, prod_pow_eq_pow_sum]
        congr 1
      _ ≤ _ := by
        have hp : 0 ≤ ((D : ℝ) + 5)^15 := by positivity
        simpa using mul_le_mul_of_nonneg_right one_le_vand_zero hp

/-- Near a large rectangle, the factorial shifts differ from their powers by bounded factors. -/
private theorem words_compare (r D : ℕ) (u : Row → ℕ) (hr : 0 < r)
    (hu : ∀ i, u i ≤ D) (hm : Monotone u)
    (hs : (∑ i, u i) * (D + 5) ≤ r) :
    let s := ∑ i, u i
    let d := fun i => r + u i
    hook r * 6^s / Real.exp 1 ≤ ((words d).ncard : ℝ) ∧
      ((words d).ncard : ℝ) ≤ hook r * 6^s * ((D : ℝ) + 5)^15 * Real.exp 1 := by
  intro s d
  let R : ℝ := r
  let U : ℝ := (r : ℝ) + D + 5
  let P := denom (fun _ => r)
  let F : ℝ := (6 * r)!
  have hR : 0 < R := by change (0 : ℝ) < (r : ℝ); exact_mod_cast hr
  have hU : 0 < U := by dsimp [U]; positivity
  have hP : 0 < P := denom_pos _
  have hF : 0 < F := by dsimp [F]; positivity
  have hsum : ∑ i, d i = 6 * r + s := by simp [d, sum_add_distrib, mul_comm, s]
  have hsD : s ≤ 6 * D := calc
    s ≤ ∑ _i : Row, D := sum_le_sum fun i _ => hu i
    _ = _ := by simp [mul_comm]
  have hsf : (6 * r : ℕ) + (s : ℝ) ≤ 6 * U := by
    have hs' : (s : ℝ) ≤ 6 * (D : ℝ) := by exact_mod_cast hsD
    simp only [U, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  obtain ⟨hfl, hfu⟩ := factorial_bounds (6 * r) s
    (l := 6 * R) (u := 6 * U) (by positivity) (by dsimp [R]; push_cast; linarith) hsf
  have hl : F * (6 * R)^s ≤ ((∑ i, d i)! : ℝ) := by rw [hsum]; exact hfl
  have hh : ((∑ i, d i)! : ℝ) ≤ F * (6 * U)^s := by rw [hsum]; exact hfu
  have hf (i : Row) := factorial_bounds (r + i.val) (u i) (l := R) (u := U)
    hR.le (by dsimp [R]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i.val]) (by
      have hi : (i.val : ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
      have hui : (u i : ℝ) ≤ D := by exact_mod_cast hu i
      simp only [U, Nat.cast_add]
      linarith)
  have he (v : ℝ) :
      (∏ i : Row, ((r + i.val)! : ℝ) * v^(u i)) = P * v^s := by
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
    rfl
  have hdl : P * R^s ≤ denom d := by
    rw [← he]
    exact prod_le_prod (fun i _ => by positivity) (fun i _ => by
      simpa [denom, d, add_right_comm] using (hf i).1)
  have hdu : denom d ≤ P * U^s := by
    rw [← he]
    exact prod_le_prod (fun i _ => by positivity) (fun i _ => by
      simpa [denom, d, add_right_comm] using (hf i).2)
  obtain ⟨hvl, hvu⟩ := vand_bounds r D u hu hm
  have hv : 0 ≤ vand 0 := le_trans zero_le_one one_le_vand_zero
  have hq : (U / R)^s ≤ Real.exp 1 := by
    simpa [U, R, add_assoc, Nat.cast_add] using ratio_power r (D + 5) s hr hs
  have hd : Monotone d := fun i j h => Nat.add_le_add_left (hm h) _
  have hden := (denom_pos d).le
  have hve : 0 ≤ vand d := hv.trans hvl
  have hnum : 0 ≤ ((∑ i, d i)! : ℝ) * vand d := by positivity
  rw [words_hook d hd]
  have hl' : F * (6 * R)^s * vand 0 / (P * U^s) ≤ ((∑ i, d i)! : ℝ) * vand d / denom d := by
    apply (div_le_div_iff₀ (by positivity) (denom_pos _)).2
    gcongr
  have hh' : ((∑ i, d i)! : ℝ) * vand d / denom d ≤
      F * (6 * U)^s * (vand 0 * ((D : ℝ) + 5)^15) / (P * R^s) := by
    apply (div_le_div_iff₀ (denom_pos _) (by positivity)).2
    gcongr
  constructor
  · refine le_trans ?_ hl'
    have hnon : 0 ≤ F * (6 * R)^s * vand 0 / (P * U^s) := by positivity
    apply (div_le_iff₀ (Real.exp_pos 1)).2
    calc
      hook r * 6^s = F * (6 * R)^s * vand 0 / (P * U^s) * (U / R)^s := by
        rw [hook, mul_pow, div_pow]
        change F * vand 0 / P * 6^s = _
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hnon
  · refine le_trans hh' ?_
    calc
      _ = hook r * 6^s * ((D : ℝ) + 5)^15 * (U / R)^s := by
        rw [hook, mul_pow, div_pow]
        change _ = F * vand 0 / P * 6^s * ((D : ℝ) + 5)^15 * (U^s / R^s)
        ring
      _ ≤ _ := by
        have hp := (hook_pos r).le
        exact mul_le_mul_of_nonneg_left hq (by positivity)

private def deficitPaths (n m : ℕ) : Set (List (Fin n → ℕ)) :=
  {L | IsPath n L ∧ 6 * n + 1 - L.length = m}

private def fiber (n m : ℕ) (e : Row → Fin (m + 1)) : Set (List (Fin n → ℕ)) :=
  {L | L ∈ deficitPaths n m ∧ ∀ i, (code L).count i + (e i).val = n}

private theorem fibers_cover (n m : ℕ) : deficitPaths n m = ⋃ e, fiber n m e := by
  ext L
  simp only [Set.mem_iUnion]
  constructor
  · intro h
    obtain ⟨_, hb, _⟩ := code_properties h.1 h.2
    let e (i : Row) : Fin (m + 1) := ⟨n - (code L).count i, by have := (hb i).2; omega⟩
    exact ⟨e, h, fun i => Nat.add_sub_of_le (hb i).1⟩
  · rintro ⟨_, h, _⟩
    exact h

private def spread (m : ℕ) : ℕ := 6 * (m + 1)

/-- The rectangular part of the padding is quadratic in the available row spread. -/
private def padding (m : ℕ) : ℕ :=
  6 * spread m * (spread m + 5) + m + 1

private def offset (m : ℕ) (i : Row) : ℕ := (m + 1) * i.val

private theorem offset_mono (m : ℕ) : Monotone (offset m) :=
  fun _ _ h => Nat.mul_le_mul_left _ h

private theorem offset_le (m : ℕ) (i : Row) : offset m i + m ≤ spread m := by
  have hi : i.val ≤ 5 := by omega
  have hm := Nat.mul_le_mul_left (m + 1) hi
  unfold offset spread
  omega

private theorem good_padded {n m : ℕ} {L : List (Fin n → ℕ)} (hL : L ∈ deficitPaths n m) :
    Good (fun i => padding m + offset m i) (code L) := by
  obtain ⟨_, _, h⟩ := code_properties hL.1 hL.2
  intro k i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · rfl
  · have hm := Nat.mul_le_mul_left (m + 1) (show i.val + 1 ≤ j.val from hij)
    rw [Nat.mul_add, mul_one] at hm
    have hc := h k i j hij.le
    change padding m + offset m i + _ ≤ padding m + offset m j + _
    dsimp [offset]
    omega

private theorem padded_count {n m : ℕ} (e : Row → Fin (m + 1))
    (L₀ : List (Fin n → ℕ)) (h₀ : L₀ ∈ fiber n m e) :
    let a := fun i => padding m + offset m i
    let b := fun i => a i + (code L₀).count i
    (words a).ncard * (fiber n m e).ncard ≤ (words b).ncard := by
  intro a b
  rw [← Set.ncard_prod]
  apply Set.ncard_le_ncard_of_injOn (fun (p : List Row × List (Fin n → ℕ)) => p.1 ++ code p.2)
    _ _ (words_finite b)
  · rintro ⟨u, L⟩ ⟨hu, hL⟩
    refine ⟨good_append hu (good_padded hL.1), ?_⟩
    intro i
    have hc : (code L).count i = (code L₀).count i :=
      Nat.add_right_cancel ((hL.2 i).trans (h₀.2 i).symm)
    simp [List.count_append, hu.2, b, hc]
  · rintro ⟨u, L⟩ ⟨hu, hL⟩ ⟨v, M⟩ ⟨hv, hM⟩ h
    change u ++ code L = v ++ code M at h
    have hlen := words_length hu
    have hlen' := words_length hv
    have he : (u ++ code L).take (∑ i, a i) = (v ++ code M).take (∑ i, a i) :=
      congrArg (List.take (∑ i, a i)) h
    rw [List.take_append_of_le_length hlen.ge, List.take_append_of_le_length hlen'.ge,
      List.take_of_length_le hlen.le, List.take_of_length_le hlen'.le] at he
    change u = v at he
    subst v
    exact Prod.ext rfl (code_injOn n hL.1.1 hM.1.1 (List.append_cancel_left h))

private theorem sum_offsets_le (D : ℕ) {u : Row → ℕ} (hu : ∀ i, u i ≤ D) :
    ∑ i, u i ≤ 6 * D := calc
  _ ≤ ∑ _i : Row, D := sum_le_sum fun i _ => hu i
  _ = _ := by simp [mul_comm]

private theorem fiber_bound (n m : ℕ) (e : Row → Fin (m + 1)) :
    ((fiber n m e).ncard : ℝ) ≤
      hook n * (((padding m : ℝ) + 5)^30 * ((spread m : ℝ) + 5)^15 *
        Real.exp 1 ^ 2 * (1 / 6 : ℝ)^m) := by
  by_cases hn : (fiber n m e).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Set.ncard_empty, Nat.cast_zero]
    have h := (hook_pos n).le
    positivity
  obtain ⟨L, hL⟩ := hn
  obtain ⟨hLen, hcnt, _⟩ := code_properties hL.1.1 hL.1.2
  let D := spread m
  let K := padding m
  let r := n + K - m
  let v := offset m
  let w (i : Row) := v i + ((code L).count i + m - n)
  let a (i : Row) := K + v i
  let b (i : Row) := a i + (code L).count i
  let s := ∑ i, v i
  let t := ∑ i, w i
  have hK : 6 * D * (D + 5) + m + 1 = K := rfl
  have hKpos : 0 < K := by omega
  have hr : n + 6 * D * (D + 5) + 1 = r := by dsimp [r]; omega
  have hrpos : 0 < r := by omega
  have hnr : n ≤ r := by omega
  have hv (i : Row) : v i ≤ D := (Nat.le_add_right _ _).trans (offset_le m i)
  have hw (i : Row) : w i ≤ D := by
    have hi := (hcnt i).1
    have hj : v i + m ≤ D := offset_le m i
    dsimp [w]
    omega
  have hbe : b = fun i => r + w i := by
    funext i
    have hi := (hcnt i).2
    dsimp [b, a, r, w]
    omega
  have hb : Monotone b := by
    have hgood := good_padded hL.1
    simpa [Good, a, b, K, v] using hgood (code L).length
  have hwm : Monotone w := by
    intro i j hij
    have he := hb hij
    simpa only [hbe, Nat.add_le_add_iff_left] using he
  have hsu : s * (D + 5) ≤ K :=
    (Nat.mul_le_mul_right _ (sum_offsets_le D hv)).trans (by omega)
  have htu : t * (D + 5) ≤ r :=
    (Nat.mul_le_mul_right _ (sum_offsets_le D hw)).trans (by omega)
  have hAl := (words_compare K D v hKpos hv (offset_mono m) hsu).1
  have hBu := (words_compare r D w hrpos hw hwm htu).2
  change hook K * 6^s / Real.exp 1 ≤ ((words a).ncard : ℝ) at hAl
  change ((words (fun i => r + w i)).ncard : ℝ) ≤ hook r * 6^t * ((D : ℝ) + 5)^15 *
    Real.exp 1 at hBu
  rw [← hbe] at hBu
  have hsA : ∑ i, a i = 6 * K + s := by simp [a, s, sum_add_distrib]
  have hsB : ∑ i, b i = 6 * r + t := by simp [hbe, t, sum_add_distrib]
  have hlenB : ∑ i, b i = (∑ i, a i) + (code L).length := by simp [b, sum_add_distrib, sum_counts]
  have hex : 6 * (r - n) + t + m = 6 * K + s := by omega
  have hpow : (6 : ℝ) ^ (6 * (r - n)) * 6^t = (6 : ℝ) ^ (6 * K + s) * (1 / 6 : ℝ)^m := by
    rw [← pow_add, div_pow, one_pow, one_div]
    apply (eq_mul_inv_iff_mul_eq₀ (by positivity : (6 : ℝ)^m ≠ 0)).2
    rw [← pow_add, hex]
  have hgr : hook r ≤ hook n * 6^(6 * (r - n)) := by
    have hh := hook_grow n (r - n)
    rwa [Nat.add_sub_of_le hnr] at hh
  have hN : ((words a).ncard : ℝ) * ((fiber n m e).ncard : ℝ) ≤ ((words b).ncard : ℝ) := by
    exact_mod_cast padded_count e L hL
  have hPA : 0 < ((words a).ncard : ℝ) := lt_of_lt_of_le (by
    have hp := hook_pos K
    positivity) hAl
  have hlo : (6 : ℝ) ^ (6*K+s) ≤ ((words a).ncard : ℝ) * ((((K : ℝ) + 5)^30) * Real.exp 1) := by
    have h := (div_le_iff₀ (Real.exp_pos 1)).1 hAl
    calc
      _ = (6 : ℝ) ^ (6*K) * 6^s := pow_add _ _ _
      _ ≤ hook K * ((K : ℝ) + 5)^30 * 6^s :=
        mul_le_mul_of_nonneg_right (hook_lower K) (by positivity)
      _ = hook K * 6^s * ((K : ℝ) + 5)^30 := by ring
      _ ≤ ((words a).ncard : ℝ) * Real.exp 1 * ((K : ℝ) + 5)^30 :=
        mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_left _ hPA
  have hp := (hook_pos n).le
  calc
    ((words a).ncard : ℝ) * ((fiber n m e).ncard : ℝ) ≤ ((words b).ncard : ℝ) := hN
    _ ≤ hook r * 6^t * ((D : ℝ) + 5)^15 * Real.exp 1 := hBu
    _ ≤ (hook n * 6^(6 * (r - n))) * 6^t * ((D : ℝ) + 5)^15 * Real.exp 1 := by gcongr
    _ = (6 : ℝ) ^ (6*K+s) * (hook n * ((D : ℝ) + 5)^15 * Real.exp 1 * (1 / 6 : ℝ)^m) := by
      rw [mul_assoc (hook n), hpow]
      ring
    _ ≤ ((words a).ncard : ℝ) * (((K : ℝ) + 5)^30 * Real.exp 1) *
        (hook n * ((D : ℝ) + 5)^15 * Real.exp 1 * (1 / 6 : ℝ)^m) :=
      mul_le_mul_of_nonneg_right hlo (by positivity)
    _ = _ := by ring

private noncomputable def majorant (m : ℕ) : ℝ :=
  Real.exp 1 ^ 2 * 11 ^ 15 * 500 ^ 30 * ((m : ℝ) + 1)^81 * (1 / 6 : ℝ)^m

private theorem majorant_summable : Summable majorant := by
  let C : ℝ := Real.exp 1 ^ 2 * 11 ^ 15 * 500 ^ 30
  have h := summable_pow_mul_geometric_of_norm_lt_one 81 (by norm_num : ‖(1 / 6 : ℝ)‖ < 1)
  have hs := ((summable_nat_add_iff 1).2 h).mul_left (6 * C)
  have he : (fun m : ℕ => 6 * C * (((m + 1 : ℕ) : ℝ)^81 * (1 / 6 : ℝ)^(m + 1))) =
      majorant := by
    funext m
    simp only [majorant, Nat.cast_add, Nat.cast_one, pow_succ (1 / 6 : ℝ) m, C]
    ring
  exact he ▸ hs

private theorem deficit_bound (n m : ℕ) :
    ((deficitPaths n m).ncard : ℝ) ≤ hook n * majorant m := by
  have hc : (((deficitPaths n m).ncard : ℕ) : ℝ) ≤ ∑ e : Row → Fin (m + 1),
      ((fiber n m e).ncard : ℝ) := by
    rw [fibers_cover n m, ← Nat.cast_sum]
    exact_mod_cast Set.ncard_iUnion_le_of_fintype (fiber n m)
  have hD : ((spread m : ℕ) : ℝ) + 5 ≤ 11 * ((m : ℝ) + 1) := by
    unfold spread
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hK : ((padding m : ℕ) : ℝ) + 5 ≤ 500 * ((m : ℝ) + 1)^2 := by
    unfold padding spread
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m, sq_nonneg (m : ℝ)]
  have hp := (hook_pos n).le
  calc
    _ ≤ ∑ e : Row → Fin (m + 1), ((fiber n m e).ncard : ℝ) := hc
    _ ≤ ∑ _e : Row → Fin (m + 1), hook n *
        (((padding m : ℝ) + 5)^30 * ((spread m : ℝ) + 5)^15 *
          Real.exp 1 ^ 2 * (1 / 6 : ℝ)^m) := sum_le_sum fun e _ => fiber_bound n m e
    _ = ((m : ℝ) + 1)^6 * (hook n *
        (((padding m : ℝ) + 5)^30 * ((spread m : ℝ) + 5)^15 *
          Real.exp 1 ^ 2 * (1 / 6 : ℝ)^m)) := by
      simp only [sum_const, Fintype.card_pi, Fintype.card_fin, prod_const, card_univ,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    _ ≤ ((m : ℝ) + 1)^6 * (hook n *
        ((500 * ((m : ℝ) + 1)^2)^30 * (11 * ((m : ℝ) + 1))^15 *
          Real.exp 1 ^ 2 * (1 / 6 : ℝ)^m)) := by gcongr
    _ = _ := by
      simp only [majorant, mul_pow, ← pow_mul]
      ring

end A227603

theorem OMA.solution : OMA.R_oeis_a227603_R1.H2 := by
  unfold OMA.R_oeis_a227603_R1.H2
  dsimp only
  refine ⟨A227603.majorant, A227603.majorant_summable, Filter.Eventually.of_forall ?_⟩
  intro n m
  rw [← A227603.hook_eq, Real.norm_of_nonneg (by
    exact div_nonneg (Nat.cast_nonneg _) (A227603.hook_pos n).le)]
  apply (div_le_iff₀ (A227603.hook_pos n)).2
  rw [mul_comm (A227603.majorant m) (A227603.hook n)]
  exact A227603.deficit_bound n m
