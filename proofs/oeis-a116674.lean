import OMAStatements.S_oeis_a116674
import Mathlib

/-!
# A116674: Sylvester's refinement of Euler's partition theorem

The number of partitions of `n` into odd parts with exactly `k` distinct parts equals the number of
partitions of `n` into distinct parts forming exactly `k` maximal runs of consecutive integers.
This is a theorem of Sylvester (1882); see M. B. Nathanson, arXiv:1601.07058, and
G. E. Andrews, S. Chern, Z. Li, arXiv:2105.01758, Theorem 1.1.

Proof. Sylvester's fish-hook bijection is organised recursively. Write an odd partition as
`(2r-1) + (q + 2) + 1 + ... + 1` with `e` ones, where `q` is again an odd partition whose parts are
at most `2r-3`. Its two largest hooks are `H = r + |q| + e` and `H' = r + |q| - 1`. On the distinct
side, a partition is `H + H' + q` with every part of `q` below `H'`. Both sides therefore satisfy the
same recursion for the number of partitions with a given statistic (distinct parts, respectively
runs) and a given top value (the hook `H`, respectively the largest part). A strong induction on `n`
gives equality of all these fibre counts, hence the theorem.
-/

namespace OMA.A116674Proof

open Finset OMA.S_oeis_a116674

/-- multisets of odd numbers with sum `n` -/
def OM (n : ℕ) : Finset (Multiset ℕ) :=
  ((univ : Finset (Nat.Partition n)).filter (fun p => ∀ i ∈ p.parts, Odd i)).image (·.parts)

/-- multisets of distinct positive numbers with sum `n` -/
def SM (n : ℕ) : Finset (Multiset ℕ) :=
  ((univ : Finset (Nat.Partition n)).filter (fun p => p.parts.Nodup)).image (·.parts)

lemma mem_OM {n : ℕ} {m : Multiset ℕ} : m ∈ OM n ↔ (∀ i ∈ m, Odd i) ∧ m.sum = n := by
  unfold OM
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hp, p.parts_sum⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨m, fun hi => ?_, h2⟩, h1, rfl⟩
    exact (h1 _ hi).pos

lemma mem_SM {n : ℕ} {m : Multiset ℕ} :
    m ∈ SM n ↔ (∀ i ∈ m, 0 < i) ∧ m.Nodup ∧ m.sum = n := by
  unfold SM
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨fun i hi => p.parts_pos hi, hp, p.parts_sum⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨m, fun hi => h1 _ hi, h3⟩, h2, rfl⟩

def oTop (m : Multiset ℕ) : ℕ := (m.sup + 1) / 2 + Multiset.card m - 1
def oStat (m : Multiset ℕ) : ℕ := m.toFinset.card
def sTop (m : Multiset ℕ) : ℕ := m.sup
def sStat (m : Multiset ℕ) : ℕ := (m.toFinset.filter (fun x => x + 1 ∉ m)).card

lemma T_eq (n k : ℕ) : T n k = ((OM n).filter (fun m => oStat m = k)).card := by
  unfold T OM oStat
  rw [filter_image, card_image_of_injOn]
  · congr 1
    ext p
    simp [Function.comp]
  · intro a _ b _ h
    exact Nat.Partition.ext h

lemma R_eq (n k : ℕ) : R n k = ((SM n).filter (fun m => sStat m = k)).card := by
  unfold R SM sStat
  rw [filter_image, card_image_of_injOn]
  · congr 1
    ext p
    simp [Function.comp]
  · intro a _ b _ h
    exact Nat.Partition.ext h

lemma card_le_sum_of_pos {m : Multiset ℕ} (h : ∀ i ∈ m, 0 < i) :
    Multiset.card m ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    have := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    omega

lemma sup_le_sum (m : Multiset ℕ) : m.sup ≤ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sup_cons, Multiset.sum_cons]
    exact max_le (by omega) (by omega)

lemma sup_add_card_le_sum {m : Multiset ℕ} (h : ∀ i ∈ m, 0 < i) :
    m.sup + Multiset.card m ≤ m.sum + 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.sup_cons, Multiset.card_cons, Multiset.sum_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    have h1 := ih (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    have h2 := card_le_sum_of_pos (fun i hi => h i (Multiset.mem_cons_of_mem hi))
    have h3 := sup_le_sum s
    rcases le_total a s.sup with hh | hh
    · rw [max_eq_right hh]; omega
    · rw [max_eq_left hh]; omega

lemma OM_bounds {n : ℕ} {m : Multiset ℕ} (hm : m ∈ OM n) : oTop m ≤ n ∧ oStat m ≤ n := by
  rw [mem_OM] at hm
  have hpos : ∀ i ∈ m, 0 < i := fun i hi => (hm.1 i hi).pos
  have h1 := sup_add_card_le_sum hpos
  have h2 := card_le_sum_of_pos hpos
  have h3 : m.toFinset.card ≤ Multiset.card m := Multiset.toFinset_card_le m
  unfold oTop oStat
  constructor
  · have : (m.sup + 1) / 2 ≤ m.sup := by omega
    omega
  · omega

lemma SM_bounds {n : ℕ} {m : Multiset ℕ} (hm : m ∈ SM n) : sTop m ≤ n ∧ sStat m ≤ n := by
  rw [mem_SM] at hm
  have h2 := card_le_sum_of_pos hm.1
  have h3 : m.toFinset.card ≤ Multiset.card m := Multiset.toFinset_card_le m
  have h4 : (m.toFinset.filter (fun x => x + 1 ∉ m)).card ≤ m.toFinset.card := card_filter_le _ _
  have h5 := sup_le_sum m
  unfold sTop sStat
  omega

/-- Counting by a predicate on `(top, stat)` reduces to the fibre counts. -/
lemma count_pred (F : Finset (Multiset ℕ)) (top stat : Multiset ℕ → ℕ) (N : ℕ)
    (hb : ∀ m ∈ F, top m ≤ N ∧ stat m ≤ N) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (F.filter fun m => P (top m) (stat m)).card =
      ∑ t ∈ range (N + 1), ∑ s ∈ range (N + 1),
        if P t s then (F.filter fun m => stat m = s ∧ top m = t).card else 0 := by
  rw [card_eq_sum_card_fiberwise (f := fun m => (top m, stat m))
    (t := (range (N + 1)) ×ˢ (range (N + 1)))]
  · rw [sum_product]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro s _
    split_ifs with hP
    · congr 1
      ext m
      simp only [mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, _⟩, h2, h3⟩
        exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h3, h2⟩
        exact ⟨⟨h1, by rw [h2, h3]; exact hP⟩, h2, h3⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro m hm heq
      simp only [mem_filter] at hm
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h2, h3⟩ := heq
      exact hP (h2 ▸ h3 ▸ hm.2)
  · intro m hm
    simp only [coe_filter] at hm
    have := hb m hm.1
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega

lemma msup_mem {m : Multiset ℕ} (h : m ≠ 0) : m.sup ∈ m := by
  induction m using Multiset.induction_on with
  | empty => exact absurd rfl h
  | cons a s ih =>
    rw [Multiset.sup_cons]
    by_cases hs : s = 0
    · subst hs; simp
    · rcases le_total a s.sup with hh | hh
      · rw [max_eq_right hh]; exact Multiset.mem_cons_of_mem (ih hs)
      · rw [max_eq_left hh]; exact Multiset.mem_cons_self a s

lemma ne0_of_mem {m : Multiset ℕ} {a : ℕ} (h : a ∈ m) : m ≠ 0 := by
  rintro rfl; simp at h

lemma sum_eq_zero_iff_of_pos {m : Multiset ℕ} (h : ∀ i ∈ m, 0 < i) : m.sum = 0 ↔ m = 0 := by
  constructor
  · intro hs
    by_contra hm
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hm
    have := Multiset.le_sum_of_mem ha
    have := h a ha
    omega
  · rintro rfl; simp

/-! ### The strict side -/

lemma sStat_eq_sum (m : Multiset ℕ) :
    sStat m = ∑ x ∈ m.toFinset, if x + 1 ∉ m then 1 else 0 := by
  unfold sStat
  rw [card_filter]

/-- Normal form: `t ::ₘ h ::ₘ q` with `h < t` and `q < h`. -/
lemma sbuild_sup {t h : ℕ} {q : Multiset ℕ} (hht : h < t) (hq : ∀ x ∈ q, x < h) :
    (t ::ₘ h ::ₘ q).sup = t ∧ (h ::ₘ q).sup = h := by
  have hqs : q.sup ≤ h := Multiset.sup_le.mpr (fun b hb => (hq b hb).le)
  simp only [Multiset.sup_cons]
  constructor
  · rw [max_eq_left hqs]; exact max_eq_left hht.le
  · exact max_eq_left hqs

lemma sbuild_stat {t h : ℕ} {q : Multiset ℕ} (hht : h < t) (hq : ∀ x ∈ q, x < h) :
    sStat (t ::ₘ h ::ₘ q) + (if q ≠ 0 ∧ sTop q + 1 = h then 1 else 0) =
      sStat q + 1 + (if t = h + 1 then 0 else 1) := by
  classical
  have hhq : h ∉ q := fun hm => lt_irrefl _ (hq h hm)
  have htq : t ∉ q := fun hm => lt_asymm (hq t hm) hht
  have hth : t ∉ insert h q.toFinset := by
    simp only [Finset.mem_insert, Multiset.mem_toFinset]
    rintro (h1 | h1)
    · omega
    · exact htq h1
  rw [sStat_eq_sum, sStat_eq_sum, Multiset.toFinset_cons, Multiset.toFinset_cons,
    sum_insert hth, sum_insert (by simpa using hhq)]
  -- the top element always starts a run
  have e1 : (if t + 1 ∉ t ::ₘ h ::ₘ q then 1 else 0) = 1 := by
    rw [if_pos]
    simp only [Multiset.mem_cons, not_or]
    refine ⟨by omega, by omega, fun hm => ?_⟩
    have := hq _ hm
    omega
  have e2 : (if h + 1 ∉ t ::ₘ h ::ₘ q then 1 else 0) = (if t = h + 1 then 0 else 1) := by
    by_cases hth1 : t = h + 1
    · rw [if_pos hth1, if_neg]; simp [hth1]
    · rw [if_neg hth1, if_pos]
      simp only [Multiset.mem_cons, not_or]
      refine ⟨fun e => hth1 e.symm, by omega, fun hm => ?_⟩
      have := hq _ hm
      omega
  -- pointwise identity on the elements of `q`
  have e3 : ∀ x ∈ q.toFinset,
      (if x + 1 ∉ t ::ₘ h ::ₘ q then 1 else 0) + (if x + 1 = h then 1 else 0) =
        (if x + 1 ∉ q then 1 else 0) := by
    intro x hx
    rw [Multiset.mem_toFinset] at hx
    have hxh := hq x hx
    by_cases hx1 : x + 1 = h
    · rw [if_pos hx1, if_neg, if_pos]
      · rw [hx1]; exact hhq
      · rw [hx1]; simp
    · rw [if_neg hx1]
      simp only [Multiset.mem_cons, not_or, add_zero]
      have : x + 1 ≠ t := by omega
      by_cases hx2 : x + 1 ∈ q
      · rw [if_neg (by tauto), if_neg (by tauto)]
      · rw [if_pos ⟨this, hx1, hx2⟩, if_pos hx2]
  have e4 : (∑ x ∈ q.toFinset, if x + 1 = h then 1 else 0) =
      (if q ≠ 0 ∧ sTop q + 1 = h then 1 else 0) := by
    have key : (q ≠ 0 ∧ sTop q + 1 = h) ↔ h - 1 ∈ q.toFinset ∧ 1 ≤ h := by
      unfold sTop
      constructor
      · rintro ⟨hq0, hs⟩
        have := msup_mem hq0
        rw [Multiset.mem_toFinset]
        refine ⟨?_, by omega⟩
        have : h - 1 = q.sup := by omega
        rw [this]; assumption
      · rintro ⟨hm, h1⟩
        rw [Multiset.mem_toFinset] at hm
        refine ⟨ne0_of_mem hm, ?_⟩
        have hle := Multiset.le_sup hm
        have hlt : q.sup < h := by
          rcases Nat.eq_zero_or_pos q.sup with h0 | h0
          · omega
          · have := msup_mem (ne0_of_mem hm)
            exact hq _ this
        omega
    have : (∑ x ∈ q.toFinset, if x + 1 = h then 1 else 0) =
        ∑ x ∈ q.toFinset, if x = h - 1 ∧ 1 ≤ h then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      congr 1
      apply propext
      omega
    rw [this]
    by_cases h1 : 1 ≤ h
    · simp only [h1, and_true]
      rw [sum_ite_eq' q.toFinset (h - 1) (fun _ => 1)]
      by_cases hm : h - 1 ∈ q.toFinset
      · rw [if_pos hm, if_pos (key.mpr ⟨hm, h1⟩)]
      · rw [if_neg hm, if_neg (fun hk => hm (key.mp hk).1)]
    · simp only [h1, and_false, if_false, sum_const_zero]
      rw [if_neg (fun hk => h1 (key.mp hk).2)]
  rw [← e4, e1, e2]
  have := sum_congr rfl e3
  rw [sum_add_distrib] at this
  omega

/-! ### Indexed target sets -/

def U (n t : ℕ) (X : ℕ → Finset (Multiset ℕ)) (P : ℕ → Multiset ℕ → Prop)
    [∀ h, DecidablePred (P h)] : Finset (ℕ × Multiset ℕ) :=
  ((Ico 1 t).filter (fun h => t + h ≤ n)).biUnion
    (fun h => ((X (n - t - h)).filter (P h)).image (fun q => (h, q)))

lemma mem_U {n t : ℕ} {X : ℕ → Finset (Multiset ℕ)} {P : ℕ → Multiset ℕ → Prop}
    [∀ h, DecidablePred (P h)] {h : ℕ} {q : Multiset ℕ} :
    (h, q) ∈ U n t X P ↔ (1 ≤ h ∧ h < t ∧ t + h ≤ n) ∧ q ∈ X (n - t - h) ∧ P h q := by
  unfold U
  simp only [mem_biUnion, mem_filter, mem_Ico, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨h', ⟨⟨h1, h2⟩, h3⟩, q', ⟨hq1, hq2⟩, rfl, rfl⟩
    exact ⟨⟨h1, h2, h3⟩, hq1, hq2⟩
  · rintro ⟨⟨h1, h2, h3⟩, hq1, hq2⟩
    exact ⟨h, ⟨⟨h1, h2⟩, h3⟩, q, ⟨hq1, hq2⟩, rfl, rfl⟩

lemma card_U (n t : ℕ) (X : ℕ → Finset (Multiset ℕ)) (P : ℕ → Multiset ℕ → Prop)
    [∀ h, DecidablePred (P h)] :
    (U n t X P).card = ∑ h ∈ (Ico 1 t).filter (fun h => t + h ≤ n),
      ((X (n - t - h)).filter (P h)).card := by
  unfold U
  rw [card_biUnion]
  · apply sum_congr rfl
    intro h _
    apply card_image_of_injective
    intro x y hxy
    simpa using hxy
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [disjoint_left]
    intro p hpa hpb
    simp only [mem_image] at hpa hpb
    obtain ⟨_, _, rfl⟩ := hpa
    obtain ⟨_, _, he⟩ := hpb
    simp only [Prod.mk.injEq] at he
    exact hab he.1.symm

/-! ### Strict side decomposition -/

lemma snf {m : Multiset ℕ} (hnd : m.Nodup) (hc : 2 ≤ Multiset.card m) :
    m = m.sup ::ₘ (m.erase m.sup).sup ::ₘ ((m.erase m.sup).erase (m.erase m.sup).sup) ∧
    (m.erase m.sup).sup < m.sup ∧
    ∀ x ∈ (m.erase m.sup).erase (m.erase m.sup).sup, x < (m.erase m.sup).sup := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hc
  have hH := msup_mem hm0
  have e1 := Multiset.cons_erase hH
  have hc1 : Multiset.card (m.erase m.sup) = Multiset.card m - 1 := Multiset.card_erase_of_mem hH
  have hm10 : m.erase m.sup ≠ 0 := by
    intro h0; rw [h0] at hc1; simp at hc1; omega
  have hH' := msup_mem hm10
  have e2 := Multiset.cons_erase hH'
  have hnd1 : (m.erase m.sup).Nodup := hnd.erase _
  refine ⟨?_, ?_, ?_⟩
  · rw [e2, e1]
  · have hle : (m.erase m.sup).sup ≤ m.sup :=
      Multiset.le_sup (Multiset.mem_of_mem_erase hH')
    have hne : (m.erase m.sup).sup ≠ m.sup := by
      intro he
      have := hnd.notMem_erase (a := m.sup)
      rw [he] at hH'
      exact this hH'
    omega
  · intro x hx
    have hx1 : x ∈ m.erase m.sup := Multiset.mem_of_mem_erase hx
    have hle := Multiset.le_sup hx1
    have hne : x ≠ (m.erase m.sup).sup := by
      rintro rfl
      exact hnd1.notMem_erase hx
    omega

lemma lt_of_sup_lt {q : Multiset ℕ} {h : ℕ} (hs : q.sup < h) : ∀ x ∈ q, x < h :=
  fun x hx => lt_of_le_of_lt (Multiset.le_sup hx) hs

lemma sup_lt_of_lt {q : Multiset ℕ} {h : ℕ} (h1 : 1 ≤ h) (hq : ∀ x ∈ q, x < h) : q.sup < h := by
  by_cases hq0 : q = 0
  · subst hq0; simp; omega
  · exact hq _ (msup_mem hq0)

lemma NS_step (n s t : ℕ) (hn : 1 ≤ n) :
    ((SM n).filter (fun m => sStat m = s ∧ sTop m = t)).card =
      (if s = 1 ∧ t = n then 1 else 0) +
      ∑ h ∈ (Ico 1 t).filter (fun h => t + h ≤ n),
        ((SM (n - t - h)).filter (fun q => sTop q < h ∧
          sStat q + 1 + (if t = h + 1 then 0 else 1) =
            s + (if n - t - h ≠ 0 ∧ sTop q + 1 = h then 1 else 0))).card := by
  rw [← card_U n t SM (fun h q => sTop q < h ∧
          sStat q + 1 + (if t = h + 1 then 0 else 1) =
            s + (if n - t - h ≠ 0 ∧ sTop q + 1 = h then 1 else 0))]
  rw [← card_filter_add_card_filter_not (fun m => Multiset.card m ≤ 1)]
  congr 1
  · -- the one-part partition
    have hsing : ({n} : Multiset ℕ) ∈ SM n := by
      rw [mem_SM]; simp; omega
    have hst : sStat ({n} : Multiset ℕ) = 1 := by
      unfold sStat
      simp only [Multiset.toFinset_singleton, Multiset.mem_singleton]
      rw [filter_singleton, if_pos (by omega)]
      rfl
    have htop : sTop ({n} : Multiset ℕ) = n := by unfold sTop; simp
    have key : ∀ m ∈ SM n, Multiset.card m ≤ 1 → m = {n} := by
      intro m hm hc
      rw [mem_SM] at hm
      rcases Nat.lt_or_ge (Multiset.card m) 1 with h0 | h1
      · have : m = 0 := Multiset.card_eq_zero.mp (by omega)
        rw [this] at hm; simp at hm; omega
      · have h1' : Multiset.card m = 1 := le_antisymm hc h1
        obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h1'
        simp at hm; rw [hm.2]
    split_ifs with hc
    · rw [card_eq_one]
      refine ⟨{n}, ?_⟩
      ext m
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨hm, _⟩, hc1⟩
        exact key m hm hc1
      · rintro rfl
        exact ⟨⟨hsing, by rw [hst, hc.1], by rw [htop, hc.2]⟩, by simp⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro m hm hc1
      simp only [mem_filter] at hm
      have := key m hm.1 hc1
      subst this
      exact hc ⟨by rw [← hm.2.1, hst], by rw [← hm.2.2, htop]⟩
  · apply card_nbij'
      (fun m => ((m.erase m.sup).sup, (m.erase m.sup).erase (m.erase m.sup).sup))
      (fun p => t ::ₘ p.1 ::ₘ p.2)
    · intro m hm
      rw [Finset.mem_coe, mem_filter, mem_filter] at hm
      rw [Finset.mem_coe]
      obtain ⟨⟨hm, hs, ht⟩, hc⟩ := hm
      have hm' := mem_SM.mp hm
      obtain ⟨e, hlt, hq⟩ := snf hm'.2.1 (by omega)
      unfold sTop at ht
      dsimp only
      generalize hH : (m.erase m.sup).sup = H' at e hlt hq ⊢
      generalize hQ : (m.erase m.sup).erase H' = q at e hq ⊢
      rw [ht] at e hlt
      have hpos := hm'.1
      rw [e] at hpos
      have hH'pos : 0 < H' := hpos H' (by simp)
      have hqpos : ∀ i ∈ q, 0 < i := fun i hi => hpos i (by simp [hi])
      have hsum := hm'.2.2
      rw [e] at hsum
      simp only [Multiset.sum_cons] at hsum
      have hnd := hm'.2.1
      rw [e] at hnd
      have hndq : q.Nodup := (Multiset.nodup_cons.mp (Multiset.nodup_cons.mp hnd).2).2
      rw [mem_U]
      refine ⟨⟨hH'pos, hlt, by omega⟩, mem_SM.mpr ⟨hqpos, hndq, by omega⟩, ?_, ?_⟩
      · exact sup_lt_of_lt hH'pos hq
      · have hb := sbuild_stat hlt hq
        rw [← e, hs] at hb
        have hq0 : (n - t - H' ≠ 0) ↔ q ≠ 0 := by
          rw [ne_eq, ne_eq, ← sum_eq_zero_iff_of_pos hqpos]; omega
        simp only [hq0]
        omega
    · rintro ⟨h, q⟩ hp
      rw [Finset.mem_coe] at hp
      rw [mem_U] at hp
      obtain ⟨⟨h1, h2, h3⟩, hq, hP1, hP2⟩ := hp
      have hq' := mem_SM.mp hq
      have hqlt := lt_of_sup_lt hP1
      obtain ⟨hsup1, _⟩ := sbuild_sup h2 hqlt
      rw [Finset.mem_coe, mem_filter, mem_filter]
      dsimp only
      refine ⟨⟨mem_SM.mpr ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · intro i hi
        simp only [Multiset.mem_cons] at hi
        rcases hi with rfl | rfl | hi
        · omega
        · omega
        · exact hq'.1 i hi
      · rw [Multiset.nodup_cons, Multiset.nodup_cons]
        refine ⟨?_, fun hm => lt_irrefl _ (hqlt h hm), hq'.2.1⟩
        simp only [Multiset.mem_cons, not_or]
        exact ⟨by omega, fun hm => lt_asymm (hqlt t hm) h2⟩
      · simp only [Multiset.sum_cons]; omega
      · have hb := sbuild_stat h2 hqlt
        have hq0 : (n - t - h ≠ 0) ↔ q ≠ 0 := by
          rw [ne_eq, ne_eq, ← sum_eq_zero_iff_of_pos hq'.1, hq'.2.2]
        simp only [hq0] at hP2
        omega
      · unfold sTop; exact hsup1
      · simp
    · intro m hm
      rw [Finset.mem_coe, mem_filter, mem_filter] at hm
      obtain ⟨⟨hm, _, ht⟩, hc⟩ := hm
      obtain ⟨e, _, _⟩ := snf (mem_SM.mp hm).2.1 (by omega)
      unfold sTop at ht
      simp only
      rw [← ht]
      exact e.symm
    · rintro ⟨h, q⟩ hp
      rw [Finset.mem_coe] at hp
      rw [mem_U] at hp
      obtain ⟨⟨h1, h2, h3⟩, hq, hP1, hP2⟩ := hp
      have hqlt := lt_of_sup_lt hP1
      obtain ⟨hs1, hs2⟩ := sbuild_sup h2 hqlt
      simp only [hs1, Multiset.erase_cons_head, hs2]

/-! ### Odd side: normal form -/

/-- `(2r-1) ::ₘ (q + 2) + 1^e` -/
def B (r : ℕ) (q : Multiset ℕ) (e : ℕ) : Multiset ℕ :=
  (2 * r - 1) ::ₘ (q.map (· + 2) + Multiset.replicate e 1)

section B
variable {r e : ℕ} {q : Multiset ℕ}

lemma B_odd (hr : 2 ≤ r) (hq : ∀ x ∈ q, Odd x) : ∀ x ∈ B r q e, Odd x := by
  intro x hx
  simp only [B, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_map,
    Multiset.mem_replicate] at hx
  rcases hx with rfl | ⟨y, hy, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨r - 1, by omega⟩
  · obtain ⟨k, hk⟩ := hq y hy; exact ⟨k + 1, by omega⟩
  · exact odd_one

lemma B_sum : (B r q e).sum = 2 * r - 1 + q.sum + 2 * Multiset.card q + e := by
  simp only [B, Multiset.sum_cons, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
  rw [Multiset.sum_map_add]
  simp [Multiset.map_const', Multiset.sum_replicate]
  ring

lemma B_card : Multiset.card (B r q e) = 1 + Multiset.card q + e := by
  simp [B]; ring

lemma B_sup (hr : 2 ≤ r) (hq2 : ∀ x ∈ q, x + 2 ≤ 2 * r - 1) : (B r q e).sup = 2 * r - 1 := by
  apply le_antisymm
  · rw [Multiset.sup_le]
    intro x hx
    simp only [B, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_map,
      Multiset.mem_replicate] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩ | ⟨_, rfl⟩
    · exact le_rfl
    · exact hq2 y hy
    · omega
  · exact Multiset.le_sup (by simp [B])

lemma B_q (hq : ∀ x ∈ q, Odd x) :
    (((B r q e).erase (2 * r - 1)).filter (3 ≤ ·)).map (· - 2) = q := by
  simp only [B, Multiset.erase_cons_head, Multiset.filter_add]
  have h1 : (q.map (· + 2)).filter (3 ≤ ·) = q.map (· + 2) := by
    rw [Multiset.filter_eq_self]
    intro a ha
    simp only [Multiset.mem_map] at ha
    obtain ⟨y, hy, rfl⟩ := ha
    have := (hq y hy).pos
    omega
  have h2 : (Multiset.replicate e 1).filter (3 ≤ ·) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    rw [Multiset.mem_replicate] at ha
    omega
  rw [h1, h2, add_zero, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' q]
  apply Multiset.map_congr rfl
  intro x _
  simp

lemma B_cnt3 (hr : 2 ≤ r) (hq : ∀ x ∈ q, Odd x) :
    Multiset.card ((B r q e).filter (3 ≤ ·)) = 1 + Multiset.card q := by
  have hB : B r q e = (2 * r - 1) ::ₘ (q.map (· + 2) + Multiset.replicate e 1) := rfl
  rw [hB, Multiset.filter_cons_of_pos _ (by omega), Multiset.card_cons, Multiset.filter_add]
  have h1 : (q.map (· + 2)).filter (3 ≤ ·) = q.map (· + 2) := by
    rw [Multiset.filter_eq_self]
    intro a ha
    simp only [Multiset.mem_map] at ha
    obtain ⟨y, hy, rfl⟩ := ha
    have := (hq y hy).pos
    omega
  have h2 : (Multiset.replicate e 1).filter (3 ≤ ·) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro a ha
    rw [Multiset.mem_replicate] at ha
    omega
  rw [h1, h2]
  simp; ring

lemma B_top (hr : 2 ≤ r) (hq2 : ∀ x ∈ q, x + 2 ≤ 2 * r - 1) :
    oTop (B r q e) = r + Multiset.card q + e := by
  unfold oTop
  rw [B_sup hr hq2, B_card]
  have : (2 * r - 1 + 1) / 2 = r := by omega
  omega

lemma B_stat (hr : 2 ≤ r) (hq : ∀ x ∈ q, Odd x) (hq2 : ∀ x ∈ q, x + 2 ≤ 2 * r - 1) :
    oStat (B r q e) = oStat q + (if q ≠ 0 ∧ q.sup + 2 = 2 * r - 1 then 0 else 1) +
      (if e = 0 then 0 else 1) := by
  classical
  unfold oStat
  simp only [B, Multiset.toFinset_cons, Multiset.toFinset_add]
  have hmapcard : (q.map (· + 2)).toFinset.card = q.toFinset.card := by
    have : (q.map (· + 2)).toFinset = q.toFinset.image (· + 2) := by
      ext x; simp
    rw [this, card_image_of_injective _ (add_left_injective 2)]
  have hrep : (Multiset.replicate e 1).toFinset.card = if e = 0 then 0 else 1 := by
    split_ifs with he
    · subst he; simp
    · have : (Multiset.replicate e 1).toFinset = {1} := by
        ext x; simp [Multiset.mem_replicate, he]
      rw [this]; rfl
  have hdisj : (q.map (· + 2)).toFinset ∩ (Multiset.replicate e 1).toFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_inter, Multiset.mem_toFinset, Multiset.mem_toFinset, Multiset.mem_map] at hx
    obtain ⟨⟨y, hy, rfl⟩, h2⟩ := hx
    have := Multiset.eq_of_mem_replicate h2
    have := (hq y hy).pos
    omega
  have hun := card_union_add_card_inter (q.map (· + 2)).toFinset (Multiset.replicate e 1).toFinset
  rw [hdisj, card_empty, add_zero, hmapcard, hrep] at hun
  have hmem : (2 * r - 1 ∈ (q.map (· + 2)).toFinset ∪ (Multiset.replicate e 1).toFinset) ↔
      (q ≠ 0 ∧ q.sup + 2 = 2 * r - 1) := by
    simp only [mem_union, Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_replicate]
    constructor
    · rintro (⟨y, hy, hy2⟩ | ⟨_, h1⟩)
      · refine ⟨ne0_of_mem hy, ?_⟩
        have hle := Multiset.le_sup hy
        have hsup := hq2 _ (msup_mem (ne0_of_mem hy))
        omega
      · omega
    · rintro ⟨hq0, hs⟩
      exact Or.inl ⟨q.sup, msup_mem hq0, hs⟩
  rw [card_insert_eq_ite]
  by_cases hc : q ≠ 0 ∧ q.sup + 2 = 2 * r - 1
  · rw [if_pos (hmem.mpr hc), if_pos hc]
    split_ifs at hun ⊢ <;> omega
  · rw [if_neg (fun h => hc (hmem.mp h)), if_neg hc]
    split_ifs at hun ⊢ <;> omega

end B

/-- Every odd multiset whose largest part is at least `3` is of the form `B r q e`. -/
lemma onf {m : Multiset ℕ} (hodd : ∀ x ∈ m, Odd x) (h3 : 3 ≤ m.sup) :
    ∃ r q e, 2 ≤ r ∧ (∀ x ∈ q, Odd x) ∧ (∀ x ∈ q, x + 2 ≤ 2 * r - 1) ∧ m = B r q e := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at h3
  have ha := msup_mem hm0
  obtain ⟨b, hb⟩ := hodd _ ha
  set a := m.sup with ha_def
  let q := ((m.erase a).filter (3 ≤ ·)).map (· - 2)
  let e := Multiset.card ((m.erase a).filter (fun x => ¬ 3 ≤ x))
  refine ⟨b + 1, q, e, by omega, ?_, ?_, ?_⟩
  · intro x hx
    simp only [q, Multiset.mem_map, Multiset.mem_filter] at hx
    obtain ⟨y, ⟨hy, hy3⟩, rfl⟩ := hx
    obtain ⟨k, hk⟩ := hodd y (Multiset.mem_of_mem_erase hy)
    exact ⟨k - 1, by omega⟩
  · intro x hx
    simp only [q, Multiset.mem_map, Multiset.mem_filter] at hx
    obtain ⟨y, ⟨hy, hy3⟩, rfl⟩ := hx
    have := Multiset.le_sup (Multiset.mem_of_mem_erase hy)
    omega
  · have e1 : m = a ::ₘ m.erase a := (Multiset.cons_erase ha).symm
    have e2 := Multiset.filter_add_not (fun x => 3 ≤ x) (m.erase a)
    have e3 : q.map (· + 2) = (m.erase a).filter (3 ≤ ·) := by
      simp only [q, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' ((m.erase a).filter (3 ≤ ·))]
      apply Multiset.map_congr rfl
      intro x hx
      rw [Multiset.mem_filter] at hx
      simp only [Function.comp]
      omega
    have e4 : (m.erase a).filter (fun x => ¬ 3 ≤ x) = Multiset.replicate e 1 := by
      apply Multiset.eq_replicate_card.mpr
      intro x hx
      rw [Multiset.mem_filter] at hx
      obtain ⟨k, hk⟩ := hodd x (Multiset.mem_of_mem_erase hx.1)
      omega
    unfold B
    have : 2 * (b + 1) - 1 = a := by omega
    rw [this, e3, ← e4, e2]
    exact e1

lemma oTop_ne_zero_facts {q : Multiset ℕ} (hq : ∀ x ∈ q, Odd x) (hq0 : q ≠ 0) :
    ∃ b, q.sup = 2 * b + 1 ∧ oTop q = b + Multiset.card q ∧ 1 ≤ Multiset.card q := by
  obtain ⟨b, hb⟩ := hq _ (msup_mem hq0)
  have hc : 1 ≤ Multiset.card q := Multiset.card_pos.mpr hq0
  refine ⟨b, hb, ?_, hc⟩
  unfold oTop
  rw [hb]
  omega

lemma top_lt {r : ℕ} {q : Multiset ℕ} (hr : 2 ≤ r) (hq : ∀ x ∈ q, Odd x)
    (hq2 : ∀ x ∈ q, x + 2 ≤ 2 * r - 1) : oTop q < r + Multiset.card q - 1 := by
  by_cases hq0 : q = 0
  · subst hq0; simp [oTop]; omega
  · obtain ⟨b, hb, ht, hc⟩ := oTop_ne_zero_facts hq hq0
    have := hq2 _ (msup_mem hq0)
    omega

lemma top_iff {r : ℕ} {q : Multiset ℕ} (hq : ∀ x ∈ q, Odd x) (hq0 : q ≠ 0) :
    oTop q + 1 = r + Multiset.card q - 1 ↔ q.sup + 2 = 2 * r - 1 := by
  obtain ⟨b, hb, ht, hc⟩ := oTop_ne_zero_facts hq hq0
  omega

lemma from_top {q : Multiset ℕ} {h : ℕ} (hq : ∀ x ∈ q, Odd x) (h1 : 1 ≤ h) (ht : oTop q < h) :
    2 ≤ h + 1 - Multiset.card q ∧ ∀ x ∈ q, x + 2 ≤ 2 * (h + 1 - Multiset.card q) - 1 := by
  by_cases hq0 : q = 0
  · subst hq0; simp; omega
  · obtain ⟨b, hb, ht', hc⟩ := oTop_ne_zero_facts hq hq0
    refine ⟨by omega, fun x hx => ?_⟩
    have := Multiset.le_sup hx
    omega

lemma i_B {r e : ℕ} {q : Multiset ℕ} (hr : 2 ≤ r) (hq : ∀ x ∈ q, Odd x)
    (hq2 : ∀ x ∈ q, x + 2 ≤ 2 * r - 1) :
    (((B r q e).sup + 1) / 2 + Multiset.card ((B r q e).filter (3 ≤ ·)) - 2,
      (((B r q e).erase (B r q e).sup).filter (3 ≤ ·)).map (· - 2)) =
      (r + Multiset.card q - 1, q) := by
  rw [B_sup hr hq2, B_cnt3 hr hq, B_q hq]
  congr 1
  omega

lemma NO_step (n s t : ℕ) (hn : 1 ≤ n) :
    ((OM n).filter (fun m => oStat m = s ∧ oTop m = t)).card =
      (if s = 1 ∧ t = n then 1 else 0) +
      ∑ h ∈ (Ico 1 t).filter (fun h => t + h ≤ n),
        ((OM (n - t - h)).filter (fun q => oTop q < h ∧
          oStat q + 1 + (if t = h + 1 then 0 else 1) =
            s + (if n - t - h ≠ 0 ∧ oTop q + 1 = h then 1 else 0))).card := by
  rw [← card_U n t OM (fun h q => oTop q < h ∧
          oStat q + 1 + (if t = h + 1 then 0 else 1) =
            s + (if n - t - h ≠ 0 ∧ oTop q + 1 = h then 1 else 0))]
  rw [← card_filter_add_card_filter_not (fun m => m.sup ≤ 1)]
  congr 1
  · -- the partition `1 + 1 + ... + 1`
    have hsup1 : (Multiset.replicate n 1).sup = 1 := by
      apply le_antisymm
      · rw [Multiset.sup_le]; intro b hb; rw [Multiset.eq_of_mem_replicate hb]
      · exact Multiset.le_sup (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
    have hrep : Multiset.replicate n 1 ∈ OM n := by
      rw [mem_OM]
      refine ⟨fun x hx => ?_, by simp⟩
      rw [Multiset.eq_of_mem_replicate hx]; exact odd_one
    have hst : oStat (Multiset.replicate n 1) = 1 := by
      unfold oStat
      have : (Multiset.replicate n 1).toFinset = {1} := by
        ext x
        simp only [Multiset.mem_toFinset, Multiset.mem_replicate, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h; exact ⟨by omega, h⟩
      rw [this]; rfl
    have htop : oTop (Multiset.replicate n 1) = n := by
      unfold oTop; rw [hsup1]; simp
    have key : ∀ m ∈ OM n, m.sup ≤ 1 → m = Multiset.replicate n 1 := by
      intro m hm hs
      rw [mem_OM] at hm
      have h1 : ∀ b ∈ m, b = 1 := by
        intro b hb
        have := le_trans (Multiset.le_sup hb) hs
        have := (hm.1 b hb).pos
        omega
      have e1 := Multiset.eq_replicate_card.mpr h1
      have hs2 := hm.2
      rw [e1] at hs2
      simp at hs2
      rw [e1, hs2]
    split_ifs with hc
    · rw [card_eq_one]
      refine ⟨Multiset.replicate n 1, ?_⟩
      ext m
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨hm, _⟩, hc1⟩
        exact key m hm hc1
      · rintro rfl
        exact ⟨⟨hrep, by rw [hst, hc.1], by rw [htop, hc.2]⟩, by rw [hsup1]⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro m hm hc1
      simp only [mem_filter] at hm
      have := key m hm.1 hc1
      subst this
      exact hc ⟨by rw [← hm.2.1, hst], by rw [← hm.2.2, htop]⟩
  · apply card_nbij'
      (fun m => ((m.sup + 1) / 2 + Multiset.card (m.filter (3 ≤ ·)) - 2,
        ((m.erase m.sup).filter (3 ≤ ·)).map (· - 2)))
      (fun p => B (p.1 + 1 - Multiset.card p.2) p.2
        (t - (p.1 + 1 - Multiset.card p.2) - Multiset.card p.2))
    · intro m hm
      rw [Finset.mem_coe, mem_filter, mem_filter] at hm
      rw [Finset.mem_coe]
      obtain ⟨⟨hm, hs, ht⟩, hc⟩ := hm
      have hm' := mem_OM.mp hm
      have hm0 : m ≠ 0 := by rintro rfl; simp at hc
      have h3 : 3 ≤ m.sup := by
        obtain ⟨k, hk⟩ := hm'.1 _ (msup_mem hm0)
        omega
      obtain ⟨r, q, e, hr, hq, hq2, rfl⟩ := onf hm'.1 h3
      dsimp only
      rw [i_B hr hq hq2, mem_U]
      have hT := B_top (e := e) hr hq2
      have hS := B_stat (e := e) hr hq hq2
      have hsum := hm'.2
      rw [B_sum] at hsum
      rw [hT] at ht
      rw [hs] at hS
      have hqpos : ∀ i ∈ q, 0 < i := fun i hi => (hq i hi).pos
      refine ⟨⟨by omega, by omega, by omega⟩, mem_OM.mpr ⟨hq, by omega⟩,
        by have := top_lt hr hq hq2; omega, ?_⟩
      have c2 : (t = r + Multiset.card q - 1 + 1) ↔ e = 0 := by omega
      by_cases hq0 : q = 0
      · have c1 : ¬ (n - t - (r + Multiset.card q - 1) ≠ 0 ∧
            oTop q + 1 = r + Multiset.card q - 1) := by
          rintro ⟨h1, _⟩
          apply h1
          rw [hq0] at hsum
          simp at hsum
          omega
        have c3 : ¬ (q ≠ 0 ∧ q.sup + 2 = 2 * r - 1) := fun h => h.1 hq0
        rw [if_neg c1]
        rw [if_neg c3] at hS
        by_cases he : e = 0
        · rw [if_pos (c2.mpr he)]; rw [if_pos he] at hS; omega
        · rw [if_neg (fun h => he (c2.mp h))]; rw [if_neg he] at hS; omega
      · have c1 : (n - t - (r + Multiset.card q - 1) ≠ 0 ∧
            oTop q + 1 = r + Multiset.card q - 1) ↔ (q ≠ 0 ∧ q.sup + 2 = 2 * r - 1) := by
          rw [top_iff hq hq0]
          have : n - t - (r + Multiset.card q - 1) ≠ 0 := by
            rw [ne_eq, show n - t - (r + Multiset.card q - 1) = q.sum by omega,
              sum_eq_zero_iff_of_pos hqpos]
            exact hq0
          simp [this, hq0]
        by_cases hc1 : q ≠ 0 ∧ q.sup + 2 = 2 * r - 1
        · rw [if_pos (c1.mpr hc1)]
          rw [if_pos hc1] at hS
          by_cases he : e = 0
          · rw [if_pos (c2.mpr he)]; rw [if_pos he] at hS; omega
          · rw [if_neg (fun h => he (c2.mp h))]; rw [if_neg he] at hS; omega
        · rw [if_neg (fun h => hc1 (c1.mp h))]
          rw [if_neg hc1] at hS
          by_cases he : e = 0
          · rw [if_pos (c2.mpr he)]; rw [if_pos he] at hS; omega
          · rw [if_neg (fun h => he (c2.mp h))]; rw [if_neg he] at hS; omega
    · rintro ⟨h, q⟩ hp
      rw [Finset.mem_coe] at hp
      rw [mem_U] at hp
      obtain ⟨⟨h1, h2, h3⟩, hq, hP1, hP2⟩ := hp
      have hq' := mem_OM.mp hq
      obtain ⟨hr, hq2⟩ := from_top hq'.1 h1 hP1
      rw [Finset.mem_coe, mem_filter, mem_filter]
      dsimp only
      set r := h + 1 - Multiset.card q with hr_def
      set e := t - r - Multiset.card q with he_def
      have hT := B_top (e := e) hr hq2
      have hS := B_stat (e := e) hr hq'.1 hq2
      have hqpos : ∀ i ∈ q, 0 < i := fun i hi => (hq'.1 i hi).pos
      refine ⟨⟨mem_OM.mpr ⟨B_odd hr hq'.1, ?_⟩, ?_, by rw [hT]; omega⟩, ?_⟩
      · rw [B_sum]; omega
      · rw [hS]
        have c2 : (t = h + 1) ↔ e = 0 := by omega
        have hh : h = r + Multiset.card q - 1 := by omega
        by_cases hq0 : q = 0
        · have c1 : ¬ (n - t - h ≠ 0 ∧ oTop q + 1 = h) := by
            rintro ⟨hne, _⟩
            apply hne
            have := hq'.2
            rw [hq0] at this
            simp at this
            omega
          have c3 : ¬ (q ≠ 0 ∧ q.sup + 2 = 2 * r - 1) := fun h => h.1 hq0
          rw [if_neg c1] at hP2
          rw [if_neg c3]
          by_cases he : e = 0
          · rw [if_pos (c2.mpr he)] at hP2; rw [if_pos he]; omega
          · rw [if_neg (fun h => he (c2.mp h))] at hP2; rw [if_neg he]; omega
        · have c1 : (n - t - h ≠ 0 ∧ oTop q + 1 = h) ↔ (q ≠ 0 ∧ q.sup + 2 = 2 * r - 1) := by
            rw [hh, top_iff hq'.1 hq0, ← hh]
            have : n - t - h ≠ 0 := by
              rw [ne_eq, ← hq'.2, sum_eq_zero_iff_of_pos hqpos]
              exact hq0
            simp [this, hq0]
          by_cases hc1 : q ≠ 0 ∧ q.sup + 2 = 2 * r - 1
          · rw [if_pos (c1.mpr hc1)] at hP2
            rw [if_pos hc1]
            by_cases he : e = 0
            · rw [if_pos (c2.mpr he)] at hP2; rw [if_pos he]; omega
            · rw [if_neg (fun h => he (c2.mp h))] at hP2; rw [if_neg he]; omega
          · rw [if_neg (fun h => hc1 (c1.mp h))] at hP2
            rw [if_neg hc1]
            by_cases he : e = 0
            · rw [if_pos (c2.mpr he)] at hP2; rw [if_pos he]; omega
            · rw [if_neg (fun h => he (c2.mp h))] at hP2; rw [if_neg he]; omega
      · rw [B_sup hr hq2]; omega
    · intro m hm
      rw [Finset.mem_coe, mem_filter, mem_filter] at hm
      obtain ⟨⟨hm, _, ht⟩, hc⟩ := hm
      have hm' := mem_OM.mp hm
      have hm0 : m ≠ 0 := by rintro rfl; simp at hc
      have h3 : 3 ≤ m.sup := by
        obtain ⟨k, hk⟩ := hm'.1 _ (msup_mem hm0)
        omega
      obtain ⟨r, q, e, hr, hq, hq2, rfl⟩ := onf hm'.1 h3
      dsimp only
      rw [B_sup hr hq2, B_cnt3 hr hq, B_q hq]
      rw [B_top hr hq2] at ht
      congr 1 <;> omega
    · rintro ⟨h, q⟩ hp
      rw [Finset.mem_coe, mem_U] at hp
      obtain ⟨⟨h1, h2, h3⟩, hq, hP1, hP2⟩ := hp
      have hq' := mem_OM.mp hq
      obtain ⟨hr, hq2⟩ := from_top hq'.1 h1 hP1
      dsimp only
      rw [i_B hr hq'.1 hq2]
      congr 1
      omega

/-! ### Assembly -/

lemma OM_zero : OM 0 = {0} := by
  ext m
  rw [mem_OM, mem_singleton]
  constructor
  · intro h; exact (sum_eq_zero_iff_of_pos (fun i hi => (h.1 i hi).pos)).mp h.2
  · rintro rfl; simp

lemma SM_zero : SM 0 = {0} := by
  ext m
  rw [mem_SM, mem_singleton]
  constructor
  · intro h; exact (sum_eq_zero_iff_of_pos h.1).mp h.2.2
  · rintro rfl; simp

theorem fiber_eq (n : ℕ) : ∀ s t,
    ((OM n).filter (fun m => oStat m = s ∧ oTop m = t)).card =
      ((SM n).filter (fun m => sStat m = s ∧ sTop m = t)).card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s t
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : oStat 0 = 0 ∧ oTop 0 = 0 ∧ sStat 0 = 0 ∧ sTop 0 = 0 := by
      simp [oStat, oTop, sStat, sTop]
    rw [OM_zero, SM_zero, filter_singleton, filter_singleton, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
  · rw [NO_step n s t hn, NS_step n s t hn]
    congr 1
    apply sum_congr rfl
    intro h hh
    rw [mem_filter, mem_Ico] at hh
    have hlt : n - t - h < n := by omega
    let P : ℕ → ℕ → Prop := fun T S => T < h ∧ S + 1 + (if t = h + 1 then 0 else 1) =
      s + (if n - t - h ≠ 0 ∧ T + 1 = h then 1 else 0)
    refine (count_pred (OM (n - t - h)) oTop oStat (n - t - h)
      (fun m hm => OM_bounds hm) P).trans
      ((count_pred (SM (n - t - h)) sTop sStat (n - t - h)
        (fun m hm => SM_bounds hm) P).trans ?_).symm
    apply sum_congr rfl
    intro T _
    apply sum_congr rfl
    intro S _
    rw [ih (n - t - h) hlt S T]

theorem sylvester : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → T n k = R n k := by
  intro n k _ _
  rw [T_eq, R_eq]
  refine (count_pred (OM n) oTop oStat n (fun m hm => OM_bounds hm)
    (fun _ S => S = k)).trans
    ((count_pred (SM n) sTop sStat n (fun m hm => SM_bounds hm)
      (fun _ S => S = k)).trans ?_).symm
  apply sum_congr rfl
  intro T _
  apply sum_congr rfl
  intro S _
  rw [fiber_eq n S T]

end OMA.A116674Proof

open OMA.A116674Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a116674.main := by
  intro n k hn hk
  exact sylvester n k hn hk
