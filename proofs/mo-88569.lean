import OMAStatements.S_mo_88569
import Mathlib

open OMA.S_mo_88569

namespace OMA.P_mo_88569

lemma durfee_full (hf : IsPartition f n) :
    let p := durfeeUpTo f n
    p ≤ n ∧ (∀ i < p, p ≤ f i) ∧ f p ≤ p := by
  have hm : Antitone f := antitone_nat_of_succ_le hf.1
  have key : ∀ m, let p := durfeeUpTo f m
      p ≤ m ∧ (∀ i < p, p ≤ f i) ∧ (p < m → f p ≤ p) := by
    intro m
    induction m with
    | zero => simp [durfeeUpTo]
    | succ m ih =>
      dsimp only at ih ⊢
      rw [durfeeUpTo]
      split
      next h => exact ⟨le_rfl, fun i hi => h.trans (hm (by omega)), by omega⟩
      next h =>
        refine ⟨by omega, ih.2.1, fun _ => ?_⟩
        by_cases he : durfeeUpTo f m = m
        · rw [he]; omega
        · exact ih.2.2 (by omega)
  obtain ⟨hle, hlo, hhi⟩ := key n
  refine ⟨hle, hlo, ?_⟩
  by_cases h : durfeeUpTo f n < n
  · exact hhi h
  · rw [hf.2 _ (by omega)]; omega

lemma durfee_unique {f : Nat → Nat} {p q : Nat} (hp : (∀ i < p, p ≤ f i) ∧ f p ≤ p)
    (hq : (∀ i < q, q ≤ f i) ∧ f q ≤ q) : q = p := by
  have := hp.1 q
  have := hq.1 p
  omega

lemma plus_partition (hf : IsPartition f n) (hpn : p ≤ n)
    (hp : (∀ i < p, p ≤ f i) ∧ f p ≤ p) : IsPartition (lamPlusParts f p) (n + 1) := by
  constructor
  · intro i
    have h₁ := hf.1 i
    have h₂ : f i ≤ f (i - 1) := antitone_nat_of_succ_le hf.1 (by omega)
    have := hp.1 i
    unfold lamPlusParts
    split_ifs <;> (try subst i) <;> simp_all <;> omega
  · intro i hi
    simp [lamPlusParts, show ¬ i < p by omega, show i ≠ p by omega, hf.2 (i - 1) (by omega)]

lemma plus_cell : InDiag (lamPlusParts f p) i j ↔
    (i < p ∧ (j = 0 ∨ InDiag f i (j - 1))) ∨
    (i = p ∧ j ≤ p) ∨ (p < i ∧ InDiag f (i - 1) j) := by
  unfold InDiag lamPlusParts
  split_ifs <;> omega

lemma plus_count (f : Nat → Nat) (p n : Nat) (h : p ≤ n) :
    sumUpTo (lamPlusParts f p) (n + 1) = sumUpTo f n + 2 * p + 1 := by
  have pre : ∀ k ≤ p, sumUpTo (lamPlusParts f p) k = sumUpTo f k + k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [sumUpTo, ih (by omega), lamPlusParts, if_pos (show k < p by omega)]
      omega
  induction n, h using Nat.le_induction with
  | base => simp [sumUpTo, pre, lamPlusParts]; omega
  | succ n h ih =>
    rw [sumUpTo, ih, sumUpTo]
    simp [lamPlusParts, show ¬ n + 1 < p by omega, show n + 1 ≠ p by omega]
    omega

lemma conj_bound (f : Nat → Nat) (n j : Nat) : conjParts f n j ≤ n := by
  induction n with
  | zero => simp [conjParts]
  | succ n ih => rw [conjParts]; split <;> omega

lemma conj_cell_bounded (f : Nat → Nat) (hf : Antitone f) (n i j : Nat) :
    i < conjParts f n j ↔ i < n ∧ j < f i := by
  induction n generalizing i with
  | zero => simp [conjParts]
  | succ n ih =>
    have hn := conj_bound f n j
    rw [conjParts]
    split
    next h =>
      have hprev : ¬ conjParts f n j < n := fun h' => by
        have := (ih _).mpr ⟨h', h.trans_le (hf h'.le)⟩
        omega
      have hh : i ≤ n → j < f i := fun hi => h.trans_le (hf hi)
      omega
    next h =>
      have := ih i
      have hh : n ≤ i → f i ≤ f n := fun hi => hf hi
      omega

lemma conj_cell (hf : IsPartition f n) : InDiag (conjParts f n) j i ↔ InDiag f i j := by
  unfold InDiag
  rw [conj_cell_bounded f (antitone_nat_of_succ_le hf.1)]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  by_contra h
  rw [hf.2 i (by omega)] at hi
  omega

lemma conj_partition (hf : IsPartition f n) : IsPartition (conjParts f n) (f 0) := by
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · clear hf
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [conjParts]
      split_ifs <;> omega
  · have h (i) : ¬ j < f i := by
      have := antitone_nat_of_succ_le hf.1 (Nat.zero_le i)
      omega
    clear hf
    induction n <;> simp [conjParts, *]

lemma plus_transpose (hf : IsPartition f n) (hpn : p ≤ n)
    (hp : (∀ i < p, p ≤ f i) ∧ f p ≤ p) (j : Nat) :
    lamPlusParts (conjParts f n) p j = conjParts (lamPlusParts f p) (n + 1) j := by
  have hmono := antitone_nat_of_succ_le hf.1
  have hcell (i : Nat) :
      InDiag (lamPlusParts (conjParts f n) p) j i ↔ InDiag (lamPlusParts f p) i j := by
    rw [plus_cell, plus_cell, conj_cell hf, conj_cell hf]
    unfold InDiag
    have hlo : i < p → p ≤ f i := hp.1 i
    have hlo' : 0 < i → i ≤ p → p ≤ f (i - 1) := fun _ _ => hp.1 _ (by omega)
    have hhi : p ≤ i - 1 → f (i - 1) ≤ p := fun h => (hmono h).trans hp.2
    have hhj : p ≤ i → f i ≤ p := fun h => (hmono h).trans hp.2
    rcases lt_trichotomy i p with hi | hi | hi <;>
      rcases lt_trichotomy j p with hj | hj | hj <;> omega
  have he (i : Nat) := (hcell i).trans (conj_cell (plus_partition hf hpn hp)).symm
  unfold InDiag at he
  have ha := he (lamPlusParts (conjParts f n) p j)
  have hb := he (conjParts (lamPlusParts f p) (n + 1) j)
  omega

lemma inner_bounds (f : Nat → Nat) (i : Nat) :
    f i ≤ lamInnerParts f i ∧ lamInnerParts f i ≤ f i + 1 ∧
    (0 < i → f i ≤ f (i - 1) → lamInnerParts f i ≤ f (i - 1)) := by
  unfold lamInnerParts
  split_ifs <;> simp_all <;> omega

lemma sum_eq (f : Nat → Nat) (n) : sumUpTo f n = ∑ i ∈ Finset.range n, f i := by
  induction n <;> simp [sumUpTo, Finset.sum_range_succ, *]

lemma single_box (hf : IsPartition f n) (hg : IsPartition g (n + 1)) (hfg : SubDiag f g)
    (hs : sumUpTo g (n + 1) = sumUpTo f n + 1) : SubDiag g (lamInnerParts f) := by
  have hs' : ∑ k ∈ Finset.range (n + 1), (g k - f k) = 1 := by
    rw [Finset.sum_tsub_distrib _ fun k _ => hfg k, ← sum_eq, ← sum_eq, hs]
    simp [sumUpTo, hf.2 n le_rfl]
  intro i
  by_cases hi : i < n + 1
  · have hi' := Finset.mem_range.mpr hi
    have single : g i - f i ≤ 1 :=
      hs' ▸ Finset.single_le_sum (f := fun k => g k - f k) (by simp) hi'
    unfold lamInnerParts
    split_ifs with hzero hdrop
    · subst i; omega
    · omega
    · by_contra h
      have two := Finset.add_le_sum (f := fun k => g k - f k) (by simp)
        (Finset.mem_range.mpr (show i - 1 < n + 1 by omega)) hi' (by omega)
      have hprev := hg.1 (i - 1)
      rw [show i - 1 + 1 = i by omega] at hprev
      have := hfg i
      omega
  · rw [hg.2 i (by omega)]
    exact Nat.zero_le _

end OMA.P_mo_88569

open OMA.P_mo_88569

theorem OMA.solution : type_of% @OMA.S_mo_88569.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f n hf
    obtain ⟨hpn, hd⟩ := durfee_full hf
    have hplus := plus_partition hf hpn hd
    refine ⟨hd, fun q hq => durfee_unique hd hq, hplus,
      fun _ _ => plus_cell, ?_, plus_count f _ n hpn⟩
    refine (durfee_unique ⟨fun i hi => ?_, ?_⟩ (durfee_full hplus).2)
    · unfold lamPlusParts
      split_ifs
      · have := hd.1 i ‹_›
        omega
      all_goals omega
    · have := hd.2
      simp [lamPlusParts, show ¬ durfeeUpTo f n + 1 < durfeeUpTo f n by omega]
      omega
  · intro f n hf
    obtain ⟨hpn, hd⟩ := durfee_full hf
    have hc := conj_partition hf
    refine ⟨hc, fun _ _ => conj_cell hf, ?_, plus_transpose hf hpn hd⟩
    refine (durfee_unique ⟨fun i hi => ?_, ?_⟩ (durfee_full hc).2)
    · have : InDiag (conjParts f n) i (durfeeUpTo f n - 1) := (conj_cell hf).mpr (show i < f _ by
        have := hd.1 (durfeeUpTo f n - 1) (by omega)
        omega)
      unfold InDiag at this
      omega
    · exact Nat.not_lt.mp fun h => (Nat.not_lt.mpr hd.2) ((conj_cell hf).mp h)
  · intro f n hf
    obtain ⟨_, _, hhi⟩ := durfee_full hf
    have hin : SubDiag (lamInnerParts f) (lamPlusParts f (durfeeUpTo f n)) := by
      intro i
      obtain ⟨_, hb, hc⟩ := inner_bounds f i
      have hm : f i ≤ f (i - 1) := antitone_nat_of_succ_le hf.1 (by omega)
      unfold lamPlusParts
      split_ifs <;> (first | subst i; omega | exact hb | exact hc (by omega) hm)
    refine ⟨⟨fun i => ?_, fun i hi => ?_⟩,
      ⟨fun i => (inner_bounds f i).1.trans (hin i), ⟨durfeeUpTo f n, ?_⟩⟩, hin, fun g hg hfg hs => ?_⟩
    · exact ((inner_bounds f (i + 1)).2.2 (by omega) (hf.1 i)).trans (inner_bounds f i).1
    · simp [lamInnerParts, show i ≠ 0 by omega, hf.2 i (by omega), hf.2 (i - 1) (by omega)]
    · simpa [lamPlusParts] using hhi
    · have h := single_box hf hg hfg.1 hs
      exact ⟨h, fun i => (h i).trans (hin i)⟩
  · refine ⟨fun k hk => ?_, ⟨by decide, fun i => ?_⟩, by decide, fun i => ?_, fun i => ?_,
      fun i => ?_, ⟨1, by decide⟩⟩
    · have plus (i : Nat) : lamPlusParts (singleRow k) 1 i = twoRow (k + 1) 2 i := by
        rcases i with _ | _ | i <;> simp [lamPlusParts, singleRow, twoRow]
      have inner (i : Nat) : lamInnerParts (singleRow k) i = twoRow (k + 1) 1 i := by
        rcases i with _ | _ | i <;> simp [lamInnerParts, singleRow, twoRow, show 0 < k by omega]
      refine ⟨by simp [durfeeUpTo, singleRow, hk], plus, inner, fun i => ?_, 1, ?_⟩
      · rw [plus, inner]
        rcases i with _ | _ | i <;> simp [twoRow]
      · simp [plus, inner, twoRow]
    all_goals rcases i with _ | _ | _ | _ | i <;>
      simp [lamInnerParts, lamPlusParts, ex311, ex331, fourRow]
