import OMAStatements.S_oeis_a350636
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Tactic

/-
Crux: For every list bs of Booleans with length d at least 18, encode each successive
triple by the injective table triple and leave the final zero, one, or two bits as
digits. If D is the resulting list, then
  d * (d - d / 3 + 1) + sum_{i=0}^{d-1} floor(i/2) + sum_{i=0}^{D.length-1} (i+1)*D[i]
    ≤ d*d + sum_{i=0}^{d-1} (i+1)*bit(bs[i]).
In the definitions below, the statement is
  ∀ bs : List Bool, 18 ≤ bs.length →
    rectangle bs.length + weighted 1 (pack bs) ≤
      bs.length * bs.length + weighted 1 (bs.map bit).
This is the weight bound needed for packing the sign choices of the gaps around a
Durfee square into a partition with multiplicities at most two.
-/

namespace OMA.BasisRegular

open OMA.S_oeis_a350636

def goodRows (w : List ℕ) : Prop := w.Pairwise (· ≥ ·) ∧ ∀ x ∈ w, 0 < x

def rowAt (w : List ℕ) (i : ℕ) : ℕ := w[i]?.getD 0

def rows {n : ℕ} (p : Nat.Partition n) : List ℕ := p.parts.sort.reverse

theorem rows_parts {n : ℕ} (p : Nat.Partition n) :
    (rows p : Multiset ℕ) = p.parts := by
  unfold rows
  rw [Multiset.coe_eq_coe.mpr (List.reverse_perm _), Multiset.sort_eq]

theorem rows_good {n : ℕ} (p : Nat.Partition n) : goodRows (rows p) := by
  constructor
  · simpa only [rows, List.pairwise_reverse] using Multiset.pairwise_sort p.parts (· ≤ ·)
  · intro x hx
    exact p.parts_pos (by simpa only [← rows_parts p, Multiset.mem_coe] using hx)

theorem rows_sum {n : ℕ} (p : Nat.Partition n) : (rows p).sum = n := by
  rw [← Multiset.sum_coe, rows_parts, p.parts_sum]

theorem rows_inj {n : ℕ} : Function.Injective (rows (n := n)) := by
  intro p q hpq
  apply Nat.Partition.ext
  rw [← rows_parts p, ← rows_parts q, hpq]

def ofRows (w : List ℕ) (h : goodRows w) : Nat.Partition w.sum :=
  ⟨w, fun hv => h.2 _ (by simpa using hv), Multiset.sum_coe _⟩

theorem rows_ofRows (w : List ℕ) (h : goodRows w) : rows (ofRows w h) = w := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
    (rows_good _).1 h.1
  exact Multiset.coe_eq_coe.mp (rows_parts _)

theorem rowAt_le_first {w : List ℕ} (h : w.Pairwise (· ≥ ·)) (i : ℕ) :
    rowAt w i ≤ rowAt w 0 := by
  cases w with
  | nil => simp [rowAt]
  | cons a w =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [rowAt, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
      cases hi : w[i]? with
      | none => simp
      | some b =>
        exact (List.pairwise_cons.mp h).1 _ (List.mem_of_getElem? hi)

def glue (x y : ℕ) (w : List ℕ) : List ℕ :=
  (rowAt w 0 + x + 1) :: (w.map (· + 1) ++ List.replicate y 1)

theorem glue_good {w : List ℕ} (h : goodRows w) (x y : ℕ) : goodRows (glue x y w) := by
  have hhead : ∀ a ∈ w, a ≤ rowAt w 0 := by
    cases w with
    | nil => simp
    | cons b w =>
      simp only [List.mem_cons, rowAt, List.getElem?_cons_zero, Option.getD_some]
      intro a ha
      rcases ha with rfl | ha
      · rfl
      · exact (List.pairwise_cons.mp h.1).1 _ ha
  unfold glue
  constructor
  · rw [List.pairwise_cons, List.pairwise_append]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, List.mem_replicate]
      rintro _ (⟨a, ha, rfl⟩ | ⟨_, rfl⟩)
      · have := hhead a ha
        omega
      · omega
    · simpa only [List.pairwise_map] using h.1.imp (fun h => Nat.add_le_add_right h 1)
    · exact List.pairwise_replicate.mpr (Or.inr (Nat.le_refl 1))
    · simp only [List.mem_map, List.mem_replicate]
      rintro _ ⟨a, _, rfl⟩ _ ⟨_, rfl⟩
      omega
  · simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate]
    rintro _ (rfl | ⟨a, _, rfl⟩ | ⟨_, rfl⟩) <;> omega

def expand : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (x,y) :: gs => glue x y (expand gs)

theorem expand_good (gs : List (ℕ × ℕ)) : goodRows (expand gs) := by
  induction gs with
  | nil => simp [expand, goodRows]
  | cons p gs ih => exact glue_good ih p.1 p.2

theorem split_tail (w : List ℕ) (hw : goodRows w) :
    ∃ (u : List ℕ) (y : ℕ), goodRows u ∧ w = u.map (· + 1) ++ List.replicate y 1 := by
  induction w with
  | nil => exact ⟨[], 0, by simp [goodRows], rfl⟩
  | cons a w ih =>
    have hw' : goodRows w := ⟨(List.pairwise_cons.mp hw.1).2,
      fun b hb => hw.2 _ (List.mem_cons_of_mem _ hb)⟩
    have ha := hw.2 a (List.mem_cons_self ..)
    obtain ⟨u,y,hu,he⟩ := ih hw'
    by_cases h : a = 1
    · subst a
      have hh : ∀ b ∈ w, b = 1 := fun b hb => le_antisymm
        ((List.pairwise_cons.mp hw.1).1 _ hb) (hw'.2 _ hb)
      exact ⟨[], w.length+1, by simp [goodRows], by
        rw [List.replicate_succ, ← List.eq_replicate_length.mpr hh]
        rfl⟩
    · refine ⟨(a-1) :: u, y, ⟨?_, ?_⟩, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun b hb => ?_, hu.1⟩
        have hm : b+1 ∈ w := by rw [he]; exact List.mem_append_left _ (List.mem_map_of_mem hb)
        have := (List.pairwise_cons.mp hw.1).1 _ hm
        omega
      · simp only [List.mem_cons]
        rintro _ (rfl | hb)
        · omega
        · exact hu.2 _ hb
      · simp only [List.map_cons, List.cons_append, List.cons.injEq]
        exact ⟨by omega, he⟩

theorem exists_expand (w : List ℕ) (hw : goodRows w) : ∃ gs, expand gs = w := by
  cases w with
  | nil => exact ⟨[], rfl⟩
  | cons a w =>
    have hw' : goodRows w := ⟨(List.pairwise_cons.mp hw.1).2,
      fun b hb => hw.2 _ (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨u,y,hu,he⟩ := split_tail w hw'
    have hlen : u.length < (a::w).length := by
      rw [he]
      simp
    obtain ⟨gs, hgs⟩ := exists_expand u hu
    have haf : rowAt u 0 + 1 ≤ a := by
      cases u with
      | nil => exact hw.2 a (List.mem_cons_self ..)
      | cons b u =>
        apply (List.pairwise_cons.mp hw.1).1
        rw [he]
        simp [rowAt]
    refine ⟨(a - (rowAt u 0 + 1), y) :: gs, ?_⟩
    rw [expand, hgs, glue, he]
    congr 1
    omega
termination_by w.length

def colAt (w : List ℕ) (i : ℕ) : ℕ := (w.filter (fun x => i < x)).length

def rankAt (w : List ℕ) (i : ℕ) : Option ℤ :=
  if i < rowAt w i then some ((rowAt w i : ℤ) - colAt w i) else none

def ranks (w : List ℕ) : List ℤ := (List.range w.length).filterMap (rankAt w)

theorem ranks_eq {n : ℕ} (p : Nat.Partition n) : ranks (rows p) = successiveRanks p := by
  unfold ranks successiveRanks
  change (List.range (rows p).length).filterMap (rankAt (rows p)) =
    ((List.range (rows p).length).filter (fun i => i < rowAt (rows p) i)).map
      (fun i => (rowAt (rows p) i : ℤ) - colAt (rows p) i)
  generalize rows p = w
  generalize List.range w.length = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases h : i < rowAt w i
    · simp [rankAt, h, ih]
    · simp [rankAt, h, ih]

theorem rankAt_glue_succ {w : List ℕ} (hw : goodRows w) (x y i : ℕ) :
    rankAt (glue x y w) (i+1) = rankAt w i := by
  by_cases hi : i < w.length
  · have hrow : rowAt (glue x y w) (i+1) = rowAt w i + 1 := by
      simp only [rowAt, glue, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map, List.getElem?_eq_getElem hi]
      rfl
    by_cases h : i < rowAt w i
    · have hl := rowAt_le_first hw.1 i
      have hfront : i+1 < rowAt w 0 + x + 1 := by omega
      have hcol : colAt (glue x y w) (i+1) = colAt w i + 1 := by
        simp [colAt, glue, hfront, List.filter_append, List.filter_map, Function.comp_def,
          Nat.add_lt_add_iff_right]
      have hg : i+1 < rowAt (glue x y w) (i+1) := by omega
      simp only [rankAt, h, hg, if_true]
      rw [hrow, hcol]
      simp
    · have hg : ¬ i+1 < rowAt (glue x y w) (i+1) := by omega
      simp [rankAt, h, hg]
  · have hnone := List.getElem?_eq_none (show w.length ≤ i by omega)
    have hrow : rowAt (glue x y w) (i+1) ≤ 1 := by
      rw [rowAt, glue, List.getElem?_cons_succ, List.getElem?_append_right (by simpa using (show w.length ≤ i by omega))]
      simp only [List.getElem?_replicate]
      split <;> decide
    have hg : ¬ i+1 < rowAt (glue x y w) (i+1) := by omega
    rw [rankAt, if_neg hg, rankAt]
    simp [rowAt, hnone]

def gapRank (w : List ℕ) : ℤ := (rowAt w 0 : ℤ) - w.length

theorem ranks_glue {w : List ℕ} (hw : goodRows w) (x y : ℕ) :
    ranks (glue x y w) = (gapRank w + x - y) :: ranks w := by
  have hp : ∀ a ∈ glue x y w, (decide (0 < a)) = true :=
    fun a ha => decide_eq_true (glue_good hw x y |>.2 a ha)
  have hf : (List.filter (fun a => 0 < a) (glue x y w)) = glue x y w :=
    List.filter_eq_self.mpr hp
  have hlen : (glue x y w).length = w.length + y + 1 := by simp [glue, Nat.add_comm]
  have hhead : rankAt (glue x y w) 0 = some (gapRank w + x - y) := by
    simp only [rankAt, colAt, hf, hlen]
    have h0 : rowAt (glue x y w) 0 = rowAt w 0 + x + 1 := by simp [rowAt, glue]
    rw [h0, if_pos (by omega)]
    simp only [gapRank, Nat.cast_add, Nat.cast_one]
    congr 1
    omega
  unfold ranks
  rw [hlen, List.range_succ_eq_map, List.filterMap_cons, hhead, List.filterMap_map]
  simp only [Option.toList_some, List.singleton_append, List.cons.injEq, true_and]
  have he : rankAt (glue x y w) ∘ Nat.succ = rankAt w :=
    funext (rankAt_glue_succ hw x y)
  rw [he, List.range_add, List.filterMap_append]
  have he' : ((List.range y).map (fun i => w.length + i)).filterMap (rankAt w) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    simp [rankAt, rowAt, List.getElem?_eq_none (Nat.le_add_right w.length j)]
  rw [he', List.append_nil]


def weighted (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => k * a + weighted (k + 1) as

def bit (b : Bool) : ℕ := if b then 1 else 0

def triple : Bool → Bool → Bool → ℕ × ℕ
  | false, false, false => (0, 0)
  | true,  false, false => (1, 0)
  | false, true,  false => (0, 1)
  | true,  true,  false => (1, 1)
  | false, false, true  => (2, 0)
  | true,  false, true  => (0, 2)
  | false, true,  true  => (2, 1)
  | true,  true,  true  => (1, 2)

def pack : List Bool → List ℕ
  | a :: b :: c :: bs =>
    let t := triple a b c
    t.1 :: t.2 :: pack bs
  | [a,b] => [bit a, bit b]
  | [a] => [bit a]
  | [] => []

def budget (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => (k - 1) + budget (k + 1) t

def staircase : ℕ → ℕ
  | 0 => 0
  | d + 1 => d / 2 + staircase d

def fence (d : ℕ) : ℕ := d - d / 3

def rectangle (d : ℕ) : ℕ := d * (fence d + 1) + staircase d

theorem triple_weight (k : ℕ) (a b c : Bool) :
    (2*k+1) * (triple a b c).1 + (2*k+2) * (triple a b c).2 ≤
      (3*k+1) * bit a + (3*k+2) * bit b + (3*k+3) * bit c + (k-1) := by
  cases a <;> cases b <;> cases c <;> simp [triple, bit] <;> omega

theorem pack_bound (bs : List Bool) (k : ℕ) :
    weighted (2*k+1) (pack bs) ≤ weighted (3*k+1) (bs.map bit) +
      budget k (bs.length / 3) := by
  match bs with
  | [] => simp [weighted, pack, budget]
  | [a] =>
    cases a <;> simp [weighted, pack, bit, budget] <;> omega
  | [a,b] =>
    cases a <;> cases b <;> simp [weighted, pack, bit, budget] <;> omega
  | a :: b :: c :: bs =>
    have h := pack_bound bs (k+1)
    have ht := triple_weight k a b c
    have hl : (a :: b :: c :: bs).length / 3 = bs.length / 3 + 1 := by
      simp only [List.length_cons]
      omega
    rw [hl, budget]
    simp only [pack, List.map_cons, weighted]
    have e₁ : 2 * (k+1) + 1 = 2*k+2+1 := by omega
    have e₂ : 3 * (k+1) + 1 = 3*k+3+1 := by omega
    have e₃ : 2*k+1+1 = 2*k+2 := by omega
    have e₄ : 3*k+1+1 = 3*k+2 := by omega
    have e₅ : 3*k+1+1+1 = 3*k+3 := by omega
    rw [e₁,e₂] at h
    rw [e₅,e₄,e₃]
    omega
termination_by bs.length

theorem budget_bound (t k : ℕ) :
    2 * budget (k+1) t + t ≤ t * (2*k+t) := by
  induction t generalizing k with
  | zero => simp [budget]
  | succ t ih =>
    have h := ih (k+1)
    rw [budget]
    rw [Nat.add_sub_cancel]
    nlinarith only [h]

theorem budget_zero_bound {t : ℕ} (ht : 2 ≤ t) :
    2 * budget 0 t + 3*t ≤ t*t+2 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h := budget_bound s 1
  rw [show 2+s = s+1+1 by omega]
  rw [budget, budget]
  norm_num
  nlinarith only [h]

theorem staircase_bound (d : ℕ) : 4 * staircase d + 2*d ≤ d*d+1 := by
  match d with
  | 0 => decide
  | 1 => decide
  | d+2 =>
    have h := staircase_bound d
    have h' : d / 2 + (d+1)/2 = d := by omega
    rw [staircase, staircase]
    nlinarith only [h, h']

theorem budget_fits (d : ℕ) (hd : 18 ≤ d) :
    rectangle d + budget 0 (d / 3) ≤ d*d := by
  let t := d / 3
  have ht : 6 ≤ t := by dsimp [t]; omega
  have hc := budget_zero_bound (t := t) (by omega)
  have hs := staircase_bound d
  have hf : fence d + t = d := by
    dsimp [fence,t]
    omega
  have hmul : d*(fence d+1) + d*t = d*d+d := by
    nlinarith only [congrArg (d * ·) hf]
  have hquad : d*d + 2*d + 2*t*t + 4 ≤ 4*d*t + 6*t := by
    have hh : 3*t ≤ d ∧ d ≤ 3*t+2 := by dsimp [t]; omega
    have he : d = 3*t ∨ d = 3*t+1 ∨ d = 3*t+2 := by omega
    obtain h | h | h := he <;> rw [h] <;>
      nlinarith only [ht, sq_nonneg ((t : ℤ)-6)]
  have hlin : 4 * (d * (fence d + 1) + staircase d + budget 0 t) ≤ 4 * (d*d) + 1 := by
    nlinarith only [hquad, hs, hc, hmul]
  change d * (fence d + 1) + staircase d + budget 0 t ≤ d*d
  omega

theorem pack_fits (bs : List Bool) (hd : 18 ≤ bs.length) :
    rectangle bs.length + weighted 1 (pack bs) ≤
      bs.length * bs.length + weighted 1 (bs.map bit) := by
  have h := pack_bound bs 0
  have hr := budget_fits bs.length hd
  simp only [Nat.mul_zero, Nat.zero_add] at h
  omega


theorem weighted_succ (w : List ℕ) (k : ℕ) :
    weighted (k+1) w = weighted k w + w.sum := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    simp only [weighted, List.sum_cons, ih (k+1), Nat.add_mul, Nat.one_mul]
    omega

theorem glue_sum (w : List ℕ) (x y : ℕ) :
    (glue x y w).sum = w.sum + (rowAt w 0 + w.length) + (x+y+1) := by
  simp [glue, List.sum_map_add]
  omega

theorem glue_head_length (w : List ℕ) (x y : ℕ) :
    rowAt (glue x y w) 0 + (glue x y w).length = rowAt w 0 + w.length + (x+y+2) := by
  simp [glue, rowAt]
  omega

def totalGap (g : ℕ × ℕ) : ℕ := g.1 + g.2

theorem expand_head_length (gs : List (ℕ × ℕ)) :
    rowAt (expand gs) 0 + (expand gs).length = 2*gs.length + (gs.map totalGap).sum := by
  induction gs with
  | nil => rfl
  | cons p gs ih =>
    rw [expand, glue_head_length, ih]
    simp only [List.length_cons, List.map_cons, List.sum_cons, totalGap]
    omega

theorem expand_mass (gs : List (ℕ × ℕ)) :
    (expand gs).sum = gs.length * gs.length + weighted 1 (gs.map totalGap) := by
  induction gs with
  | nil => rfl
  | cons p gs ih =>
    rw [expand, glue_sum, expand_head_length, ih]
    simp only [List.length_cons, List.map_cons, weighted, weighted_succ _ 1, Nat.one_mul, totalGap]
    ring

def trimGap (g : ℕ × ℕ) : ℕ × ℕ :=
  let m := min g.1 g.2
  (g.1 - m, g.2 - m)

theorem gapRank_glue (w : List ℕ) (x y : ℕ) :
    gapRank (glue x y w) = gapRank w + x - y := by
  simp [gapRank, glue, rowAt]
  ring

theorem trim_preserves_ranks (gs : List (ℕ × ℕ)) :
    gapRank (expand (gs.map trimGap)) = gapRank (expand gs) ∧
      ranks (expand (gs.map trimGap)) = ranks (expand gs) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have hh : ((trimGap g).1 : ℤ) - (trimGap g).2 = (g.1 : ℤ) - g.2 := by
      change ((g.1 - min g.1 g.2 : ℕ) : ℤ) - (g.2 - min g.1 g.2 : ℕ) = (g.1 : ℤ) - g.2
      omega
    simp only [List.map_cons, expand, gapRank_glue, ranks_glue (expand_good _), ih.1, ih.2,
      List.cons.injEq, and_true]
    constructor <;> omega

theorem trim_weight (gs : List (ℕ × ℕ)) (k : ℕ) :
    let a := weighted (k+1) ((gs.map trimGap).map totalGap)
    let b := weighted (k+1) (gs.map totalGap)
    a ≤ b ∧ (a = b → ∀ g ∈ gs, g.1 = 0 ∨ g.2 = 0) := by
  induction gs generalizing k with
  | nil => simp [weighted]
  | cons g gs ih =>
    have hg : totalGap (trimGap g) ≤ totalGap g := by
      simp only [totalGap, trimGap]
      omega
    have hgt : totalGap (trimGap g) = totalGap g → g.1 = 0 ∨ g.2 = 0 := by
      simp only [totalGap, trimGap]
      omega
    obtain ⟨h₁,h₂⟩ := ih (k+1)
    simp only [List.map_cons, weighted]
    refine ⟨Nat.add_le_add (Nat.mul_le_mul_left _ hg) h₁, ?_⟩
    intro h g' hmem
    have hm := Nat.mul_le_mul_left (k+1) hg
    have hE : (k+1)*totalGap (trimGap g) = (k+1)*totalGap g := by omega
    have hE' : totalGap (trimGap g) = totalGap g := by
      exact Nat.eq_of_mul_eq_mul_left (by omega) hE
    rcases List.mem_cons.mp hmem with hg' | ht
    · subst g'
      exact hgt hE'
    · exact h₂ (by omega) g' ht

theorem basis_gaps {n : ℕ} (p : Nat.Partition n) (hp : IsBasis p) :
    ∃ gs : List (ℕ × ℕ), expand gs = rows p ∧ ∀ g ∈ gs, g.1 = 0 ∨ g.2 = 0 := by
  obtain ⟨gs, hgs⟩ := exists_expand (rows p) (rows_good p)
  refine ⟨gs, hgs, ?_⟩
  obtain ⟨h₁,h₂⟩ := trim_weight gs 0
  simp only [Nat.zero_add] at h₁ h₂
  apply h₂
  by_contra hneq
  have hv : (expand gs).sum = n := by rw [hgs, rows_sum]
  have hlt : (expand (gs.map trimGap)).sum < n := by
    rw [← hv, expand_mass, expand_mass, List.length_map]
    omega
  let q := ofRows (expand (gs.map trimGap)) (expand_good _)
  apply hp _ hlt q
  rw [← ranks_eq, ← ranks_eq, rows_ofRows, ← hgs]
  exact (trim_preserves_ranks gs).2


def peel (w : List ℕ) : List ℕ := w.tail.filterMap
  (fun a => if 1 < a then some (a-1) else none)

theorem peel_glue {w : List ℕ} (hw : goodRows w) (x y : ℕ) : peel (glue x y w) = w := by
  simp only [peel, glue, List.tail_cons, List.filterMap_append, List.filterMap_map]
  have he : (List.replicate y 1).filterMap (fun a => if 1 < a then some (a-1) else none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro a ha
    obtain rfl := (List.mem_replicate.mp ha).2
    decide
  rw [he, List.append_nil]
  calc
    _ = w.filterMap some := by
      apply List.filterMap_congr
      intro a ha
      simp [show 1 < a+1 by have := hw.2 a ha; omega]
    _ = w := by simp

theorem expand_inj : Function.Injective expand := by
  intro gs hs h
  induction gs generalizing hs with
  | nil => cases hs <;> simp [expand, glue] at *
  | cons g gs ih =>
    cases hs with
    | nil => simp [expand, glue] at h
    | cons g' hs =>
      have hg : glue g.1 g.2 (expand gs) = glue g'.1 g'.2 (expand hs) := h
      have h' := congrArg peel hg
      rw [peel_glue (expand_good gs), peel_glue (expand_good hs)] at h'
      have he := ih h'
      subst hs
      have h₁ := congrArg (fun w => rowAt w 0) hg
      have h₂ := congrArg List.length hg
      simp [glue, rowAt] at h₁
      simp [glue] at h₂
      have : g = g' := Prod.ext h₁ (by omega)
      rw [this]

def GapData (n : ℕ) :=
  {gs : List (ℕ × ℕ) // (expand gs).sum = n ∧ ∀ g ∈ gs, g.1 = 0 ∨ g.2 = 0}

def gapPartition {n : ℕ} (g : GapData n) : Nat.Partition n :=
  ⟨expand g.1, fun hm => (expand_good _).2 _ (by simpa using hm),
    (Multiset.sum_coe _).trans g.2.1⟩

theorem gapPartition_inj {n : ℕ} : Function.Injective (gapPartition (n := n)) := by
  intro g h e
  have hp : (↑(expand g.1) : Multiset ℕ) = ↑(expand h.1) :=
    congrArg Nat.Partition.parts e
  have he : expand g.1 = expand h.1 :=
    (Multiset.coe_eq_coe.mp hp).eq_of_pairwise
      (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁) (expand_good _).1 (expand_good _).1
  exact Subtype.ext (expand_inj he)

instance (n : ℕ) : Finite (GapData n) := Finite.of_injective gapPartition gapPartition_inj

noncomputable def encodeBasis {n : ℕ} (p : {p : Nat.Partition n // IsBasis p}) : GapData n :=
  let h := basis_gaps p.1 p.2
  ⟨h.choose, by rw [h.choose_spec.1, rows_sum], h.choose_spec.2⟩

theorem encodeBasis_inj {n : ℕ} : Function.Injective (encodeBasis (n := n)) := by
  intro p q h
  have hp : expand (encodeBasis p).1 = rows p.1 := (basis_gaps p.1 p.2).choose_spec.1
  have hq : expand (encodeBasis q).1 = rows q.1 := (basis_gaps q.1 q.2).choose_spec.1
  exact Subtype.ext (rows_inj (hp.symm.trans (h ▸ hq)))

theorem basis_le_gaps (n : ℕ) : basisCount n ≤ Nat.card (GapData n) := by
  classical
  have h := Nat.card_le_card_of_injective encodeBasis (encodeBasis_inj (n := n))
  rw [Nat.card_eq_fintype_card] at h
  simpa [basisCount, Fintype.card_subtype] using h

theorem regular_eq_bounded (n : ℕ) :
    threeRegularCount n = (Nat.Partition.countRestricted n 3).card := by
  classical
  rw [← Nat.Partition.card_restricted_eq_card_countRestricted n (by decide)]
  congr 1


theorem bit_le (b : Bool) : bit b ≤ 1 := by cases b <;> decide

theorem bit_inj : Function.Injective bit := by
  intro a b
  cases a <;> cases b <;> decide

theorem triple_inj (a b c a' b' c' : Bool) :
    triple a b c = triple a' b' c' → a = a' ∧ b = b' ∧ c = c' := by
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

theorem triple_le (a b c : Bool) : (triple a b c).1 ≤ 2 ∧ (triple a b c).2 ≤ 2 := by
  cases a <;> cases b <;> cases c <;> decide

theorem pack_length (bs : List Bool) : (pack bs).length = fence bs.length := by
  match bs with
  | [] => rfl
  | [a] => simp [pack, fence]
  | [a,b] => simp [pack, fence]
  | a :: b :: c :: bs =>
    simp only [pack, List.length_cons, pack_length bs, fence]
    omega
termination_by bs.length

theorem pack_le (bs : List Bool) : ∀ a ∈ pack bs, a ≤ 2 := by
  match bs with
  | [] => simp [pack]
  | [a] => have := bit_le a; simp [pack]; omega
  | [a,b] =>
    have := bit_le a
    have := bit_le b
    simp [pack]
    omega
  | a :: b :: c :: bs =>
    have ⟨h₁,h₂⟩ := triple_le a b c
    have hr := pack_le bs
    simp only [pack, List.mem_cons]
    rintro x (rfl | rfl | hx)
    · exact h₁
    · exact h₂
    · exact hr _ hx
termination_by bs.length

theorem pack_inj_of_length (as bs : List Bool) (hlen : as.length = bs.length)
    (he : pack as = pack bs) : as = bs := by
  match as, bs with
  | [], [] => rfl
  | [a], [b] =>
    simpa only [pack, List.cons.injEq, and_true] using congrArg (fun b => [b])
      (bit_inj (by simpa only [pack, List.cons.injEq, and_true] using he) : a = b)
  | [a₁,a₂], [b₁,b₂] =>
    simp only [pack, List.cons.injEq, and_true] at he ⊢
    exact ⟨bit_inj he.1, bit_inj he.2⟩
  | a₁ :: a₂ :: a₃ :: as, b₁ :: b₂ :: b₃ :: bs =>
    simp only [pack, List.cons.injEq] at he ⊢
    obtain ⟨h₁,h₂,h₃⟩ := triple_inj a₁ a₂ a₃ b₁ b₂ b₃ (Prod.ext he.1 he.2.1)
    exact ⟨h₁,h₂,h₃,pack_inj_of_length as bs (by simpa using hlen) he.2.2⟩
  | [], _::_ | _::_, [] => simp at hlen
  | [_], _::_::_ | _::_::_, [_] => simp at hlen
  | [_,_], _::_::_::_ | _::_::_::_, [_,_] => simp at hlen
termination_by as.length

theorem weighted_add (k : ℕ) (as bs : List ℕ) (h : as.length = bs.length) :
    weighted k (List.zipWith (·+·) as bs) = weighted k as + weighted k bs := by
  induction as generalizing k bs with
  | nil =>
    cases bs <;> simp [weighted] at *
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.zipWith_cons_cons, weighted, Nat.mul_add]
      rw [ih (k+1) bs (by simpa using h)]
      omega

theorem le_weighted_of_mem {as : List ℕ} {a k : ℕ} (hk : 0 < k) (ha : a ∈ as) :
    a ≤ weighted k as := by
  induction as generalizing k with
  | nil => simp at ha
  | cons b as ih =>
    rcases List.mem_cons.mp ha with rfl | h
    · have := Nat.le_mul_of_pos_left a hk
      simp only [weighted]
      omega
    · have := ih (by omega : 0 < k+1) h
      simp only [weighted]
      omega

structure Profile (n base d e cap : ℕ) where
  free : List ℕ
  digits : List ℕ
  free_length : free.length = d
  digits_length : digits.length = e
  digits_le : ∀ x ∈ digits, x ≤ cap
  mass : base + weighted 1 free + weighted 1 digits = n

instance (n base d e cap : ℕ) : Finite (Profile n base d e cap) := by
  let encode : Profile n base d e cap → (Fin d → Fin (n+1)) × (Fin e → Fin (n+1)) :=
    fun p =>
      (fun i => ⟨p.free[i.val]'(p.free_length.symm ▸ i.isLt), by
        have hm := le_weighted_of_mem (by decide : 0 < 1)
          (List.getElem_mem (l := p.free) (n := i.val) (h := (p.free_length.symm ▸ i.isLt)))
        have := p.mass
        omega⟩,
       fun i => ⟨p.digits[i.val]'(p.digits_length.symm ▸ i.isLt), by
        have hm := le_weighted_of_mem (by decide : 0 < 1)
          (List.getElem_mem (l := p.digits) (n := i.val) (h := (p.digits_length.symm ▸ i.isLt)))
        have := p.mass
        omega⟩)
  refine Finite.of_injective encode ?_
  intro p q hp
  have hf : p.free = q.free := by
    apply List.ext_getElem (p.free_length.trans q.free_length.symm)
    intro i hi hj
    let j : Fin d := ⟨i, p.free_length ▸ hi⟩
    exact congrArg (fun f => (f.1 j).val) hp
  have hd : p.digits = q.digits := by
    apply List.ext_getElem (p.digits_length.trans q.digits_length.symm)
    intro i hi hj
    let j : Fin e := ⟨i, p.digits_length ▸ hi⟩
    exact congrArg (fun f => (f.2 j).val) hp
  cases p
  cases q
  congr

abbrev SourceProfile (n d : ℕ) := Profile n (d*d) d d 1
abbrev TargetProfile (n d : ℕ) := Profile n (rectangle d) d (fence d) 2

def gapBit (g : ℕ × ℕ) : ℕ := if g.1 = 0 then 0 else 1
def gapFree (g : ℕ × ℕ) : ℕ := totalGap g - gapBit g

theorem gapBit_le (g : ℕ × ℕ) : gapBit g ≤ 1 := by unfold gapBit; split <;> decide

theorem gap_zip (gs : List (ℕ × ℕ)) :
    List.zipWith (·+·) (gs.map gapFree) (gs.map gapBit) = gs.map totalGap := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, List.zipWith_cons_cons, ih, List.cons.injEq, and_true, gapFree]
    have : gapBit g ≤ totalGap g := by
      unfold gapBit totalGap
      split <;> omega
    omega

def gapProfile {n : ℕ} (g : GapData n) : SourceProfile n g.1.length where
  free := g.1.map gapFree
  digits := g.1.map gapBit
  free_length := List.length_map ..
  digits_length := List.length_map ..
  digits_le := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    exact gapBit_le a
  mass := by
    have h := g.2.1
    rw [expand_mass] at h
    rw [Nat.add_assoc, ← weighted_add _ _ _ (by simp), gap_zip]
    exact h

theorem gap_length_le {n : ℕ} (g : GapData n) : g.1.length ≤ n := by
  have h := g.2.1
  rw [expand_mass] at h
  have h' := Nat.le_mul_self g.1.length
  omega

def gapFamily {n : ℕ} (g : GapData n) : Σ d : Fin (n+1), SourceProfile n d :=
  ⟨⟨g.1.length, by have := gap_length_le g; omega⟩, gapProfile g⟩

def fromGaps (free bits : List ℕ) : List (ℕ × ℕ) :=
  List.zipWith (fun f b => if b = 0 then (0, f) else (f+1, 0)) free bits

theorem fromGaps_map (gs : List (ℕ × ℕ)) (h : ∀ g ∈ gs, g.1 = 0 ∨ g.2 = 0) :
    fromGaps (gs.map gapFree) (gs.map gapBit) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have htail : ∀ a ∈ gs, a.1 = 0 ∨ a.2 = 0 := fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hg := h g (List.mem_cons_self ..)
    simp only [fromGaps, List.map_cons, List.zipWith_cons_cons, List.cons.injEq]
    refine ⟨?_, ih htail⟩
    by_cases h0 : g.1 = 0
    · simp [gapFree, gapBit, totalGap, h0, Prod.ext_iff]
    · have h1 := hg.resolve_left h0
      simp [gapFree, gapBit, totalGap, h0, h1, Prod.ext_iff]
      omega

theorem gapFamily_inj {n : ℕ} : Function.Injective (gapFamily (n := n)) := by
  intro g h he
  have he' := congrArg (fun p : Σ d : Fin (n+1), SourceProfile n d =>
    fromGaps p.2.free p.2.digits) he
  apply Subtype.ext
  simpa only [gapFamily, gapProfile, fromGaps_map _ g.2.2, fromGaps_map _ h.2.2] using he'

def isBit (a : ℕ) : Bool := decide (a = 1)

theorem map_bit_isBit (as : List ℕ) (h : ∀ a ∈ as, a ≤ 1) :
    (as.map isBit).map bit = as := by
  rw [List.map_map]
  calc
    _ = as.map id := by
      apply List.map_congr_left
      intro a ha
      have := h a ha
      have h' : a = 0 ∨ a = 1 := by omega
      rcases h' with rfl | rfl <;> rfl
    _ = as := by simp

def bump (v : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => (a+v) :: as

theorem bump_length (v : ℕ) (as : List ℕ) : (bump v as).length = as.length := by
  cases as <;> rfl

theorem bump_weight (v : ℕ) (as : List ℕ) (h : as ≠ []) :
    weighted 1 (bump v as) = weighted 1 as + v := by
  cases as with
  | nil => contradiction
  | cons a as => simp [bump, weighted]; omega

theorem bump_inj (v : ℕ) : Function.Injective (bump v) := by
  intro as bs h
  cases as <;> cases bs <;> simp [bump] at * <;> omega

def profilePack {n d : ℕ} (hd : 18 ≤ d) (p : SourceProfile n d) : TargetProfile n d := by
  let bs := p.digits.map isBit
  have hlen : bs.length = d := (List.length_map ..).trans p.digits_length
  have hfit := pack_fits bs (by omega)
  rw [hlen, show bs.map bit = p.digits from map_bit_isBit _ p.digits_le] at hfit
  let extra := d*d + weighted 1 p.digits - (rectangle d + weighted 1 (pack bs))
  refine ⟨bump extra p.free, pack bs, (bump_length ..).trans p.free_length,
    (pack_length _).trans (congrArg fence hlen), pack_le _, ?_⟩
  rw [bump_weight _ _ (by intro he; have := p.free_length; simp [he] at this; omega)]
  dsimp only [extra]
  have := p.mass
  omega

theorem profilePack_inj {n d : ℕ} (hd : 18 ≤ d) :
    Function.Injective (profilePack (n := n) hd) := by
  intro p q he
  have hb := congrArg Profile.digits he
  change pack (p.digits.map isBit) = pack (q.digits.map isBit) at hb
  have hb' := pack_inj_of_length _ _ (by simp [p.digits_length, q.digits_length]) hb
  have hD : p.digits = q.digits := by
    have := congrArg (List.map bit) hb'
    rwa [map_bit_isBit _ p.digits_le, map_bit_isBit _ q.digits_le] at this
  have hF := congrArg Profile.free he
  simp only [profilePack] at hF
  rw [hD] at hF
  have hF' := bump_inj _ hF
  cases p
  cases q
  congr

theorem profile_large (n d : ℕ) (hd : 18 ≤ d) :
    Nat.card (SourceProfile n d) ≤ Nat.card (TargetProfile n d) :=
  Nat.card_le_card_of_injective _ (profilePack_inj hd)

def tops (f : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => (f+1+as.length/2+(a::as).sum) :: tops f as

theorem tops_length (f : ℕ) (as : List ℕ) : (tops f as).length = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [tops, ih]

theorem tops_bounds (f : ℕ) (as : List ℕ) :
    ∀ y ∈ tops f as, f < y ∧ y ≤ f+1+(as.length-1)/2+as.sum := by
  induction as with
  | nil => simp [tops]
  | cons a as ih =>
    simp only [tops, List.mem_cons, List.length_cons, Nat.add_sub_cancel]
    intro y hy
    rcases hy with rfl | hy
    · omega
    · have ⟨h₁,h₂⟩ := ih _ hy
      simp only [List.sum_cons]
      omega

theorem tops_sorted (f : ℕ) (as : List ℕ) : (tops f as).Pairwise (· ≥ ·) := by
  induction as with
  | nil => simp [tops]
  | cons a as ih =>
    simp only [tops, List.pairwise_cons]
    refine ⟨?_, ih⟩
    intro b hb
    have := (tops_bounds _ _ _ hb).2
    simp only [List.sum_cons]
    omega

theorem tops_sum (f : ℕ) (as : List ℕ) :
    (tops f as).sum = as.length*(f+1) + staircase as.length + weighted 1 as := by
  induction as with
  | nil => simp [tops, staircase, weighted]
  | cons a as ih =>
    simp only [tops, List.sum_cons, ih, List.length_cons, staircase, weighted,
      weighted_succ _ 1, Nat.one_mul, Nat.add_mul]
    omega

theorem tops_inj (f : ℕ) : Function.Injective (tops f) := by
  intro as bs he
  induction as generalizing bs with
  | nil => cases bs <;> simp [tops] at *
  | cons a as ih =>
    cases bs with
    | nil => simp [tops] at he
    | cons b bs =>
      simp only [tops, List.cons.injEq] at he
      have := ih he.2
      subst bs
      simp only [List.sum_cons] at he
      have hab : a = b := by omega
      rw [hab]

theorem tops_count (f : ℕ) (as : List ℕ) (v : ℕ) : (tops f as).count v ≤ 2 := by
  induction as with
  | nil => simp [tops]
  | cons a as ih =>
    simp only [tops, List.count_cons]
    split
    · rename_i he
      cases as with
      | nil => simp [tops]
      | cons b bs =>
        have hnone : v ∉ tops f bs := by
          intro hv
          have hbound := (tops_bounds f bs v hv).2
          have ht : 0 < bs.length := by
            have hm := List.length_pos_of_mem hv
            rwa [tops_length] at hm
          simp only [beq_iff_eq, List.sum_cons, List.length_cons] at he
          omega
        simp only [tops, List.count_cons, List.count_eq_zero_of_not_mem hnone]
        split <;> decide
    · omega

def bottom (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => List.replicate a k ++ bottom (k+1) as

theorem bottom_bounds (k : ℕ) (as : List ℕ) :
    ∀ y ∈ bottom k as, k ≤ y ∧ y < k+as.length := by
  induction as generalizing k with
  | nil => simp [bottom]
  | cons a as ih =>
    simp only [bottom, List.mem_append, List.mem_replicate, List.length_cons]
    rintro y (⟨_, rfl⟩ | hy)
    · omega
    · have := ih (k+1) _ hy
      omega

theorem bottom_count (k : ℕ) (as : List ℕ) (cap : ℕ) (h : ∀ x ∈ as, x ≤ cap)
    (v : ℕ) : (bottom k as).count v ≤ cap := by
  induction as generalizing k with
  | nil => simp [bottom]
  | cons a as ih =>
    have ha := h _ (List.mem_cons_self ..)
    simp only [bottom, List.count_append, List.count_replicate]
    by_cases hv : v = k
    · subst v
      have hn : k ∉ bottom (k+1) as := by
        intro h
        have := (bottom_bounds _ _ _ h).1
        omega
      simp [List.count_eq_zero_of_not_mem hn, ha]
    · simp [hv, Ne.symm hv, ih (k+1) (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem bottom_sum (k : ℕ) (as : List ℕ) : (bottom k as).sum = weighted k as := by
  induction as generalizing k with
  | nil => rfl
  | cons a as ih => simp [bottom, weighted, ih, Nat.mul_comm]

theorem bottom_head_count (k a : ℕ) (as : List ℕ) :
    (bottom k (a::as)).count k = a := by
  have hn : k ∉ bottom (k+1) as := by
    intro h
    have := (bottom_bounds _ _ _ h).1
    omega
  simp [bottom, List.count_eq_zero_of_not_mem hn]

theorem bottom_inj (k : ℕ) (as bs : List ℕ) (h : as.length = bs.length)
    (he : (bottom k as : Multiset ℕ) = ↑(bottom k bs)) : as = bs := by
  induction as generalizing k bs with
  | nil => simpa using h.symm
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have hab := congrArg (Multiset.count k) he
      simp only [Multiset.coe_count, bottom_head_count] at hab
      subst b
      simp only [bottom, ← Multiset.coe_add] at he
      rw [ih (k+1) bs (by simpa using h) (add_left_cancel he)]

theorem fence_mono : Monotone fence := by
  intro a b hab
  unfold fence
  omega

def targetParts {n d : ℕ} (p : TargetProfile n d) : List ℕ :=
  tops (fence d) p.free ++ bottom 1 p.digits

theorem targetParts_sum {n d : ℕ} (p : TargetProfile n d) :
    (targetParts p).sum = n := by
  simpa only [targetParts, List.sum_append, tops_sum, bottom_sum, p.free_length, rectangle,
    Nat.add_assoc] using p.mass

theorem targetParts_pos {n d : ℕ} (p : TargetProfile n d) :
    ∀ a ∈ targetParts p, 0 < a := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · have := (tops_bounds _ _ _ h).1
    omega
  · exact (bottom_bounds _ _ _ h).1

theorem targetParts_count {n d : ℕ} (p : TargetProfile n d) (a : ℕ) :
    (targetParts p).count a ≤ 2 := by
  simp only [targetParts, List.count_append]
  by_cases h : a ≤ fence d
  · have hn : a ∉ tops (fence d) p.free := by
      intro ha
      have := (tops_bounds _ _ _ ha).1
      omega
    simp [List.count_eq_zero_of_not_mem hn, bottom_count _ _ _ p.digits_le]
  · have hn : a ∉ bottom 1 p.digits := by
      intro ha
      have := (bottom_bounds _ _ _ ha).2
      rw [p.digits_length] at this
      omega
    simp [List.count_eq_zero_of_not_mem hn, tops_count]

def targetPartition {n d : ℕ} (p : TargetProfile n d) : Nat.Partition n :=
  ⟨targetParts p, fun h => targetParts_pos p _ (by simpa using h),
    (Multiset.sum_coe _).trans (targetParts_sum p)⟩

theorem targetPartition_restricted {n d : ℕ} (p : TargetProfile n d) :
    targetPartition p ∈ Nat.Partition.countRestricted n 3 := by
  simp only [Nat.Partition.countRestricted, Finset.mem_filter, Finset.mem_univ, true_and]
  intro a _
  have h := targetParts_count p a
  simpa [targetPartition] using (show (targetParts p).count a < 3 by omega)

theorem targetPartition_filter {n d : ℕ} (p : TargetProfile n d) :
    (targetPartition p).parts.filter (fun a => fence d < a) =
      (tops (fence d) p.free : Multiset ℕ) := by
  have ht : (tops (fence d) p.free).filter (fun a => fence d < a) = tops (fence d) p.free := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact decide_eq_true (tops_bounds _ _ _ ha).1
  have hb : (bottom 1 p.digits).filter (fun a => fence d < a) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have hh := (bottom_bounds _ _ _ ha).2
    rw [p.digits_length] at hh
    exact fun ht => (show ¬ fence d < a by omega) (of_decide_eq_true ht)
  simp [targetPartition, targetParts, List.filter_append, ht, hb]

theorem targetPartition_card_filter {n d : ℕ} (p : TargetProfile n d) :
    ((targetPartition p).parts.filter (fun a => fence d < a)).card = d := by
  simp [targetPartition_filter, tops_length, p.free_length]

theorem targetPartition_dim {n d e : ℕ} (p : TargetProfile n d) (q : TargetProfile n e)
    (h : targetPartition p = targetPartition q) : d = e := by
  have hh {a b : ℕ} (ht : a ≤ b) :
      (Multiset.filter (fun x => fence b < x) (targetPartition p).parts).card ≤
        (Multiset.filter (fun x => fence a < x) (targetPartition p).parts).card :=
    Multiset.card_le_card (Multiset.monotone_filter_right (targetPartition p).parts (fun _ hx => lt_of_le_of_lt (fence_mono ht) hx))
  rcases le_total d e with h₁ | h₁
  · have hm := hh h₁
    rw [targetPartition_card_filter p, h, targetPartition_card_filter q] at hm
    exact le_antisymm h₁ hm
  · have hm := hh h₁
    rw [targetPartition_card_filter p, h, targetPartition_card_filter q] at hm
    exact le_antisymm hm h₁

theorem targetPartition_inj {n d : ℕ} :
    Function.Injective (targetPartition (n := n) (d := d)) := by
  intro p q h
  have ht : (tops (fence d) p.free : Multiset ℕ) = ↑(tops (fence d) q.free) := by
    rw [← targetPartition_filter, h, targetPartition_filter]
  have he := (Multiset.coe_eq_coe.mp ht).eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁) (tops_sorted ..) (tops_sorted ..)
  have hF := tops_inj _ he
  have he' : (targetParts p : Multiset ℕ) = ↑(targetParts q) :=
    congrArg Nat.Partition.parts h
  simp only [targetParts, ← Multiset.coe_add, ht] at he'
  have hD := bottom_inj 1 _ _ (p.digits_length.trans q.digits_length.symm) (add_left_cancel he')
  cases p
  cases q
  congr

def targetFamily {n : ℕ} (p : Σ d : Fin (n+1), TargetProfile n d) :
    {q : Nat.Partition n // q ∈ Nat.Partition.countRestricted n 3} :=
  ⟨targetPartition p.2, targetPartition_restricted p.2⟩

theorem targetFamily_inj {n : ℕ} : Function.Injective (targetFamily (n := n)) := by
  rintro ⟨i,p⟩ ⟨j,q⟩ h
  have he := congrArg Subtype.val h
  have hD := targetPartition_dim p q he
  have hD' : i = j := Fin.ext hD
  subst j
  cases targetPartition_inj he
  rfl

theorem profile_families_le {n : ℕ} :
    Nat.card (Σ d : Fin (n+1), TargetProfile n d) ≤ (Nat.Partition.countRestricted n 3).card := by
  have h := Nat.card_le_card_of_injective _ (targetFamily_inj (n := n))
  rw [Nat.card_eq_fintype_card (α := {q : Nat.Partition n // q ∈ Nat.Partition.countRestricted n 3}),
    Fintype.card_coe] at h
  exact h


open Polynomial

def digitSpecs (cap : ℕ → ℕ) (k : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | d+1 => (k,cap k) :: digitSpecs cap (k+1) d

def digitFits : List (ℕ × ℕ) → List ℕ → Prop
  | [], [] => True
  | (_,c) :: ws, a :: as => a ≤ c ∧ digitFits ws as
  | _, _ => False

def digitMass : List (ℕ × ℕ) → List ℕ → ℕ
  | (k,_) :: ws, a :: as => k*a + digitMass ws as
  | _, _ => 0

theorem digitFits_length {ws : List (ℕ × ℕ)} {as : List ℕ}
    (h : digitFits ws as) : as.length = ws.length := by
  induction ws generalizing as with
  | nil => cases as <;> simp [digitFits] at *
  | cons w ws ih =>
    cases as with
    | nil => cases w; simp [digitFits] at h
    | cons a as =>
      cases w
      simp only [List.length_cons, Nat.succ.injEq]
      exact ih (digitFits.eq_2 .. ▸ h).2

theorem digitSpecs_length (cap : ℕ → ℕ) (k d : ℕ) :
    (digitSpecs cap k d).length = d := by
  induction d generalizing k <;> simp [digitSpecs, *]

theorem digitMass_specs (cap : ℕ → ℕ) (k : ℕ) (as : List ℕ) :
    digitMass (digitSpecs cap k as.length) as = weighted k as := by
  induction as generalizing k <;> simp [digitMass, digitSpecs, weighted, *]

theorem digitFits_const (k c : ℕ) (as : List ℕ) :
    digitFits (digitSpecs (fun _ => c) k as.length) as ↔ ∀ a ∈ as, a ≤ c := by
  induction as generalizing k <;> simp [digitFits, digitSpecs, *]

theorem digitFits_free (N k : ℕ) (as : List ℕ) (hk : 0 < k) (h : weighted k as ≤ N) :
    digitFits (digitSpecs (fun i => N / i) k as.length) as := by
  induction as generalizing k with
  | nil => trivial
  | cons a as ih =>
    change a ≤ N/k ∧ digitFits (digitSpecs (fun i => N/i) (k+1) as.length) as
    simp only [weighted] at h
    refine ⟨?_, ih _ (by omega) (by omega)⟩
    exact (Nat.le_div_iff_mul_le hk).2 (by rw [Nat.mul_comm]; omega)

theorem digitFits_append (ws vs : List (ℕ × ℕ)) (as bs : List ℕ)
    (h : as.length = ws.length) :
    digitFits (ws ++ vs) (as ++ bs) ↔ digitFits ws as ∧ digitFits vs bs := by
  induction ws generalizing as with
  | nil => cases as <;> simp_all [digitFits]
  | cons w ws ih =>
    cases as with
    | nil => simp at h
    | cons a as =>
      cases w
      simp only [List.cons_append, digitFits, ih as (by simpa using h), and_assoc]

theorem digitMass_append (ws vs : List (ℕ × ℕ)) (as bs : List ℕ)
    (h : as.length = ws.length) :
    digitMass (ws ++ vs) (as ++ bs) = digitMass ws as + digitMass vs bs := by
  induction ws generalizing as with
  | nil => cases as <;> simp_all [digitMass]
  | cons w ws ih =>
    cases as with
    | nil => simp at h
    | cons a as =>
      cases w
      simp only [List.cons_append, digitMass, ih as (by simpa using h), Nat.add_assoc]

abbrev DigitProfile (n b : ℕ) (ws : List (ℕ × ℕ)) :=
  {as : List ℕ // digitFits ws as ∧ b + digitMass ws as = n}

def digitNilEquiv (n b : ℕ) : DigitProfile n b [] ≃ {u : Unit // b = n} where
  toFun p := ⟨(), by
    have h := digitFits_length p.2.1
    simpa [List.length_eq_zero_iff.mp h, digitMass] using p.2.2⟩
  invFun p := ⟨[], trivial, by simpa [digitMass] using p.2⟩
  left_inv p := Subtype.ext (List.length_eq_zero_iff.mp (digitFits_length p.2.1)).symm
  right_inv p := by cases p; rfl

def digitConsEquiv (n b k c : ℕ) (ws : List (ℕ × ℕ)) :
    DigitProfile n b ((k,c)::ws) ≃ (Σ a : Fin (c+1), DigitProfile n (b+k*a.val) ws) where
  toFun := fun ⟨as, h, hm⟩ => match as with
    | [] => (show False from h).elim
    | a::as => ⟨⟨a, Nat.lt_succ_of_le h.1⟩, as, h.2, by
      change b + (k*a + digitMass ws as) = n at hm
      simpa [Nat.add_assoc] using hm⟩
  invFun := fun ⟨a, as, h, hm⟩ =>
    ⟨a.val :: as, ⟨Nat.le_of_lt_succ a.isLt, h⟩, by
      change b + (k*a.val + digitMass ws as) = n
      simpa [Nat.add_assoc] using hm⟩
  left_inv := by rintro ⟨as, h, hm⟩; cases as <;> first | rfl | exact h.elim
  right_inv := by rintro ⟨⟨a, ha⟩, as, h, hm⟩; rfl

instance digitProfile_finite (n b : ℕ) (ws : List (ℕ × ℕ)) : Finite (DigitProfile n b ws) := by
  induction ws generalizing b with
  | nil => exact Finite.of_injective _ (digitNilEquiv n b).injective
  | cons w ws ih =>
    rcases w with ⟨k,c⟩
    letI (a : Fin (c+1)) : Finite (DigitProfile n (b+k*a.val) ws) := ih _
    exact Finite.of_injective _ (digitConsEquiv n b k c ws).injective

noncomputable def digitFactor (k c : ℕ) : Polynomial ℕ :=
  ∑ a : Fin (c+1), X ^ (k*a.val)

noncomputable def digitPoly : List (ℕ × ℕ) → Polynomial ℕ
  | [] => 1
  | (k,c) :: ws => digitFactor k c * digitPoly ws

theorem digitPoly_card (n b : ℕ) (ws : List (ℕ × ℕ)) :
    (X ^ b * digitPoly ws).coeff n = Nat.card (DigitProfile n b ws) := by
  induction ws generalizing b with
  | nil =>
    rw [Nat.card_congr (digitNilEquiv ..)]
    by_cases h : b = n
    · subst b
      simp [digitPoly, Polynomial.coeff_X_pow]
    · haveI : IsEmpty {u : Unit // b = n} := ⟨fun p => h p.2⟩
      simp [digitPoly, Polynomial.coeff_X_pow, h, Ne.symm h]
  | cons w ws ih =>
    rcases w with ⟨k,c⟩
    rw [Nat.card_congr (digitConsEquiv ..), Nat.card_sigma]
    simp only [digitPoly, digitFactor, ← mul_assoc, Finset.mul_sum, Finset.sum_mul,
      ← pow_add, Polynomial.finsetSum_coeff, ih]

def profileSpecs (N j e cap : ℕ) : List (ℕ × ℕ) :=
  digitSpecs (fun k => N/k) 1 j ++ digitSpecs (fun _ => cap) 1 e

def profileDigitEquiv (n N b j e cap : ℕ) (hn : n ≤ N) :
    Profile n b j e cap ≃ DigitProfile n b (profileSpecs N j e cap) where
  toFun p := by
    refine ⟨p.free ++ p.digits, ?_, ?_⟩
    · unfold profileSpecs
      rw [digitFits_append _ _ _ _ (by rw [digitSpecs_length, p.free_length])]
      have hF := digitFits_free N 1 p.free (by decide) (by have := p.mass; omega)
      have hD := (digitFits_const 1 cap p.digits).2 p.digits_le
      simpa only [p.free_length, p.digits_length] using And.intro hF hD
    · unfold profileSpecs
      rw [digitMass_append _ _ _ _ (by rw [digitSpecs_length, p.free_length])]
      have hf := digitMass_specs (fun k => N/k) 1 p.free
      have hd := digitMass_specs (fun _ => cap) 1 p.digits
      rw [p.free_length] at hf
      rw [p.digits_length] at hd
      rw [hf, hd]
      have := p.mass
      omega
  invFun p := by
    have hlen := digitFits_length p.2.1
    simp only [profileSpecs, List.length_append, digitSpecs_length] at hlen
    have htake : (p.val.take j).length = j := by simp [List.length_take, hlen]
    have hdrop : (p.val.drop j).length = e := by simp [List.length_drop, hlen]
    have hfit := p.2.1
    have hmass := p.2.2
    rw [← List.take_append_drop j p.val] at hfit hmass
    unfold profileSpecs at hfit hmass
    rw [digitFits_append _ _ _ _ (by rw [htake, digitSpecs_length])] at hfit
    rw [digitMass_append _ _ _ _ (by rw [htake, digitSpecs_length])] at hmass
    have hf := digitMass_specs (fun k => N/k) 1 (p.val.take j)
    have hd := digitMass_specs (fun _ => cap) 1 (p.val.drop j)
    rw [htake] at hf
    rw [hdrop] at hd
    rw [hf, hd] at hmass
    have hle : ∀ a ∈ p.val.drop j, a ≤ cap := by
      apply (digitFits_const ..).1
      simpa only [hdrop] using hfit.2
    exact ⟨p.val.take j, p.val.drop j, htake, hdrop, hle, by omega⟩
  left_inv p := by
    have ht : (p.free ++ p.digits).take j = p.free := by
      simpa only [p.free_length] using List.take_left (l₁ := p.free) (l₂ := p.digits)
    have hd : (p.free ++ p.digits).drop j = p.digits := by
      simpa only [p.free_length] using List.drop_left (l₁ := p.free) (l₂ := p.digits)
    cases p
    change Profile.mk _ _ _ _ _ _ = Profile.mk _ _ _ _ _ _
    congr
  right_inv p := Subtype.ext (List.take_append_drop j _)

theorem profile_card_coeff (n N b j e cap : ℕ) (hn : n ≤ N) :
    Nat.card (Profile n b j e cap) = (X ^ b * digitPoly (profileSpecs N j e cap)).coeff n := by
  rw [Nat.card_congr (profileDigitEquiv n N b j e cap hn), digitPoly_card]

theorem digitSpecs_succ (cap : ℕ → ℕ) (k d : ℕ) :
    digitSpecs cap k (d+1) = digitSpecs cap k d ++ [(k+d,cap (k+d))] := by
  induction d generalizing k with
  | zero => simp [digitSpecs]
  | succ d ih =>
    simp only [digitSpecs, List.cons_append, List.cons.injEq, true_and]
    simpa only [digitSpecs, Nat.add_assoc, Nat.add_comm 1 d] using ih (k+1)

theorem digitPoly_append (ws vs : List (ℕ × ℕ)) :
    digitPoly (ws ++ vs) = digitPoly ws * digitPoly vs := by
  induction ws with
  | nil => simp [digitPoly]
  | cons w ws ih => cases w; simp [digitPoly, ih, mul_assoc]

theorem digitFactor_identity (k c : ℕ) :
    digitFactor k c + (X : Polynomial ℕ) ^ (k*(c+1)) =
      1 + X^k * digitFactor k c := by
  have hf : digitFactor k c = ∑ a ∈ Finset.range (c+1), (X : Polynomial ℕ) ^ (k*a) :=
    Fin.sum_univ_eq_sum_range (fun a => X^(k*a)) (n := c+1)
  rw [hf, ← Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.mul_zero, pow_zero, Finset.mul_sum, ← pow_add, Nat.mul_add, Nat.mul_one]
  simp only [Nat.add_comm k]
  ac_rfl

-- Splitting on whether the last free digit is zero gives this coefficient recurrence.
theorem profile_card_step (n b j e cap : ℕ) (hn : j+1 ≤ n) :
    Nat.card (Profile n b (j+1) e cap) =
      Nat.card (Profile n b j e cap) + Nat.card (Profile (n-(j+1)) b (j+1) e cap) := by
  rw [profile_card_coeff n n b (j+1) e cap le_rfl, profile_card_coeff n n b j e cap le_rfl,
    profile_card_coeff (n-(j+1)) n b (j+1) e cap (Nat.sub_le ..)]
  let P : Polynomial ℕ := X ^ b * digitPoly (profileSpecs n j e cap)
  let k := j+1
  let z := n/k
  have hp : X ^ b * digitPoly (profileSpecs n (j+1) e cap) = P * digitFactor k z := by
    unfold profileSpecs P k z
    rw [digitSpecs_succ, List.append_assoc]
    simp only [profileSpecs, digitPoly_append, digitPoly, mul_one, Nat.add_comm 1 j]
    ac_rfl
  have hh := congrArg (fun f : Polynomial ℕ => (P*f).coeff n) (digitFactor_identity k z)
  have hz : n < k * (z+1) := by
    have := Nat.lt_mul_div_succ n (by dsimp [k]; omega : 0 < k)
    simpa [z, Nat.mul_comm] using this
  simp only [mul_add, mul_one, Polynomial.coeff_add,
    Polynomial.coeff_mul_X_pow'] at hh
  rw [if_neg (show ¬ k*z+k ≤ n by rw [← Nat.mul_succ]; exact Nat.not_le_of_lt hz)] at hh
  rw [show P * (X ^ k * digitFactor k z) = (P * digitFactor k z) * X ^ k by ac_rfl,
    Polynomial.coeff_mul_X_pow', if_pos (show k ≤ n from hn), add_zero] at hh
  simpa only [hp] using hh

def specWeight (ws : List (ℕ × ℕ)) : ℕ :=
  (ws.map fun p => p.1*p.2).sum

theorem digitMass_le (ws : List (ℕ × ℕ)) (as : List ℕ) (h : digitFits ws as) :
    digitMass ws as ≤ specWeight ws := by
  induction ws generalizing as with
  | nil => simp [digitMass, specWeight]
  | cons w ws ih =>
    rcases w with ⟨k,c⟩
    cases as with
    | nil => exact h.elim
    | cons a as =>
      change a ≤ c ∧ digitFits ws as at h
      exact Nat.add_le_add (Nat.mul_le_mul_left _ h.1) (ih _ h.2)

theorem profile_card_zero (n b j e cap : ℕ)
    (h : b + specWeight (profileSpecs n j e cap) < n) :
    Nat.card (Profile n b j e cap) = 0 := by
  letI : IsEmpty (DigitProfile n b (profileSpecs n j e cap)) := ⟨fun p => by
    have h₁ := digitMass_le _ _ p.2.1
    have h₂ := p.2.2
    omega⟩
  rw [Nat.card_congr (profileDigitEquiv n n b j e cap le_rfl)]
  simp

def fullPartition {n N : ℕ} (p : Profile n 0 0 N 2) : Nat.Partition n where
  parts := bottom 1 p.digits
  parts_pos := fun {a} h => (bottom_bounds 1 p.digits a (by simpa using h)).1
  parts_sum := by
    have h := p.mass
    simp only [List.length_eq_zero_iff.mp p.free_length, weighted, Nat.zero_add] at h
    simpa only [Multiset.sum_coe, bottom_sum] using h

theorem full_profiles_le (n N : ℕ) :
    Nat.card (Profile n 0 0 N 2) ≤ (Nat.Partition.countRestricted n 3).card := by
  let encode (p : Profile n 0 0 N 2) :
      {q : Nat.Partition n // q ∈ Nat.Partition.countRestricted n 3} :=
    ⟨fullPartition p, by
      simp only [Nat.Partition.countRestricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha
      have h := bottom_count 1 p.digits 2 p.digits_le a
      simpa only [fullPartition, Multiset.coe_count] using (show _ < 3 from Nat.lt_succ_of_le h)⟩
  have hinj : Function.Injective encode := by
    intro p q he
    have hd := bottom_inj 1 _ _ (p.digits_length.trans q.digits_length.symm)
      (congrArg (fun x => x.val.parts) he)
    have hf := (List.length_eq_zero_iff.mp p.free_length).trans
      (List.length_eq_zero_iff.mp q.free_length).symm
    cases p
    cases q
    congr
  simpa only [Nat.card_eq_fintype_card (α := {q : Nat.Partition n // q ∈ Nat.Partition.countRestricted n 3}),
    Fintype.card_coe] using Nat.card_le_card_of_injective _ hinj

def packedFactor (B k c : ℕ) : ℕ :=
  let x := B^k
  if x = 1 then c+1 else (x^(c+1)-1)/(x-1)

def packedPoly (B : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (k,c)::ws => packedFactor B k c * packedPoly B ws

theorem packedFactor_eq (B k c : ℕ) (hB : 0 < B) :
    packedFactor B k c = (digitFactor k c).eval B := by
  rw [digitFactor, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_pow, Polynomial.eval_X]
  rw [Fin.sum_univ_eq_sum_range (fun a => B^(k*a))]
  simp only [pow_mul, packedFactor]
  split_ifs with h
  · simp [h]
  · exact (Nat.geomSum_eq (by have := Nat.pow_pos hB (n := k); omega) _).symm

theorem packedPoly_eq (B : ℕ) (hB : 0 < B) (ws : List (ℕ × ℕ)) :
    packedPoly B ws = (digitPoly ws).eval B := by
  induction ws with
  | nil => simp [packedPoly, digitPoly]
  | cons w ws ih =>
    cases w
    simp [packedPoly, digitPoly, Polynomial.eval_mul, packedFactor_eq _ _ _ hB, ih]

theorem coeff_le_eval_one (p : Polynomial ℕ) (n : ℕ) : p.coeff n ≤ p.eval 1 := by
  by_cases hn : n ≤ p.natDegree
  · rw [Polynomial.eval_eq_sum_range]
    simp only [one_pow, mul_one]
    exact Finset.single_le_sum (f := p.coeff) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hn)]

theorem readDigit (B : ℕ) (hB : 0 < B) (p : Polynomial ℕ)
    (h : ∀ i, p.coeff i < B) (n : ℕ) :
    p.eval B / B^n % B = p.coeff n := by
  have hdiv (q : Polynomial ℕ) :
      q.eval B = q.coeff 0 + (q.divX.eval B) * B := by
    have hh := congrArg (Polynomial.eval B) (Polynomial.X_mul_divX_add q)
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, mul_comm B, add_comm _ (q.coeff 0)] using hh.symm
  induction n generalizing p with
  | zero =>
    rw [pow_zero, Nat.div_one, hdiv p, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (h 0)]
  | succ n ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv p,
      Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (h 0), Nat.zero_add]
    rw [ih _ (fun i => by rw [Polynomial.coeff_divX]; exact h _), Polynomial.coeff_divX]

-- Evaluate at a base larger than every coefficient, then read the coefficient as a digit.
def packedBase : ℕ := 2^256

def calcProfile (N b j e c n : ℕ) : ℕ :=
  packedBase^b * packedPoly packedBase (profileSpecs N j e c) / packedBase^n % packedBase

theorem calcProfile_eq (N b j e c n : ℕ) (hn : n ≤ N)
    (h : packedPoly 1 (profileSpecs N j e c) < packedBase) :
    calcProfile N b j e c n = Nat.card (Profile n b j e c) := by
  rw [profile_card_coeff n N b j e c hn, calcProfile, packedPoly_eq _ (by decide)]
  have he : (X ^ b * digitPoly (profileSpecs N j e c)).eval packedBase =
      packedBase^b * (digitPoly (profileSpecs N j e c)).eval packedBase := by simp
  rw [← he]
  apply readDigit _ (by decide)
  intro i
  apply lt_of_le_of_lt (coeff_le_eval_one _ i)
  simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    one_mul, ← packedPoly_eq 1 (by decide)] using h

noncomputable def srcCard (n d j : ℕ) : ℕ := Nat.card (Profile n (d*d) j d 1)
noncomputable def dstCard (n d j : ℕ) : ℕ := Nat.card (Profile n (rectangle d) j (fence d) 2)

def smallSrc (N n d j : ℕ) : ℕ := calcProfile N (d*d) j d 1 n
def smallDst (N n d j : ℕ) : ℕ := calcProfile N (rectangle d) j (fence d) 2 n

def certifiedInputs (N d j : ℕ) : Bool :=
  decide (packedPoly 1 (profileSpecs N j d 1) < packedBase) &&
    decide (packedPoly 1 (profileSpecs N j (fence d) 2) < packedBase)

theorem smallCards (N n d j : ℕ) (h₀ : n ≤ N)
    (hc : certifiedInputs N d j = true) :
    smallSrc N n d j = srcCard n d j ∧ smallDst N n d j = dstCard n d j := by
  simp only [certifiedInputs, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨calcProfile_eq _ _ _ _ _ _ h₀ hc.1, calcProfile_eq _ _ _ _ _ _ h₀ hc.2⟩

def checkComparison (N lo len d j : ℕ) : Bool :=
  (List.range len).all (fun i => smallSrc N (lo+i) d j ≤ smallDst N (lo+i) d j)

theorem checkedComparison (N lo len d j n : ℕ)
    (h : (certifiedInputs N d j && checkComparison N lo len d j) = true)
    (hn₀ : lo ≤ n) (hn₁ : n < lo+len) (hn₂ : n ≤ N) :
    srcCard n d j ≤ dstCard n d j := by
  rw [Bool.and_eq_true] at h
  have he := smallCards N n d j hn₂ h.1
  have hh := h.2
  unfold checkComparison at hh
  have hh := List.all_eq_true.mp hh (n-lo) (List.mem_range.mpr (by omega))
  simpa only [decide_eq_true_eq, Nat.add_sub_of_le hn₀, he.1, he.2] using hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem certificate_first :
    (List.range 18).all (fun d => certifiedInputs 500 d 1 &&
      checkComparison 500 156 345 d 1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem certificate_middle :
    (List.range 18).all (fun d => (List.range (d+1)).all (fun j =>
      if j < 2 then true else
        certifiedInputs 172 d j && checkComparison 172 156 17 d j)) = true := by decide +kernel

theorem certificate_tail :
    (List.range 18).all (fun d => decide
      (d*d + specWeight (profileSpecs 0 0 d 1) ≤ 500 ∧
        rectangle d + specWeight (profileSpecs 0 0 (fence d) 2) ≤ 500)) = true := by decide +kernel

-- With one free digit the count stabilizes past the degree of the bounded factors.
theorem cutoff_first (d n : ℕ) (hd : d < 18) (hn : 156 ≤ n) :
    srcCard n d 1 ≤ dstCard n d 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hl : n ≤ 500
    · exact checkedComparison 500 156 345 d 1 n
        (List.all_eq_true.mp certificate_first _ (List.mem_range.mpr hd)) hn (by omega) hl
    · have ht := of_decide_eq_true (List.all_eq_true.mp certificate_tail _ (List.mem_range.mpr hd))
      have hs : srcCard n d 0 = 0 := profile_card_zero _ _ _ _ _ (by
        change d*d + specWeight (profileSpecs 0 0 d 1) < n
        omega)
      have hd₀ : dstCard n d 0 = 0 := profile_card_zero _ _ _ _ _ (by
        change rectangle d + specWeight (profileSpecs 0 0 (fence d) 2) < n
        omega)
      have hs₁ : srcCard n d 1 = srcCard n d 0 + srcCard (n-1) d 1 :=
        profile_card_step n (d*d) 0 d 1 (by omega)
      have hd₁ : dstCard n d 1 = dstCard n d 0 + dstCard (n-1) d 1 :=
        profile_card_step n (rectangle d) 0 (fence d) 2 (by omega)
      rw [hs₁, hd₁, hs, hd₀, Nat.zero_add, Nat.zero_add]
      exact ih (n-1) (by omega) (by omega)

-- Further free digits preserve the comparison by induction using the recurrence.
theorem cutoff_middle (d : ℕ) (hd : d < 18) (n : ℕ) (hn : 156 ≤ n)
    (j : ℕ) (hj₀ : 1 ≤ j) (hj₁ : j ≤ d) :
    srcCard n d j ≤ dstCard n d j := by
  induction n using Nat.strongRecOn generalizing j with
  | ind n ih =>
    induction j with
    | zero => omega
    | succ j ihj =>
      by_cases hj : j = 0
      · subst j
        exact cutoff_first d n hd hn
      by_cases hl : n ≤ 172
      · have hh := List.all_eq_true.mp
          (List.all_eq_true.mp certificate_middle _ (List.mem_range.mpr hd)) (j+1)
          (List.mem_range.mpr (by omega))
        simp only [if_neg (show ¬ j+1 < 2 by omega)] at hh
        exact checkedComparison 172 156 17 d (j+1) n hh hn (by omega) hl
      have hs : srcCard n d (j+1) = srcCard n d j + srcCard (n-(j+1)) d (j+1) :=
        profile_card_step n (d*d) j d 1 (by omega)
      have ht : dstCard n d (j+1) = dstCard n d j + dstCard (n-(j+1)) d (j+1) :=
        profile_card_step n (rectangle d) j (fence d) 2 (by omega)
      rw [hs, ht]
      exact Nat.add_le_add (ihj (by omega) (by omega))
        (ih (n-(j+1)) (by omega) (by omega) (j+1) (by omega) hj₁)

theorem cutoff_strict (n : ℕ) (hn : 156 ≤ n) :
    srcCard n 1 1 < dstCard n 1 1 := by
  have h₀ : srcCard 156 1 1 < dstCard 156 1 1 := by
    have h := smallCards 156 156 1 1 le_rfl (by decide +kernel)
    rw [← h.1, ← h.2]
    decide +kernel
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 156
    · simpa [h] using h₀
    have hs : srcCard n 1 0 = 0 := profile_card_zero _ _ _ _ _ (by
      change 2 < n
      omega)
    have ht : dstCard n 1 0 = 0 := profile_card_zero _ _ _ _ _ (by
      change 4 < n
      omega)
    have hs₁ : srcCard n 1 1 = srcCard n 1 0 + srcCard (n-1) 1 1 :=
      profile_card_step n 1 0 1 1 (by omega)
    have ht₁ : dstCard n 1 1 = dstCard n 1 0 + dstCard (n-1) 1 1 :=
      profile_card_step n 2 0 1 2 (by omega)
    rw [hs₁, ht₁, hs, ht, Nat.zero_add, Nat.zero_add]
    exact ih (n-1) (by omega) (by omega)

theorem sum_list_range (f : ℕ → ℕ) (k : ℕ) :
    ((List.range k).map f).sum = ∑ d ∈ Finset.range k, f d := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem srcFamily_le (n : ℕ) :
    Nat.card (GapData n) ≤ ∑ d ∈ Finset.range (n+1), srcCard n d d := by
  have h := Nat.card_le_card_of_injective _ (gapFamily_inj (n := n))
  rw [Nat.card_sigma] at h
  exact h.trans_eq (Fin.sum_univ_eq_sum_range (fun d => srcCard n d d) (n+1))

theorem dstFamily_le (n : ℕ) :
    (∑ d ∈ Finset.range (n+1), dstCard n d d) ≤ (Nat.Partition.countRestricted n 3).card := by
  have h := profile_families_le (n := n)
  rw [Nat.card_sigma] at h
  change (∑ d : Fin (n+1), dstCard n d d) ≤ _ at h
  rw [Fin.sum_univ_eq_sum_range (fun d => dstCard n d d) (n+1)] at h
  exact h

theorem src_empty (n d j : ℕ) (h : n < d*d) : srcCard n d j = 0 := by
  letI : IsEmpty (Profile n (d*d) j d 1) := ⟨fun p => by have := p.mass; omega⟩
  simp [srcCard]

theorem small_src_sum (n : ℕ) (hn : n ≤ 155) :
    (∑ d ∈ Finset.range (n+1), srcCard n d d) ≤
      ∑ d ∈ Finset.range 13, srcCard n d d := by
  by_cases hh : n+1 ≤ 13
  · exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hh)
  · refine le_of_eq (Finset.sum_subset (Finset.range_subset_range.mpr (by omega :
      13 ≤ n+1)) ?_).symm
    intro d hm hn'
    apply src_empty
    have h : 13 ≤ d := by simpa only [Finset.mem_range, not_lt] using hn'
    have := Nat.mul_le_mul h h
    omega

def finiteSrcBound : Bool :=
  (List.range 13).all (fun d => certifiedInputs 155 d d)

def finiteCmp : Bool :=
  (List.range 152).all (fun i =>
    ((List.range 13).map (fun d => smallSrc 155 (i+4) d d)).sum <
      calcProfile 155 0 0 155 2 (i+4))

theorem finiteSrcBound_checked : finiteSrcBound = true := by decide +kernel

theorem finiteDstBound_checked :
    packedPoly 1 (profileSpecs 155 0 155 2) < packedBase := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem finiteCmp_checked : finiteCmp = true := by decide +kernel

theorem cutoff_finite (n : ℕ) (hn : 3 < n) (hN : n ≤ 155) :
    Nat.card (GapData n) < (Nat.Partition.countRestricted n 3).card := by
  apply lt_of_le_of_lt ((srcFamily_le _).trans (small_src_sum _ hN))
  apply lt_of_lt_of_le _ (full_profiles_le n 155)
  have h₀ := List.all_eq_true.mp finiteCmp_checked (n-4) (List.mem_range.mpr (by omega))
  have h₁ := of_decide_eq_true h₀
  simp only [show n-4+4 = n by omega, sum_list_range] at h₁
  rw [calcProfile_eq 155 0 0 155 2 n hN finiteDstBound_checked] at h₁
  apply lt_of_eq_of_lt _ h₁
  apply Finset.sum_congr rfl
  intro d hd
  symm
  exact (smallCards 155 n d d hN
    (List.all_eq_true.mp finiteSrcBound_checked _ (List.mem_range.mpr (Finset.mem_range.mp hd)))).1

theorem cutoff_large (n : ℕ) (hn : 156 ≤ n) :
    Nat.card (GapData n) < (Nat.Partition.countRestricted n 3).card := by
  apply lt_of_le_of_lt (srcFamily_le n)
  apply lt_of_lt_of_le _ (dstFamily_le n)
  apply Finset.sum_lt_sum
  · intro d hd
    by_cases hD : 18 ≤ d
    · exact profile_large n d hD
    by_cases hd₀ : d = 0
    · subst d
      have hS : srcCard n 0 0 = 0 := profile_card_zero _ _ _ _ _ (by change 0 < n; omega)
      have hT : dstCard n 0 0 = 0 := profile_card_zero _ _ _ _ _ (by change 0 < n; omega)
      rw [hS, hT]
    · exact cutoff_middle d (by omega) n hn d (by omega) le_rfl
  · exact ⟨1, Finset.mem_range.mpr (by omega), cutoff_strict n hn⟩

theorem gaps_lt_bounded (n : ℕ) (hn : 3 < n) :
    Nat.card (GapData n) < (Nat.Partition.countRestricted n 3).card := by
  by_cases h : n ≤ 155
  · exact cutoff_finite n hn h
  · exact cutoff_large n (by omega)

end OMA.BasisRegular

theorem OMA.solution : type_of% @OMA.S_oeis_a350636.main := by
  intro n hn
  rw [OMA.BasisRegular.regular_eq_bounded]
  exact lt_of_le_of_lt (OMA.BasisRegular.basis_le_gaps n) (OMA.BasisRegular.gaps_lt_bounded n hn)
