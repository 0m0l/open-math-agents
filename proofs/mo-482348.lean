import OMAStatements.S_mo_482348
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.MvPolynomial.CommRing

open OMA.S_mo_482348
open scoped BigOperators

namespace OMA_Helpers

/-- Explicit sign assignment on the 27 empty rectangles of the 3×3 unknot grid. -/
def signFn (r : EmptyRect) : ℤ :=
  match r.src, r.c0, r.c1 with
  | 0, 0, 1 => -1 | 0, 1, 2 => -1 | 0, 2, 0 => -1
  | 1, 0, 1 => 1  | 1, 0, 2 => 1  | 1, 1, 0 => -1 | 1, 1, 2 => -1 | 1, 2, 0 => -1 | 1, 2, 1 => 1
  | 2, 0, 1 => -1 | 2, 0, 2 => 1  | 2, 1, 0 => 1  | 2, 1, 2 => 1  | 2, 2, 0 => -1 | 2, 2, 1 => -1
  | 3, 0, 1 => -1 | 3, 0, 2 => -1 | 3, 1, 0 => 1  | 3, 1, 2 => -1 | 3, 2, 0 => 1  | 3, 2, 1 => 1
  | 4, 0, 1 => 1  | 4, 1, 2 => 1  | 4, 2, 0 => 1
  | 5, 0, 1 => 1  | 5, 1, 2 => 1  | 5, 2, 0 => 1
  | _, _, _ => 1

/-- Raw sign lookup on `(src, c0, c1)` without `EmptyRect` proof fields. -/
def signRaw (s : Fin 6) (c0 c1 : Fin 3) : ℤ :=
  match s, c0, c1 with
  | 0, 0, 1 => -1 | 0, 1, 2 => -1 | 0, 2, 0 => -1
  | 1, 0, 1 => 1  | 1, 0, 2 => 1  | 1, 1, 0 => -1 | 1, 1, 2 => -1 | 1, 2, 0 => -1 | 1, 2, 1 => 1
  | 2, 0, 1 => -1 | 2, 0, 2 => 1  | 2, 1, 0 => 1  | 2, 1, 2 => 1  | 2, 2, 0 => -1 | 2, 2, 1 => -1
  | 3, 0, 1 => -1 | 3, 0, 2 => -1 | 3, 1, 0 => 1  | 3, 1, 2 => -1 | 3, 2, 0 => 1  | 3, 2, 1 => 1
  | 4, 0, 1 => 1  | 4, 1, 2 => 1  | 4, 2, 0 => 1
  | 5, 0, 1 => 1  | 5, 1, 2 => 1  | 5, 2, 0 => 1
  | _, _, _ => 1

private lemma signFn_eq_raw (r : EmptyRect) : signFn r = signRaw r.src r.c0 r.c1 := by
  rfl

/-- Target state on raw `(src, c0, c1)`. -/
def dstRaw (s : Fin 6) (c0 c1 : Fin 3) : Fin 6 :=
  if c0 = 0 ∧ c1 = 1 ∨ c0 = 1 ∧ c1 = 0 then
    match s with
    | 0 => 1 | 1 => 0 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2
  else if c0 = 1 ∧ c1 = 2 ∨ c0 = 2 ∧ c1 = 1 then
    match s with
    | 0 => 2 | 1 => 4 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 3
  else
    match s with
    | 0 => 3 | 1 => 5 | 2 => 4 | 3 => 0 | 4 => 2 | 5 => 1

private lemma rectDst_eq_raw (r : EmptyRect) : rectDst r = dstRaw r.src r.c0 r.c1 := by
  rfl

/-- Raw cell membership. -/
def inRectRaw (s : Fin 6) (c0 c1 : Fin 3) (cell : Fin 3 × Fin 3) : Bool :=
  inCyc c0 c1 cell.1 && inCyc (gridState s c0) (gridState s c1) cell.2

private lemma inRect_eq_raw (r : EmptyRect) (p : Fin 3 × Fin 3) :
    inRect r p = inRectRaw r.src r.c0 r.c1 p := by
  rfl

/-- Explicit list of all 27 empty rectangle triples `(src, c0, c1)`. -/
def rectData : List (Fin 6 × Fin 3 × Fin 3) :=
  [(0,0,1), (0,1,2), (0,2,0),
   (1,0,1), (1,0,2), (1,1,0), (1,1,2), (1,2,0), (1,2,1),
   (2,0,1), (2,0,2), (2,1,0), (2,1,2), (2,2,0), (2,2,1),
   (3,0,1), (3,0,2), (3,1,0), (3,1,2), (3,2,0), (3,2,1),
   (4,0,1), (4,1,2), (4,2,0),
   (5,0,1), (5,1,2), (5,2,0)]

private lemma mem_rectData (r : EmptyRect) : (r.src, r.c0, r.c1) ∈ rectData := by
  obtain ⟨src, c0, c1, h⟩ := r
  fin_cases src <;> fin_cases c0 <;> fin_cases c1 <;>
    (dsimp only at *; first | decide | exact absurd h (by decide))

private lemma mem_allEmptyRects (r : EmptyRect) : r ∈ allEmptyRects := by
  obtain ⟨src, c0, c1, h⟩ := r
  simp only [allEmptyRects, List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨src, c0, c1, by simp [h]⟩

/-- Base-4 encoded 3×3 multiplicity mask (cells ordered lexicographically). -/
def rectMaskRaw (s : Fin 6) (c0 c1 : Fin 3) : ℕ :=
  (if inRectRaw s c0 c1 (0, 0) then 1 else 0) +
  4 * (if inRectRaw s c0 c1 (0, 1) then 1 else 0) +
  16 * (if inRectRaw s c0 c1 (0, 2) then 1 else 0) +
  64 * (if inRectRaw s c0 c1 (1, 0) then 1 else 0) +
  256 * (if inRectRaw s c0 c1 (1, 1) then 1 else 0) +
  1024 * (if inRectRaw s c0 c1 (1, 2) then 1 else 0) +
  4096 * (if inRectRaw s c0 c1 (2, 0) then 1 else 0) +
  16384 * (if inRectRaw s c0 c1 (2, 1) then 1 else 0) +
  65536 * (if inRectRaw s c0 c1 (2, 2) then 1 else 0)

def domainMask (r1 r2 : EmptyRect) : ℕ :=
  rectMaskRaw r1.src r1.c0 r1.c1 + rectMaskRaw r2.src r2.c0 r2.c1

private lemma domainMask_congr {r1 r2 r1' r2' : EmptyRect}
    (hdom : ∀ p : Fin 3 × Fin 3, domainMult r1 r2 p = domainMult r1' r2' p) :
    domainMask r1 r2 = domainMask r1' r2' := by
  have h (p : Fin 3 × Fin 3) :
      (if inRect r1 p then 1 else 0) + (if inRect r2 p then 1 else 0) =
      (if inRect r1' p then 1 else 0) + (if inRect r2' p then 1 else 0) := hdom p
  have h00 := h (0, 0); have h01 := h (0, 1); have h02 := h (0, 2)
  have h10 := h (1, 0); have h11 := h (1, 1); have h12 := h (1, 2)
  have h20 := h (2, 0); have h21 := h (2, 1); have h22 := h (2, 2)
  simp only [domainMask, rectMaskRaw, ← inRect_eq_raw]
  omega

/-- Precomputed tuples `(src, c0, c1, dst, mask, sign)` for the 27 empty rectangles. -/
abbrev RectTuple := Fin 6 × Fin 3 × Fin 3 × Fin 6 × ℕ × ℤ

private def rectTuples : List RectTuple :=
  rectData.map fun (s, c0, c1) =>
    (s, c0, c1, dstRaw s c0 c1, rectMaskRaw s c0 c1, signRaw s c0 c1)

private def pairsFor (s d : Fin 6) : List (ℕ × ℤ × Fin 3 × Fin 3 × Fin 6 × Fin 3 × Fin 3) :=
  (rectTuples.filter fun t => t.1 == s).flatMap fun ⟨_, c0, c1, m1, k1, sg1⟩ =>
    (rectTuples.filter fun u => u.1 == m1 && u.2.2.2.1 == d).map fun ⟨s2, c0', c1', _, k2, sg2⟩ =>
      (k1 + k2, sg1 * sg2, c0, c1, s2, c0', c1')

private def checkPairList : List (ℕ × ℤ × Fin 3 × Fin 3 × Fin 6 × Fin 3 × Fin 3) → Bool
  | [] => true
  | (k, sg, _, _, _, _, _) :: rest =>
    (rest.all fun (k', sg', _, _, _, _, _) => !(k == k') || (sg == -sg')) && checkPairList rest

private def checkAltDecomp : Bool :=
  (List.finRange 6).all fun s =>
    (List.finRange 6).all fun d =>
      (s == d) || checkPairList (pairsFor s d)

private def checkAnnuli : Bool :=
  rectTuples.all fun ⟨s1, c0, c1, d1, k1, sg1⟩ =>
    (rectTuples.filter fun u => u.1 == d1 && u.2.2.2.1 == s1).all fun ⟨_, _, _, _, k2, sg2⟩ =>
      let m := k1 + k2
      -- Vertical annulus masks: col 0 = 1+4+16 = 21, col 1 = 64+256+1024 = 1344, col 2 = 4096+16384+65536 = 86016
      (!(m == 21 || m == 1344 || m == 86016) || (sg1 * sg2 == -1)) &&
      -- Horizontal annulus masks: row 0 = 1+64+4096 = 4161, row 1 = 4+256+16384 = 16644, row 2 = 16+1024+65536 = 66576
      (!(m == 4161 || m == 16644 || m == 66576) || (sg1 * sg2 == 1))

private lemma mem_rectTuples (r : EmptyRect) :
    (r.src, r.c0, r.c1, rectDst r, rectMaskRaw r.src r.c0 r.c1, signFn r) ∈ rectTuples := by
  simp only [rectTuples, List.mem_map]
  exact ⟨(r.src, r.c0, r.c1), mem_rectData r, rfl⟩

private lemma mem_pairsFor {r1 r2 : EmptyRect} (h12 : rectDst r1 = r2.src) :
    (domainMask r1 r2, signFn r1 * signFn r2, r1.c0, r1.c1, r2.src, r2.c0, r2.c1) ∈
      pairsFor r1.src (rectDst r2) := by
  simp only [pairsFor, List.mem_flatMap, List.mem_map, List.mem_filter,
             Bool.and_eq_true, beq_iff_eq]
  exact ⟨(r1.src, r1.c0, r1.c1, rectDst r1, rectMaskRaw r1.src r1.c0 r1.c1, signFn r1),
         ⟨mem_rectTuples r1, rfl⟩,
         (r2.src, r2.c0, r2.c1, rectDst r2, rectMaskRaw r2.src r2.c0 r2.c1, signFn r2),
         ⟨mem_rectTuples r2, h12.symm, rfl⟩,
         rfl⟩

private lemma checkPairList_opp {ps : List (ℕ × ℤ × Fin 3 × Fin 3 × Fin 6 × Fin 3 × Fin 3)}
    (h : checkPairList ps = true)
    {k : ℕ} {sg sg' : ℤ} {x y : Fin 3 × Fin 3 × Fin 6 × Fin 3 × Fin 3}
    (hp : (k, sg, x) ∈ ps) (hq : (k, sg', y) ∈ ps) (hne : x ≠ y) :
    sg = -sg' := by
  induction ps with
  | nil => cases hp
  | cons hd tl ih =>
    rcases hd with ⟨kh, sgh, z⟩
    simp only [checkPairList, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
               Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
    cases hp with
    | head =>
      cases hq with
      | head => exact (hne rfl).elim
      | tail _ hq => exact (h.1 (k, sg', y) hq).resolve_left (fun he => he rfl)
    | tail _ hp =>
      cases hq with
      | head =>
        have h' := (h.1 (k, sg, x) hp).resolve_left (fun he => he rfl)
        dsimp only at h'
        omega
      | tail _ hq => exact ih h.2 hp hq

private lemma checkSignsPM_true :
    (rectData.all fun (s, _c0, _c1) => decide (signRaw s _c0 _c1 = 1 ∨ signRaw s _c0 _c1 = -1)) = true := by
  decide

private lemma checkAltDecomp_true : checkAltDecomp = true := by decide
private lemma checkAnnuli_true : checkAnnuli = true := by decide

private lemma checkVertMasks_true :
    (rectTuples.all fun ⟨s1, c0, c1, d1, k1, _⟩ =>
      (rectTuples.filter fun u => u.1 == d1 && u.2.2.2.1 == s1).all fun ⟨s2, c0', c1', _, k2, _⟩ =>
        !((List.finRange 3).all fun c =>
          (List.finRange 3).all fun r =>
            !(inRectRaw s1 c0 c1 (c, r) || inRectRaw s2 c0' c1' (c, r)) || (c == c0)) ||
        ((k1 + k2 == 21) || (k1 + k2 == 1344) || (k1 + k2 == 86016))) = true := by decide

private lemma checkHorizMasks_true :
    (rectTuples.all fun ⟨s1, c0, c1, d1, k1, _⟩ =>
      (rectTuples.filter fun u => u.1 == d1 && u.2.2.2.1 == s1).all fun ⟨s2, c0', c1', _, k2, _⟩ =>
        !((List.finRange 3).all fun c =>
          (List.finRange 3).all fun r =>
            !(inRectRaw s1 c0 c1 (c, r) || inRectRaw s2 c0' c1' (c, r)) || (r == gridState s1 c0)) ||
        ((k1 + k2 == 4161) || (k1 + k2 == 16644) || (k1 + k2 == 66576))) = true := by decide

private lemma empty_rect_pair_ext {r1 r2 r1' r2' : EmptyRect}
    (hs : r1.src = r1'.src) (hp : (r1.c0, r1.c1, r2.src, r2.c0, r2.c1) = (r1'.c0, r1'.c1, r2'.src, r2'.c0, r2'.c1)) :
    (r1, r2) = (r1', r2') := by
  cases r1; cases r2; cases r1'; cases r2'
  simp only [Prod.mk.injEq] at hp
  rcases hp with ⟨hc0, hc1, hs2, hc0', hc1'⟩
  subst hs; subst hc0; subst hc1; subst hs2; subst hc0'; subst hc1'
  rfl

private lemma signFn_assignment : SignAssignment signFn := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    have h := List.all_eq_true.mp checkSignsPM_true (r.src, r.c0, r.c1) (mem_rectData r)
    exact of_decide_eq_true h
  · intro r1 r2 r1' r2' h12 h12' hsrc hdst hne hpair hdom
    have hmask : domainMask r1 r2 = domainMask r1' r2' := domainMask_congr hdom
    have hp := mem_pairsFor h12
    have hq := mem_pairsFor h12'
    rw [← hsrc, ← hdst, ← hmask] at hq
    have hs := List.all_eq_true.mp checkAltDecomp_true r1.src (List.mem_finRange _)
    have hd := List.all_eq_true.mp hs (rectDst r2) (List.mem_finRange _)
    simp only [Bool.or_eq_true, beq_iff_eq] at hd
    have hcl := hd.resolve_left hne
    have hne_tup : (r1.c0, r1.c1, r2.src, r2.c0, r2.c1) ≠ (r1'.c0, r1'.c1, r2'.src, r2'.c0, r2'.c1) :=
      fun heq => hpair (empty_rect_pair_ext hsrc heq)
    exact checkPairList_opp hcl hp hq hne_tup
  · intro r1 r2 ⟨h12, h21, _, hcol⟩
    have h1 := List.all_eq_true.mp checkAnnuli_true
      (r1.src, r1.c0, r1.c1, rectDst r1, rectMaskRaw r1.src r1.c0 r1.c1, signFn r1) (mem_rectTuples r1)
    have h2 := List.all_eq_true.mp h1
      (r2.src, r2.c0, r2.c1, rectDst r2, rectMaskRaw r2.src r2.c0 r2.c1, signFn r2)
      (List.mem_filter.mpr ⟨mem_rectTuples r2, by simp [h12, h21]⟩)
    have hh1 := List.all_eq_true.mp checkVertMasks_true
      (r1.src, r1.c0, r1.c1, rectDst r1, rectMaskRaw r1.src r1.c0 r1.c1, signFn r1) (mem_rectTuples r1)
    have hh2 := List.all_eq_true.mp hh1
      (r2.src, r2.c0, r2.c1, rectDst r2, rectMaskRaw r2.src r2.c0 r2.c1, signFn r2)
      (List.mem_filter.mpr ⟨mem_rectTuples r2, by simp [h12, h21]⟩)
    have hcol_all : ((List.finRange 3).all fun c =>
      (List.finRange 3).all fun r =>
        !(inRectRaw r1.src r1.c0 r1.c1 (c, r) || inRectRaw r2.src r2.c0 r2.c1 (c, r)) ||
        (c == r1.c0)) = true := by
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      intro c _ r _
      cases h1r : inRect r1 (c, r) <;> cases h2r : inRect r2 (c, r)
      · left; simp [← inRect_eq_raw, h1r, h2r]
      · right; exact hcol (c, r) (by simp [domainMult, h1r, h2r])
      · right; exact hcol (c, r) (by simp [domainMult, h1r, h2r])
      · right; exact hcol (c, r) (by simp [domainMult, h1r, h2r])
    simp only [hcol_all, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hh2
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
    have hv := h2.1
    rcases hh2 with (h | h) | h <;> (rw [h] at hv; simp at hv; exact hv)
  · intro r1 r2 ⟨h12, h21, _, hrow⟩
    have h1 := List.all_eq_true.mp checkAnnuli_true
      (r1.src, r1.c0, r1.c1, rectDst r1, rectMaskRaw r1.src r1.c0 r1.c1, signFn r1) (mem_rectTuples r1)
    have h2 := List.all_eq_true.mp h1
      (r2.src, r2.c0, r2.c1, rectDst r2, rectMaskRaw r2.src r2.c0 r2.c1, signFn r2)
      (List.mem_filter.mpr ⟨mem_rectTuples r2, by simp [h12, h21]⟩)
    have hh1 := List.all_eq_true.mp checkHorizMasks_true
      (r1.src, r1.c0, r1.c1, rectDst r1, rectMaskRaw r1.src r1.c0 r1.c1, signFn r1) (mem_rectTuples r1)
    have hh2 := List.all_eq_true.mp hh1
      (r2.src, r2.c0, r2.c1, rectDst r2, rectMaskRaw r2.src r2.c0 r2.c1, signFn r2)
      (List.mem_filter.mpr ⟨mem_rectTuples r2, by simp [h12, h21]⟩)
    have hrow_all : ((List.finRange 3).all fun c =>
      (List.finRange 3).all fun r =>
        !(inRectRaw r1.src r1.c0 r1.c1 (c, r) || inRectRaw r2.src r2.c0 r2.c1 (c, r)) ||
        (r == gridState r1.src r1.c0)) = true := by
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      intro c _ r _
      cases h1r : inRect r1 (c, r) <;> cases h2r : inRect r2 (c, r)
      · left; simp [← inRect_eq_raw, h1r, h2r]
      · right; exact hrow (c, r) (by simp [domainMult, h1r, h2r])
      · right; exact hrow (c, r) (by simp [domainMult, h1r, h2r])
      · right; exact hrow (c, r) (by simp [domainMult, h1r, h2r])
    simp only [hrow_all, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hh2
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
    have hh := h2.2
    rcases hh2 with (h | h) | h <;> (rw [h] at hh; simp at hh; exact hh)

private lemma allEmptyRects_triples :
    allEmptyRects.map (fun r => (r.src, r.c0, r.c1)) = rectData := by
  have h : (allEmptyRects.map fun r => (r.src, r.c0, r.c1)) = rectData := by decide
  exact h

private lemma gridDiff_eq_rectData (c : Chain) (dst : Fin 6) :
    gridDiff signFn c dst =
      (rectData.map fun (s, c0, c1) =>
        if dstRaw s c0 c1 = dst ∧
           (!inRectRaw s c0 c1 (XMark 0) && !inRectRaw s c0 c1 (XMark 1) &&
            !inRectRaw s c0 c1 (XMark 2) && !inRectRaw s c0 c1 (OMark 0)) = true then
          MvPolynomial.C (signRaw s c0 c1) *
            ((if inRectRaw s c0 c1 (OMark 1) then U else 1) *
             (if inRectRaw s c0 c1 (OMark 2) then V else 1)) * c s
        else 0).sum := by
  change (allEmptyRects.map fun r =>
    if rectDst r = dst ∧ isAllowed r = true then
      MvPolynomial.C (signFn r) * rectWeight r * c r.src
    else 0).sum = _
  rw [← allEmptyRects_triples, List.map_map]
  rfl

private def allowedPred (dst : Fin 6) (t : Fin 6 × Fin 3 × Fin 3) : Bool :=
  (dstRaw t.1 t.2.1 t.2.2 == dst) &&
  !inRectRaw t.1 t.2.1 t.2.2 (XMark 0) && !inRectRaw t.1 t.2.1 t.2.2 (XMark 1) &&
  !inRectRaw t.1 t.2.1 t.2.2 (XMark 2) && !inRectRaw t.1 t.2.1 t.2.2 (OMark 0)

private lemma sum_map_ite_filter {α : Type*} (l : List α) (p : α → Bool) (f : α → Coeff) :
    (l.map fun x => if p x = true then f x else 0).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hp : p x <;> simp [ih]

private lemma allowedFor_0 : rectData.filter (allowedPred 0) = [] := by decide
private lemma allowedFor_1 : rectData.filter (allowedPred 1) = [(5, 2, 0)] := by decide
private lemma allowedFor_2 : rectData.filter (allowedPred 2) = [(0, 1, 2), (5, 0, 1)] := by decide
private lemma allowedFor_3 : rectData.filter (allowedPred 3) = [(0, 2, 0), (5, 1, 2)] := by decide
private lemma allowedFor_4 :
    rectData.filter (allowedPred 4) = [(1, 1, 2), (1, 2, 1), (2, 2, 0), (3, 1, 0)] := by decide
private lemma allowedFor_5 : rectData.filter (allowedPred 5) = [] := by decide

private lemma gridDiff_apply (c : Chain) :
    gridDiff signFn c = ![
      0,
      c 5,
      c 5 - U * c 0,
      c 5 - V * c 0,
      (V - U) * c 1 - V * c 2 + U * c 3,
      0
    ] := by
  funext dst
  rw [gridDiff_eq_rectData]
  have hpred : ∀ t : Fin 6 × Fin 3 × Fin 3,
      (dstRaw t.1 t.2.1 t.2.2 = dst ∧
        (!inRectRaw t.1 t.2.1 t.2.2 (XMark 0) && !inRectRaw t.1 t.2.1 t.2.2 (XMark 1) &&
         !inRectRaw t.1 t.2.1 t.2.2 (XMark 2) && !inRectRaw t.1 t.2.1 t.2.2 (OMark 0)) = true) ↔
      allowedPred dst t = true := by
    intro t
    simp [allowedPred, Bool.and_eq_true, beq_iff_eq, and_assoc]
  have heq : (rectData.map fun (s, c0, c1) =>
      if dstRaw s c0 c1 = dst ∧
         (!inRectRaw s c0 c1 (XMark 0) && !inRectRaw s c0 c1 (XMark 1) &&
          !inRectRaw s c0 c1 (XMark 2) && !inRectRaw s c0 c1 (OMark 0)) = true then
        MvPolynomial.C (signRaw s c0 c1) *
          ((if inRectRaw s c0 c1 (OMark 1) then U else 1) *
           (if inRectRaw s c0 c1 (OMark 2) then V else 1)) * c s
      else 0).sum =
      ((rectData.filter (allowedPred dst)).map fun (s, c0, c1) =>
        MvPolynomial.C (signRaw s c0 c1) *
          ((if inRectRaw s c0 c1 (OMark 1) then U else 1) *
           (if inRectRaw s c0 c1 (OMark 2) then V else 1)) * c s).sum := by
    rw [← sum_map_ite_filter]
    congr 1
    refine List.map_congr_left fun ⟨s, c0, c1⟩ _ => ?_
    simp only [hpred (s, c0, c1)]
  rw [heq]
  fin_cases dst
  · change ((rectData.filter (allowedPred 0)).map _).sum = 0
    rw [allowedFor_0]; simp
  · change ((rectData.filter (allowedPred 1)).map _).sum = c 5
    rw [allowedFor_1]; simp [signRaw, inRectRaw, inCyc, gridState, OMark]
  · change ((rectData.filter (allowedPred 2)).map _).sum = c 5 - U * c 0
    rw [allowedFor_2]; simp [signRaw, inRectRaw, inCyc, gridState, OMark]; ring
  · change ((rectData.filter (allowedPred 3)).map _).sum = c 5 - V * c 0
    rw [allowedFor_3]; simp [signRaw, inRectRaw, inCyc, gridState, OMark]; ring
  · change ((rectData.filter (allowedPred 4)).map _).sum = (V - U) * c 1 - V * c 2 + U * c 3
    rw [allowedFor_4]; simp [signRaw, inRectRaw, inCyc, gridState, OMark]; ring
  · change ((rectData.filter (allowedPred 5)).map _).sum = 0
    rw [allowedFor_5]; simp

private lemma coeff_mul_X (p : Coeff) (i : Fin 2) (m : Fin 2 →₀ ℕ) :
    MvPolynomial.coeff m (p * MvPolynomial.X i) =
      if m i = 0 then 0 else MvPolynomial.coeff (m - Finsupp.single i 1) p := by
  rw [mul_comm, MvPolynomial.coeff_X_mul']
  by_cases h : m i = 0
  · simp [h]
  · simp [h, Finsupp.mem_support_iff]

private lemma X_ne_zero (i : Fin 2) : (MvPolynomial.X i : Coeff) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.coeff (Finsupp.single i 1)) h
  simp [MvPolynomial.coeff_X] at this

private lemma uv_syzygy (a b : Coeff) (h : a * U + b * V = 0) :
    ∃ q : Coeff, a = -q * V ∧ b = q * U := by
  have hb0 : ∀ m ∈ b.support, m 0 ≠ 0 := by
    intro m hm h0
    let m' : Fin 2 →₀ ℕ := m + Finsupp.single (1 : Fin 2) 1
    have hcoeff := congrArg (MvPolynomial.coeff m') h
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_zero,
        show U = MvPolynomial.X 0 from rfl, show V = MvPolynomial.X 1 from rfl,
        coeff_mul_X, coeff_mul_X] at hcoeff
    have hpos0 : m' 0 = 0 := by simp [m', h0]
    have hpos1 : m' 1 ≠ 0 := by simp [m']
    have hsub : m' - Finsupp.single (1 : Fin 2) 1 = m := add_tsub_cancel_right m _
    rw [if_pos hpos0, if_neg hpos1, zero_add, hsub] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hm hcoeff
  let q : Coeff := ∑ m ∈ b.support, MvPolynomial.monomial (m - Finsupp.single 0 1) (MvPolynomial.coeff m b)
  have hqU : q * U = b := by
    have hsum : q * U = ∑ m ∈ b.support, MvPolynomial.monomial m (MvPolynomial.coeff m b) := by
      simp only [q, Finset.sum_mul, U, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      refine Finset.sum_congr rfl fun m hm => ?_
      congr 2
      ext j
      by_cases hj : j = 0
      · subst j
        have := hb0 m hm
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply,
                   Finsupp.single_eq_same]
        omega
      · simp [Finsupp.single_eq_of_ne hj]
    rw [hsum]
    exact (MvPolynomial.as_sum b).symm
  refine ⟨q, ?_, hqU.symm⟩
  have hU : (a + q * V) * U = 0 := by
    calc (a + q * V) * U = a * U + (q * U) * V := by ring
      _ = a * U + b * V := by rw [hqU]
      _ = 0 := h
  have hzero : a + q * V = 0 := (mul_eq_zero.mp hU).resolve_right (X_ne_zero 0)
  have : a = -(q * V) := eq_neg_of_add_eq_zero_left hzero
  simpa [neg_mul] using this

private lemma split_const (p : Coeff) :
    ∃ p1 p2 : Coeff, p - MvPolynomial.C (MvPolynomial.constantCoeff p) = p1 * U + p2 * V := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p1, p2, hp⟩ := hp
    obtain ⟨q1, q2, hq⟩ := hq
    refine ⟨p1 + q1, p2 + q2, ?_⟩
    rw [map_add, map_add]
    calc p + q - (MvPolynomial.C (MvPolynomial.constantCoeff p) + MvPolynomial.C (MvPolynomial.constantCoeff q))
        = (p - MvPolynomial.C (MvPolynomial.constantCoeff p)) +
          (q - MvPolynomial.C (MvPolynomial.constantCoeff q)) := by ring
      _ = (p1 * U + p2 * V) + (q1 * U + q2 * V) := by rw [hp, hq]
      _ = (p1 + q1) * U + (p2 + q2) * V := by ring
  | monomial m r =>
    by_cases hm : m = 0
    · subst hm
      refine ⟨0, 0, ?_⟩
      simp [MvPolynomial.monomial_zero']
    · by_cases h0 : m 0 ≠ 0
      · refine ⟨MvPolynomial.monomial (m - Finsupp.single 0 1) r, 0, ?_⟩
        rw [MvPolynomial.constantCoeff_monomial, if_neg hm, map_zero, sub_zero, zero_mul, add_zero,
            U, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
        congr 2
        ext j
        by_cases hj : j = 0
        · subst j
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply,
                     Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne hj]
      · push Not at h0
        have h1 : m 1 ≠ 0 := by
          intro h1
          apply hm
          ext j
          fin_cases j <;> assumption
        refine ⟨0, MvPolynomial.monomial (m - Finsupp.single 1 1) r, ?_⟩
        rw [MvPolynomial.constantCoeff_monomial, if_neg hm, map_zero, sub_zero, zero_mul, zero_add,
            V, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
        congr 2
        ext j
        by_cases hj : j = 1
        · subst j
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply,
                     Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne hj]

private lemma boundary_witness (c : Chain) (hc : gridDiff signFn c = 0) :
    ∃ b : Chain, c = gridDiff signFn b +
      Pi.single (M := fun _ : Fin 6 => Coeff) 4
        (MvPolynomial.C (MvPolynomial.constantCoeff (c 4))) := by
  have h5 : c 5 = 0 := by
    have := congrFun hc 1
    simpa [gridDiff_apply] using this
  have h0 : c 0 = 0 := by
    have := congrFun hc 2
    simp only [gridDiff_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
               h5, zero_sub, Pi.zero_apply, neg_eq_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (X_ne_zero 0)
  have h4 : (c 3 - c 1) * U + (c 1 - c 2) * V = 0 := by
    have := congrFun hc 4
    simp only [gridDiff_apply, Pi.zero_apply] at this
    calc (c 3 - c 1) * U + (c 1 - c 2) * V
        = (V - U) * c 1 - V * c 2 + U * c 3 := by ring
      _ = 0 := this
  obtain ⟨q, hq3, hq2⟩ := uv_syzygy (c 3 - c 1) (c 1 - c 2) h4
  obtain ⟨p1, p2, hp⟩ := split_const (c 4)
  refine ⟨![q, 0, -p2, p1, 0, c 1], ?_⟩
  funext dst
  fin_cases dst
  · simp [gridDiff_apply, h0]
  · simp [gridDiff_apply]
  · simp [gridDiff_apply]
    have : c 2 = c 1 - q * U := by
      have hsub := congrArg (fun x => c 1 - x) hq2
      ring_nf at hsub ⊢
      exact hsub
    rw [this]; ring
  · simp [gridDiff_apply]
    have : c 3 = c 1 - q * V := by
      have hsub := congrArg (fun x => c 1 + x) hq3
      ring_nf at hsub ⊢
      exact hsub
    rw [this]; ring
  · simp only [gridDiff_apply, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
               Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    calc c 4 = (c 4 - MvPolynomial.C (MvPolynomial.constantCoeff (c 4))) +
               MvPolynomial.C (MvPolynomial.constantCoeff (c 4)) := by ring
      _ = p1 * U + p2 * V + MvPolynomial.C (MvPolynomial.constantCoeff (c 4)) := by rw [hp]
      _ = (V - U) * 0 - V * -p2 + U * p1 + MvPolynomial.C (MvPolynomial.constantCoeff (c 4)) := by ring
  · simp [gridDiff_apply, h5]

private lemma allowed_gradings (r : EmptyRect) (hr : isAllowed r = true) :
    maslovO r.src - maslovO (rectDst r) =
      1 - 2 * ((if inRect r (OMark 1) then 1 else 0) +
               (if inRect r (OMark 2) then 1 else 0)) ∧
    alex r.src - alex (rectDst r) =
      -((if inRect r (OMark 1) then 1 else 0) +
        (if inRect r (OMark 2) then 1 else 0)) := by
  have hcheck : (rectData.all fun (s, c0, c1) =>
      !(!inRectRaw s c0 c1 (XMark 0) && !inRectRaw s c0 c1 (XMark 1) &&
        !inRectRaw s c0 c1 (XMark 2) && !inRectRaw s c0 c1 (OMark 0)) || decide (
        maslovO s - maslovO (dstRaw s c0 c1) =
          1 - 2 * ((if inRectRaw s c0 c1 (OMark 1) then 1 else 0) +
                   (if inRectRaw s c0 c1 (OMark 2) then 1 else 0)) ∧
        alex s - alex (dstRaw s c0 c1) =
          -((if inRectRaw s c0 c1 (OMark 1) then 1 else 0) +
            (if inRectRaw s c0 c1 (OMark 2) then 1 else 0)))) = true := by decide
  have h := List.all_eq_true.mp hcheck (r.src, r.c0, r.c1) (mem_rectData r)
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
  have hall : (!inRectRaw r.src r.c0 r.c1 (XMark 0) && !inRectRaw r.src r.c0 r.c1 (XMark 1) &&
      !inRectRaw r.src r.c0 r.c1 (XMark 2) && !inRectRaw r.src r.c0 r.c1 (OMark 0)) = true := hr
  simp only [hall] at h
  exact of_decide_eq_true (h.resolve_left (by simp))

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_482348.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, signFn, signFn_assignment, ?_, ?_, allowed_gradings, ?_, ?_,
          boundary_witness, ?_⟩
  · dsimp only [isSingleCircuit]
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    exact ⟨fun a b h => by fin_cases a <;> fin_cases b <;> simp_all,
           fun y => ⟨y - 1, by fin_cases y <;> decide⟩⟩
  · dsimp only [noInteriorCrossings]
    decide
  · decide
  · intro σ
    have hcheck : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        ∃ i : Fin 6, gridState i 0 = a ∧ gridState i 1 = b ∧ gridState i 2 = c := by decide
    obtain ⟨i, h0, h1, h2⟩ := hcheck (σ 0) (σ 1) (σ 2)
      (fun h => absurd (σ.injective h) (by decide))
      (fun h => absurd (σ.injective h) (by decide))
      (fun h => absurd (σ.injective h) (by decide))
    refine ⟨i, fun k => ?_⟩
    fin_cases k <;> assumption
  · decide
  · decide
  · intro hd
    have h := congrFun (congrArg (fun f => f (Pi.single (M := fun _ : Fin 6 => Coeff) 5 1)) hd) 1
    simp [gridDiff_apply] at h
  · apply LinearMap.ext
    intro c
    funext dst
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, gridDiff_apply]
    fin_cases dst
    · simp
    · simp
    · simp
    · simp
    · simp; ring
    · simp
  · funext dst
    fin_cases dst <;> simp [gridDiff_apply]
  · intro b
    simp [gridDiff_apply, U, V]
  · let d := gridDiff signFn
    let Z := LinearMap.ker d
    let B : Submodule Coeff Z := (LinearMap.range d).comap Z.subtype
    let φ : Z →+ ℤ :=
      { toFun := fun c => MvPolynomial.constantCoeff (c.1 4)
        map_zero' := by simp
        map_add' := fun x y => by simp }
    have hφB : ∀ z ∈ B, φ z = 0 := by
      rintro ⟨c, hc⟩ ⟨b, hb⟩
      change MvPolynomial.constantCoeff (c 4) = 0
      change d b = c at hb
      rw [← hb]
      simp [d, gridDiff_apply, U, V]
    let ψ : (Z ⧸ B) →+ ℤ := QuotientAddGroup.lift B.toAddSubgroup φ hφB
    refine ⟨AddEquiv.ofBijective ψ ⟨?_, ?_⟩⟩
    · rw [injective_iff_map_eq_zero]
      intro x hx
      induction x using Quotient.inductionOn with
      | _ z =>
        change MvPolynomial.constantCoeff (z.1 4) = 0 at hx
        obtain ⟨b, hb⟩ := boundary_witness z.1 z.2
        simp only [hx, map_zero, Pi.single_zero, add_zero] at hb
        exact (QuotientAddGroup.eq_zero_iff z).mpr ⟨b, hb.symm⟩
    · intro k
      have he4 : d (Pi.single (M := fun _ : Fin 6 => Coeff) 4 (MvPolynomial.C k)) = 0 := by
        funext dst
        fin_cases dst <;> simp [d, gridDiff_apply]
      refine ⟨Submodule.Quotient.mk ⟨Pi.single (M := fun _ : Fin 6 => Coeff) 4 (MvPolynomial.C k), he4⟩, ?_⟩
      change MvPolynomial.constantCoeff (MvPolynomial.C k) = k
      simp
