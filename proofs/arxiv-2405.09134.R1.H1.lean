import OMAReductions.R_arxiv_2405_09134_R1
import Mathlib

-- Credit: @dynamicwebpaige

/-!
# Proof of `arxiv-2405.09134.R1.H1`

We prove that for every real scale `r ≥ 2`, the closed Vietoris-Rips complex realization
`(Realization 2 r, weakTopology 2 r)` of the two-dimensional integer lattice `ℤ²` is
contractible.

We exhaust `ℤ²` by expanding axis-aligned rectangles `boxSeq m` one boundary side at a time
and prove a unified strip-dismantling lemma (`strip_dismantle`) showing that every boundary
side can be peeled one vertex at a time via dominating vertices at Manhattan distance at most `2`,
then invoke `contractibleSpace_of_block_dismantling` from `OMA.R_arxiv_2405_09134_R1`.
-/

namespace OMA.P_arxiv_2405_09134_R1_H1

open OMA.S_arxiv_2405_09134
open OMA.R_arxiv_2405_09134_R1

private def pt2 (a b : ℤ) : Lattice 2 := fun i => if i = 0 then a else b

private def coord (swap : Bool) (p : Lattice 2) : ℤ := if swap then p 1 else p 0

private def other (swap : Bool) (p : Lattice 2) : ℤ := if swap then p 0 else p 1

private def mkCoord (swap : Bool) (c t : ℤ) : Lattice 2 :=
  if swap then pt2 t c else pt2 c t

private lemma l1Distance_swap (swap : Bool) (x y : Lattice 2) :
    l1Distance x y = (coord swap x - coord swap y).natAbs + (other swap x - other swap y).natAbs := by
  cases swap <;> simp [l1Distance, Fin.sum_univ_two, coord, other, add_comm]

private lemma coord_mkCoord (swap : Bool) (c t : ℤ) :
    coord swap (mkCoord swap c t) = c := by
  cases swap <;> rfl

private lemma other_mkCoord (swap : Bool) (c t : ℤ) :
    other swap (mkCoord swap c t) = t := by
  cases swap <;> rfl

private lemma eq_mkCoord (swap : Bool) (p : Lattice 2) :
    p = mkCoord swap (coord swap p) (other swap p) := by
  cases swap <;> (funext i; fin_cases i <;> rfl)

private def rect2 (x0 x1 y0 y1 : ℤ) : Set (Lattice 2) :=
  {p : Lattice 2 | x0 ≤ p 0 ∧ p 0 ≤ x1 ∧ y0 ≤ p 1 ∧ p 1 ≤ y1}

private def boxSeq (m : ℕ) : Set (Lattice 2) :=
  let q : ℤ := (m / 4 : ℕ)
  match m % 4 with
  | 0 => rect2 (-q) q (-q) q
  | 1 => rect2 (-q) q (-(q + 1)) q
  | 2 => rect2 (-q) q (-(q + 1)) (q + 1)
  | _ => rect2 (-(q + 1)) q (-(q + 1)) (q + 1)

private lemma strip_dismantle {r : ℝ} (hr : (2 : ℝ) ≤ r) (swap : Bool)
    (R R' : Set (Lattice 2)) (c c' lo hi : ℤ)
    (h_lo_hi : lo ≤ hi)
    (h_side : (c = c' + 1 ∧ ∀ y ∈ R, coord swap y ≤ c') ∨
      (c = c' - 1 ∧ ∀ y ∈ R, c' ≤ coord swap y))
    (h_in : ∀ t : ℤ, lo ≤ t → t ≤ hi → mkCoord swap c' t ∈ R)
    (h_R' : R' = R ∪ {p : Lattice 2 | coord swap p = c ∧ lo ≤ other swap p ∧ other swap p ≤ hi}) :
    ∃ (L : ℕ) (C : Fin (L + 1) → Set (Lattice 2)) (v w : Fin L → Lattice 2),
      C 0 = R ∧
      C (Fin.last L) = R' ∧
      (∀ j : Fin L, C j.castSucc ⊆ C j.succ) ∧
      (∀ j : Fin L, ∀ x ∈ C j.succ, x ∈ C j.castSucc ∨ x = v j) ∧
      (∀ j : Fin L, w j ∈ C j.castSucc) ∧
      (∀ j : Fin L, ∀ y ∈ C j.succ,
        (l1Distance (v j) y : ℝ) ≤ r → (l1Distance (w j) y : ℝ) ≤ r) := by
  let L : ℕ := (hi - lo).toNat + 1
  have hL : (L : ℤ) = hi - lo + 1 := by
    dsimp only [L]
    omega
  let C : Fin (L + 1) → Set (Lattice 2) := fun k =>
    R ∪ {p : Lattice 2 | coord swap p = c ∧ lo ≤ other swap p ∧ other swap p < lo + (k.val : ℤ)}
  let v : Fin L → Lattice 2 := fun j => mkCoord swap c (lo + (j.val : ℤ))
  let w : Fin L → Lattice 2 := fun j =>
    if j.val = 0 then mkCoord swap c' lo else mkCoord swap c' (lo + (j.val : ℤ) - 1)
  refine ⟨L, C, v, w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    simp only [C, Fin.val_zero, Nat.cast_zero, add_zero, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (hp | ⟨_, h1, h2⟩)
      · exact hp
      · omega
    · exact Or.inl
  · rw [h_R']
    ext p
    simp only [C, Fin.val_last, hL, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (hp | ⟨hc, h1, h2⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨hc, h1, by omega⟩
    · rintro (hp | ⟨hc, h1, h2⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨hc, h1, by omega⟩
  · intro j p hp
    simp only [C, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      Set.mem_union, Set.mem_ofPred_eq] at hp ⊢
    rcases hp with hp | ⟨hc, h1, h2⟩
    · exact Or.inl hp
    · exact Or.inr ⟨hc, h1, by omega⟩
  · intro j x hx
    simp only [C, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      Set.mem_union, Set.mem_ofPred_eq] at hx ⊢
    rcases hx with hx | ⟨hc, h1, h2⟩
    · exact Or.inl (Or.inl hx)
    · by_cases hlt : other swap x < lo + (j.val : ℤ)
      · exact Or.inl (Or.inr ⟨hc, h1, hlt⟩)
      · right
        have hoth : other swap x = lo + (j.val : ℤ) := by omega
        dsimp only [v]
        rw [eq_mkCoord swap x, hc, hoth]
  · intro j
    apply Or.inl
    dsimp only [w]
    split_ifs with hj
    · exact h_in lo le_rfl h_lo_hi
    · have hjlt : (j.val : ℤ) < hi - lo + 1 := by
        have hlt : j.val < L := j.isLt
        omega
      exact h_in (lo + (j.val : ℤ) - 1) (by omega) (by omega)
  · intro j y hy hdist
    rw [l1Distance_swap swap] at hdist ⊢
    dsimp only [v, w] at hdist ⊢
    rw [coord_mkCoord, other_mkCoord] at hdist
    simp only [C, Fin.val_succ, Nat.cast_add, Nat.cast_one,
      Set.mem_union, Set.mem_ofPred_eq] at hy
    rcases hy with hyR | ⟨hyc, hylo, hyhi⟩
    · have hstep : (c' - coord swap y).natAbs + 1 = (c - coord swap y).natAbs := by
        rcases h_side with ⟨rfl, hle⟩ | ⟨rfl, hge⟩
        · have := hle y hyR
          omega
        · have := hge y hyR
          omega
      split_ifs with hj
      · rw [coord_mkCoord, other_mkCoord]
        have hle : (c' - coord swap y).natAbs + (lo - other swap y).natAbs ≤
            (c - coord swap y).natAbs + (lo + (j.val : ℤ) - other swap y).natAbs := by
          omega
        exact le_trans (by exact_mod_cast hle) hdist
      · rw [coord_mkCoord, other_mkCoord]
        have hle : (c' - coord swap y).natAbs + (lo + (j.val : ℤ) - 1 - other swap y).natAbs ≤
            (c - coord swap y).natAbs + (lo + (j.val : ℤ) - other swap y).natAbs := by
          omega
        exact le_trans (by exact_mod_cast hle) hdist
    · have hcc : (c' - c).natAbs = 1 := by
        rcases h_side with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      split_ifs with hj
      · rw [coord_mkCoord, other_mkCoord, hyc]
        have h1 : (c' - c).natAbs + (lo - other swap y).natAbs = 1 := by omega
        rw [h1]
        norm_num
        linarith
      · rw [coord_mkCoord, other_mkCoord, hyc]
        by_cases htop : other swap y = lo + (j.val : ℤ)
        · have h2 : (c' - c).natAbs + (lo + (j.val : ℤ) - 1 - other swap y).natAbs = 2 := by
            omega
          rw [h2]
          simpa using hr
        · rw [hyc] at hdist
          have hle : (c' - c).natAbs + (lo + (j.val : ℤ) - 1 - other swap y).natAbs ≤
              (c - c).natAbs + (lo + (j.val : ℤ) - other swap y).natAbs := by
            omega
          exact le_trans (by exact_mod_cast hle) hdist

private lemma boxSeq_zero : boxSeq 0 = {(0 : Lattice 2)} := by
  ext p
  simp only [boxSeq, rect2, Nat.zero_div, Nat.cast_zero, neg_zero, Nat.zero_mod,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hp
    funext i
    fin_cases i
    · change p 0 = 0; omega
    · change p 1 = 0; omega
  · intro hp
    subst hp
    simp

private lemma boxSeq_exhaust (p : Lattice 2) : ∃ m : ℕ, p ∈ boxSeq m := by
  let q : ℕ := max (p 0).natAbs (p 1).natAbs
  refine ⟨4 * q, ?_⟩
  have hdiv : (4 * q) / 4 = q := by omega
  have hmod : (4 * q) % 4 = 0 := by omega
  simp only [boxSeq, hdiv, hmod, rect2, Set.mem_ofPred_eq]
  omega

private lemma boxSeq_step {r : ℝ} (hr : (2 : ℝ) ≤ r) (m : ℕ) :
    ∃ (L : ℕ) (C : Fin (L + 1) → Set (Lattice 2)) (v w : Fin L → Lattice 2),
      C 0 = boxSeq m ∧
      C (Fin.last L) = boxSeq (m + 1) ∧
      (∀ j : Fin L, C j.castSucc ⊆ C j.succ) ∧
      (∀ j : Fin L, ∀ x ∈ C j.succ, x ∈ C j.castSucc ∨ x = v j) ∧
      (∀ j : Fin L, w j ∈ C j.castSucc) ∧
      (∀ j : Fin L, ∀ y ∈ C j.succ,
        (l1Distance (v j) y : ℝ) ≤ r → (l1Distance (w j) y : ℝ) ≤ r) := by
  let q : ℤ := (m / 4 : ℕ)
  have hrem : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hrem with h0 | h1 | h2 | h3
  · have hdiv1 : (m + 1) / 4 = m / 4 := by omega
    have hmod1 : (m + 1) % 4 = 1 := by omega
    have hbm : boxSeq m = rect2 (-q) q (-q) q := by
      simp only [boxSeq, h0]; rfl
    have hbm1 : boxSeq (m + 1) = rect2 (-q) q (-(q + 1)) q := by
      simp only [boxSeq, hdiv1, hmod1]; rfl
    rw [hbm, hbm1]
    refine strip_dismantle hr true (rect2 (-q) q (-q) q) (rect2 (-q) q (-(q + 1)) q)
      (-(q + 1)) (-q) (-q) q (by omega) ?_ ?_ ?_
    · right
      exact ⟨by omega, fun y hy => hy.2.2.1⟩
    · intro t ht1 ht2
      change -q ≤ t ∧ t ≤ q ∧ -q ≤ -q ∧ -q ≤ q
      exact ⟨ht1, ht2, le_rfl, by omega⟩
    · ext p
      change (-q ≤ p 0 ∧ p 0 ≤ q ∧ -(q + 1) ≤ p 1 ∧ p 1 ≤ q) ↔
        (-q ≤ p 0 ∧ p 0 ≤ q ∧ -q ≤ p 1 ∧ p 1 ≤ q) ∨ (p 1 = -(q + 1) ∧ -q ≤ p 0 ∧ p 0 ≤ q)
      omega
  · have hdiv1 : (m + 1) / 4 = m / 4 := by omega
    have hmod1 : (m + 1) % 4 = 2 := by omega
    have hbm : boxSeq m = rect2 (-q) q (-(q + 1)) q := by
      simp only [boxSeq, h1]; rfl
    have hbm1 : boxSeq (m + 1) = rect2 (-q) q (-(q + 1)) (q + 1) := by
      simp only [boxSeq, hdiv1, hmod1]; rfl
    rw [hbm, hbm1]
    refine strip_dismantle hr true (rect2 (-q) q (-(q + 1)) q) (rect2 (-q) q (-(q + 1)) (q + 1))
      (q + 1) q (-q) q (by omega) ?_ ?_ ?_
    · left
      exact ⟨by omega, fun y hy => hy.2.2.2⟩
    · intro t ht1 ht2
      change -q ≤ t ∧ t ≤ q ∧ -(q + 1) ≤ q ∧ q ≤ q
      exact ⟨ht1, ht2, by omega, le_rfl⟩
    · ext p
      change (-q ≤ p 0 ∧ p 0 ≤ q ∧ -(q + 1) ≤ p 1 ∧ p 1 ≤ q + 1) ↔
        (-q ≤ p 0 ∧ p 0 ≤ q ∧ -(q + 1) ≤ p 1 ∧ p 1 ≤ q) ∨ (p 1 = q + 1 ∧ -q ≤ p 0 ∧ p 0 ≤ q)
      omega
  · have hdiv1 : (m + 1) / 4 = m / 4 := by omega
    have hmod1 : (m + 1) % 4 = 3 := by omega
    have hbm : boxSeq m = rect2 (-q) q (-(q + 1)) (q + 1) := by
      simp only [boxSeq, h2]; rfl
    have hbm1 : boxSeq (m + 1) = rect2 (-(q + 1)) q (-(q + 1)) (q + 1) := by
      simp only [boxSeq, hdiv1, hmod1]; rfl
    rw [hbm, hbm1]
    refine strip_dismantle hr false
      (rect2 (-q) q (-(q + 1)) (q + 1)) (rect2 (-(q + 1)) q (-(q + 1)) (q + 1))
      (-(q + 1)) (-q) (-(q + 1)) (q + 1) (by omega) ?_ ?_ ?_
    · right
      exact ⟨by omega, fun y hy => hy.1⟩
    · intro t ht1 ht2
      change -q ≤ -q ∧ -q ≤ q ∧ -(q + 1) ≤ t ∧ t ≤ q + 1
      exact ⟨le_rfl, by omega, ht1, ht2⟩
    · ext p
      change (-(q + 1) ≤ p 0 ∧ p 0 ≤ q ∧ -(q + 1) ≤ p 1 ∧ p 1 ≤ q + 1) ↔
        (-q ≤ p 0 ∧ p 0 ≤ q ∧ -(q + 1) ≤ p 1 ∧ p 1 ≤ q + 1) ∨
        (p 0 = -(q + 1) ∧ -(q + 1) ≤ p 1 ∧ p 1 ≤ q + 1)
      omega
  · have hdiv1 : (m + 1) / 4 = m / 4 + 1 := by omega
    have hmod1 : (m + 1) % 4 = 0 := by omega
    have hbm : boxSeq m = rect2 (-(q + 1)) q (-(q + 1)) (q + 1) := by
      simp only [boxSeq, h3]; rfl
    have hbm1 : boxSeq (m + 1) = rect2 (-(q + 1)) (q + 1) (-(q + 1)) (q + 1) := by
      simp only [boxSeq, hdiv1, hmod1]
      push_cast
      rfl
    rw [hbm, hbm1]
    refine strip_dismantle hr false
      (rect2 (-(q + 1)) q (-(q + 1)) (q + 1)) (rect2 (-(q + 1)) (q + 1) (-(q + 1)) (q + 1))
      (q + 1) q (-(q + 1)) (q + 1) (by omega) ?_ ?_ ?_
    · left
      exact ⟨by omega, fun y hy => hy.2.1⟩
    · intro t ht1 ht2
      change -(q + 1) ≤ q ∧ q ≤ q ∧ -(q + 1) ≤ t ∧ t ≤ q + 1
      exact ⟨by omega, le_rfl, ht1, ht2⟩
    · ext p
      change (-(q + 1) ≤ p 0 ∧ p 0 ≤ q + 1 ∧ -(q + 1) ≤ p 1 ∧ p 1 ≤ q + 1) ↔
        (-(q + 1) ≤ p 0 ∧ p 0 ≤ q ∧ -(q + 1) ≤ p 1 ∧ p 1 ≤ q + 1) ∨
        (p 0 = q + 1 ∧ -(q + 1) ≤ p 1 ∧ p 1 ≤ q + 1)
      omega

end OMA.P_arxiv_2405_09134_R1_H1

theorem OMA.solution : OMA.R_arxiv_2405_09134_R1.H1 := by
  intro r hr
  exact OMA.R_arxiv_2405_09134_R1.contractibleSpace_of_block_dismantling
    (by linarith) (0 : OMA.S_arxiv_2405_09134.Lattice 2)
    OMA.P_arxiv_2405_09134_R1_H1.boxSeq
    OMA.P_arxiv_2405_09134_R1_H1.boxSeq_zero
    OMA.P_arxiv_2405_09134_R1_H1.boxSeq_exhaust
    (OMA.P_arxiv_2405_09134_R1_H1.boxSeq_step hr)
