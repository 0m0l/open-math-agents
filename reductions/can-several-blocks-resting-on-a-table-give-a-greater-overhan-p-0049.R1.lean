import OMAStatements.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Overhang with multiple bases

We induct on the number of blocks and then on the number touching the table.
Work with a furthest block i chosen as low as possible. Write w for each
block's total load and q for its centre of pressure. Table reactions can
be eliminated. Only the inequality q ≤ 0 remains at the bottom.

The first step isolates low targets, small sizes and short rows of pressures.
The second constructs an attainable comparison function. The third prices
the gain from extending a single base stack. The last asks for a local
improvement in the remaining configurations, where a force must split
and more than 3/2 of it must bypass the rightmost contact.

The proof below derives this split from force and moment balance, including
the case of a contact exactly at a shared endpoint. It also shows why the
load jump must occur strictly below the target, and why one may require a
jump on the right boundary as well. The two jumps need not coincide.
-/

namespace OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
open Finset

/-- Conditions on a smallest obstruction. The induction hypothesis refers
only to strictly smaller sizes. For row two we keep the dependence on the
number of bases, and also the available pressure budget. The last condition
tests every union of force-connected components above a horizontal cut. -/
def H1 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N),
    (∀ M < N, ∀ (hM : 0 < M) (r : Stack M), IsBalanced r →
      ∃ t : Stack M, IsBalanced t ∧ HasSingleBase t ∧ overhang hM r ≤ overhang hM t) →
    ∀ (s : Stack N) (i : Fin N) (f p : Fin N → Fin N → ℝ) (w q : Fin N → ℝ),
    let B := (univ.filter fun k => s.layer k = 1).card
    let C (n : ℕ) := ∑ k ∈ range n, (1/2:ℝ)/((k:ℝ)+1)
    IsValidPlacement s → (∀ j, s.x j ≤ s.x i) →
    (∀ j, s.layer j < s.layer i → s.x j < s.x i) →
    (∀ j k, 0 ≤ f j k) →
    (∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2)) →
    (∀ j, w j = 1 + ∑ k, f k j) → (∀ j, w j * q j = s.x j + ∑ k, f k j * p k j) →
    (∀ j, s.layer j = 1 → q j ≤ 0) →
    (∀ j, 1 < s.layer j → ∑ k, f j k = w j) →
    (∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j) →
    (∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ s.x i + 1/2 ≤ overhang hN t) ∨
    (12 ≤ N ∧ 6 ≤ s.layer i ∧ 2 ≤ B ∧ B ≤ (univ.filter fun k => s.layer k = 2).card ∧
      (∃ u v, s.layer u = 2 ∧ s.layer v = 2 ∧ q v + B - 1 < q u) ∧
      (∃ u v, s.layer u = 3 ∧ s.layer v = 3 ∧ q v + 1 < q u) ∧
      (∀ j, s.layer j = 2 → w j ≤ (N:ℝ)-1 ∧ q j ≤ 1 - (w j + 1/2)/((N:ℝ)-1)) ∧
      ∀ k (S : Finset (Fin N)), i ∈ S → S.card < N → (∀ j ∈ S, k < s.layer j) →
      (∀ j b, k < s.layer b → f j b ≠ 0 → (j ∈ S ↔ b ∈ S)) →
      ∃ j ∈ S, s.layer j = k+1 ∧ C N - C S.card < q j)

/-- A function of load alone. Its lower boundary pays for the last
half-block and its differences pay for steps with a bounded load increase.
The value at N-1 must actually be reached by a single base construction. -/
def H2 : Prop :=
  ∃ g : ℝ → ℝ, (∀ w, 1 ≤ w → 1 - (1/2)/w ≤ g w) ∧
    (∀ u v, 1 ≤ u → 1 ≤ v → v ≤ u + 1/2 → 1 - (min v u + 1/2)/u ≤ g u - g v) ∧
    ∀ (N : ℕ) (hN : 0 < N), 12 ≤ N →
      ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ g ((N:ℝ)-1) ≤ overhang hN t

/-- Extend an existing single base stack. Two allowances are useful here.
The first comes from a column. For sufficiently large sizes we can instead
use several blocks per extension to obtain the second allowance. -/
def H3 : Prop :=
  ∀ (M N : ℕ) (hM : 0 < M) (hN : 0 < N), M ≤ N →
    ∀ s : Stack M, IsBalanced s → HasSingleBase s →
    let C (n : ℕ) := ∑ k ∈ range n, (1/2:ℝ)/((k:ℝ)+1)
    ∀ d : ℝ, (d = C N - C M ∨ ((247 ≤ M ∨ 495 ≤ N) ∧ d = (N-(M:ℝ)-3/2)/((N:ℝ)-1))) →
      ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ overhang hM s + d ≤ overhang hN t

/-- Local improvement at a load jump. Reducing the number of bottom blocks
suffices at fixed size. Alternatively, fewer blocks can be used, with a
specified allowance for the reach lost. No induction hypothesis is needed. -/
def H4 : Prop :=
  ∀ (N : ℕ) (s : Stack N) (i : Fin N) (f p : Fin N → Fin N → ℝ) (w q : Fin N → ℝ),
    let B := (univ.filter fun k => s.layer k = 1).card
    let C (n : ℕ) := ∑ k ∈ range n, (1/2:ℝ)/((k:ℝ)+1)
    12 ≤ N → 6 ≤ s.layer i → 2 ≤ B → B ≤ (univ.filter fun k => s.layer k = 2).card →
    IsValidPlacement s → (∀ j, s.x j ≤ s.x i) →
    (∀ j, s.layer j < s.layer i → s.x j < s.x i) →
    (∀ j k, 0 ≤ f j k) →
    (∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2)) →
    (∀ j, w j = 1 + ∑ k, f k j) → (∀ j, w j * q j = s.x j + ∑ k, f k j * p k j) →
    (∀ j, s.layer j = 1 → q j ≤ 0) →
    (∀ j, 1 < s.layer j → ∑ k, f j k = w j) →
    (∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j) →
    (∃ u v, s.layer u = 2 ∧ s.layer v = 2 ∧ q v + B - 1 < q u) →
    (∃ u v, s.layer u = 3 ∧ s.layer v = 3 ∧ q v + 1 < q u) →
    (∀ k (S : Finset (Fin N)), i ∈ S → S.card < N → (∀ j ∈ S, k < s.layer j) →
      (∀ j b, k < s.layer b → f j b ≠ 0 → (j ∈ S ↔ b ∈ S)) →
      ∃ j ∈ S, s.layer j = k+1 ∧ C N - C S.card < q j) →
    (∃ j b, 2 < s.layer j ∧ s.layer j < s.layer i ∧ f j b ≠ 0 ∧
      (∀ k, f j k ≠ 0 → s.x k ≤ s.x b) ∧ f j b + 3/2 < w j ∧ s.x j ≤ s.x b ∧ q j < q b ∧
      ∀ k, s.layer k = s.layer b → s.x b ≤ s.x k → w k + 1/2 < w j) →
    (∃ j b, 2 < s.layer j ∧ s.layer j < s.layer i ∧ s.layer j = s.layer b+1 ∧
      (∀ k, s.layer k = s.layer j → s.x k ≤ s.x j) ∧
      (∀ k, s.layer k = s.layer b → s.x k ≤ s.x b) ∧ w b + 1/2 < w j) →
    ∃ (M : ℕ) (hM : 0 < M) (t : Stack M) (d : ℝ), IsBalanced t ∧
      (M < N ∨ (M = N ∧ (univ.filter fun k => t.layer k = 1).card < B)) ∧
      (d = C N - C M ∨ ((247 ≤ M ∨ 495 ≤ N) ∧ d = (N-(M:ℝ)-3/2)/((N:ℝ)-1))) ∧
      s.x i + 1/2 ≤ overhang hM t + d

variable {N : ℕ} {s : Stack N} {i j b : Fin N}
  {f p : Fin N → Fin N → ℝ} {w q : Fin N → ℝ}

/-- Select the lowest of the blocks attaining the overhang. -/
lemma outer (hN : 0 < N) (s : Stack N) :
    ∃ i, s.x i + 1/2 = overhang hN s ∧ (∀ j, s.x j ≤ s.x i) ∧
      ∀ j, s.layer j < s.layer i → s.x j < s.x i := by
  obtain ⟨k,_,hr⟩ := exists_max_image univ s.x ⟨⟨0,hN⟩,mem_univ _⟩
  let S := univ.filter fun t => s.x t = s.x k
  obtain ⟨u,hu,low⟩ := exists_min_image S s.layer ⟨k,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have far : ∀ t, s.x t ≤ s.x u := fun t => by
    rw [(mem_filter.mp hu).2]
    exact hr t (mem_univ _)
  refine ⟨u,?_,far,?_⟩
  · exact le_antisymm (le_sup' (fun t => s.x t + 1/2) (mem_univ u))
      (Finset.sup'_le _ _ fun t _ => add_le_add (far t) le_rfl)
  intro t ht
  refine lt_of_le_of_ne (far t) ?_
  intro e
  exact ht.not_ge (low t (mem_filter.mpr ⟨mem_univ _,e.trans (mem_filter.mp hu).2⟩))

/-- Each upper block must have a contact. Choose the rightmost one. -/
lemma support (one : ∀ j, 1 ≤ w j) (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (hi : 1 < s.layer i) : ∃ b, f i b ≠ 0 ∧ ∀ k, f i k ≠ 0 → s.x k ≤ s.x b := by
  let S := univ.filter fun b => f i b ≠ 0
  have ne : S.Nonempty := by
    by_contra hn
    have e : ∀ b, f i b = 0 := fun b => by
      by_contra hp
      exact hn ⟨b,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
    have z := wt i hi
    simp only [e,sum_const_zero] at z
    linarith [one i]
  obtain ⟨b,hb,hr⟩ := exists_max_image S s.x ne
  exact ⟨b,(mem_filter.mp hb).2,fun k h => hr k (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

/-- At the left end of b, a support left of b makes a nonpositive
contribution to the outgoing moment of i. Incoming moments on b are
nonnegative about the same point. -/
lemma transfer (valid : IsValidPlacement s) (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (hi : s.layer i = s.layer b+1) (hr : ∀ k, f i k ≠ 0 → s.x k ≤ s.x b) :
    q i ≤ q b + 1 - (min (w i) (w b) + 1/2)/w b ∧
    (s.x b < s.x i → 1 + w i ≤ w b) := by
  have h : 1 < s.layer i := by have := (valid.1 b).1; omega
  have pos : ∀ k, 0 < w k := fun k => by
    rw [hw]
    exact add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun l _ => nn l k)
  let z := s.x b-1/2
  have left : ∀ k, k ≠ b → f i k ≠ 0 → p i k ≤ z := by
    intro k ne nz
    obtain ⟨eq,_,_,hp⟩ := edge i k nz
    have sep := valid.2 k b ne (by omega)
    rw [abs_of_nonpos (sub_nonpos.mpr (hr k nz))] at sep
    dsimp [z]
    linarith
  constructor
  · have right : q i - z ≤ 1 := by
      rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ (pos i), ← mom i h, ← wt i h,sum_mul]
      apply sum_le_sum
      intro k _
      by_cases nz : f i k = 0
      · simp [nz]
      apply mul_le_mul_of_nonneg_left _ (nn _ _)
      dsimp [z]
      linarith only [hr k nz,(edge i k nz).2.2.2]
    have zero : ∀ k, 0 ≤ f k b * (p k b-z) := by
      intro k
      by_cases nz : f k b = 0
      · simp [nz]
      exact mul_nonneg (nn k b) (sub_nonneg.mpr (edge k b nz).2.2.1)
    have cmp : min (w i) (w b) * (q i-z) ≤ ∑ k, f k b * (p k b-z) := by
      by_cases e : 0 ≤ q i-z
      · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) e).trans ?_
        rw [mul_sub,← mom i h,← wt i h,sum_mul,← sum_sub_distrib]
        refine le_trans (b := ∑ k, if k = b then f i b * (p i b-z) else 0) ?_ ?_
        · apply sum_le_sum
          intro k _
          rw [← mul_sub]
          by_cases eq : k = b
          · simp [eq]
          rw [if_neg eq]
          by_cases nz : f i k = 0
          · simp [nz]
          exact mul_nonpos_of_nonneg_of_nonpos (nn i k) (sub_nonpos.mpr (left k eq nz))
        simp only [sum_ite_eq',mem_univ,ite_true]
        exact single_le_sum (f := fun k => f k b * (p k b-z)) (fun k _ => zero k) (mem_univ i)
      exact (mul_nonpos_of_nonneg_of_nonpos (le_min (pos i).le (pos b).le)
        (le_of_not_ge e)).trans (sum_nonneg fun k _ => zero k)
    have eq : ∑ k, f k b * (p k b-z) = w b*q b-s.x b-(w b-1)*z := by
      rw [hq b,hw b]
      simp only [mul_sub,sum_sub_distrib,← sum_mul]
      ring
    rw [eq] at cmp
    have tail := mul_le_mul_of_nonneg_left right
      (sub_nonneg.mpr (min_le_right (w i) (w b)))
    rw [le_sub_comm,div_le_iff₀ (pos b)]
    dsimp only [z] at cmp tail
    linarith
  intro lx
  have only : f i b = w i := by
    rw [← wt i h,sum_eq_single b]
    · intro k _ ne
      by_contra nz
      have l := left k ne nz
      dsimp only [z] at l
      linarith [(edge i k nz).2.1.1]
    simp
  rw [hw b]
  exact add_le_add le_rfl (only.symm.le.trans
    (single_le_sum (f := fun k => f k b) (fun k _ => nn k b) (mem_univ i)))

/-- For any eligible family of blocks, locate the first failure of
the bound q j + g (w j) ≤ g (N-1). Every eligible block below it
and at least as far right as its contacts has a load deficit. -/
lemma first_jump {g : ℝ → ℝ} (hi : 6 ≤ s.layer i)
    (early : ∀ j, s.layer j < s.layer i → s.x j < s.x i)
    (high : g ((N:ℝ)-1) < q i + g (w i))
    (start : ∀ j, s.layer j = 2 → q j + g (w j) ≤ g ((N:ℝ)-1))
    (step : ∀ j b, s.layer j = s.layer b+1 → (∀ k, f j k ≠ 0 → s.x k ≤ s.x b) →
      (w j ≤ w b + 1/2 → q j + g (w j) ≤ q b + g (w b)) ∧ (s.x b < s.x j → 1 + w j ≤ w b))
    (R : Fin N → Prop) (ri : R i)
    (next : ∀ j, R j → 2 < s.layer j →
      ∃ b, R b ∧ s.layer j = s.layer b+1 ∧ ∀ k, f j k ≠ 0 → s.x k ≤ s.x b) :
    ∃ j, R j ∧ 2 < s.layer j ∧ s.layer j < s.layer i ∧
      ∀ b, R b → s.layer j = s.layer b+1 → (∀ k, f j k ≠ 0 → s.x k ≤ s.x b) →
        w b + 1/2 < w j := by
  classical
  let Q (j : Fin N) := g ((N:ℝ)-1) < q j + g (w j)
  let A := univ.filter fun k => R k ∧ 2 ≤ s.layer k ∧ Q k
  have im : i ∈ A := mem_filter.mpr ⟨mem_univ _,ri,by omega,high⟩
  obtain ⟨j,hj,low⟩ := exists_min_image A s.layer ⟨i,im⟩
  obtain ⟨rj,ht,qj⟩ := (mem_filter.mp hj).2
  have above : 2 < s.layer j := ht.lt_of_ne (fun e => qj.not_ge (start j e.symm))
  have below : ∀ b, R b → s.layer j = s.layer b+1 → ¬ Q b := by
    intro b rb e qb
    have := low b (mem_filter.mpr ⟨mem_univ _,rb,by omega,qb⟩)
    omega
  have strict : s.layer j < s.layer i := (low i im).lt_of_ne (by
    intro eq
    obtain ⟨b,rb,eb,front⟩ := next i ri (by omega)
    have drop := (step i b eb front).2 (early b (by omega))
    have cross := (step i b eb front).1 (by linarith)
    exact below b rb (by omega) (high.trans_le cross))
  refine ⟨j,rj,above,strict,?_⟩
  intro b rb e front
  exact lt_of_not_ge fun le => below b rb e (qj.trans_le ((step j b e front).1 le))

set_option maxHeartbeats 800000 in
/-- The comparison applies both to arbitrary contacts and to the
rightmost block of each successive row. -/
lemma jumps {g : ℝ → ℝ} (valid : IsValidPlacement s) (tall : 6 ≤ s.layer i)
    (far : ∀ j, s.x j ≤ s.x i) (early : ∀ j, s.layer j < s.layer i → s.x j < s.x i)
    (nn : ∀ j k, 0 ≤ f j k)
    (edge : ∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
      p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2))
    (hw : ∀ j, w j = 1 + ∑ k, f k j) (hq : ∀ j, w j * q j = s.x j + ∑ k, f k j * p k j)
    (wt : ∀ j, 1 < s.layer j → ∑ k, f j k = w j)
    (mom : ∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j)
    (bottom : ∀ u, 1 ≤ u → 1 - (1/2)/u ≤ g u)
    (bend : ∀ u v, 1 ≤ u → 1 ≤ v → v ≤ u + 1/2 → 1 - (min v u + 1/2)/u ≤ g u - g v)
    (pressure : ∀ j, s.layer j = 2 → w j ≤ (N:ℝ)-1 ∧ q j ≤ 1 - (w j + 1/2)/((N:ℝ)-1))
    (large : g ((N:ℝ)-1) < s.x i + 1/2) :
    (∃ j b, 2 < s.layer j ∧ s.layer j < s.layer i ∧ f j b ≠ 0 ∧
      (∀ k, f j k ≠ 0 → s.x k ≤ s.x b) ∧ f j b + 3/2 < w j ∧ s.x j ≤ s.x b ∧ q j < q b ∧
      ∀ k, s.layer k = s.layer b → s.x b ≤ s.x k → w k + 1/2 < w j) ∧
    (∃ j b, 2 < s.layer j ∧ s.layer j < s.layer i ∧ s.layer j = s.layer b+1 ∧
      (∀ k, s.layer k = s.layer j → s.x k ≤ s.x j) ∧
      (∀ k, s.layer k = s.layer b → s.x k ≤ s.x b) ∧ w b + 1/2 < w j) := by
  have one : ∀ j, 1 ≤ w j := fun j => by
    rw [hw]
    exact le_add_of_nonneg_right (sum_nonneg fun k _ => nn k j)
  have pay : (s.x i - 1/2) * w i + 1/2 ≤ w i * q i := by
    rw [hq,hw,mul_add,mul_one,mul_sum,add_right_comm,sub_add_cancel]
    refine add_le_add le_rfl (sum_le_sum fun k _ => ?_)
    by_cases nz : f k i = 0
    · simp [nz]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (edge k i nz).2.2.1 (nn k i)
  have cost : (1/2)/w i ≤ q i - (s.x i-1/2) :=
    (div_le_iff₀ (zero_lt_one.trans_le (one i))).mpr (by linarith)
  have high : g ((N:ℝ)-1) < q i + g (w i) := by linarith only [large,cost,bottom _ (one i)]
  have start : ∀ j, s.layer j = 2 → q j + g (w j) ≤ g ((N:ℝ)-1) := by
    intro j e
    obtain ⟨lim,le⟩ := pressure j e
    have b := bend _ _ ((one j).trans lim) (one j) (by linarith)
    rw [min_eq_left lim] at b
    linarith
  have step : ∀ j b, s.layer j = s.layer b+1 → (∀ k, f j k ≠ 0 → s.x k ≤ s.x b) →
      (w j ≤ w b + 1/2 → q j + g (w j) ≤ q b + g (w b)) ∧ (s.x b < s.x j → 1 + w j ≤ w b) := by
    intro j b e hr
    obtain ⟨le,fall⟩ := transfer valid nn edge hw hq wt mom e hr
    exact ⟨fun d => by linarith only [le,bend _ _ (one b) (one j) d],fall⟩
  constructor
  · have follow : ∀ j, True → 2 < s.layer j →
        ∃ b, True ∧ s.layer j = s.layer b+1 ∧ ∀ k, f j k ≠ 0 → s.x k ≤ s.x b := by
      intro j _ hj
      obtain ⟨b,nz,hr⟩ := support one wt (i := j) (by omega)
      exact ⟨b,trivial,(edge j b nz).1,hr⟩
    obtain ⟨j,_,hj,lt,rule⟩ := first_jump tall early high start step (fun _ => True) trivial follow
    obtain ⟨b,nz,hr⟩ := support one wt (i := j) (by omega)
    have e := (edge j b nz).1
    have diff := rule b trivial e hr
    have le : 1 + f j b ≤ w b := by
      rw [hw]
      exact add_le_add le_rfl (single_le_sum (f := fun k => f k b) (fun k _ => nn k b) (mem_univ j))
    refine ⟨j,b,hj,lt,nz,hr,by linarith,?_,?_,?_⟩
    · exact le_of_not_gt fun gt => by linarith [(step j b e hr).2 gt]
    · have cmp := (transfer valid nn edge hw hq wt mom e hr).1
      rw [min_eq_right (by linarith : w b ≤ w j)] at cmp
      have drop : 1 < (w b+1/2)/w b :=
        (lt_div_iff₀ (zero_lt_one.trans_le (one b))).mpr (by linarith)
      linarith
    intro k hk hx
    exact rule k trivial (by omega) (fun t nz' => (hr t nz').trans hx)
  let R (j : Fin N) := ∀ k, s.layer k = s.layer j → s.x k ≤ s.x j
  have follow : ∀ j, R j → 2 < s.layer j →
      ∃ b, R b ∧ s.layer j = s.layer b+1 ∧ ∀ k, f j k ≠ 0 → s.x k ≤ s.x b := by
    intro j _ hj
    obtain ⟨u,nz,_⟩ := support one wt (i := j) (by omega)
    let T := univ.filter fun k => s.layer j = s.layer k + 1
    obtain ⟨b,hb,hr⟩ := exists_max_image T s.x ⟨u,mem_filter.mpr ⟨mem_univ _,(edge j u nz).1⟩⟩
    have e : s.layer j = s.layer b+1 := (mem_filter.mp hb).2
    exact ⟨b,fun k eq => hr k (mem_filter.mpr ⟨mem_univ _,by omega⟩),e,
      fun k nk => hr k (mem_filter.mpr ⟨mem_univ _,(edge j k nk).1⟩)⟩
  obtain ⟨j,rj,hj,lt,rule⟩ := first_jump tall early high start step R (fun k _ => far k) follow
  obtain ⟨b,rb,e,hr⟩ := follow j rj hj
  exact ⟨j,b,hj,lt,e,rj,rb,rule b rb e hr⟩

/-- Replace the reactions of the table by the sign of the moment at the
bottom. At other blocks the two balance equations are unchanged. -/
lemma internal (hs : IsBalanced s) :
    ∃ (f p : Fin N → Fin N → ℝ) (w q : Fin N → ℝ), (∀ j k, 0 ≤ f j k) ∧
      (∀ j k, f j k ≠ 0 → s.layer j = s.layer k + 1 ∧
        p j k ∈ Set.Icc (s.x j-1/2) (s.x j+1/2) ∧ p j k ∈ Set.Icc (s.x k-1/2) (s.x k+1/2)) ∧
      (∀ j, w j = 1 + ∑ k, f k j) ∧ (∀ j, w j * q j = s.x j + ∑ k, f k j * p k j) ∧
      (∀ j, s.layer j = 1 → q j ≤ 0) ∧
      (∀ j, 1 < s.layer j → ∑ k, f j k = w j) ∧
      (∀ j, 1 < s.layer j → ∑ k, f j k * p j k = w j * q j) := by
  obtain ⟨hv,F,P,nn,edge,force,mom⟩ := hs
  let f (i j : Fin N) := F i (some j)
  let p (i j : Fin N) := P i (some j)
  let w (i : Fin N) := 1 + ∑ k, f k i
  let T (i : Fin N) := s.x i + ∑ k, f k i * p k i
  let q (i : Fin N) := T i / w i
  have pos : ∀ i, 0 < w i := fun i =>
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun k _ => nn k (some i))
  have eq : ∀ i, w i * q i = T i := fun i => mul_div_cancel₀ _ (pos i).ne'
  have empty : ∀ i, 1 < s.layer i → F i none = 0 := by
    intro i hi
    by_contra hn
    have e : s.layer i = 1 := (edge i none hn).1
    omega
  refine ⟨f,p,w,q,fun i j => nn i (some j),fun i j hn => edge i (some j) hn,fun _ => rfl,eq,?_,?_,?_⟩
  · intro i hi
    have hz : ∀ j, F i (some j) = 0 := by
      intro j
      by_contra hn
      have e : s.layer i = s.layer j + 1 := (edge i (some j) hn).1
      have := (hv.1 j).1
      omega
    have e := mom i
    rw [Fintype.sum_option] at e
    simp only [hz,zero_mul,sum_const_zero,add_zero] at e
    apply div_nonpos_of_nonpos_of_nonneg _ (pos i).le
    change s.x i + ∑ k, F k (some i) * P k (some i) ≤ 0
    rw [← e]
    by_cases hf : F i none = 0
    · simp [hf]
    exact mul_nonpos_of_nonneg_of_nonpos (nn i none) (edge i none hf).2.2
  · intro i hi
    have e := force i
    rw [Fintype.sum_option,empty i hi,zero_add] at e
    exact e
  intro i hi
  rw [eq]
  have e := mom i
  rw [Fintype.sum_option,empty i hi,zero_mul,zero_add] at e
  exact e

set_option maxHeartbeats 800000 in
lemma descend (a : H1) (b : H2) (c : H3) (d : H4) (hN : 0 < N) (hs : IsBalanced s)
    (ih : ∀ (M : ℕ) (hM : 0 < M) (r : Stack M), IsBalanced r →
      (M < N ∨ (M = N ∧ (univ.filter fun k => r.layer k = 1).card <
        (univ.filter fun k => s.layer k = 1).card)) →
      ∃ t : Stack M, IsBalanced t ∧ HasSingleBase t ∧ overhang hM r ≤ overhang hM t) :
    ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ overhang hN s ≤ overhang hN t := by
  obtain ⟨i,reach,far,early⟩ := outer hN s
  rw [← reach]
  obtain ⟨f,p,w,q,nn,edge,hw,hq,floor,wt,mom⟩ := internal hs
  rcases a N hN (fun M sm hM r hr => ih M hM r hr (Or.inl sm))
    s i f p w q hs.1 far early nn edge hw hq floor wt mom with
    ok|⟨size,tall,bases,count,width,third,pressure,cuts⟩
  · exact ok
  obtain ⟨g,bottom,bend,realized⟩ := b
  rcases le_or_gt (s.x i+1/2) (g ((N:ℝ)-1)) with le|gt
  · obtain ⟨t,ht,bt,e⟩ := realized N hN size
    exact ⟨t,ht,bt,le.trans e⟩
  obtain ⟨split,front⟩ := jumps hs.1 tall far early nn edge hw hq wt mom bottom bend pressure gt
  obtain ⟨M,hM,r,v,hr,lt,pay,extra⟩ :=
    d N s i f p w q size tall bases count hs.1 far early nn edge hw hq floor wt mom
      width third cuts split front
  obtain ⟨u,hu,bu,le⟩ := ih M hM r hr lt
  have small : M ≤ N := lt.elim (fun h => h.le) (fun h => h.1.le)
  obtain ⟨t,ht,bt,larger⟩ := c M N hM hN small u hu bu v pay
  exact ⟨t,ht,bt,extra.trans ((add_le_add le le_rfl).trans larger)⟩

/-- Induct on size, breaking ties by the number of bases. -/
lemma improve (a : H1) (b : H2) (c : H3) (d : H4) (N : ℕ) (hN : 0 < N) (s : Stack N)
    (hs : IsBalanced s) :
    ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ overhang hN s ≤ overhang hN t := by
  induction N using Nat.strong_induction_on with
  | h N small =>
    generalize he : (univ.filter fun k => s.layer k = 1).card = B
    induction B using Nat.strong_induction_on generalizing s with
    | h B fewer =>
      apply descend a b c d hN hs
      rintro M hM r hr (lt|⟨eq,lt⟩)
      · exact small M lt hM r hr
      subst M
      rw [he] at lt
      exact fewer _ lt r hr rfl

/-- The immediate bound by layer suffices for the supremum comparison. -/
lemma ceiling (hN : 0 < N) (hs : IsBalanced s) : overhang hN s ≤ (N:ℝ) := by
  obtain ⟨hv,F,P,nn,edge,force,_⟩ := hs
  have bound : ∀ n : ℕ, ∀ j, s.layer j = n → s.x j + 1/2 ≤ (n:ℝ) := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have := (hv.1 j).1
      omega
    | succ n ih =>
      intro j hj
      have has : ∃ k, F j k ≠ 0 := by
        by_contra hf
        have hz : ∀ k, F j k = 0 := fun k => by by_contra hn; exact hf ⟨k,hn⟩
        have le : 0 ≤ ∑ k, F k (some j) := sum_nonneg fun k _ => nn k _
        have eq := force j
        simp only [hz,sum_const_zero] at eq
        linarith
      obtain ⟨k,nz⟩ := has
      obtain ⟨e,hi,hk⟩ := edge j k nz
      have lo : s.x j - 1/2 ≤ P j k := hi.1
      rw [Nat.cast_succ]
      cases k with
      | none =>
        have up : P j none ≤ 0 := hk
        linarith [Nat.cast_nonneg (α := ℝ) n]
      | some k =>
        change s.layer j = s.layer k + 1 at e
        have up : P j (some k) ≤ s.x k + 1/2 := hk.2
        linarith [ih k (by omega)]
  unfold overhang
  apply Finset.sup'_le
  exact fun j _ => (bound _ j rfl).trans (Nat.cast_le.mpr (hv.1 j).2)

theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049.main := by
  intro a b c d N hN
  let A := {z : ℝ | ∃ s : Stack N, IsBalanced s ∧ z = overhang hN s}
  let B := {z : ℝ | ∃ s : Stack N, IsBalanced s ∧ HasSingleBase s ∧ z = overhang hN s}
  change sSup A = sSup B
  have hs : B ⊆ A := by
    rintro z ⟨s,h,_,rfl⟩
    exact ⟨s,h,rfl⟩
  have hu : BddAbove A := by
    refine ⟨(N:ℝ),?_⟩
    rintro z ⟨s,h,rfl⟩
    exact ceiling hN h
  by_cases ha : A.Nonempty
  · have hb : B.Nonempty := by
      obtain ⟨_,s,h,_⟩ := ha
      obtain ⟨t,ht,bt,_⟩ := improve a b c d N hN s h
      exact ⟨_,t,ht,bt,rfl⟩
    refine le_antisymm (csSup_le ha ?_) (csSup_le_csSup hu hb hs)
    rintro z ⟨s,h,rfl⟩
    obtain ⟨t,ht,bt,le⟩ := improve a b c d N hN s h
    exact le_csSup_of_le (hu.mono hs) ⟨t,ht,bt,rfl⟩ le
  have he : A = B := Set.Subset.antisymm (fun z hz => (ha ⟨z,hz⟩).elim) hs
  rw [he]

end OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R1
