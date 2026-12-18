import OMAReductions.R_arxiv_2002_12874_R1
import Mathlib

/-!
# Proof of `arxiv-2002.12874.R1.H2`

We prove that the marked-edge generating function `markedSeries z = ∑' n, markedEdgeTotal n * z ^ n`
diverges to `+∞` as `z → (1/4)⁻`, yet satisfies `(z - 1/4) * markedSeries z ^ j → 0` for every
`j : ℕ`.

The proof proceeds in four elementary steps:
1. **Exact combinatorial decomposition**: Swapping the sum over Dyck paths and symmetric edge
   positions `k < n` splits every marked path bijectively into a left nonnegative ballot walk of
   length `k`, a reversed right nonnegative ballot walk of length `k` ending at the same height `a`,
   and a middle nonnegative walk of length `2(n - 1 - k)` from `a ± 1` to `a ± 1`.
2. **Reflection principle**: A single reflection involution proves both the ballot formula
   `B(k, a) = choose k j - choose k (j - 1)` (when `k = a + 2j`) and the middle-walk formula
   `M(r, b) = choose (2r) r - choose (2r) (r + b + 1)`.
3. **Exact generating functions & weighted ballot identity**:
   - Applying Pascal's identity twice gives `∑' r, M(r, b) * z^r = (1 + w) * ∑_{j ≤ b} w^j` for
     `z ∈ (0, 1/4)`, where `w = (1 - √(1 - 4z)) / (1 + √(1 - 4z)) ∈ (0, 1)`.
   - An exact telescoping identity proves `k * ∑_{j ≤ J} (k - 2j + 1) (C(k,j) - C(k,j-1))^2 =
     ((k - 2J)^2 + k) C(k, J)^2`, yielding `4^k / (2k + 2) ≤ ∑_a (a + 1) B(k, a)^2 ≤ 4^k / (k + 1)`.
4. **Two-sided logarithmic bounds**:
   - Upper bound: `0 ≤ markedSeries z ≤ -Real.log (1 - 4 * z)` on `(0, 1/4)`, whence
     `(z - 1/4) * markedSeries z ^ j → 0`.
   - Lower bound: Keeping any finite prefix `k < N` gives
     `liminf_{z → (1/4)⁻} markedSeries z ≥ (1/2) * ∑_{k < N} 1 / (2k + 2)`, which diverges as
     `N → ∞`.
-/

namespace Arxiv200212874H2

open Filter Set OMA.S_arxiv_2002_12874
open scoped Topology BigOperators

/-! ### Part 1: General lattice walks and the reflection principle -/

def walkHeight {L : ℕ} (w : Fin L → Bool) (k : ℕ) : ℤ :=
  ∑ i : Fin L, if i.val < k then (if w i then 1 else -1) else 0

lemma walkHeight_zero {L : ℕ} (w : Fin L → Bool) : walkHeight w 0 = 0 := by
  simp [walkHeight]

lemma walkHeight_succ {L : ℕ} (w : Fin L → Bool) {k : ℕ} (hk : k < L) :
    walkHeight w (k + 1) = walkHeight w k + (if w ⟨k, hk⟩ then 1 else -1) := by
  unfold walkHeight
  have hterm : ∀ i : Fin L,
      (if i.val < k + 1 then (if w i then (1 : ℤ) else -1) else 0) =
      (if i.val < k then (if w i then (1 : ℤ) else -1) else 0) +
      (if i = ⟨k, hk⟩ then (if w ⟨k, hk⟩ then (1 : ℤ) else -1) else 0) := by
    intro i
    by_cases h1 : i.val < k
    · have h2 : i.val < k + 1 := by omega
      have hne : i ≠ ⟨k, hk⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
      simp [h1, h2, hne]
    · by_cases h2 : i.val = k
      · have heq : i = ⟨k, hk⟩ := Fin.ext h2
        subst heq; simp
      · have h3 : ¬ i.val < k + 1 := by omega
        have hne : i ≠ ⟨k, hk⟩ := fun h => h2 (congrArg Fin.val h)
        simp [h1, h3, hne]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  simp

lemma walkHeight_le {L : ℕ} (w : Fin L → Bool) : ∀ k ≤ L, walkHeight w k ≤ k := by
  intro k
  induction k with
  | zero => intro _; simp [walkHeight_zero]
  | succ k ih =>
    intro hk
    rw [walkHeight_succ w (by omega)]
    have hprev := ih (by omega)
    cases w ⟨k, by omega⟩ <;> push_cast <;> omega

lemma walkHeight_eq_two_mul_card_sub {L : ℕ} (w : Fin L → Bool) :
    walkHeight w L = 2 * ((Finset.univ.filter fun i : Fin L => w i = true).card : ℤ) - L := by
  unfold walkHeight
  have hlt : ∀ i : Fin L, i.val < L := fun i => i.isLt
  simp_rw [if_pos (hlt _)]
  have hterm : ∀ i : Fin L, (if w i = true then (1 : ℤ) else -1) =
      (if w i = true then (2 : ℤ) else 0) - 1 := by
    intro i; cases w i <;> decide
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

def IsWalk {L : ℕ} (s t : ℤ) (w : Fin L → Bool) : Prop :=
  s + walkHeight w L = t

def IsNonnegWalk {L : ℕ} (s t : ℤ) (w : Fin L → Bool) : Prop :=
  IsWalk s t w ∧ ∀ k ≤ L, 0 ≤ s + walkHeight w k

noncomputable def walkCard (L : ℕ) (s t : ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter (IsWalk (L := L) s t)).card

noncomputable def nonnegWalkCard (L : ℕ) (s t : ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter (IsNonnegWalk (L := L) s t)).card

lemma walkCard_eq_choose (L : ℕ) (s t : ℤ) (j : ℕ) (h : (L : ℤ) + t - s = 2 * (j : ℤ)) :
    walkCard L s t = Nat.choose L j := by
  classical
  let S1 := Finset.univ.filter (IsWalk (L := L) s t)
  let S2 := (Finset.univ : Finset (Fin L)).powersetCard j
  have hbij : S1.card = S2.card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter fun i : Fin L => w i = true) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw
      have hW : s + walkHeight w L = t := hw.2
      rw [walkHeight_eq_two_mul_card_sub] at hW
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      omega
    · intro w1 _ w2 _ heq
      funext i
      have hmem : i ∈ Finset.univ.filter (fun x : Fin L => w1 x = true) ↔
          i ∈ Finset.univ.filter (fun x : Fin L => w2 x = true) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : w1 i <;> cases h2 : w2 i <;> simp_all
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      refine ⟨fun i => decide (i ∈ A), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold IsWalk
        rw [walkHeight_eq_two_mul_card_sub]
        have hfilt : (Finset.univ.filter fun i : Fin L => decide (i ∈ A) = true) = A := by
          ext i; simp
        rw [hfilt, hA.2]
        omega
      · ext i; simp
  rw [walkCard, hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

lemma walkCard_eq_zero_of_lt (L : ℕ) (s t : ℤ) (h : (L : ℤ) + t - s < 0) :
    walkCard L s t = 0 := by
  classical
  rw [walkCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hw
  unfold IsWalk at hw
  rw [walkHeight_eq_two_mul_card_sub] at hw
  omega

lemma walkCard_eq_zero_of_odd (L : ℕ) (s t : ℤ) (h : ((L : ℤ) + t - s) % 2 ≠ 0) :
    walkCard L s t = 0 := by
  classical
  rw [walkCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hw
  unfold IsWalk at hw
  rw [walkHeight_eq_two_mul_card_sub] at hw
  omega

private lemma exists_hit_neg_one {L : ℕ} (s : ℤ) (hs : 0 ≤ s) (w : Fin L → Bool)
    {m : ℕ} (hm : m ≤ L) (hneg : s + walkHeight w m < 0) :
    ∃ j ≤ m, s + walkHeight w j = -1 := by
  induction m with
  | zero =>
    rw [walkHeight_zero, add_zero] at hneg
    omega
  | succ m ih =>
    by_cases hprev : s + walkHeight w m < 0
    · obtain ⟨j, hjm, hj⟩ := ih (by omega) hprev
      exact ⟨j, by omega, hj⟩
    · refine ⟨m + 1, le_rfl, ?_⟩
      rw [walkHeight_succ w (by omega)] at hneg ⊢
      cases hwm : w ⟨m, by omega⟩ <;> simp [hwm] at hneg ⊢ <;> omega

private def flipAfter {L : ℕ} (j : ℕ) (w : Fin L → Bool) : Fin L → Bool :=
  fun i => if i.val < j then w i else !w i

private lemma walkHeight_flipAfter_le {L : ℕ} (j : ℕ) (w : Fin L → Bool) :
    ∀ k ≤ j, walkHeight (flipAfter j w) k = walkHeight w k := by
  intro k hk
  unfold walkHeight
  apply Finset.sum_congr rfl; intro i _
  by_cases hik : i.val < k
  · have hij : i.val < j := by omega
    simp [hik, flipAfter, hij]
  · simp [hik]

private lemma walkHeight_flipAfter_ge {L : ℕ} (j : ℕ) (w : Fin L → Bool) :
    ∀ k, j ≤ k → k ≤ L →
      walkHeight (flipAfter j w) k = 2 * walkHeight w j - walkHeight w k := by
  intro k hjk hkL
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  induction d with
  | zero =>
    rw [add_zero, walkHeight_flipAfter_le j w j le_rfl]
    ring
  | succ d ih =>
    rw [show j + (d + 1) = j + d + 1 by omega] at hkL ⊢
    rw [walkHeight_succ (flipAfter j w) (by omega), walkHeight_succ w (by omega),
      ih (by omega) (by omega)]
    have hge : ¬ (j + d < j) := by omega
    unfold flipAfter
    simp only [hge, ↓reduceIte]
    cases w ⟨j + d, by omega⟩ <;> simp <;> ring

lemma reflection_principle (L : ℕ) {s t : ℤ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    nonnegWalkCard L s t + walkCard L s (-(t + 2)) = walkCard L s t := by
  classical
  let All := Finset.univ.filter (IsWalk (L := L) s t)
  let Good := Finset.univ.filter (IsNonnegWalk (L := L) s t)
  let Bad := Finset.univ.filter (fun w : Fin L → Bool => IsWalk s t w ∧ ∃ k ≤ L, s + walkHeight w k < 0)
  let Refl := Finset.univ.filter (IsWalk (L := L) s (-(t + 2)))
  have hdisj : Disjoint Good Bad := by
    rw [Finset.disjoint_left]
    intro w hg hb
    rw [Finset.mem_filter] at hg hb
    obtain ⟨k, hk, hneg⟩ := hb.2.2
    exact absurd (hg.2.2 k hk) (not_le.mpr hneg)
  have hunion : Good ∪ Bad = All := by
    ext w
    simp only [Good, Bad, All, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      IsNonnegWalk]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    · intro h1
      by_cases hnn : ∀ k ≤ L, 0 ≤ s + walkHeight w k
      · exact Or.inl ⟨h1, hnn⟩
      · push Not at hnn
        exact Or.inr ⟨h1, hnn⟩
  have hsum : nonnegWalkCard L s t + Bad.card = walkCard L s t := by
    change Good.card + Bad.card = All.card
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Bijection between Bad and Refl via reflection after first hit of -1
  let firstHit (w : Fin L → Bool) : ℕ :=
    if h : ∃ k ≤ L, s + walkHeight w k = -1 then Nat.find h else 0
  have hfirst_spec : ∀ w : Fin L → Bool, (∃ k ≤ L, s + walkHeight w k = -1) →
      firstHit w ≤ L ∧ s + walkHeight w (firstHit w) = -1 ∧
      ∀ k < firstHit w, s + walkHeight w k ≠ -1 := by
    intro w hw
    have hfh : firstHit w = Nat.find hw := dif_pos hw
    rw [hfh]
    refine ⟨(Nat.find_spec hw).1, (Nat.find_spec hw).2, fun k hk hz => ?_⟩
    exact Nat.find_min hw hk ⟨le_trans hk.le (Nat.find_spec hw).1, hz⟩
  have hfirst_eq : ∀ w : Fin L → Bool, (∃ k ≤ L, s + walkHeight w k = -1) →
      firstHit (flipAfter (firstHit w) w) = firstHit w := by
    intro w hw
    obtain ⟨hjL, hj_eq, hj_min⟩ := hfirst_spec w hw
    have hw' : ∃ k ≤ L, s + walkHeight (flipAfter (firstHit w) w) k = -1 :=
      ⟨firstHit w, hjL, by rw [walkHeight_flipAfter_le _ w _ le_rfl]; exact hj_eq⟩
    obtain ⟨hj'L, hj'_eq, hj'_min⟩ := hfirst_spec (flipAfter (firstHit w) w) hw'
    apply le_antisymm
    · by_contra hgt
      have hlt : firstHit w < firstHit (flipAfter (firstHit w) w) := by omega
      apply hj'_min (firstHit w) hlt
      rw [walkHeight_flipAfter_le _ w _ le_rfl]
      exact hj_eq
    · by_contra hgt
      have hlt : firstHit (flipAfter (firstHit w) w) < firstHit w := by omega
      apply hj_min (firstHit (flipAfter (firstHit w) w)) hlt
      rw [← walkHeight_flipAfter_le (firstHit w) w _ hlt.le]
      exact hj'_eq
  have hflip_inv : ∀ w : Fin L → Bool, (∃ k ≤ L, s + walkHeight w k = -1) →
      flipAfter (firstHit (flipAfter (firstHit w) w)) (flipAfter (firstHit w) w) = w := by
    intro w hw
    rw [hfirst_eq w hw]
    funext i
    unfold flipAfter
    split_ifs <;> simp
  have hBad_card : Bad.card = Refl.card := by
    refine Finset.card_bij (fun w _ => flipAfter (firstHit w) w) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_filter] at hw
      obtain ⟨k, hkL, hkneg⟩ := hw.2.2
      obtain ⟨j, hjk, hj⟩ := exists_hit_neg_one s hs w hkL hkneg
      have hex : ∃ m ≤ L, s + walkHeight w m = -1 := ⟨j, le_trans hjk hkL, hj⟩
      obtain ⟨hjL, hj_eq, _⟩ := hfirst_spec w hex
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold IsWalk
      rw [walkHeight_flipAfter_ge (firstHit w) w L hjL le_rfl]
      have hW : s + walkHeight w L = t := hw.2.1
      omega
    · intro w1 hw1 w2 hw2 heq
      rw [Finset.mem_filter] at hw1 hw2
      obtain ⟨k1, hk1L, hk1⟩ := hw1.2.2
      obtain ⟨j1, hj1k, hj1⟩ := exists_hit_neg_one s hs w1 hk1L hk1
      have hex1 : ∃ m ≤ L, s + walkHeight w1 m = -1 := ⟨j1, le_trans hj1k hk1L, hj1⟩
      obtain ⟨k2, hk2L, hk2⟩ := hw2.2.2
      obtain ⟨j2, hj2k, hj2⟩ := exists_hit_neg_one s hs w2 hk2L hk2
      have hex2 : ∃ m ≤ L, s + walkHeight w2 m = -1 := ⟨j2, le_trans hj2k hk2L, hj2⟩
      have h1 := hflip_inv w1 hex1
      have h2 := hflip_inv w2 hex2
      rw [← h1, ← h2, heq]
    · intro u hu
      rw [Finset.mem_filter] at hu
      have huW : s + walkHeight u L = -(t + 2) := hu.2
      have huneg : s + walkHeight u L < 0 := by omega
      obtain ⟨j, hjL, hj⟩ := exists_hit_neg_one s hs u le_rfl huneg
      have hex : ∃ m ≤ L, s + walkHeight u m = -1 := ⟨j, hjL, hj⟩
      obtain ⟨hj0L, hj0_eq, _⟩ := hfirst_spec u hex
      refine ⟨flipAfter (firstHit u) u, ?_, hflip_inv u hex⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, firstHit u, hj0L, ?_⟩
      · unfold IsWalk
        rw [walkHeight_flipAfter_ge (firstHit u) u L hj0L le_rfl]
        omega
      · rw [walkHeight_flipAfter_le _ u _ le_rfl]
        omega
  change nonnegWalkCard L s t + Refl.card = walkCard L s t
  rw [← hBad_card]
  exact hsum

/-! ### Part 2: Exact formulas for ballot numbers `B(k, a)` and middle walks `M(r, b)` -/

noncomputable def B (k a : ℕ) : ℕ := nonnegWalkCard k 0 (a : ℤ)
noncomputable def M (r b : ℕ) : ℕ := nonnegWalkCard (2 * r) (b : ℤ) (b : ℤ)

lemma B_eq_zero_of_odd {k a : ℕ} (h : (k + a) % 2 ≠ 0) : B k a = 0 := by
  have href := reflection_principle k (s := 0) (t := (a : ℤ)) le_rfl (Nat.cast_nonneg a)
  have hz : walkCard k 0 (a : ℤ) = 0 := walkCard_eq_zero_of_odd k 0 (a : ℤ) (by omega)
  unfold B
  omega

lemma B_eq_sub_choose (k j : ℕ) (hj : 2 * j ≤ k) :
    (B k (k - 2 * j) : ℝ) = (Nat.choose k j : ℝ) - (if j = 0 then 0 else (Nat.choose k (j - 1) : ℝ)) := by
  have href := reflection_principle k (s := 0) (t := ((k - 2 * j : ℕ) : ℤ)) le_rfl (Nat.cast_nonneg _)
  have hw1 : walkCard k 0 ((k - 2 * j : ℕ) : ℤ) = Nat.choose k j := by
    rw [walkCard_eq_choose k 0 ((k - 2 * j : ℕ) : ℤ) (k - j) (by omega)]
    exact Nat.choose_symm (by omega)
  have hw2 : walkCard k 0 (-(((k - 2 * j : ℕ) : ℤ) + 2)) = if j = 0 then 0 else Nat.choose k (j - 1) := by
    by_cases hj0 : j = 0
    · subst hj0
      rw [if_pos rfl]
      exact walkCard_eq_zero_of_lt k 0 _ (by omega)
    · rw [if_neg hj0]
      exact walkCard_eq_choose k 0 _ (j - 1) (by omega)
  have hnat : B k (k - 2 * j) + (if j = 0 then 0 else Nat.choose k (j - 1)) = Nat.choose k j := by
    unfold B
    rw [← hw1, ← hw2]
    exact href
  have hreal : (B k (k - 2 * j) : ℝ) + ((if j = 0 then 0 else Nat.choose k (j - 1) : ℕ) : ℝ) =
      (Nat.choose k j : ℝ) := by exact_mod_cast hnat
  split_ifs at hreal ⊢
  · simp_all
  · linarith

lemma M_add_choose (r b : ℕ) :
    M r b + Nat.choose (2 * r) (r + b + 1) = Nat.choose (2 * r) r := by
  have href := reflection_principle (2 * r) (s := (b : ℤ)) (t := (b : ℤ))
    (Nat.cast_nonneg b) (Nat.cast_nonneg b)
  have hw1 : walkCard (2 * r) (b : ℤ) (b : ℤ) = Nat.choose (2 * r) r :=
    walkCard_eq_choose (2 * r) b b r (by omega)
  have hw2 : walkCard (2 * r) (b : ℤ) (-((b : ℤ) + 2)) = Nat.choose (2 * r) (r + b + 1) := by
    by_cases hle : b + 1 ≤ r
    · rw [walkCard_eq_choose (2 * r) b (-(b + 2)) (r - (b + 1)) (by omega)]
      have hsym := Nat.choose_symm (n := 2 * r) (k := r - (b + 1)) (by omega)
      rw [show 2 * r - (r - (b + 1)) = r + b + 1 by omega] at hsym
      exact hsym.symm
    · rw [walkCard_eq_zero_of_lt (2 * r) b (-(b + 2)) (by omega)]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm
  unfold M
  rw [← hw1, ← hw2]
  exact href

/-! ### Part 3: Combinatorial decomposition of `markedEdgeTotal n` -/

private def glueMarked {n k : ℕ} (hk : k < n) (dir : Bool)
    (L : Fin k → Bool) (W : Fin (2 * (n - 1 - k)) → Bool) (R : Fin k → Bool) :
    Fin (2 * n) → Bool := fun i =>
  if h1 : i.val < k then L ⟨i.val, h1⟩
  else if h2 : i.val = k then dir
  else if h3 : i.val < 2 * n - 1 - k then W ⟨i.val - (k + 1), by omega⟩
  else if h4 : i.val = 2 * n - 1 - k then !dir
  else !R ⟨2 * n - 1 - i.val, by have := i.isLt; omega⟩

private lemma walkHeight_glue_left {n k : ℕ} (hk : k < n) (dir : Bool)
    (L : Fin k → Bool) (W : Fin (2 * (n - 1 - k)) → Bool) (R : Fin k → Bool) :
    ∀ j ≤ k, height (glueMarked hk dir L W R) j = walkHeight L j := by
  intro j
  induction j with
  | zero => intro _; simp [height, walkHeight]
  | succ j ih =>
    intro hj
    change walkHeight (glueMarked hk dir L W R) (j + 1) = walkHeight L (j + 1)
    rw [walkHeight_succ _ (by omega), walkHeight_succ L (by omega)]
    have hprev : walkHeight (glueMarked hk dir L W R) j = walkHeight L j := ih (by omega)
    rw [hprev]
    have hval : glueMarked hk dir L W R ⟨j, by omega⟩ = L ⟨j, by omega⟩ := by
      unfold glueMarked
      have h1 : j < k := by omega
      simp [h1]
    rw [hval]

private lemma walkHeight_glue_mid {n k : ℕ} (hk : k < n) (dir : Bool)
    (L : Fin k → Bool) (W : Fin (2 * (n - 1 - k)) → Bool) (R : Fin k → Bool) :
    ∀ j ≤ 2 * (n - 1 - k),
      height (glueMarked hk dir L W R) (k + 1 + j) =
        walkHeight L k + (if dir then 1 else -1) + walkHeight W j := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [add_zero, walkHeight_zero, add_zero]
    change walkHeight (glueMarked hk dir L W R) (k + 1) = _
    rw [walkHeight_succ _ (by omega)]
    have hL : walkHeight (glueMarked hk dir L W R) k = walkHeight L k :=
      walkHeight_glue_left hk dir L W R k le_rfl
    rw [hL]
    have hval : glueMarked hk dir L W R ⟨k, by omega⟩ = dir := by
      unfold glueMarked
      simp
    rw [hval]
  | succ j ih =>
    intro hj
    change walkHeight (glueMarked hk dir L W R) (k + 1 + (j + 1)) = _
    rw [show k + 1 + (j + 1) = k + 1 + j + 1 by omega, walkHeight_succ _ (by omega),
      walkHeight_succ W (by omega)]
    have hprev : walkHeight (glueMarked hk dir L W R) (k + 1 + j) = _ := ih (by omega)
    rw [hprev]
    have hval : glueMarked hk dir L W R ⟨k + 1 + j, by omega⟩ = W ⟨j, by omega⟩ := by
      unfold glueMarked
      have h1 : ¬ (k + 1 + j < k) := by omega
      have h2 : ¬ (k + 1 + j = k) := by omega
      have h3 : k + 1 + j < 2 * n - 1 - k := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      apply congrArg W; ext; dsimp only; omega
    rw [hval]
    ring

private lemma walkHeight_glue_right {n k : ℕ} (hk : k < n) (dir : Bool)
    (L : Fin k → Bool) (W : Fin (2 * (n - 1 - k)) → Bool) (R : Fin k → Bool)
    (hL : walkHeight L k = walkHeight R k) (hW : walkHeight W (2 * (n - 1 - k)) = 0) :
    ∀ j ≤ k, height (glueMarked hk dir L W R) (2 * n - j) = walkHeight R j := by
  have hbase : height (glueMarked hk dir L W R) (2 * n - k) = walkHeight R k := by
    have hstep : 2 * n - k = (2 * n - 1 - k) + 1 := by omega
    change walkHeight (glueMarked hk dir L W R) (2 * n - k) = _
    rw [hstep, walkHeight_succ _ (by omega)]
    have hmid : walkHeight (glueMarked hk dir L W R) (2 * n - 1 - k) =
        walkHeight L k + (if dir then 1 else -1) := by
      have hm := walkHeight_glue_mid hk dir L W R (2 * (n - 1 - k)) le_rfl
      rw [show k + 1 + 2 * (n - 1 - k) = 2 * n - 1 - k by omega, hW, add_zero] at hm
      exact hm
    rw [hmid, hL]
    have hval : glueMarked hk dir L W R ⟨2 * n - 1 - k, by omega⟩ = !dir := by
      unfold glueMarked
      have h1 : ¬ (2 * n - 1 - k < k) := by omega
      have h2 : ¬ (2 * n - 1 - k = k) := by omega
      simp [h1, h2]
    rw [hval]
    cases dir <;> simp
  -- Induction downward from j = k via d = k - j
  intro j hj
  obtain ⟨d, hd⟩ : ∃ d, j = k - d ∧ d ≤ k := ⟨k - j, by omega, by omega⟩
  rcases hd with ⟨rfl, hdk⟩
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
    have hstep : 2 * n - (k - (d + 1)) = (2 * n - (k - d)) + 1 := by omega
    change walkHeight (glueMarked hk dir L W R) (2 * n - (k - (d + 1))) = _
    rw [hstep, walkHeight_succ _ (by omega)]
    have hprev : walkHeight (glueMarked hk dir L W R) (2 * n - (k - d)) = walkHeight R (k - d) :=
      ih (by omega) (by omega)
    rw [hprev]
    have hRstep : k - d = (k - (d + 1)) + 1 := by omega
    have hR := walkHeight_succ R (k := k - (d + 1)) (by omega)
    rw [← hRstep] at hR
    have hval : glueMarked hk dir L W R ⟨2 * n - (k - d), by omega⟩ = !R ⟨k - (d + 1), by omega⟩ := by
      unfold glueMarked
      have h1 : ¬ (2 * n - (k - d) < k) := by omega
      have h2 : ¬ (2 * n - (k - d) = k) := by omega
      have h3 : ¬ (2 * n - (k - d) < 2 * n - 1 - k) := by omega
      have h4 : ¬ (2 * n - (k - d) = 2 * n - 1 - k) := by omega
      simp only [h1, h2, h3, h4, ↓reduceDIte]
      apply congrArg (fun x => !R x); ext; dsimp only; omega
    rw [hval, hR]
    cases R ⟨k - (d + 1), by omega⟩ <;> simp

private lemma walkHeight_rev_suffix {n k : ℕ} (hk : k < n) (p : Fin (2 * n) → Bool)
    (hp0 : height p (2 * n) = 0) :
    ∀ j ≤ k, walkHeight (fun i : Fin k => !p ⟨2 * n - 1 - i.val, by have := i.isLt; omega⟩) j =
      height p (2 * n - j) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [walkHeight_zero, Nat.sub_zero, hp0]
  | succ j ih =>
    intro hj
    rw [walkHeight_succ _ (by omega), ih (by omega)]
    have hstep : 2 * n - j = (2 * n - (j + 1)) + 1 := by omega
    have hp := walkHeight_succ p (k := 2 * n - (j + 1)) (by omega)
    rw [← hstep] at hp
    change walkHeight p (2 * n - j) + _ = walkHeight p (2 * n - (j + 1))
    rw [hp]
    have hidx : (⟨2 * n - 1 - j, by omega⟩ : Fin (2 * n)) = ⟨2 * n - (j + 1), by omega⟩ := by
      ext; dsimp only; omega
    rw [hidx]
    cases p ⟨2 * n - (j + 1), by omega⟩ <;> simp

private lemma walkHeight_mid_slice {n k : ℕ} (hk : k < n) (p : Fin (2 * n) → Bool) :
    ∀ j ≤ 2 * (n - 1 - k),
      height p (k + 1) + walkHeight (fun i : Fin (2 * (n - 1 - k)) => p ⟨k + 1 + i.val, by have := i.isLt; omega⟩) j =
        height p (k + 1 + j) := by
  intro j
  induction j with
  | zero => intro _; simp [walkHeight_zero]
  | succ j ih =>
    intro hj
    rw [walkHeight_succ _ (by omega), ← add_assoc, ih (by omega)]
    change walkHeight p (k + 1 + j) + _ = walkHeight p (k + 1 + (j + 1))
    rw [show k + 1 + (j + 1) = k + 1 + j + 1 by omega, walkHeight_succ p (by omega)]

lemma marked_slice_card {n k : ℕ} (hk : k < n) :
    (by classical exact (Finset.univ.filter fun p : Fin (2 * n) → Bool =>
      IsDyck p ∧ height p k = height p (2 * n - k) ∧
        height p (k + 1) = height p (2 * n - (k + 1))).card) =
    ∑ a ∈ Finset.range (k + 1),
      B k a * B k a * (M (n - 1 - k) (a + 1) + if 1 ≤ a then M (n - 1 - k) (a - 1) else 0) := by
  classical
  let LHS := { p : Fin (2 * n) → Bool //
    IsDyck p ∧ height p k = height p (2 * n - k) ∧ height p (k + 1) = height p (2 * n - (k + 1)) }
  let NW (L : ℕ) (s t : ℤ) := { w : Fin L → Bool // IsNonnegWalk s t w }
  let midType (a : ℕ) :=
    NW (2 * (n - 1 - k)) ((a + 1 : ℕ) : ℤ) ((a + 1 : ℕ) : ℤ) ⊕
      ({ _u : Unit // 1 ≤ a } × NW (2 * (n - 1 - k)) ((a - 1 : ℕ) : ℤ) ((a - 1 : ℕ) : ℤ))
  let RHS := Σ a : Fin (k + 1), NW k 0 (a.val : ℤ) × NW k 0 (a.val : ℤ) × midType a.val
  let toRHS : LHS → RHS := fun ⟨p, hp, heq1, heq2⟩ =>
    have hge0 : 0 ≤ height p k := hp.2 k (by omega)
    have hlek : height p k ≤ k := walkHeight_le p k (by omega)
    let a : Fin (k + 1) := ⟨(height p k).toNat, by omega⟩
    have ha : (a.val : ℤ) = height p k := Int.toNat_of_nonneg hge0
    let L : Fin k → Bool := fun i => p ⟨i.val, by omega⟩
    have hLh : ∀ j ≤ k, walkHeight L j = height p j := fun j hj => by
      induction j with
      | zero => simp [walkHeight_zero, height]
      | succ j ih =>
        change walkHeight L (j + 1) = walkHeight p (j + 1)
        rw [walkHeight_succ L (by omega), walkHeight_succ p (by omega)]
        have hprev : walkHeight L j = walkHeight p j := ih (by omega)
        rw [hprev]
    have hL : IsNonnegWalk 0 (a.val : ℤ) L :=
      ⟨by unfold IsWalk; rw [zero_add, hLh k le_rfl, ha],
       fun j hj => by rw [zero_add, hLh j hj]; exact hp.2 j (by omega)⟩
    let R : Fin k → Bool := fun i => !p ⟨2 * n - 1 - i.val, by have := i.isLt; omega⟩
    have hRh : ∀ j ≤ k, walkHeight R j = height p (2 * n - j) := walkHeight_rev_suffix hk p hp.1
    have hR : IsNonnegWalk 0 (a.val : ℤ) R :=
      ⟨by unfold IsWalk; rw [zero_add, hRh k le_rfl, ← heq1, ha],
       fun j hj => by rw [zero_add, hRh j hj]; exact hp.2 (2 * n - j) (by omega)⟩
    let W : Fin (2 * (n - 1 - k)) → Bool := fun i => p ⟨k + 1 + i.val, by have := i.isLt; omega⟩
    have hWh : ∀ j ≤ 2 * (n - 1 - k), height p (k + 1) + walkHeight W j = height p (k + 1 + j) :=
      walkHeight_mid_slice hk p
    have hk1 : height p (k + 1) = (a.val : ℤ) + (if p ⟨k, by omega⟩ = true then 1 else -1) := by
      change walkHeight p (k + 1) = _
      rw [walkHeight_succ p (by omega)]
      change height p k + _ = _
      rw [ha]
    let hmid : midType a.val :=
      if hd : p ⟨k, by omega⟩ = true then
        have hk1' : height p (k + 1) = ((a.val + 1 : ℕ) : ℤ) := by
          rw [hk1, if_pos hd]; push_cast; rfl
        have hW : IsNonnegWalk ((a.val + 1 : ℕ) : ℤ) ((a.val + 1 : ℕ) : ℤ) W := by
          constructor
          · unfold IsWalk
            rw [← hk1', hWh (2 * (n - 1 - k)) le_rfl,
              show k + 1 + 2 * (n - 1 - k) = 2 * n - (k + 1) by omega, ← heq2, hk1']
          · intro j hj
            rw [← hk1', hWh j hj]
            exact hp.2 _ (by omega)
        Sum.inl ⟨W, hW⟩
      else
        have h1a : 1 ≤ a.val := by
          have := hp.2 (k + 1) (by omega)
          rw [hk1, if_neg hd] at this; omega
        have hk1' : height p (k + 1) = ((a.val - 1 : ℕ) : ℤ) := by
          rw [hk1, if_neg hd]; omega
        have hW : IsNonnegWalk ((a.val - 1 : ℕ) : ℤ) ((a.val - 1 : ℕ) : ℤ) W := by
          constructor
          · unfold IsWalk
            rw [← hk1', hWh (2 * (n - 1 - k)) le_rfl,
              show k + 1 + 2 * (n - 1 - k) = 2 * n - (k + 1) by omega, ← heq2, hk1']
          · intro j hj
            rw [← hk1', hWh j hj]
            exact hp.2 _ (by omega)
        Sum.inr ⟨⟨(), h1a⟩, ⟨W, hW⟩⟩
    ⟨a, ⟨L, hL⟩, ⟨R, hR⟩, hmid⟩
  let ofRHS : RHS → LHS := fun ⟨a, ⟨L, hL⟩, ⟨R, hR⟩, dW⟩ =>
    have hL_end : walkHeight L k = (a.val : ℤ) := by simpa [IsWalk] using hL.1
    have hR_end : walkHeight R k = (a.val : ℤ) := by simpa [IsWalk] using hR.1
    match dW with
    | Sum.inl ⟨W, hW⟩ =>
      have hW_end : walkHeight W (2 * (n - 1 - k)) = 0 := by
        have := hW.1; unfold IsWalk at this; omega
      let p := glueMarked hk true L W R
      have hp_dyck : IsDyck p := by
        constructor
        · have hr := walkHeight_glue_right hk true L W R (hL_end.trans hR_end.symm) hW_end 0 (Nat.zero_le k)
          simpa [walkHeight_zero] using hr
        · intro j hj
          by_cases h1 : j ≤ k
          · rw [walkHeight_glue_left hk true L W R j h1]
            simpa using hL.2 j h1
          · by_cases h2 : j ≤ 2 * n - 1 - k
            · have hm := walkHeight_glue_mid hk true L W R (j - (k + 1)) (by omega)
              rw [show k + 1 + (j - (k + 1)) = j by omega, hL_end] at hm
              rw [hm]
              have := hW.2 (j - (k + 1)) (by omega)
              simpa [add_assoc] using this
            · have hr := walkHeight_glue_right hk true L W R (hL_end.trans hR_end.symm) hW_end (2 * n - j) (by omega)
              rw [show 2 * n - (2 * n - j) = j by omega] at hr
              rw [hr]
              simpa using hR.2 (2 * n - j) (by omega)
      have heq1 : height p k = height p (2 * n - k) := by
        rw [walkHeight_glue_left hk true L W R k le_rfl,
          walkHeight_glue_right hk true L W R (hL_end.trans hR_end.symm) hW_end k le_rfl,
          hL_end, hR_end]
      have heq2 : height p (k + 1) = height p (2 * n - (k + 1)) := by
        have hm0 := walkHeight_glue_mid hk true L W R 0 (Nat.zero_le _)
        have hm1 := walkHeight_glue_mid hk true L W R (2 * (n - 1 - k)) le_rfl
        rw [add_zero, walkHeight_zero, add_zero] at hm0
        rw [show k + 1 + 2 * (n - 1 - k) = 2 * n - (k + 1) by omega, hW_end, add_zero] at hm1
        rw [hm0, hm1]
      ⟨p, hp_dyck, heq1, heq2⟩
    | Sum.inr ⟨⟨_, h1a⟩, ⟨W, hW⟩⟩ =>
      have hW_end : walkHeight W (2 * (n - 1 - k)) = 0 := by
        have := hW.1; unfold IsWalk at this; omega
      let p := glueMarked hk false L W R
      have hp_dyck : IsDyck p := by
        constructor
        · have hr := walkHeight_glue_right hk false L W R (hL_end.trans hR_end.symm) hW_end 0 (Nat.zero_le k)
          simpa [walkHeight_zero] using hr
        · intro j hj
          by_cases h1 : j ≤ k
          · rw [walkHeight_glue_left hk false L W R j h1]
            simpa using hL.2 j h1
          · by_cases h2 : j ≤ 2 * n - 1 - k
            · have hm := walkHeight_glue_mid hk false L W R (j - (k + 1)) (by omega)
              rw [show k + 1 + (j - (k + 1)) = j by omega, hL_end] at hm
              rw [hm]
              have := hW.2 (j - (k + 1)) (by omega)
              simp only [Bool.false_eq_true, ↓reduceIte]
              omega
            · have hr := walkHeight_glue_right hk false L W R (hL_end.trans hR_end.symm) hW_end (2 * n - j) (by omega)
              rw [show 2 * n - (2 * n - j) = j by omega] at hr
              rw [hr]
              simpa using hR.2 (2 * n - j) (by omega)
      have heq1 : height p k = height p (2 * n - k) := by
        rw [walkHeight_glue_left hk false L W R k le_rfl,
          walkHeight_glue_right hk false L W R (hL_end.trans hR_end.symm) hW_end k le_rfl,
          hL_end, hR_end]
      have heq2 : height p (k + 1) = height p (2 * n - (k + 1)) := by
        have hm0 := walkHeight_glue_mid hk false L W R 0 (Nat.zero_le _)
        have hm1 := walkHeight_glue_mid hk false L W R (2 * (n - 1 - k)) le_rfl
        rw [add_zero, walkHeight_zero, add_zero] at hm0
        rw [show k + 1 + 2 * (n - 1 - k) = 2 * n - (k + 1) by omega, hW_end, add_zero] at hm1
        rw [hm0, hm1]
      ⟨p, hp_dyck, heq1, heq2⟩
  have hleft : Function.LeftInverse ofRHS toRHS := by
    rintro ⟨p, hp, heq1, heq2⟩
    apply Subtype.ext
    funext i
    have hdir_opp : p ⟨2 * n - 1 - k, by omega⟩ = !p ⟨k, by omega⟩ := by
      have hs1 := walkHeight_succ p (k := k) (by omega)
      have hs2 := walkHeight_succ p (k := 2 * n - 1 - k) (by omega)
      rw [show 2 * n - 1 - k + 1 = 2 * n - k by omega] at hs2
      have heq2' : height p (k + 1) = height p (2 * n - 1 - k) := by
        rw [heq2, show 2 * n - (k + 1) = 2 * n - 1 - k by omega]
      change height p (k + 1) = height p k + _ at hs1
      change height p (2 * n - k) = height p (2 * n - 1 - k) + _ at hs2
      cases hd1 : p ⟨k, by omega⟩ <;> cases hd2 : p ⟨2 * n - 1 - k, by omega⟩ <;>
        simp_all <;> omega
    dsimp only [toRHS, ofRHS]
    by_cases hd : p ⟨k, by omega⟩ = true
    · simp only [dif_pos hd]
      rw [glueMarked]
      split_ifs with h1 h2 h3 h4
      · rfl
      · exact hd.symm.trans (congrArg p (Fin.ext h2.symm))
      · apply congrArg p; ext; dsimp only; omega
      · have hnot : (!true) = p ⟨2 * n - 1 - k, by omega⟩ := by rw [hdir_opp, hd]
        rw [hnot]; exact congrArg p (Fin.ext h4.symm)
      · simp only [Bool.not_not]
        apply congrArg p; ext; dsimp only; omega
    · simp only [dif_neg hd]
      have hdf : p ⟨k, by omega⟩ = false := Bool.eq_false_iff.mpr hd
      rw [glueMarked]
      split_ifs with h1 h2 h3 h4
      · rfl
      · exact hdf.symm.trans (congrArg p (Fin.ext h2.symm))
      · apply congrArg p; ext; dsimp only; omega
      · have hnot : (!false) = p ⟨2 * n - 1 - k, by omega⟩ := by rw [hdir_opp, hdf]
        rw [hnot]; exact congrArg p (Fin.ext h4.symm)
      · simp only [Bool.not_not]
        apply congrArg p; ext; dsimp only; omega
  have hright : Function.RightInverse ofRHS toRHS := by
    have haux : ∀ {a1 a2 : Fin (k + 1)} (_ha : a1 = a2)
        (x1 : NW k 0 a1.val × NW k 0 a1.val × midType a1.val)
        (x2 : NW k 0 a2.val × NW k 0 a2.val × midType a2.val),
        x1.1.1 = x2.1.1 → x1.2.1.1 = x2.2.1.1 →
        (match x1.2.2, x2.2.2 with
         | Sum.inl w1, Sum.inl w2 => w1.1 = w2.1
         | Sum.inr ⟨_, w1⟩, Sum.inr ⟨_, w2⟩ => w1.1 = w2.1
         | _, _ => False) →
        HEq x1 x2 := by
      rintro a1 _ rfl ⟨⟨L1, _⟩, ⟨R1, _⟩, m1⟩ ⟨⟨L2, _⟩, ⟨R2, _⟩, m2⟩ hL12 hR12 hm
      subst hL12; subst hR12
      rcases m1 with ⟨W1, _⟩ | ⟨⟨⟨⟩, _⟩, ⟨W1, _⟩⟩ <;> rcases m2 with ⟨W2, _⟩ | ⟨⟨⟨⟩, _⟩, ⟨W2, _⟩⟩
      · dsimp only at hm; subst hm; rfl
      · exact False.elim hm
      · exact False.elim hm
      · dsimp only at hm; subst hm; rfl
    rintro ⟨a, ⟨L, hL⟩, ⟨R, hR⟩, dW⟩
    have hL_end : walkHeight L k = (a.val : ℤ) := by simpa [IsWalk] using hL.1
    rcases dW with ⟨W, hW⟩ | ⟨⟨⟨⟩, h1a⟩, ⟨W, hW⟩⟩
    · have ha_eq : (⟨(height (glueMarked hk true L W R) k).toNat, by
          have := walkHeight_glue_left hk true L W R k le_rfl; rw [this, hL_end]; exact a.isLt⟩ : Fin (k + 1)) = a := by
        ext; dsimp only
        rw [walkHeight_glue_left hk true L W R k le_rfl, hL_end]; simp
      refine Sigma.ext ha_eq (haux ha_eq _ _ ?_ ?_ ?_)
      · funext i; dsimp only [toRHS, ofRHS]; rw [glueMarked]; simp [i.isLt]
      · funext i; dsimp only [toRHS, ofRHS]; rw [glueMarked]
        have h1 : ¬ (2 * n - 1 - i.val < k) := by have := i.isLt; omega
        have h2 : ¬ (2 * n - 1 - i.val = k) := by have := i.isLt; omega
        have h3 : ¬ (2 * n - 1 - i.val < 2 * n - 1 - k) := by have := i.isLt; omega
        have h4 : ¬ (2 * n - 1 - i.val = 2 * n - 1 - k) := by have := i.isLt; omega
        simp only [h1, h2, h3, h4, ↓reduceDIte, Bool.not_not]
        apply congrArg R; ext; dsimp only; omega
      · dsimp only [toRHS, ofRHS]
        have hdir : glueMarked hk true L W R ⟨k, by omega⟩ = true := by rw [glueMarked]; simp
        simp only [hdir, ↓reduceDIte]
        funext i; rw [glueMarked]
        have h1 : ¬ (k + 1 + i.val < k) := by omega
        have h2 : ¬ (k + 1 + i.val = k) := by omega
        have h3 : k + 1 + i.val < 2 * n - 1 - k := by have := i.isLt; omega
        simp only [h1, h2, h3, ↓reduceDIte]
        apply congrArg W; ext; dsimp only; omega
    · have ha_eq : (⟨(height (glueMarked hk false L W R) k).toNat, by
          have := walkHeight_glue_left hk false L W R k le_rfl; rw [this, hL_end]; exact a.isLt⟩ : Fin (k + 1)) = a := by
        ext; dsimp only
        rw [walkHeight_glue_left hk false L W R k le_rfl, hL_end]; simp
      refine Sigma.ext ha_eq (haux ha_eq _ _ ?_ ?_ ?_)
      · funext i; dsimp only [toRHS, ofRHS]; rw [glueMarked]; simp [i.isLt]
      · funext i; dsimp only [toRHS, ofRHS]; rw [glueMarked]
        have h1 : ¬ (2 * n - 1 - i.val < k) := by have := i.isLt; omega
        have h2 : ¬ (2 * n - 1 - i.val = k) := by have := i.isLt; omega
        have h3 : ¬ (2 * n - 1 - i.val < 2 * n - 1 - k) := by have := i.isLt; omega
        have h4 : ¬ (2 * n - 1 - i.val = 2 * n - 1 - k) := by have := i.isLt; omega
        simp only [h1, h2, h3, h4, ↓reduceDIte, Bool.not_not]
        apply congrArg R; ext; dsimp only; omega
      · dsimp only [toRHS, ofRHS]
        have hdir : glueMarked hk false L W R ⟨k, by omega⟩ = false := by rw [glueMarked]; simp
        simp only [hdir, Bool.false_eq_true, ↓reduceDIte]
        funext i; rw [glueMarked]
        have h1 : ¬ (k + 1 + i.val < k) := by omega
        have h2 : ¬ (k + 1 + i.val = k) := by omega
        have h3 : k + 1 + i.val < 2 * n - 1 - k := by have := i.isLt; omega
        simp only [h1, h2, h3, ↓reduceDIte]
        apply congrArg W; ext; dsimp only; omega
  have eqv : LHS ≃ RHS := ⟨toRHS, ofRHS, hleft, hright⟩
  have hcardL : (Finset.univ.filter fun p : Fin (2 * n) → Bool =>
      IsDyck p ∧ height p k = height p (2 * n - k) ∧
        height p (k + 1) = height p (2 * n - (k + 1))).card = Fintype.card LHS := by
    simp [LHS, Fintype.card_subtype]
  have hcardNW : ∀ (L : ℕ) (s t : ℤ), Fintype.card (NW L s t) = nonnegWalkCard L s t := fun L s t => by
    simp [NW, nonnegWalkCard, Fintype.card_subtype]
  rw [hcardL, Fintype.card_congr eqv, Fintype.card_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun a => Fintype.card (NW k 0 a × NW k 0 a × midType a))]
  apply Finset.sum_congr rfl; intro a _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_sum, Fintype.card_prod,
    hcardNW, hcardNW, hcardNW]
  have hunit : Fintype.card { _u : Unit // 1 ≤ a } = if 1 ≤ a then 1 else 0 := by
    by_cases h1 : 1 ≤ a <;> simp [Fintype.card_subtype, h1]
  rw [hunit]
  change B k a * (B k a * (M (n - 1 - k) (a + 1) + (if 1 ≤ a then 1 else 0) * M (n - 1 - k) (a - 1))) = _
  split_ifs <;> ring

noncomputable def myMarkedTotal (n : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ Finset.univ.filter (IsDyck (n := n)), (symmetryDegree p : ℝ)

lemma myMarkedTotal_eq_sum (n : ℕ) :
    myMarkedTotal n = ∑ k ∈ Finset.range n, ∑ a ∈ Finset.range (k + 1),
      (B k a : ℝ) ^ 2 *
        ((M (n - 1 - k) (a + 1) : ℝ) + if 1 ≤ a then (M (n - 1 - k) (a - 1) : ℝ) else 0) := by
  classical
  unfold myMarkedTotal symmetryDegree
  simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k hk
  have hkn : k < n := Finset.mem_range.mp hk
  have hfilt : (∑ p ∈ Finset.univ.filter (IsDyck (n := n)),
      if height p k = height p (2 * n - k) ∧ height p (k + 1) = height p (2 * n - (k + 1)) then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun p : Fin (2 * n) → Bool =>
        IsDyck p ∧ height p k = height p (2 * n - k) ∧
          height p (k + 1) = height p (2 * n - (k + 1))).card : ℝ) := by
    rw [Finset.sum_boole, Finset.filter_filter]
  rw [hfilt, marked_slice_card hkn]
  push_cast
  apply Finset.sum_congr rfl; intro a _
  split_ifs <;> ring

/-! ### Part 4: Exact generating function for `M(r, b)` and weighted ballot identity -/

lemma centralBinom_le_four_pow (r : ℕ) : (Nat.choose (2 * r) r : ℝ) ≤ (4 : ℝ) ^ r := by
  have hle : Nat.choose (2 * r) r ≤ 2 ^ (2 * r) := by
    calc Nat.choose (2 * r) r ≤ ∑ j ∈ Finset.range (2 * r + 1), Nat.choose (2 * r) j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (2 * r) := Nat.sum_range_choose (2 * r)
  have h4 : (2 ^ (2 * r) : ℕ) = 4 ^ r := by rw [pow_mul]; norm_num
  rw [h4] at hle
  exact_mod_cast hle

lemma choose_le_four_pow (r d : ℕ) : (Nat.choose (2 * r) (r + d) : ℝ) ≤ (4 : ℝ) ^ r := by
  by_cases h : r + d ≤ 2 * r
  · have hle : Nat.choose (2 * r) (r + d) ≤ 2 ^ (2 * r) := by
      calc Nat.choose (2 * r) (r + d) ≤ ∑ j ∈ Finset.range (2 * r + 1), Nat.choose (2 * r) j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ (2 * r) := Nat.sum_range_choose (2 * r)
    have h4 : (2 ^ (2 * r) : ℕ) = 4 ^ r := by rw [pow_mul]; norm_num
    rw [h4] at hle
    exact_mod_cast hle
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    positivity

lemma summable_D_norm (d : ℕ) {z : ℝ} (hz : |z| < 1 / 4) :
    Summable (fun r : ℕ => ‖(Nat.choose (2 * r) (r + d) : ℝ) * z ^ r‖) := by
  have hr_nonneg : 0 ≤ 4 * |z| := by positivity
  have hr_lt : 4 * |z| < 1 := by linarith
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
    (summable_geometric_of_lt_one hr_nonneg hr_lt)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), norm_pow, Real.norm_eq_abs,
    mul_pow]
  exact mul_le_mul_of_nonneg_right (choose_le_four_pow r d) (pow_nonneg (abs_nonneg z) r)

noncomputable def D_series (d : ℕ) (z : ℝ) : ℝ :=
  ∑' r : ℕ, (Nat.choose (2 * r) (r + d) : ℝ) * z ^ r

lemma catalan_mul_succ_real (r : ℕ) :
    (catalan r : ℝ) * (r + 1) = (Nat.choose (2 * r) r : ℝ) := by
  have hdvd : r + 1 ∣ Nat.centralBinom r := Nat.succ_dvd_centralBinom r
  have hcat : catalan r * (r + 1) = Nat.centralBinom r := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.div_mul_cancel hdvd
  have hcb : Nat.centralBinom r = Nat.choose (2 * r) r := rfl
  rw [hcb] at hcat
  exact_mod_cast hcat

lemma catalan_eq_sub_choose (r : ℕ) :
    (catalan r : ℝ) = (Nat.choose (2 * r) r : ℝ) - (Nat.choose (2 * r) (r + 1) : ℝ) := by
  have h1 := catalan_mul_succ_real r
  have h2 : (Nat.choose (2 * r) (r + 1) : ℝ) * (r + 1) = (Nat.choose (2 * r) r : ℝ) * r := by
    have hnat := Nat.choose_succ_right_eq (2 * r) r
    have : 2 * r - r = r := by omega
    rw [this] at hnat
    have hcast : ((Nat.choose (2 * r) (r + 1) * (r + 1) : ℕ) : ℝ) =
        ((Nat.choose (2 * r) r * r : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa using hcast
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  apply mul_right_cancel₀ hr1
  linear_combination h1 + h2

lemma catalan_div_four_pow (r : ℕ) :
    (catalan r : ℝ) / 4 ^ r =
      2 * ((Nat.choose (2 * r) r : ℝ) / 4 ^ r - (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) / 4 ^ (r + 1)) := by
  have hrec : ((r : ℝ) + 1) * (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) =
      2 * (2 * (r : ℝ) + 1) * (Nat.choose (2 * r) r : ℝ) := by
    have h := Nat.succ_mul_centralBinom_succ r
    change (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) = 2 * (2 * r + 1) * Nat.choose (2 * r) r at h
    exact_mod_cast h
  have hcat := catalan_mul_succ_real r
  have h4 : (4 : ℝ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_succ (4 : ℝ) r]
  field_simp [h4]
  apply mul_right_cancel₀ hr1
  linear_combination 4 * hcat + 2 * hrec

lemma catalan_tsum_le_two {z : ℝ} (hz0 : 0 < z) (hz : z < 1 / 4) :
    (∑' r : ℕ, (catalan r : ℝ) * z ^ r) ≤ 2 := by
  have hsum : Summable (fun r : ℕ => (catalan r : ℝ) * z ^ r) := by
    have h0 := (summable_D_norm 0 (by rw [abs_of_pos hz0]; exact hz)).of_norm
    have h1 := (summable_D_norm 1 (by rw [abs_of_pos hz0]; exact hz)).of_norm
    have hsub := h0.sub h1
    refine hsub.congr fun r => ?_
    rw [catalan_eq_sub_choose r]; ring
  apply hsum.tsum_le_of_sum_range_le
  intro N
  calc ∑ r ∈ Finset.range N, (catalan r : ℝ) * z ^ r
      ≤ ∑ r ∈ Finset.range N, (catalan r : ℝ) / 4 ^ r := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [div_eq_mul_inv, ← inv_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hz0.le (by linarith) r) (Nat.cast_nonneg _)
    _ = 2 * (1 - (Nat.choose (2 * N) N : ℝ) / 4 ^ N) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, catalan_div_four_pow N]
          ring
    _ ≤ 2 := by
        have hpos : 0 ≤ (Nat.choose (2 * N) N : ℝ) / 4 ^ N := by positivity
        linarith

lemma catalan_tsum_eq {z : ℝ} (hz0 : 0 < z) (hz : z < 1 / 4) :
    let w := (1 - Real.sqrt (1 - 4 * z)) / (1 + Real.sqrt (1 - 4 * z))
    (∑' r : ℕ, (catalan r : ℝ) * z ^ r) = 1 + w := by
  intro w
  let C := ∑' r : ℕ, (catalan r : ℝ) * z ^ r
  have hnorm : Summable (fun r : ℕ => ‖(catalan r : ℝ) * z ^ r‖) := by
    have h0 := summable_D_norm 0 (by rw [abs_of_pos hz0]; exact hz)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) h0
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    rw [catalan_eq_sub_choose r, add_zero]
    linarith [show (0 : ℝ) ≤ (Nat.choose (2 * r) (r + 1) : ℝ) by positivity]
  have hC_sq : z * C ^ 2 = C - 1 := by
    have hmul : C * C = ∑' n : ℕ, (catalan (n + 1) : ℝ) * z ^ n := by
      dsimp only [C]
      rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm hnorm]
      apply tsum_congr; intro n
      rw [catalan_succ' n, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p hp
      have hsum : p.1 + p.2 = n := by simpa using hp
      push_cast
      rw [← hsum, pow_add]; ring
    have hshift : C = 1 + ∑' n : ℕ, (catalan (n + 1) : ℝ) * z ^ (n + 1) := by
      dsimp only [C]
      rw [hnorm.of_norm.tsum_eq_zero_add]
      simp
    have hzm : z * (∑' n : ℕ, (catalan (n + 1) : ℝ) * z ^ n) =
        ∑' n : ℕ, (catalan (n + 1) : ℝ) * z ^ (n + 1) := by
      rw [← tsum_mul_left]
      apply tsum_congr; intro n; rw [pow_succ]; ring
    rw [sq, hmul, hzm]
    linarith
  have hs_pos : 0 < Real.sqrt (1 - 4 * z) := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : Real.sqrt (1 - 4 * z) ^ 2 = 1 - 4 * z := Real.sq_sqrt (by linarith)
  have hquad : (2 * z * C - (1 - Real.sqrt (1 - 4 * z))) *
      (2 * z * C - (1 + Real.sqrt (1 - 4 * z))) = 0 := by
    linear_combination 4 * z * hC_sq - hs_sq
  have hle2 : C ≤ 2 := catalan_tsum_le_two hz0 hz
  have hsecond_ne : 2 * z * C - (1 + Real.sqrt (1 - 4 * z)) ≠ 0 := by
    intro h
    have : 2 * z * C ≤ 1 := by nlinarith
    linarith
  have hfirst : 2 * z * C = 1 - Real.sqrt (1 - 4 * z) := by
    have := (mul_eq_zero.mp hquad).resolve_right hsecond_ne
    linarith
  have h1s : 1 + Real.sqrt (1 - 4 * z) ≠ 0 := by positivity
  dsimp only [w]
  field_simp [h1s]
  have h2z : 2 * z ≠ 0 := by positivity
  apply mul_left_cancel₀ h2z
  linear_combination (1 + Real.sqrt (1 - 4 * z)) * hfirst - hs_sq

lemma pascal_two_steps (r d : ℕ) (hd : 1 ≤ d) :
    Nat.choose (2 * (r + 1)) (r + 1 + d) =
      Nat.choose (2 * r) (r + d - 1) + 2 * Nat.choose (2 * r) (r + d) + Nat.choose (2 * r) (r + d + 1) := by
  have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
  have h2 : r + 1 + d = (r + d) + 1 := by omega
  have h3 : r + d = (r + d - 1) + 1 := by omega
  rw [h1, h2, Nat.choose_succ_succ (2 * r + 1) (r + d),
    Nat.choose_succ_succ (2 * r) (r + d)]
  conv_lhs => rw [h3, Nat.choose_succ_succ (2 * r) (r + d - 1), ← h3]
  simp only [Nat.succ_eq_add_one, show r + d - 1 + 1 = r + d by omega]
  omega

lemma pascal_two_steps_zero (r : ℕ) :
    Nat.choose (2 * (r + 1)) (r + 1) = 2 * Nat.choose (2 * r) r + 2 * Nat.choose (2 * r) (r + 1) := by
  cases r with
  | zero => decide
  | succ r =>
    have h1 : 2 * (r + 1 + 1) = (2 * (r + 1) + 1) + 1 := by omega
    rw [h1, Nat.choose_succ_succ (2 * (r + 1) + 1) (r + 1),
      Nat.choose_succ_succ (2 * (r + 1)) (r + 1),
      Nat.choose_succ_succ (2 * (r + 1)) r]
    have hsym : Nat.choose (2 * (r + 1)) r = Nat.choose (2 * (r + 1)) (r + 1 + 1) := by
      have := Nat.choose_symm (n := 2 * (r + 1)) (k := r) (by omega)
      rw [show 2 * (r + 1) - r = r + 1 + 1 by omega] at this
      exact this.symm
    simp only [Nat.succ_eq_add_one]
    rw [hsym]
    omega

lemma D_series_eq (d : ℕ) {z : ℝ} (hz0 : 0 < z) (hz : z < 1 / 4) :
    let w := (1 - Real.sqrt (1 - 4 * z)) / (1 + Real.sqrt (1 - 4 * z))
    D_series d z = (1 + w) / (1 - w) * w ^ d := by
  intro w
  have hs_pos : 0 < Real.sqrt (1 - 4 * z) := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : Real.sqrt (1 - 4 * z) ^ 2 = 1 - 4 * z := Real.sq_sqrt (by linarith)
  have h1s : 1 + Real.sqrt (1 - 4 * z) ≠ 0 := by positivity
  have h1mw : 1 - w = 2 * Real.sqrt (1 - 4 * z) / (1 + Real.sqrt (1 - 4 * z)) := by
    dsimp only [w]; field_simp [h1s]; ring
  have h1pw : 1 + w = 2 / (1 + Real.sqrt (1 - 4 * z)) := by
    dsimp only [w]; field_simp [h1s]; ring
  have h1mw_ne : 1 - w ≠ 0 := by rw [h1mw]; positivity
  have h1pw_ne : 1 + w ≠ 0 := by rw [h1pw]; positivity
  have hz_w : z * (1 + w) ^ 2 = w := by
    rw [h1pw]
    dsimp only [w]
    revert hs_sq h1s
    generalize Real.sqrt (1 - 4 * z) = s
    intro hs_sq h1s
    field_simp [h1s]
    linear_combination hs_sq
  have hD0_sub_D1 : D_series 0 z - D_series 1 z = 1 + w := by
    have h0 := (summable_D_norm 0 (by rw [abs_of_pos hz0]; exact hz)).of_norm
    have h1 := (summable_D_norm 1 (by rw [abs_of_pos hz0]; exact hz)).of_norm
    unfold D_series
    rw [← h0.tsum_sub h1]
    have heq : (fun r : ℕ => (Nat.choose (2 * r) (r + 0) : ℝ) * z ^ r - (Nat.choose (2 * r) (r + 1) : ℝ) * z ^ r) =
        fun r : ℕ => (catalan r : ℝ) * z ^ r := by
      funext r; rw [add_zero, catalan_eq_sub_choose r]; ring
    rw [heq]
    exact catalan_tsum_eq hz0 hz
  have hD0_rec : D_series 0 z - 1 = 2 * z * (D_series 0 z + D_series 1 z) := by
    have h0 := (summable_D_norm 0 (by rw [abs_of_pos hz0]; exact hz)).of_norm
    have h1 := (summable_D_norm 1 (by rw [abs_of_pos hz0]; exact hz)).of_norm
    have hshift : D_series 0 z = 1 + ∑' r : ℕ, (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) * z ^ (r + 1) := by
      unfold D_series
      rw [h0.tsum_eq_zero_add]
      simp
    have hrhs : ∑' r : ℕ, (Nat.choose (2 * (r + 1)) (r + 1) : ℝ) * z ^ (r + 1) =
        2 * z * (D_series 0 z + D_series 1 z) := by
      unfold D_series
      rw [← h0.tsum_add h1, ← tsum_mul_left]
      apply tsum_congr; intro r
      rw [pascal_two_steps_zero r, add_zero, pow_succ]
      push_cast; ring
    linarith
  have hD0 : D_series 0 z = (1 + w) / (1 - w) := by
    have hlin : (1 - 4 * z) * D_series 0 z = 1 - 2 * z * (1 + w) := by
      linear_combination hD0_rec - 2 * z * hD0_sub_D1
    have h1m4z : 1 - 4 * z = (1 - w) ^ 2 / (1 + w) ^ 2 := by
      field_simp [h1pw_ne]
      linear_combination -4 * hz_w
    have h1m4z_ne : 1 - 4 * z ≠ 0 := by linarith
    have hrhs : 1 - 2 * z * (1 + w) = (1 - w) / (1 + w) := by
      field_simp [h1pw_ne]
      linear_combination -2 * hz_w
    rw [h1m4z, hrhs] at hlin
    field_simp [h1mw_ne, h1pw_ne] at hlin ⊢
    linear_combination hlin
  have hD1 : D_series 1 z = (1 + w) / (1 - w) * w := by
    have : D_series 1 z = D_series 0 z - (1 + w) := by linarith
    rw [this, hD0]
    field_simp [h1mw_ne]; ring
  -- Strong induction on d using Pascal's two-step recurrence
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => simpa using hD0
    | 1 => simpa using hD1
    | m + 2 =>
      have hm0 := ih m (by omega)
      have hm1 := ih (m + 1) (by omega)
      have hsm := (summable_D_norm m (by rw [abs_of_pos hz0]; exact hz)).of_norm
      have hsm1 := (summable_D_norm (m + 1) (by rw [abs_of_pos hz0]; exact hz)).of_norm
      have hsm2 := (summable_D_norm (m + 2) (by rw [abs_of_pos hz0]; exact hz)).of_norm
      have hrec : D_series (m + 1) z = z * (D_series m z + 2 * D_series (m + 1) z + D_series (m + 2) z) := by
        have hshift : D_series (m + 1) z =
            ∑' r : ℕ, (Nat.choose (2 * (r + 1)) (r + 1 + (m + 1)) : ℝ) * z ^ (r + 1) := by
          unfold D_series
          rw [hsm1.tsum_eq_zero_add]
          simp
        conv_lhs => rw [hshift]
        unfold D_series
        rw [← tsum_mul_left (a := (2 : ℝ)), ← hsm.tsum_add (hsm1.mul_left 2),
          ← (hsm.add (hsm1.mul_left 2)).tsum_add hsm2, ← tsum_mul_left]
        apply tsum_congr; intro r
        have hp := pascal_two_steps r (m + 1) (by omega)
        have hsub : r + (m + 1) - 1 = r + m := by omega
        have hadd : r + (m + 1) + 1 = r + (m + 2) := by omega
        rw [hsub, hadd] at hp
        rw [hp, pow_succ]
        push_cast; ring
      rw [hm0, hm1] at hrec
      have hz_ne : z ≠ 0 := hz0.ne'
      apply mul_left_cancel₀ hz_ne
      have hstep : z * D_series (m + 2) z =
          (1 - 2 * z) * ((1 + w) / (1 - w) * w ^ (m + 1)) - z * ((1 + w) / (1 - w) * w ^ m) := by
        linarith
      rw [hstep]
      revert h1mw_ne hz_w
      generalize w = W
      intro h1mw_ne hz_w
      field_simp [h1mw_ne]
      have hpow1 : W ^ (m + 1) = W ^ m * W := pow_succ W m
      have hpow2 : W ^ (m + 2) = W ^ m * W ^ 2 := by rw [pow_add]
      rw [hpow1, hpow2]
      linear_combination -W ^ m * (1 + W) * hz_w

lemma M_tsum_eq (b : ℕ) {z : ℝ} (hz0 : 0 < z) (hz : z < 1 / 4) :
    let w := (1 - Real.sqrt (1 - 4 * z)) / (1 + Real.sqrt (1 - 4 * z))
    (∑' r : ℕ, (M r b : ℝ) * z ^ r) = (1 + w) * ∑ j ∈ Finset.range (b + 1), w ^ j := by
  intro w
  have hs_pos : 0 < Real.sqrt (1 - 4 * z) := Real.sqrt_pos.mpr (by linarith)
  have h1s : 1 + Real.sqrt (1 - 4 * z) ≠ 0 := by positivity
  have h1mw : 1 - w = 2 * Real.sqrt (1 - 4 * z) / (1 + Real.sqrt (1 - 4 * z)) := by
    dsimp only [w]; field_simp [h1s]; ring
  have h1mw_ne : 1 - w ≠ 0 := by rw [h1mw]; positivity
  have h0 := (summable_D_norm 0 (by rw [abs_of_pos hz0]; exact hz)).of_norm
  have hb := (summable_D_norm (b + 1) (by rw [abs_of_pos hz0]; exact hz)).of_norm
  have hMeq : (fun r : ℕ => (M r b : ℝ) * z ^ r) =
      fun r : ℕ => (Nat.choose (2 * r) (r + 0) : ℝ) * z ^ r - (Nat.choose (2 * r) (r + (b + 1)) : ℝ) * z ^ r := by
    funext r
    have hnat := M_add_choose r b
    have hreal : (M r b : ℝ) + (Nat.choose (2 * r) (r + b + 1) : ℝ) = (Nat.choose (2 * r) r : ℝ) := by
      exact_mod_cast hnat
    rw [add_zero, show r + (b + 1) = r + b + 1 by omega]
    linear_combination z ^ r * hreal
  rw [hMeq, h0.tsum_sub hb]
  change D_series 0 z - D_series (b + 1) z = _
  rw [D_series_eq 0 hz0 hz, D_series_eq (b + 1) hz0 hz, pow_zero, mul_one]
  change (1 + w) / (1 - w) - (1 + w) / (1 - w) * w ^ (b + 1) =
    (1 + w) * ∑ j ∈ Finset.range (b + 1), w ^ j
  have hgeom : (1 - w) * (∑ j ∈ Finset.range (b + 1), w ^ j) = 1 - w ^ (b + 1) := by
    have := geom_sum_mul w (b + 1)
    linarith
  revert h1mw_ne hgeom
  generalize w = W
  intro h1mw_ne hgeom
  field_simp [h1mw_ne]
  linear_combination (1 + W) * hgeom.symm

/-! ### Part 5: Exact telescoping identity for `∑_a (a + 1) B(k, a)^2` and Wallis bounds -/

lemma ballot_weighted_partial_sum (k : ℕ) (J : ℕ) (hJ : 2 * J ≤ k) :
    (k : ℝ) * (∑ j ∈ Finset.range (J + 1),
      ((k - 2 * j + 1 : ℕ) : ℝ) *
        ((Nat.choose k j : ℝ) - (if j = 0 then 0 else (Nat.choose k (j - 1) : ℝ))) ^ 2) =
      ((((k - 2 * J : ℕ) : ℝ) ^ 2 + (k : ℝ)) * (Nat.choose k J : ℝ) ^ 2) := by
  induction J with
  | zero =>
    simp; ring
  | succ J ih =>
    rw [Finset.sum_range_succ, mul_add, ih (by omega)]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hbin : (Nat.choose k (J + 1) : ℝ) * ((J : ℝ) + 1) = (Nat.choose k J : ℝ) * ((k : ℝ) - (J : ℝ)) := by
      have hnat := Nat.choose_succ_right_eq k J
      have hcast : ((Nat.choose k (J + 1) * (J + 1) : ℕ) : ℝ) =
          ((Nat.choose k J * (k - J) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega)] at hcast
      exact hcast
    have hsub1 : ((k - 2 * J : ℕ) : ℝ) = (k : ℝ) - 2 * (J : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have hsub2 : ((k - 2 * (J + 1) : ℕ) : ℝ) = (k : ℝ) - 2 * (J : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hsub3 : ((k - 2 * (J + 1) + 1 : ℕ) : ℝ) = (k : ℝ) - 2 * (J : ℝ) - 1 := by
      rw [Nat.cast_add, Nat.cast_one, hsub2]; ring
    rw [hsub1, hsub2, hsub3]
    let c := (Nat.choose k (J + 1) : ℝ)
    let p := (Nat.choose k J : ℝ)
    change (((k : ℝ) - 2 * J) ^ 2 + k) * p ^ 2 + k * ((k - 2 * J - 1) * (c - p) ^ 2) =
      ((k - 2 * J - 2) ^ 2 + k) * c ^ 2
    have hbin' : c * (J + 1) = p * (k - J) := hbin
    have hkj : (k : ℝ) - (J : ℝ) ≠ 0 := by
      have : (J : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : J < k)
      linarith
    apply mul_right_cancel₀ (pow_ne_zero 2 hkj)
    linear_combination
      (((k : ℝ) - 2 * J) ^ 2 + k) * (p * (k - J) + c * (J + 1)) * (-hbin') +
      k * (k - 2 * J - 1) * ((c - p) * (k - J) + c * (k - 2 * J - 1)) * hbin'

lemma centralBinom_sq_bounds (m : ℕ) :
    (4 : ℝ) ^ (2 * m) / (4 * m + 1) ≤ (Nat.choose (2 * m) m : ℝ) ^ 2 ∧
      (Nat.choose (2 * m) m : ℝ) ^ 2 ≤ (4 : ℝ) ^ (2 * m) / (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec : ((m : ℝ) + 1) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
        2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
      have h := Nat.succ_mul_centralBinom_succ m
      change (m + 1) * Nat.choose (2 * (m + 1)) (m + 1) = 2 * (2 * m + 1) * Nat.choose (2 * m) m at h
      exact_mod_cast h
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hsq : (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) ^ 2 =
        4 * (2 * (m : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 2 * (Nat.choose (2 * m) m : ℝ) ^ 2 := by
      field_simp [hm1]
      linear_combination (Nat.choose (2 * (m + 1)) (m + 1) * (m + 1) + 2 * (2 * m + 1) * Nat.choose (2 * m) m) * hrec
    have h4pow : (4 : ℝ) ^ (2 * (m + 1)) = 16 * (4 : ℝ) ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num; ring
    rw [hsq, h4pow]
    constructor
    · have h1 := ih.1
      have hmul : 4 * (2 * (m : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 2 * ((4 : ℝ) ^ (2 * m) / (4 * m + 1)) ≤
          4 * (2 * (m : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 2 * (Nat.choose (2 * m) m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      refine le_trans ?_ hmul
      push_cast
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ((m : ℝ) + 1) + 1)]
      have hden1 : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
      have hden2 : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
      have hcoef : (16 : ℝ) ≤ 4 * (2 * (m : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 2 * (1 / (4 * m + 1)) * (4 * (m + 1) + 1) := by
        field_simp [hden1.ne', hden2.ne']
        nlinarith [sq_nonneg (m : ℝ)]
      have h4p : (0 : ℝ) ≤ (4 : ℝ) ^ (2 * m) := by positivity
      calc 16 * (4 : ℝ) ^ (2 * m)
          ≤ (4 * (2 * (m : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 2 * (1 / (4 * m + 1)) * (4 * (m + 1) + 1)) *
              (4 : ℝ) ^ (2 * m) := mul_le_mul_of_nonneg_right hcoef h4p
        _ = 4 * (2 * (m : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 2 * ((4 : ℝ) ^ (2 * m) / (4 * m + 1)) *
              (4 * ((m : ℝ) + 1) + 1) := by ring
    · have h2 := ih.2
      have hmul : 4 * (2 * (m : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 2 * (Nat.choose (2 * m) m : ℝ) ^ 2 ≤
          4 * (2 * (m : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 2 * ((4 : ℝ) ^ (2 * m) / (2 * m + 1)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      refine le_trans hmul ?_
      push_cast
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1) + 1)]
      have hden1 : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
      have hden2 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
      have hcoef : 4 * (2 * (m : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 2 * (1 / (2 * m + 1)) * (2 * (m + 1) + 1) ≤ 16 := by
        field_simp [hden1.ne', hden2.ne']
        nlinarith
      have h4p : (0 : ℝ) ≤ (4 : ℝ) ^ (2 * m) := by positivity
      calc 4 * (2 * (m : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 2 * ((4 : ℝ) ^ (2 * m) / (2 * m + 1)) *
              (2 * ((m : ℝ) + 1) + 1)
          = (4 * (2 * (m : ℝ) + 1) ^ 2 / ((m : ℝ) + 1) ^ 2 * (1 / (2 * m + 1)) * (2 * (m + 1) + 1)) *
              (4 : ℝ) ^ (2 * m) := by ring
        _ ≤ 16 * (4 : ℝ) ^ (2 * m) := mul_le_mul_of_nonneg_right hcoef h4p

noncomputable def weightedBallotSum (k : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (k + 1), ((a : ℝ) + 1) * (B k a : ℝ) ^ 2

lemma weightedBallotSum_bounds (k : ℕ) :
    (4 : ℝ) ^ k / (2 * k + 2) ≤ weightedBallotSum k ∧
      weightedBallotSum k ≤ (4 : ℝ) ^ k / (k + 1) := by
  rcases k with _ | k'
  · unfold weightedBallotSum
    have hB0 : B 0 0 = 1 := by
      have := B_eq_sub_choose 0 0 (le_rfl)
      simp at this
      exact_mod_cast this
    simp [hB0]; norm_num
  · let k := k' + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    -- Reindex weightedBallotSum k over j ∈ range (k/2 + 1) with a = k - 2j
    have hreindex : weightedBallotSum k =
        ∑ j ∈ Finset.range (k / 2 + 1),
          ((k - 2 * j + 1 : ℕ) : ℝ) *
            ((Nat.choose k j : ℝ) - (if j = 0 then 0 else (Nat.choose k (j - 1) : ℝ))) ^ 2 := by
      unfold weightedBallotSum
      have hsub : (Finset.range (k / 2 + 1)).image (fun j => k - 2 * j) ⊆ Finset.range (k + 1) := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image]
        · apply Finset.sum_congr rfl; intro j hj
          have hjle : 2 * j ≤ k := by rw [Finset.mem_range] at hj; omega
          rw [B_eq_sub_choose k j hjle]
          push_cast; rfl
        · intro j1 hj1 j2 hj2 heq
          rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
          dsimp only at heq
          omega
      · intro a ha hnot
        rw [Finset.mem_range] at ha
        have hodd : (k + a) % 2 ≠ 0 := by
          intro hev
          apply hnot
          refine Finset.mem_image.mpr ⟨(k - a) / 2, Finset.mem_range.mpr (by omega), by omega⟩
        rw [B_eq_zero_of_odd hodd]; simp
    have hid := ballot_weighted_partial_sum k (k / 2) (by omega)
    rw [← hreindex] at hid
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hk2m : k = 2 * m := by omega
      have hm_pos : 0 < m := by omega
      have hdiv : k / 2 = m := by omega
      rw [hdiv, show k - 2 * m = 0 by omega] at hid
      simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add] at hid
      have heq : weightedBallotSum k = (Nat.choose (2 * m) m : ℝ) ^ 2 := by
        apply mul_left_cancel₀ hk_pos.ne'
        rw [hid, hk2m]
      change (4 : ℝ) ^ k / (2 * k + 2) ≤ weightedBallotSum k ∧
        weightedBallotSum k ≤ (4 : ℝ) ^ k / (k + 1)
      rw [heq, hk2m]
      obtain ⟨hlo, hhi⟩ := centralBinom_sq_bounds m
      refine ⟨le_trans ?_ hlo, le_trans hhi ?_⟩
      · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        push_cast; linarith
      · apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        push_cast; linarith
    · have hdiv : k / 2 = m := by omega
      rw [hdiv, show k - 2 * m = 1 by omega] at hid
      have hbin : ((m : ℝ) + 1) * (Nat.choose (2 * m + 1) m : ℝ) =
          (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
        have h1 := Nat.choose_succ_right_eq (2 * m) m
        rw [show 2 * m - m = m by omega] at h1
        have h2 := Nat.choose_succ_succ (2 * m) m
        have h3 : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
          have := Nat.choose_symm (n := 2 * m + 1) (k := m) (by omega)
          rw [show 2 * m + 1 - m = m + 1 by omega] at this
          exact this
        have hnat : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
          rw [← h3, h2]
          linarith
        exact_mod_cast hnat
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hW_eq : weightedBallotSum k =
          2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) ^ 2 := by
        apply mul_left_cancel₀ hk_pos.ne'
        rw [hid, hm]
        push_cast
        field_simp [hm1]
        have hsq : ((m : ℝ) + 1) ^ 2 * (Nat.choose (2 * m + 1) m : ℝ) ^ 2 =
            (2 * (m : ℝ) + 1) ^ 2 * (Nat.choose (2 * m) m : ℝ) ^ 2 := by
          linear_combination (((m : ℝ) + 1) * Nat.choose (2 * m + 1) m +
            (2 * m + 1) * Nat.choose (2 * m) m) * hbin
        linear_combination 2 * hsq
      change (4 : ℝ) ^ k / (2 * k + 2) ≤ weightedBallotSum k ∧
        weightedBallotSum k ≤ (4 : ℝ) ^ k / (k + 1)
      rw [hW_eq, hm]
      obtain ⟨hlo, hhi⟩ := centralBinom_sq_bounds m
      have h4pow : (4 : ℝ) ^ (2 * m + 1) = 4 * (4 : ℝ) ^ (2 * m) := by rw [pow_succ]; ring
      rw [h4pow]
      constructor
      · have hmul := mul_le_mul_of_nonneg_left hlo
          (show 0 ≤ 2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) by positivity)
        refine le_trans ?_ hmul
        push_cast
        have hden1 : (0 : ℝ) < 2 * (2 * (m : ℝ) + 1) + 2 := by positivity
        have hden2 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hden3 : (0 : ℝ) < 4 * (m : ℝ) + 1 := by positivity
        rw [div_le_iff₀ hden1]
        have hcoef : (4 : ℝ) ≤ 2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) * (1 / (4 * m + 1)) * (2 * (2 * m + 1) + 2) := by
          field_simp [hden2.ne', hden3.ne']
          nlinarith
        calc 4 * (4 : ℝ) ^ (2 * m)
            ≤ (2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) * (1 / (4 * m + 1)) * (2 * (2 * m + 1) + 2)) *
                (4 : ℝ) ^ (2 * m) := mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = 2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) * ((4 : ℝ) ^ (2 * m) / (4 * m + 1)) *
                (2 * (2 * (m : ℝ) + 1) + 2) := by ring
      · have hmul := mul_le_mul_of_nonneg_left hhi
          (show 0 ≤ 2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) by positivity)
        refine le_trans hmul ?_
        push_cast
        have hden1 : (0 : ℝ) < 2 * (m : ℝ) + 1 + 1 := by positivity
        have hden2 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hden3 : (0 : ℝ) < 2 * (m : ℝ) + 1 := by positivity
        rw [le_div_iff₀ hden1]
        have hcoef : 2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) * (1 / (2 * m + 1)) * (2 * m + 1 + 1) = 4 := by
          field_simp [hden2.ne', hden3.ne']; ring
        have heq_rhs : 2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) * ((4 : ℝ) ^ (2 * m) / (2 * m + 1)) *
            (2 * (m : ℝ) + 1 + 1) = 4 * (4 : ℝ) ^ (2 * m) := by
          calc 2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) * ((4 : ℝ) ^ (2 * m) / (2 * m + 1)) *
                  (2 * (m : ℝ) + 1 + 1)
              = (2 * (2 * (m : ℝ) + 1) / ((m : ℝ) + 1) * (1 / (2 * m + 1)) * (2 * m + 1 + 1)) *
                  (4 : ℝ) ^ (2 * m) := by ring
            _ = 4 * (4 : ℝ) ^ (2 * m) := by rw [hcoef]
        linarith

/-! ### Part 6: Tonelli rearrangement and two-sided logarithmic bounds on `markedSeries` -/

lemma myMarkedTotal_nonneg (n : ℕ) : 0 ≤ myMarkedTotal n := by
  classical
  exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma myMarkedTotal_le (n : ℕ) : myMarkedTotal n ≤ (n : ℝ) * 4 ^ n := by
  classical
  unfold myMarkedTotal
  have hcard : (Finset.univ.filter (IsDyck (n := n))).card ≤ 4 ^ n := by
    calc (Finset.univ.filter (IsDyck (n := n))).card
        ≤ (Finset.univ : Finset (Fin (2 * n) → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ (2 * n) := by simp
      _ = 4 ^ n := by rw [pow_mul]; norm_num
  calc ∑ p ∈ Finset.univ.filter (IsDyck (n := n)), (symmetryDegree p : ℝ)
      ≤ ∑ _p ∈ Finset.univ.filter (IsDyck (n := n)), (n : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hle : symmetryDegree p ≤ n :=
          (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
        exact_mod_cast hle
    _ = ((Finset.univ.filter (IsDyck (n := n))).card : ℝ) * (n : ℝ) := by simp
    _ ≤ (4 ^ n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg n)
    _ = (n : ℝ) * 4 ^ n := by ring

lemma summable_myMarkedSeries {z : ℝ} (hz0 : 0 < z) (hz : z < 1 / 4) :
    Summable (fun n : ℕ => myMarkedTotal n * z ^ n) := by
  let r : ℝ := 4 * z
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by dsimp [r]; linarith
  let ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hr_lt_ρ : r < ρ := by dsimp [ρ]; linarith
  let α : ℝ := Real.log (ρ / r)
  have hα_pos : 0 < α := Real.log_pos (by rw [one_lt_div hr_pos]; exact hr_lt_ρ)
  have hexp_α : Real.exp α = ρ / r := Real.exp_log (div_pos hρ_pos hr_pos)
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (myMarkedTotal_nonneg n) (pow_nonneg hz0.le n))
    (fun n => ?_) ((summable_geometric_of_lt_one hρ_pos.le hρ_lt).mul_left (1 / α))
  have h1 : myMarkedTotal n * z ^ n ≤ (n : ℝ) * r ^ n := by
    have hmul : (n : ℝ) * 4 ^ n * z ^ n = (n : ℝ) * r ^ n := by dsimp [r]; rw [mul_pow]; ring
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right (myMarkedTotal_le n) (pow_nonneg hz0.le n)
  have h2 : (n : ℝ) ≤ (1 / α) * (Real.exp α) ^ n := by
    rw [← Real.exp_nat_mul, one_div, ← div_eq_inv_mul, le_div_iff₀ hα_pos]
    linarith [Real.add_one_le_exp ((n : ℝ) * α)]
  calc myMarkedTotal n * z ^ n ≤ (n : ℝ) * r ^ n := h1
    _ ≤ ((1 / α) * (Real.exp α) ^ n) * r ^ n := mul_le_mul_of_nonneg_right h2 (pow_nonneg hr_pos.le n)
    _ = (1 / α) * (Real.exp α * r) ^ n := by rw [mul_pow]; ring
    _ = (1 / α) * ρ ^ n := by rw [hexp_α, div_mul_cancel₀ _ hr_pos.ne']

noncomputable def myMarkedSeries (z : ℝ) : ℝ :=
  ∑' n : ℕ, myMarkedTotal n * z ^ n

noncomputable def termKR (z : ℝ) (k r : ℕ) : ℝ :=
  z ^ (k + r + 1) * ∑ a ∈ Finset.range (k + 1),
    (B k a : ℝ) ^ 2 * ((M r (a + 1) : ℝ) + if 1 ≤ a then (M r (a - 1) : ℝ) else 0)

lemma termKR_nonneg {z : ℝ} (hz0 : 0 ≤ z) (k r : ℕ) : 0 ≤ termKR z k r := by
  unfold termKR
  refine mul_nonneg (pow_nonneg hz0 _) (Finset.sum_nonneg fun a _ => ?_)
  refine mul_nonneg (sq_nonneg _) ?_
  split_ifs <;> positivity

lemma tsum_termKR_r (k : ℕ) {z : ℝ} (hz0 : 0 < z) (hz : z < 1 / 4) :
    let w := (1 - Real.sqrt (1 - 4 * z)) / (1 + Real.sqrt (1 - 4 * z))
    Summable (fun r => termKR z k r) ∧
      (∑' r : ℕ, termKR z k r) =
        z ^ (k + 1) * ∑ a ∈ Finset.range (k + 1),
          (B k a : ℝ) ^ 2 *
            ((1 + w) * ∑ j ∈ Finset.range (a + 2), w ^ j +
              if 1 ≤ a then (1 + w) * ∑ j ∈ Finset.range a, w ^ j else 0) := by
  intro w
  have hM_sum : ∀ b : ℕ, Summable (fun r : ℕ => (M r b : ℝ) * z ^ r) := fun b => by
    have h0 := (summable_D_norm 0 (by rw [abs_of_pos hz0]; exact hz)).of_norm
    refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_) h0
    have hle : M r b ≤ Nat.choose (2 * r) r := by have := M_add_choose r b; omega
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (pow_nonneg hz0.le r)
  have hrew : (fun r : ℕ => termKR z k r) =
      fun r : ℕ => ∑ a ∈ Finset.range (k + 1),
        (z ^ (k + 1) * (B k a : ℝ) ^ 2) *
          ((M r (a + 1) : ℝ) * z ^ r + if 1 ≤ a then (M r (a - 1) : ℝ) * z ^ r else 0) := by
    funext r
    unfold termKR
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    have hp : z ^ (k + r + 1) = z ^ (k + 1) * z ^ r := by rw [← pow_add]; congr 1; omega
    rw [hp]
    split_ifs <;> ring
  have hterm_sum : ∀ a ∈ Finset.range (k + 1),
      Summable (fun r : ℕ => (z ^ (k + 1) * (B k a : ℝ) ^ 2) *
        ((M r (a + 1) : ℝ) * z ^ r + if 1 ≤ a then (M r (a - 1) : ℝ) * z ^ r else 0)) := by
    intro a _
    by_cases h1 : 1 ≤ a
    · simp only [if_pos h1]
      exact ((hM_sum (a + 1)).add (hM_sum (a - 1))).mul_left _
    · simp only [if_neg h1, add_zero]
      exact (hM_sum (a + 1)).mul_left _
  refine ⟨by rw [hrew]; exact summable_sum hterm_sum, ?_⟩
  rw [hrew, Summable.tsum_finsetSum hterm_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  rw [tsum_mul_left, mul_assoc]
  congr 2
  by_cases h1 : 1 ≤ a
  · simp only [if_pos h1]
    rw [(hM_sum (a + 1)).tsum_add (hM_sum (a - 1)), M_tsum_eq (a + 1) hz0 hz,
      M_tsum_eq (a - 1) hz0 hz, show a - 1 + 1 = a by omega]
  · simp only [if_neg h1, add_zero]
    exact M_tsum_eq (a + 1) hz0 hz

lemma sum_myMarkedTotal_eq_double (N : ℕ) (z : ℝ) :
    ∑ n ∈ Finset.range N, myMarkedTotal n * z ^ n =
      ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range (N - 1 - k), termKR z k r := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, myMarkedTotal_eq_sum N, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k hk
    have hkn : k < N := Finset.mem_range.mp hk
    have hstep : N - k = (N - 1 - k) + 1 := by omega
    rw [hstep]
    conv_rhs => rw [Finset.sum_range_succ]
    congr 1
    unfold termKR
    rw [show k + (N - 1 - k) + 1 = N by omega, mul_comm]

lemma myMarkedSeries_le_neg_log {z : ℝ} (hz0 : 0 < z) (hz : z < 1 / 4) :
    0 ≤ myMarkedSeries z ∧ myMarkedSeries z ≤ -Real.log (1 - 4 * z) := by
  have hs := summable_myMarkedSeries hz0 hz
  constructor
  · exact tsum_nonneg fun n => mul_nonneg (myMarkedTotal_nonneg n) (pow_nonneg hz0.le n)
  · have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := 4 * z) (by rw [abs_of_pos (by positivity)]; linarith)
    rw [← hlog.tsum_eq]
    have hw_lt : (1 - Real.sqrt (1 - 4 * z)) / (1 + Real.sqrt (1 - 4 * z)) < 1 := by
      have hs_pos : 0 < Real.sqrt (1 - 4 * z) := Real.sqrt_pos.mpr (by linarith)
      rw [div_lt_one (by positivity)]; linarith
    have hw_pos : 0 ≤ (1 - Real.sqrt (1 - 4 * z)) / (1 + Real.sqrt (1 - 4 * z)) := by
      have hs_le : Real.sqrt (1 - 4 * z) ≤ 1 := by
        rw [Real.sqrt_le_one]; linarith
      exact div_nonneg (by linarith) (by positivity)
    apply hs.tsum_le_of_sum_range_le
    intro N
    have hsplit : ∑ n ∈ Finset.range N, myMarkedTotal n * z ^ n ≤
        ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range N, termKR z k r := by
      rw [sum_myMarkedTotal_eq_double N z]
      refine Finset.sum_le_sum fun k _ => ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega)) (fun r _ _ => termKR_nonneg hz0.le k r)
    refine hsplit.trans ?_
    calc ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range N, termKR z k r
        ≤ ∑ k ∈ Finset.range N, (∑' r : ℕ, termKR z k r) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact (tsum_termKR_r k hz0 hz).1.sum_le_tsum (Finset.range N) (fun r _ => termKR_nonneg hz0.le k r)
      _ ≤ ∑ k ∈ Finset.range N, (4 * z) ^ (k + 1) / (k + 1 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [(tsum_termKR_r k hz0 hz).2]
          let w := (1 - Real.sqrt (1 - 4 * z)) / (1 + Real.sqrt (1 - 4 * z))
          have hgeom_le : ∀ m : ℕ, ∑ j ∈ Finset.range m, w ^ j ≤ (m : ℝ) := fun m => by
            calc ∑ j ∈ Finset.range m, w ^ j ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) :=
                  Finset.sum_le_sum fun j _ => pow_le_one₀ hw_pos hw_lt.le
              _ = (m : ℝ) := by simp
          have hinner : ∑ a ∈ Finset.range (k + 1), (B k a : ℝ) ^ 2 *
              ((1 + w) * ∑ j ∈ Finset.range (a + 2), w ^ j +
                if 1 ≤ a then (1 + w) * ∑ j ∈ Finset.range a, w ^ j else 0) ≤
              4 * weightedBallotSum k := by
            unfold weightedBallotSum
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun a _ => ?_
            have hbound : (1 + w) * ∑ j ∈ Finset.range (a + 2), w ^ j +
                (if 1 ≤ a then (1 + w) * ∑ j ∈ Finset.range a, w ^ j else 0) ≤ 4 * ((a : ℝ) + 1) := by
              by_cases h1 : 1 ≤ a
              · rw [if_pos h1]
                have hA := hgeom_le (a + 2)
                have hB := hgeom_le a
                push_cast at hA
                nlinarith
              · rw [if_neg h1, add_zero]
                have ha0 : a = 0 := by omega
                subst ha0
                have hA := hgeom_le 2
                push_cast at hA
                simp only [zero_add, Nat.cast_zero]
                nlinarith
            calc (B k a : ℝ) ^ 2 * _ ≤ (B k a : ℝ) ^ 2 * (4 * ((a : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
              _ = 4 * (((a : ℝ) + 1) * (B k a : ℝ) ^ 2) := by ring
          have hW := (weightedBallotSum_bounds k).2
          calc z ^ (k + 1) * _ ≤ z ^ (k + 1) * (4 * weightedBallotSum k) :=
                mul_le_mul_of_nonneg_left hinner (pow_nonneg hz0.le _)
            _ ≤ z ^ (k + 1) * (4 * ((4 : ℝ) ^ k / (k + 1))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (by norm_num)) (pow_nonneg hz0.le _)
            _ = (4 * z) ^ (k + 1) / (k + 1 : ℝ) := by rw [mul_pow, pow_succ (4 : ℝ) k]; ring
      _ ≤ ∑' k : ℕ, (4 * z) ^ (k + 1) / (k + 1 : ℝ) :=
          hlog.summable.sum_le_tsum (Finset.range N) (fun k _ => by positivity)

lemma myMarkedSeries_ge_finite_prefix (N : ℕ) {z : ℝ} (hz0 : 0 < z) (hz : z < 1 / 4) :
    let w := (1 - Real.sqrt (1 - 4 * z)) / (1 + Real.sqrt (1 - 4 * z))
    (∑ k ∈ Finset.range N, z ^ (k + 1) * ∑ a ∈ Finset.range (k + 1),
      (B k a : ℝ) ^ 2 * ((1 + w) * ∑ j ∈ Finset.range (a + 2), w ^ j)) ≤ myMarkedSeries z := by
  intro w
  have hs := summable_myMarkedSeries hz0 hz
  -- For any R, the double sum over k < N, r < R is bounded by the partial sum of myMarkedSeries up to N + R
  have hfin : ∀ R : ℕ,
      (∑ k ∈ Finset.range N, ∑ r ∈ Finset.range R, termKR z k r) ≤ myMarkedSeries z := by
    intro R
    have hle_sum : ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range R, termKR z k r ≤
        ∑ n ∈ Finset.range (N + R + 1), myMarkedTotal n * z ^ n := by
      have hrewrite : ∑ n ∈ Finset.range (N + R + 1), myMarkedTotal n * z ^ n =
          ∑ k ∈ Finset.range (N + R + 1), ∑ r ∈ Finset.range (N + R - k), termKR z k r := by
        simpa [Nat.add_sub_cancel] using sum_myMarkedTotal_eq_double (N + R + 1) z
      rw [hrewrite]
      calc ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range R, termKR z k r
          ≤ ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range (N + R - k), termKR z k r := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkn : k < N := Finset.mem_range.mp hk
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) (fun r _ _ => termKR_nonneg hz0.le k r)
        _ ≤ ∑ k ∈ Finset.range (N + R + 1), ∑ r ∈ Finset.range (N + R - k), termKR z k r :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega))
              (fun k _ _ => Finset.sum_nonneg fun r _ => termKR_nonneg hz0.le k r)
    exact hle_sum.trans (hs.sum_le_tsum (Finset.range (N + R + 1))
      (fun n _ => mul_nonneg (myMarkedTotal_nonneg n) (pow_nonneg hz0.le n)))
  have htend : Tendsto (fun R : ℕ => ∑ k ∈ Finset.range N, ∑ r ∈ Finset.range R, termKR z k r)
      atTop (𝓝 (∑ k ∈ Finset.range N, ∑' r : ℕ, termKR z k r)) :=
    tendsto_finsetSum (Finset.range N) fun k _ => (tsum_termKR_r k hz0 hz).1.hasSum.tendsto_sum_nat
  have htsum_le : (∑ k ∈ Finset.range N, ∑' r : ℕ, termKR z k r) ≤ myMarkedSeries z :=
    le_of_tendsto htend (Eventually.of_forall hfin)
  refine le_trans ?_ htsum_le
  refine Finset.sum_le_sum fun k _ => ?_
  rw [(tsum_termKR_r k hz0 hz).2]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (pow_nonneg hz0.le _)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have hw_nonneg : 0 ≤ w := by
    have hs_le : Real.sqrt (1 - 4 * z) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
    exact div_nonneg (by linarith) (by positivity)
  have hnonneg_if : 0 ≤ (if 1 ≤ a then (1 + w) * ∑ j ∈ Finset.range a, w ^ j else 0) := by
    split_ifs
    · exact mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ => pow_nonneg hw_nonneg j)
    · exact le_rfl
  linarith

lemma harmonic_ge (m : ℕ) : (m : ℝ) / 2 ≤ ∑ k ∈ Finset.range (2 ^ m), (1 : ℝ) / ((k : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ k ∈ Finset.range (2 ^ (m + 1)), (1 : ℝ) / ((k : ℝ) + 1) =
        (∑ k ∈ Finset.range (2 ^ m), (1 : ℝ) / ((k : ℝ) + 1)) +
        (∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / ((k : ℝ) + 1)) := by
      rw [Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))]
    have hblock : (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / ((k : ℝ) + 1) := by
      calc (1 / 2 : ℝ) = (2 ^ m : ℝ) * ((1 : ℝ) / (2 ^ (m + 1))) := by
            rw [pow_succ]; field_simp
        _ = ∑ _k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / (2 ^ (m + 1)) := by
            rw [Finset.sum_const, Nat.card_Ico, show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by
              rw [pow_succ]; omega, nsmul_eq_mul]; push_cast; rfl
        _ ≤ ∑ k ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / ((k : ℝ) + 1) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            refine one_div_le_one_div_of_le (by positivity) ?_
            have hle : k + 1 ≤ 2 ^ (m + 1) := by omega
            exact_mod_cast hle
    rw [hsplit]
    push_cast
    linarith

theorem h2_proof : OMA.R_arxiv_2002_12874_R1.H2 := by
  have heq_fn : (fun z => myMarkedSeries z) =
      fun z => ∑' n : ℕ, (by classical exact ∑ p ∈ Finset.univ.filter (IsDyck (n := n)),
        (symmetryDegree p : ℝ)) * z ^ n := rfl
  change Tendsto myMarkedSeries (𝓝[<] (1 / 4 : ℝ)) atTop ∧
    ∀ j : ℕ, Tendsto (fun z => (z - 1 / 4) * myMarkedSeries z ^ j) (𝓝[<] (1 / 4 : ℝ)) (𝓝 0)
  constructor
  · rw [tendsto_atTop]
    intro R
    obtain ⟨m, hm⟩ := exists_nat_gt (8 * max R 0 + 1)
    let N := 2 ^ m
    let wFn : ℝ → ℝ := fun z => (1 - Real.sqrt (1 - 4 * z)) / (1 + Real.sqrt (1 - 4 * z))
    let F : ℝ → ℝ := fun z =>
      ∑ k ∈ Finset.range N, z ^ (k + 1) * ∑ a ∈ Finset.range (k + 1),
        (B k a : ℝ) ^ 2 * ((1 + wFn z) * ∑ j ∈ Finset.range (a + 2), wFn z ^ j)
    have hw_tend : Tendsto wFn (𝓝[<] (1 / 4 : ℝ)) (𝓝 1) := by
      have hsq : Tendsto (fun z : ℝ => Real.sqrt (1 - 4 * z)) (𝓝[<] (1 / 4 : ℝ)) (𝓝 0) := by
        have h1 : Tendsto (fun z : ℝ => 1 - 4 * z) (𝓝[<] (1 / 4 : ℝ)) (𝓝 0) := by
          have hc : Continuous (fun z : ℝ => 1 - 4 * z) := by fun_prop
          have ht : Tendsto (fun z : ℝ => 1 - 4 * z) (𝓝[<] (1 / 4 : ℝ)) (𝓝 (1 - 4 * (1 / 4 : ℝ))) :=
            (hc.continuousAt (x := (1 / 4 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          simpa [show (1 : ℝ) - 4 * (1 / 4 : ℝ) = 0 by norm_num] using ht
        have ht := (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp h1
        simpa [Function.comp_def] using ht
      have hnum : Tendsto (fun z : ℝ => 1 - Real.sqrt (1 - 4 * z)) (𝓝[<] (1 / 4 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsq
      have hden : Tendsto (fun z : ℝ => 1 + Real.sqrt (1 - 4 * z)) (𝓝[<] (1 / 4 : ℝ)) (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hsq
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      exact hdiv
    have hF_tend : Tendsto F (𝓝[<] (1 / 4 : ℝ))
        (𝓝 (∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ (k + 1) * ∑ a ∈ Finset.range (k + 1),
          (B k a : ℝ) ^ 2 * (2 * ((a : ℝ) + 2)))) := by
      apply tendsto_finsetSum; intro k _
      have hz_t : Tendsto (fun z : ℝ => z ^ (k + 1)) (𝓝[<] (1 / 4 : ℝ)) (𝓝 ((1 / 4 : ℝ) ^ (k + 1))) :=
        (continuous_pow (k + 1)).continuousWithinAt.tendsto
      refine hz_t.mul (tendsto_finsetSum _ fun a _ => ?_)
      refine tendsto_const_nhds.mul ?_
      have h1w : Tendsto (fun z => 1 + wFn z) (𝓝[<] (1 / 4 : ℝ)) (𝓝 (2 : ℝ)) := by
        have ht := (tendsto_const_nhds (x := (1 : ℝ))).add hw_tend
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using ht
      have hsumw : Tendsto (fun z => ∑ j ∈ Finset.range (a + 2), wFn z ^ j)
          (𝓝[<] (1 / 4 : ℝ)) (𝓝 ((a : ℝ) + 2)) := by
        have h := tendsto_finsetSum (Finset.range (a + 2)) (fun j _ => hw_tend.pow j)
        simpa using h
      exact h1w.mul hsumw
    have hlim_gt : R < ∑ k ∈ Finset.range N, (1 / 4 : ℝ) ^ (k + 1) * ∑ a ∈ Finset.range (k + 1),
        (B k a : ℝ) ^ 2 * (2 * ((a : ℝ) + 2)) := by
      have hterm : ∀ k ∈ Finset.range N,
          (1 / 4 : ℝ) * ((1 : ℝ) / (k + 1)) ≤
            (1 / 4 : ℝ) ^ (k + 1) * ∑ a ∈ Finset.range (k + 1), (B k a : ℝ) ^ 2 * (2 * ((a : ℝ) + 2)) := by
        intro k _
        have hinner : 2 * weightedBallotSum k ≤
            ∑ a ∈ Finset.range (k + 1), (B k a : ℝ) ^ 2 * (2 * ((a : ℝ) + 2)) := by
          unfold weightedBallotSum
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun a _ => ?_
          nlinarith [sq_nonneg (B k a : ℝ)]
        have hW := (weightedBallotSum_bounds k).1
        calc (1 / 4 : ℝ) * ((1 : ℝ) / (k + 1))
            = (1 / 4 : ℝ) ^ (k + 1) * (2 * ((4 : ℝ) ^ k / (2 * k + 2))) := by
              rw [pow_succ, one_div_pow]
              have h4 : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
              have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
              field_simp [h4, hk1]
          _ ≤ (1 / 4 : ℝ) ^ (k + 1) * (2 * weightedBallotSum k) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (by norm_num)) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left hinner (by positivity)
      have hsum_ge := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at hsum_ge
      have hharm := harmonic_ge m
      have hmax : R ≤ max R 0 := le_max_left R 0
      linarith
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 4),
      hF_tend.eventually (lt_mem_nhds hlim_gt)] with z hz hFz
    exact le_trans hFz.le (myMarkedSeries_ge_finite_prefix N hz.1 hz.2)
  · intro j
    have hu : Tendsto (fun z : ℝ => (1 - 4 * z)⁻¹) (𝓝[<] (1 / 4 : ℝ)) atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero ?_
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : Continuous (fun z : ℝ => 1 - 4 * z) := by fun_prop
        have ht : Tendsto (fun z : ℝ => 1 - 4 * z) (𝓝[<] (1 / 4 : ℝ)) (𝓝 (1 - 4 * (1 / 4 : ℝ))) :=
          (hc.continuousAt (x := (1 / 4 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa [show (1 : ℝ) - 4 * (1 / 4 : ℝ) = 0 by norm_num] using ht
      · filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [Set.mem_Ioi]
        have : z < 1 / 4 := hz
        linarith
    have hlog_tend : Tendsto (fun z : ℝ => (Real.log ((1 - 4 * z)⁻¹)) ^ j / (1 * (1 - 4 * z)⁻¹ + 0))
        (𝓝[<] (1 / 4 : ℝ)) (𝓝 0) :=
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp hu
    have hub : Tendsto (fun z : ℝ => (1 / 4 - z) * (-Real.log (1 - 4 * z)) ^ j)
        (𝓝[<] (1 / 4 : ℝ)) (𝓝 0) := by
      have hmul := hlog_tend.const_mul (1 / 4 : ℝ)
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
      rw [one_mul, add_zero, Real.log_inv, div_inv_eq_mul]
      ring
    apply squeeze_zero_norm' _ hub
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
    obtain ⟨hnn, hle⟩ := myMarkedSeries_le_neg_log hz.1 hz.2
    rw [norm_mul, Real.norm_eq_abs, abs_of_neg (by linarith [hz.2]), neg_sub,
      norm_pow, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn hle j) (by linarith [hz.2])

end Arxiv200212874H2

theorem OMA.solution : OMA.R_arxiv_2002_12874_R1.H2 :=
  Arxiv200212874H2.h2_proof
