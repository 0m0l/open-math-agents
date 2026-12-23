import OMAStatements.S_arxiv_2609_08012
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Option.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.TakeDrop
import Mathlib.Logic.Equiv.Basic

-- Kalai's Conjecture for Tight Trees, Mubayi and Verstraete, Conjecture 2
-- Source: https://arxiv.org/abs/2609.08012
-- Credit: @mariebks

/- The marked permutations and block rotation come from Section 4 of
the source. Here we count all labelled embeddings. The key is to keep
a lower bound over every subset of states, not only the full set.

Root the tight tree at an edge. A state assigns the root bijectively
to a host edge, lists the other host vertices in some order, and cuts
that list into an available prefix and a suffix. The score is the
number of extensions whose non-root images occur as a subsequence
of the prefix in one fixed order chosen by the tree induction.

Put W = n!. For a tree with k vertices outside its root, the sum of
scores on any x states is at least curve W k x. At x = j W this is
W times j choose k+1. Between these values it is linear.

At a leaf, group states on lines by fixing the images of the common
face and a permutation of the other vertices. Adding the leaf sums
the earlier scores on a line. For each i at most i states per line
lack i selected successors, giving the recurrence for the curve.

At a branch, concatenate the orders. For every integer level j below
the left score, cut the prefix at the shortest block R whose score
exceeds j. Rotate R X Y to X R Y with available prefix X. For fixed j
this is injective since R is recovered from the new suffix. Apply the
right bound to these rotated states. A jump by several levels accounts
for exactly that many left embeddings. Removing the largest scores on
the left controls the sizes of the level sets simultaneously.

Finally a labelled embedding prescribes the relative order of its
non-root images and a separator. This accounts for the factorial in
the double count. Interpolation gives the bound for real d. -/

/- The comparison function -/

namespace TreeCount

/-- Linear interpolation of binomial coefficients on intervals of length W.
The index k counts vertices outside the root edge. -/
def curve (W k x : ℕ) : ℕ :=
  W * (x / W).choose (k + 1) + x % W * (x / W).choose k

end TreeCount

/- Peeling off the last layer of the comparison function -/

namespace TreeCount

theorem curve_base {W : ℕ} (_hW : 0 < W) (x : ℕ) : curve W 0 x = x := by
  simp only [curve, Nat.zero_add, Nat.choose_one_right, Nat.choose_zero_right, mul_one]
  exact Nat.div_add_mod x W

theorem curve_at_zero (W k : ℕ) : curve W k 0 = 0 := by
  simp [curve]

theorem curve_shift {W : ℕ} (hW : 0 < W) (x k : ℕ) :
    curve W (k+1) (x + W) = curve W (k+1) x + curve W k x := by
  unfold curve
  rw [Nat.add_div_right x hW, Nat.add_mod_right,
      Nat.choose_succ_succ, Nat.choose_succ_succ]
  ring

theorem curve_small {W x : ℕ} (hx : x < W) (k : ℕ) :
    curve W (k+1) x = 0 := by
  simp [curve, Nat.div_eq_of_lt hx]

theorem curve_step {W k x N : ℕ} (hW : 0 < W) (hx : x ≤ N) :
    curve W (k+1) x = ∑ i ∈ Finset.range N, curve W k (x - (i+1)*W) := by
  induction N generalizing x with
  | zero =>
    have : x = 0 := by omega
    simp [this, curve_at_zero]
  | succ N ih =>
    by_cases h : x < W
    · rw [curve_small h]
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [Nat.mul_comm, Nat.mul_succ, Nat.sub_eq_zero_of_le (by omega), curve_at_zero]
    · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [Nat.add_comm W y, curve_shift hW, ih (x := y) (by omega),
        Finset.sum_range_succ', zero_add, one_mul, Nat.add_sub_cancel]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.succ_mul (i+1), Nat.add_sub_add_right]

theorem curve_mono {W a b : ℕ} (hW : 0 < W) (k : ℕ) (h : a ≤ b) :
    curve W k a ≤ curve W k b := by
  induction k generalizing a b with
  | zero => simpa only [curve_base hW] using h
  | succ k ih =>
    rw [curve_step hW h, curve_step hW (le_refl b)]
    exact Finset.sum_le_sum fun i _ => ih (Nat.sub_le_sub_right h _)

end TreeCount

/- Removing the largest scores at all thresholds at once -/

namespace TreeCount

/-- Each score counts the levels strictly below it. -/
theorem layer_cake {α : Type} {N : ℕ} (D : Finset α) (L : α → ℕ)
    (hN : ∀ z ∈ D, L z ≤ N) :
    (∑ z ∈ D, L z) = ∑ h ∈ Finset.range N, (D.filter (fun z => h < L z)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z hz
  have hr : (Finset.range N).filter (fun h => h < L z) = Finset.range (L z) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hlt => ⟨lt_of_lt_of_le hlt (hN z hz), hlt⟩⟩
  rw [← Finset.card_filter (fun h => h < L z) (Finset.range N), hr, Finset.card_range]

/-- Erasing a maximum removes one point from every nonempty level. -/
private theorem drop_max {α : Type} (D : Finset α) (L : α → ℕ) :
    ∃ E ⊆ D, E.card = D.card - 1 ∧ ∀ h : ℕ,
      (E.filter (fun z => h < L z)).card = (D.filter (fun z => h < L z)).card - 1 := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | hD
  · exact ⟨∅, by simp⟩
  obtain ⟨x, hx, hmax⟩ := D.exists_max_image L hD
  refine ⟨D.erase x, Finset.erase_subset _ _, Finset.card_erase_of_mem hx, ?_⟩
  intro h
  rw [Finset.filter_erase]
  by_cases hh : h < L x
  · exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hx, hh⟩)
  · have hempty : D.filter (fun z => h < L z) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro z hz hlt
      exact hh (lt_of_lt_of_le hlt (hmax z hz))
    rw [hempty]
    simp

/-- A single subset realizes the truncated sizes simultaneously at all levels. -/
private theorem drop_largest {α : Type} (D : Finset α) (L : α → ℕ) (K : ℕ) :
    ∃ E ⊆ D, E.card = D.card - K ∧ ∀ h : ℕ,
      (E.filter (fun z => h < L z)).card = (D.filter (fun z => h < L z)).card - K := by
  induction K with
  | zero => exact ⟨D, by simp⟩
  | succ K ih =>
    obtain ⟨E, hED, hsize, hlevels⟩ := ih
    obtain ⟨F, hFE, hsize', hlevels'⟩ := drop_max E L
    refine ⟨F, hFE.trans hED, ?_, ?_⟩
    · rw [hsize', hsize, Nat.sub_sub]
    · intro h
      rw [hlevels', hlevels, Nat.sub_sub]

/-- A lower bound on the scores of every subset yields a lower bound on the
sum of the comparison function over the sizes of the level sets. -/
theorem levels {α : Type} {W a b N : ℕ} (hW : 0 < W) (D : Finset α) (L : α → ℕ)
    (hL : ∀ E ⊆ D, curve W a E.card ≤ ∑ z ∈ E, L z) (hN : ∀ z ∈ D, L z ≤ N) :
    curve W (a + b) D.card ≤
      ∑ h ∈ Finset.range N, curve W b (D.filter (fun z => h < L z)).card := by
  induction b generalizing D with
  | zero =>
    simp only [Nat.add_zero, curve_base hW]
    rw [← layer_cake D L hN]
    exact hL D (Finset.Subset.refl _)
  | succ b ih =>
    rw [Nat.add_succ, curve_step (k := a + b) hW (le_refl D.card)]
    calc
      _ ≤ ∑ i ∈ Finset.range D.card, ∑ h ∈ Finset.range N,
            curve W b ((D.filter (fun z => h < L z)).card - (i + 1) * W) := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨E, hED, hsize, hlevels⟩ := drop_largest D L ((i + 1) * W)
        have hE := ih E (fun F hFE => hL F (hFE.trans hED)) (fun z hz => hN z (hED hz))
        simpa only [hsize, hlevels] using hE
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro h _
        exact (curve_step (k := b) hW (Finset.card_filter_le D (fun z => h < L z))).symm

end TreeCount

/- Summing earlier scores on each line -/

namespace TreeCount

open Finset

variable {α I : Type} [DecidableEq I]

def precedes (key : α → I) (pos : α → ℕ) (x y : α) : Prop :=
  key x = key y ∧ pos x < pos y

instance precedesDec (key : α → I) (pos : α → ℕ) (x y : α) :
    Decidable (precedes key pos x y) := by
  unfold precedes
  infer_instance

def later (D : Finset α) (key : α → I) (pos : α → ℕ) (x : α) : ℕ :=
  (D.filter (fun y => precedes key pos x y)).card

theorem later_lt {D : Finset α} {key : α → I} {pos : α → ℕ} {x y : α}
    (hy : y ∈ D) (h : precedes key pos x y) :
    later D key pos y < later D key pos x := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨h1, h2⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨h1, h.1.trans h2.1, h.2.trans h2.2⟩
  · intro hsub
    have hyy := (mem_filter.mp (hsub (mem_filter.mpr ⟨hy, h⟩))).2
    exact (lt_irrefl (pos y)) hyy.2

theorem few_last {W : ℕ} {D : Finset α} {key : α → I} {pos : α → ℕ}
    (hcard : (D.image key).card ≤ W)
    (hu : ∀ x ∈ D, ∀ y ∈ D, key x = key y → pos x = pos y → x = y)
    (k : ℕ) :
    D.card - (k+1)*W ≤ (D.filter fun z => k < later D key pos z).card := by
  let A := D.filter fun z => ¬ k < later D key pos z
  have hc : A.card ≤ ((range (k+1)) ×ˢ (D.image key)).card := by
    apply card_le_card_of_injOn (fun x => (later D key pos x, key x))
    · intro x hx
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt h2)),
        mem_image_of_mem key h1⟩
    · intro x hx y hy he
      obtain ⟨hl, hk⟩ := Prod.mk.inj he
      have hx' := (mem_filter.mp hx).1
      have hy' := (mem_filter.mp hy).1
      apply hu x hx' y hy' hk
      rcases lt_trichotomy (pos x) (pos y) with h | h | h
      · exact False.elim ((ne_of_lt (later_lt (key := key) (pos := pos) hy' ⟨hk,h⟩)) hl.symm)
      · exact h
      · exact False.elim ((ne_of_lt (later_lt (key := key) (pos := pos) hx' ⟨hk.symm,h⟩)) hl)
  rw [card_product, card_range] at hc
  have hb := hc.trans (Nat.mul_le_mul_left (k+1) hcard)
  have hs := card_filter_add_card_filter_not (s := D) (fun z => k < later D key pos z)
  unfold A at hb
  omega

/-- The ordered sum of all earlier scores costs at most one copy of the
number of lines at each successive shift of the comparison function. -/
theorem line_step {W a : ℕ} (hW : 0 < W) (D : Finset α)
    (key : α → I) (pos L P : α → ℕ)
    (hcard : (D.image key).card ≤ W)
    (hu : ∀ x ∈ D, ∀ y ∈ D, key x = key y → pos x = pos y → x = y)
    (hL : ∀ E ⊆ D, curve W a E.card ≤ ∑ z ∈ E, L z)
    (hP : ∀ y ∈ D, ∑ x ∈ D.filter (fun x => precedes key pos x y), L x ≤ P y) :
    curve W (a+1) D.card ≤ ∑ z ∈ D, P z := by
  rw [curve_step hW (le_refl D.card)]
  calc
    _ ≤ ∑ k ∈ range D.card, ∑ x ∈ D.filter (fun z => k < later D key pos z), L x := by
      refine sum_le_sum (fun k _ => ?_)
      exact (curve_mono hW a (few_last hcard hu k)).trans (hL _ (filter_subset _ _))
    _ = ∑ x ∈ D, later D key pos x * L x := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      have hx : later D key pos x ≤ D.card := card_filter_le _ _
      have he : (range D.card).filter (fun k => k < later D key pos x) =
          range (later D key pos x) := by
        ext k
        simp only [mem_filter, mem_range]
        exact ⟨And.right, fun hk => ⟨lt_of_lt_of_le hk hx, hk⟩⟩
      rw [← sum_filter, he, sum_const, card_range, nsmul_eq_mul, Nat.cast_id]
    _ = ∑ y ∈ D, ∑ x ∈ D.filter (fun x => precedes key pos x y), L x := by
      simp only [sum_filter]
      rw [sum_comm (s := D) (t := D)]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id]
      rfl
    _ ≤ _ := sum_le_sum hP

end TreeCount

/- Transferring lower bounds by thresholds -/

namespace TreeCount

open Finset

/-- Compare the new layer of a growing family with the interval of
integer thresholds it has just crossed. -/
theorem growth_bound {α : Type} (S : ℕ → Finset α)
    (cost : α → ℕ) (val pay : ℕ → ℕ) (m : ℕ)
    (mono : Monotone S)
    (hcost : ∀ i ≤ m, ∀ x ∈ S i, val i ≤ cost x)
    (hpay : ∀ i ≤ m, ∀ j < (S i).card, (∀ a < i, (S a).card ≤ j) → pay j = val i) :
    ∑ j ∈ range (S m).card, pay j ≤ ∑ x ∈ S m, cost x := by
  classical
  induction m with
  | zero =>
    have he : ∀ j ∈ range (S 0).card, pay j = val 0 := by
      intro j hj
      exact hpay 0 le_rfl j (mem_range.mp hj) (by intro a ha; omega)
    calc
      _ = ∑ _x ∈ S 0, val 0 := by
        rw [sum_congr rfl he, sum_const, sum_const, card_range]
      _ ≤ _ := sum_le_sum (hcost 0 le_rfl)
  | succ m ih =>
    have hs : S m ⊆ S (m+1) := mono (Nat.le_succ m)
    have hr : range (S m).card ⊆ range (S (m+1)).card :=
      range_mono (card_le_card hs)
    have he : ∀ j ∈ range (S (m+1)).card \ range (S m).card,
        pay j = val (m+1) := by
      intro j hj
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hj
      refine hpay (m+1) le_rfl j (mem_range.mp h₁) ?_
      intro a ha
      exact (card_le_card (mono (Nat.le_of_lt_succ ha))).trans
        (Nat.le_of_not_lt fun h => h₂ (mem_range.mpr h))
    have hdiff : (∑ j ∈ range (S (m+1)).card \ range (S m).card, pay j) ≤
        ∑ x ∈ S (m+1) \ S m, cost x := by
      calc
        _ = ∑ _x ∈ S (m+1) \ S m, val (m+1) := by
          rw [sum_congr rfl he, sum_const, sum_const, card_sdiff_of_subset hr,
            card_sdiff_of_subset hs, card_range, card_range]
        _ ≤ _ := sum_le_sum fun x hx => hcost (m+1) le_rfl x (mem_sdiff.mp hx).1
    rw [← sum_sdiff hr, ← sum_sdiff hs]
    exact Nat.add_le_add hdiff (ih
      (fun i hi => hcost i (Nat.le.step hi))
      (fun i hi => hpay i (Nat.le.step hi)))

/-- Each threshold transports the relevant states injectively into the
right family. The left subset inequality controls the sizes of the levels. -/
theorem split_bound {α : Type} {W a b N : ℕ} (hW : 0 < W)
    (D A : Finset α) (L R P : α → ℕ) (rot : ℕ → α → α)
    (hL : ∀ E ⊆ D, curve W a E.card ≤ ∑ z ∈ E, L z)
    (hR : ∀ E ⊆ A, curve W b E.card ≤ ∑ z ∈ E, R z)
    (hN : ∀ z ∈ D, L z ≤ N)
    (hmap : ∀ j z, z ∈ D → j < L z → rot j z ∈ A)
    (hinj : ∀ j x y, x ∈ D → y ∈ D → j < L x → j < L y →
      rot j x = rot j y → x = y)
    (hP : ∀ z ∈ D, ∑ j ∈ range (L z), R (rot j z) ≤ P z) :
    curve W (a+b) D.card ≤ ∑ z ∈ D, P z := by
  classical
  refine (levels (b := b) hW D L hL hN).trans ?_
  calc
    _ ≤ ∑ j ∈ range N, ∑ z ∈ D.filter (fun z => j < L z), R (rot j z) := by
      apply sum_le_sum
      intro j _
      let F := D.filter fun z => j < L z
      have hm : F.image (rot j) ⊆ A := by
        intro y hy
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
        exact hmap j z (mem_filter.mp hz).1 (mem_filter.mp hz).2
      have hi : Set.InjOn (rot j) ↑F := by
        intro x hx y hy
        exact hinj j x y (mem_filter.mp hx).1 (mem_filter.mp hy).1
          (mem_filter.mp hx).2 (mem_filter.mp hy).2
      have bound := hR _ hm
      rw [card_image_of_injOn hi, sum_image hi] at bound
      exact bound
    _ ≤ _ := by
      simp only [sum_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro z hz
      have he : (range N).filter (fun j => j < L z) = range (L z) := by
        ext j
        simp only [mem_filter, mem_range]
        exact ⟨And.right, fun hj => ⟨lt_of_lt_of_le hj (hN z hz), hj⟩⟩
      rw [← sum_filter, he]
      exact hP z hz

end TreeCount

/- The falling factorial lies below its chord -/

namespace TreeCount

open OMA.S_arxiv_2609_08012

private theorem falling_succ (p : ℝ) (t : ℕ) :
    fallingFactorial p (t + 1) = fallingFactorial p t * (p - (t : ℝ)) := by
  unfold fallingFactorial
  rw [Finset.prod_range_succ]

private theorem falling_mono {p q : ℝ} {t : ℕ}
    (hp : ∀ j < t, (j : ℝ) ≤ p) (hpq : p ≤ q) :
    fallingFactorial p t ≤ fallingFactorial q t := by
  unfold fallingFactorial
  exact Finset.prod_le_prod
    (fun j hj => sub_nonneg.mpr (hp j (Finset.mem_range.mp hj)))
    (fun _ _ => sub_le_sub hpq le_rfl)

private theorem falling_nat {q t : ℕ} (ht : t ≤ q + 1) :
    fallingFactorial (q : ℝ) t = (q.descFactorial t : ℝ) := by
  induction t with
  | zero => simp [fallingFactorial]
  | succ t ih =>
    rw [falling_succ, ih (Nat.le_of_succ_le ht), Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_sub (Nat.le_of_succ_le_succ ht), mul_comm]

/-- Each new factor increases by one between the two endpoints. The extra
term in the chord bound is therefore a nonnegative multiple of their gap. -/
private theorem falling_chord {q a : ℝ} {t : ℕ}
    (hq : ∀ j < t, (j : ℝ) ≤ q) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    fallingFactorial (q + a) t ≤
      (1 - a) * fallingFactorial q t + a * fallingFactorial (q + 1) t := by
  induction t with
  | zero => simp [fallingFactorial]
  | succ t ih =>
    have hprev : ∀ j < t, (j : ℝ) ≤ q :=
      fun j hj => hq j (Nat.lt_succ_of_lt hj)
    have hgap := falling_mono hprev (le_add_of_nonneg_right zero_le_one)
    have hlast : 0 ≤ q + a - (t : ℝ) :=
      sub_nonneg.mpr ((hq t (Nat.lt_succ_self t)).trans (le_add_of_nonneg_right ha))
    rw [falling_succ, falling_succ, falling_succ]
    refine (mul_le_mul_of_nonneg_right (ih hprev) hlast).trans ?_
    apply sub_nonneg.mp
    have hid :
        (1 - a) * (fallingFactorial q t * (q - (t : ℝ))) +
            a * (fallingFactorial (q + 1) t * (q + 1 - (t : ℝ))) -
            ((1 - a) * fallingFactorial q t + a * fallingFactorial (q + 1) t) *
              (q + a - (t : ℝ)) =
          a * (1 - a) * (fallingFactorial (q + 1) t - fallingFactorial q t) := by ring
    rw [hid]
    exact mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha')) (sub_nonneg.mpr hgap)

/-- The discrete curve dominates the real falling factorial at any
admissible lower bound for the average. -/
theorem curve_real {W k x : ℕ} {d : ℝ} (hW : 0 < W) (hd : (k : ℝ) ≤ d)
    (hx : d * (W : ℝ) ≤ (x : ℝ)) :
    (W : ℝ) * fallingFactorial d (k + 1) ≤
      ((k + 1).factorial : ℝ) * (curve W k x : ℝ) := by
  let q := x / W
  let u := x % W
  let a := (u : ℝ) / (W : ℝ)
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hkq : k ≤ q := by
    apply (Nat.le_div_iff_mul_le hW).mpr
    exact_mod_cast (mul_le_mul_of_nonneg_right hd hW'.le).trans hx
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg u) hW'.le
  have ha' : a ≤ 1 := by
    apply (div_le_iff₀ hW').mpr
    rw [one_mul]
    exact Nat.cast_le.mpr (Nat.mod_lt x hW).le
  have hau : a * (W : ℝ) = (u : ℝ) := div_mul_cancel₀ _ hW'.ne'
  have hmean : d ≤ (q : ℝ) + a := by
    refine ((le_div_iff₀ hW').mpr hx).trans (le_of_eq ?_)
    apply (div_eq_iff hW'.ne').mpr
    rw [add_mul, hau, mul_comm (q : ℝ)]
    exact_mod_cast (show x = W * q + u from (Nat.div_add_mod x W).symm)
  have hj : ∀ j < k + 1, (j : ℝ) ≤ (k : ℝ) :=
    fun _ h => Nat.cast_le.mpr (Nat.le_of_lt_succ h)
  have hc := falling_chord (q := (q : ℝ)) (t := k + 1)
    (fun j h => (hj j h).trans (Nat.cast_le.mpr hkq)) ha ha'
  refine (mul_le_mul_of_nonneg_left ((falling_mono (t := k + 1)
    (fun j h => (hj j h).trans hd) hmean).trans hc) hW'.le).trans (le_of_eq ?_)
  have hq : (q : ℝ) + 1 = ((q + 1 : ℕ) : ℝ) := by rw [Nat.cast_add, Nat.cast_one]
  have hcurve : curve W k x = W * q.choose (k + 1) + u * q.choose k := rfl
  rw [hq, falling_nat (Nat.succ_le_succ hkq),
    falling_nat (Nat.succ_le_succ (Nat.le_succ_of_le hkq)),
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_succ_succ', hcurve]
  simp only [Nat.cast_mul, Nat.cast_add]
  rw [← hau]
  ring

end TreeCount

/- Converting the count to the desired density normalization -/

namespace TreeCount

open OMA.S_arxiv_2609_08012

/-- Translate the density hypothesis into a bound on the number of states,
then cancel the common factorial in the count of labelled embeddings. -/
theorem count_real {n r t h x N : ℕ} {d : ℝ}
    (hr : 2 ≤ r) (hn : r ≤ n) (ht : 0 < t) (hd : ((t - 1 : ℕ) : ℝ) ≤ d)
    (hh : d / (r : ℝ) * (n.choose (r - 1) : ℝ) ≤ (h : ℝ))
    (hx : x = h * r.factorial * (n - r + 1).factorial)
    (hc : t.factorial * curve n.factorial (t - 1) x ≤ N * (n - r + 1).factorial) :
    ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) * fallingFactorial d t ≤
      (N : ℝ) := by
  have hsplit :
      ((r - 1).factorial : ℝ) * (n.choose (r - 1) : ℝ) *
        ((n - r + 1).factorial : ℝ) = (n.factorial : ℝ) := by
    have he := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ n by omega)
    rw [show n - (r - 1) = n - r + 1 by omega, Nat.mul_comm (n.choose (r - 1))] at he
    exact_mod_cast he
  have hfac : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    have he := Nat.factorial_succ (r - 1)
    rw [Nat.sub_add_cancel (show 1 ≤ r by omega)] at he
    exact_mod_cast he
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [div_mul_eq_mul_div] at hh
  have hdens := (div_le_iff₀ hr').mp hh
  have hstates : d * (n.factorial : ℝ) ≤ (x : ℝ) := by
    rw [← hsplit, hx, Nat.cast_mul, Nat.cast_mul, hfac]
    calc
      _ = d * (n.choose (r - 1) : ℝ) * ((r - 1).factorial : ℝ) *
          ((n - r + 1).factorial : ℝ) := by ring
      _ ≤ (h : ℝ) * (r : ℝ) * ((r - 1).factorial : ℝ) *
          ((n - r + 1).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdens (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hcurve := curve_real (Nat.factorial_pos n) hd hstates
  rw [Nat.sub_add_cancel ht] at hcurve
  have hpos : (0 : ℝ) < (n - r + 1).factorial := by
    exact_mod_cast Nat.factorial_pos (n - r + 1)
  apply (mul_le_mul_iff_left₀ hpos).mp
  rw [mul_right_comm _ (fallingFactorial d t), hsplit]
  exact hcurve.trans (by exact_mod_cast hc)

end TreeCount

/- Rooting a tight tree and growing it from any edge -/

namespace TreeCount

open Finset

variable {V : Type} [DecidableEq V]

def verts (E : Finset (Finset V)) : Finset V := E.biUnion id

lemma verts_singleton (e : Finset V) : verts {e} = e := by
  simp [verts]

lemma verts_insert (e : Finset V) (E : Finset (Finset V)) :
    verts (insert e E) = e ∪ verts E := by
  simp only [verts, biUnion_insert, id_eq]

lemma verts_union (E F : Finset (Finset V)) :
    verts (E ∪ F) = verts E ∪ verts F := by
  simp only [verts, union_biUnion]

lemma edge_sub_verts {E : Finset (Finset V)} {e : Finset V} (he : e ∈ E) :
    e ⊆ verts E :=
  fun _ hx => mem_biUnion.mpr ⟨e, he, hx⟩

/-- The last index counts the vertices outside the root. -/
inductive Rooted (r : ℕ) : Finset (Finset V) → Finset V → ℕ → Prop where
  | single {e : Finset V} (he : e.card = r) : Rooted r {e} e 0
  | leaf {E : Finset (Finset V)} {f B : Finset V} {z y : V} {k : ℕ}
      (old : Rooted r E f k) (hf : f = insert y B) (hy : y ∉ B) (hz : z ∉ verts E) :
      Rooted r (insert (insert z B) E) (insert z B) (k + 1)
  | split {E F : Finset (Finset V)} {e : Finset V} {a b : ℕ}
      (left : Rooted r E e a) (right : Rooted r F e b) (hi : verts E ∩ verts F = e) :
      Rooted r (E ∪ F) e (a + b)

variable {r k : ℕ} {E : Finset (Finset V)} {e B : Finset V} {z y : V}

lemma Rooted.root_mem (h : Rooted r E e k) : e ∈ E := by
  induction h with
  | single => exact mem_singleton_self _
  | leaf => exact mem_insert_self _ _
  | split _ _ _ ih _ => exact mem_union_left _ ih

lemma Rooted.root_sub (h : Rooted r E e k) : e ⊆ verts E :=
  edge_sub_verts h.root_mem

lemma Rooted.root_card (h : Rooted r E e k) : e.card = r := by
  induction h with
  | single he => exact he
  | @leaf E f B z y k old hf hy hz ih =>
    have hB : B ⊆ verts E := (subset_insert y B).trans (hf ▸ old.root_sub)
    have hzB : z ∉ B := fun h => hz (hB h)
    rw [hf, card_insert_of_notMem hy] at ih
    rw [card_insert_of_notMem hzB, ih]
  | split _ _ _ ih _ => exact ih

private lemma verts_graft (hp : insert y B ∈ E) (z : V) :
    verts (insert (insert z B) E) = insert z (verts E) := by
  have hB : B ⊆ verts E := (subset_insert y B).trans (edge_sub_verts hp)
  rw [verts_insert, insert_union, union_eq_right.mpr hB]

/-- At the point of attachment the new branch consists of just two edges.
Its leaf construction runs in reverse, with the old root added last. -/
private lemma Rooted.graft_root (h : Rooted r E e k) (he : insert y B = e)
    (hy : y ∉ B) (hz : z ∉ verts E) :
    Rooted r (insert (insert z B) E) e (k + 1) := by
  subst e
  have hz' : z ∉ insert y B := fun hm => hz (h.root_sub hm)
  have hzB : z ∉ B := fun hm => hz' (mem_insert_of_mem hm)
  have hy' : y ∉ verts {insert z B} := by
    rw [verts_singleton, mem_insert]
    exact fun hm => hm.elim (fun eq => hz' (mem_insert.mpr (.inl eq.symm))) hy
  have hc : (insert z B).card = r := by
    rw [card_insert_of_notMem hzB, ← card_insert_of_notMem hy, h.root_card]
  have branch := Rooted.leaf (Rooted.single hc) rfl hzB hy'
  have hi : verts E ∩ verts (insert (insert y B) {insert z B}) = insert y B := by
    rw [verts_insert, verts_singleton, union_insert, union_eq_left.mpr (subset_insert y B),
      inter_insert_of_notMem hz, inter_eq_right.mpr h.root_sub]
  have joined := Rooted.split h branch hi
  rw [union_insert, union_singleton, insert_eq_of_mem (mem_insert_of_mem h.root_mem)] at joined
  exact joined

/-- Adding a fresh vertex along any parent edge preserves an existing rooting. -/
private lemma Rooted.graft (h : Rooted r E e k) (hp : insert y B ∈ E)
    (hy : y ∉ B) (hz : z ∉ verts E) :
    Rooted r (insert (insert z B) E) e (k + 1) := by
  induction h with
  | single he =>
    exact (Rooted.single he).graft_root (mem_singleton.mp hp) hy hz
  | @leaf E f C u w k old hf hw hu ih =>
    rcases mem_insert.mp hp with eq | hp
    · exact (Rooted.leaf old hf hw hu).graft_root eq hy hz
    · rw [verts_insert] at hz
      have hzE : z ∉ verts E := fun hm => hz (mem_union_right _ hm)
      have hu' : u ∉ verts (insert (insert z B) E) := by
        rw [verts_graft hp, mem_insert]
        rintro (eq | hm)
        · exact hz (mem_union_left _ (mem_insert.mpr (.inl eq.symm)))
        · exact hu hm
      rw [insert_comm]
      exact Rooted.leaf (ih hp hzE) hf hw hu'
  | @split E F e a b left right hi ihE ihF =>
    rw [verts_union] at hz
    have hzE : z ∉ verts E := fun hm => hz (mem_union_left _ hm)
    have hzF : z ∉ verts F := fun hm => hz (mem_union_right _ hm)
    rcases mem_union.mp hp with hp | hp
    · have hi' : verts (insert (insert z B) E) ∩ verts F = e := by
        rw [verts_graft hp, insert_inter_of_notMem hzF, hi]
      have joined := Rooted.split (ihE hp hzE) right hi'
      rw [insert_union, Nat.add_right_comm a 1 b] at joined
      exact joined
    · have hi' : verts E ∩ verts (insert (insert z B) F) = e := by
        rw [verts_graft hp, inter_insert_of_notMem hzE, hi]
      have joined := Rooted.split left (ihF hp hzF) hi'
      rw [union_insert, ← Nat.add_assoc] at joined
      exact joined

private lemma extend_rootings {p : Finset V} (old : ∀ f ∈ E, Rooted r E f k)
    (hp : p ∈ E) (hc : e.card = r) (hz : z ∈ e) (fresh : z ∉ verts E)
    (hsub : e.erase z ⊆ p) :
    ∀ f ∈ insert e E, Rooted r (insert e E) f (k + 1) := by
  have parent := old p hp
  have hsize : (e.erase z).card + 1 = p.card := by
    rw [card_erase_add_one hz, hc, parent.root_card]
  obtain ⟨y, hy, heq⟩ := exists_eq_insert_iff.mpr ⟨hsub, hsize⟩
  intro f hf
  rcases mem_insert.mp hf with hfe | hf
  · subst f
    simpa only [insert_erase hz] using Rooted.leaf parent heq.symm hy fresh
  · have hp' : insert y (e.erase z) ∈ E := heq.symm ▸ hp
    simpa only [insert_erase hz] using (old f hf).graft hp' hy fresh

variable {t : ℕ}

private def firstEdges (order : Fin t ↪ Finset V) (n : ℕ) : Finset (Finset V) :=
  (univ.filter fun j : Fin t => j.val < n).map order

private lemma firstEdges_succ (order : Fin t ↪ Finset V) {n : ℕ} (hn : n < t) :
    firstEdges order (n + 1) = insert (order ⟨n, hn⟩) (firstEdges order n) := by
  unfold firstEdges
  rw [← map_insert]
  apply congrArg (Finset.map order)
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_insert, ← Fin.val_inj]
  omega

theorem rooted_of_tight {r t : ℕ} {E : Finset (Finset (Fin (t + r - 1)))}
    (ht : 0 < t) (h : OMA.S_arxiv_2609_08012.IsTightTree r t E) :
    (verts E = Finset.univ) ∧ ∃ e, Rooted r E e (t - 1) := by
  obtain ⟨uniform, cover, order, hall, steps⟩ := h
  constructor
  · exact eq_univ_of_forall fun v => mem_biUnion.mpr (cover v)
  have ordered : ∀ i : Fin t, order i ∈ E := fun i => by
    rw [← hall]
    exact mem_map_of_mem order (mem_univ i)
  have build : ∀ k : ℕ, k < t → ∀ e ∈ firstEdges order (k + 1),
      Rooted r (firstEdges order (k + 1)) e k := by
    intro k
    induction k with
    | zero =>
      intro h0
      rw [firstEdges_succ order h0, show firstEdges order 0 = ∅ by simp [firstEdges],
        insert_empty_eq]
      intro e he
      rw [mem_singleton] at he
      subst e
      exact Rooted.single (uniform _ (ordered _))
    | succ k ih =>
      intro hk
      rw [firstEdges_succ order hk]
      let i : Fin t := ⟨k + 1, hk⟩
      obtain ⟨z, hz, p, hp, fresh, hsub⟩ := steps i (Nat.succ_pos k)
      have hp' : order p ∈ firstEdges order (k + 1) :=
        mem_map_of_mem order (mem_filter.mpr ⟨mem_univ p, hp⟩)
      have hz' : z ∉ verts (firstEdges order (k + 1)) := by
        intro hm
        obtain ⟨e, he, hze⟩ := mem_biUnion.mp hm
        obtain ⟨j, hj, rfl⟩ := mem_map.mp he
        exact fresh j (mem_filter.mp hj).2 hze
      exact extend_rootings (ih (by omega)) hp' (uniform _ (ordered i)) hz hz' hsub
  have allEdges : firstEdges order (t - 1 + 1) = E := by
    have hfilter : (univ.filter fun j : Fin t => j.val < t) = univ :=
      filter_true_of_mem fun j _ => j.isLt
    rw [Nat.sub_add_cancel ht, firstEdges, hfilter, hall]
  have roots := build (t - 1) (by omega)
  rw [allEdges] at roots
  exact ⟨_, roots _ (ordered ⟨0, ht⟩)⟩

end TreeCount

/- Permutations with a distinguished cut -/

namespace TreeCount

open Finset

variable {U : Type} [DecidableEq U]

noncomputable def words (s : Finset U) : Finset (List U) :=
  s.toList.permutations.toFinset

theorem words_card (s : Finset U) : (words s).card = s.card.factorial := by
  rw [words, List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations, Finset.length_toList]

theorem mem_words {s : Finset U} {w : List U} :
    w ∈ words s ↔ w.Nodup ∧ w.toFinset = s := by
  rw [words, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.symm.nodup s.nodup_toList, (List.toFinset_eq_of_perm _ _ h).trans s.toList_toFinset⟩
  · rintro ⟨hd, he⟩
    exact List.perm_of_nodup_nodup_toFinset_eq hd s.nodup_toList (he.trans s.toList_toFinset.symm)

theorem words_length {s : Finset U} {w : List U} (h : w ∈ words s) : w.length = s.card := by
  obtain ⟨hd, he⟩ := mem_words.mp h
  rw [← he, List.toFinset_card_of_nodup hd]

theorem words_mem {s : Finset U} {w : List U} (h : w ∈ words s) (x : U) :
    x ∈ w ↔ x ∈ s := by
  rw [← (mem_words.mp h).2, List.mem_toFinset]

theorem words_perm {s : Finset U} {v w : List U}
    (h : w ∈ words s) (hp : v.Perm w) : v ∈ words s := by
  rw [words, List.mem_toFinset, List.mem_permutations] at h ⊢
  exact hp.trans h

theorem eq_of_eq_append {V : Type} {a b c d : List V}
    (e : a ++ b = c ++ d) (h : a.length = c.length) :
    a = c ∧ b = d := by
  have h₁ := congrArg (List.take a.length) e
  have h₂ := congrArg (List.drop a.length) e
  rw [List.take_left, h, List.take_left] at h₁
  rw [List.drop_left, h, List.drop_left] at h₂
  exact ⟨h₁, h₂⟩

def cutting {V : Type} (p : List V × ℕ) : List V × List V :=
  (p.1.take p.2, p.1.drop p.2)

noncomputable def cuts (s : Finset U) : Finset (List U × List U) :=
  ((words s) ×ˢ range (s.card+1)).image cutting

theorem cuts_card (s : Finset U) : (cuts s).card = (s.card+1).factorial := by
  rw [cuts, card_image_of_injOn, card_product, words_card, card_range,
    Nat.factorial_succ, Nat.mul_comm]
  rintro ⟨w,i⟩ hi ⟨v,j⟩ hj he
  obtain ⟨hw, hi'⟩ := mem_product.mp hi
  obtain ⟨hv, hj'⟩ := mem_product.mp hj
  have hiw : i ≤ w.length := by rw [words_length hw]; exact Nat.le_of_lt_succ (mem_range.mp hi')
  have hjv : j ≤ v.length := by rw [words_length hv]; exact Nat.le_of_lt_succ (mem_range.mp hj')
  change (w.take i, w.drop i) = (v.take j, v.drop j) at he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have ha : w = v := by
    calc
      w = w.take i ++ w.drop i := (List.take_append_drop _ _).symm
      _ = v.take j ++ v.drop j := by rw [h₁,h₂]
      _ = v := List.take_append_drop _ _
  have hb : i = j := by
    simpa only [List.length_take, min_eq_left hiw, min_eq_left hjv] using congrArg List.length h₁
  exact Prod.ext ha hb

theorem mem_cuts {s : Finset U} {P Q : List U} :
    (P, Q) ∈ cuts s ↔ P ++ Q ∈ words s := by
  rw [cuts, mem_image]
  constructor
  · rintro ⟨⟨w,i⟩, h, he⟩
    change (w.take i, w.drop i) = (P, Q) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rw [List.take_append_drop]
    exact (mem_product.mp h).1
  · intro h
    refine ⟨(P ++ Q, P.length), mem_product.mpr ⟨h, mem_range.mpr ?_⟩, ?_⟩
    · change P.length < s.card+1
      rw [← words_length h, List.length_append]
      omega
    · simp [cutting]

end TreeCount

/- The number of cuts compatible with a prescribed subsequence -/

namespace TreeCount

variable {U : Type}

/-- A fresh letter records the separator. -/
private def markCut (p : List U × List U) : List (Option U) :=
  p.1.map some ++ none :: p.2.map some

private theorem markCut_injective : Function.Injective (markCut (U := U)) := by
  rintro ⟨p, q⟩ ⟨r, t⟩ he
  change p.map some ++ none :: q.map some = r.map some ++ none :: t.map some at he
  induction p generalizing r with
  | nil =>
    cases r with
    | nil =>
      have h : q.map some = t.map some := (List.cons.inj he).2
      exact Prod.ext rfl ((Option.some_injective U).list_map h)
    | cons => simp at he
  | cons a p ih =>
    cases r with
    | nil => simp at he
    | cons b r =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at he
      obtain ⟨rfl, ht⟩ := he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ih r ht)
      rfl

variable [DecidableEq U]

private theorem markCut_mem {s : Finset U} {p q : List U} (h : (p, q) ∈ cuts s) :
    markCut (p, q) ∈ words (insert none (s.image some)) := by
  obtain ⟨hd, hs⟩ := mem_words.mp (mem_cuts.mp h)
  refine words_perm (w := none :: (p.map some ++ q.map some)) ?_ List.perm_middle
  rw [← List.map_append]
  apply mem_words.mpr
  constructor
  · exact List.nodup_cons.mpr ⟨by simp, hd.map (Option.some_injective U)⟩
  · rw [List.toFinset_cons, ← hs]
    ext x
    simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map, Finset.mem_image]

/-- Relabeling only the prescribed letters preserves the set of letters in the word. -/
private theorem supported_perm {l w : List U} {f : Equiv.Perm U}
    (hf : f ∈ permsOfFinset l.toFinset) (hw : w.Nodup) (hs : l ⊆ w) :
    (w.map f).Perm w := by
  apply (List.perm_ext_iff_of_nodup (hw.map f.injective) hw).mpr
  intro y
  obtain ⟨x, rfl⟩ := f.surjective y
  rw [List.mem_map_of_injective f.injective]
  by_cases h : f x = x
  · rw [h]
  have h' : f (f x) ≠ f x := fun e => h (f.injective e)
  exact iff_of_true (hs (List.mem_toFinset.mp (mem_perms_of_finset_iff.mp hf h)))
    (hs (List.mem_toFinset.mp (mem_perms_of_finset_iff.mp hf h')))

/-- Filtering the relabeled word recovers the images in the prescribed order. -/
private theorem recover_labels {l w : List U} {f : Equiv.Perm U}
    (hf : f ∈ permsOfFinset l.toFinset) (hl : l.Nodup) (hw : w.Nodup)
    (hs : l.Sublist w) :
    (w.map f).filter (fun x => decide (x ∈ l)) = l.map f := by
  let p := fun x => decide (x ∈ l)
  have hp : (l.map f).filter p = l.map f := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact decide_eq_true ((supported_perm hf hl (List.Subset.refl l)).mem_iff.mp hx)
  have hsub := (hs.map f).filter p
  rw [hp] at hsub
  symm
  apply hsub.eq_of_length_le
  rw [List.length_map]
  apply ((hw.map f.injective).filter p).length_le_of_subset
  intro x hx
  exact of_decide_eq_true (List.mem_filter.mp hx).2

/-- All relabelings of a prescribed sublist give distinct words, even when
the words being relabeled vary. -/
private theorem ordered_words_le (s : Finset U) (l : List U) (hl : l.Nodup) :
    l.length.factorial * ((words s).filter (fun w => l.Sublist w)).card ≤ s.card.factorial := by
  rw [← List.toFinset_card_of_nodup hl, ← card_perms_of_finset, ← Finset.card_product,
    ← words_card s]
  apply Finset.card_le_card_of_injOn (fun x : Equiv.Perm U × List U => x.2.map x.1)
  · rintro ⟨f, w⟩ h
    obtain ⟨hf, hw⟩ := Finset.mem_product.mp h
    obtain ⟨hw, hs⟩ := Finset.mem_filter.mp hw
    exact words_perm hw (supported_perm hf (mem_words.mp hw).1 hs.subset)
  · rintro ⟨f, w⟩ h ⟨g, v⟩ h' he
    obtain ⟨hf, hw⟩ := Finset.mem_product.mp h
    obtain ⟨hg, hv⟩ := Finset.mem_product.mp h'
    obtain ⟨hw, hsw⟩ := Finset.mem_filter.mp hw
    obtain ⟨hv, hsv⟩ := Finset.mem_filter.mp hv
    change w.map f = v.map g at he
    have hmap : l.map f = l.map g := by
      rw [← recover_labels hf hl (mem_words.mp hw).1 hsw,
        ← recover_labels hg hl (mem_words.mp hv).1 hsv, he]
    have hfg : f = g := by
      apply Equiv.ext
      intro x
      by_cases hx : x ∈ l
      · exact List.map_inj_left.mp hmap x hx
      have hfix : ∀ k ∈ permsOfFinset l.toFinset, k x = x := by
        intro k hk
        by_contra hn
        exact hx (List.mem_toFinset.mp (mem_perms_of_finset_iff.mp hk hn))
      exact (hfix f hf).trans (hfix g hg).symm
    subst g
    exact Prod.ext rfl (f.injective.list_map he)

/-- The prescribed letters and the separator have a prescribed relative order. -/
theorem ordered_cuts_le (s : Finset U) (l : List U) (hl : l.Nodup) :
    (l.length + 1).factorial * ((cuts s).filter (fun p => l.Sublist p.1)).card ≤
      (s.card + 1).factorial := by
  have hd : (l.map some ++ [none]).Nodup :=
    (List.perm_append_singleton none (l.map some)).symm.nodup
      (List.nodup_cons.mpr ⟨by simp, hl.map (Option.some_injective U)⟩)
  have h := ordered_words_le (insert none (s.image some)) (l.map some ++ [none]) hd
  have hn : none ∉ s.image some := by simp
  rw [List.length_append, List.length_map, List.length_singleton, Finset.card_insert_of_notMem hn,
    Finset.card_image_of_injective _ (Option.some_injective U)] at h
  refine le_trans (Nat.mul_le_mul_left _ ?_) h
  refine Finset.card_le_card_of_injOn markCut ?_ markCut_injective.injOn
  rintro ⟨p, q⟩ hp
  obtain ⟨hc, hm⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨markCut_mem hc,
    (hm.map some).append (List.Sublist.cons_cons none (List.nil_sublist (q.map some)))⟩

end TreeCount

/- Embeddings and marked states -/

namespace TreeCount

open Finset

variable {V U : Type} [Inhabited U]

section
variable [DecidableEq V]

/-- A function on a smaller vertex set has a unique extension by the
default value. This keeps the ambient type fixed throughout the induction. -/
def Clean (s : Finset V) (f : V → U) : Prop :=
  ∀ x, x ∉ s → f x = default

def restrictTo (s : Finset V) (f : V → U) (x : V) : U :=
  if x ∈ s then f x else default

theorem restrict_clean (s : Finset V) (f : V → U) : Clean s (restrictTo s f) := by
  intro x hx
  simp [restrictTo, hx]

theorem restrict_mem {s : Finset V} (f : V → U) {x : V} (h : x ∈ s) :
    restrictTo s f x = f x := if_pos h

theorem Clean.ext {s : Finset V} {f g : V → U} (hf : Clean s f) (hg : Clean s g)
    (h : ∀ x ∈ s, f x = g x) : f = g := by
  funext x
  by_cases hx : x ∈ s
  · exact h x hx
  · exact (hf x hx).trans (hg x hx).symm

theorem restrict_eq {s : Finset V} {f g : V → U} (hg : Clean s g)
    (h : ∀ x ∈ s, f x = g x) : restrictTo s f = g :=
  (restrict_clean s f).ext hg (fun x hx => (restrict_mem f hx).trans (h x hx))

end

variable [DecidableEq U]

abbrev State (V U : Type) := (V → U) × List U × List U

/-- Root assignments onto host edges, with the unused values fixed. -/
structure Base (H : Finset (Finset U)) (e : Finset V) (g : V → U) : Prop where
  clean : Clean e g
  inj : Set.InjOn g ↑e
  edge : e.image g ∈ H

section
variable {H : Finset (Finset U)} {e : Finset V} {u : State V U}
variable [Fintype U]

def spare (e : Finset V) (g : V → U) : Finset U := univ \ e.image g

structure Mark (H : Finset (Finset U)) (e : Finset V) (u : State V U) : Prop where
  base : Base H e u.1
  tail : u.2.1 ++ u.2.2 ∈ words (spare e u.1)

theorem Mark.nodup (h : Mark H e u) : (u.2.1 ++ u.2.2).Nodup :=
  (mem_words.mp h.tail).1

theorem Mark.avoid (h : Mark H e u) {x : V} (hx : x ∈ e) :
    u.1 x ∉ u.2.1 ++ u.2.2 := by
  intro hm
  exact (mem_sdiff.mp ((words_mem h.tail _).mp hm)).2 (mem_image_of_mem _ hx)

theorem Mark.tail_eq (h : Mark H e u) {v : State V U}
    (hbase : v.1 = u.1) (hperm : (v.2.1 ++ v.2.2).Perm (u.2.1 ++ u.2.2)) :
    Mark H e v := by
  exact ⟨hbase.symm ▸ h.base, words_perm (by rw [hbase]; exact h.tail) hperm⟩

end

variable [DecidableEq V]

/-- Injective edge-preserving assignments of the vertices of a subtree. -/
structure Embeds (H : Finset (Finset U)) (E : Finset (Finset V)) (f : V → U) : Prop where
  clean : Clean (verts E) f
  inj : Set.InjOn f ↑(verts E)
  edge : ∀ e ∈ E, e.image f ∈ H

/-- The ordered list of vertices outside the root, with the exact support. -/
structure OrderOK (E : Finset (Finset V)) (e : Finset V) (k : ℕ) (l : List V) : Prop where
  nodup : l.Nodup
  mem : ∀ x, x ∈ l ↔ x ∈ verts E ∧ x ∉ e
  length : l.length = k

structure Fits (H : Finset (Finset U)) (E : Finset (Finset V)) (e : Finset V)
    (l : List V) (u : State V U) (f : V → U) : Prop extends Embeds H E f where
  root : ∀ x ∈ e, f x = u.1 x
  seq : (l.map f).Sublist u.2.1

variable {H : Finset (Finset U)} {E : Finset (Finset V)} {e : Finset V}
  {f g : V → U} {l : List V} {u : State V U} {k : ℕ}

theorem Fits.inside (h : Fits H E e l u f) (ho : OrderOK E e k l)
    {x : V} (hx : x ∈ verts E) (he : x ∉ e) : f x ∈ u.2.1 :=
  h.seq.subset (List.mem_map.mpr ⟨x, (ho.mem x).mpr ⟨hx,he⟩, rfl⟩)

theorem Fits.same_image (h : Fits H E e l u f) : e.image f = e.image u.1 :=
  image_congr h.root

variable [Fintype U]

variable [Fintype V]

noncomputable def bases (H : Finset (Finset U)) (e : Finset V) : Finset (V → U) := by
  classical
  exact univ.filter (Base H e)

theorem mem_bases : g ∈ bases H e ↔ Base H e g := by
  classical
  simp [bases]

noncomputable def marks (H : Finset (Finset U)) (e : Finset V) : Finset (State V U) := by
  classical
  exact (bases H e).biUnion fun a => (cuts (spare e a)).image (Prod.mk a)

theorem mem_marks : u ∈ marks H e ↔ Mark H e u := by
  classical
  rw [marks, mem_biUnion]
  constructor
  · rintro ⟨a, ha, hu⟩
    obtain ⟨⟨P, Q⟩, hm, rfl⟩ := mem_image.mp hu
    exact ⟨mem_bases.mp ha, mem_cuts.mp hm⟩
  · intro hu
    exact ⟨u.1, mem_bases.mpr hu.base,
      mem_image.mpr ⟨(u.2.1,u.2.2), mem_cuts.mpr hu.tail, rfl⟩⟩

noncomputable def pool (H : Finset (Finset U)) (E : Finset (Finset V))
    (e : Finset V) (l : List V) (u : State V U) : Finset (V → U) := by
  classical
  exact univ.filter (Fits H E e l u)

theorem mem_pool : f ∈ pool H E e l u ↔ Fits H E e l u f := by
  classical
  simp [pool]

noncomputable def score (H : Finset (Finset U)) (E : Finset (Finset V))
    (e : Finset V) (l : List V) (u : State V U) : ℕ :=
  (pool H E e l u).card

theorem score_limit (H : Finset (Finset U)) (E : Finset (Finset V))
    (e : Finset V) (l : List V) (u : State V U) :
    score H E e l u ≤ Fintype.card (V → U) :=
  card_le_univ _

end TreeCount

/- Counting assignments of the root edge -/

namespace TreeCount

open Finset

section Bases

variable {V U : Type} [DecidableEq V] [Inhabited U]
  {e : Finset V} {s : Finset U}

/-- Extend a bijection of the two edges to the prescribed default off the root. -/
private def edgeFun (σ : ↥e ≃ ↥s) (x : V) : U :=
  if hx : x ∈ e then (σ ⟨x, hx⟩).val else default

private lemma edgeFun_mem (σ : ↥e ≃ ↥s) {x : V} (hx : x ∈ e) :
    edgeFun σ x = (σ ⟨x, hx⟩).val := dif_pos hx

private lemma edgeFun_clean (σ : ↥e ≃ ↥s) : Clean e (edgeFun σ) :=
  fun _ hx => dif_neg hx

private lemma edgeFun_inj (σ : ↥e ≃ ↥s) : Set.InjOn (edgeFun σ) ↑e := by
  intro x hx y hy h
  rw [edgeFun_mem σ hx, edgeFun_mem σ hy] at h
  have heq : σ ⟨x, hx⟩ = σ ⟨y, hy⟩ := Subtype.ext h
  exact congrArg Subtype.val (σ.injective heq)

variable [DecidableEq U]

private lemma edgeFun_image (σ : ↥e ≃ ↥s) : e.image (edgeFun σ) = s := by
  ext u
  constructor
  · intro hu
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
    rw [edgeFun_mem σ hx]
    exact (σ ⟨x, hx⟩).property
  · intro hu
    let y : ↥s := ⟨u, hu⟩
    refine mem_image.mpr ⟨(σ.symm y).val, (σ.symm y).property, ?_⟩
    rw [edgeFun_mem σ (σ.symm y).property]
    exact congrArg Subtype.val (σ.apply_symm_apply y)

variable [Fintype U] [Fintype V] {r : ℕ} {H : Finset (Finset U)}

/-- The bases with image s are parametrized by the bijections from e to s. -/
private lemma bases_fiber_card (he : e.card = r) (hs : s ∈ H) (hc : s.card = r) :
    ((bases H e).filter fun g => e.image g = s).card = r.factorial := by
  classical
  have heq : Fintype.card ↥e = Fintype.card ↥s := by
    rw [Fintype.card_coe, Fintype.card_coe, he, hc]
  have hcard : (univ : Finset (↥e ≃ ↥s)).card = r.factorial := by
    rw [card_univ, Fintype.card_equiv (Fintype.equivOfCardEq heq), Fintype.card_coe, he]
  rw [← hcard]
  symm
  refine card_bij (fun σ _ => edgeFun σ) ?_ ?_ ?_
  · intro σ _
    refine mem_filter.mpr ⟨mem_bases.mpr ⟨edgeFun_clean σ, edgeFun_inj σ, ?_⟩,
      edgeFun_image σ⟩
    rw [edgeFun_image σ]
    exact hs
  · intro σ _ τ _ eq
    apply Equiv.ext
    intro x
    apply Subtype.ext
    have h := congrFun eq x.val
    rw [edgeFun_mem σ x.property, edgeFun_mem τ x.property] at h
    exact h
  · intro g hg
    obtain ⟨hb, himg⟩ := mem_filter.mp hg
    have base := mem_bases.mp hb
    let f : ↥e → ↥s := fun x => ⟨g x.val, by
      rw [← himg]
      exact mem_image_of_mem g x.property⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y h
        exact Subtype.ext (base.inj x.property y.property (congrArg Subtype.val h))
      · intro y
        have hy : y.val ∈ e.image g := by rw [himg]; exact y.property
        obtain ⟨x, hx, hxy⟩ := mem_image.mp hy
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    let σ := Equiv.ofBijective f hf
    refine ⟨σ, mem_univ _, (edgeFun_clean σ).ext base.clean ?_⟩
    intro x hx
    exact edgeFun_mem σ hx

theorem bases_card (he : e.card = r) (hH : OMA.S_arxiv_2609_08012.IsUniform r H) :
    (bases H e).card = H.card * r.factorial := by
  have hm : Set.MapsTo (fun g : V → U => e.image g) ↑(bases H e) ↑H :=
    fun _ hg => (mem_bases.mp hg).edge
  rw [card_eq_sum_card_fiberwise hm]
  exact sum_const_nat fun s hs => bases_fiber_card he hs (hH s hs)

end Bases

theorem marks_card {V U : Type} [DecidableEq V] [DecidableEq U] [Inhabited U]
    [Fintype U] [Fintype V] {r : ℕ} {H : Finset (Finset U)} {e : Finset V}
    (he : e.card = r) (hH : OMA.S_arxiv_2609_08012.IsUniform r H) :
    (marks H e).card = H.card * r.factorial * (Fintype.card U - r + 1).factorial := by
  classical
  rw [marks, card_biUnion]
  · rw [← bases_card he hH]
    apply sum_const_nat
    intro g hg
    have hinj : Function.Injective (Prod.mk g : List U × List U → State V U) :=
      fun _ _ eq => (Prod.mk.inj eq).2
    have hc := hH _ (mem_bases.mp hg).edge
    rw [card_image_of_injective _ hinj, cuts_card, spare,
      card_sdiff_of_subset (subset_univ _), card_univ, hc]
  · intro g _ h _ hne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, _, hp⟩ := mem_image.mp hu
    obtain ⟨q, _, hq⟩ := mem_image.mp hv
    exact hne (congrArg Prod.fst (hp.trans hq.symm))

end TreeCount

/- Combining embeddings and orders on two pieces -/

namespace TreeCount

open Finset

variable {V U : Type} [DecidableEq V]
  {H : Finset (Finset U)} {E F : Finset (Finset V)} {e : Finset V}
  {f g : V → U} {l m : List V} {u : State V U} {a b : ℕ}

def paste (s : Finset V) (f g : V → U) (x : V) : U :=
  if x ∈ s then f x else g x

theorem paste_left {s : Finset V} {x : V} (h : x ∈ s) :
    paste s f g x = f x := if_pos h

theorem paste_right {s t : Finset V} {x : V} (h : x ∈ t)
    (hfg : ∀ z ∈ s, z ∈ t → f z = g z) : paste s f g x = g x := by
  by_cases hx : x ∈ s
  · exact (paste_left hx).trans (hfg x hx h)
  · exact if_neg hx

variable [DecidableEq U] [Inhabited U]

theorem Base.single (h : Base H e g) : Embeds H {e} g := by
  refine ⟨?_, ?_, ?_⟩
  · rw [verts_singleton]; exact h.clean
  · rw [verts_singleton]; exact h.inj
  · intro s hs
    rw [mem_singleton.mp hs]
    exact h.edge

theorem Embeds.paste_union (hf : Embeds H E f) (hg : Embeds H F g)
    (he : ∀ x ∈ verts E, x ∈ verts F → f x = g x)
    (hc : ∀ x ∈ verts E, ∀ y ∈ verts F, f x = g y → x = y) :
    Embeds H (E ∪ F) (paste (verts E) f g) := by
  have h₁ : ∀ x ∈ verts E, paste (verts E) f g x = f x := fun _ hx => paste_left hx
  have h₂ : ∀ x ∈ verts F, paste (verts E) f g x = g x := fun _ hx => paste_right hx he
  constructor
  · rw [verts_union]
    intro x hx
    simp only [mem_union, not_or] at hx
    rw [paste, if_neg hx.1, hg.clean x hx.2]
  · rw [verts_union]
    intro x hx y hy eq
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · rw [h₁ x hx, h₁ y hy] at eq
      exact hf.inj hx hy eq
    · rw [h₁ x hx, h₂ y hy] at eq
      exact hc x hx y hy eq
    · rw [h₂ x hx, h₁ y hy] at eq
      exact (hc y hy x hx eq.symm).symm
    · rw [h₂ x hx, h₂ y hy] at eq
      exact hg.inj hx hy eq
  · intro s hs
    rcases mem_union.mp hs with hs | hs
    · have heq : s.image (paste (verts E) f g) = s.image f :=
        image_congr fun x hx => h₁ x (edge_sub_verts hs hx)
      rw [heq]
      exact hf.edge s hs
    · have heq : s.image (paste (verts E) f g) = s.image g :=
        image_congr fun x hx => h₂ x (edge_sub_verts hs hx)
      rw [heq]
      exact hg.edge s hs

theorem agree_of_paste (hf : Embeds H E f) (hg : Embeds H F g)
    (he : ∀ x ∈ verts E, x ∈ verts F → f x = g x) :
    restrictTo (verts E) (paste (verts E) f g) = f ∧
      restrictTo (verts F) (paste (verts E) f g) = g :=
  ⟨restrict_eq hf.clean (fun _ hx => paste_left hx),
    restrict_eq hg.clean (fun _ hx => paste_right hx he)⟩

theorem OrderOK.join (hl : OrderOK E e a l) (hm : OrderOK F e b m)
    (hi : verts E ∩ verts F = e) : OrderOK (E ∪ F) e (a+b) (l ++ m) := by
  constructor
  · refine List.nodup_append.mpr ⟨hl.nodup, hm.nodup, ?_⟩
    intro x hx y hy hxy
    subst y
    obtain ⟨h₁, h₂⟩ := (hl.mem x).mp hx
    exact h₂ (hi ▸ mem_inter.mpr ⟨h₁, ((hm.mem x).mp hy).1⟩)
  · intro x
    rw [List.mem_append, hl.mem, hm.mem, verts_union, mem_union]
    exact or_and_right.symm
  · rw [List.length_append, hl.length, hm.length]

theorem OrderOK.leaf {y z : V} {B : Finset V} (hl : OrderOK E (insert y B) a l)
    (hsub : insert y B ⊆ verts E) (hy : y ∉ B) (hz : z ∉ verts E) :
    OrderOK (insert (insert z B) E) (insert z B) (a+1) (l ++ [y]) := by
  have hyE := hsub (mem_insert_self y B)
  have hne : y ≠ z := fun h => hz (h ▸ hyE)
  constructor
  · refine List.nodup_append.mpr ⟨hl.nodup, by simp, ?_⟩
    intro x hx w hx' heq
    subst w
    have hxy := List.mem_singleton.mp hx'
    exact ((hl.mem x).mp hx).2 (mem_insert.mpr (.inl hxy))
  · intro x
    rw [List.mem_append, hl.mem, List.mem_singleton, verts_insert, mem_union,
      mem_insert, mem_insert]
    by_cases hxy : x = y
    · subst x
      simp [hne, hy, hyE]
    by_cases hxz : x = z
    · subst x
      simp [hz, hxy]
    simp [hxy, hxz]
    exact fun h₁ h₂ => False.elim (h₁ h₂)
  · rw [List.length_append, hl.length, List.length_singleton]

end TreeCount

/- The first prefix crossing a threshold and the inverse rotation -/

namespace TreeCount

variable {U V : Type}

/-- Least prefix at which a given score is exceeded. Only levels reached
by the full prefix are used. -/
noncomputable def firstHit (F : List U → ℕ) (j : ℕ) (P : List U) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, j < F (P.take i) then Nat.find h else 0

theorem firstHit_spec {F : List U → ℕ} {j : ℕ} {P : List U} (h : j < F P) :
    firstHit F j P ≤ P.length ∧ j < F (P.take (firstHit F j P)) ∧
    ∀ a < firstHit F j P, F (P.take a) ≤ j := by
  classical
  have he : ∃ i : ℕ, j < F (P.take i) := ⟨P.length, by simpa using h⟩
  rw [firstHit, dif_pos he]
  exact ⟨Nat.find_min' he (by simpa using h : j < F (P.take P.length)),
    Nat.find_spec he, fun _ ha => Nat.le_of_not_lt (Nat.find_min he ha)⟩

theorem firstHit_eq {F : List U → ℕ} {j i : ℕ} {P : List U}
    (hi : j < F (P.take i)) (hm : ∀ a < i, F (P.take a) ≤ j) :
    firstHit F j P = i := by
  classical
  have he : ∃ b : ℕ, j < F (P.take b) := ⟨i, hi⟩
  rw [firstHit, dif_pos he]
  apply Nat.le_antisymm (Nat.find_min' he hi)
  exact Nat.le_of_not_lt fun h => (Nat.not_lt_of_le (hm _ h)) (Nat.find_spec he)

theorem take_cut {P : List U} (Q : List U) {i a : ℕ}
    (h : a ≤ i) (hi : i ≤ P.length) :
    (P.take i ++ Q).take a = P.take a := by
  rw [List.take_append_of_le_length, List.take_take, min_eq_left h]
  rw [List.length_take, min_eq_left hi]
  exact h

theorem firstHit_suffix {F : List U → ℕ} {j : ℕ} {P : List U} (h : j < F P)
    (Q : List U) :
    firstHit F j (P.take (firstHit F j P) ++ Q) = firstHit F j P := by
  obtain ⟨hi, ha, hm⟩ := firstHit_spec h
  apply firstHit_eq
  · rw [take_cut Q le_rfl hi]
    exact ha
  · intro a hlt
    rw [take_cut Q hlt.le hi]
    exact hm a hlt

def rotateAt (i : ℕ) (u : State V U) : State V U :=
  (u.1, u.2.1.drop i, u.2.1.take i ++ u.2.2)

noncomputable def rotateLevel (F : (V → U) → List U → ℕ) (j : ℕ) (u : State V U) : State V U :=
  rotateAt (firstHit (F u.1) j u.2.1) u

def unrotateAt (i : ℕ) (v : State V U) : State V U :=
  (v.1, v.2.2.take i ++ v.2.1, v.2.2.drop i)

theorem unrotateAt_eq {i : ℕ} {u : State V U} (hi : i ≤ u.2.1.length) :
    unrotateAt i (rotateAt i u) = u := by
  have ht : (u.2.1.take i).length = i := by rw [List.length_take, min_eq_left hi]
  have h₁ := List.take_left (l₁ := u.2.1.take i) (l₂ := u.2.2)
  have h₂ := List.drop_left (l₁ := u.2.1.take i) (l₂ := u.2.2)
  rw [ht] at h₁ h₂
  simp only [unrotateAt, rotateAt, h₁, h₂, List.take_append_drop]

theorem recover_level {F : (V → U) → List U → ℕ} {j : ℕ} {u : State V U}
    (h : j < F u.1 u.2.1) :
    unrotateAt (firstHit (F (rotateLevel F j u).1) j (rotateLevel F j u).2.2)
      (rotateLevel F j u) = u := by
  unfold rotateLevel
  change unrotateAt (firstHit (F u.1) j
    (u.2.1.take (firstHit (F u.1) j u.2.1) ++ u.2.2)) _ = _
  rw [firstHit_suffix h]
  exact unrotateAt_eq (firstHit_spec h).1

theorem rotate_inj {F : (V → U) → List U → ℕ} {j : ℕ} {u v : State V U}
    (hu : j < F u.1 u.2.1) (hv : j < F v.1 v.2.1)
    (eq : rotateLevel F j u = rotateLevel F j v) : u = v := by
  have h := recover_level (F := F) (u := u) hu
  rw [eq, recover_level (F := F) (u := v) hv] at h
  exact h.symm

variable [DecidableEq U] [Inhabited U] [Fintype U]
  {H : Finset (Finset U)} {e : Finset V} {u : State V U}

theorem Mark.rotate (h : Mark H e u) (i : ℕ) : Mark H e (rotateAt i u) := by
  apply h.tail_eq (v := rotateAt i u) rfl
  change (u.2.1.drop i ++ (u.2.1.take i ++ u.2.2)).Perm (u.2.1 ++ u.2.2)
  rw [← List.append_assoc]
  have hp : (u.2.1.drop i ++ u.2.1.take i).Perm (u.2.1.take i ++ u.2.1.drop i) :=
    List.perm_append_comm
  rw [List.take_append_drop] at hp
  exact hp.append_right _

end TreeCount

/- Disjoint embeddings on the two parts of a prefix -/

namespace TreeCount

open Finset

variable {V U : Type} [DecidableEq V] [DecidableEq U] [Inhabited U]
   {H : Finset (Finset U)} {E F : Finset (Finset V)} {e : Finset V}
   {u : State V U} {a b i : ℕ} {l m : List V} {f g : V → U}

def leftAt (u : State V U) (i : ℕ) : State V U := (u.1, u.2.1.take i, [])

theorem branch_agree (hi : verts E ∩ verts F = e)
    (hf : Fits H E e l (leftAt u i) f)
    (hg : Fits H F e m (rotateAt i u) g) :
    ∀ x ∈ verts E, x ∈ verts F → f x = g x := by
  intro x hx hy
  have he : x ∈ e := by rw [← hi]; exact mem_inter.mpr ⟨hx, hy⟩
  exact (hf.root x he).trans (hg.root x he).symm

variable [Fintype U]

theorem branch_cross (hu : Mark H e u) (he : e ⊆ verts E) (he' : e ⊆ verts F)
    (hl : OrderOK E e a l) (hm : OrderOK F e b m)
    (hf : Fits H E e l (leftAt u i) f)
    (hg : Fits H F e m (rotateAt i u) g) :
    ∀ x ∈ verts E, ∀ y ∈ verts F, f x = g y → x = y := by
  intro x hx y hy eq
  by_cases hxe : x ∈ e
  · exact hg.inj (he' hxe) hy
      (((hg.root x hxe).trans (hf.root x hxe).symm).trans eq)
  by_cases hye : y ∈ e
  · exact hf.inj hx (he hye)
      (eq.trans ((hg.root y hye).trans (hf.root y hye).symm))
  have hnodup : (u.2.1.take i ++ u.2.1.drop i).Nodup := by
    rw [List.take_append_drop]
    exact (List.nodup_append.mp hu.nodup).1
  have h₁ : f x ∈ u.2.1.take i := hf.inside hl hx hxe
  have h₂ : g y ∈ u.2.1.drop i := hg.inside hm hy hye
  rw [eq] at h₁
  exact False.elim ((List.nodup_append.mp hnodup).2.2 _ h₁ _ h₂ rfl)

theorem branch_fit (hu : Mark H e u) (he : e ⊆ verts E) (he' : e ⊆ verts F)
    (hi : verts E ∩ verts F = e) (hl : OrderOK E e a l) (hm : OrderOK F e b m)
    (hf : Fits H E e l (leftAt u i) f)
    (hg : Fits H F e m (rotateAt i u) g) :
    Fits H (E ∪ F) e (l ++ m) u (paste (verts E) f g) := by
  have ha := branch_agree hi hf hg
  refine ⟨hf.toEmbeds.paste_union hg.toEmbeds ha
    (branch_cross hu he he' hl hm hf hg), ?_, ?_⟩
  · intro x hx
    exact (paste_left (he hx)).trans (hf.root x hx)
  · have h₁ : l.map (paste (verts E) f g) = l.map f :=
      List.map_congr_left fun x hx => paste_left ((hl.mem x).mp hx).1
    have h₂ : m.map (paste (verts E) f g) = m.map g :=
      List.map_congr_left fun x hx => paste_right ((hm.mem x).mp hx).1 ha
    rw [List.map_append, h₁, h₂]
    have hs : (l.map f ++ m.map g).Sublist (u.2.1.take i ++ u.2.1.drop i) :=
      hf.seq.append hg.seq
    rwa [List.take_append_drop] at hs

variable [Fintype V]

theorem branch_fiber (hu : Mark H e u) (he : e ⊆ verts E) (he' : e ⊆ verts F)
    (hi : verts E ∩ verts F = e) (hl : OrderOK E e a l) (hm : OrderOK F e b m)
    (hf : f ∈ pool H E e l (leftAt u i)) :
    score H F e m (rotateAt i u) ≤
      ((pool H (E ∪ F) e (l ++ m) u).filter fun z => restrictTo (verts E) z = f).card := by
  have hleft := mem_pool.mp hf
  apply card_le_card_of_injOn (paste (verts E) f)
  · intro g hg
    have hr := mem_pool.mp hg
    exact mem_filter.mpr ⟨mem_pool.mpr (branch_fit hu he he' hi hl hm hleft hr),
      (agree_of_paste hleft.toEmbeds hr.toEmbeds (branch_agree hi hleft hr)).1⟩
  · intro g hg g' hg' eq
    have ha := mem_pool.mp hg
    have hb := mem_pool.mp hg'
    have h₁ := (agree_of_paste hleft.toEmbeds ha.toEmbeds (branch_agree hi hleft ha)).2
    have h₂ := (agree_of_paste hleft.toEmbeds hb.toEmbeds (branch_agree hi hleft hb)).2
    rw [eq, h₂] at h₁
    exact h₁.symm

end TreeCount

/- The comparison inequality at a branch -/

namespace TreeCount

open Finset

variable {V U : Type} [DecidableEq V] [DecidableEq U] [Inhabited U]
    [Fintype V] [Fintype U]
    {H : Finset (Finset U)} {E F : Finset (Finset V)} {e : Finset V}
    {u : State V U} {a b : ℕ} {l m : List V}

/-- The inductive invariant for the chosen order of the non-root vertices. -/
def AllSubsets (H : Finset (Finset U)) (E : Finset (Finset V))
    (e : Finset V) (k : ℕ) (l : List V) : Prop :=
  ∀ D ⊆ marks H e,
    curve (Fintype.card U).factorial k D.card ≤ ∑ z ∈ D, score H E e l z

noncomputable def onPrefix (H : Finset (Finset U)) (E : Finset (Finset V))
    (e : Finset V) (l : List V) (g : V → U) (P : List U) : ℕ :=
  score H E e l (g, P, [])

theorem score_prefix (H : Finset (Finset U)) (E : Finset (Finset V))
    (e : Finset V) (l : List V) (u : State V U) :
    score H E e l u = onPrefix H E e l u.1 u.2.1 := by
  unfold onPrefix score
  congr 1
  ext f
  simp only [mem_pool]
  exact ⟨fun h => ⟨h.toEmbeds, h.root, h.seq⟩, fun h => ⟨h.toEmbeds, h.root, h.seq⟩⟩

theorem mono_pool (H : Finset (Finset U)) (E : Finset (Finset V)) (e : Finset V)
    (l : List V) (u : State V U) :
    Monotone (fun i => pool H E e l (leftAt u i)) := by
  intro i j hij
  have h : (u.2.1.take i).Sublist (u.2.1.take j) := by
    have ht := List.take_sublist i (u.2.1.take j)
    rwa [List.take_take, min_eq_left hij] at ht
  intro f hf
  have ha := mem_pool.mp hf
  exact mem_pool.mpr ⟨ha.toEmbeds, ha.root, ha.seq.trans h⟩

theorem rotate_cost (hu : Mark H e u) (he : e ⊆ verts E) (he' : e ⊆ verts F)
    (hi : verts E ∩ verts F = e) (hl : OrderOK E e a l) (hm : OrderOK F e b m) :
    ∑ j ∈ range (score H E e l u),
      score H F e m (rotateLevel (onPrefix H E e l) j u) ≤ score H (E ∪ F) e (l ++ m) u := by
  let S := fun i => pool H E e l (leftAt u i)
  let T := pool H (E ∪ F) e (l ++ m) u
  let C := fun f => (T.filter (fun z => restrictTo (verts E) z = f)).card
  let R := fun i => score H F e m (rotateAt i u)
  let payment := fun j => score H F e m (rotateLevel (onPrefix H E e l) j u)
  have hC : ∀ i ≤ u.2.1.length, ∀ f ∈ S i, R i ≤ C f := by
    intro i _ f hf
    exact branch_fiber hu he he' hi hl hm hf
  have hpay : ∀ i ≤ u.2.1.length, ∀ j < (S i).card,
      (∀ w < i, (S w).card ≤ j) → payment j = R i := by
    intro i _ j hj hprev
    have hf : firstHit (onPrefix H E e l u.1) j u.2.1 = i :=
      firstHit_eq hj hprev
    unfold payment rotateLevel
    rw [hf]
  have hc : score H E e l u = (S u.2.1.length).card := by
    rw [score_prefix]
    simp only [S, leftAt, List.take_length, onPrefix, score]
  rw [hc]
  refine (growth_bound S C R payment u.2.1.length (mono_pool H E e l u) hC hpay).trans ?_
  change (∑ f ∈ S u.2.1.length, (T.filter fun z => restrictTo (verts E) z = f).card) ≤ T.card
  rw [sum_card_fiberwise_eq_card_filter]
  exact card_filter_le _ _

theorem AllSubsets.join (hL : AllSubsets H E e a l) (hR : AllSubsets H F e b m)
    (he : e ⊆ verts E) (he' : e ⊆ verts F) (hi : verts E ∩ verts F = e)
    (hl : OrderOK E e a l) (hm : OrderOK F e b m) :
    AllSubsets H (E ∪ F) e (a+b) (l ++ m) := by
  intro D hD
  refine split_bound (N := Fintype.card (V → U)) (a := a) (b := b)
    (Nat.factorial_pos _) D (marks H e) (score H E e l) (score H F e m)
    (score H (E ∪ F) e (l ++ m)) (rotateLevel (onPrefix H E e l))
    (fun _ h => hL _ (h.trans hD)) hR (fun z _ => score_limit _ _ _ _ z) ?_ ?_ ?_
  · intro j z hz _
    exact mem_marks.mpr ((mem_marks.mp (hD hz)).rotate _)
  · intro j x y _ _ hx hy eq
    rw [score_prefix] at hx hy
    exact rotate_inj hx hy eq
  · intro z hz
    exact rotate_cost (mem_marks.mp (hD hz)) he he' hi hl hm

theorem single_bound (H : Finset (Finset U)) (e : Finset V) :
    AllSubsets H {e} e 0 [] := by
  intro D hD
  rw [curve_base (Nat.factorial_pos _)]
  calc
    _ = ∑ _z ∈ D, (1 : ℕ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro z hz
      have h : Fits H {e} e [] z z.1 :=
        ⟨(mem_marks.mp (hD hz)).base.single, fun _ _ => rfl, List.nil_sublist _⟩
      exact Finset.card_pos.mpr ⟨z.1,mem_pool.mpr h⟩

end TreeCount

/- Reindexing the two root assignments along a common face -/

namespace TreeCount

open Finset

variable {V U : Type} {B : Finset V} {y z : V} {u v : State V U}

noncomputable def lineWord (B : Finset V) (z : V) (u : State V U) : List U :=
  B.toList.map u.1 ++ (u.2.1 ++ u.1 z :: u.2.2)

def position (u : State V U) : ℕ := u.2.1.length

theorem line_parts (h : lineWord B z u = lineWord B z v) :
    (∀ x ∈ B, u.1 x = v.1 x) ∧
      (u.2.1 ++ u.1 z :: u.2.2 = v.2.1 ++ v.1 z :: v.2.2) := by
  obtain ⟨h₁, h₂⟩ := eq_of_eq_append (a := B.toList.map u.1)
    (c := B.toList.map v.1) h (by simp)
  exact ⟨fun x hx => List.map_inj_left.mp h₁ x (mem_toList.mpr hx), h₂⟩

theorem earlier_sublist (h : precedes (lineWord B z) position u v) :
    (u.2.1 ++ [u.1 z]).Sublist v.2.1 := by
  have he := (line_parts h.1).2
  have hlen : (u.2.1 ++ [u.1 z]).length ≤ v.2.1.length := by
    rw [List.length_append, List.length_singleton]
    exact h.2
  have hx : (u.2.1 ++ [u.1 z]) ++ u.2.2 = v.2.1 ++ v.1 z :: v.2.2 := by
    simpa only [List.append_assoc, List.singleton_append] using he
  have ht := congrArg (List.take (u.2.1 ++ [u.1 z]).length) hx
  rw [List.take_left, List.take_append_of_le_length hlen] at ht
  rw [ht]
  exact List.take_sublist _ _

variable [DecidableEq V]

def parentMark (y z : V) (u : State V U) : State V U :=
  (u.1 ∘ Equiv.swap y z, u.2)

theorem parentMark_inj (y z : V) : Function.Injective (parentMark (U := U) y z) := by
  intro u v eq
  have h := Prod.mk.inj eq
  exact Prod.ext (funext ((Equiv.swap y z).surjective.forall.mpr
    (fun x => congrFun h.1 x))) h.2

theorem swap_on_face (hy : y ∉ B) (hz : z ∉ B) {x : V} (hx : x ∈ B) :
    Equiv.swap y z x = x :=
  Equiv.swap_apply_of_ne_of_ne (fun e => hy (e ▸ hx)) (fun e => hz (e ▸ hx))

theorem swap_face_iff (hy : y ∉ B) (hz : z ∉ B) (x : V) :
    Equiv.swap y z x ∈ insert z B ↔ x ∈ insert y B := by
  by_cases h : x = y
  · subst x
    simp
  by_cases hx : x = z
  · subst x
    simp [hy,hz,h,Ne.symm h]
  rw [Equiv.swap_apply_of_ne_of_ne h hx]
  simp [h,hx]

theorem swap_image [DecidableEq U] (hy : y ∉ B) (hz : z ∉ B) (g : V → U) :
    (insert y B).image (g ∘ Equiv.swap y z) = (insert z B).image g := by
  have hb : B.image (g ∘ Equiv.swap y z) = B.image g := by
    apply image_congr
    intro x hx
    simp only [Function.comp_apply, swap_on_face hy hz hx]
  rw [image_insert, image_insert, hb, Function.comp_apply, Equiv.swap_apply_left]

variable [DecidableEq U] [Inhabited U] [Fintype U] {H : Finset (Finset U)}

theorem Mark.parent (h : Mark H (insert z B) u) (hy : y ∉ B) (hz : z ∉ B) :
    Mark H (insert y B) (parentMark y z u) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    exact h.base.clean _ (fun hs => hx ((swap_face_iff hy hz x).mp hs))
  · intro x hx w hw eq
    exact (Equiv.swap y z).injective (h.base.inj ((swap_face_iff hy hz x).mpr hx)
      ((swap_face_iff hy hz w).mpr hw) eq)
  · change (insert y B).image (u.1 ∘ Equiv.swap y z) ∈ H
    rw [swap_image hy hz]
    exact h.base.edge
  · simp only [parentMark, spare, swap_image hy hz]
    exact h.tail

theorem line_unique (hu : Mark H (insert z B) u) (hv : Mark H (insert z B) v)
    (h : lineWord B z u = lineWord B z v) (hp : position u = position v) : u = v := by
  obtain ⟨h₁,h₂⟩ := line_parts h
  obtain ⟨h₃,h₄⟩ := eq_of_eq_append h₂ hp
  obtain ⟨h₅,h₆⟩ := List.cons.inj h₄
  refine Prod.ext (hu.base.clean.ext hv.base.clean ?_) (Prod.ext h₃ h₆)
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact h₅
  · exact h₁ x hx

theorem line_as_words (hu : Mark H (insert z B) u) (hz : z ∉ B) :
    lineWord B z u ∈ words (univ : Finset U) := by
  let R := z :: B.toList
  have hm : ∀ x, x ∈ R ↔ x ∈ insert z B := by
    intro x
    simp [R]
  have hm' : ∀ x, x ∈ R.map u.1 ↔ x ∈ (insert z B).image u.1 := by
    intro x
    simp only [List.mem_map, mem_image, hm]
  have hr : R.Nodup := List.nodup_cons.mpr ⟨by simpa using hz,B.nodup_toList⟩
  have hd : (R.map u.1).Nodup := hr.map_on fun x hx y hy =>
    hu.base.inj ((hm x).mp hx) ((hm y).mp hy)
  have hw : R.map u.1 ++ (u.2.1 ++ u.2.2) ∈ words (univ : Finset U) := by
    rw [mem_words]
    constructor
    · refine List.nodup_append.mpr ⟨hd, hu.nodup, ?_⟩
      intro x hx y hy he
      subst y
      exact (mem_sdiff.mp ((words_mem hu.tail x).mp hy)).2 ((hm' x).mp hx)
    · ext x
      simp only [List.mem_toFinset, List.mem_append, hm', words_mem hu.tail,
        spare, mem_sdiff, mem_univ, true_and, iff_true]
      exact Classical.em _
  apply words_perm hw
  change (B.toList.map u.1 ++ (u.2.1 ++ u.1 z :: u.2.2)).Perm
    (u.1 z :: (B.toList.map u.1 ++ (u.2.1 ++ u.2.2)))
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_middle

theorem line_avoid (hv : Mark H (insert z B) v)
    (h : precedes (lineWord B z) position u v) : u.1 z ≠ v.1 z := by
  intro eq
  have hm : u.1 z ∈ v.2.1 := (earlier_sublist h).subset (by simp)
  rw [eq] at hm
  exact hv.avoid (mem_insert_self _ _) (List.mem_append.mpr (.inl hm))

theorem line_value_unique (hu : Mark H (insert z B) u) (hv : Mark H (insert z B) v)
    (h : lineWord B z u = lineWord B z v) (hx : u.1 z = v.1 z) : u = v := by
  rcases lt_trichotomy (position u) (position v) with hlt | he | hgt
  · exact False.elim (line_avoid hv ⟨h,hlt⟩ hx)
  · exact line_unique hu hv h he
  · exact False.elim (line_avoid hu ⟨h.symm,hgt⟩ hx.symm)

end TreeCount

/- The leaf inequality and the structural induction -/

namespace TreeCount

open Finset

variable {V U : Type} [DecidableEq V] [DecidableEq U] [Inhabited U]
    [Fintype U]
    {E : Finset (Finset V)} {B : Finset V} {z y : V} {a : ℕ} {l : List V}
    {H : Finset (Finset U)} {u v : State V U} {f : V → U}

theorem leaf_paste (he : insert y B ⊆ verts E) (hy : y ∉ B) (hz : z ∉ verts E)
    (hl : OrderOK E (insert y B) a l)
    (hv : Mark H (insert z B) v) (huv : precedes (lineWord B z) position u v)
    (hf : Fits H E (insert y B) l (parentMark y z u) f) :
    Fits H (insert (insert z B) E) (insert z B) (l ++ [y]) v (paste (verts E) f v.1) ∧
      paste (verts E) f v.1 y = u.1 z := by
  have hyE : y ∈ verts E := he (mem_insert_self _ _)
  have hb : B ⊆ verts E := (subset_insert y B).trans he
  have hzB : z ∉ B := fun hx => hz (hb hx)
  have hag : ∀ x ∈ B, f x = v.1 x := by
    intro x hx
    have hr := hf.root x (mem_insert_of_mem hx)
    change f x = u.1 (Equiv.swap y z x) at hr
    rw [swap_on_face hy hzB hx] at hr
    exact hr.trans ((line_parts huv.1).1 x hx)
  have hroot : ∀ x ∈ verts E, x ∈ verts {insert z B} → f x = v.1 x := by
    rw [verts_singleton]
    intro x hx he'
    rcases mem_insert.mp he' with rfl | he'
    · contradiction
    · exact hag x he'
  have hyp : f y = u.1 z := by
    have hr := hf.root y (mem_insert_self y B)
    change f y = u.1 (Equiv.swap y z y) at hr
    rwa [Equiv.swap_apply_left] at hr
  have hseq : ((l ++ [y]).map f).Sublist v.2.1 := by
    rw [List.map_append, List.map_singleton, hyp]
    exact (hf.seq.append (List.Sublist.refl [u.1 z])).trans (earlier_sublist huv)
  have hcross : ∀ x ∈ verts E, ∀ w ∈ verts {insert z B}, f x = v.1 w → x = w := by
    rw [verts_singleton]
    intro x hx w hw heq
    by_cases hxB : x ∈ B
    · exact hv.base.inj (mem_insert_of_mem hxB) hw ((hag x hxB).symm.trans heq)
    have hxl : x ∈ l ++ [y] := by
      by_cases h : x = y
      · simp [h]
      · exact List.mem_append.mpr (.inl ((hl.mem x).mpr ⟨hx,by simp [h, hxB]⟩))
    have hx' : v.1 w ∈ v.2.1 := hseq.subset (List.mem_map.mpr ⟨x,hxl,heq⟩)
    exact False.elim (hv.avoid hw (List.mem_append.mpr (.inl hx')))
  have hnew := hf.toEmbeds.paste_union hv.base.single hroot hcross
  rw [union_singleton] at hnew
  refine ⟨⟨hnew, ?_, ?_⟩, (paste_left hyE).trans hyp⟩
  · intro x hx
    exact paste_right (t := verts {insert z B}) (by rwa [verts_singleton]) hroot
  · have hmap : (l ++ [y]).map (paste (verts E) f v.1) = (l ++ [y]).map f := by
      apply List.map_congr_left
      intro x hx
      apply paste_left
      rcases List.mem_append.mp hx with h | h
      · exact ((hl.mem x).mp h).1
      · rwa [List.mem_singleton.mp h]
    rw [hmap]
    exact hseq

variable [Fintype V]

theorem leaf_fiber (he : insert y B ⊆ verts E) (hy : y ∉ B) (hz : z ∉ verts E)
    (hl : OrderOK E (insert y B) a l)
    (hv : Mark H (insert z B) v) (huv : precedes (lineWord B z) position u v) :
    score H E (insert y B) l (parentMark y z u) ≤
      ((pool H (insert (insert z B) E) (insert z B) (l ++ [y]) v).filter
        (fun w => w y = u.1 z)).card := by
  apply card_le_card_of_injOn (fun f => paste (verts E) f v.1)
  · intro f hf
    have h := leaf_paste he hy hz hl hv huv (mem_pool.mp hf)
    exact mem_filter.mpr ⟨mem_pool.mpr h.1, h.2⟩
  · intro f hf g hg eq
    refine (mem_pool.mp hf).clean.ext (mem_pool.mp hg).clean ?_
    intro x hx
    have h := congrFun eq x
    simp only [paste_left hx] at h
    exact h

theorem earlier_cost (he : insert y B ⊆ verts E) (hy : y ∉ B) (hz : z ∉ verts E)
    (hl : OrderOK E (insert y B) a l)
    (D : Finset (State V U)) (hD : D ⊆ marks H (insert z B))
    (hv : Mark H (insert z B) v) :
    ∑ u ∈ D.filter (fun u => precedes (lineWord B z) position u v),
        score H E (insert y B) l (parentMark y z u) ≤
      score H (insert (insert z B) E) (insert z B) (l ++ [y]) v := by
  let A := D.filter fun u => precedes (lineWord B z) position u v
  let T := pool H (insert (insert z B) E) (insert z B) (l ++ [y]) v
  have hi : Set.InjOn (fun u : State V U => u.1 z) ↑A := by
    intro p hp q hq eq
    obtain ⟨hp₁, hp₂⟩ := mem_filter.mp hp
    obtain ⟨hq₁, hq₂⟩ := mem_filter.mp hq
    exact line_value_unique (mem_marks.mp (hD hp₁)) (mem_marks.mp (hD hq₁))
      (hp₂.1.trans hq₂.1.symm) eq
  calc
    _ ≤ ∑ u ∈ A, (T.filter fun w => w y = u.1 z).card :=
      sum_le_sum fun u hu => leaf_fiber he hy hz hl hv (mem_filter.mp hu).2
    _ = ∑ x ∈ A.image (fun u => u.1 z), (T.filter fun w => w y = x).card :=
      by rw [sum_image hi]
    _ ≤ T.card := by
      rw [sum_card_fiberwise_eq_card_filter T (A.image (fun u => u.1 z)) (fun w => w y)]
      exact card_filter_le _ _

theorem AllSubsets.leaf (hL : AllSubsets H E (insert y B) a l)
    (he : insert y B ⊆ verts E) (hy : y ∉ B) (hz : z ∉ verts E)
    (hl : OrderOK E (insert y B) a l) :
    AllSubsets H (insert (insert z B) E) (insert z B) (a+1) (l ++ [y]) := by
  intro D hD
  have hzB : z ∉ B := fun hx => hz (he (mem_insert_of_mem hx))
  refine line_step (a := a) (Nat.factorial_pos _) D (lineWord B z) position
    (fun u => score H E (insert y B) l (parentMark y z u))
    (score H (insert (insert z B) E) (insert z B) (l ++ [y])) ?_ ?_ ?_ ?_
  · have hm : D.image (lineWord B z) ⊆ words (univ : Finset U) := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
      exact line_as_words (mem_marks.mp (hD hv)) hzB
    simpa only [words_card, card_univ] using card_le_card hm
  · intro u hu v hv
    exact line_unique (mem_marks.mp (hD hu)) (mem_marks.mp (hD hv))
  · intro A ha
    have him : A.image (parentMark y z) ⊆ marks H (insert y B) := by
      intro w hw
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
      exact mem_marks.mpr ((mem_marks.mp (hD (ha hu))).parent hy hzB)
    have hh := hL _ him
    rw [card_image_of_injective _ (parentMark_inj y z),
      sum_image (parentMark_inj y z).injOn] at hh
    exact hh
  · intro v hv
    exact earlier_cost he hy hz hl D hD (mem_marks.mp (hD hv))

theorem Rooted.scores {r : ℕ} {e : Finset V} (ht : Rooted r E e a)
    (H : Finset (Finset U)) :
    ∃ l, OrderOK E e a l ∧ AllSubsets H E e a l := by
  induction ht with
  | @single e he =>
    refine ⟨[], ⟨List.nodup_nil, ?_, rfl⟩, single_bound H e⟩
    intro x
    simp [verts_singleton]
  | @leaf E f B z y k old hf hy hz ih =>
    subst f
    obtain ⟨l,hl,h⟩ := ih
    exact ⟨l ++ [y], hl.leaf old.root_sub hy hz, h.leaf old.root_sub hy hz hl⟩
  | split left right hi iha ihb =>
    obtain ⟨l,hl,h⟩ := iha
    obtain ⟨m,hm,h'⟩ := ihb
    exact ⟨l ++ m, hl.join hm hi, h.join h' left.root_sub right.root_sub hi hl hm⟩

end TreeCount

/- Double counting all ordered embeddings -/

namespace TreeCount

open Finset

variable {V U : Type} [DecidableEq V] [DecidableEq U] [Inhabited U]
    [Fintype U] [Fintype V]
    {E : Finset (Finset V)} {e : Finset V} {l : List V} {H : Finset (Finset U)}
    {a r : ℕ} {f : V → U}

noncomputable def copies (H : Finset (Finset U)) (E : Finset (Finset V)) :
    Finset (V → U) := by
  classical
  exact univ.filter (Embeds H E)

theorem mem_copies : f ∈ copies H E ↔ Embeds H E f := by
  classical
  simp [copies]

theorem copies_le (hall : verts E = univ) (H : Finset (Finset U)) :
    (copies H E).card ≤ Nat.card {g : V ↪ U // ∀ e ∈ E, e.map g ∈ H} := by
  classical
  let lift : ↥(copies H E) → {g : V ↪ U // ∀ e ∈ E, e.map g ∈ H} := fun x => by
    have h := mem_copies.mp x.property
    have hi : Function.Injective x.val := by
      intro i j he
      exact h.inj (by rw [hall]; exact mem_univ i) (by rw [hall]; exact mem_univ j) he
    refine ⟨⟨x.val, hi⟩, ?_⟩
    intro s hs
    rw [map_eq_image]
    exact h.edge s hs
  have hin : Function.Injective lift := by
    intro x y he
    exact Subtype.ext (congrArg (fun g : {g : V ↪ U // ∀ e ∈ E, e.map g ∈ H} =>
      (g.val : V → U)) he)
  let _ : Fintype {g : V ↪ U // ∀ e ∈ E, e.map g ∈ H} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective lift hin

/-- For a fixed embedding, forgetting the root assignment is injective on
its states. Only cuts whose prefix contains the prescribed sublist remain. -/
theorem state_multiplicity (hh : OMA.S_arxiv_2609_08012.IsUniform r H)
    (he : e ∈ E) (hl : OrderOK E e a l) (hf : f ∈ copies H E) :
    (a+1).factorial *
        ((marks H e).filter fun u => f ∈ pool H E e l u).card ≤
      (Fintype.card U - r + 1).factorial := by
  classical
  have hg := mem_copies.mp hf
  have hnd : (l.map f).Nodup := hl.nodup.map_on (fun x hx y hy =>
    hg.inj ((hl.mem x).mp hx).1 ((hl.mem y).mp hy).1)
  have hb := ordered_cuts_le (spare e f) (l.map f) hnd
  have hcard : (spare e f).card = Fintype.card U - r := by
    rw [spare, card_sdiff_of_subset (subset_univ _), card_univ, hh _ (hg.edge _ he)]
  rw [List.length_map, hl.length, hcard] at hb
  refine le_trans (Nat.mul_le_mul_left _ ?_) hb
  apply card_le_card_of_injOn Prod.snd
  · intro u hu
    obtain ⟨hmark, hfit⟩ := mem_filter.mp hu
    have hm := mem_marks.mp hmark
    have hp := mem_pool.mp hfit
    refine mem_filter.mpr ⟨mem_cuts.mpr ?_, hp.seq⟩
    rw [spare, hp.same_image]
    exact hm.tail
  · intro u hu v hv eq
    obtain ⟨hu₁,hu₂⟩ := mem_filter.mp hu
    obtain ⟨hv₁,hv₂⟩ := mem_filter.mp hv
    refine Prod.ext ((mem_marks.mp hu₁).base.clean.ext (mem_marks.mp hv₁).base.clean ?_) eq
    intro x hx
    exact ((mem_pool.mp hu₂).root x hx).symm.trans ((mem_pool.mp hv₂).root x hx)

theorem sum_scores (H : Finset (Finset U)) (E : Finset (Finset V)) (e : Finset V)
    (l : List V) :
    ∑ z ∈ marks H e, score H E e l z =
      ∑ f ∈ copies H E, ((marks H e).filter fun u => f ∈ pool H E e l u).card := by
  classical
  have he : ∀ z, score H E e l z =
      ((copies H E).filter fun f => f ∈ pool H E e l z).card := by
    intro z
    have h : pool H E e l z ⊆ copies H E :=
      fun _ hm => mem_copies.mpr (mem_pool.mp hm).toEmbeds
    rw [score, filter_mem_eq_inter, inter_eq_right.mpr h]
  simp only [he, card_filter]
  rw [sum_comm]

theorem total_bound (hh : OMA.S_arxiv_2609_08012.IsUniform r H)
    (ht : Rooted r E e a) (hall : verts E = univ) :
    (a+1).factorial * curve (Fintype.card U).factorial a (marks H e).card ≤
      Nat.card {g : V ↪ U // ∀ e ∈ E, e.map g ∈ H} *
        (Fintype.card U - r + 1).factorial := by
  obtain ⟨l,hl,h⟩ := ht.scores H
  have hd := h _ (Subset.refl _)
  rw [sum_scores] at hd
  refine (Nat.mul_le_mul_left (a+1).factorial hd).trans ?_
  rw [mul_sum]
  calc
    _ ≤ ∑ _f ∈ copies H E, (Fintype.card U - r + 1).factorial :=
      sum_le_sum fun _ hf => state_multiplicity hh ht.root_mem hl hf
    _ = (copies H E).card * (Fintype.card U - r + 1).factorial := by
      rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (copies_le hall H)

end TreeCount

open TreeCount
open OMA.S_arxiv_2609_08012

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_08012.main := by
  intro n r t hr hn ht d hd host hH hh tree htight
  let _ : Inhabited (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hall, e, htree⟩ := rooted_of_tight ht htight
  have hsize := marks_card htree.root_card hH
  have hc := total_bound hH htree hall
  rw [Fintype.card_fin] at hsize
  rw [Fintype.card_fin, Nat.sub_add_cancel ht] at hc
  exact count_real hr hn ht hd hh hsize hc
