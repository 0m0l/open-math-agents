import OMAStatements.S_wpc_log_rank_conjecture
import Mathlib

/-!
# Log-rank from large almost-monochromatic rectangles

The Nisan–Wigderson route to the log-rank conjecture asks for a monochromatic rectangle
covering a `2^(-polylog r)` fraction of a rank-`r` Boolean matrix. This reduction relaxes
"monochromatic" to "almost monochromatic": the rectangle may contain a `1 / (4 (r + 2))`
fraction of wrong entries. This is the near-monochromatic form used by Gavinsky and Lovett
(En route to the log-rank conjecture, ICALP 2014).

* `H1` (open core) is the almost-monochromatic rectangle conjecture: every `f` has a rectangle
  `A × B` and a colour `c` with `4 (r + 2) · #{(x, y) ∈ A × B | f x y ≠ c} ≤ |A| |B|` and
  `|X| |Y| ≤ |A| |B| 2^(C log^k r + C)`. It is implied by the monochromatic rectangle
  conjecture, hence by the log-rank conjecture (a protocol of depth `d` has a leaf rectangle
  with at least a `2^(-d)` fraction of the entries), so it is equivalent to the target.
* `H2` (true, Nisan–Wigderson) is stated verbatim as in `R5.H2`: a monochromatic rectangle
  bound gives protocols with at most `2^(C' log^k' r + C')` leaves.

`main` is proved:

* `near_mono` cleans an almost-monochromatic rectangle. Let `g` mark the wrong entries; the
  real matrix of `g` has rank `s ≤ r + 1` (`rank_not_le` when `c = true`). If at most a
  `1 / (4 (s + 1))` fraction of `A × B` is wrong, then by Markov at least half of the rows of
  `A` have at most `|B| / (2 (s + 1))` wrong entries. A linearly independent set `T` of these
  rows spanning all of them has at most `s` elements, so the columns of `B` on which every
  row of `T` vanishes are at least half of `B`. Every good row is a combination of `T`, so it
  vanishes there too. This gives a monochromatic rectangle with a quarter of the entries.
* the resulting monochromatic rectangle bound (with `C + 2` in place of `C`) is fed to `H2`,
  and the protocol is balanced exactly as in `R5`: a tree with `2^B` leaves has an equivalent
  protocol of depth `8B + 4`.
-/

namespace OMA.R_wpc_log_rank_conjecture_R10

open OMA.S_wpc_log_rank_conjecture

/-- The almost-monochromatic rectangle conjecture: every Boolean matrix of rank `r` has a
rectangle containing a `2^(-(C log^k r + C))` fraction of its entries in which at most a
`1 / (4 (r + 2))` fraction of the entries differ from a fixed colour `c`. -/
def H1 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool), ∃ (A : Finset X) (B : Finset Y) (c : Bool),
      4 * ((commMatrix f).rank + 2) * ((A ×ˢ B).filter (fun p => f p.1 p.2 ≠ c)).card ≤
        A.card * B.card ∧
      (Fintype.card X : ℝ) * Fintype.card Y ≤
        (A.card : ℝ) * B.card * (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C)

/-- Nisan–Wigderson: a monochromatic rectangle bound gives protocols with at most
`2^(C' log^k' r + C')` leaves. The leaf count is the structural recursion with value `1` on
leaves and the sum of the children's counts on internal nodes. -/
def H2 : Prop :=
  ∀ (k : ℕ) (C : ℝ),
    (∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (f : X → Y → Bool), ∃ (A : Finset X) (B : Finset Y) (c : Bool),
        (∀ x ∈ A, ∀ y ∈ B, f x y = c) ∧
        (Fintype.card X : ℝ) * Fintype.card Y ≤
          (A.card : ℝ) * B.card * (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C)) →
    ∃ (k' : ℕ) (C' : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X]
      [DecidableEq Y] (f : X → Y → Bool), ∃ P : Protocol X Y,
        (∀ x y, P.eval x y = f x y) ∧
        ((Protocol.rec (motive := fun _ => ℕ) (fun _ => 1) (fun _ _ _ a b => a + b)
            (fun _ _ _ a b => a + b) P : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (C' * Real.logb 2 (commMatrix f).rank ^ k' + C')

lemma near_mono {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (g : X → Y → Bool) (s : ℕ) (hs : (commMatrix g).rank ≤ s) (A : Finset X) (B : Finset Y)
    (hbad : 4 * (s + 1) * ((A ×ˢ B).filter (fun p => g p.1 p.2 = true)).card ≤
      A.card * B.card) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (∀ x ∈ A', ∀ y ∈ B', g x y = false) ∧
      A.card * B.card ≤ 4 * (A'.card * B'.card) := by
  classical
  set N := commMatrix g with hN
  set bad : X → ℕ := fun x => (B.filter (fun y => g x y = true)).card with hbaddef
  have htot : ((A ×ˢ B).filter (fun p => g p.1 p.2 = true)).card = ∑ x ∈ A, bad x := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [hbaddef, Finset.card_filter]
  set A' := A.filter (fun x => 2 * (s + 1) * bad x ≤ B.card) with hA'
  -- Markov: the discarded rows are few
  have hA2 : A.card * B.card ≤ 2 * (A'.card * B.card) := by
    set A2 := A.filter (fun x => ¬ 2 * (s + 1) * bad x ≤ B.card) with hA2def
    have hsplit : A'.card + A2.card = A.card := Finset.card_filter_add_card_filter_not _
    have h1 : A2.card * B.card ≤ 2 * (s + 1) * ∑ x ∈ A, bad x := by
      calc A2.card * B.card = ∑ x ∈ A2, B.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ A2, 2 * (s + 1) * bad x := by
            refine Finset.sum_le_sum (fun x hx => ?_)
            rw [hA2def, Finset.mem_filter] at hx
            omega
        _ ≤ ∑ x ∈ A, 2 * (s + 1) * bad x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => Nat.zero_le _)
        _ = 2 * (s + 1) * ∑ x ∈ A, bad x := by rw [Finset.mul_sum]
    rw [htot] at hbad
    have e : A.card * B.card = A'.card * B.card + A2.card * B.card := by
      rw [← hsplit, add_mul]
    have : 2 * (A2.card * B.card) ≤ A.card * B.card := by
      calc 2 * (A2.card * B.card) ≤ 2 * (2 * (s + 1) * ∑ x ∈ A, bad x) :=
            Nat.mul_le_mul_left _ h1
        _ = 4 * (s + 1) * ∑ x ∈ A, bad x := by ring
        _ ≤ A.card * B.card := hbad
    omega
  -- a basis of the rows indexed by `A'`
  set rows : Set (Y → ℝ) := (fun x => N x) '' (A' : Set X) with hrows
  obtain ⟨T, hTsub, hTspan, hTli⟩ := exists_linearIndependent ℝ rows
  have hTfin : T.Finite := ((A'.finite_toSet.image _)).subset hTsub
  let _ : Fintype T := hTfin.fintype
  have hTcard : T.toFinset.card ≤ s := by
    rw [← finrank_span_set_eq_card hTli]
    refine le_trans ?_ hs
    rw [Matrix.rank_eq_finrank_span_row]
    refine Submodule.finrank_mono (Submodule.span_mono ?_)
    intro v hv
    obtain ⟨x, _, rfl⟩ := hTsub hv
    exact ⟨x, rfl⟩
  set B' := B.filter (fun y => ∀ v ∈ T.toFinset, v y = 0) with hB'
  have hB2 : B.card ≤ 2 * B'.card := by
    set B2 := B.filter (fun y => ¬ ∀ v ∈ T.toFinset, v y = 0) with hB2def
    have hsplit : B'.card + B2.card = B.card := Finset.card_filter_add_card_filter_not _
    have hsub : B2 ⊆ T.toFinset.biUnion (fun v => B.filter (fun y => v y ≠ 0)) := by
      intro y hy
      rw [hB2def, Finset.mem_filter] at hy
      simp only [not_forall] at hy
      obtain ⟨v, hv, hvy⟩ := hy.2
      exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hy.1, hvy⟩⟩
    have hrow : ∀ v ∈ T.toFinset, 2 * (s + 1) * (B.filter (fun y => v y ≠ 0)).card ≤ B.card := by
      intro v hv
      rw [Set.mem_toFinset] at hv
      obtain ⟨x, hx, rfl⟩ := hTsub hv
      have hx' : x ∈ A' := hx
      rw [hA', Finset.mem_filter] at hx'
      have : B.filter (fun y => N x y ≠ 0) = B.filter (fun y => g x y = true) := by
        refine Finset.filter_congr (fun y _ => ?_)
        rw [hN]
        rcases Bool.eq_false_or_eq_true (g x y) with h | h <;> simp [commMatrix, h]
      rw [this]
      exact hx'.2
    have h1 : 2 * (s + 1) * B2.card ≤ s * B.card := by
      calc 2 * (s + 1) * B2.card
          ≤ 2 * (s + 1) * ∑ v ∈ T.toFinset, (B.filter (fun y => v y ≠ 0)).card :=
            Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
        _ = ∑ v ∈ T.toFinset, 2 * (s + 1) * (B.filter (fun y => v y ≠ 0)).card := by
            rw [Finset.mul_sum]
        _ ≤ ∑ v ∈ T.toFinset, B.card := Finset.sum_le_sum hrow
        _ = T.toFinset.card * B.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ s * B.card := Nat.mul_le_mul_right _ hTcard
    have h2 : 2 * B2.card ≤ B.card := by
      have : (s + 1) * (2 * B2.card) ≤ (s + 1) * B.card := by nlinarith
      exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos s)
    omega
  refine ⟨A', Finset.filter_subset _ _, B', Finset.filter_subset _ _, ?_, ?_⟩
  · intro x hx y hy
    have hspan : N x ∈ Submodule.span ℝ T := by
      rw [hTspan]
      exact Submodule.subset_span ⟨x, hx, rfl⟩
    have hle : Submodule.span ℝ T ≤ LinearMap.ker (LinearMap.proj y : (Y → ℝ) →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      intro v hv
      rw [hB', Finset.mem_filter] at hy
      exact hy.2 v (Set.mem_toFinset.mpr hv)
    have h0 : N x y = 0 := hle hspan
    rw [hN] at h0
    rcases Bool.eq_false_or_eq_true (g x y) with h | h
    · simp [commMatrix, h] at h0
    · exact h
  · calc A.card * B.card ≤ 2 * (A'.card * B.card) := hA2
      _ ≤ 2 * (A'.card * (2 * B'.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hB2)
      _ = 4 * (A'.card * B'.card) := by ring

lemma rank_not_le {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    (commMatrix (fun x y => !f x y)).rank ≤ (commMatrix f).rank + 1 := by
  have e : commMatrix (fun x y => !f x y) =
      Matrix.vecMulVec (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ)) - commMatrix f := by
    ext x y
    simp only [commMatrix, Matrix.sub_apply, Matrix.vecMulVec_apply]
    rcases Bool.eq_false_or_eq_true (f x y) with h | h <;> simp [h]
  have hsub : ∀ A B : Matrix X Y ℝ, (A - B).rank ≤ A.rank + B.rank := by
    intro A B
    unfold Matrix.rank
    refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
    rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec]
    exact Submodule.sub_mem_sup ⟨v, rfl⟩ ⟨v, rfl⟩
  rw [e]
  have := hsub (Matrix.vecMulVec (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ))) (commMatrix f)
  have := Matrix.rank_vecMulVec_le (fun _ : X => (1 : ℝ)) (fun _ : Y => (1 : ℝ))
  omega

section Balance

variable {X Y : Type} (lv : Protocol X Y → ℕ)
  (hl : ∀ b, lv (.leaf b) = 1)
  (ha : ∀ g p q, lv (.alice g p q) = lv p + lv q)
  (hb : ∀ g p q, lv (.bob g p q) = lv p + lv q)

include hl ha hb in
lemma depth_lt_leaves (P : Protocol X Y) : P.depth + 1 ≤ lv P := by
  induction P with
  | leaf b => simp [Protocol.depth, hl]
  | alice g p q ihp ihq =>
    rw [ha]; simp only [Protocol.depth]; omega
  | bob g p q ihp ihq =>
    rw [hb]; simp only [Protocol.depth]; omega

include hl ha hb in
/-- A subtree `V` with between `t / 2` and `t` leaves, the rectangle `a × b` of inputs reaching
it, and the rest `R` of the tree with `V` replaced by a leaf. -/
lemma split (P : Protocol X Y) (t : ℕ) (ht : 1 ≤ t) (hP : t < lv P) :
    ∃ (V R : Protocol X Y) (a : X → Bool) (b : Y → Bool),
      t < 2 * lv V ∧ lv V ≤ t ∧ lv R + lv V ≤ lv P + 1 ∧
      (∀ x y, a x = true → b y = true → P.eval x y = V.eval x y) ∧
      (∀ x y, ¬ (a x = true ∧ b y = true) → P.eval x y = R.eval x y) := by
  induction P with
  | leaf c => rw [hl] at hP; omega
  | alice g p q ihp ihq =>
    rw [ha] at hP
    by_cases hpq : lv p ≤ lv q
    · by_cases hq : lv q ≤ t
      · refine ⟨q, .alice g p (.leaf false), g, fun _ => true, by omega, hq, ?_, ?_, ?_⟩
        · rw [ha, ha, hl]; omega
        · intro x y hx _
          simp [Protocol.eval, hx]
        · intro x y h
          have hx : g x = false := by simpa using h
          simp [Protocol.eval, hx]
      · obtain ⟨V, R, a, b, h1, h2, h3, h4, h5⟩ := ihq (by omega)
        refine ⟨V, .alice g p R, fun x => g x && a x, b, h1, h2, ?_, ?_, ?_⟩
        · rw [ha, ha]; omega
        · intro x y hx hy
          simp only [Bool.and_eq_true] at hx
          simp only [Protocol.eval, hx.1, if_true]
          exact h4 x y hx.2 hy
        · intro x y h
          cases hgx : g x
          · simp [Protocol.eval, hgx]
          · have : ¬ (a x = true ∧ b y = true) := by
              intro hab; exact h ⟨by simp [hgx, hab.1], hab.2⟩
            simp only [Protocol.eval, hgx, if_true]
            exact h5 x y this
    · by_cases hp : lv p ≤ t
      · refine ⟨p, .alice g (.leaf false) q, fun x => !g x, fun _ => true, by omega, hp, ?_, ?_, ?_⟩
        · rw [ha, ha, hl]; omega
        · intro x y hx _
          have : g x = false := by simpa using hx
          simp [Protocol.eval, this]
        · intro x y h
          have hx : g x = true := by simpa using h
          simp [Protocol.eval, hx]
      · obtain ⟨V, R, a, b, h1, h2, h3, h4, h5⟩ := ihp (by omega)
        refine ⟨V, .alice g R q, fun x => !g x && a x, b, h1, h2, ?_, ?_, ?_⟩
        · rw [ha, ha]; omega
        · intro x y hx hy
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
          simp only [Protocol.eval, hx.1]
          exact h4 x y hx.2 hy
        · intro x y h
          cases hgx : g x
          · have : ¬ (a x = true ∧ b y = true) := by
              intro hab; exact h ⟨by simp [hgx, hab.1], hab.2⟩
            simp only [Protocol.eval, hgx]
            exact h5 x y this
          · simp [Protocol.eval, hgx]
  | bob g p q ihp ihq =>
    rw [hb] at hP
    by_cases hpq : lv p ≤ lv q
    · by_cases hq : lv q ≤ t
      · refine ⟨q, .bob g p (.leaf false), fun _ => true, g, by omega, hq, ?_, ?_, ?_⟩
        · rw [hb, hb, hl]; omega
        · intro x y _ hy
          simp [Protocol.eval, hy]
        · intro x y h
          have hy : g y = false := by simpa using h
          simp [Protocol.eval, hy]
      · obtain ⟨V, R, a, b, h1, h2, h3, h4, h5⟩ := ihq (by omega)
        refine ⟨V, .bob g p R, a, fun y => g y && b y, h1, h2, ?_, ?_, ?_⟩
        · rw [hb, hb]; omega
        · intro x y hx hy
          simp only [Bool.and_eq_true] at hy
          simp only [Protocol.eval, hy.1, if_true]
          exact h4 x y hx hy.2
        · intro x y h
          cases hgy : g y
          · simp [Protocol.eval, hgy]
          · have : ¬ (a x = true ∧ b y = true) := by
              intro hab; exact h ⟨hab.1, by simp [hgy, hab.2]⟩
            simp only [Protocol.eval, hgy, if_true]
            exact h5 x y this
    · by_cases hp : lv p ≤ t
      · refine ⟨p, .bob g (.leaf false) q, fun _ => true, fun y => !g y, by omega, hp, ?_, ?_, ?_⟩
        · rw [hb, hb, hl]; omega
        · intro x y _ hy
          have : g y = false := by simpa using hy
          simp [Protocol.eval, this]
        · intro x y h
          have hy : g y = true := by simpa using h
          simp [Protocol.eval, hy]
      · obtain ⟨V, R, a, b, h1, h2, h3, h4, h5⟩ := ihp (by omega)
        refine ⟨V, .bob g R q, a, fun y => !g y && b y, h1, h2, ?_, ?_, ?_⟩
        · rw [hb, hb]; omega
        · intro x y hx hy
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
          simp only [Protocol.eval, hy.1]
          exact h4 x y hx hy.2
        · intro x y h
          cases hgy : g y
          · have : ¬ (a x = true ∧ b y = true) := by
              intro hab; exact h ⟨hab.1, by simp [hgy, hab.2]⟩
            simp only [Protocol.eval, hgy]
            exact h5 x y this
          · simp [Protocol.eval, hgy]

include hl ha hb in
/-- Balancing: `n` rounds of splitting handle up to `5 (6/5)^n` leaves. -/
lemma balance (n : ℕ) : ∀ P : Protocol X Y, lv P * 5 ^ n ≤ 6 ^ n * 5 →
    ∃ Q : Protocol X Y, Q.depth ≤ 2 * n + 4 ∧ ∀ x y, Q.eval x y = P.eval x y := by
  induction n with
  | zero =>
    intro P hP
    have := depth_lt_leaves lv hl ha hb P
    exact ⟨P, by simp at hP; omega, fun _ _ => rfl⟩
  | succ n ih =>
    intro P hP
    by_cases h5 : lv P ≤ 5
    · have := depth_lt_leaves lv hl ha hb P
      exact ⟨P, by omega, fun _ _ => rfl⟩
    · set L := lv P with hL
      have ht1 : 1 ≤ 2 * L / 3 := by omega
      have ht2 : 2 * L / 3 < L := by omega
      obtain ⟨V, R, a, b, h1, h2, h3, h4, h5'⟩ := split lv hl ha hb P (2 * L / 3) ht1 ht2
      have hV : 6 * lv V ≤ 5 * L := by omega
      have hR : 6 * lv R ≤ 5 * L := by omega
      have hP' : L * (5 * 5 ^ n) ≤ 6 * 6 ^ n * 5 := by
        rw [pow_succ, pow_succ] at hP; nlinarith
      have key : ∀ m, 6 * m ≤ 5 * L → m * 5 ^ n ≤ 6 ^ n * 5 := by
        intro m hm
        have h6 : 6 * (m * 5 ^ n) ≤ 6 * (6 ^ n * 5) := by
          calc 6 * (m * 5 ^ n) = (6 * m) * 5 ^ n := by ring
            _ ≤ (5 * L) * 5 ^ n := Nat.mul_le_mul_right _ hm
            _ = L * (5 * 5 ^ n) := by ring
            _ ≤ 6 * 6 ^ n * 5 := hP'
            _ = 6 * (6 ^ n * 5) := by ring
        omega
      obtain ⟨QV, hQV, eV⟩ := ih V (key _ hV)
      obtain ⟨QR, hQR, eR⟩ := ih R (key _ hR)
      refine ⟨.alice a QR (.bob b QR QV), ?_, ?_⟩
      · simp only [Protocol.depth]; omega
      · intro x y
        cases hax : a x <;> cases hby : b y <;>
          simp only [Protocol.eval, hax, hby, eV, eR, Bool.false_eq_true, if_false, if_true]
        · exact (h5' x y (by simp [hax])).symm
        · exact (h5' x y (by simp [hax])).symm
        · exact (h5' x y (by simp [hby])).symm
        · exact (h4 x y hax hby).symm

include hl ha hb in
lemma balance_pow (B : ℕ) (P : Protocol X Y) (hP : lv P ≤ 2 ^ B) :
    ∃ Q : Protocol X Y, Q.depth ≤ 8 * B + 4 ∧ ∀ x y, Q.eval x y = P.eval x y := by
  have h : lv P * 5 ^ (4 * B) ≤ 6 ^ (4 * B) * 5 := by
    calc lv P * 5 ^ (4 * B) ≤ 2 ^ B * 5 ^ (4 * B) := Nat.mul_le_mul_right _ hP
      _ = 1250 ^ B := by rw [pow_mul, ← mul_pow]; norm_num
      _ ≤ 1296 ^ B := Nat.pow_le_pow_left (by norm_num) B
      _ = 6 ^ (4 * B) := by rw [pow_mul]; norm_num
      _ ≤ 6 ^ (4 * B) * 5 := Nat.le_mul_of_pos_right _ (by norm_num)
  obtain ⟨Q, hQ, e⟩ := balance lv hl ha hb (4 * B) P h
  exact ⟨Q, by omega, e⟩

end Balance

lemma logb_rank_nonneg (r : ℕ) : 0 ≤ Real.logb 2 (r : ℝ) := by
  rcases Nat.eq_zero_or_pos r with h | h
  · simp [h]
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

lemma mono_of_near (k : ℕ) (C : ℝ) (h0 : ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (f : X → Y → Bool), ∃ (A : Finset X) (B : Finset Y) (c : Bool),
      4 * ((commMatrix f).rank + 2) * ((A ×ˢ B).filter (fun p => f p.1 p.2 ≠ c)).card ≤
        A.card * B.card ∧
      (Fintype.card X : ℝ) * Fintype.card Y ≤
        (A.card : ℝ) * B.card * (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C))
    (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) :
    ∃ (A : Finset X) (B : Finset Y) (c : Bool),
      (∀ x ∈ A, ∀ y ∈ B, f x y = c) ∧
      (Fintype.card X : ℝ) * Fintype.card Y ≤
        (A.card : ℝ) * B.card *
          (2 : ℝ) ^ ((C + 2) * Real.logb 2 (commMatrix f).rank ^ k + (C + 2)) := by
  obtain ⟨A, B, c, hbad, hsize⟩ := h0 X Y f
  set g : X → Y → Bool := fun x y => xor (f x y) c with hg
  have hgr : (commMatrix g).rank ≤ (commMatrix f).rank + 1 := by
    cases c
    · have : g = f := by funext x y; simp [hg]
      rw [this]; omega
    · have : g = fun x y => !f x y := by funext x y; simp [hg]
      rw [this]; exact rank_not_le f
  have hfil : (A ×ˢ B).filter (fun p => g p.1 p.2 = true) =
      (A ×ˢ B).filter (fun p => f p.1 p.2 ≠ c) := by
    refine Finset.filter_congr (fun p _ => ?_)
    cases c <;> simp [hg]
  obtain ⟨A', _, B', _, hmono, hcard⟩ :=
    near_mono g ((commMatrix f).rank + 1) hgr A B (by rw [hfil]; linarith [hbad])
  refine ⟨A', B', c, fun x hx y hy => ?_, ?_⟩
  · have := hmono x hx y hy
    cases c <;> simpa [hg] using this
  · set L := Real.logb 2 ((commMatrix f).rank : ℝ) ^ k with hLdef
    have hL : 0 ≤ L := pow_nonneg (logb_rank_nonneg _) _
    have e : (2 : ℝ) ^ ((C + 2) * L + (C + 2)) = 2 ^ (C * L + C) * 2 ^ (2 * L + 2) := by
      rw [← Real.rpow_add (by norm_num)]; ring_nf
    have h4 : (4 : ℝ) ≤ 2 ^ (2 * L + 2) := by
      calc (4 : ℝ) = 2 ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
        _ ≤ 2 ^ (2 * L + 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hc : (A.card : ℝ) * B.card ≤ 4 * ((A'.card : ℝ) * B'.card) := by exact_mod_cast hcard
    have hE : (0 : ℝ) ≤ 2 ^ (C * L + C) := by positivity
    have hAB : (0 : ℝ) ≤ (A'.card : ℝ) * B'.card := by positivity
    rw [e]
    calc (Fintype.card X : ℝ) * Fintype.card Y ≤ (A.card : ℝ) * B.card * 2 ^ (C * L + C) := hsize
      _ ≤ 4 * ((A'.card : ℝ) * B'.card) * 2 ^ (C * L + C) := mul_le_mul_of_nonneg_right hc hE
      _ = (A'.card : ℝ) * B'.card * 2 ^ (C * L + C) * 4 := by ring
      _ ≤ (A'.card : ℝ) * B'.card * 2 ^ (C * L + C) * 2 ^ (2 * L + 2) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg hAB hE)
      _ = (A'.card : ℝ) * B'.card * (2 ^ (C * L + C) * 2 ^ (2 * L + 2)) := by ring

theorem main : H1 → H2 → type_of% @OMA.S_wpc_log_rank_conjecture.main := by
  rintro ⟨k, C0, h0⟩ h2
  have h1 : ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (f : X → Y → Bool), ∃ (A : Finset X) (B : Finset Y) (c : Bool),
        (∀ x ∈ A, ∀ y ∈ B, f x y = c) ∧
        (Fintype.card X : ℝ) * Fintype.card Y ≤
          (A.card : ℝ) * B.card *
            (2 : ℝ) ^ ((C0 + 2) * Real.logb 2 (commMatrix f).rank ^ k + (C0 + 2)) :=
    mono_of_near k C0 h0
  set C := C0 + 2 with hCdef
  obtain ⟨k', C', hP⟩ := h2 k C h1
  refine ⟨k', 8 * |C'| + 12, ?_⟩
  intro X Y _ _ _ _ f
  obtain ⟨P, hPf, hPl⟩ := hP X Y f
  set lv : Protocol X Y → ℕ := fun P => Protocol.rec (motive := fun _ => ℕ) (fun _ => 1)
    (fun _ _ _ a b => a + b) (fun _ _ _ a b => a + b) P with hlv
  set L := Real.logb 2 ((commMatrix f).rank : ℝ) ^ k' with hLdef
  have hL : 0 ≤ L := pow_nonneg (logb_rank_nonneg _) _
  set z := C' * L + C' with hz
  set B := ⌈z⌉₊ with hB
  have hleaf : lv P ≤ 2 ^ B := by
    have h2B : (2 : ℝ) ^ z ≤ (2 : ℝ) ^ (B : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil z)
    rw [Real.rpow_natCast] at h2B
    have : (lv P : ℝ) ≤ (2 : ℝ) ^ B := le_trans hPl h2B
    exact_mod_cast this
  obtain ⟨Q, hQd, hQe⟩ := balance_pow lv (fun _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    B P hleaf
  have hcc : commComplexity f ≤ 8 * B + 4 := by
    have : commComplexity f ≤ Q.depth :=
      Nat.sInf_le ⟨Q, rfl, fun x y => (hQe x y).trans (hPf x y)⟩
    omega
  have hBz : (B : ℝ) ≤ |C'| * L + |C'| + 1 := by
    have hzle : z ≤ |C'| * L + |C'| := by
      have : C' * L ≤ |C'| * L := mul_le_mul_of_nonneg_right (le_abs_self _) hL
      have := le_abs_self C'
      linarith
    rcases le_or_gt z 0 with hz0 | hz0
    · have : B = 0 := Nat.ceil_eq_zero.mpr hz0
      rw [this]; simp only [Nat.cast_zero]
      have := abs_nonneg C'
      have : 0 ≤ |C'| * L := mul_nonneg (abs_nonneg _) hL
      linarith
    · have := Nat.ceil_lt_add_one hz0.le
      linarith
  have hcc' : (commComplexity f : ℝ) ≤ 8 * (B : ℝ) + 4 := by exact_mod_cast hcc
  have hexp : (8 * |C'| + 12) * L = 8 * (|C'| * L) + 12 * L := by ring
  rw [hexp]
  linarith

end OMA.R_wpc_log_rank_conjecture_R10
