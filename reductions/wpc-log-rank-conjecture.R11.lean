import OMAStatements.S_wpc_log_rank_conjecture
import Mathlib

/-!
# Log-rank from randomized log-rank

A public-coin randomized protocol is modelled as a nonempty list of deterministic protocols,
the coin choosing one of them uniformly; it computes `f` with error `1/3` if for every input
at most a third of the list is wrong there. This reduction shows that the log-rank conjecture
follows from its randomized version, the direction of the equivalence proved by Gavinsky and
Lovett (En route to the log-rank conjecture, ICALP 2014).

* `H1` (open core) is randomized log-rank: every `f` has an error-`1/3` public-coin protocol
  of depth at most `C log^k r + C`, where `r` is the real rank. It is implied by the target
  (take the one-element list), so it is equivalent to the target.
* `H2` (true, standard amplification) is majority amplification for protocol lists: from
  error `1/3` and depth `d` one gets error `2^(-t)` and depth `100 (t + 1) d` (run
  `100 (t + 1)` independent copies one after the other and output the majority; Hoeffding).
* `H3` (true, Nisan–Wigderson) is stated verbatim as in `R5.H2`: a monochromatic rectangle
  bound gives protocols with at most `2^(C' log^k' r + C')` leaves.

`main` is proved:

* `leaf_rect`: for a deterministic protocol `P` of depth `D` and any thresholds, either some
  rectangle on which `P` is constant has at least a `2^(-(D+2))` fraction of the entries and
  at most a `1/K` fraction of entries where `f` differs from the constant, or
  `2^(D+2) |X| |Y| ≤ 2^D |X| |Y| + 2^(D+2) K · #{P ≠ f}` (induction on `P`).
* `exists_good`: double counting picks a protocol in the amplified list with error at most
  `2^(-t)` over all inputs; with `2^t ≥ 16 (r + 2)` and `K = 4 (r + 2)`, `leaf_rect` yields
  an almost-monochromatic rectangle with a `2^(-(D+2))` fraction of the entries.
* `near_mono` (as in `R10`) cleans it to a monochromatic rectangle with a quarter of its
  entries, using that the wrong-entry matrix `f xor c` has rank at most `r + 1`.
* `t = ⌈log₂ r⌉ + 6`, so `D + 4 ≤ 2000 (|C| + 1) (log^(k+1) r + 1)`; the monochromatic
  rectangle bound is fed to `H3` and the protocol is balanced as in `R5` (a tree with `2^B`
  leaves has an equivalent protocol of depth `8B + 4`).
-/

namespace OMA.R_wpc_log_rank_conjecture_R11

open OMA.S_wpc_log_rank_conjecture

/-- Randomized log-rank: every Boolean matrix of rank `r` has a public-coin protocol (a
nonempty list of deterministic protocols, chosen uniformly) of depth at most
`C log^k r + C` that errs on each input for at most a third of the list. -/
def H1 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool), ∃ L : List (Protocol X Y), L ≠ [] ∧
      (∀ P ∈ L, (P.depth : ℝ) ≤ C * Real.logb 2 (commMatrix f).rank ^ k + C) ∧
      ∀ x y, 3 * L.countP (fun P => P.eval x y != f x y) ≤ L.length

/-- Majority amplification: a public-coin protocol of depth `d` with error `1/3` gives one of
depth `100 (t + 1) d` with error `2^(-t)`. -/
def H2 : Prop :=
  ∀ (X Y : Type) (f : X → Y → Bool) (L : List (Protocol X Y)) (d t : ℕ), L ≠ [] →
    (∀ P ∈ L, P.depth ≤ d) →
    (∀ x y, 3 * L.countP (fun P => P.eval x y != f x y) ≤ L.length) →
    ∃ L' : List (Protocol X Y), L' ≠ [] ∧ (∀ P ∈ L', P.depth ≤ 100 * (t + 1) * d) ∧
      ∀ x y, 2 ^ t * L'.countP (fun P => P.eval x y != f x y) ≤ L'.length

/-- Nisan–Wigderson: a monochromatic rectangle bound gives protocols with at most
`2^(C' log^k' r + C')` leaves. The leaf count is the structural recursion with value `1` on
leaves and the sum of the children's counts on internal nodes. -/
def H3 : Prop :=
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
    (hbad : 4 * (s + 1) * ∑ x ∈ A, (B.filter (fun y => g x y = true)).card ≤
      A.card * B.card) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, (∀ x ∈ A', ∀ y ∈ B', g x y = false) ∧
      A.card * B.card ≤ 4 * (A'.card * B'.card) := by
  classical
  set N := commMatrix g with hN
  set bad : X → ℕ := fun x => (B.filter (fun y => g x y = true)).card with hbaddef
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

lemma dc {α β : Type} (L : List α) (w : α → β → Bool) (s : Finset β) :
    (L.map (fun a => (s.filter (fun b => w a b = true)).card)).sum =
      ∑ b ∈ s, L.countP (fun a => w a b) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, Finset.sum_add_distrib]
    rw [ih, Finset.card_filter]
    omega

lemma sum_gt {α : Type} (L : List α) (u : ℕ) (v : α → ℕ) (hne : L ≠ [])
    (h : ∀ a ∈ L, u < v a) : L.length * u < (L.map v).sum := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a L ih =>
    have ha := h a (by simp)
    by_cases hL : L = []
    · subst hL; simpa using ha
    · have := ih hL (fun b hb => h b (List.mem_cons_of_mem _ hb))
      simp only [List.length_cons, List.map_cons, List.sum_cons, add_mul, one_mul]
      omega

lemma exists_good {α β : Type} (L : List α) (w : α → β → Bool) (s : Finset β) (K : ℕ)
    (hne : L ≠ []) (h : ∀ b ∈ s, K * L.countP (fun a => w a b) ≤ L.length) :
    ∃ a ∈ L, K * (s.filter (fun b => w a b = true)).card ≤ s.card := by
  by_contra hc
  push Not at hc
  have h1 := sum_gt L s.card (fun a => K * (s.filter (fun b => w a b = true)).card) hne hc
  have h2 : (L.map (fun a => K * (s.filter (fun b => w a b = true)).card)).sum =
      K * ∑ b ∈ s, L.countP (fun a => w a b) := by
    rw [← dc, List.sum_map_mul_left]
  have h3 : K * ∑ b ∈ s, L.countP (fun a => w a b) ≤ s.card * L.length := by
    rw [Finset.mul_sum]
    calc ∑ b ∈ s, K * L.countP (fun a => w a b) ≤ ∑ _b ∈ s, L.length := Finset.sum_le_sum h
      _ = s.card * L.length := by rw [Finset.sum_const, smul_eq_mul]
  rw [h2] at h1
  have : L.length * s.card = s.card * L.length := Nat.mul_comm _ _
  omega

/-- Leaf rectangles of a protocol: if no rectangle on which `P` is constant is both large
(`S ≤ M |A'| |B'|`) and almost correct for `f` (at most a `1/K` fraction of wrong entries),
then the inputs are covered by small leaves and wrong entries. -/
lemma leaf_rect {X Y : Type} (f : X → Y → Bool) (K M S : ℕ) (P : Protocol X Y) :
    ∀ (A : Finset X) (B : Finset Y),
    (∀ A' ⊆ A, ∀ B' ⊆ B, ∀ c : Bool, (∀ x ∈ A', ∀ y ∈ B', P.eval x y = c) →
      S ≤ M * (A'.card * B'.card) →
      A'.card * B'.card < K * ∑ x ∈ A', (B'.filter (fun y => f x y ≠ c)).card) →
    M * (A.card * B.card) ≤
      2 ^ P.depth * S + M * K * ∑ x ∈ A, (B.filter (fun y => P.eval x y ≠ f x y)).card := by
  induction P with
  | leaf c =>
    intro A B hno
    have e : ∑ x ∈ A, (B.filter (fun y => (Protocol.leaf c : Protocol X Y).eval x y ≠ f x y)).card
        = ∑ x ∈ A, (B.filter (fun y => f x y ≠ c)).card := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      congr 1
      refine Finset.filter_congr (fun y _ => ?_)
      simp only [Protocol.eval]
      exact ne_comm
    rw [e]
    simp only [Protocol.depth, pow_zero, one_mul]
    by_cases hS : S ≤ M * (A.card * B.card)
    · have h1 := hno A (subset_refl _) B (subset_refl _) c (fun _ _ _ _ => rfl) hS
      have h2 : M * (A.card * B.card) ≤ M * K * ∑ x ∈ A, (B.filter (fun y => f x y ≠ c)).card :=
        calc M * (A.card * B.card) ≤ M * (K * ∑ x ∈ A, (B.filter (fun y => f x y ≠ c)).card) :=
              Nat.mul_le_mul_left M h1.le
          _ = M * K * ∑ x ∈ A, (B.filter (fun y => f x y ≠ c)).card := (Nat.mul_assoc _ _ _).symm
      omega
    · omega
  | alice g p q ihp ihq =>
    intro A B hno
    set A1 := A.filter (fun x => g x = true) with hA1
    set A0 := A.filter (fun x => ¬ g x = true) with hA0
    have hp := ihp A0 B (fun A' hA' B' hB' c hc hS => hno A' (hA'.trans (Finset.filter_subset _ _))
      B' hB' c (fun x hx y hy => by
        have hx0 := hA' hx
        rw [hA0, Finset.mem_filter] at hx0
        have : g x = false := by simpa using hx0.2
        simp only [Protocol.eval, this, Bool.false_eq_true, if_false]
        exact hc x hx y hy) hS)
    have hq := ihq A1 B (fun A' hA' B' hB' c hc hS => hno A' (hA'.trans (Finset.filter_subset _ _))
      B' hB' c (fun x hx y hy => by
        have hx0 := hA' hx
        rw [hA1, Finset.mem_filter] at hx0
        simp only [Protocol.eval, hx0.2, if_true]
        exact hc x hx y hy) hS)
    have hA : A.card = A1.card + A0.card := (Finset.card_filter_add_card_filter_not _).symm
    have hW : ∑ x ∈ A, (B.filter (fun y => (Protocol.alice g p q).eval x y ≠ f x y)).card =
        ∑ x ∈ A1, (B.filter (fun y => q.eval x y ≠ f x y)).card +
          ∑ x ∈ A0, (B.filter (fun y => p.eval x y ≠ f x y)).card := by
      rw [← Finset.sum_filter_add_sum_filter_not A (fun x => g x = true)]
      congr 1
      · refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [Finset.mem_filter] at hx
        simp only [Protocol.eval, hx.2, if_true]
      · refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [Finset.mem_filter] at hx
        have : g x = false := by simpa using hx.2
        simp only [Protocol.eval, this, Bool.false_eq_true, if_false]
    have hpow : 2 ^ p.depth + 2 ^ q.depth ≤ 2 ^ (Protocol.alice g p q).depth := by
      simp only [Protocol.depth, pow_succ]
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_left p.depth q.depth)
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_right p.depth q.depth)
      omega
    rw [hW]
    calc M * (A.card * B.card) = M * (A1.card * B.card) + M * (A0.card * B.card) := by
          rw [hA]; ring
      _ ≤ (2 ^ q.depth * S + M * K * ∑ x ∈ A1, (B.filter (fun y => q.eval x y ≠ f x y)).card) +
          (2 ^ p.depth * S + M * K * ∑ x ∈ A0, (B.filter (fun y => p.eval x y ≠ f x y)).card) :=
          add_le_add hq hp
      _ = (2 ^ p.depth + 2 ^ q.depth) * S +
          M * K * (∑ x ∈ A1, (B.filter (fun y => q.eval x y ≠ f x y)).card +
            ∑ x ∈ A0, (B.filter (fun y => p.eval x y ≠ f x y)).card) := by ring
      _ ≤ 2 ^ (Protocol.alice g p q).depth * S +
          M * K * (∑ x ∈ A1, (B.filter (fun y => q.eval x y ≠ f x y)).card +
            ∑ x ∈ A0, (B.filter (fun y => p.eval x y ≠ f x y)).card) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right S hpow) _
  | bob g p q ihp ihq =>
    intro A B hno
    set B1 := B.filter (fun y => g y = true) with hB1
    set B0 := B.filter (fun y => ¬ g y = true) with hB0
    have hp := ihp A B0 (fun A' hA' B' hB' c hc hS => hno A' hA' B'
      (hB'.trans (Finset.filter_subset _ _)) c (fun x hx y hy => by
        have hy0 := hB' hy
        rw [hB0, Finset.mem_filter] at hy0
        have : g y = false := by simpa using hy0.2
        simp only [Protocol.eval, this, Bool.false_eq_true, if_false]
        exact hc x hx y hy) hS)
    have hq := ihq A B1 (fun A' hA' B' hB' c hc hS => hno A' hA' B'
      (hB'.trans (Finset.filter_subset _ _)) c (fun x hx y hy => by
        have hy0 := hB' hy
        rw [hB1, Finset.mem_filter] at hy0
        simp only [Protocol.eval, hy0.2, if_true]
        exact hc x hx y hy) hS)
    have hB : B.card = B1.card + B0.card := (Finset.card_filter_add_card_filter_not _).symm
    have hW : ∑ x ∈ A, (B.filter (fun y => (Protocol.bob g p q).eval x y ≠ f x y)).card =
        ∑ x ∈ A, (B1.filter (fun y => q.eval x y ≠ f x y)).card +
          ∑ x ∈ A, (B0.filter (fun y => p.eval x y ≠ f x y)).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [Finset.card_filter]
      rw [← Finset.sum_filter_add_sum_filter_not B (fun y => g y = true)]
      congr 1
      · refine Finset.sum_congr rfl (fun y hy => ?_)
        rw [Finset.mem_filter] at hy
        simp only [Protocol.eval, hy.2, if_true]
      · refine Finset.sum_congr rfl (fun y hy => ?_)
        rw [Finset.mem_filter] at hy
        have : g y = false := by simpa using hy.2
        simp only [Protocol.eval, this, Bool.false_eq_true, if_false]
    have hpow : 2 ^ p.depth + 2 ^ q.depth ≤ 2 ^ (Protocol.bob g p q).depth := by
      simp only [Protocol.depth, pow_succ]
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_left p.depth q.depth)
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_right p.depth q.depth)
      omega
    rw [hW]
    calc M * (A.card * B.card) = M * (A.card * B1.card) + M * (A.card * B0.card) := by
          rw [hB]; ring
      _ ≤ (2 ^ q.depth * S + M * K * ∑ x ∈ A, (B1.filter (fun y => q.eval x y ≠ f x y)).card) +
          (2 ^ p.depth * S + M * K * ∑ x ∈ A, (B0.filter (fun y => p.eval x y ≠ f x y)).card) :=
          add_le_add hq hp
      _ = (2 ^ p.depth + 2 ^ q.depth) * S +
          M * K * (∑ x ∈ A, (B1.filter (fun y => q.eval x y ≠ f x y)).card +
            ∑ x ∈ A, (B0.filter (fun y => p.eval x y ≠ f x y)).card) := by ring
      _ ≤ 2 ^ (Protocol.bob g p q).depth * S +
          M * K * (∑ x ∈ A, (B1.filter (fun y => q.eval x y ≠ f x y)).card +
            ∑ x ∈ A, (B0.filter (fun y => p.eval x y ≠ f x y)).card) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right S hpow) _

lemma pow_le_pow_add_one (l : ℝ) (hl : 0 ≤ l) (j m : ℕ) (hjm : j ≤ m) : l ^ j ≤ l ^ m + 1 := by
  rcases le_or_gt l 1 with h | h
  · have := pow_le_one₀ hl h (n := j)
    have := pow_nonneg hl m
    linarith
  · have := pow_le_pow_right₀ h.le hjm
    linarith

lemma rank_le_pow_ceil (r : ℕ) : r ≤ 2 ^ ⌈Real.logb 2 (r : ℝ)⌉₊ := by
  rcases Nat.eq_zero_or_pos r with h | h
  · simp [h]
  · have hr : (0 : ℝ) < r := by exact_mod_cast h
    have : (r : ℝ) ≤ (2 : ℝ) ^ ⌈Real.logb 2 (r : ℝ)⌉₊ := by
      calc (r : ℝ) = (2 : ℝ) ^ Real.logb 2 (r : ℝ) := (Real.rpow_logb (by norm_num)
            (by norm_num) hr).symm
        _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 (r : ℝ)⌉₊ : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (2 : ℝ) ^ ⌈Real.logb 2 (r : ℝ)⌉₊ := Real.rpow_natCast _ _
    exact_mod_cast this

lemma mono_of_rand (k : ℕ) (C : ℝ) (h2 : H2) {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) (L : List (Protocol X Y)) (hne : L ≠ [])
    (hdep : ∀ P ∈ L, (P.depth : ℝ) ≤ C * Real.logb 2 (commMatrix f).rank ^ k + C)
    (herr : ∀ x y, 3 * L.countP (fun P => P.eval x y != f x y) ≤ L.length) :
    ∃ (A : Finset X) (B : Finset Y) (c : Bool),
      (∀ x ∈ A, ∀ y ∈ B, f x y = c) ∧
      (Fintype.card X : ℝ) * Fintype.card Y ≤
        (A.card : ℝ) * B.card * (2 : ℝ) ^ ((2000 * (|C| + 1)) *
          Real.logb 2 (commMatrix f).rank ^ (k + 1) + 2000 * (|C| + 1)) := by
  set r := (commMatrix f).rank with hr
  set l := Real.logb 2 (r : ℝ) with hl
  have hl0 : 0 ≤ l := logb_rank_nonneg r
  set z := C * l ^ k + C with hz
  set d := ⌈z⌉₊ with hd
  have hdepN : ∀ P ∈ L, P.depth ≤ d := by
    intro P hP
    have h1 := hdep P hP
    have h2' : z ≤ (d : ℝ) := Nat.le_ceil z
    have : (P.depth : ℝ) ≤ (d : ℝ) := le_trans h1 h2'
    exact_mod_cast this
  set c0 := ⌈l⌉₊ with hc0
  set t := c0 + 6 with ht
  obtain ⟨L', hne', hdep', herr'⟩ := h2 X Y f L d t hne hdepN herr
  set D := 100 * (t + 1) * d with hD
  obtain ⟨P, hPL, hP⟩ := exists_good L' (fun P p => P.eval p.1 p.2 != f p.1 p.2)
    (Finset.univ : Finset (X × Y)) (2 ^ t) hne' (fun b _ => herr' b.1 b.2)
  set S := Fintype.card X * Fintype.card Y with hS
  have hcardS : (Finset.univ : Finset (X × Y)).card = S := by
    rw [Finset.card_univ, Fintype.card_prod]
  set W := ∑ x ∈ (Finset.univ : Finset X),
    ((Finset.univ : Finset Y).filter (fun y => P.eval x y ≠ f x y)).card with hW
  have hWe : ((Finset.univ : Finset (X × Y)).filter
      (fun p => (P.eval p.1 p.2 != f p.1 p.2) = true)).card = W := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product, hW]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp [bne_iff_ne]
  rw [hWe, hcardS] at hP
  have hr2 : 16 * (r + 2) ≤ 2 ^ t := by
    have h1 := rank_le_pow_ceil r
    have h2' : 1 ≤ 2 ^ c0 := Nat.one_le_two_pow
    rw [ht, pow_add]
    have : r ≤ 2 ^ c0 := h1
    norm_num
    omega
  set K := 4 * (r + 2) with hK
  set M := 2 ^ (D + 2) with hM
  have hPd : P.depth ≤ D := hdep' P hPL
  have hgood : ∃ (A : Finset X) (B : Finset Y) (c : Bool), S ≤ M * (A.card * B.card) ∧
      K * ∑ x ∈ A, (B.filter (fun y => f x y ≠ c)).card ≤ A.card * B.card := by
    by_contra hcon
    push Not at hcon
    have hS0 : 0 < S := by
      rcases Nat.eq_zero_or_pos S with h0 | h0
      · exfalso
        have := hcon ∅ ∅ true (by rw [h0]; exact Nat.zero_le _)
        simp at this
      · exact h0
    have h := leaf_rect f K M S P Finset.univ Finset.univ
      (fun A' _ B' _ c _ hS' => hcon A' B' c hS')
    rw [Finset.card_univ, Finset.card_univ, ← hS, ← hW] at h
    have hpow : 2 ^ P.depth ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hPd
    have hM4 : M = 4 * 2 ^ D := by rw [hM, pow_add]; ring
    have hKW : 4 * K * W ≤ S := by
      calc 4 * K * W = (16 * (r + 2)) * W := by rw [hK]; ring
        _ ≤ 2 ^ t * W := Nat.mul_le_mul_right _ hr2
        _ ≤ S := hP
    set E := 2 ^ D with hE
    have hE0 : 0 < E := by positivity
    have h1 : E * (4 * K * W) ≤ E * S := Nat.mul_le_mul_left _ hKW
    have h3 : 2 ^ P.depth * S ≤ E * S := Nat.mul_le_mul_right _ hpow
    rw [hM4] at h
    have h4 : 4 * E * K * W = E * (4 * K * W) := by ring
    have h5 : 4 * E * S ≤ E * S + E * S := by
      calc 4 * E * S ≤ 2 ^ P.depth * S + 4 * E * K * W := h
        _ ≤ E * S + E * S := by rw [h4]; omega
    have h6 : 0 < E * S := Nat.mul_pos hE0 hS0
    nlinarith
  obtain ⟨A, B, c, hsz, hbad⟩ := hgood
  set g : X → Y → Bool := fun x y => xor (f x y) c with hg
  have hgr : (commMatrix g).rank ≤ r + 1 := by
    cases c
    · have : g = f := by funext x y; simp [hg]
      rw [this]; omega
    · have : g = fun x y => !f x y := by funext x y; simp [hg]
      rw [this]; exact rank_not_le f
  have hfil : ∀ x, B.filter (fun y => g x y = true) = B.filter (fun y => f x y ≠ c) := by
    intro x
    refine Finset.filter_congr (fun y _ => ?_)
    cases c <;> simp [hg]
  have hbad' : 4 * (r + 1 + 1) * ∑ x ∈ A, (B.filter (fun y => g x y = true)).card ≤
      A.card * B.card := by
    rw [Finset.sum_congr rfl (fun x _ => by rw [hfil x])]
    have : 4 * (r + 1 + 1) = K := by rw [hK]
    rw [this]; exact hbad
  obtain ⟨A', _, B', _, hmono, hcard⟩ := near_mono g (r + 1) hgr A B hbad'
  refine ⟨A', B', c, fun x hx y hy => ?_, ?_⟩
  · have := hmono x hx y hy
    cases c <;> simpa [hg] using this
  · have hS4 : S ≤ 2 ^ (D + 4) * (A'.card * B'.card) := by
      calc S ≤ M * (A.card * B.card) := hsz
        _ ≤ M * (4 * (A'.card * B'.card)) := Nat.mul_le_mul_left _ hcard
        _ = 2 ^ (D + 4) * (A'.card * B'.card) := by rw [hM, pow_add, pow_add]; ring
    have hSR : (S : ℝ) ≤ (2 : ℝ) ^ (D + 4) * ((A'.card : ℝ) * B'.card) := by exact_mod_cast hS4
    set a := |C| + 1 with ha
    have ha1 : 1 ≤ a := by have := abs_nonneg C; linarith
    have hlk : 0 ≤ l ^ k := pow_nonneg hl0 k
    have hdR : (d : ℝ) ≤ a * l ^ k + a := by
      have hzle : z ≤ |C| * l ^ k + |C| := by
        have : C * l ^ k ≤ |C| * l ^ k := mul_le_mul_of_nonneg_right (le_abs_self _) hlk
        have := le_abs_self C
        linarith
      have hal : |C| * l ^ k + |C| + 1 ≤ a * l ^ k + a := by
        rw [ha]; nlinarith
      rcases le_or_gt z 0 with hz0 | hz0
      · have : d = 0 := Nat.ceil_eq_zero.mpr hz0
        rw [this]; simp only [Nat.cast_zero]
        have : 0 ≤ |C| * l ^ k := mul_nonneg (abs_nonneg _) hlk
        have := abs_nonneg C
        linarith
      · have := Nat.ceil_lt_add_one hz0.le
        linarith
    have htR : ((t + 1 : ℕ) : ℝ) ≤ l + 8 := by
      have := Nat.ceil_lt_add_one hl0
      rw [ht]; push_cast
      linarith
    have hDR : (D : ℝ) ≤ 100 * ((l + 8) * (a * l ^ k + a)) := by
      rw [hD]; push_cast
      have h0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg _
      have h0' : (0 : ℝ) ≤ ((t : ℝ) + 1) := by positivity
      have htR' : (t : ℝ) + 1 ≤ l + 8 := by exact_mod_cast htR
      have := mul_le_mul htR' hdR h0 (by linarith)
      nlinarith
    have hp1 := pow_le_pow_add_one l hl0 1 (k + 1) (by omega)
    have hpk := pow_le_pow_add_one l hl0 k (k + 1) (by omega)
    rw [pow_one] at hp1
    have hsucc : l ^ (k + 1) = l ^ k * l := pow_succ l k
    have hexp : ((D + 4 : ℕ) : ℝ) ≤ (2000 * a) * l ^ (k + 1) + 2000 * a := by
      push_cast
      have e1 : (l + 8) * (a * l ^ k + a) =
          a * l ^ (k + 1) + a * l + 8 * (a * l ^ k) + 8 * a := by rw [hsucc]; ring
      have i1 : a * l ≤ a * (l ^ (k + 1) + 1) := mul_le_mul_of_nonneg_left hp1 (by linarith)
      have i2 : a * l ^ k ≤ a * (l ^ (k + 1) + 1) := mul_le_mul_of_nonneg_left hpk (by linarith)
      have i3 : 0 ≤ a * l ^ (k + 1) := mul_nonneg (by linarith) (pow_nonneg hl0 _)
      rw [e1] at hDR
      nlinarith
    have h2pow : (2 : ℝ) ^ (D + 4) ≤
        (2 : ℝ) ^ ((2000 * a) * l ^ (k + 1) + 2000 * a) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hAB : (0 : ℝ) ≤ (A'.card : ℝ) * B'.card := by positivity
    have hSR' : (Fintype.card X : ℝ) * Fintype.card Y = (S : ℝ) := by rw [hS]; push_cast; ring
    rw [hSR']
    calc (S : ℝ) ≤ (2 : ℝ) ^ (D + 4) * ((A'.card : ℝ) * B'.card) := hSR
      _ ≤ (2 : ℝ) ^ ((2000 * a) * l ^ (k + 1) + 2000 * a) * ((A'.card : ℝ) * B'.card) :=
          mul_le_mul_of_nonneg_right h2pow hAB
      _ = (A'.card : ℝ) * B'.card * (2 : ℝ) ^ ((2000 * a) * l ^ (k + 1) + 2000 * a) := by ring

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wpc_log_rank_conjecture.main := by
  rintro ⟨k, C0, h0⟩ h2 h3
  have h1 : ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (f : X → Y → Bool), ∃ (A : Finset X) (B : Finset Y) (c : Bool),
        (∀ x ∈ A, ∀ y ∈ B, f x y = c) ∧
        (Fintype.card X : ℝ) * Fintype.card Y ≤
          (A.card : ℝ) * B.card * (2 : ℝ) ^ ((2000 * (|C0| + 1)) *
            Real.logb 2 (commMatrix f).rank ^ (k + 1) + 2000 * (|C0| + 1)) := by
    intro X Y _ _ _ _ f
    obtain ⟨L, hne, hdep, herr⟩ := h0 X Y f
    exact mono_of_rand k C0 h2 f L hne hdep herr
  obtain ⟨k', C', hP⟩ := h3 (k + 1) (2000 * (|C0| + 1)) h1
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

end OMA.R_wpc_log_rank_conjecture_R11
