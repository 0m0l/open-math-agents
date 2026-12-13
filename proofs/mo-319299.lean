-- Credit: @kent234535
import OMAStatements.S_mo_319299

/-!
# Proof of MathOverflow 319299: Phase ratios for OEIS A323635

We prove `OMA.S_mo_319299.main` via an exact inductive phase-automaton characterization of
`state n = (root_n, used_n)`:

1. At every change index `change k` (`k ≥ 2`, zero-indexed, so `change 0 = 3`, `change 1 = 5`,
   `change 2 = 19`, `change 3 = 112`, ...), `root = R_k` satisfies the Pell-like recurrence
   `R_{k+1} = 2 R_k + R_{k-1} - 1` (`R_1 = 3`, `R_2 = 6`, `R_3 = 14`, ...), `a (change k) = R_k (R_k - 1)`,
   and `used` consists of `[1, R_k^2 - R_{k-1}]` minus `R_k - R_{k-1}` disjoint contiguous gaps
   `((b - 1)^2 - low_k (b - 1), b^2 - R_k)` for `b ∈ (R_{k-1}, R_k]`.
2. Each phase `change k → change (k + 1)` splits cleanly into:
   - **Sweep-Up** (`change k → peak (k + 1)`): eats every gap element `b^2 - m` in 2 steps each,
     reaching `R_k → R_{k+1}` (`a (peak (k + 1)) = R_{k+1}^2 - R_k`, strict maximum on `[1, change (k + 1))`)
     in `2 * ((R_k^2 - R_{k-1}) - change k) + 1` steps.
   - **Sweep-Down** (`peak (k + 1) → change (k + 1)`): takes `(R_{k+1} - R_k)^2` steps, establishes
     the next gap profile `low_{k+1}`, and hits `a (i - 1) = a i + 1` exclusively at `i = change (k + 1)`.
3. The exact closed-form recurrences yield `R_{k+1} / R_k → 1 + √2`, `change k / R_k^2 → 2 - √2`,
   `peak (k + 1) / R_k^2 → √2`, and `hasPhaseRatio` with limit `(1 + √2)^2` for all four sequences.
-/

namespace OMA.P_mo_319299

open OMA.S_mo_319299 Filter Topology

/-! ## Section 1: Basic `nextTerm` & `state` Lemmas -/

lemma nat_sq_gap {a b : ℕ} (h : a < b) : a * a + 2 * a + 1 ≤ b * b := by
  have h1 : a + 1 ≤ b := h
  calc a * a + 2 * a + 1 = (a + 1) * (a + 1) := by ring
    _ ≤ b * b := Nat.mul_le_mul h1 h1

lemma nat_pred_sq {b : ℕ} (hb : 1 ≤ b) : (b - 1) * (b - 1) + 2 * b - 1 = b * b := by
  cases b with
  | zero => omega
  | succ k => simp only [Nat.add_sub_cancel]; ring_nf; omega

lemma nat_sq_mul_ge {a c : ℕ} (h : c ≤ a) : c * a ≤ a * a :=
  Nat.mul_le_mul_right a h

lemma nextTerm_eq_of_square {root : ℕ} {used : Finset ℕ} {m : ℕ}
    (hm : root < m * m)
    (hunused : m * m - root ∉ used)
    (hmin : ∀ j : ℕ, j < m → root < j * j → j * j - root ∈ used) :
    nextTerm root used = m * m - root := by
  unfold nextTerm
  let S : Set ℕ := {k : ℕ | 0 < k ∧ k ∉ used ∧ IsSquare (k + root)}
  change sInf S = m * m - root
  have hmem : m * m - root ∈ S := by
    refine ⟨by omega, hunused, ⟨m, ?_⟩⟩
    omega
  refine le_antisymm (Nat.sInf_le hmem) ?_
  have hSmem : sInf S ∈ S := Nat.sInf_mem ⟨m * m - root, hmem⟩
  rcases hSmem with ⟨hpos, hnot, ⟨j, hj⟩⟩
  have hroot_lt : root < j * j := by omega
  have hjm : m ≤ j := by
    by_contra hlt
    push Not at hlt
    have hin := hmin j hlt hroot_lt
    have heq : j * j - root = sInf S := by omega
    rw [heq] at hin
    exact hnot hin
  have hsq : m * m ≤ j * j := Nat.mul_le_mul hjm hjm
  omega

lemma step_eq {n m root : ℕ} {used : Finset ℕ}
    (hst : state n = (root, used))
    (hm : root < m * m)
    (hunused : m * m - root ∉ used)
    (hmin : ∀ j : ℕ, j < m → root < j * j → j * j - root ∈ used) :
    a (n + 1) = m * m - root ∧ state (n + 1) = (m, insert (m * m - root) used) := by
  have hnt : nextTerm root used = m * m - root := nextTerm_eq_of_square hm hunused hmin
  have ha : a (n + 1) = m * m - root := by
    simp only [a, hst, hnt]
  have hst' : state (n + 1) = (m, insert (m * m - root) used) := by
    simp only [state, hst, hnt]
    congr 1
    have hadd : m * m - root + root = m * m := by omega
    rw [hadd, Nat.sqrt_eq]
  exact ⟨ha, hst'⟩

lemma nextTerm_notMem (root : ℕ) (used : Finset ℕ) :
    nextTerm root used ∉ used := by
  unfold nextTerm
  let S : Set ℕ := {k : ℕ | 0 < k ∧ k ∉ used ∧ IsSquare (k + root)}
  have hne : S.Nonempty := by
    let B := used.sup id + root + 2
    have hB_sq : 2 * B ≤ B * B := nat_sq_mul_ge (by omega : 2 ≤ B)
    refine ⟨B * B - root, by omega, ?_, ⟨B, by omega⟩⟩
    intro hmem
    have hle : B * B - root ≤ used.sup id := Finset.le_sup (f := id) hmem
    omega
  exact (Nat.sInf_mem hne).2.1

lemma state_card (n : ℕ) : (state n).2.card = n := by
  induction n with
  | zero => simp [state]
  | succ k ih =>
    simp only [state]
    rw [Finset.card_insert_of_notMem (nextTerm_notMem _ _), ih]

/-! ## Section 2: Base Case `n = 0..19` -/

lemma base_steps :
    a 1 = 1 ∧ a 2 = 3 ∧ a 3 = 2 ∧ a 4 = 7 ∧ a 5 = 6 ∧
    a 6 = 13 ∧ a 7 = 5 ∧ a 8 = 22 ∧ a 9 = 4 ∧ a 10 = 33 ∧
    a 11 = 10 ∧ a 12 = 12 ∧ a 13 = 21 ∧ a 14 = 11 ∧ a 15 = 32 ∧
    a 16 = 19 ∧ a 17 = 20 ∧ a 18 = 31 ∧ a 19 = 30 ∧
    state 19 = (6, ({30, 31, 20, 19, 32, 11, 21, 12, 10, 33, 4, 22, 5, 13, 6, 7, 2, 3, 1} : Finset ℕ)) := by
  have h0 : state 0 = (0, ∅) := rfl
  have h1 := step_eq h0 (m := 1) (by decide) (by decide) (by intro j hj hlt; interval_cases j; omega)
  have h2 := step_eq h1.2 (m := 2) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> omega)
  have h3 := step_eq h2.2 (m := 2) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> omega)
  have h4 := step_eq h3.2 (m := 3) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> first | omega | decide)
  have h5 := step_eq h4.2 (m := 3) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> first | omega | decide)
  have h6 := step_eq h5.2 (m := 4) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> first | omega | decide)
  have h7 := step_eq h6.2 (m := 3) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> omega)
  have h8 := step_eq h7.2 (m := 5) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> first | omega | decide)
  have h9 := step_eq h8.2 (m := 3) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> omega)
  have h10 := step_eq h9.2 (m := 6) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> first | omega | decide)
  have h11 := step_eq h10.2 (m := 4) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> first | omega | decide)
  have h12 := step_eq h11.2 (m := 4) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> first | omega | decide)
  have h13 := step_eq h12.2 (m := 5) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> first | omega | decide)
  have h14 := step_eq h13.2 (m := 4) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> first | omega | decide)
  have h15 := step_eq h14.2 (m := 6) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> first | omega | decide)
  have h16 := step_eq h15.2 (m := 5) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> first | omega | decide)
  have h17 := step_eq h16.2 (m := 5) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> first | omega | decide)
  have h18 := step_eq h17.2 (m := 6) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> first | omega | decide)
  have h19 := step_eq h18.2 (m := 6) (by decide) (by decide) (by intro j hj hlt; interval_cases j <;> first | omega | decide)
  exact ⟨h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1,
    h11.1, h12.1, h13.1, h14.1, h15.1, h16.1, h17.1, h18.1, h19.1, h19.2⟩

/-! ## Section 3: Exact Inductive Phase Invariant and One-Phase Transition -/

/-- Structural invariants of the gap profile `low : ℕ → ℕ` at a change landmark `(L, R)`. -/
structure PhaseHyp (L R : ℕ) (low : ℕ → ℕ) : Prop where
  hL : 3 ≤ L
  hR : 2 * L ≤ R
  hlow_L : 2 ≤ low L ∧ low L < L
  hR_lt : R ≤ 2 * L + low L - 1
  hlow_mono : ∀ ⦃i j⦄, L ≤ i → i ≤ j → j ≤ R → low i ≤ low j
  hlow_R1 : low (R - 1) = L
  hlow_R : low R = L

/-- Arithmetic predicate describing `used` at the change landmark `(L, R, low)`. -/
def UsedAt (L R : ℕ) (low : ℕ → ℕ) (x : ℕ) : Prop :=
  1 ≤ x ∧ x ≤ R * R - L ∧
  ∀ b, L < b → b ≤ R → x ≤ (b - 1) * (b - 1) - low (b - 1) ∨ b * b - R ≤ x

/-- Gap endpoint threshold `M(b) = 2 b - 1 + low(b - 1)` for `b ∈ (L, R]`. -/
def gapTop (low : ℕ → ℕ) (b : ℕ) : ℕ := 2 * b - 1 + low (b - 1)

/-- Next phase's gap profile `low_next` defined on `[R, R']` where `R' = 2 R + L - 1`. -/
noncomputable def nextLow (L R : ℕ) (low : ℕ → ℕ) (m : ℕ) : ℕ := by
  classical
  exact if m ≤ R then L
    else if h : ∃ b, L < b ∧ b ≤ R ∧ m < gapTop low b then Nat.find h else R

lemma PhaseHyp.low_le {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low)
    {i : ℕ} (hi1 : L ≤ i) (hi2 : i ≤ R) : low i ≤ L := by
  have := h.hlow_mono hi1 hi2 le_rfl
  rwa [h.hlow_R] at this

lemma PhaseHyp.low_ge {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low)
    {i : ℕ} (hi1 : L ≤ i) (hi2 : i ≤ R) : 2 ≤ low i :=
  le_trans h.hlow_L.1 (h.hlow_mono le_rfl hi1 hi2)

lemma PhaseHyp.sq_sub_low_mono {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low)
    {i j : ℕ} (hi : L ≤ i) (hij : i ≤ j) (hj : j ≤ R) :
    i * i - low i ≤ j * j - low j := by
  have h1 : low j ≤ L := h.low_le (le_trans hi hij) hj
  have h2 : low i ≤ L := h.low_le hi (le_trans hij hj)
  have h3 := h.hL
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hsq : i * i + 2 * i + 1 ≤ j * j := by nlinarith
    omega

lemma PhaseHyp.gapTop_strictMono {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low)
    {b₁ b₂ : ℕ} (hb1 : L < b₁) (h12 : b₁ < b₂) (hb2 : b₂ ≤ R) :
    gapTop low b₁ < gapTop low b₂ := by
  unfold gapTop
  have hm := h.hlow_mono (by omega) (by omega : b₁ - 1 ≤ b₂ - 1) (by omega)
  omega

lemma PhaseHyp.gapTop_first {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low) :
    R + 2 ≤ gapTop low (L + 1) := by
  unfold gapTop
  have h1 := h.hR_lt
  have h2 := h.hL
  have h3 := h.hlow_L
  simp only [Nat.add_sub_cancel]
  omega

lemma PhaseHyp.gapTop_last {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low) :
    gapTop low R = 2 * R + L - 1 := by
  unfold gapTop
  rw [h.hlow_R1]
  have := h.hL
  have := h.hR
  omega

lemma PhaseHyp.nextLow_iff {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low)
    {m b : ℕ} (hm1 : R < m) (hm2 : m < 2 * R + L - 1) (hb1 : L < b) (hb2 : b ≤ R) :
    nextLow L R low m ≤ b ↔ m < gapTop low b := by
  classical
  have hex : ∃ b', L < b' ∧ b' ≤ R ∧ m < gapTop low b' :=
    ⟨R, by have := h.hL; have := h.hR; omega, le_rfl, by rw [h.gapTop_last]; omega⟩
  have hval : nextLow L R low m = Nat.find hex := by
    unfold nextLow
    rw [if_neg (by omega), dif_pos hex]
  rw [hval]
  have hspec := Nat.find_spec hex
  constructor
  · intro hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [← heq]; exact hspec.2.2
    · exact lt_trans hspec.2.2 (h.gapTop_strictMono hspec.1 hlt hb2)
  · intro hlt
    exact Nat.find_min' hex ⟨hb1, hb2, hlt⟩

lemma PhaseHyp.nextLow_gt {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low)
    {m : ℕ} (hm1 : R < m) (hm2 : m < 2 * R + L - 1) :
    L < nextLow L R low m ∧ nextLow L R low m ≤ R := by
  classical
  have hex : ∃ b', L < b' ∧ b' ≤ R ∧ m < gapTop low b' :=
    ⟨R, by have := h.hL; have := h.hR; omega, le_rfl, by rw [h.gapTop_last]; omega⟩
  have hval : nextLow L R low m = Nat.find hex := by
    unfold nextLow
    rw [if_neg (by omega), dif_pos hex]
  rw [hval]
  exact ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2.1⟩

lemma PhaseHyp.nextLow_next {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low) :
    PhaseHyp R (2 * R + L - 1) (nextLow L R low) := by
  classical
  have hL := h.hL
  have hR := h.hR
  have hnextR : nextLow L R low R = L := by unfold nextLow; simp
  have hR' : 2 * R + L - 1 - 1 = 2 * R + L - 2 := by omega
  have hlow_R1 : nextLow L R low (2 * R + L - 1 - 1) = R := by
    have hm1 : R < 2 * R + L - 1 - 1 := by omega
    have hm2 : 2 * R + L - 1 - 1 < 2 * R + L - 1 := by omega
    have hle : nextLow L R low (2 * R + L - 1 - 1) ≤ R := (h.nextLow_gt hm1 hm2).2
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    have hgt := (h.nextLow_gt hm1 hm2).1
    have hltM := (h.nextLow_iff hm1 hm2 hgt hle).mp le_rfl
    have hlow_le : low (nextLow L R low (2 * R + L - 1 - 1) - 1) ≤ L :=
      h.low_le (by omega) (by omega)
    unfold gapTop at hltM
    omega
  have hlow_R : nextLow L R low (2 * R + L - 1) = R := by
    unfold nextLow
    rw [if_neg (by omega), dif_neg]
    rintro ⟨b, hb1, hb2, hlt⟩
    have hle : gapTop low b ≤ gapTop low R := by
      rcases eq_or_lt_of_le hb2 with rfl | hblt
      · exact le_rfl
      · exact le_of_lt (h.gapTop_strictMono hb1 hblt le_rfl)
    rw [h.gapTop_last] at hle
    omega
  refine ⟨by omega, by omega, ⟨by omega, by omega⟩, by rw [hnextR], ?_, hlow_R1, hlow_R⟩
  intro i j hi hij hj
  by_cases hiR : i = R
  · rw [hiR, hnextR]
    by_cases hjR : j = R
    · rw [hjR, hnextR]
    · by_cases hj' : j = 2 * R + L - 1
      · rw [hj', hlow_R]; omega
      · exact le_of_lt (h.nextLow_gt (by omega) (by omega)).1
  · by_cases hj' : j = 2 * R + L - 1
    · rw [hj', hlow_R]
      by_cases hi' : i = 2 * R + L - 1
      · rw [hi', hlow_R]
      · exact (h.nextLow_gt (by omega) (by omega)).2
    · have hi1 : R < i := by omega
      have hi2 : i < 2 * R + L - 1 := by omega
      have hj1 : R < j := by omega
      have hj2 : j < 2 * R + L - 1 := by omega
      have hjb := h.nextLow_gt hj1 hj2
      have hlt : j < gapTop low (nextLow L R low j) := (h.nextLow_iff hj1 hj2 hjb.1 hjb.2).mp le_rfl
      exact (h.nextLow_iff hi1 hi2 hjb.1 hjb.2).mpr (lt_of_le_of_lt hij hlt)

/-- Predicate for `used` right BEFORE Sweep-Up processes `m` (with `root = R`). -/
def UsedUp (L R : ℕ) (low : ℕ → ℕ) (m : ℕ) (x : ℕ) : Prop :=
  UsedAt L R low x ∨
  ∃ m' b, R < m' ∧ m' < m ∧ L < b ∧ b ≤ R ∧ m' < gapTop low b ∧
    (x = b * b - m' ∨ x = m' * m' - b)

/-- Predicate for `used` inside Sweep-Up step `m`, right AFTER `R → m` and pairs `b' < b` (`root = m`). -/
def UsedUpMid (L R : ℕ) (low : ℕ → ℕ) (m b : ℕ) (x : ℕ) : Prop :=
  UsedUp L R low m x ∨
  x = m * m - R ∨
  ∃ b', L < b' ∧ b' < b ∧ m < gapTop low b' ∧ (x = b' * b' - m ∨ x = m * m - b')

lemma UsedAt.le_L_mem {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low)
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ L * L - low L) :
    UsedAt L R low x := by
  have hL := h.hL
  have hR := h.hR
  have hlowL := h.hlow_L
  refine ⟨hx1, ?_, ?_⟩
  · have := nat_sq_gap (by omega : L < R)
    omega
  · intro b hb1 hb2
    left
    exact le_trans hx2 (h.sq_sub_low_mono le_rfl (by omega) (by omega))

lemma UsedAt.block_mem {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low)
    {j x : ℕ} (hj1 : L < j) (hj2 : j ≤ R)
    (hx1 : j * j - R ≤ x) (hx2 : x ≤ j * j - low j) :
    UsedAt L R low x := by
  have hL := h.hL
  have hR := h.hR
  have hR_lt := h.hR_lt
  have hlowL := h.hlow_L
  have hlow_j := h.low_le (by omega) hj2
  have hj_sq : R < j * j := by
    have := nat_sq_mul_ge (by omega : 4 ≤ j); omega
  refine ⟨by omega, ?_, ?_⟩
  · have h1 := h.sq_sub_low_mono (by omega) hj2 le_rfl
    rw [h.hlow_R] at h1
    omega
  · intro b hb1 hb2
    by_cases hbj : b ≤ j
    · right
      have : b * b ≤ j * j := Nat.mul_le_mul hbj hbj
      omega
    · left
      have h1 := h.sq_sub_low_mono (by omega) (by omega : j ≤ b - 1) (by omega)
      omega

lemma PhaseHyp.usedUp_bound {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low)
    {m x : ℕ} (hx : UsedUp L R low m x) :
    x ≤ (m - 1) * (m - 1) - low L ∨ x ≤ R * R - L := by
  rcases hx with hA | ⟨m', b, hm'1, hm'2, hb1, hb2, htop, hEq⟩
  · right; exact hA.2.1
  · rcases hEq with rfl | rfl
    · right
      have hL := h.hL
      have hR := h.hR
      have : b * b ≤ R * R := Nat.mul_le_mul hb2 hb2
      omega
    · left
      have hlowL := h.hlow_L
      have : m' * m' ≤ (m - 1) * (m - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega

lemma PhaseHyp.usedUp_not_sq_sub {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low)
    {m b : ℕ} (hm1 : R < m) (_hb1 : L < b) (hb2 : b ≤ R) :
    ¬ UsedUp L R low m (m * m - b) := by
  intro hx
  have hL := h.hL
  have hR := h.hR
  have hlowL := h.hlow_L
  have hbnd := h.usedUp_bound hx
  rcases hbnd with h1 | h2
  · have hpsq := nat_pred_sq (by omega : 1 ≤ m)
    omega
  · have hgap := nat_sq_gap hm1
    omega

lemma PhaseHyp.usedUp_not_gap {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low)
    {m b : ℕ} (hm1 : R < m) (hb1 : L < b) (hb2 : b ≤ R) (htop : m < gapTop low b) :
    ¬ UsedUp L R low m (b * b - m) := by
  intro hx
  have hL := h.hL
  have hR := h.hR
  have hlow_b1 := h.low_le (by omega) (by omega : b - 1 ≤ R)
  have hgt_prev : (b - 1) * (b - 1) - low (b - 1) < b * b - m := by
    unfold gapTop at htop
    have := nat_pred_sq (by omega : 1 ≤ b)
    have := nat_sq_mul_ge (by omega : 4 ≤ b)
    omega
  rcases hx with hA | ⟨m', b', hm'1, hm'2, hb'1, hb'2, htop', hEq⟩
  · rcases hA.2.2 b hb1 hb2 with h1 | h2 <;> omega
  · rcases hEq with hEq | hEq
    · have hgt_prev' : (b' - 1) * (b' - 1) - low (b' - 1) < b' * b' - m' := by
        unfold gapTop at htop'
        have := nat_pred_sq (by omega : 1 ≤ b')
        have := nat_sq_mul_ge (by omega : 4 ≤ b')
        have := h.low_le (by omega) (by omega : b' - 1 ≤ R)
        omega
      by_cases hbb : b = b'
      · subst hbb
        have := nat_sq_mul_ge (by omega : 4 ≤ b)
        unfold gapTop at htop htop'
        omega
      · rcases lt_or_gt_of_ne hbb with hlt | hgt
        · have hmono := h.sq_sub_low_mono (by omega) (by omega : b ≤ b' - 1) (by omega)
          have hlowb := h.low_le (by omega) hb2
          have := nat_sq_mul_ge (by omega : 4 ≤ b)
          omega
        · have hmono := h.sq_sub_low_mono (by omega) (by omega : b' ≤ b - 1) (by omega)
          have hlowb' := h.low_le (by omega) hb'2
          have := nat_sq_mul_ge (by omega : 4 ≤ b')
          omega
    · have h1 : b * b ≤ R * R := Nat.mul_le_mul hb2 hb2
      have h2 := nat_sq_gap hm'1
      omega

lemma PhaseHyp.usedUp_below_all_mem {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low)
    {m j : ℕ} (hm1 : R < m) (_hm2 : m ≤ 2 * R + L - 1)
    (hj1 : L < j) (hj2 : j ≤ R) (hfull : gapTop low j ≤ m)
    {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x ≤ j * j - low j) :
    UsedUp L R low m x := by
  have hL := h.hL
  have hR := h.hR
  by_cases hA : UsedAt L R low x
  · exact Or.inl hA
  · right
    have hx_leR : x ≤ R * R - L := by
      have h1 := h.sq_sub_low_mono (by omega) hj2 le_rfl
      rw [h.hlow_R] at h1
      omega
    have hex : ∃ b, L < b ∧ b ≤ R ∧ (b - 1) * (b - 1) - low (b - 1) < x ∧ x < b * b - R := by
      by_contra hnone
      push Not at hnone
      apply hA
      refine ⟨hx1, hx_leR, fun b hb1 hb2 => ?_⟩
      by_cases hle : x ≤ (b - 1) * (b - 1) - low (b - 1)
      · exact Or.inl hle
      · exact Or.inr (hnone b hb1 hb2 (by omega))
    rcases hex with ⟨b, hb1, hb2, hxlo, hxhi⟩
    have hbj : b ≤ j := by
      by_contra hgt
      push Not at hgt
      have h1 := h.sq_sub_low_mono (by omega) (by omega : j ≤ b - 1) (by omega)
      omega
    have hMb : gapTop low b ≤ gapTop low j := by
      rcases eq_or_lt_of_le hbj with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (h.gapTop_strictMono hb1 hlt hj2)
    have hpsq := nat_pred_sq (by omega : 1 ≤ b)
    have hbsq := nat_sq_mul_ge (by omega : 4 ≤ b)
    have hpsq1 := nat_sq_mul_ge (by omega : 3 ≤ b - 1)
    have hlowb1 := h.low_le (by omega) (by omega : b - 1 ≤ R)
    refine ⟨b * b - x, b, ?_, ?_, hb1, hb2, ?_, Or.inl ?_⟩
    · omega
    · unfold gapTop at hMb hfull; omega
    · unfold gapTop; omega
    · omega

/-- One inner Sweep-Up step: for a fixed `m ∈ (R, R')`, advancing `b` from `low_next m` to `R`. -/
lemma sweepUp_inner {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low)
    {m : ℕ} (hm1 : R < m) (hm2 : m < 2 * R + L - 1)
    {n0 : ℕ} {used0 : Finset ℕ}
    (hst0 : state n0 = (m, used0))
    (hused0 : ∀ x, x ∈ used0 ↔ UsedUpMid L R low m (nextLow L R low m) x)
    (hprev : a n0 = m * m - R) :
    let b0 := nextLow L R low m
    let k := R - b0
    ∃ used1 : Finset ℕ,
      state (n0 + 2 * k + 1) = (R, used1) ∧
      (∀ x, x ∈ used1 ↔ UsedUp L R low (m + 1) x) ∧
      a (n0 + 2 * k + 1) = R * R - m ∧
      (∀ i, n0 < i → i ≤ n0 + 2 * k + 1 → a (i - 1) ≠ a i + 1) ∧
      (∀ i, n0 < i → i ≤ n0 + 2 * k + 1 → a i < (2 * R + L - 1) * (2 * R + L - 1) - R) := by
  intro b0 k
  have hL := h.hL
  have hR := h.hR
  have hR_lt := h.hR_lt
  have hb0 : L < b0 ∧ b0 ≤ R := h.nextLow_gt hm1 hm2
  -- First advance `t` from `0` to `k = R - b0`, processing `b = b0 + t < R` in pairs `(m → b, b → m)`.
  have hloop : ∀ t ≤ k,
      ∃ usedt : Finset ℕ,
        state (n0 + 2 * t) = (m, usedt) ∧
        (∀ x, x ∈ usedt ↔ UsedUpMid L R low m (b0 + t) x) ∧
        a (n0 + 2 * t) = (if t = 0 then m * m - R else m * m - (b0 + t - 1)) ∧
        (∀ i, n0 < i → i ≤ n0 + 2 * t → a (i - 1) ≠ a i + 1) ∧
        (∀ i, n0 < i → i ≤ n0 + 2 * t → a i < (2 * R + L - 1) * (2 * R + L - 1) - R) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨used0, by simpa using hst0, by simpa using hused0, by simpa using hprev,
        fun i hi1 hi2 => by omega, fun i hi1 hi2 => by omega⟩
    | succ t ih =>
      rcases ih (by omega) with ⟨usedt, hstt, husedt, hat, hno, hmax⟩
      let b := b0 + t
      have hb1 : L < b := by omega
      have hb2 : b < R := by omega
      have htop : m < gapTop low b := (h.nextLow_iff hm1 hm2 hb1 (by omega)).mp (by omega)
      have hb_sq : m < b * b := by
        unfold gapTop at htop
        have hlow_le := h.low_le (by omega) (by omega : b - 1 ≤ R)
        have := nat_sq_mul_ge (by omega : 4 ≤ b)
        omega
      -- Step 1: `m → b` using `b * b - m`.
      have hnot1 : b * b - m ∉ usedt := by
        rw [husedt]
        rintro (hup | hEq | ⟨b', hb'1, hb'2, htop', hEq'⟩)
        · exact h.usedUp_not_gap hm1 hb1 (by omega) htop hup
        · have : b * b ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
          have := nat_sq_gap hm1
          omega
        · rcases hEq' with hEq' | hEq'
          · have : b' * b' < b * b := Nat.mul_lt_mul_of_lt_of_lt hb'2 hb'2
            omega
          · have : b * b ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
            have := nat_sq_gap hm1
            omega
      have hmin1 : ∀ j < b, m < j * j → j * j - m ∈ usedt := by
        intro j hjb hjm
        rw [husedt]
        by_cases hjL : j ≤ L
        · left; left
          refine UsedAt.le_L_mem h (by omega) ?_
          have : j * j ≤ L * L := Nat.mul_le_mul hjL hjL
          have := h.hlow_L.2
          omega
        · by_cases hjb0 : j < b0
          · left
            have hfull : gapTop low j ≤ m := by
              by_contra hlt
              push Not at hlt
              have := (h.nextLow_iff hm1 hm2 (by omega) (by omega)).mpr hlt
              omega
            refine h.usedUp_below_all_mem hm1 (by omega) (by omega) (by omega) hfull (by omega) ?_
            have := h.low_le (by omega) (by omega : j ≤ R)
            omega
          · right; right
            have htopj : m < gapTop low j :=
              (h.nextLow_iff hm1 hm2 (by omega) (by omega)).mp (by omega)
            exact ⟨j, by omega, hjb, htopj, Or.inl rfl⟩
      have hstep1 := step_eq hstt hb_sq hnot1 hmin1
      -- Step 2: `b → m` using `m * m - b`.
      have hm_sq : b < m * m := by
        have := nat_sq_mul_ge (by omega : 4 ≤ m); omega
      have hnot2 : m * m - b ∉ insert (b * b - m) usedt := by
        rw [Finset.mem_insert, husedt]
        rintro (hEq | hup | hEq | ⟨b', hb'1, hb'2, _, hEq'⟩)
        · have : b * b ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
          have := nat_sq_gap hm1
          omega
        · exact h.usedUp_not_sq_sub hm1 hb1 (by omega) hup
        · omega
        · rcases hEq' with hEq' | hEq'
          · have : b' * b' ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
            have := nat_sq_gap hm1
            omega
          · omega
      have hmin2 : ∀ j < m, b < j * j → j * j - b ∈ insert (b * b - m) usedt := by
        intro j hjm hjb
        rw [Finset.mem_insert, husedt]
        right
        by_cases hjL : j ≤ L
        · left; left
          refine UsedAt.le_L_mem h (by omega) ?_
          have : j * j ≤ L * L := Nat.mul_le_mul hjL hjL
          have := h.hlow_L.2
          omega
        · by_cases hjR : j ≤ R
          · left; left
            refine UsedAt.block_mem h (by omega) hjR (by omega) ?_
            have := h.low_le (by omega) hjR
            omega
          · left; right
            have htop_j : j < gapTop low b := lt_trans hjm htop
            exact ⟨j, b, by omega, hjm, hb1, by omega, htop_j, Or.inr rfl⟩
      have hstep2 := step_eq hstep1.2 hm_sq hnot2 hmin2
      refine ⟨insert (m * m - b) (insert (b * b - m) usedt), ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [Nat.mul_succ, Nat.add_assoc] using hstep2.2
      · intro x
        rw [Finset.mem_insert, Finset.mem_insert, husedt]
        unfold UsedUpMid
        constructor
        · rintro (rfl | rfl | hup | hR' | ⟨b', hb'1, hb'2, htop', hEq'⟩)
          · exact Or.inr (Or.inr ⟨b, hb1, by omega, htop, Or.inr rfl⟩)
          · exact Or.inr (Or.inr ⟨b, hb1, by omega, htop, Or.inl rfl⟩)
          · exact Or.inl hup
          · exact Or.inr (Or.inl hR')
          · exact Or.inr (Or.inr ⟨b', hb'1, by omega, htop', hEq'⟩)
        · rintro (hup | hR' | ⟨b', hb'1, hb'2, htop', hEq'⟩)
          · exact Or.inr (Or.inr (Or.inl hup))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hR')))
          · by_cases hbb' : b' = b
            · subst hbb'
              rcases hEq' with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b', hb'1, by omega, htop', hEq'⟩)))
      · have heq : n0 + 2 * (t + 1) = n0 + 2 * t + 1 + 1 := by omega
        rw [heq, hstep2.1, if_neg (by omega)]
        congr 1
      · intro i hi1 hi2
        by_cases h1 : i ≤ n0 + 2 * t
        · exact hno i hi1 h1
        · by_cases h2 : i = n0 + 2 * t + 1
          · subst h2
            simp only [Nat.add_sub_cancel, hat, hstep1.1]
            have : b * b ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
            have := nat_sq_gap hm1
            split_ifs <;> omega
          · have hi_eq : i = n0 + 2 * t + 1 + 1 := by omega
            subst hi_eq
            simp only [Nat.add_sub_cancel, hstep1.1, hstep2.1]
            have : b * b ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
            have := nat_sq_gap hm1
            omega
      · intro i hi1 hi2
        by_cases h1 : i ≤ n0 + 2 * t
        · exact hmax i hi1 h1
        · by_cases h2 : i = n0 + 2 * t + 1
          · subst h2
            rw [hstep1.1]
            have : b * b ≤ R * R := Nat.mul_le_mul (by omega) (by omega)
            have := nat_sq_gap (by omega : R < 2 * R + L - 1)
            omega
          · have hi_eq : i = n0 + 2 * t + 1 + 1 := by omega
            subst hi_eq
            rw [hstep2.1]
            have := nat_sq_gap hm2
            omega
  -- Now perform the final step `m → R` using `R * R - m`.
  rcases hloop k le_rfl with ⟨usedk, hstk, husedk, hak, hnok, hmaxk⟩
  have hb0k : b0 + k = R := by omega
  rw [hb0k] at husedk
  have htopR : m < gapTop low R := by rw [h.gapTop_last]; omega
  have hR_sq : m < R * R := by
    have := nat_sq_mul_ge (by omega : 4 ≤ R); omega
  have hnotR : R * R - m ∉ usedk := by
    rw [husedk]
    rintro (hup | hEq | ⟨b', hb'1, hb'2, _, hEq'⟩)
    · exact h.usedUp_not_gap hm1 (by omega) le_rfl htopR hup
    · have := nat_sq_gap hm1
      omega
    · rcases hEq' with hEq' | hEq'
      · have : b' * b' < R * R := Nat.mul_lt_mul_of_lt_of_lt hb'2 hb'2
        omega
      · have := nat_sq_gap hm1
        omega
  have hminR : ∀ j < R, m < j * j → j * j - m ∈ usedk := by
    intro j hjR hjm
    rw [husedk]
    by_cases hjL : j ≤ L
    · left; left
      refine UsedAt.le_L_mem h (by omega) ?_
      have : j * j ≤ L * L := Nat.mul_le_mul hjL hjL
      have := h.hlow_L.2
      omega
    · by_cases hjb0 : j < b0
      · left
        have hfull : gapTop low j ≤ m := by
          by_contra hlt
          push Not at hlt
          have := (h.nextLow_iff hm1 hm2 (by omega) (by omega)).mpr hlt
          omega
        refine h.usedUp_below_all_mem hm1 (by omega) (by omega) (by omega) hfull (by omega) ?_
        have := h.low_le (by omega) (by omega : j ≤ R)
        omega
      · right; right
        have htopj : m < gapTop low j :=
          (h.nextLow_iff hm1 hm2 (by omega) (by omega)).mp (by omega)
        exact ⟨j, by omega, hjR, htopj, Or.inl rfl⟩
  have hstepR := step_eq hstk hR_sq hnotR hminR
  refine ⟨insert (R * R - m) usedk, hstepR.2, ?_, hstepR.1, ?_, ?_⟩
  · intro x
    rw [Finset.mem_insert, husedk]
    unfold UsedUpMid UsedUp
    constructor
    · rintro (rfl | hup | rfl | ⟨b', hb'1, hb'2, htop', hEq'⟩)
      · exact Or.inr ⟨m, R, hm1, by omega, by omega, le_rfl, htopR, Or.inl rfl⟩
      · rcases hup with hA | ⟨m', b', hm'1, hm'2, hb'1, hb'2, htop', hEq'⟩
        · exact Or.inl hA
        · exact Or.inr ⟨m', b', hm'1, by omega, hb'1, hb'2, htop', hEq'⟩
      · exact Or.inr ⟨m, R, hm1, by omega, by omega, le_rfl, htopR, Or.inr rfl⟩
      · exact Or.inr ⟨m, b', hm1, by omega, hb'1, by omega, htop', hEq'⟩
    · rintro (hA | ⟨m', b', hm'1, hm'2, hb'1, hb'2, htop', hEq'⟩)
      · exact Or.inr (Or.inl (Or.inl hA))
      · by_cases hmm' : m' = m
        · subst hmm'
          by_cases hb'R : b' = R
          · subst hb'R
            rcases hEq' with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr ⟨b', hb'1, by omega, htop', hEq'⟩))
        · exact Or.inr (Or.inl (Or.inr ⟨m', b', hm'1, by omega, hb'1, hb'2, htop', hEq'⟩))
  · intro i hi1 hi2
    by_cases h1 : i ≤ n0 + 2 * k
    · exact hnok i hi1 h1
    · have hi_eq : i = n0 + 2 * k + 1 := by omega
      subst hi_eq
      simp only [Nat.add_sub_cancel, hak, hstepR.1]
      have := nat_sq_gap hm1
      split_ifs <;> omega
  · intro i hi1 hi2
    by_cases h1 : i ≤ n0 + 2 * k
    · exact hmaxk i hi1 h1
    · have hi_eq : i = n0 + 2 * k + 1 := by omega
      subst hi_eq
      rw [hstepR.1]
      have := nat_sq_gap (by omega : R < 2 * R + L - 1)
      omega

/-- Predicate for `used` at `peak_{k+1}` (after Sweep-Up + `R → R'`, before Sweep-Down). -/
def UsedDown (L R R' : ℕ) (low_next : ℕ → ℕ) (b : ℕ) (x : ℕ) : Prop :=
  (1 ≤ x ∧ x ≤ R * R - L) ∨
  (∃ m', R < m' ∧ m' < b ∧ m' * m' - R' ≤ x ∧ x ≤ m' * m' - low_next m') ∨
  (∃ m', b ≤ m' ∧ m' ≤ R' ∧ m' * m' - (b - 1) ≤ x ∧ x ≤ m' * m' - low_next m')

/-- Full Sweep-Up from `change_k` (`root = R`) to `peak_{k+1}` (`root = R'`). -/
lemma sweepUp_phase {L R n0 : ℕ} {low : ℕ → ℕ} {used0 : Finset ℕ}
    (h : PhaseHyp L R low)
    (hst0 : state n0 = (R, used0))
    (hused0 : ∀ x, x ∈ used0 ↔ UsedAt L R low x)
    (ha0 : a n0 = R * R - R) :
    let R' := 2 * R + L - 1
    let low_next := nextLow L R low
    let n_peak := 2 * (R * R - L) - n0 + 1
    ∃ usedP : Finset ℕ,
      n0 < n_peak ∧
      state n_peak = (R', usedP) ∧
      (∀ x, x ∈ usedP ↔ UsedDown L R R' low_next (R + 1) x) ∧
      a n_peak = R' * R' - R ∧
      (∀ i, n0 < i → i ≤ n_peak → a (i - 1) ≠ a i + 1) ∧
      (∀ i, n0 < i → i < n_peak → a i < R' * R' - R) := by
  intro R' low_next n_peak
  have hL := h.hL
  have hR := h.hR
  have hR_lt := h.hR_lt
  have hnext : PhaseHyp R R' low_next := h.nextLow_next
  have hnext_gt : ∀ {m}, R < m → m < R' → L < low_next m ∧ low_next m ≤ R := h.nextLow_gt
  have hnext_iff : ∀ {m b}, R < m → m < R' → L < b → b ≤ R → (low_next m ≤ b ↔ m < gapTop low b) :=
    h.nextLow_iff
  -- Induction on `t` from `0` to `R' - (R + 1)` advancing `m = R + 1 + t`.
  let upLen (t : ℕ) : ℕ :=
    ∑ j ∈ Finset.range t, (2 * (R - low_next (R + 1 + j) + 1))
  have houter : ∀ t ≤ R' - (R + 1),
      ∃ usedt : Finset ℕ,
        state (n0 + upLen t) = (R, usedt) ∧
        (∀ x, x ∈ usedt ↔ UsedUp L R low (R + 1 + t) x) ∧
        a (n0 + upLen t) = (if t = 0 then R * R - R else R * R - (R + t)) ∧
        (∀ i, n0 < i → i ≤ n0 + upLen t → a (i - 1) ≠ a i + 1) ∧
        (∀ i, n0 < i → i ≤ n0 + upLen t → a i < R' * R' - R) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨used0, by simpa [upLen] using hst0, ?_, by simpa [upLen] using ha0,
        fun i hi1 hi2 => by simp [upLen] at hi2; omega,
        fun i hi1 hi2 => by simp [upLen] at hi2; omega⟩
      intro x
      rw [hused0]
      unfold UsedUp
      constructor
      · exact Or.inl
      · rintro (hA | ⟨m', _, hm'1, hm'2, _⟩)
        · exact hA
        · omega
    | succ t ih =>
      rcases ih (by omega) with ⟨usedt, hstt, husedt, hat, hno, hmax⟩
      let m := R + 1 + t
      have hm1 : R < m := by omega
      have hm2 : m < R' := by omega
      -- Step 0 of iteration `m`: `R → m` using `m * m - R`.
      have hm_sq : R < m * m := by
        have := nat_sq_mul_ge (by omega : 4 ≤ m); omega
      have hnot0 : m * m - R ∉ usedt := by
        rw [husedt]
        exact h.usedUp_not_sq_sub hm1 (by omega) le_rfl
      have hmin0 : ∀ j < m, R < j * j → j * j - R ∈ usedt := by
        intro j hjm hjR
        rw [husedt]
        by_cases hjL : j ≤ L
        · left
          refine UsedAt.le_L_mem h (by omega) ?_
          have : j * j ≤ L * L := Nat.mul_le_mul hjL hjL
          have := h.hlow_L.2
          omega
        · by_cases hjR' : j ≤ R
          · left
            refine UsedAt.block_mem h (by omega) hjR' le_rfl ?_
            have := h.low_le (by omega) hjR'
            omega
          · right
            have htopR : j < gapTop low R := by rw [h.gapTop_last]; omega
            exact ⟨j, R, by omega, hjm, by omega, le_rfl, htopR, Or.inr rfl⟩
      have hstep0 := step_eq hstt hm_sq hnot0 hmin0
      have hused_mid : ∀ x, x ∈ insert (m * m - R) usedt ↔ UsedUpMid L R low m (low_next m) x := by
        intro x
        rw [Finset.mem_insert, husedt]
        unfold UsedUpMid
        constructor
        · rintro (rfl | hup)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl hup
        · rintro (hup | rfl | ⟨b', hb'1, hb'2, htop', _⟩)
          · exact Or.inr hup
          · exact Or.inl rfl
          · have hleR : low_next m ≤ R := (hnext_gt hm1 hm2).2
            have := (hnext_iff hm1 hm2 hb'1 (by omega)).mpr htop'
            omega
      have hinner := sweepUp_inner h hm1 hm2 hstep0.2 hused_mid hstep0.1
      rcases hinner with ⟨used1, hst1, hused1, ha1, hno1, hmax1⟩
      have hlen_eq : upLen (t + 1) = upLen t + 1 + 2 * (R - nextLow L R low m) + 1 := by
        dsimp only [upLen, low_next, m]
        rw [Finset.sum_range_succ]
        have := (hnext_gt hm1 hm2).2
        dsimp only [low_next, m] at this
        omega
      refine ⟨used1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlen_eq]; simpa only [Nat.add_assoc] using hst1
      · simpa only [show R + 1 + (t + 1) = m + 1 by omega] using hused1
      · rw [hlen_eq, if_neg (by omega)]
        simpa only [Nat.add_assoc, show R + (t + 1) = m by omega] using ha1
      · intro i hi1 hi2
        by_cases h1 : i ≤ n0 + upLen t
        · exact hno i hi1 h1
        · by_cases h2 : i = n0 + upLen t + 1
          · subst h2
            simp only [Nat.add_sub_cancel, hat, hstep0.1]
            have := nat_sq_gap hm1
            split_ifs <;> omega
          · exact hno1 i (by omega) (by rw [hlen_eq] at hi2; omega)
      · intro i hi1 hi2
        by_cases h1 : i ≤ n0 + upLen t
        · exact hmax i hi1 h1
        · by_cases h2 : i = n0 + upLen t + 1
          · subst h2
            rw [hstep0.1]
            have := nat_sq_gap hm2
            omega
          · exact hmax1 i (by omega) (by rw [hlen_eq] at hi2; omega)
  -- Specialize at `t = R' - (R + 1)` and take the final Peak step `R → R'`.
  let T := R' - (R + 1)
  have hTR : R + 1 + T = R' := by omega
  rcases houter T le_rfl with ⟨usedT, hstT, husedT, haT, hnoT, hmaxT⟩
  rw [hTR] at husedT
  -- Peak step `R → R'` using `R' * R' - R`.
  have hR'_sq : R < R' * R' := by
    have := nat_sq_mul_ge (by omega : 4 ≤ R'); omega
  have hnotP : R' * R' - R ∉ usedT := by
    rw [husedT]
    exact h.usedUp_not_sq_sub (by omega) (by omega) le_rfl
  have hminP : ∀ j < R', R < j * j → j * j - R ∈ usedT := by
    intro j hjR' hjR
    rw [husedT]
    by_cases hjL : j ≤ L
    · left
      refine UsedAt.le_L_mem h (by omega) ?_
      have : j * j ≤ L * L := Nat.mul_le_mul hjL hjL
      have := h.hlow_L.2
      omega
    · by_cases hjR1 : j ≤ R
      · left
        refine UsedAt.block_mem h (by omega) hjR1 le_rfl ?_
        have := h.low_le (by omega) hjR1
        omega
      · right
        have htopR : j < gapTop low R := by rw [h.gapTop_last]; omega
        exact ⟨j, R, by omega, hjR', by omega, le_rfl, htopR, Or.inr rfl⟩
  have hstepP := step_eq hstT hR'_sq hnotP hminP
  -- Show the resulting used set equals `UsedDown L R R' low_next (R + 1)`.
  have husedP : ∀ x, x ∈ insert (R' * R' - R) usedT ↔ UsedDown L R R' low_next (R + 1) x := by
    intro x
    rw [Finset.mem_insert, husedT]
    unfold UsedUp UsedDown
    constructor
    · rintro (rfl | hA | ⟨m', b', hm'1, hm'2, hb'1, hb'2, htop', hEq'⟩)
      · right; right
        refine ⟨R', by omega, le_rfl, le_rfl, ?_⟩
        rw [hnext.hlow_R]
      · left; exact ⟨hA.1, hA.2.1⟩
      · rcases hEq' with rfl | rfl
        · left
          have : b' * b' ≤ R * R := Nat.mul_le_mul hb'2 hb'2
          have hlowb1 := h.low_le (by omega) (by omega : b' - 1 ≤ R)
          have hpsq := nat_pred_sq (by omega : 1 ≤ b')
          have hbsq := nat_sq_mul_ge (by omega : 4 ≤ b')
          have hpsq1 := nat_sq_mul_ge (by omega : 3 ≤ b' - 1)
          unfold gapTop at htop'
          omega
        · right; right
          have hlb : low_next m' ≤ b' := (hnext_iff hm'1 hm'2 hb'1 hb'2).mpr htop'
          exact ⟨m', by omega, by omega, by simp only [Nat.add_sub_cancel]; omega, by omega⟩
    · rintro (⟨hx1, hx2⟩ | ⟨m', hm'1, hm'2, _⟩ | ⟨m', hm'1, hm'2, hxlo, hxhi⟩)
      · right
        have hfullR : gapTop low R ≤ R' := by rw [h.gapTop_last]
        have hx2' : x ≤ R * R - low R := by rw [h.hlow_R]; exact hx2
        exact h.usedUp_below_all_mem (by omega) le_rfl (by omega) le_rfl hfullR hx1 hx2'
      · omega
      · simp only [Nat.add_sub_cancel] at hxlo
        by_cases hm'R' : m' = R'
        · subst hm'R'
          rw [hnext.hlow_R] at hxhi
          left; omega
        · right; right
          have hm'lt : m' < R' := by omega
          have hm'_sq : R < m' * m' := by
            have := nat_sq_mul_ge (by omega : 4 ≤ m'); omega
          have hb_ge : low_next m' ≤ m' * m' - x := by omega
          have hb_le : m' * m' - x ≤ R := by omega
          have hlb := hnext_gt (by omega : R < m') hm'lt
          have htop : m' < gapTop low (m' * m' - x) :=
            (hnext_iff (by omega) hm'lt (by omega) hb_le).mp hb_ge
          refine ⟨m', m' * m' - x, by omega, hm'lt, by omega, hb_le, htop, Or.inr ?_⟩
          omega
  -- Compute `n0 + upLen T + 1 = n_peak` by double-counting the gap set `Icc 1 (R² - L) \ used0`!
  have hn_peak_eq : n0 + upLen T + 1 = n_peak := by
    let GapSet : Finset ℕ := (Finset.Icc 1 (R * R - L)) \ used0
    have hsub0 : used0 ⊆ Finset.Icc 1 (R * R - L) := by
      intro x hx
      rw [hused0] at hx
      exact Finset.mem_Icc.mpr ⟨hx.1, hx.2.1⟩
    have hcard0 : used0.card = n0 := by
      have := state_card n0; rw [hst0] at this; exact this
    have hGap_card' : GapSet.card = (R * R - L) - n0 := by
      rw [Finset.card_sdiff_of_subset hsub0, Nat.card_Icc, hcard0]
      omega
    have hsum_eq : ∑ j ∈ Finset.range T, (R - low_next (R + 1 + j) + 1) = GapSet.card := by
      let Pairs : Finset (Σ _ : ℕ, ℕ) :=
        (Finset.range T).sigma (fun j => Finset.Icc (low_next (R + 1 + j)) R)
      have hcardP : Pairs.card = ∑ j ∈ Finset.range T, (R - low_next (R + 1 + j) + 1) := by
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < T := Finset.mem_range.mp hj
        have hgt := hnext_gt (by omega : R < R + 1 + j) (by omega)
        rw [Nat.card_Icc]
        omega
      rw [← hcardP]
      refine Finset.card_bij (fun p _ => p.2 * p.2 - (R + 1 + p.1)) ?_ ?_ ?_
      · rintro ⟨j, b⟩ hp
        dsimp only
        simp only [Pairs, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
        rcases hp with ⟨hj', hb1, hb2⟩
        have hm1 : R < R + 1 + j := by omega
        have hm2 : R + 1 + j < R' := by omega
        have hlb := hnext_gt hm1 hm2
        have htop : R + 1 + j < gapTop low b :=
          (hnext_iff hm1 hm2 (by omega) hb2).mp hb1
        have hlowb1 := h.low_le (by omega) (by omega : b - 1 ≤ R)
        have hpsq := nat_pred_sq (by omega : 1 ≤ b)
        have hpsq1 := nat_sq_mul_ge (by omega : 3 ≤ b - 1)
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · unfold gapTop at htop; omega
        · have : b * b ≤ R * R := Nat.mul_le_mul hb2 hb2
          omega
        · rw [hused0]
          intro hA
          have hgt : (b - 1) * (b - 1) - low (b - 1) < b * b - (R + 1 + j) := by
            unfold gapTop at htop; omega
          rcases hA.2.2 b (by omega) hb2 with h1 | h2 <;> omega
      · rintro ⟨j₁, b₁⟩ hp₁ ⟨j₂, b₂⟩ hp₂ heq
        dsimp only at heq
        simp only [Pairs, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp₁ hp₂
        rcases hp₁ with ⟨hj₁, hb1_1, hb1_2⟩
        rcases hp₂ with ⟨hj₂, hb2_1, hb2_2⟩
        have hm1_1 : R < R + 1 + j₁ := by omega
        have hm1_2 : R + 1 + j₁ < R' := by omega
        have hm2_1 : R < R + 1 + j₂ := by omega
        have hm2_2 : R + 1 + j₂ < R' := by omega
        have hlb1 := hnext_gt hm1_1 hm1_2
        have hlb2 := hnext_gt hm2_1 hm2_2
        have htop1 := (hnext_iff hm1_1 hm1_2 (by omega) hb1_2).mp hb1_1
        have htop2 := (hnext_iff hm2_1 hm2_2 (by omega) hb2_2).mp hb2_1
        have hpsq1 := nat_pred_sq (by omega : 1 ≤ b₁)
        have hpsq2 := nat_pred_sq (by omega : 1 ≤ b₂)
        have hbsq1 := nat_sq_mul_ge (by omega : 4 ≤ b₁)
        have hbsq2 := nat_sq_mul_ge (by omega : 4 ≤ b₂)
        have hlow1' := h.low_le (by omega) (by omega : b₁ - 1 ≤ R)
        have hlow2' := h.low_le (by omega) (by omega : b₂ - 1 ≤ R)
        have hgt1 : (b₁ - 1) * (b₁ - 1) - low (b₁ - 1) < b₁ * b₁ - (R + 1 + j₁) := by
          unfold gapTop at htop1; omega
        have hgt2 : (b₂ - 1) * (b₂ - 1) - low (b₂ - 1) < b₂ * b₂ - (R + 1 + j₂) := by
          unfold gapTop at htop2; omega
        have hbb : b₁ = b₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmono := h.sq_sub_low_mono (by omega) (by omega : b₁ ≤ b₂ - 1) (by omega)
            have hlow1 := h.low_le (by omega) hb1_2
            omega
          · have hmono := h.sq_sub_low_mono (by omega) (by omega : b₂ ≤ b₁ - 1) (by omega)
            have hlow2 := h.low_le (by omega) hb2_2
            omega
        subst hbb
        unfold gapTop at htop1 htop2
        have hjeq : j₁ = j₂ := by omega
        subst hjeq
        rfl
      · intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxIcc, hxnot⟩
        rcases Finset.mem_Icc.mp hxIcc with ⟨hx1, hx2⟩
        rw [hused0] at hxnot
        have hex : ∃ b, L < b ∧ b ≤ R ∧ (b - 1) * (b - 1) - low (b - 1) < x ∧ x < b * b - R := by
          by_contra hnone; push Not at hnone; apply hxnot
          refine ⟨hx1, hx2, fun b hb1 hb2 => ?_⟩
          by_cases hle : x ≤ (b - 1) * (b - 1) - low (b - 1)
          · exact Or.inl hle
          · exact Or.inr (hnone b hb1 hb2 (by omega))
        rcases hex with ⟨b, hb1, hb2, hxlo, hxhi⟩
        let m := b * b - x
        have hm1 : R < m := by omega
        have hpsq := nat_pred_sq (by omega : 1 ≤ b)
        have hlowb1 := h.low_le (by omega) (by omega : b - 1 ≤ R)
        have hbsq := nat_sq_mul_ge (by omega : 4 ≤ b)
        have htop : m < gapTop low b := by
          unfold gapTop; omega
        have hm2 : m < R' := by
          have hle : gapTop low b ≤ gapTop low R := by
            rcases eq_or_lt_of_le hb2 with rfl | hlt
            · exact le_rfl
            · exact le_of_lt (h.gapTop_strictMono hb1 hlt le_rfl)
          rw [h.gapTop_last] at hle
          omega
        have hbl : low_next m ≤ b := (hnext_iff hm1 hm2 hb1 hb2).mpr htop
        refine ⟨⟨m - (R + 1), b⟩, ?_, ?_⟩
        · simp only [Pairs, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
          refine ⟨by omega, ?_, hb2⟩
          simpa only [show R + 1 + (m - (R + 1)) = m by omega] using hbl
        · dsimp only
          have : R + 1 + (m - (R + 1)) = m := by omega
          rw [this]
          omega
    have hup_eq : upLen T = 2 * GapSet.card := by
      rw [← hsum_eq]
      dsimp only [upLen]
      rw [Finset.mul_sum]
    have hle_n0 : n0 ≤ R * R - L := by
      have := Finset.card_le_card hsub0
      rw [hcard0, Nat.card_Icc] at this
      omega
    omega
  refine ⟨insert (R' * R' - R) usedT, ?_, ?_, husedP, ?_, ?_, ?_⟩
  · omega
  · rw [← hn_peak_eq]; exact hstepP.2
  · rw [← hn_peak_eq]; exact hstepP.1
  · intro i hi1 hi2
    rw [← hn_peak_eq] at hi2
    by_cases h1 : i ≤ n0 + upLen T
    · exact hnoT i hi1 h1
    · have hi_eq : i = n0 + upLen T + 1 := by omega
      subst hi_eq
      simp only [Nat.add_sub_cancel, haT, hstepP.1]
      have := nat_sq_gap (by omega : R < R')
      split_ifs <;> omega
  · intro i hi1 hi2
    rw [← hn_peak_eq] at hi2
    exact hmaxT i hi1 (by omega)

/-- Predicate for `used` inside Sweep-Down iteration `b`, after `R' → b`, `b → b`, and `m' < m` (`root = b`). -/
def UsedDownMid (L R R' : ℕ) (low_next : ℕ → ℕ) (b m : ℕ) (x : ℕ) : Prop :=
  UsedDown L R R' low_next b x ∨
  x = b * b - R' ∨
  x = b * b - b ∨
  ∃ m', b < m' ∧ m' < m ∧ (x = m' * m' - b ∨ x = b * b - m')

/-- One Sweep-Down iteration for fixed `b ∈ (R, R')`, advancing from `root = R'` back to `root = R'`. -/
lemma sweepDown_iter {L R : ℕ} {low : ℕ → ℕ} (h : PhaseHyp L R low)
    {b : ℕ} (hb1 : R < b) (hb2 : b < 2 * R + L - 1)
    {n0 : ℕ} {used0 : Finset ℕ}
    (hst0 : state n0 = (2 * R + L - 1, used0))
    (hused0 : ∀ x, x ∈ used0 ↔ UsedDown L R (2 * R + L - 1) (nextLow L R low) b x)
    (ha0 : a n0 = (2 * R + L - 1) * (2 * R + L - 1) - (b - 1)) :
    let R' := 2 * R + L - 1
    let low_next := nextLow L R low
    let k := R' - b
    ∃ used1 : Finset ℕ,
      state (n0 + 2 * k + 1) = (R', used1) ∧
      (∀ x, x ∈ used1 ↔ UsedDown L R R' low_next (b + 1) x) ∧
      a (n0 + 2 * k + 1) = R' * R' - b ∧
      (∀ i, n0 < i → i ≤ n0 + 2 * k + 1 → a (i - 1) ≠ a i + 1) ∧
      (∀ i, n0 < i → i ≤ n0 + 2 * k + 1 → a i < R' * R' - R) := by
  intro R' low_next k
  have hL := h.hL
  have hR := h.hR
  have hb2' : b < R' := hb2
  have hnext : PhaseHyp R R' low_next := h.nextLow_next
  have hlowR : low_next R = L := by dsimp only [low_next]; unfold nextLow; simp
  have hlow_b : low_next b ≤ R := hnext.low_le (by omega) (by omega)
  have hlow_b1 : low_next (b - 1) ≤ R := hnext.low_le (by omega) (by omega)
  -- Helper: any value in `( (b-1)² - low_next(b-1), b² - (b-1) )` is NOT in `UsedDown ... b`.
  have hnot_down : ∀ y, (b - 1) * (b - 1) - low_next (b - 1) < y → y < b * b - (b - 1) →
      ¬ UsedDown L R R' low_next b y := by
    intro y hylo hyhi hy
    rcases hy with ⟨_, hy2⟩ | ⟨m', hm'1, hm'2, _, hym'2⟩ | ⟨m', hm'1, hm'2, hym'1, _⟩
    · have h1 := hnext.sq_sub_low_mono le_rfl (by omega : R ≤ b - 1) (by omega)
      rw [hlowR] at h1
      omega
    · have h1 := hnext.sq_sub_low_mono (by omega) (by omega : m' ≤ b - 1) (by omega)
      omega
    · by_cases hm'b : m' = b
      · subst m'; omega
      · have := nat_sq_gap (by omega : b < m')
        omega
  -- Helper: for any `m ∈ (b, R']`, `m * m - b` is NOT in `UsedDown ... b`.
  have hnot_down_m : ∀ m, b < m → m ≤ R' → ¬ UsedDown L R R' low_next b (m * m - b) := by
    intro m hm1 hm2 hm
    rcases hm with ⟨_, h1⟩ | ⟨m', hm'1, hm'2, _, h2⟩ | ⟨m', hm'1, hm'2, h1, h2⟩
    · have := nat_sq_gap (by omega : R < m)
      omega
    · have hgap1 := nat_sq_gap (by omega : m' < b)
      have hgap2 := nat_sq_gap hm1
      omega
    · rcases lt_trichotomy m' m with hlt | rfl | hgt
      · have := nat_sq_gap hlt
        omega
      · have := nat_sq_mul_ge (by omega : 7 ≤ m')
        omega
      · have := nat_sq_gap hgt
        omega
  -- Helper: for any `j < b`, `j * j - v` (`v ∈ [b, R']`) IS in `UsedDown ... b` whenever `v < j * j`.
  have hmem_below : ∀ j v, j < b → b ≤ v → v ≤ R' → v < j * j → UsedDown L R R' low_next b (j * j - v) := by
    intro j v hjb hvb hvR' hvj
    by_cases hjR : j ≤ R
    · left
      have : j * j ≤ R * R := Nat.mul_le_mul hjR hjR
      omega
    · right; left
      have hlowj := hnext.low_le (by omega) (by omega : j ≤ R')
      exact ⟨j, by omega, hjb, by omega, by omega⟩
  -- Step 1: `R' → b` using `b * b - R'`.
  have hgt_b : (b - 1) * (b - 1) - low_next (b - 1) < b * b - R' := by
    have hpsq := nat_pred_sq (by omega : 1 ≤ b)
    have hmono := hnext.hlow_mono le_rfl (by omega : R ≤ b - 1) (by omega)
    have hbsq := nat_sq_mul_ge (by omega : 7 ≤ b)
    rw [hlowR] at hmono
    omega
  have hb_sq_R' : R' < b * b := by
    have := nat_sq_mul_ge (by omega : 7 ≤ b); omega
  have hnot1 : b * b - R' ∉ used0 := by
    rw [hused0]
    exact hnot_down (b * b - R') hgt_b (by omega)
  have hmin1 : ∀ j < b, R' < j * j → j * j - R' ∈ used0 := by
    intro j hjb hjR'
    rw [hused0]
    exact hmem_below j R' hjb (by omega) le_rfl hjR'
  have hstep1 := step_eq hst0 hb_sq_R' hnot1 hmin1
  -- Step 2: `b → b` using `b * b - b`.
  have hb_sq_b : b < b * b := by
    have := nat_sq_mul_ge (by omega : 7 ≤ b); omega
  have hnot2 : b * b - b ∉ insert (b * b - R') used0 := by
    rw [Finset.mem_insert, hused0]
    rintro (hEq | hy)
    · omega
    · exact hnot_down (b * b - b) (by omega) (by omega) hy
  have hmin2 : ∀ j < b, b < j * j → j * j - b ∈ insert (b * b - R') used0 := by
    intro j hjb hjb'
    rw [Finset.mem_insert, hused0]
    exact Or.inr (hmem_below j b hjb le_rfl (by omega) hjb')
  have hstep2 := step_eq hstep1.2 hb_sq_b hnot2 hmin2
  -- Inner loop: `t` from `0` to `k - 1 = R' - b - 1`, processing `m = b + 1 + t < R'` in pairs `(b → m, m → b)`.
  have hinner : ∀ t ≤ k - 1,
      ∃ usedt : Finset ℕ,
        state (n0 + 2 + 2 * t) = (b, usedt) ∧
        (∀ x, x ∈ usedt ↔ UsedDownMid L R R' low_next b (b + 1 + t) x) ∧
        a (n0 + 2 + 2 * t) = (if t = 0 then b * b - b else b * b - (b + t)) ∧
        (∀ i, n0 + 2 < i → i ≤ n0 + 2 + 2 * t → a (i - 1) ≠ a i + 1) ∧
        (∀ i, n0 + 2 < i → i ≤ n0 + 2 + 2 * t → a i < R' * R' - R) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨insert (b * b - b) (insert (b * b - R') used0), hstep2.2, ?_,
        by simpa using hstep2.1, fun i h1 h2 => by omega, fun i h1 h2 => by omega⟩
      intro x
      rw [Finset.mem_insert, Finset.mem_insert, hused0]
      unfold UsedDownMid
      constructor
      · rintro (rfl | rfl | hd)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hd
      · rintro (hd | rfl | rfl | ⟨m', hm'1, hm'2, _⟩)
        · exact Or.inr (Or.inr hd)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · omega
    | succ t ih =>
      rcases ih (by omega) with ⟨usedt, hstt, husedt, hat, hno, hmax⟩
      let m := b + 1 + t
      have hm1 : b < m := by omega
      have hm2 : m < R' := by omega
      -- Step A: `b → m` using `m * m - b`.
      have hm_sq_b : b < m * m := by
        have := nat_sq_mul_ge (by omega : 7 ≤ m); omega
      have hnotA : m * m - b ∉ usedt := by
        rw [husedt]
        rintro (hd | hEq | hEq | ⟨m', hm'1, hm'2, hEq'⟩)
        · exact hnot_down_m m hm1 (by omega) hd
        · have := nat_sq_gap hm1; omega
        · have := nat_sq_gap hm1; omega
        · rcases hEq' with hEq' | hEq'
          · have : m' * m' < m * m := Nat.mul_lt_mul_of_lt_of_lt hm'2 hm'2
            omega
          · have := nat_sq_gap hm1; omega
      have hminA : ∀ j < m, b < j * j → j * j - b ∈ usedt := by
        intro j hjm hjb
        rw [husedt]
        by_cases hjlt : j < b
        · exact Or.inl (hmem_below j b hjlt le_rfl (by omega) hjb)
        · by_cases hjeq : j = b
          · subst hjeq; exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, hjm, Or.inl rfl⟩))
      have hstepA := step_eq hstt hm_sq_b hnotA hminA
      -- Step B: `m → b` using `b * b - m`.
      have hb_sq_m : m < b * b := by
        have := nat_sq_mul_ge (by omega : 7 ≤ b); omega
      have hnotB : b * b - m ∉ insert (m * m - b) usedt := by
        rw [Finset.mem_insert, husedt]
        rintro (hEq | hd | hEq | hEq | ⟨m', hm'1, hm'2, hEq'⟩)
        · have := nat_sq_gap hm1; omega
        · exact hnot_down (b * b - m) (by omega) (by omega) hd
        · omega
        · omega
        · rcases hEq' with hEq' | hEq'
          · have := nat_sq_gap hm'1; omega
          · omega
      have hminB : ∀ j < b, m < j * j → j * j - m ∈ insert (m * m - b) usedt := by
        intro j hjb hjm
        rw [Finset.mem_insert, husedt]
        exact Or.inr (Or.inl (hmem_below j m hjb (by omega) (by omega) hjm))
      have hstepB := step_eq hstepA.2 hb_sq_m hnotB hminB
      refine ⟨insert (b * b - m) (insert (m * m - b) usedt), ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [Nat.mul_succ, Nat.add_assoc] using hstepB.2
      · intro x
        rw [Finset.mem_insert, Finset.mem_insert, husedt]
        unfold UsedDownMid
        constructor
        · rintro (rfl | rfl | hd | h1 | h2 | ⟨m', hm'1, hm'2, hEq'⟩)
          · exact Or.inr (Or.inr (Or.inr ⟨m, hm1, by omega, Or.inr rfl⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨m, hm1, by omega, Or.inl rfl⟩))
          · exact Or.inl hd
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Or.inl h2))
          · exact Or.inr (Or.inr (Or.inr ⟨m', hm'1, by omega, hEq'⟩))
        · rintro (hd | h1 | h2 | ⟨m', hm'1, hm'2, hEq'⟩)
          · exact Or.inr (Or.inr (Or.inl hd))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
          · by_cases hmm' : m' = m
            · subst hmm'
              rcases hEq' with rfl | rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m', hm'1, by omega, hEq'⟩))))
      · have heq : n0 + 2 + 2 * (t + 1) = n0 + 2 + 2 * t + 1 + 1 := by omega
        rw [heq, hstepB.1, if_neg (by omega)]
        congr 1; omega
      · intro i hi1 hi2
        by_cases h1 : i ≤ n0 + 2 + 2 * t
        · exact hno i hi1 h1
        · by_cases h2 : i = n0 + 2 + 2 * t + 1
          · subst h2
            simp only [Nat.add_sub_cancel, hat, hstepA.1]
            have := nat_sq_gap hm1
            split_ifs <;> omega
          · have hi_eq : i = n0 + 2 + 2 * t + 1 + 1 := by omega
            subst hi_eq
            simp only [Nat.add_sub_cancel, hstepA.1, hstepB.1]
            have := nat_sq_gap hm1
            omega
      · intro i hi1 hi2
        by_cases h1 : i ≤ n0 + 2 + 2 * t
        · exact hmax i hi1 h1
        · by_cases h2 : i = n0 + 2 + 2 * t + 1
          · subst h2
            rw [hstepA.1]
            have := nat_sq_gap hm2
            omega
          · have hi_eq : i = n0 + 2 + 2 * t + 1 + 1 := by omega
            subst hi_eq
            rw [hstepB.1]
            have := nat_sq_gap hb2'
            omega
  -- Final step of iteration `b`: `b → R'` using `R' * R' - b`.
  rcases hinner (k - 1) le_rfl with ⟨usedE, hstE, husedE, haE, hnoE, hmaxE⟩
  have hbk : b + 1 + (k - 1) = R' := by omega
  rw [hbk] at husedE
  have hR'_sq_b : b < R' * R' := by
    have := nat_sq_mul_ge (by omega : 7 ≤ R'); omega
  have hnotE : R' * R' - b ∉ usedE := by
    rw [husedE]
    rintro (hd | hEq | hEq | ⟨m', hm'1, hm'2, hEq'⟩)
    · exact hnot_down_m R' hb2' le_rfl hd
    · have := nat_sq_gap hb2'; omega
    · have := nat_sq_gap hb2'; omega
    · rcases hEq' with hEq' | hEq'
      · have : m' * m' < R' * R' := Nat.mul_lt_mul_of_lt_of_lt hm'2 hm'2
        omega
      · have := nat_sq_gap hb2'; omega
  have hminE : ∀ j < R', b < j * j → j * j - b ∈ usedE := by
    intro j hjR' hjb
    rw [husedE]
    by_cases hjlt : j < b
    · exact Or.inl (hmem_below j b hjlt le_rfl (by omega) hjb)
    · by_cases hjeq : j = b
      · subst hjeq; exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, hjR', Or.inl rfl⟩))
  have hstepE := step_eq hstE hR'_sq_b hnotE hminE
  have hidx_eq : n0 + 2 * k + 1 = n0 + 2 + 2 * (k - 1) + 1 := by omega
  refine ⟨insert (R' * R' - b) usedE, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hidx_eq]; exact hstepE.2
  · intro x
    rw [Finset.mem_insert, husedE]
    unfold UsedDownMid UsedDown
    constructor
    · rintro (rfl | (h1 | ⟨m', hm'1, hm'2, hx1, hx2⟩ | ⟨m', hm'1, hm'2, hx1, hx2⟩) |
        rfl | rfl | ⟨m', hm'1, hm'2, hEq'⟩)
      · right; right
        refine ⟨R', by omega, le_rfl, by simp only [Nat.add_sub_cancel]; exact le_rfl, ?_⟩
        rw [hnext.hlow_R]; omega
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨m', hm'1, by omega, hx1, hx2⟩)
      · by_cases hm'b : m' = b
        · subst m'
          exact Or.inr (Or.inl ⟨b, hb1, by omega, by omega, hx2⟩)
        · exact Or.inr (Or.inr ⟨m', by omega, hm'2, by simp only [Nat.add_sub_cancel]; omega, hx2⟩)
      · exact Or.inr (Or.inl ⟨b, hb1, by omega, le_rfl, by omega⟩)
      · exact Or.inr (Or.inl ⟨b, hb1, by omega, by omega, by omega⟩)
      · rcases hEq' with rfl | rfl
        · right; right
          have hlowm' := hnext.low_le (by omega) (by omega : m' ≤ R')
          exact ⟨m', by omega, by omega, by simp only [Nat.add_sub_cancel]; exact le_rfl, by omega⟩
        · exact Or.inr (Or.inl ⟨b, hb1, by omega, by omega, by omega⟩)
    · rintro (h1 | ⟨m', hm'1, hm'2, hx1, hx2⟩ | ⟨m', hm'1, hm'2, hx1, hx2⟩)
      · exact Or.inr (Or.inl (Or.inl h1))
      · by_cases hm'b : m' = b
        · subst m'
          by_cases hhi : b * b - (b - 1) ≤ x
          · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨b, le_rfl, by omega, hhi, hx2⟩)))
          · by_cases heq1 : x = b * b - R'
            · exact Or.inr (Or.inr (Or.inl heq1))
            · by_cases heq2 : x = b * b - b
              · exact Or.inr (Or.inr (Or.inr (Or.inl heq2)))
              · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨b * b - x, ?_, ?_, Or.inr ?_⟩))) <;> omega
        · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨m', hm'1, by omega, hx1, hx2⟩)))
      · simp only [Nat.add_sub_cancel] at hx1
        by_cases hlo : x = m' * m' - b
        · by_cases hm'R' : m' = R'
          · subst m'; exact Or.inl hlo
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m', by omega, by omega, Or.inl hlo⟩)))
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨m', by omega, hm'2, by omega, hx2⟩)))
  · rw [hidx_eq]; exact hstepE.1
  · intro i hi1 hi2
    by_cases h1 : i = n0 + 1
    · subst h1
      have ha0' : a n0 = R' * R' - (b - 1) := ha0
      simp only [Nat.add_sub_cancel, ha0', hstep1.1]
      have := nat_sq_gap hb2'
      omega
    · by_cases h2 : i = n0 + 2
      · subst h2
        have : n0 + 2 - 1 = n0 + 1 := by omega
        rw [this, hstep1.1, hstep2.1]
        omega
      · by_cases h3 : i ≤ n0 + 2 + 2 * (k - 1)
        · exact hnoE i (by omega) h3
        · have hi_eq : i = n0 + 2 + 2 * (k - 1) + 1 := by omega
          subst hi_eq
          simp only [Nat.add_sub_cancel, haE, hstepE.1]
          have := nat_sq_gap hb2'
          split_ifs <;> omega
  · intro i hi1 hi2
    by_cases h1 : i = n0 + 1
    · subst h1; rw [hstep1.1]; have := nat_sq_gap hb2'; omega
    · by_cases h2 : i = n0 + 2
      · subst h2; rw [hstep2.1]; have := nat_sq_gap hb2'; omega
      · by_cases h3 : i ≤ n0 + 2 + 2 * (k - 1)
        · exact hmaxE i (by omega) h3
        · have hi_eq : i = n0 + 2 + 2 * (k - 1) + 1 := by omega
          subst hi_eq
          rw [hstepE.1]
          omega

/-- Full Sweep-Down from `peak_{k+1}` (`root = R'`) to `change_{k+1}` (`root = R'`). -/
lemma sweepDown_phase {L R nP : ℕ} {low : ℕ → ℕ} {usedP : Finset ℕ}
    (h : PhaseHyp L R low)
    (hstP : state nP = (2 * R + L - 1, usedP))
    (husedP : ∀ x, x ∈ usedP ↔ UsedDown L R (2 * R + L - 1) (nextLow L R low) (R + 1) x)
    (haP : a nP = (2 * R + L - 1) * (2 * R + L - 1) - R) :
    let R' := 2 * R + L - 1
    let low_next := nextLow L R low
    let n_next := nP + (R' - R) * (R' - R)
    ∃ used1 : Finset ℕ,
      state n_next = (R', used1) ∧
      (∀ x, x ∈ used1 ↔ UsedAt R R' low_next x) ∧
      a (n_next - 1) = R' * R' - R' + 1 ∧
      a n_next = R' * R' - R' ∧
      (∀ i, nP < i → i < n_next → a (i - 1) ≠ a i + 1) ∧
      (∀ i, nP < i → i < n_next → a i < R' * R' - R) := by
  intro R' low_next n_next
  have hL := h.hL
  have hR := h.hR
  have hnext : PhaseHyp R R' low_next := h.nextLow_next
  have hlowR : low_next R = L := by dsimp only [low_next]; unfold nextLow; simp
  let D := R' - R
  have hD_pos : 2 ≤ D := by omega
  let dnLen (t : ℕ) : ℕ := ∑ j ∈ Finset.range t, (2 * (D - 1 - j) + 1)
  have hloop : ∀ t ≤ D - 1,
      ∃ usedt : Finset ℕ,
        state (nP + dnLen t) = (R', usedt) ∧
        (∀ x, x ∈ usedt ↔ UsedDown L R R' low_next (R + 1 + t) x) ∧
        a (nP + dnLen t) = R' * R' - (R + t) ∧
        (∀ i, nP < i → i ≤ nP + dnLen t → a (i - 1) ≠ a i + 1) ∧
        (∀ i, nP < i → i ≤ nP + dnLen t → a i < R' * R' - R) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨usedP, by simpa [dnLen] using hstP, by simpa [dnLen] using husedP,
        by simpa [dnLen] using haP,
        fun i h1 h2 => by simp [dnLen] at h2; omega,
        fun i h1 h2 => by simp [dnLen] at h2; omega⟩
    | succ t ih =>
      rcases ih (by omega) with ⟨usedt, hstt, husedt, hat, hno, hmax⟩
      let b := R + 1 + t
      have hb1 : R < b := by omega
      have hb2 : b < R' := by omega
      have hat' : a (nP + dnLen t) = R' * R' - (b - 1) := by
        simpa only [show b - 1 = R + t by omega] using hat
      rcases sweepDown_iter h hb1 hb2 hstt husedt hat' with
        ⟨used1, hst1, hused1, ha1, hno1, hmax1⟩
      have hlen_eq : dnLen (t + 1) = dnLen t + 2 * (R' - b) + 1 := by
        dsimp only [dnLen]
        rw [Finset.sum_range_succ]
        have : D - 1 - t = R' - b := by omega
        omega
      refine ⟨used1, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hlen_eq]; simpa only [Nat.add_assoc] using hst1
      · simpa only [show R + 1 + (t + 1) = b + 1 by omega] using hused1
      · rw [hlen_eq, show R + (t + 1) = b by omega]; simpa only [Nat.add_assoc] using ha1
      · intro i hi1 hi2
        by_cases h1 : i ≤ nP + dnLen t
        · exact hno i hi1 h1
        · exact hno1 i (by omega) (by rw [hlen_eq] at hi2; omega)
      · intro i hi1 hi2
        by_cases h1 : i ≤ nP + dnLen t
        · exact hmax i hi1 h1
        · exact hmax1 i (by omega) (by rw [hlen_eq] at hi2; omega)
  -- Sum identity: `dnLen (D - 1) + 1 = D * D`.
  have hsum_sq : ∀ k, (∑ j ∈ Finset.range k, (2 * (k - j) + 1)) + 1 = (k + 1) * (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : ∑ j ∈ Finset.range (k + 1), (2 * (k + 1 - j) + 1) =
          (2 * (k + 1) + 1) + ∑ j ∈ Finset.range k, (2 * (k - j) + 1) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.add_sub_add_right]
        omega
      rw [hsplit]
      calc (2 * (k + 1) + 1) + ∑ j ∈ Finset.range k, (2 * (k - j) + 1) + 1
          = (2 * (k + 1) + 1) + ((∑ j ∈ Finset.range k, (2 * (k - j) + 1)) + 1) := by omega
        _ = (2 * (k + 1) + 1) + (k + 1) * (k + 1) := by rw [ih]
        _ = (k + 1 + 1) * (k + 1 + 1) := by ring
  have hdn_total : dnLen (D - 1) + 1 = D * D := by
    have h1 := hsum_sq (D - 1)
    have h2 : D - 1 + 1 = D := by omega
    rw [h2] at h1
    exact h1
  rcases hloop (D - 1) le_rfl with ⟨usedE, hstE, husedE, haE, hnoE, hmaxE⟩
  have hbE : R + 1 + (D - 1) = R' := by omega
  have hR'_sq : R' < R' * R' := by
    have := nat_sq_mul_ge (by omega : 7 ≤ R'); omega
  have haE' : a (nP + dnLen (D - 1)) = R' * R' - R' + 1 := by
    have h1 : R + (D - 1) = R' - 1 := by omega
    rw [h1] at haE
    omega
  rw [hbE] at husedE
  -- Final step `R' → R'` using `R' * R' - R'`.
  have hnotF : R' * R' - R' ∉ usedE := by
    rw [husedE]
    rintro (⟨_, h1⟩ | ⟨m', hm'1, hm'2, _, h2⟩ | ⟨m', hm'1, hm'2, h1, _⟩)
    · have := nat_sq_gap (by omega : R < R'); omega
    · have hle : m' * m' ≤ (R' - 1) * (R' - 1) := Nat.mul_le_mul (by omega) (by omega)
      have hpsq := nat_pred_sq (by omega : 1 ≤ R')
      omega
    · have : m' = R' := by omega
      subst this; omega
  have hminF : ∀ j < R', R' < j * j → j * j - R' ∈ usedE := by
    intro j hjR' hj_sq
    rw [husedE]
    by_cases hjR : j ≤ R
    · left
      have : j * j ≤ R * R := Nat.mul_le_mul hjR hjR
      omega
    · right; left
      have hlowj := hnext.low_le (by omega) (by omega : j ≤ R')
      exact ⟨j, by omega, hjR', le_rfl, by omega⟩
  have hstepF := step_eq hstE hR'_sq hnotF hminF
  have hn_eq : n_next = nP + dnLen (D - 1) + 1 := by
    dsimp only [n_next, D] at *; omega
  refine ⟨insert (R' * R' - R') usedE, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn_eq]; exact hstepF.2
  · intro x
    rw [Finset.mem_insert, husedE]
    unfold UsedDown UsedAt
    constructor
    · rintro (rfl | ⟨hx1, hx2⟩ | ⟨m', hm'1, hm'2, hx1, hx2⟩ | ⟨m', hm'1, hm'2, hx1, hx2⟩)
      · refine ⟨by omega, by omega, fun b hb1 hb2 => ?_⟩
        by_cases hbR' : b = R'
        · subst hbR'; right; exact le_rfl
        · right
          have : b * b ≤ R' * R' := Nat.mul_le_mul hb2 hb2
          omega
      · have := nat_sq_gap (by omega : R < R')
        refine ⟨hx1, by omega, fun b hb1 hb2 => ?_⟩
        left
        have h1 := hnext.sq_sub_low_mono le_rfl (by omega : R ≤ b - 1) (by omega)
        rw [hlowR] at h1
        omega
      · have hm'_sq : R' < m' * m' := by
          have := nat_sq_mul_ge (by omega : 7 ≤ m'); omega
        refine ⟨by omega, ?_, fun b hb1 hb2 => ?_⟩
        · have h1 := hnext.sq_sub_low_mono (by omega) (by omega : m' ≤ R') le_rfl
          rw [hnext.hlow_R] at h1
          omega
        · by_cases hbm' : b ≤ m'
          · right
            have : b * b ≤ m' * m' := Nat.mul_le_mul hbm' hbm'
            omega
          · left
            have h1 := hnext.sq_sub_low_mono (by omega) (by omega : m' ≤ b - 1) (by omega)
            omega
      · have hm'R' : m' = R' := by omega
        subst hm'R'
        rw [hnext.hlow_R] at hx2
        refine ⟨by omega, hx2, fun b hb1 hb2 => ?_⟩
        right
        have : b * b ≤ R' * R' := Nat.mul_le_mul hb2 hb2
        omega
    · rintro ⟨hx1, hx2, hnogap⟩
      by_cases hxR : x ≤ R * R - L
      · exact Or.inr (Or.inl ⟨hx1, hxR⟩)
      · -- Find the least `b ∈ (R, R']` with `x ≤ b * b - low_next b`.
        have hex : ∃ b, R < b ∧ b ≤ R' ∧ x ≤ b * b - low_next b :=
          ⟨R', by omega, le_rfl, by rw [hnext.hlow_R]; exact hx2⟩
        classical
        let b := Nat.find hex
        have hb : R < b ∧ b ≤ R' ∧ x ≤ b * b - low_next b := Nat.find_spec hex
        have hprev_lt : (b - 1) * (b - 1) - low_next (b - 1) < x := by
          by_cases hb1 : b = R + 1
          · rw [hb1]; simp only [Nat.add_sub_cancel, hlowR]; omega
          · by_contra hle
            push Not at hle
            have := Nat.find_min hex (by omega : b - 1 < b)
            exact this ⟨by omega, by omega, hle⟩
        have hx_ge : b * b - R' ≤ x := (hnogap b hb.1 hb.2.1).resolve_left (by omega)
        by_cases hbR' : b = R'
        · rw [hbR'] at hx_ge hb
          by_cases hEq : x = R' * R' - R'
          · exact Or.inl hEq
          · exact Or.inr (Or.inr (Or.inr ⟨R', le_rfl, le_rfl, by omega, hb.2.2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨b, hb.1, by omega, hx_ge, hb.2.2⟩))
  · rw [hn_eq]; simp only [Nat.add_sub_cancel]; exact haE'
  · rw [hn_eq]; exact hstepF.1
  · intro i hi1 hi2
    rw [hn_eq] at hi2
    exact hnoE i hi1 (by omega)
  · intro i hi1 hi2
    rw [hn_eq] at hi2
    exact hmaxE i hi1 (by omega)

/-! ## Section 4: Global Phase Sequences (`RSeq`, `changeSeq`, `peakSeq`) -/

/-- The root sequence at change landmarks (0-indexed: `2, 3, 6, 14, 33, 79, ...`). -/
def RSeq : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 6
  | n + 3 => 2 * RSeq (n + 2) + RSeq (n + 1) - 1

/-- The 0-indexed sequence of change indices (`3, 5, 19, 112, 630, ...`). -/
def changeSeq : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | 2 => 19
  | n + 3 =>
      (2 * (RSeq (n + 2) * RSeq (n + 2) - RSeq (n + 1)) - changeSeq (n + 2) + 1) +
        (RSeq (n + 3) - RSeq (n + 2)) * (RSeq (n + 3) - RSeq (n + 2))

/-- The 0-indexed sequence of peak indices (`2, 4, 10, 48, 269, ...`). -/
def peakSeq : ℕ → ℕ
  | 0 => 2
  | 1 => 4
  | 2 => 10
  | n + 3 => 2 * (RSeq (n + 2) * RSeq (n + 2) - RSeq (n + 1)) - changeSeq (n + 2) + 1

/-- The recursive gap profile at `changeSeq (n + 2)` (`n = 0` corresponds to `change 2 = 19`). -/
noncomputable def lowSeq : ℕ → (ℕ → ℕ)
  | 0 => fun b => if b ≤ 3 then 2 else 3
  | n + 1 => nextLow (RSeq (n + 1)) (RSeq (n + 2)) (lowSeq n)

lemma phaseHyp_lowSeq (k : ℕ) : PhaseHyp (RSeq (k + 1)) (RSeq (k + 2)) (lowSeq k) := by
  induction k with
  | zero =>
    refine ⟨by decide, by decide, ⟨by decide, by decide⟩, by decide, ?_, by decide, by decide⟩
    intro i j hi hij hj
    dsimp only [lowSeq]
    split_ifs <;> omega
  | succ k ih =>
    simpa only [RSeq, lowSeq] using ih.nextLow_next

lemma phase_state_inv (k : ℕ) :
    ∃ used : Finset ℕ,
      state (changeSeq (k + 2)) = (RSeq (k + 2), used) ∧
      (∀ x, x ∈ used ↔ UsedAt (RSeq (k + 1)) (RSeq (k + 2)) (lowSeq k) x) ∧
      a (changeSeq (k + 2) - 1) = RSeq (k + 2) * RSeq (k + 2) - RSeq (k + 2) + 1 ∧
      a (changeSeq (k + 2)) = RSeq (k + 2) * RSeq (k + 2) - RSeq (k + 2) ∧
      a (peakSeq (k + 2)) = RSeq (k + 2) * RSeq (k + 2) - RSeq (k + 1) ∧
      1 ≤ peakSeq (k + 2) ∧ peakSeq (k + 2) < changeSeq (k + 2) ∧
      (∀ i, 1 ≤ i → i < changeSeq (k + 2) → a i ≤ RSeq (k + 2) * RSeq (k + 2) - RSeq (k + 1)) ∧
      (∀ t < k + 2, changeSeq t < changeSeq (t + 1)) ∧
      (∀ i, 2 ≤ i → i ≤ changeSeq (k + 2) →
        (a (i - 1) = a i + 1 ↔ ∃ j ≤ k + 2, changeSeq j = i)) := by
  induction k with
  | zero =>
    have hb := base_steps
    rcases hb with ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10,
      ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, hst19⟩
    refine ⟨{30, 31, 20, 19, 32, 11, 21, 12, 10, 33, 4, 22, 5, 13, 6, 7, 2, 3, 1},
      hst19, ?_, by simpa [changeSeq, RSeq] using ha18, by simpa [changeSeq, RSeq] using ha19,
      by simpa [peakSeq, RSeq] using ha10, by decide, by decide, ?_, ?_, ?_⟩
    · intro x
      unfold UsedAt lowSeq RSeq
      have hiff :
          (∀ b, 3 < b → b ≤ 6 →
            x ≤ (b - 1) * (b - 1) - (if b - 1 ≤ 3 then 2 else 3) ∨ b * b - 6 ≤ x) ↔
          (x ≤ 7 ∨ 10 ≤ x) ∧ (x ≤ 13 ∨ 19 ≤ x) ∧ (x ≤ 22 ∨ 30 ≤ x) := by
        constructor
        · intro H
          exact ⟨H 4 (by omega) (by omega), H 5 (by omega) (by omega), H 6 (by omega) (by omega)⟩
        · rintro ⟨h4, h5, h6⟩ b hb1 hb2
          interval_cases b
          · exact h4
          · exact h5
          · exact h6
      rw [hiff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    · intro i hi1 hi2
      dsimp only [changeSeq, RSeq] at hi2 ⊢
      interval_cases i <;> omega
    · intro t ht
      interval_cases t <;> decide
    · intro i hi1 hi2
      dsimp only [changeSeq] at hi2
      interval_cases i
      all_goals
        simp only [Nat.reduceSub]
        constructor
        · intro hEq
          first
          | (refine ⟨0, by omega, rfl⟩)
          | (refine ⟨1, by omega, rfl⟩)
          | (refine ⟨2, by omega, rfl⟩)
          | omega
        · rintro ⟨j, hj, hEq⟩
          interval_cases j <;> dsimp only [changeSeq] at hEq <;> omega
  | succ k ih =>
    simp only [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega]
    rcases ih with ⟨used, hst, hused, ha_prev, ha_ch, ha_pk, hpk1, hpk2, hmax_prev, hmono_prev, hch_prev⟩
    have hhyp := phaseHyp_lowSeq k
    have hup := sweepUp_phase hhyp hst hused ha_ch
    rcases hup with ⟨usedP, hlt_pk, hstP, husedP, haP, hnoP, hmaxP⟩
    have hdn := sweepDown_phase hhyp hstP husedP haP
    rcases hdn with ⟨used1, hst1, hused1, ha1_prev, ha1_ch, hno1, hmax1⟩
    have hR_eq : RSeq (k + 3) = 2 * RSeq (k + 2) + RSeq (k + 1) - 1 := rfl
    have hpk_eq : peakSeq (k + 3) =
        2 * (RSeq (k + 2) * RSeq (k + 2) - RSeq (k + 1)) - changeSeq (k + 2) + 1 := rfl
    have hch_eq : changeSeq (k + 3) =
        peakSeq (k + 3) + (RSeq (k + 3) - RSeq (k + 2)) * (RSeq (k + 3) - RSeq (k + 2)) := rfl
    have hL := hhyp.hL
    have hR := hhyp.hR
    have hD_pos : 1 ≤ RSeq (k + 3) - RSeq (k + 2) := by omega
    have hch_lt : changeSeq (k + 2) < changeSeq (k + 3) := by
      rw [hch_eq]; rw [← hpk_eq] at hlt_pk; omega
    have hmono_le : ∀ j ≤ k + 2, changeSeq j ≤ changeSeq (k + 2) := by
      intro j hj
      have hsub : ∀ d, j + d ≤ k + 2 → changeSeq j ≤ changeSeq (j + d) := by
        intro d hd
        induction d with
        | zero => exact le_rfl
        | succ d ihd =>
          exact le_trans (ihd (by omega)) (le_of_lt (hmono_prev (j + d) (by omega)))
      simpa only [show j + (k + 2 - j) = k + 2 by omega] using hsub (k + 2 - j) (by omega)
    refine ⟨used1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [← hR_eq, ← hpk_eq, ← hch_eq] using hst1
    · simpa only [← hR_eq, lowSeq] using hused1
    · simpa only [← hR_eq, ← hpk_eq, ← hch_eq] using ha1_prev
    · simpa only [← hR_eq, ← hpk_eq, ← hch_eq] using ha1_ch
    · simpa only [← hR_eq, ← hpk_eq] using haP
    · omega
    · rw [hch_eq]
      have : 1 ≤ (RSeq (k + 3) - RSeq (k + 2)) * (RSeq (k + 3) - RSeq (k + 2)) :=
        Nat.mul_le_mul hD_pos hD_pos
      omega
    · intro i hi1 hi2
      by_cases h1 : i < changeSeq (k + 2)
      · have := hmax_prev i hi1 h1
        have := nat_sq_gap (by omega : RSeq (k + 2) < RSeq (k + 3))
        omega
      · by_cases h2 : i = changeSeq (k + 2)
        · subst h2; rw [ha_ch]
          have := nat_sq_gap (by omega : RSeq (k + 2) < RSeq (k + 3))
          omega
        · by_cases h3 : i < peakSeq (k + 3)
          · exact le_of_lt (by simpa only [← hR_eq, ← hpk_eq] using hmaxP i (by omega) h3)
          · by_cases h4 : i = peakSeq (k + 3)
            · subst h4; exact le_of_eq (by simpa only [← hR_eq, ← hpk_eq] using haP)
            · exact le_of_lt (by
                simpa only [← hR_eq, ← hpk_eq, ← hch_eq] using hmax1 i (by omega) hi2)
    · intro t ht
      by_cases ht2 : t < k + 2
      · exact hmono_prev t ht2
      · have : t = k + 2 := by omega
        subst this; exact hch_lt
    · intro i hi1 hi2
      by_cases h1 : i ≤ changeSeq (k + 2)
      · rw [hch_prev i hi1 h1]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, hEq⟩
          by_cases hj3 : j = k + 3
          · subst hj3; omega
          · exact ⟨j, by omega, hEq⟩
      · by_cases h2 : i = changeSeq (k + 3)
        · subst h2
          constructor
          · intro _; exact ⟨k + 3, le_rfl, rfl⟩
          · intro _
            have h1' : a (changeSeq (k + 3) - 1) = RSeq (k + 3) * RSeq (k + 3) - RSeq (k + 3) + 1 := by
              simpa only [← hR_eq, ← hpk_eq, ← hch_eq] using ha1_prev
            have h2' : a (changeSeq (k + 3)) = RSeq (k + 3) * RSeq (k + 3) - RSeq (k + 3) := by
              simpa only [← hR_eq, ← hpk_eq, ← hch_eq] using ha1_ch
            omega
        · constructor
          · intro hEq
            by_cases h3 : i ≤ peakSeq (k + 3)
            · exact (hnoP i (by omega) (by simpa only [← hpk_eq] using h3) hEq).elim
            · exact (hno1 i (by omega) (by simpa only [← hR_eq, ← hpk_eq, ← hch_eq] using (by omega : i < changeSeq (k + 3))) hEq).elim
          · rintro ⟨j, hj, hEq⟩
            by_cases hj3 : j = k + 3
            · subst hj3; exact (h2 hEq.symm).elim
            · have := hmono_le j (by omega)
              omega

lemma changeSeq_strictMono : StrictMono changeSeq :=
  strictMono_nat_of_lt_succ fun n => (phase_state_inv n).choose_spec.2.2.2.2.2.2.2.2.1 n (by omega)

lemma changeSeq_le_maxUsed (k : ℕ) :
    changeSeq (k + 2) ≤ RSeq (k + 2) * RSeq (k + 2) - RSeq (k + 1) := by
  rcases phase_state_inv k with ⟨used, hst, hused, _⟩
  have hsub : used ⊆ Finset.Icc 1 (RSeq (k + 2) * RSeq (k + 2) - RSeq (k + 1)) := by
    intro x hx
    rw [hused] at hx
    exact Finset.mem_Icc.mpr ⟨hx.1, hx.2.1⟩
  have hcard : used.card = changeSeq (k + 2) := by
    have := state_card (changeSeq (k + 2))
    rw [hst] at this
    exact this
  have hle := Finset.card_le_card hsub
  rw [hcard, Nat.card_Icc] at hle
  omega

lemma RSeq_strictMono : StrictMono RSeq := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  match n with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    have h := phaseHyp_lowSeq k
    have hL := h.hL
    have hR := h.hR
    change RSeq (k + 2) < 2 * RSeq (k + 2) + RSeq (k + 1) - 1
    omega

/-! ## Section 5: Asymptotic Phase Ratios `(1 + √2)^2` -/

noncomputable def α : ℝ := 1 + Real.sqrt 2
noncomputable def β : ℝ := 1 - Real.sqrt 2

lemma sqrt2_gt_one : (1 : ℝ) < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma sqrt2_lt_three_halves : Real.sqrt 2 < 3 / 2 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma α_gt_two : (2 : ℝ) < α := by
  unfold α; linarith [sqrt2_gt_one]

lemma α_sq : α ^ 2 = 2 * α + 1 := by
  unfold α; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

lemma β_sq : β ^ 2 = 2 * β + 1 := by
  unfold β; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring

lemma abs_β_lt_half : |β| < 1 / 2 := by
  unfold β
  rw [abs_lt]
  constructor <;> linarith [sqrt2_gt_one, sqrt2_lt_three_halves]

lemma abs_β_div_α_lt_one : |β / α| < 1 := by
  rw [abs_div, abs_of_pos (by linarith [α_gt_two] : 0 < α), div_lt_one (by linarith [α_gt_two])]
  linarith [abs_β_lt_half, α_gt_two]

lemma abs_inv_α_lt_one : |α⁻¹| < 1 := by
  rw [abs_inv, abs_of_pos (by linarith [α_gt_two]), inv_lt_one_iff₀]
  right; linarith [α_gt_two]

lemma RSeq_binet (k : ℕ) :
    (RSeq (k + 1) : ℝ) =
      ((5 + 3 * Real.sqrt 2) / 4) * α ^ k + ((5 - 3 * Real.sqrt 2) / 4) * β ^ k + 1 / 2 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      simp only [RSeq, Nat.cast_ofNat, pow_zero, mul_one]
      ring
    | 1 =>
      simp only [RSeq, Nat.cast_ofNat, pow_one]
      unfold α β
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    | m + 2 =>
      have hrec_nat : RSeq (m + 3) = 2 * RSeq (m + 2) + RSeq (m + 1) - 1 := rfl
      have hge1 : 1 ≤ 2 * RSeq (m + 2) + RSeq (m + 1) := by
        have := (phaseHyp_lowSeq m).hL; omega
      have hrec : (RSeq (m + 3) : ℝ) = 2 * (RSeq (m + 2) : ℝ) + (RSeq (m + 1) : ℝ) - 1 := by
        rw [hrec_nat, Nat.cast_sub hge1]; push_cast; ring
      rw [show m + 2 + 1 = m + 3 by omega, hrec, ih (m + 1) (by omega), ih m (by omega)]
      have hα2 : α ^ (m + 2) = 2 * α ^ (m + 1) + α ^ m := by
        calc α ^ (m + 2) = α ^ m * α ^ 2 := by rw [pow_add]
          _ = α ^ m * (2 * α + 1) := by rw [α_sq]
          _ = 2 * α ^ (m + 1) + α ^ m := by rw [pow_succ]; ring
      have hβ2 : β ^ (m + 2) = 2 * β ^ (m + 1) + β ^ m := by
        calc β ^ (m + 2) = β ^ m * β ^ 2 := by rw [pow_add]
          _ = β ^ m * (2 * β + 1) := by rw [β_sq]
          _ = 2 * β ^ (m + 1) + β ^ m := by rw [pow_succ]; ring
      rw [hα2, hβ2]
      ring

lemma tendsto_RSeq_div_pow :
    Tendsto (fun k : ℕ => (RSeq (k + 1) : ℝ) / α ^ k) atTop (𝓝 ((5 + 3 * Real.sqrt 2) / 4)) := by
  have hα_pos : 0 < α := by linarith [α_gt_two]
  have hcongr : (fun k : ℕ => (RSeq (k + 1) : ℝ) / α ^ k) =
      fun k : ℕ => (5 + 3 * Real.sqrt 2) / 4 +
        ((5 - 3 * Real.sqrt 2) / 4) * (β / α) ^ k + (1 / 2) * (α⁻¹) ^ k := by
    funext k
    rw [RSeq_binet k, div_pow, inv_pow]
    have hne : α ^ k ≠ 0 := ne_of_gt (pow_pos hα_pos k)
    field_simp [hne]
  rw [hcongr]
  have h1 : Tendsto (fun k : ℕ => ((5 - 3 * Real.sqrt 2) / 4) * (β / α) ^ k) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one abs_β_div_α_lt_one).const_mul ((5 - 3 * Real.sqrt 2) / 4)
    rwa [mul_zero] at this
  have h2 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) * (α⁻¹) ^ k) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one abs_inv_α_lt_one).const_mul (1 / 2 : ℝ)
    rwa [mul_zero] at this
  simpa using (tendsto_const_nhds.add h1).add h2

lemma tendsto_RSeq_ratio :
    Tendsto (fun k : ℕ => (RSeq (k + 2) : ℝ) / (RSeq (k + 1) : ℝ)) atTop (𝓝 α) := by
  have hc_pos : (0 : ℝ) < (5 + 3 * Real.sqrt 2) / 4 := by positivity
  have hnum := tendsto_RSeq_div_pow.comp (tendsto_add_atTop_nat 1)
  have hdiv : Tendsto (fun k : ℕ =>
      ((RSeq (k + 2) : ℝ) / α ^ (k + 1)) / ((RSeq (k + 1) : ℝ) / α ^ k) * α) atTop (𝓝 α) := by
    have hq := (hnum.div tendsto_RSeq_div_pow (ne_of_gt hc_pos)).mul_const α
    simpa [div_self (ne_of_gt hc_pos)] using hq
  refine hdiv.congr' ?_
  filter_upwards with k
  have hα_pos : 0 < α := by linarith [α_gt_two]
  have hR_pos : (0 : ℝ) < RSeq (k + 1) := by
    have hle : k + 1 ≤ RSeq (k + 1) := RSeq_strictMono.id_le (k + 1)
    exact_mod_cast (by omega : 0 < RSeq (k + 1))
  rw [pow_succ]
  field_simp [ne_of_gt hα_pos, ne_of_gt hR_pos]

lemma tendsto_inv_RSeq :
    Tendsto (fun k : ℕ => ((RSeq k : ℝ))⁻¹) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    (Filter.Eventually.of_forall fun k => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hle : k ≤ RSeq k := RSeq_strictMono.id_le k
  exact inv_anti₀ (by exact_mod_cast (by omega : 0 < k)) (by exact_mod_cast hle)

/-- Elementary contractive sequence lemma: if `|x (k + 1)| ≤ (1/4) |x k| + |e k|` for `k ≥ N₀`
and `e k → 0`, then `x k → 0`. -/
lemma tendsto_zero_of_contractive {x e : ℕ → ℝ} {N₀ : ℕ}
    (hstep : ∀ k ≥ N₀, |x (k + 1)| ≤ (1 / 4 : ℝ) * |x k| + |e k|)
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have he_abs : Tendsto (fun k => |e k|) atTop (𝓝 0) := by
    simpa using he.abs
  rcases Metric.tendsto_atTop.mp he_abs (ε / 4) (by linarith) with ⟨N₁, hN₁⟩
  let N := max N₀ N₁
  have hge : ∀ m : ℕ, |x (N + m)| ≤ (1 / 4 : ℝ) ^ m * |x N| + (1 / 3 : ℝ) * ε := by
    intro m
    induction m with
    | zero => simp; linarith
    | succ m ih =>
      have h1 := hstep (N + m) (by omega)
      have he_m : |e (N + m)| < ε / 4 := by
        have := hN₁ (N + m) (by omega)
        simpa [Real.dist_eq] using this
      rw [show N + (m + 1) = (N + m) + 1 by omega, pow_succ']
      linarith
  have hpow : Tendsto (fun m : ℕ => (1 / 4 : ℝ) ^ m * |x N|) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_const |x N|
    rwa [zero_mul] at this
  rcases Metric.tendsto_atTop.mp hpow (ε / 3) (by linarith) with ⟨M, hM⟩
  refine ⟨N + M, fun n hn => ?_⟩
  have hnm := hge (n - N)
  have hpow_m : (1 / 4 : ℝ) ^ (n - N) * |x N| < ε / 3 := by
    have := hM (n - N) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  rw [show N + (n - N) = n by omega] at hnm
  rw [Real.dist_eq, sub_zero]
  linarith

lemma tendsto_changeSeq_div_RSeq_sq :
    Tendsto (fun k : ℕ => (changeSeq (k + 2) : ℝ) / (RSeq (k + 2) : ℝ) ^ 2)
      atTop (𝓝 (2 - Real.sqrt 2)) := by
  let u : ℕ → ℝ := fun k => (changeSeq (k + 2) : ℝ) / (RSeq (k + 2) : ℝ) ^ 2
  let r : ℕ → ℝ := fun k => (RSeq (k + 2) : ℝ) / (RSeq (k + 3) : ℝ)
  let L₀ : ℝ := 2 - Real.sqrt 2
  have hα_pos : 0 < α := by linarith [α_gt_two]
  have hr_lim : Tendsto r atTop (𝓝 (α⁻¹)) := by
    have h1 := tendsto_RSeq_ratio.comp (tendsto_add_atTop_nat 1)
    have hinv := h1.inv₀ (ne_of_gt hα_pos)
    refine hinv.congr fun k => ?_
    dsimp only [r, Function.comp_apply]
    rw [inv_div]
  have hrec : ∀ k : ℕ,
      u (k + 1) + (r k) ^ 2 * u k =
        (2 * (RSeq (k + 2) : ℝ) ^ 2 - 2 * (RSeq (k + 1) : ℝ) + 1 +
          ((RSeq (k + 3) : ℝ) - (RSeq (k + 2) : ℝ)) ^ 2) / (RSeq (k + 3) : ℝ) ^ 2 := by
    intro k
    have hch_nat : changeSeq (k + 3) + changeSeq (k + 2) =
        2 * (RSeq (k + 2) * RSeq (k + 2) - RSeq (k + 1)) + 1 +
          (RSeq (k + 3) - RSeq (k + 2)) * (RSeq (k + 3) - RSeq (k + 2)) := by
      have hle := changeSeq_le_maxUsed k
      change (2 * (RSeq (k + 2) * RSeq (k + 2) - RSeq (k + 1)) - changeSeq (k + 2) + 1) +
        (RSeq (k + 3) - RSeq (k + 2)) * (RSeq (k + 3) - RSeq (k + 2)) + changeSeq (k + 2) = _
      omega
    have hsq_ge : RSeq (k + 1) ≤ RSeq (k + 2) * RSeq (k + 2) := by
      have := (phaseHyp_lowSeq k).hL; have := (phaseHyp_lowSeq k).hR
      have := nat_sq_mul_ge (by omega : 4 ≤ RSeq (k + 2)); omega
    have hR_le : RSeq (k + 2) ≤ RSeq (k + 3) := le_of_lt (RSeq_strictMono (by omega))
    have hch_r : (changeSeq (k + 3) : ℝ) + (changeSeq (k + 2) : ℝ) =
        2 * (RSeq (k + 2) : ℝ) ^ 2 - 2 * (RSeq (k + 1) : ℝ) + 1 +
          ((RSeq (k + 3) : ℝ) - (RSeq (k + 2) : ℝ)) ^ 2 := by
      have hcast : ((changeSeq (k + 3) + changeSeq (k + 2) : ℕ) : ℝ) =
          ((2 * (RSeq (k + 2) * RSeq (k + 2) - RSeq (k + 1)) + 1 +
            (RSeq (k + 3) - RSeq (k + 2)) * (RSeq (k + 3) - RSeq (k + 2)) : ℕ) : ℝ) := by
        exact_mod_cast hch_nat
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub hsq_ge, Nat.cast_sub hR_le] at hcast
      push_cast at hcast
      linarith
    have hR2_pos : (0 : ℝ) < RSeq (k + 2) := by
      have := (phaseHyp_lowSeq k).hL; have := (phaseHyp_lowSeq k).hR; exact_mod_cast (by omega : 0 < RSeq (k + 2))
    have hR3_pos : (0 : ℝ) < RSeq (k + 3) := by
      have := RSeq_strictMono (by omega : k + 2 < k + 3)
      exact_mod_cast lt_trans (by exact_mod_cast hR2_pos : 0 < RSeq (k + 2)) this
    dsimp only [u, r]
    rw [div_pow]
    have hne2 : (RSeq (k + 2) : ℝ) ≠ 0 := ne_of_gt hR2_pos
    have hne3 : (RSeq (k + 3) : ℝ) ≠ 0 := ne_of_gt hR3_pos
    field_simp [hne2, hne3]
    linarith
  let w : ℕ → ℝ := fun k =>
    (2 * (RSeq (k + 2) : ℝ) ^ 2 - 2 * (RSeq (k + 1) : ℝ) + 1 +
      ((RSeq (k + 3) : ℝ) - (RSeq (k + 2) : ℝ)) ^ 2) / (RSeq (k + 3) : ℝ) ^ 2
  have hw_lim : Tendsto w atTop (𝓝 (4 * (α⁻¹) ^ 2)) := by
    have hrewrite : w = fun k =>
        2 * (r k) ^ 2 - 2 * (r k) * ((RSeq (k + 1) : ℝ) / (RSeq (k + 2) : ℝ)) * ((RSeq (k + 3) : ℝ))⁻¹ +
        ((RSeq (k + 3) : ℝ))⁻¹ ^ 2 + (1 - r k) ^ 2 := by
      funext k
      dsimp only [w, r]
      have hR2_pos : (0 : ℝ) < RSeq (k + 2) := by
        have := (phaseHyp_lowSeq k).hL; have := (phaseHyp_lowSeq k).hR; exact_mod_cast (by omega : 0 < RSeq (k + 2))
      have hR3_pos : (0 : ℝ) < RSeq (k + 3) := by
        have := RSeq_strictMono (by omega : k + 2 < k + 3)
        exact_mod_cast lt_trans (by exact_mod_cast hR2_pos : 0 < RSeq (k + 2)) this
      field_simp [ne_of_gt hR2_pos, ne_of_gt hR3_pos]
    rw [hrewrite]
    have hinv3 : Tendsto (fun k : ℕ => ((RSeq (k + 3) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_RSeq.comp (tendsto_add_atTop_nat 3)
    have hr0 : Tendsto (fun k : ℕ => (RSeq (k + 1) : ℝ) / (RSeq (k + 2) : ℝ)) atTop (𝓝 (α⁻¹)) := by
      have hinv := tendsto_RSeq_ratio.inv₀ (ne_of_gt hα_pos)
      refine hinv.congr fun k => by rw [inv_div]
    have hterm1 : Tendsto (fun k : ℕ => 2 * (r k) ^ 2) atTop (𝓝 (2 * (α⁻¹) ^ 2)) :=
      (hr_lim.pow 2).const_mul 2
    have hterm2 : Tendsto (fun k : ℕ =>
        2 * r k * ((RSeq (k + 1) : ℝ) / (RSeq (k + 2) : ℝ)) * ((RSeq (k + 3) : ℝ))⁻¹) atTop (𝓝 0) := by
      have := (((hr_lim.const_mul 2).mul hr0).mul hinv3)
      simpa [mul_zero] using this
    have hterm3 : Tendsto (fun k : ℕ => ((RSeq (k + 3) : ℝ))⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using hinv3.pow 2
    have hterm4 : Tendsto (fun k : ℕ => (1 - r k) ^ 2) atTop (𝓝 ((1 - α⁻¹) ^ 2)) :=
      (tendsto_const_nhds.sub hr_lim).pow 2
    have htot := ((hterm1.sub hterm2).add hterm3).add hterm4
    have hval : 2 * (α⁻¹) ^ 2 - 0 + 0 + (1 - α⁻¹) ^ 2 = 4 * (α⁻¹) ^ 2 := by
      have hne : α ≠ 0 := ne_of_gt hα_pos
      field_simp [hne]
      nlinarith [α_sq]
    rwa [hval] at htot
  let e : ℕ → ℝ := fun k => w k - (1 + (r k) ^ 2) * L₀
  have he_lim : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (1 + (r k) ^ 2) * L₀) atTop (𝓝 ((1 + (α⁻¹) ^ 2) * L₀)) :=
      (tendsto_const_nhds.add (hr_lim.pow 2)).mul_const L₀
    have hsub := hw_lim.sub h1
    have hval : 4 * (α⁻¹) ^ 2 - (1 + (α⁻¹) ^ 2) * L₀ = 0 := by
      have hne : α ≠ 0 := ne_of_gt hα_pos
      field_simp [hne]
      dsimp only [L₀]
      unfold α
      ring_nf
      rw [show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, Real.sq_sqrt (by norm_num)]
      ring
    rwa [hval] at hsub
  have hr_sq_small : ∀ᶠ k : ℕ in atTop, (r k) ^ 2 ≤ 1 / 4 := by
    have hlim_sq : Tendsto (fun k => (r k) ^ 2) atTop (𝓝 ((α⁻¹) ^ 2)) := hr_lim.pow 2
    have hlt : (α⁻¹) ^ 2 < 1 / 4 := by
      rw [inv_pow, ← one_div, div_lt_iff₀ (by positivity)]
      nlinarith [α_gt_two]
    exact (hlim_sq.eventually (Iio_mem_nhds hlt)).mono fun k hk => le_of_lt hk
  rcases Filter.eventually_atTop.mp hr_sq_small with ⟨N₀, hN₀⟩
  have hzero : Tendsto (fun k => u k - L₀) atTop (𝓝 0) := by
    refine tendsto_zero_of_contractive (N₀ := N₀) ?_ he_lim
    intro k hk
    have heq : u (k + 1) - L₀ = -(r k) ^ 2 * (u k - L₀) + e k := by
      dsimp only [e, w]
      linarith [hrec k]
    rw [heq]
    have htri := abs_add_le (-(r k) ^ 2 * (u k - L₀)) (e k)
    rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (r k))] at htri
    have hmul : (r k) ^ 2 * |u k - L₀| ≤ (1 / 4 : ℝ) * |u k - L₀| :=
      mul_le_mul_of_nonneg_right (hN₀ k hk) (abs_nonneg _)
    linarith
  have := hzero.add_const L₀
  simpa only [sub_add_cancel, zero_add] using this

lemma hasPhaseRatio_of_asymp {u : ℕ → ℕ} {C : ℝ} (hC : 0 < C)
    (hlim : Tendsto (fun k : ℕ => (u (k + 2) : ℝ) / (RSeq (k + 2) : ℝ) ^ 2) atTop (𝓝 C)) :
    hasPhaseRatio u := by
  unfold hasPhaseRatio
  rw [← tendsto_add_atTop_iff_nat 2]
  have hnum := hlim.comp (tendsto_add_atTop_nat 1)
  have hRsq : Tendsto (fun k : ℕ => ((RSeq (k + 3) : ℝ) / (RSeq (k + 2) : ℝ)) ^ 2)
      atTop (𝓝 (α ^ 2)) :=
    (tendsto_RSeq_ratio.comp (tendsto_add_atTop_nat 1)).pow 2
  have hprod : Tendsto (fun k : ℕ =>
      (((u (k + 3) : ℝ) / (RSeq (k + 3) : ℝ) ^ 2) /
       ((u (k + 2) : ℝ) / (RSeq (k + 2) : ℝ) ^ 2)) *
      ((RSeq (k + 3) : ℝ) / (RSeq (k + 2) : ℝ)) ^ 2) atTop (𝓝 (α ^ 2)) := by
    have := (hnum.div hlim (ne_of_gt hC)).mul hRsq
    simpa [div_self (ne_of_gt hC)] using this
  refine hprod.congr' ?_
  have hu_pos : ∀ᶠ k : ℕ in atTop, (0 : ℝ) < (u (k + 2) : ℝ) / (RSeq (k + 2) : ℝ) ^ 2 :=
    hlim.eventually (Ioi_mem_nhds hC)
  filter_upwards [hu_pos] with k huk
  have hR2_pos : (0 : ℝ) < RSeq (k + 2) := by
    have := (phaseHyp_lowSeq k).hL; have := (phaseHyp_lowSeq k).hR; exact_mod_cast (by omega : 0 < RSeq (k + 2))
  have hR3_pos : (0 : ℝ) < RSeq (k + 3) := by
    have := RSeq_strictMono (by omega : k + 2 < k + 3)
    exact_mod_cast lt_trans (by exact_mod_cast hR2_pos : 0 < RSeq (k + 2)) this
  have hu_ne : (u (k + 2) : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_div] at huk; exact lt_irrefl 0 huk
  have hne2 : (RSeq (k + 2) : ℝ) ≠ 0 := ne_of_gt hR2_pos
  have hne3 : (RSeq (k + 3) : ℝ) ≠ 0 := ne_of_gt hR3_pos
  change _ = (u (k + 3) : ℝ) / (u (k + 2) : ℝ)
  field_simp [hu_ne, hne2, hne3]

lemma solution_main :
    ∃ change peak : ℕ → ℕ,
      StrictMono change ∧
      Set.range change = {i : ℕ | 2 ≤ i ∧ a (i - 1) = a i + 1} ∧
      (∀ n, 1 ≤ peak n ∧ peak n < change n ∧
        ∀ i, 1 ≤ i → i < change n → a i ≤ a (peak n)) ∧
      hasPhaseRatio change ∧ hasPhaseRatio (a ∘ change) ∧
      hasPhaseRatio peak ∧ hasPhaseRatio (a ∘ peak) := by
  refine ⟨changeSeq, peakSeq, changeSeq_strictMono, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Set.range changeSeq = {i | 2 ≤ i ∧ a (i - 1) = a i + 1}`
    ext i
    simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, rfl⟩
      have hge2 : 2 ≤ changeSeq j := by
        have h0 : changeSeq 0 ≤ changeSeq j := changeSeq_strictMono.monotone (Nat.zero_le j)
        dsimp only [changeSeq] at h0; omega
      have hinv := (phase_state_inv j).choose_spec.2.2.2.2.2.2.2.2.2 (changeSeq j) hge2
        (changeSeq_strictMono.monotone (by omega))
      exact ⟨hge2, hinv.mpr ⟨j, by omega, rfl⟩⟩
    · rintro ⟨hi2, haEq⟩
      have hle : i ≤ changeSeq (i + 2) := le_trans (by omega : i ≤ i + 2) (changeSeq_strictMono.id_le (i + 2))
      have hinv := (phase_state_inv i).choose_spec.2.2.2.2.2.2.2.2.2 i hi2 hle
      rcases hinv.mp haEq with ⟨j, _, rfl⟩
      exact ⟨j, rfl⟩
  · -- Peak property for all `n : ℕ`.
    intro n
    match n with
    | 0 =>
      rcases base_steps with ⟨ha1, ha2, _⟩
      refine ⟨by decide, by decide, fun i hi1 hi2 => ?_⟩
      dsimp only [changeSeq, peakSeq] at hi2 ⊢
      interval_cases i <;> omega
    | 1 =>
      rcases base_steps with ⟨ha1, ha2, ha3, ha4, _⟩
      refine ⟨by decide, by decide, fun i hi1 hi2 => ?_⟩
      dsimp only [changeSeq, peakSeq] at hi2 ⊢
      interval_cases i <;> omega
    | k + 2 =>
      rcases phase_state_inv k with ⟨_, _, _, _, _, ha_pk, hpk1, hpk2, hmax, _, _⟩
      refine ⟨hpk1, hpk2, fun i hi1 hi2 => ?_⟩
      rw [ha_pk]
      exact hmax i hi1 hi2
  · -- `hasPhaseRatio changeSeq`
    exact hasPhaseRatio_of_asymp (by linarith [sqrt2_lt_three_halves] : (0 : ℝ) < 2 - Real.sqrt 2)
      tendsto_changeSeq_div_RSeq_sq
  · -- `hasPhaseRatio (a ∘ changeSeq)`
    refine hasPhaseRatio_of_asymp one_pos ?_
    have hcongr : (fun k : ℕ => ((a ∘ changeSeq) (k + 2) : ℝ) / (RSeq (k + 2) : ℝ) ^ 2) =
        fun k : ℕ => 1 - ((RSeq (k + 2) : ℝ))⁻¹ := by
      funext k
      have ha_ch := (phase_state_inv k).choose_spec.2.2.2.1
      have hR_pos : 1 ≤ RSeq (k + 2) := by
        have := (phaseHyp_lowSeq k).hL; have := (phaseHyp_lowSeq k).hR; omega
      have hsq_ge : RSeq (k + 2) ≤ RSeq (k + 2) * RSeq (k + 2) := Nat.le_mul_self _
      dsimp only [Function.comp_apply]
      rw [ha_ch, Nat.cast_sub hsq_ge, Nat.cast_mul]
      have hne : (RSeq (k + 2) : ℝ) ≠ 0 := by exact_mod_cast (by omega : RSeq (k + 2) ≠ 0)
      field_simp [hne]
    rw [hcongr]
    simpa using tendsto_const_nhds.sub (tendsto_inv_RSeq.comp (tendsto_add_atTop_nat 2))
  · -- `hasPhaseRatio peakSeq`
    have hα_pos : 0 < α := by linarith [α_gt_two]
    have hlim_shift : Tendsto (fun k : ℕ => (peakSeq (k + 3) : ℝ) / (RSeq (k + 2) : ℝ) ^ 2)
        atTop (𝓝 (Real.sqrt 2)) := by
      have hcongr : (fun k : ℕ => (peakSeq (k + 3) : ℝ) / (RSeq (k + 2) : ℝ) ^ 2) =
          fun k : ℕ => 2 - 2 * ((RSeq (k + 1) : ℝ) / (RSeq (k + 2) : ℝ)) * ((RSeq (k + 2) : ℝ))⁻¹ -
            (changeSeq (k + 2) : ℝ) / (RSeq (k + 2) : ℝ) ^ 2 + ((RSeq (k + 2) : ℝ))⁻¹ ^ 2 := by
        funext k
        have hpk_nat : peakSeq (k + 3) =
            2 * (RSeq (k + 2) * RSeq (k + 2) - RSeq (k + 1)) - changeSeq (k + 2) + 1 := rfl
        have hsq_ge : RSeq (k + 1) ≤ RSeq (k + 2) * RSeq (k + 2) := by
          have := (phaseHyp_lowSeq k).hL; have := (phaseHyp_lowSeq k).hR
          have := nat_sq_mul_ge (by omega : 4 ≤ RSeq (k + 2)); omega
        have hle := changeSeq_le_maxUsed k
        have hle2 : changeSeq (k + 2) ≤ 2 * (RSeq (k + 2) * RSeq (k + 2) - RSeq (k + 1)) := by omega
        have hpk_r : (peakSeq (k + 3) : ℝ) =
            2 * (RSeq (k + 2) : ℝ) ^ 2 - 2 * (RSeq (k + 1) : ℝ) - (changeSeq (k + 2) : ℝ) + 1 := by
          rw [hpk_nat, Nat.cast_add, Nat.cast_sub hle2, Nat.cast_mul, Nat.cast_sub hsq_ge, Nat.cast_mul]
          push_cast; ring
        have hne : (RSeq (k + 2) : ℝ) ≠ 0 := by
          have := (phaseHyp_lowSeq k).hL; have := (phaseHyp_lowSeq k).hR
          exact_mod_cast (by omega : RSeq (k + 2) ≠ 0)
        rw [hpk_r]
        field_simp [hne]
      rw [hcongr]
      have hinv2 : Tendsto (fun k : ℕ => ((RSeq (k + 2) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_RSeq.comp (tendsto_add_atTop_nat 2)
      have hr0 : Tendsto (fun k : ℕ => (RSeq (k + 1) : ℝ) / (RSeq (k + 2) : ℝ)) atTop (𝓝 (α⁻¹)) := by
        refine (tendsto_RSeq_ratio.inv₀ (ne_of_gt hα_pos)).congr fun k => by rw [inv_div]
      have hterm : Tendsto (fun k : ℕ =>
          2 * ((RSeq (k + 1) : ℝ) / (RSeq (k + 2) : ℝ)) * ((RSeq (k + 2) : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa [mul_zero] using (hr0.const_mul 2).mul hinv2
      have hinv_sq : Tendsto (fun k : ℕ => ((RSeq (k + 2) : ℝ))⁻¹ ^ 2) atTop (𝓝 0) := by
        simpa using hinv2.pow 2
      have htot := (((tendsto_const_nhds (x := (2 : ℝ))).sub hterm).sub tendsto_changeSeq_div_RSeq_sq).add hinv_sq
      simpa [show (2 : ℝ) - 0 - (2 - Real.sqrt 2) + 0 = Real.sqrt 2 by ring] using htot
    -- Shift to `peakSeq (k + 3) / RSeq (k + 3)^2 → √2 / α^2` and apply `hasPhaseRatio_of_asymp`!
    unfold hasPhaseRatio
    rw [← tendsto_add_atTop_iff_nat 3]
    have hRsq : Tendsto (fun k : ℕ => ((RSeq (k + 3) : ℝ) / (RSeq (k + 2) : ℝ)) ^ 2)
        atTop (𝓝 (α ^ 2)) :=
      (tendsto_RSeq_ratio.comp (tendsto_add_atTop_nat 1)).pow 2
    have hnum := hlim_shift.comp (tendsto_add_atTop_nat 1)
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by linarith [sqrt2_gt_one]
    have hprod : Tendsto (fun k : ℕ =>
        (((peakSeq (k + 4) : ℝ) / (RSeq (k + 3) : ℝ) ^ 2) /
         ((peakSeq (k + 3) : ℝ) / (RSeq (k + 2) : ℝ) ^ 2)) *
        ((RSeq (k + 3) : ℝ) / (RSeq (k + 2) : ℝ)) ^ 2) atTop (𝓝 (α ^ 2)) := by
      have := (hnum.div hlim_shift (ne_of_gt hsqrt_pos)).mul hRsq
      simpa [div_self (ne_of_gt hsqrt_pos)] using this
    refine hprod.congr' ?_
    have hpk_pos : ∀ᶠ k : ℕ in atTop, (0 : ℝ) < (peakSeq (k + 3) : ℝ) / (RSeq (k + 2) : ℝ) ^ 2 :=
      hlim_shift.eventually (Ioi_mem_nhds hsqrt_pos)
    filter_upwards [hpk_pos] with k hpk
    have hR2_pos : (0 : ℝ) < RSeq (k + 2) := by
      have := (phaseHyp_lowSeq k).hL; have := (phaseHyp_lowSeq k).hR; exact_mod_cast (by omega : 0 < RSeq (k + 2))
    have hR3_pos : (0 : ℝ) < RSeq (k + 3) := by
      have := RSeq_strictMono (by omega : k + 2 < k + 3)
      exact_mod_cast lt_trans (by exact_mod_cast hR2_pos : 0 < RSeq (k + 2)) this
    have hne_pk : (peakSeq (k + 3) : ℝ) ≠ 0 := by
      intro h0; rw [h0, zero_div] at hpk; exact lt_irrefl 0 hpk
    change _ = (peakSeq (k + 4) : ℝ) / (peakSeq (k + 3) : ℝ)
    field_simp [hne_pk, ne_of_gt hR2_pos, ne_of_gt hR3_pos]
  · -- `hasPhaseRatio (a ∘ peakSeq)`
    refine hasPhaseRatio_of_asymp one_pos ?_
    have hα_pos : 0 < α := by linarith [α_gt_two]
    have hcongr : (fun k : ℕ => ((a ∘ peakSeq) (k + 2) : ℝ) / (RSeq (k + 2) : ℝ) ^ 2) =
        fun k : ℕ => 1 - ((RSeq (k + 1) : ℝ) / (RSeq (k + 2) : ℝ)) * ((RSeq (k + 2) : ℝ))⁻¹ := by
      funext k
      have ha_pk := (phase_state_inv k).choose_spec.2.2.2.2.1
      have hsq_ge : RSeq (k + 1) ≤ RSeq (k + 2) * RSeq (k + 2) := by
        have := (phaseHyp_lowSeq k).hL; have := (phaseHyp_lowSeq k).hR
        have := nat_sq_mul_ge (by omega : 4 ≤ RSeq (k + 2)); omega
      dsimp only [Function.comp_apply]
      rw [ha_pk, Nat.cast_sub hsq_ge, Nat.cast_mul]
      have hne : (RSeq (k + 2) : ℝ) ≠ 0 := by
        have := (phaseHyp_lowSeq k).hL; have := (phaseHyp_lowSeq k).hR
        exact_mod_cast (by omega : RSeq (k + 2) ≠ 0)
      field_simp [hne]
    rw [hcongr]
    have hr0 : Tendsto (fun k : ℕ => (RSeq (k + 1) : ℝ) / (RSeq (k + 2) : ℝ)) atTop (𝓝 (α⁻¹)) := by
      refine (tendsto_RSeq_ratio.inv₀ (ne_of_gt hα_pos)).congr fun k => by rw [inv_div]
    have hinv2 : Tendsto (fun k : ℕ => ((RSeq (k + 2) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_RSeq.comp (tendsto_add_atTop_nat 2)
    have hprod : Tendsto (fun k : ℕ =>
        ((RSeq (k + 1) : ℝ) / (RSeq (k + 2) : ℝ)) * ((RSeq (k + 2) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa [mul_zero] using hr0.mul hinv2
    simpa using tendsto_const_nhds.sub hprod

end OMA.P_mo_319299

theorem OMA.solution : type_of% @OMA.S_mo_319299.main :=
  OMA.P_mo_319299.solution_main
