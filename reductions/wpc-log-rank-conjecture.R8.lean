import OMAStatements.S_wpc_log_rank_conjecture
import Mathlib

/-!
# Log-rank from large rectangles of half rank

Nisan and Wigderson (On rank vs. communication complexity, Combinatorica 15, 1995) derived
the log-rank conjecture from large monochromatic rectangles. Their argument only uses the
rank of the rectangle, so monochromatic can be relaxed to half rank: it is enough that every
Boolean matrix of rank `r ≥ 2` contains a rectangle `A × B` covering a `2^(-polylog r)`
fraction of its entries on which the restricted matrix has rank at most `r / 2`.

Restrictions are written with zero padding, as `commMatrix` of `x ∈ A ∧ f x y ∧ y ∈ B`.

* `H1` (open core) is the half-rank rectangle conjecture, in multiplicative form
  `|X| |Y| ≤ |A| |B| 2^(C log^k r + C)`. A monochromatic rectangle has rank at most one, so
  `H1` is implied by the monochromatic rectangle conjecture. Conversely the leaves of a
  protocol are monochromatic rectangles, so `H1` is also implied by the log-rank conjecture.
* `H2` (true, Nisan–Wigderson recursion) turns a supply of large rectangles that have a
  low-rank strip into protocols with few leaves. The owner of the strip announces whether
  the input lies in it. The rank drops by the factor `3/4` inside the strip, and outside it
  the matrix shrinks (after merging equal rows and columns it has at most `4^r` entries) by
  the factor `1 - 2^(-polylog r)`. Counting the paths bounds the number of leaves by
  `2^(C' log^k' r + C')`.
* `main` proves the two remaining steps.
  * The Frobenius rank inequality `rank (P M) + rank (M Q) ≤ rank M + rank (P M Q)`, from
    the monotonicity of `dim U - dim g(U)` in `U`. With the diagonal projections onto `A`
    and `B` it gives `rank (A × Y) + rank (X × B) ≤ r + rank (A × B) ≤ 3r / 2`, so one of
    the two strips has rank at most `3r / 4`. This is the hypothesis of `H2`.
  * Protocol balancing. A protocol tree with `L ≥ 2` leaves has a node whose subtree has
    between `L / 3` and `2L / 3` leaves. The inputs reaching that node form a rectangle
    `a × b`. Alice and Bob announce `a x` and `b y`, and then run a balanced version either
    of the subtree or of the tree with the subtree replaced by a leaf. A tree with `2^B`
    leaves therefore balances to depth `8B + 4`. The leaf count is written inline as a
    structural recursion on protocols.
-/

namespace OMA.R_wpc_log_rank_conjecture_R8

open OMA.S_wpc_log_rank_conjecture

/-- The half-rank rectangle conjecture: every Boolean matrix of rank `r ≥ 2` has a rectangle
containing a `2^(-(C log^k r + C))` fraction of its entries on which the matrix has rank at
most `r / 2`. -/
def H1 : Prop :=
  ∃ (k : ℕ) (C : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool), ∃ (A : Finset X) (B : Finset Y),
      (2 ≤ (commMatrix f).rank →
        2 * (commMatrix fun x y => decide (x ∈ A) && f x y && decide (y ∈ B)).rank ≤
          (commMatrix f).rank) ∧
      (Fintype.card X : ℝ) * Fintype.card Y ≤
        (A.card : ℝ) * B.card * (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C)

/-- Nisan–Wigderson recursion: large rectangles with a strip of rank at most `3r / 4` give
protocols with at most `2^(C' log^k' r + C')` leaves. The leaf count is the structural
recursion with value `1` on leaves and the sum of the children's counts on internal nodes. -/
def H2 : Prop :=
  ∀ (k : ℕ) (C : ℝ),
    (∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (f : X → Y → Bool), ∃ (A : Finset X) (B : Finset Y),
        (2 ≤ (commMatrix f).rank →
          4 * (commMatrix fun x y => decide (x ∈ A) && f x y).rank ≤
              3 * (commMatrix f).rank ∨
            4 * (commMatrix fun x y => f x y && decide (y ∈ B)).rank ≤
              3 * (commMatrix f).rank) ∧
        (Fintype.card X : ℝ) * Fintype.card Y ≤
          (A.card : ℝ) * B.card * (2 : ℝ) ^ (C * Real.logb 2 (commMatrix f).rank ^ k + C)) →
    ∃ (k' : ℕ) (C' : ℝ), ∀ (X Y : Type) [Fintype X] [Fintype Y] [DecidableEq X]
      [DecidableEq Y] (f : X → Y → Bool), ∃ P : Protocol X Y,
        (∀ x y, P.eval x y = f x y) ∧
        ((Protocol.rec (motive := fun _ => ℕ) (fun _ => 1) (fun _ _ _ a b => a + b)
            (fun _ _ _ a b => a + b) P : ℕ) : ℝ) ≤
          (2 : ℝ) ^ (C' * Real.logb 2 (commMatrix f).rank ^ k' + C')

section Frobenius

open Module

/-- `dim U - dim g(U)` is monotone in `U`. -/
lemma finrank_map_sub_mono {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] (g : V →ₗ[K] W)
    (U V' : Submodule K V) (h : U ≤ V') :
    finrank K (V'.map g) + finrank K U ≤ finrank K V' + finrank K (U.map g) := by
  have hV := LinearMap.finrank_range_add_finrank_ker (g.domRestrict V')
  have hU := LinearMap.finrank_range_add_finrank_ker (g.domRestrict U)
  rw [LinearMap.range_domRestrict] at hV hU
  have hk : finrank K (LinearMap.ker (g.domRestrict U)) ≤
      finrank K (LinearMap.ker (g.domRestrict V')) := by
    let φ : LinearMap.ker (g.domRestrict U) →ₗ[K] LinearMap.ker (g.domRestrict V') :=
      ((Submodule.inclusion h).comp (LinearMap.ker (g.domRestrict U)).subtype).codRestrict
        (LinearMap.ker (g.domRestrict V')) (fun x => by
          have := x.2
          simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply] at this ⊢
          simpa using this)
    apply LinearMap.finrank_le_finrank_of_injective (f := φ)
    intro x y hxy
    apply Subtype.ext; apply Subtype.ext
    have := congrArg (fun z : LinearMap.ker (g.domRestrict V') => ((z : V') : V)) hxy
    simpa [φ] using this
  omega

/-- The Frobenius rank inequality. -/
lemma frobenius {I J X Y : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (P : Matrix I X ℝ) (M : Matrix X Y ℝ) (Q : Matrix Y J ℝ) :
    (P * M).rank + (M * Q).rank ≤ M.rank + (P * M * Q).rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul,
    LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_comp, Submodule.map_comp]
  have h := finrank_map_sub_mono P.mulVecLin ((LinearMap.range Q.mulVecLin).map M.mulVecLin)
    (LinearMap.range M.mulVecLin) (by
      rw [← LinearMap.range_comp]; exact LinearMap.range_comp_le_range _ _)
  omega

lemma rank_strips {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    (commMatrix fun x y => decide (x ∈ A) && f x y).rank +
        (commMatrix fun x y => f x y && decide (y ∈ B)).rank ≤
      (commMatrix f).rank +
        (commMatrix fun x y => decide (x ∈ A) && f x y && decide (y ∈ B)).rank := by
  set P : Matrix X X ℝ := Matrix.diagonal fun x => if x ∈ A then 1 else 0
  set Q : Matrix Y Y ℝ := Matrix.diagonal fun y => if y ∈ B then 1 else 0
  have e1 : (commMatrix fun x y => decide (x ∈ A) && f x y) = P * commMatrix f := by
    ext x y
    simp only [P, Matrix.diagonal_mul, commMatrix]
    rcases Bool.eq_false_or_eq_true (f x y) with hf | hf <;> by_cases hx : x ∈ A <;> simp [hx, hf]
  have e2 : (commMatrix fun x y => f x y && decide (y ∈ B)) = commMatrix f * Q := by
    ext x y
    simp only [Q, Matrix.mul_diagonal, commMatrix]
    rcases Bool.eq_false_or_eq_true (f x y) with hf | hf <;> by_cases hy : y ∈ B <;> simp [hy, hf]
  have e3 : (commMatrix fun x y => decide (x ∈ A) && f x y && decide (y ∈ B)) =
      P * commMatrix f * Q := by
    ext x y
    simp only [P, Q, Matrix.mul_diagonal, Matrix.diagonal_mul, commMatrix]
    rcases Bool.eq_false_or_eq_true (f x y) with hf | hf <;> by_cases hx : x ∈ A <;>
      by_cases hy : y ∈ B <;> simp [hx, hy, hf]
  rw [e1, e2, e3]
  exact frobenius P (commMatrix f) Q

end Frobenius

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

theorem main : H1 → H2 → type_of% @OMA.S_wpc_log_rank_conjecture.main := by
  rintro ⟨k, C, h1⟩ h2
  obtain ⟨k', C', hP⟩ := h2 k C (by
    intro X Y _ _ _ _ f
    obtain ⟨A, B, hr, hd⟩ := h1 X Y f
    refine ⟨A, B, fun h => ?_, hd⟩
    have hs := rank_strips f A B
    have := hr h
    omega)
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

end OMA.R_wpc_log_rank_conjecture_R8
