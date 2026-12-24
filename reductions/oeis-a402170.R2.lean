import OMAStatements.S_oeis_a402170

/-!
# Two finite tests for the row-permutation conjecture

For a proposed value v in the shifted array S, a positive-drop witness
for a column k is a pair i,j with i<n, j<k, S n j>v and
v+S i j=S i k+S n j. All but at most n(v-1) positive columns need
such a witness if v is absent. We remove row two from both tests.

In row two use the complementary Beatty sequences of the original paper.
For an inversion j<k with drop d define z=j-d. The floor identities
give z≥0 and 5d+13z≤5k. Both d and z are injective on a selection
of positive-drop witnesses from this row. By a reciprocal inequality
these witnesses carry harmonic weight at most 5 H(T)/18+1 up to T.
This gives a finite test on the union of the remaining witnesses,
rather than an estimate on their number with multiplicity.

In larger rows we ask for a sparse set of columns at which row two
sets a record. There a single witness from row two is impossible.
Neither of the two sufficient conditions is assumed to be solved.

Conjecture 6.3 (row assertion), Bárcena-Petisco et al., arXiv:2503.19696.
The row-two formula comes from that paper. The basic array lemmas are
from @masmt555's R1, as credited below. Credit for the upstream statement
goes to @mradon1337. Submitted by @mariebks with Codex assistance.
-/

open Finset OMA.S_oeis_a402170
open scoped Classical
namespace OMA.R_oeis_a402170_R2

/-- For rows two through five, find one prefix in which the weight of
the columns covered by rows three and above falls short. -/
def H1 : Prop := ∀ S : ℕ → ℕ → ℕ, IsSumArray S → ∀ n : ℕ, 2 ≤ n → n ≤ 5 →
    ∀ v : ℕ, 0 < v → ∃ T : ℕ,
    let E := (Icc 1 T).filter fun k => ∃ i, 3 ≤ i ∧ i < n ∧
      ∃ j, j < k ∧ v < S n j ∧ v + S i j = S i k + S n j
    18 * (∑ k ∈ E, 1 / (k : ℚ)) + 18 * ((n*(v-1) : ℕ) : ℚ) + 18 <
      13 * (∑ k ∈ Icc 1 T, 1 / (k : ℚ))

/-- For each higher row find enough record columns of row two with no
positive-drop witnesses from rows three and above. No density required. -/
def H2 : Prop := ∀ S : ℕ → ℕ → ℕ, IsSumArray S → ∀ n : ℕ, 6 ≤ n →
    (∀ i : ℕ, 1 ≤ i → i < n → Function.Surjective (fun k : ℕ => S i k-1)) →
    ∀ v : ℕ, 0 < v → ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Icc 1 T ∧ n*(v-1) < E.card ∧
      ∀ k ∈ E, (∀ j < k, S 2 j ≤ S 2 k) ∧
        ∀ i, 3 ≤ i → i < n → ∀ j, j < k → v < S n j → v + S i j ≠ S i k + S n j

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a402170.R1.lean (via LTS Wiki)
-- Reused from @masmt555, with the local namespace changed.
theorem pos {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {n k : ℕ} : 1 ≤ S n k := by
  rcases n with _|n
  · simp [h.2.1]
  rcases k with _|k
  · simp [h.1]
  exact (h.2.2 _ _ (by omega) (by omega)).1.1

theorem row_inj {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (S n) := by
  have strict (j k : ℕ) (jk : j<k) : S n j ≠ S n k := by
    have different := (h.2.2 n k hn (by omega)).1.2 0 (by omega) j jk
    simp only [h.2.1] at different
    omega
  intro j k same
  rcases lt_trichotomy j k with lt|eq|gt
  · exact False.elim (strict j k lt same)
  · exact eq
  · exact False.elim (strict k j gt same.symm)

theorem first {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (k : ℕ) : S 1 k=k+1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases zero : k=0
    · subst k; exact h.1 _
    have m := h.2.2 1 k (by decide) (by omega)
    have le : S 1 k ≤ k+1 := by
      apply m.2
      refine ⟨by omega,?_⟩
      intro i hi j hj
      have : i=0 := by omega
      subst i
      rw [h.2.1,h.2.1,ih j hj]; omega
    by_contra neq
    have p := pos h (n:=1) (k:=k)
    let j := S 1 k-1
    have jk : j<k := by dsimp [j]; omega
    have e : S 1 j=S 1 k := by rw [ih j jk]; dsimp [j]; omega
    exact jk.ne (row_inj h (by decide : 1≤1) e)

theorem displacement_injective {S : ℕ → ℕ → ℕ} (h : IsSumArray S)
    {n : ℕ} (hn : 2 ≤ n) : Function.Injective (fun j : ℕ => (S n j:ℤ)-(j:ℤ)) := by
  have distinct (a b : ℕ) (hab : a < b) : (S n a:ℤ)-a ≠ (S n b:ℤ)-b := by
    intro eq
    have H := (h.2.2 n b (by omega) (by omega)).1.2 1 (by omega) a hab
    rw [first h,first h] at H
    omega
  intro a b eq
  rcases lt_trichotomy a b with hl|he|hg
  · exact (distinct a b hl eq).elim
  · exact he
  · exact (distinct b a hg eq.symm).elim

set_option maxHeartbeats 1500000 in
theorem inversion {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {j k d : ℕ} (hjk : j < k)
    (hd : 0 < d) (he : S 2 j = S 2 k+d) :
    d ≤ j ∧ 5*d + 13*(j-d) ≤ 5*k := by
  let phi : ℝ := (1 + Real.sqrt 5) / 2
  let A (r : ℕ) : ℕ := ⌊phi * r⌋₊
  let B (r : ℕ) : ℕ := A r + r

  have phi_bounds : 8 < 5 * phi ∧ phi < 2 := by
    unfold phi
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    have hn := Real.sqrt_nonneg 5
    constructor <;> nlinarith

  have phi_gt : 1 < phi := by linarith only [phi_bounds.1]
  have phi_pos : 0 < phi := by linarith only [phi_gt]

  have phi_sq : phi * phi = phi + 1 := by
    unfold phi
    linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

  have phi_mul (r : ℕ) : phi * (phi * r) = phi * r + r := by
    rw [← mul_assoc, phi_sq, add_mul, one_mul]

  -- If φr were an integer n, then φ(n-r) = r would give a smaller example.
  have phi_ne_nat (r : ℕ) : 0 < r → ∀ n : ℕ, phi * r ≠ n := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr n he
      have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
      have h₁ : r < n := by
        have : (r : ℝ) < n := by linarith only [he, mul_lt_mul_of_pos_right phi_gt hr']
        exact_mod_cast this
      have h₂ : n < 2 * r := by
        have : (n : ℝ) < 2 * r := by
          linarith only [he, mul_lt_mul_of_pos_right phi_bounds.2 hr']
        exact_mod_cast this
      apply ih (n - r) (by omega) (by omega) r
      rw [Nat.cast_sub h₁.le, ← he]
      linarith only [phi_mul r]

  have A_lower (r : ℕ) : (A r : ℝ) ≤ phi * r :=
    Nat.floor_le (mul_nonneg phi_pos.le (Nat.cast_nonneg r))

  have A_upper (r : ℕ) : phi * r < (A r : ℝ) + 1 :=
    Nat.lt_floor_add_one _

  have le_A (r : ℕ) : r ≤ A r := by
    apply Nat.le_floor
    simpa only [one_mul] using mul_le_mul_of_nonneg_right phi_gt.le (Nat.cast_nonneg r)

  have A_succ (r : ℕ) : A r + 1 ≤ A (r + 1) := by
    apply Nat.le_floor
    push_cast
    linarith only [A_lower r, phi_gt]

  have A_strictMono : StrictMono A :=
    strictMono_nat_of_lt_succ fun r => A_succ r

  have B_strictMono : StrictMono B := by
    intro r t h
    exact Nat.add_lt_add (A_strictMono h) h

  have A_growth {r t : ℕ} (h : r ≤ t) : 5 * (A t - A r + 1) ≥ 8 * (t - r) := by
    have ht : (r : ℝ) ≤ t := by exact_mod_cast h
    have hs := mul_le_mul_of_nonneg_right phi_bounds.1.le (sub_nonneg.mpr ht)
    have hu : 8 * (t : ℝ) + 5 * A r ≤ 5 * ((A t : ℝ) + 1) + 8 * r := by
      linarith only [hs, A_lower r, A_upper t]
    have hu' : 8 * t + 5 * A r ≤ 5 * (A t + 1) + 8 * r := by exact_mod_cast hu
    omega

  -- The fractional part of φr lies strictly between 0 and 1. Multiplication
  -- by φ-1 puts φA(r) in the interval (B(r)+1-φ, B(r)).
  have nested_bounds {r : ℕ} (hr : 0 < r) :
      (B r : ℝ) + 1 - phi < phi * A r ∧ phi * A r < (B r : ℝ) := by
    have hp : 0 < phi - 1 := sub_pos.mpr phi_gt
    have hl := (A_lower r).lt_of_ne (phi_ne_nat r hr (A r)).symm
    unfold B
    push_cast
    constructor
    · linarith only [phi_mul r, mul_lt_mul_of_pos_left (A_upper r) hp]
    · linarith only [phi_mul r, mul_lt_mul_of_pos_left hl hp]

  have A_A {r : ℕ} (hr : 0 < r) : A (A r) + 1 = B r := by
    obtain ⟨hl, hu⟩ := nested_bounds hr
    have h₁ : A (A r) < B r := by exact_mod_cast (A_lower (A r)).trans_lt hu
    have h₂ : B r < A (A r) + 2 := by
      have : (B r : ℝ) < (A (A r) : ℝ) + 2 := by
        linarith only [hl, phi_bounds.2, A_upper (A r)]
      exact_mod_cast this
    omega

  have A_ne_B {r t : ℕ} (_hr : 0 < r) (ht : 0 < t) : A r ≠ B t := by
    rcases le_or_gt r (A t) with h | h
    · have := A_strictMono.monotone h
      have he := A_A ht
      omega
    · have hm := A_strictMono.monotone (show A t + 1 ≤ r from h)
      have hs : B t + 1 ≤ A (A t + 1) := by
        apply Nat.le_floor
        push_cast
        linarith only [(nested_bounds ht).1]
      omega

  have B_floor (s : ℕ) : ⌊(phi + 1) * s⌋₊ = B s := by
    have h : 0 ≤ phi + 1 := by linarith only [phi_pos]
    apply (Nat.floor_eq_iff (mul_nonneg h (Nat.cast_nonneg s))).mpr
    unfold B
    push_cast
    constructor <;> linarith only [A_lower s, A_upper s]

  /- The first index r with φr > k either gives k directly or leaves
  the complementary index s = k + 1 - r to give k in the other sequence. -/
  have beatty_partition {k : ℕ} (hk : 0 < k) :
      (∃ r, 0 < r ∧ A r = k) ∨ (∃ r, 0 < r ∧ B r = k) := by
    let r := A k + 1 - k
    have hle := le_A k
    have hr : 0 < r := by dsimp [r]; omega
    have hrc : (r : ℝ) = (A k : ℝ) + 1 - k := by
      dsimp [r]
      rw [Nat.cast_sub (show k ≤ A k + 1 by omega), Nat.cast_add, Nat.cast_one]
    have hlo : (k : ℝ) < phi * r := by
      rw [hrc]
      linarith only [phi_mul k, mul_lt_mul_of_pos_left (A_upper k) phi_pos]
    have hne := phi_ne_nat r hr (k + 1)
    rw [Nat.cast_add, Nat.cast_one] at hne
    rcases lt_or_gt_of_ne hne with h | h
    · left
      refine ⟨r, hr, ?_⟩
      exact (Nat.floor_eq_iff (mul_nonneg phi_pos.le (Nat.cast_nonneg r))).mpr ⟨hlo.le, h⟩
    · right
      have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
      have hlt : A k < 2 * k := by
        exact_mod_cast (A_lower k).trans_lt (mul_lt_mul_of_pos_right phi_bounds.2 hk')
      let s := 2 * k - A k
      have hsc : (s : ℝ) = 2 * (k : ℝ) - A k := by
        dsimp [s]
        rw [Nat.cast_sub hlt.le]
        push_cast
        rfl
      refine ⟨s, Nat.sub_pos_of_lt hlt, ?_⟩
      rw [← B_floor]
      have hp : 0 ≤ phi + 1 := by linarith only [phi_pos]
      apply (Nat.floor_eq_iff (mul_nonneg hp (Nat.cast_nonneg s))).mpr
      rw [hsc]
      constructor
      · linarith only [phi_mul k, mul_le_mul_of_nonneg_left (A_lower k) hp]
      · rw [hrc] at h
        linarith only [phi_sq, phi_mul k, phi_mul (A k), mul_lt_mul_of_pos_left h phi_pos]

  have mono_gap {r t : ℕ} (h : r ≤ t) : A r + (t-r) ≤ A t := by
    induction t, h using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      have := A_succ t
      omega

  have back {r t : ℕ} (ht : 0 < t) (h : t+r ≤ A r) : B t < A r := by
    have lt : A t < r := by
      by_contra! ge
      have := mono_gap ge
      have eq := A_A ht
      unfold B at eq
      omega
    unfold B
    omega

  have bpos {r : ℕ} (h : 0 < r) : 0 < B r := by unfold B; omega
  have apos {r : ℕ} (h : 0 < r) : 0 < A r := lt_of_lt_of_le h (le_A _)

  let Formula (S : ℕ → ℕ → ℕ) (k : ℕ) : Prop :=
    (∀ r, 0 < r → A r = k → S 2 k = B r + 1) ∧
    (∀ r, 0 < r → B r = k → S 2 k = A r + 1)

  have choices {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {k : ℕ}
      (hk : 0 < k) (ih : ∀ j < k, Formula S j) :
      (∀ r, 0 < r → A r < k → S 2 k ≠ B r + 1 ∧ S 2 k ≠ k+r+1) ∧
      (∀ r, 0 < r → B r < k → S 2 k ≠ A r + 1 ∧ S 2 k + r ≠ k+1) := by
    constructor
    · intro r hr hl
      have e := (ih _ hl).1 r hr rfl
      have f := (h.2.2 2 k (by decide) hk).1.2 1 (by decide) _ hl
      rw [first h, first h] at f
      have g := (row_inj h (by decide : 1 ≤ 2)).ne hl.ne
      unfold B at *
      omega
    · intro r hr hl
      have e := (ih _ hl).2 r hr rfl
      have f := (h.2.2 2 k (by decide) hk).1.2 1 (by decide) _ hl
      rw [first h, first h] at f
      have g := (row_inj h (by decide : 1 ≤ 2)).ne hl.ne
      unfold B at *
      omega

  have upper {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {k x : ℕ}
      (hk : 0 < k) (ih : ∀ j < k, Formula S j) (hx : 0 < x) (hne : x ≠ k)
      (hA : ∀ t, 0 < t → A t < k → x ≠ B t ∧ x ≠ k+t)
      (hB : ∀ t, 0 < t → B t < k → x ≠ A t ∧ x+t ≠ k) : S 2 k ≤ x+1 := by
    apply (h.2.2 2 k (by decide) hk).2
    refine ⟨by omega,?_⟩
    intro i hi j hj
    have e : x+1 ≠ S 2 j ∧ x+1+j ≠ k+S 2 j := by
      by_cases hj0 : j=0
      · rw [hj0,h.1]; omega
      rcases beatty_partition (by omega : 0 < j) with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · have v := hA t ht hj
        rw [(ih _ hj).1 t ht rfl]
        unfold B at *
        omega
      · have v := hB t ht hj
        rw [(ih _ hj).2 t ht rfl]
        unfold B at *
        omega
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · rw [h.2.1,h.2.1]; omega
    · rw [first h,first h]; omega

  have formula {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (k : ℕ) : Formula S k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : 0 < k
      · have av := choices h hk ih
        have hp := pos h (n:=2) (k:=k)
        have diff := (row_inj h (by decide : 1 ≤ 2)).ne hk.ne
        rw [h.1] at diff
        have nd := (h.2.2 2 k (by decide) hk).1.2 1 (by decide) 0 hk
        rw [first h,first h,h.1] at nd
        constructor
        · intro r hr eq
          have le : S 2 k ≤ B r+1 := by
            refine upper h hk ih (bpos hr) (by unfold B; omega) ?_ ?_
            · intro t ht hl
              have lt : t < r := A_strictMono.lt_iff_lt.mp (by omega)
              have := B_strictMono lt
              unfold B at *
              omega
            · intro t ht hl
              unfold B at *
              omega
          have lo : r+1 ≤ S 2 k := by
            by_contra! c
            rcases beatty_partition (by omega : 0 < S 2 k-1) with ⟨t,ht,ha⟩ | ⟨t,ht,hb⟩
            · have lt := A_strictMono (by omega : A t < r)
              have notEq := A_ne_B hr ht
              have := A_A ht
              exact (av.2 t ht (by omega)).1 (by omega)
            · have l := le_A r
              exact (av.1 t ht (by unfold B at hb; omega)).1 (by omega)
          by_contra neq
          by_cases high : k+1 < S 2 k
          · let t := S 2 k-(k+1)
            have lt : t < r := by dsimp [t]; unfold B at le neq; omega
            exact (av.1 t (by dsimp [t]; omega) (by rw [← eq]; exact A_strictMono lt)).2
              (by dsimp [t]; omega)
          · let t := k+1-S 2 k
            have ht : 0 < t := by dsimp [t]; omega
            have lt := back ht (by dsimp [t]; omega : t+r ≤ A r)
            exact (av.2 t ht (by omega)).2 (by dsimp [t]; omega)
        · intro r hr eq
          have le : S 2 k ≤ A r+1 := by
            refine upper h hk ih (apos hr) (by unfold B at eq; omega) ?_ ?_
            · intro t ht _
              exact ⟨A_ne_B hr ht,by unfold B at eq; omega⟩
            · intro t ht hl
              have lt : t < r := B_strictMono.lt_iff_lt.mp (by omega)
              have := A_strictMono lt
              unfold B at *
              omega
          by_contra neq
          rcases beatty_partition (by omega : 0 < S 2 k-1) with ⟨t,ht,ha⟩ | ⟨t,ht,hb⟩
          · have lt : t < r := A_strictMono.lt_iff_lt.mp (by omega)
            exact (av.2 t ht (by rw [← eq]; exact B_strictMono lt)).1 (by omega)
          · exact (av.1 t ht (by unfold B at hb eq; omega)).1 (by omega)
      · constructor
        · intro r hr e
          have := apos hr
          omega
        · intro r hr e
          have := bpos hr
          omega

  have second {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {r : ℕ} (hr : 0 < r) :
      S 2 (A r) = B r+1 ∧ S 2 (B r) = A r+1 :=
    ⟨(formula h _).1 r hr rfl,(formula h _).2 r hr rfl⟩

  have hj : 0 < j := by
    by_contra! c
    rw [show j=0 by omega,h.1] at he
    have := pos h (n:=2) (k:=k)
    omega
  rcases beatty_partition hj with ⟨r,hr,rfl⟩|⟨r,hr,rfl⟩ <;>
    rcases beatty_partition (by omega : 0 < k) with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
  · have lt := B_strictMono (A_strictMono.lt_iff_lt.mp hjk)
    rw [(second h hr).1,(second h ht).1] at he
    omega
  · rw [(second h hr).1,(second h ht).2] at he
    have fib := A_A ht
    have le := A_strictMono.le_iff_le.mp (by omega : A r ≤ A (A t))
    have g := A_growth le
    unfold B at he
    omega
  · rw [(second h hr).2,(second h ht).1] at he
    unfold B at *
    omega
  · have lt := A_strictMono (B_strictMono.lt_iff_lt.mp hjk)
    rw [(second h hr).2,(second h ht).2] at he
    omega

set_option maxHeartbeats 1000000 in
theorem criteria {R : ℕ → ℕ → ℕ} {m w : ℕ} (hr : IsSumArray R) (hm : 2 ≤ m)
    (hw : 0 < w) (absent : ∀ k, R m k ≠ w) (thin : H1) (records : H2)
    (previous : ∀ i : ℕ, 1 ≤ i → i < m → Function.Surjective (fun k : ℕ => R i k-1)) : False := by
  let mass (E : Finset ℕ) : ℚ := ∑ k ∈ E, 1 / (k : ℚ)

  have weighted {k d z : ℚ} (hk : 0 < k) (hd : 0 < d) (hz : 0 < z)
      (h : 5 * d + 13 * z ≤ 5 * k) :
      324 * (1 / k) ≤ 25 * (1 / d) + 65 * (1 / z) := by
    have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ 25 * z + 65 * d by positivity)
    field_simp
    linarith only [hm, sq_nonneg (d - z)]

  /- Injectivity allows the exceptional value zero to contribute at most once. -/
  have budget {T : ℕ} {E : Finset ℕ} (d z : ℕ → ℕ)
      (hb : ∀ k ∈ E, 1 ≤ k ∧ k ≤ T ∧ 0 < d k ∧ 5 * d k + 13 * z k ≤ 5 * k)
      (hd : Set.InjOn d E) (hz : Set.InjOn z E) :
      18 * mass E ≤ 5 * mass (Finset.Icc 1 T) + 18 := by
    let charge (j : ℕ) : ℚ := if j = 0 then 324 else 65 * (1 / (j : ℚ))
    have hsum : 324 * mass E ≤
        25 * mass (E.image d) + ∑ j ∈ E.image z, charge j := by
      unfold mass
      rw [Finset.sum_image hd, Finset.sum_image hz, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k hke => ?_
      obtain ⟨hk, _, hdk, h⟩ := hb k hke
      by_cases hzk : z k = 0
      · simp only [charge, hzk, if_pos rfl]
        have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
        have hi : 1 / (k : ℚ) ≤ 1 := by
          simpa using one_div_le_one_div_of_le (by norm_num) hk'
        have hn : (0 : ℚ) ≤ 1 / (d k : ℚ) := by positivity
        linarith only [hi, hn]
      · simp only [charge, if_neg hzk]
        have hkpos : 0 < k := hk
        exact weighted (by exact_mod_cast hkpos) (by exact_mod_cast hdk)
          (by exact_mod_cast Nat.pos_of_ne_zero hzk) (by exact_mod_cast h)
    have hds : E.image d ⊆ Finset.Icc 1 T := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨_, hkt, hdk, h⟩ := hb k hk
      exact Finset.mem_Icc.mpr ⟨hdk, by omega⟩
    have hzs : E.image z ⊆ insert 0 (Finset.Icc 1 T) := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨_, hkt, _, h⟩ := hb k hk
      rw [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hdm : mass (E.image d) ≤ mass (Finset.Icc 1 T) := by
      unfold mass
      refine Finset.sum_le_sum_of_subset_of_nonneg hds fun j _ _ => ?_
      positivity
    have hzm : ∑ j ∈ E.image z, charge j ≤ 324 + 65 * mass (Finset.Icc 1 T) := by
      calc
        _ ≤ ∑ j ∈ insert 0 (Finset.Icc 1 T), charge j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hzs fun j _ _ => ?_
          unfold charge
          split <;> positivity
        _ = _ := by
          unfold mass
          rw [Finset.sum_insert (by simp : 0 ∉ Finset.Icc 1 T), show charge 0 = 324 by rfl,
            Finset.mul_sum]
          refine congrArg (fun q : ℚ => 324 + q) (Finset.sum_congr rfl fun j hj => ?_)
          have hjpos : 0 < j := (Finset.mem_Icc.mp hj).1
          simp only [charge, if_neg hjpos.ne']
    linarith only [hsum, hdm, hzm]

  let Block (S : ℕ → ℕ → ℕ) (n v i k : ℕ) : Prop :=
    ∃ j, j < k ∧ v < S n j ∧ v + S i j = S i k + S n j

  let later (S : ℕ → ℕ → ℕ) (n v T : ℕ) : Finset ℕ :=
    (Icc 1 T).filter fun k => ∃ i, 3 ≤ i ∧ i < n ∧ Block S n v i k

  have second_budget {S : ℕ → ℕ → ℕ} {n v T : ℕ} (h : IsSumArray S) (hn : 2 ≤ n)
      {E : Finset ℕ} (hE : E ⊆ Icc 1 T) (he : ∀ k ∈ E, Block S n v 2 k) :
      18 * mass E ≤ 5 * mass (Icc 1 T) + 18 := by
    classical
    unfold Block at he
    choose! j hj using he
    let d := fun k => S n (j k) - v
    let z := fun k => j k - d k
    have inv (k : ℕ) (hk : k ∈ E) : d k ≤ j k ∧ 5*d k+13*z k ≤ 5*k := by
      obtain ⟨lt,p,eq⟩ := hj k hk
      exact inversion h lt (show 0 < d k by dsimp [d]; omega) (by dsimp [d]; omega)
    have inj : Set.InjOn j E := by
      intro k hk l hl e
      have a := (hj k hk).2.2
      have b := (hj l hl).2.2
      rw [e] at a
      exact row_inj h (by decide : 1 ≤ 2) (by omega)
    apply budget d z
    · intro k hk
      have sub := mem_Icc.mp (hE hk)
      exact ⟨sub.1,sub.2,Nat.sub_pos_of_lt (hj k hk).2.1,(inv k hk).2⟩
    · intro k hk l hl e
      have a := (hj k hk).2.1
      have b := (hj l hl).2.1
      dsimp only [d] at e
      exact inj hk hl (row_inj h (by omega : 1 ≤ n) (by omega))
    · intro k hk l hl e
      have a := (inv k hk).1
      have b := (inv l hl).1
      have c := (hj k hk).2.1
      have f := (hj l hl).2.1
      dsimp only [z,d] at a b e
      apply inj hk hl
      apply displacement_injective h hn
      dsimp only
      omega

  have exceptional {S : ℕ → ℕ → ℕ} {n v T : ℕ} (h : IsSumArray S) (hn : 2 ≤ n) (hv : 0 < v)
      (miss : ∀ k, S n k ≠ v) {E : Finset ℕ} (hE : E ⊆ Icc 1 T)
      (he : ∀ k ∈ E, ∀ i, 2 ≤ i → i < n → ¬ Block S n v i k) :
      E.card ≤ n*(v-1) := by
    classical
    let D := range n ×ˢ Ico 1 v
    let paid := fun k (p : ℕ × ℕ) =>
      (p.1 = 0 ∧ S n k = p.2) ∨ (0 < p.1 ∧ ∃ j, S n j = p.2 ∧ v+S p.1 j = S p.1 k+p.2)
    have cover (k : ℕ) (hk : k ∈ E) : ∃ p ∈ D, paid k p := by
      have pk := (mem_Icc.mp (hE hk)).1
      by_cases low : S n k < v
      · exact ⟨(0,S n k),mem_product.mpr ⟨mem_range.mpr (by omega),
          mem_Ico.mpr ⟨pos h,low⟩⟩,Or.inl ⟨rfl,rfl⟩⟩
      have ex : ∃ i<n, ∃ j<k, v+S i j = S i k+S n j := by
        by_contra! no
        have le := (h.2.2 n k (by omega) pk).2 ⟨hv,no⟩
        have := miss k
        omega
      obtain ⟨i,hi,j,hj,eq⟩ := ex
      have hp : 0 < i := by
        by_contra! e
        rw [show i=0 by omega,h.2.1,h.2.1] at eq
        exact miss j (by omega)
      have lt : S n j < v := by
        by_contra! ge
        have gt : v < S n j := lt_of_le_of_ne ge (miss j).symm
        by_cases big : 2 ≤ i
        · exact he k hk i big hi ⟨j,hj,gt,eq⟩
        rw [show i=1 by omega,first h,first h] at eq
        omega
      exact ⟨(i,S n j),mem_product.mpr ⟨mem_range.mpr hi,mem_Ico.mpr ⟨pos h,lt⟩⟩,
        Or.inr ⟨hp,j,rfl,eq⟩⟩
    choose! f hf using cover
    have uniq {k l : ℕ} {p : ℕ × ℕ} (a : paid k p) (b : paid l p) : k=l := by
      rcases a with ⟨z,eq⟩|⟨nz,j,ej,a⟩ <;> rcases b with ⟨z',eq'⟩|⟨nz',j',ej',b⟩
      · exact row_inj h (by omega : 1 ≤ n) (by omega)
      · omega
      · omega
      · have e : j=j' := row_inj h (by omega : 1 ≤ n) (by omega)
        rw [e] at a
        exact row_inj h (show 1 ≤ p.1 from nz) (by omega)
    have sub : E.card ≤ D.card := by
      refine card_le_card_of_injOn f (fun k hk => (hf k hk).1) ?_
      intro k hk l hl e
      exact uniq (e ▸ (hf k hk).2 : paid k (f l)) (hf l hl).2
    simpa [D] using sub

  /- Missing one candidate forces at least 13/18 of the logarithmic weight
  to be covered by rows from three upward, up to a finite explicit loss. -/
  have residual {S : ℕ → ℕ → ℕ} {n v : ℕ} (h : IsSumArray S) (hn : 2 ≤ n) (hv : 0 < v)
      (miss : ∀ k, S n k ≠ v) (T : ℕ) :
      13 * mass (Icc 1 T) ≤ 18 * mass (later S n v T) + 18 * ((n*(v-1) : ℕ) : ℚ) + 18 := by
    classical
    let D := Icc 1 T
    let E := D.filter fun k => Block S n v 2 k
    let U := D.filter fun k => ∀ i, (2 ≤ i ∧ i < n) → ¬ Block S n v i k
    have he := second_budget (v:=v) h hn (show E ⊆ Icc 1 T from filter_subset _ _)
      (fun _ hk => (mem_filter.mp hk).2)
    have hu := exceptional h hn hv miss (show U ⊆ Icc 1 T from filter_subset _ _)
      (fun _ hk i a b => (mem_filter.mp hk).2 i ⟨a,b⟩)
    have hu' : mass U ≤ ((n*(v-1) : ℕ) : ℚ) := by
      calc
        _ ≤ ∑ _k ∈ U, (1 : ℚ) := by
          apply sum_le_sum
          intro k hk
          have hk' := (mem_Icc.mp (mem_filter.mp hk).1).1
          exact one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 1)
            (by exact_mod_cast hk') |>.trans (by norm_num)
        _ = (U.card : ℚ) := by simp
        _ ≤ _ := by exact_mod_cast hu
    have total : mass D ≤ mass (later S n v T) + mass E + mass U := by
      unfold mass later E U
      rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib,← sum_add_distrib]
      apply sum_le_sum
      intro k _
      have alt : (∃ i, 3 ≤ i ∧ i<n ∧ Block S n v i k) ∨ Block S n v 2 k ∨
          (∀ i, (2 ≤ i ∧ i < n) → ¬ Block S n v i k) := by
        by_cases all : ∀ i, 2 ≤ i → i<n → ¬ Block S n v i k
        · exact Or.inr (Or.inr (fun i hi => all i hi.1 hi.2))
        push Not at all
        obtain ⟨i,hi,hl,b⟩ := all
        by_cases e : i=2
        · exact Or.inr (Or.inl (e ▸ b))
        exact Or.inl ⟨i,by omega,hl,b⟩
      have hp : (0:ℚ) ≤ 1 / (k : ℚ) := by positivity
      split_ifs <;> first | linarith only [hp] | (rcases alt with ha | ha | ha <;> contradiction)
    unfold D at total
    linarith only [total,hu',he]

  by_cases small : m ≤ 5
  · obtain ⟨T,ht⟩ := thin R hr m hm small w hw
    exact (not_lt_of_ge (residual hr hm hw absent T)) ht
  obtain ⟨T,E,he,large,clear⟩ := records R hr m (by omega) previous w hw
  refine (not_lt_of_ge (exceptional hr hm hw absent he ?_)) large
  intro k hk i hi hl witness
  obtain ⟨j,hj,drop,eq⟩ := witness
  by_cases e : i = 2
  · subst i
    have cap := (clear k hk).1 j hj
    omega
  exact (clear k hk).2 i (by omega) hl j hj drop eq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a402170.main := by
  intro thin records S h n hn
  have onto (m : ℕ) : 1 ≤ m → Function.Surjective (fun k : ℕ => S m k-1) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm x
      by_cases e : m = 1
      · exact ⟨x,by simp [e,first h]⟩
      have hm2 : 2 ≤ m := by omega
      by_contra no
      have miss : ∀ j : ℕ, S m j - 1 ≠ x := fun j eq => no ⟨j,eq⟩
      have absent (j : ℕ) : S m j ≠ x+1 := by
        have := miss j
        omega
      exact criteria h hm2 (Nat.succ_pos x) absent thin records
        (fun i hi lt => ih i lt hi)
  refine ⟨?_,onto n hn⟩
  intro i j he
  have pi := pos h (n:=n) (k:=i)
  have pj := pos h (n:=n) (k:=j)
  dsimp only at he
  exact row_inj h hn (by omega)

end OMA.R_oeis_a402170_R2
