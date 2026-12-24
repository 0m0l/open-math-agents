import OMAStatements.S_mo_423445
import Mathlib

open OMA.S_mo_423445

namespace OMA.P_mo_423445

lemma axis01 (q : PluckerVec) : ProjEq q lineE0E1 ↔
    q.p01 ≠ 0 ∧ q.p02 = 0 ∧ q.p03 = 0 ∧ q.p12 = 0 ∧ q.p13 = 0 ∧ q.p23 = 0 := by
  simp only [ProjEq, lineE0E1, mul_one, mul_zero, mul_eq_zero]
  constructor
  · grind
  · rintro ⟨h, h02, h03, h12, h13, h23⟩
    exact ⟨1, q.p01, by decide, h, one_mul _, Or.inr h02, Or.inr h03, Or.inr h12, Or.inr h13, Or.inr h23⟩

lemma axis23 (q : PluckerVec) : ProjEq q lineE2E3 ↔
    q.p23 ≠ 0 ∧ q.p01 = 0 ∧ q.p02 = 0 ∧ q.p03 = 0 ∧ q.p12 = 0 ∧ q.p13 = 0 := by
  simp only [ProjEq, lineE2E3, mul_one, mul_zero, mul_eq_zero]
  constructor
  · grind
  · rintro ⟨h, h01, h02, h03, h12, h13⟩
    exact ⟨1, q.p23, by decide, h, Or.inr h01, Or.inr h02, Or.inr h03, Or.inr h12, Or.inr h13, one_mul _⟩

lemma axesBC (q : PluckerVec) (hq : q.OnGrassmannian) :
    (q.p01 = 0 ∧ q.p03 = 0 ∧ q.p12 = 0 ∧ q.p23 = 0) ↔
      ProjEq q lineE1E3 ∨ ProjEq q lineE0E2 := by
  simp only [ProjEq, lineE1E3, lineE0E2, mul_one, mul_zero, mul_eq_zero]
  constructor
  · rintro ⟨h01, h03, h12, h23⟩
    have hn : q.p02 ≠ 0 ∨ q.p13 ≠ 0 := by
      simpa [PluckerVec.IsNonzero, h01, h03, h12, h23] using hq.1
    have hz : q.p02 = 0 ∨ q.p13 = 0 := by
      simpa [h01, h03, h12, h23, mul_eq_zero] using hq.2
    rcases hn with h | h
    · right
      have h13 := hz.resolve_left h
      exact ⟨1, q.p02, by decide, h, Or.inr h01, one_mul _, Or.inr h03, Or.inr h12, Or.inr h13, Or.inr h23⟩
    · left
      have h02 := hz.resolve_right h
      exact ⟨1, q.p13, by decide, h, Or.inr h01, Or.inr h02, Or.inr h03, Or.inr h12, one_mul _, Or.inr h23⟩
  · grind

def shifted (s k n : Nat) : Nat := if s ≤ n then choose (n - s) k else 0

lemma sum_shifted (s k n : Nat) :
    sumRange n (shifted s k) = shifted s (k + 1) n := by
  induction n with
  | zero =>
    by_cases h : s = 0
    · simp [h, sumRange, shifted, choose]
    · simp [sumRange, shifted, show ¬ s ≤ 0 by omega]
  | succ n ih =>
    rw [sumRange, ih]
    by_cases h : s ≤ n
    · have hs : s ≤ n + 1 := by omega
      have he : n + 1 - s = (n - s) + 1 := by omega
      simp [shifted, h, hs, he, choose, Nat.add_comm]
    · by_cases hs : s ≤ n + 1
      · simp [shifted, h, hs, show n + 1 - s = 0 by omega, choose]
      · simp [shifted, h, hs]

def near (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => f n

def far (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRange n f

def step (f : Nat → Bool → Nat) (n : Nat) : Nat :=
  sumRange n fun i => f i (n == i + 1)

lemma split_step (f : Nat → Bool → Nat) (n : Nat) :
    step f n = near (fun i => f i true) n + far (fun i => f i false) n := by
  cases n with
  | zero => rfl
  | succ n =>
    have hf (m : Nat) (hm : m ≤ n) :
        sumRange m (fun i => f i (n + 1 == i + 1)) = sumRange m (fun i => f i false) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        change (sumRange m (fun i => f i (n + 1 == i + 1)) + f m (n + 1 == m + 1)) =
          sumRange m (fun i => f i false) + f m false
        rw [ih (by omega), show (n + 1 == m + 1) = false by simp; omega]
    change (sumRange n (fun i => f i (n + 1 == i + 1)) + f n (n + 1 == n + 1)) =
      f n true + sumRange n (fun i => f i false)
    rw [hf n le_rfl]
    simp [Nat.add_comm]

lemma sum_add (f g : Nat → Nat) (n : Nat) : sumRange n (fun i => f i + g i) =
    sumRange n f + sumRange n g := by
  induction n <;> simp [sumRange, *, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

lemma sum_mul (f : Nat → Nat) (w n : Nat) : sumRange n (fun i => f i * w) =
    sumRange n f * w := by
  induction n <;> simp [sumRange, *, Nat.add_mul]

lemma near_add (f g : Nat → Nat) (n : Nat) : near (fun i => f i + g i) n =
    near f n + near g n := by cases n <;> rfl

lemma far_add (f g : Nat → Nat) (n : Nat) : far (fun i => f i + g i) n =
    far f n + far g n := by cases n <;> simp [far, sum_add]

lemma near_mul (f : Nat → Nat) (w n : Nat) : near (fun i => f i * w) n =
    near f n * w := by cases n <;> simp [near]

lemma far_mul (f : Nat → Nat) (w n : Nat) : far (fun i => f i * w) n =
    far f n * w := by cases n <;> simp [far, sum_mul]

lemma near_shifted (s k n : Nat) : near (shifted s k) n = shifted (s + 1) k n := by
  cases n <;> simp [near, shifted, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

lemma far_shifted (s k n : Nat) : far (shifted s k) n = shifted (s + 1) (k + 1) n := by
  cases n <;> simp [far, sum_shifted, shifted, Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

lemma weighted (d : Nat) (w : Bool → Bool → Bool → Nat) :
    sumQuads d (fun i j k l => w (j == i + 1) (k == j + 1) (l == k + 1)) =
    shifted 3 1 d * w true true true +
    shifted 3 2 d * (w true true false + w true false true + w false true true) +
    shifted 3 3 d * (w true false false + w false true false + w false false true) +
    shifted 3 4 d * w false false false := by
  change sumRange d (fun l => step (fun k c => step (fun j b =>
    step (fun _ a => w a b c) j) k) l) = _
  simp only [split_step]
  have hn (v j : Nat) : near (fun _ => v) j = shifted 1 0 j * v := by
    cases j <;> simp [near, shifted, choose]
  have hf (v j : Nat) : far (fun _ => v) j = shifted 1 1 j * v := by
    have he : (fun _ : Nat => v) = fun i => shifted 0 0 i * v := by
      funext i
      simp [shifted, choose]
    rw [he, far_mul, far_shifted]
  simp only [hn, hf, near_add, far_add, near_mul, far_mul, near_shifted, far_shifted,
    sum_add, sum_mul, sum_shifted]
  ring

def kind : Bool → Bool → Bool → QuadType
  | false, false, false => .skew4
  | true, false, false | false, true, false | false, false, true => .onePair
  | true, false, true => .twoDisjPairs
  | true, true, false | false, true, true => .chain3Plus1
  | true, true, true => .chain4

lemma kind_eq (i j k l : Nat) :
    classifyQuad i j k l = kind (j == i + 1) (k == j + 1) (l == k + 1) := by
  unfold classifyQuad
  cases (j == i + 1) <;> cases (k == j + 1) <;> cases (l == k + 1) <;> rfl

lemma counts (d : Nat) :
    countQuads d .skew4 = shifted 3 4 d ∧ countQuads d .onePair = 3 * shifted 3 3 d ∧
    countQuads d .twoDisjPairs = shifted 3 2 d ∧ countQuads d .chain3Plus1 = 2 * shifted 3 2 d ∧
    countQuads d .chain4 = shifted 3 1 d := by
  simp only [countQuads, kind_eq]
  rw [weighted d (fun a b c => if kind a b c == .skew4 then 1 else 0),
    weighted d (fun a b c => if kind a b c == .onePair then 1 else 0),
    weighted d (fun a b c => if kind a b c == .twoDisjPairs then 1 else 0),
    weighted d (fun a b c => if kind a b c == .chain3Plus1 then 1 else 0),
    weighted d (fun a b c => if kind a b c == .chain4 then 1 else 0)]
  simp [kind, mul_comm]

lemma total (d : Nat) : totalSmoothQuadrisecants d =
    2 * shifted 3 4 d + 3 * shifted 3 3 d + shifted 3 2 d := by
  simp only [totalSmoothQuadrisecants, kind_eq]
  rw [weighted d (fun a b c => smoothTransversalCount (kind a b c))]
  simp [kind, smoothTransversalCount]
  ring

lemma choose_nat (n k : Nat) : choose n k = n.choose k := by
  induction n generalizing k <;> cases k <;>
    simp [choose, Nat.choose_succ_succ, *]

lemma partition (d : Nat) : shifted 3 4 d + 3 * shifted 3 3 d +
    shifted 3 2 d + 2 * shifted 3 2 d + shifted 3 1 d = choose d 4 := by
  by_cases h : 3 ≤ d
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [shifted, show 3 ≤ 3 + n by omega, if_true, show 3 + n - 3 = n by omega]
    rw [show 3 + n = n + 3 by omega]
    simp only [choose, Nat.reduceAdd]
    omega
  · interval_cases d <;> decide

lemma cayley (d : Nat) (hd : 4 ≤ d) :
    12 * totalSmoothQuadrisecants d = (d - 2) * (d - 3) * (d - 3) * (d - 4) := by
  rw [total]
  simp only [shifted, show 3 ≤ d by omega, if_true, choose_nat]
  have h2 := Nat.descFactorial_eq_factorial_mul_choose (d - 3) 2
  have h3 := Nat.descFactorial_eq_factorial_mul_choose (d - 3) 3
  have h4 := Nat.descFactorial_eq_factorial_mul_choose (d - 3) 4
  simp only [Nat.descFactorial_succ, Nat.factorial_succ,
    Nat.factorial_zero, Nat.reduceAdd, Nat.reduceMul, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at h2 h3 h4
  by_cases h6 : 6 ≤ d
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h6
    simp only [show 6 + n - 2 = n + 4 by omega, show 6 + n - 3 = n + 3 by omega,
      show 6 + n - 4 = n + 2 by omega, show n + 3 - 1 = n + 2 by omega,
      show n + 3 - 2 = n + 1 by omega, show n + 3 - 3 = n by omega] at *
    nlinarith only [h2, h3, h4]
  · interval_cases d <;> decide

lemma wong (d : Nat) (hd : 2 ≤ d) :
    2 * choose d 4 = totalSmoothQuadrisecants d + (d - 2) * choose (d - 2) 2 := by
  by_cases h4 : 4 ≤ d
  · have hc := cayley d h4
    rw [choose_nat, choose_nat]
    have ha := Nat.descFactorial_eq_factorial_mul_choose d 4
    have hb := Nat.descFactorial_eq_factorial_mul_choose (d - 2) 2
    have hb' := congrArg (fun x : Nat => 6 * (d - 2) * x) hb
    simp only [Nat.descFactorial_succ, Nat.factorial_succ,
      Nat.factorial_zero, Nat.reduceAdd, Nat.reduceMul, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at ha hb'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h4
    simp only [show 4 + n - 1 = n + 3 by omega, show 4 + n - 2 = n + 2 by omega,
      show 4 + n - 3 = n + 1 by omega, show 4 + n - 4 = n by omega,
      show n + 2 - 1 = n + 1 by omega] at *
    nlinarith only [hc, ha, hb']
  · interval_cases d <;> decide

end OMA.P_mo_423445

open OMA.P_mo_423445

theorem OMA.solution : type_of% @OMA.S_mo_423445.main := by
  simp [PluckerVec.OnGrassmannian, PluckerVec.IsNonzero, LinesMeet, pluckerPair,
    PassesThroughE1, PassesThroughE2, PassesThroughE3, skewA0, skewA1, skewA2, skewA3,
    lineE0E1, lineE0E2, lineE1E2, lineE1E3, lineE2E3, lineB2, lineB3, lineC3]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, cayley, wong⟩
  · change ¬ ProjEq lineE0E1 lineE2E3
    simp [axis23, lineE0E1]
  · intro q hn hg
    change _ ↔ ProjEq q lineE0E1 ∨ ProjEq q lineE2E3
    rw [axis01, axis23]
    constructor
    · rintro ⟨h13, h1, h2, h3⟩
      have h02 : q.p02 = 0 := by omega
      have h03 : q.p03 = 0 := by omega
      have h12 : q.p12 = 0 := by omega
      have hn' : q.p01 ≠ 0 ∨ q.p23 ≠ 0 := by simpa [h02, h03, h12, h13] using hn
      have hz : q.p01 = 0 ∨ q.p23 = 0 := by simpa [h02, h03, h12, h13, mul_eq_zero] using hg
      simp [h02, h03, h12, h13]
      tauto
    · rintro (⟨_, h02, h03, h12, h13, _⟩ | ⟨_, _, h02, h03, h12, h13⟩) <;>
        simp [h02, h03, h12, h13]
  · intro q hn hg
    change _ ↔ ProjEq q lineE1E3 ∨ ProjEq q lineE0E2
    rw [← axesBC q ⟨hn, hg⟩]
    omega
  · intro q hn hg
    change _ ↔ ProjEq q lineE1E3 ∨ ProjEq q lineE0E2
    rw [← axesBC q ⟨hn, hg⟩]
    omega
  · intro q _ hg h23 h03 h01
    simpa [h23, h03, h01, mul_eq_zero] using hg
  · intro d
    by_cases h : 3 ≤ d
    · obtain ⟨h1, h2, h3, h4, h5⟩ := counts d
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [shifted, h] using h1
      · simpa [shifted, h] using h2
      · simpa [shifted, h] using h3
      · simpa [shifted, h] using h4
      · intro _
        simpa [shifted, h, choose_nat] using h5
      · rw [h1, h2, h3, h4, h5]
        exact partition d
    · interval_cases d <;> decide
