import OMAStatements.S_mo_423445
import Mathlib

open OMA.S_mo_423445

namespace OMA.Mo423445

private theorem sum_congr {f g : Nat → Nat} (n : Nat)
    (h : ∀ i, i < n → f i = g i) : sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange, sumRange, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem sum_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange, ih]; omega

private theorem sum_mul (n : Nat) (f : Nat → Nat) (a : Nat) :
    sumRange n (fun i => f i * a) = sumRange n f * a := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp only [sumRange, ih, add_mul]

private theorem sum_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n <;> simp [sumRange, *]

private theorem sq_add (n : Nat) (f g : Nat → Nat → Nat → Nat → Nat) :
    sumQuads n (fun i j k l => f i j k l + g i j k l) =
      sumQuads n f + sumQuads n g := by
  simp only [sumQuads, sum_add]

private theorem sq_mul (n : Nat) (f : Nat → Nat → Nat → Nat → Nat) (a : Nat) :
    sumQuads n (fun i j k l => f i j k l * a) = sumQuads n f * a := by
  simp only [sumQuads, sum_mul]

private def mask (b : Bool) (i j : Nat) : Nat :=
  if (j == i + 1) = b then 1 else 0

private def edge (b : Bool) (f : Nat → Nat) (n : Nat) : Nat :=
  sumRange n (fun i => f i * mask b i n)

private theorem edge_true (f : Nat → Nat) (n : Nat) :
    edge true f (n + 1) = f n := by
  have h : sumRange n (fun i => f i * mask true i (n + 1)) = 0 := by
    rw [← sum_zero n]
    apply sum_congr
    intro i hi
    simp [mask, show n ≠ i by omega]
  rw [edge, sumRange, h]
  simp [mask]

private theorem edge_false (f : Nat → Nat) (n : Nat) :
    edge false f (n + 1) = sumRange n f := by
  simp only [edge, sumRange, mask, beq_self_eq_true, Bool.true_eq_false,
    if_false, mul_zero, add_zero]
  apply sum_congr
  intro i hi
  simp [show n ≠ i by omega]

private theorem sum_edge_true (f : Nat → Nat) (n : Nat) :
    sumRange n (edge true f) = sumRange (n - 1) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change sumRange (n + 1) (edge true f) + edge true f (n + 1) =
        sumRange n f + f n
      rw [edge_true, ih]
      rfl

private theorem sum_edge_false (f : Nat → Nat) (n : Nat) :
    sumRange n (edge false f) = sumRange (n - 1) (fun j => sumRange j f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change sumRange (n + 1) (edge false f) + edge false f (n + 1) =
        sumRange n (fun j => sumRange j f) + sumRange n f
      rw [edge_false, ih]
      rfl

private theorem hockey (s k n : Nat) (hk : k ≠ 0) :
    sumRange n (fun j => (j - s).choose k) = (n - s).choose (k + 1) := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    rw [sumRange, ih]
    by_cases h : s ≤ n
    · rw [show n + 1 - s = (n - s) + 1 by omega, Nat.choose_succ_succ']
      omega
    · rw [show n - s = 0 by omega, show n + 1 - s = 0 by omega,
        Nat.choose_eq_zero_of_lt (by omega : 0 < k)]
      simp

private theorem edge_pref {f : Nat → Nat} {s k : Nat}
    (h : ∀ n, sumRange n f = (n - s).choose k) (hk : k ≠ 0) (b : Bool) (n : Nat) :
    sumRange n (edge b f) = (n - (s + 1)).choose (k + if b then 0 else 1) := by
  cases b
  · simp only [Bool.false_eq_true, if_false, sum_edge_false, h, hockey s k _ hk]
    rw [show n - 1 - s = n - (s + 1) by omega]
  · simp only [if_true, add_zero, sum_edge_true, h]
    rw [show n - 1 - s = n - (s + 1) by omega]

private theorem base_pref (n : Nat) :
    sumRange n (fun _ => 1) = (n - 0).choose 1 := by
  induction n <;> simp_all [sumRange, Nat.choose_one_right]

private def basis (a b c : Bool) (i j k l : Nat) : Nat :=
  mask a i j * mask b j k * mask c k l

private theorem basis_count (a b c : Bool) (n : Nat) :
    sumQuads n (basis a b c) = (n - 3).choose
      (1 + (if a then 0 else 1) + (if b then 0 else 1) + (if c then 0 else 1)) := by
  simp only [sumQuads, basis, sum_mul]
  have h₁ := edge_pref base_pref (by decide) a
  have h₂ := edge_pref h₁ (by cases a <;> decide) b
  have h₃ := edge_pref h₂ (by cases a <;> cases b <;> decide) c n
  change sumRange n (fun l =>
    sumRange l (fun k => sumRange k (fun j =>
      sumRange j (fun i => 1 * mask a i j) * mask b j k) * mask c k l)) = _ at h₃
  simpa only [one_mul] using h₃

private theorem choose_agrees (n k : Nat) : choose n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih => cases k <;> simp [choose, Nat.choose_succ_succ, ih]

private theorem weighted (n : Nat) (w : Bool → Bool → Bool → Nat) :
    sumQuads n (fun i j k l => w (j == i + 1) (k == j + 1) (l == k + 1)) =
      sumQuads n (basis false false false) * w false false false +
      sumQuads n (basis false false true) * w false false true +
      sumQuads n (basis false true false) * w false true false +
      sumQuads n (basis false true true) * w false true true +
      sumQuads n (basis true false false) * w true false false +
      sumQuads n (basis true false true) * w true false true +
      sumQuads n (basis true true false) * w true true false +
      sumQuads n (basis true true true) * w true true true := by
  rw [← sq_mul, ← sq_mul, ← sq_mul, ← sq_mul, ← sq_mul, ← sq_mul, ← sq_mul, ← sq_mul]
  simp only [← sq_add]
  congr 1
  funext i j k l
  simp only [basis, mask]
  generalize (j == i + 1) = a, (k == j + 1) = b, (l == k + 1) = c
  cases a <;> cases b <;> cases c <;> simp

private def flagType : Bool → Bool → Bool → QuadType
  | false, false, false => .skew4
  | true,  false, false => .onePair
  | false, true,  false => .onePair
  | false, false, true  => .onePair
  | true,  false, true  => .twoDisjPairs
  | true,  true,  false => .chain3Plus1
  | false, true,  true  => .chain3Plus1
  | true,  true,  true  => .chain4

private theorem skew4_formula (n : Nat) :
    countQuads n .skew4 = (n - 3).choose 4 := by
  change sumQuads n (fun i j k l => if flagType (j == i + 1) (k == j + 1)
    (l == k + 1) == .skew4 then 1 else 0) = _
  rw [weighted n (fun a b c => if flagType a b c == .skew4 then 1 else 0)]
  simp [basis_count, flagType]

private theorem onePair_formula (n : Nat) :
    countQuads n .onePair = 3 * (n - 3).choose 3 := by
  change sumQuads n (fun i j k l => if flagType (j == i + 1) (k == j + 1)
    (l == k + 1) == .onePair then 1 else 0) = _
  rw [weighted n (fun a b c => if flagType a b c == .onePair then 1 else 0)]
  simp [basis_count, flagType]; ring

private theorem twoDisjPairs_formula (n : Nat) :
    countQuads n .twoDisjPairs = (n - 3).choose 2 := by
  change sumQuads n (fun i j k l => if flagType (j == i + 1) (k == j + 1)
    (l == k + 1) == .twoDisjPairs then 1 else 0) = _
  rw [weighted n (fun a b c => if flagType a b c == .twoDisjPairs then 1 else 0)]
  simp [basis_count, flagType]

private theorem chain3Plus1_formula (n : Nat) :
    countQuads n .chain3Plus1 = 2 * (n - 3).choose 2 := by
  change sumQuads n (fun i j k l => if flagType (j == i + 1) (k == j + 1)
    (l == k + 1) == .chain3Plus1 then 1 else 0) = _
  rw [weighted n (fun a b c => if flagType a b c == .chain3Plus1 then 1 else 0)]
  simp [basis_count, flagType]; ring

private theorem chain4_formula (n : Nat) :
    countQuads n .chain4 = (n - 3).choose 1 := by
  change sumQuads n (fun i j k l => if flagType (j == i + 1) (k == j + 1)
    (l == k + 1) == .chain4 then 1 else 0) = _
  rw [weighted n (fun a b c => if flagType a b c == .chain4 then 1 else 0)]
  simp [basis_count, flagType]

private theorem total_formula (n : Nat) :
    totalSmoothQuadrisecants n = 2 * (n - 3).choose 4 + 3 * (n - 3).choose 3 +
      (n - 3).choose 2 := by
  change sumQuads n (fun i j k l => smoothTransversalCount
    (flagType (j == i + 1) (k == j + 1) (l == k + 1))) = _
  rw [weighted n (fun a b c => smoothTransversalCount (flagType a b c))]
  simp [basis_count, flagType, smoothTransversalCount]; ring

private theorem proj0 (a b c d e f : Int) :
    ProjEq ⟨a, b, c, d, e, f⟩ lineE0E1 ↔
      a ≠ 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  simp only [ProjEq, lineE0E1, mul_one, mul_zero, mul_eq_zero]
  constructor
  · rintro ⟨x, y, hx, hy, h₀, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨fun hz => hy (by simpa [hz] using h₀.symm), h₁.resolve_left hx,
      h₂.resolve_left hx, h₃.resolve_left hx, h₄.resolve_left hx, h₅.resolve_left hx⟩
  · rintro ⟨h, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨1, a, by decide, h, one_mul _, Or.inr rfl, Or.inr rfl, Or.inr rfl,
      Or.inr rfl, Or.inr rfl⟩

private theorem proj1 (a b c d e f : Int) :
    ProjEq ⟨a, b, c, d, e, f⟩ lineE0E2 ↔
      a = 0 ∧ b ≠ 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  simp only [ProjEq, lineE0E2, mul_one, mul_zero, mul_eq_zero]
  constructor
  · rintro ⟨x, y, hx, hy, h₀, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨h₀.resolve_left hx, fun hz => hy (by simpa [hz] using h₁.symm),
      h₂.resolve_left hx, h₃.resolve_left hx, h₄.resolve_left hx, h₅.resolve_left hx⟩
  · rintro ⟨rfl, h, rfl, rfl, rfl, rfl⟩
    exact ⟨1, b, by decide, h, Or.inr rfl, one_mul _, Or.inr rfl, Or.inr rfl,
      Or.inr rfl, Or.inr rfl⟩

private theorem proj4 (a b c d e f : Int) :
    ProjEq ⟨a, b, c, d, e, f⟩ lineE1E3 ↔
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e ≠ 0 ∧ f = 0 := by
  simp only [ProjEq, lineE1E3, mul_one, mul_zero, mul_eq_zero]
  constructor
  · rintro ⟨x, y, hx, hy, h₀, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨h₀.resolve_left hx, h₁.resolve_left hx, h₂.resolve_left hx,
      h₃.resolve_left hx, fun hz => hy (by simpa [hz] using h₄.symm), h₅.resolve_left hx⟩
  · rintro ⟨rfl, rfl, rfl, rfl, h, rfl⟩
    exact ⟨1, e, by decide, h, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl,
      one_mul _, Or.inr rfl⟩

private theorem proj5 (a b c d e f : Int) :
    ProjEq ⟨a, b, c, d, e, f⟩ lineE2E3 ↔
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f ≠ 0 := by
  simp only [ProjEq, lineE2E3, mul_one, mul_zero, mul_eq_zero]
  constructor
  · rintro ⟨x, y, hx, hy, h₀, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨h₀.resolve_left hx, h₁.resolve_left hx, h₂.resolve_left hx,
      h₃.resolve_left hx, h₄.resolve_left hx, fun hz => hy (by simpa [hz] using h₅.symm)⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, h⟩
    exact ⟨1, f, by decide, h, Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr rfl,
      Or.inr rfl, one_mul _⟩

private theorem on_A (q : PluckerVec) (hq : q.OnGrassmannian) :
    (LinesMeet q skewA0 ∧ LinesMeet q skewA1 ∧ LinesMeet q skewA2 ∧ LinesMeet q skewA3) ↔
      (ProjEq q lineE0E1 ∨ ProjEq q lineE2E3) := by
  rcases q with ⟨a, b, c, d, e, f⟩
  simp only [proj0, proj5]
  constructor
  · intro hm
    simp [LinesMeet, pluckerPair, skewA0, skewA1, skewA2, skewA3] at hm
    have hb : b = 0 := by omega
    have hc : c = 0 := by omega
    have hd : d = 0 := by omega
    have he : e = 0 := by omega
    subst b c d e
    rcases hq with ⟨hn, hp⟩
    simp [PluckerVec.IsNonzero] at hn
    simp [mul_eq_zero] at hp
    aesop
  · rintro (⟨_, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, _⟩) <;>
      simp [LinesMeet, pluckerPair, skewA0, skewA1, skewA2, skewA3]

private theorem on_B (q : PluckerVec) (hq : q.OnGrassmannian) :
    (LinesMeet q lineE0E1 ∧ LinesMeet q lineE1E2 ∧ LinesMeet q lineB2 ∧ LinesMeet q lineB3) ↔
      (ProjEq q lineE1E3 ∨ ProjEq q lineE0E2) := by
  rcases q with ⟨a, b, c, d, e, f⟩
  simp only [proj4, proj1]
  constructor
  · intro hm
    simp [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineB2, lineB3] at hm
    have ha : a = 0 := by omega
    have hc : c = 0 := by omega
    have hd : d = 0 := by omega
    have hf : f = 0 := by omega
    subst a c d f
    rcases hq with ⟨hn, hp⟩
    simp [PluckerVec.IsNonzero] at hn
    simp [mul_eq_zero] at hp
    aesop
  · rintro (⟨rfl, rfl, rfl, rfl, _, rfl⟩ | ⟨rfl, _, rfl, rfl, rfl, rfl⟩) <;>
      simp [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineB2, lineB3]

private theorem on_C (q : PluckerVec) (hq : q.OnGrassmannian) :
    (LinesMeet q lineE0E1 ∧ LinesMeet q lineE1E2 ∧ LinesMeet q lineB2 ∧ LinesMeet q lineC3) ↔
      (ProjEq q lineE1E3 ∨ ProjEq q lineE0E2) := by
  rcases q with ⟨a, b, c, d, e, f⟩
  simp only [proj4, proj1]
  constructor
  · intro hm
    simp [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineB2, lineC3] at hm
    have ha : a = 0 := by omega
    have hc : c = 0 := by omega
    have hd : d = 0 := by omega
    have hf : f = 0 := by omega
    subst a c d f
    rcases hq with ⟨hn, hp⟩
    simp [PluckerVec.IsNonzero] at hn
    simp [mul_eq_zero] at hp
    aesop
  · rintro (⟨rfl, rfl, rfl, rfl, _, rfl⟩ | ⟨rfl, _, rfl, rfl, rfl, rfl⟩) <;>
      simp [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineB2, lineC3]

private theorem on_D (q : PluckerVec) (hq : q.OnGrassmannian)
    (h₁ : LinesMeet q lineE0E1) (h₂ : LinesMeet q lineE1E2)
    (h₃ : LinesMeet q lineE2E3) : PassesThroughE1 q ∨ PassesThroughE2 q := by
  rcases q with ⟨a, b, c, d, e, f⟩
  simp [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineE2E3] at h₁ h₂ h₃
  subst a c f
  simpa [PassesThroughE1, PassesThroughE2, mul_eq_zero] using hq.2

private theorem pascal3 (n : Nat) :
    (n + 3).choose 4 = n.choose 4 + 3 * n.choose 3 + 3 * n.choose 2 + n := by
  rw [Nat.choose_succ_succ' (n + 2) 3,
    Nat.choose_succ_succ' (n + 1) 2, Nat.choose_succ_succ' (n + 1) 3,
    Nat.choose_succ_succ' n 1, Nat.choose_succ_succ' n 2, Nat.choose_succ_succ' n 3,
    Nat.choose_one_right]
  ring

private theorem all_counts (d : Nat) :
    countQuads d .skew4 + countQuads d .onePair + countQuads d .twoDisjPairs +
      countQuads d .chain3Plus1 + countQuads d .chain4 = choose d 4 := by
  rw [skew4_formula, onePair_formula, twoDisjPairs_formula, chain3Plus1_formula,
    chain4_formula, Nat.choose_one_right, choose_agrees]
  by_cases h : 3 ≤ d
  · have hd : d = d - 3 + 3 := by omega
    conv_rhs => rw [hd, pascal3]
    ring
  · have hd : d - 3 = 0 := by omega
    rw [hd, Nat.choose_eq_zero_of_lt (by omega : d < 4)]
    decide

private theorem choose2 (n : Nat) :
    2 * (n + 2).choose 2 = (n + 2) * (n + 1) := by
  have h := Nat.add_one_mul_choose_eq (n + 1) 1
  rw [Nat.choose_one_right] at h
  simpa only [mul_comm] using h.symm

private theorem choose3 (n : Nat) :
    6 * (n + 3).choose 3 = (n + 3) * (n + 2) * (n + 1) := by
  calc
    _ = 2 * ((n + 3).choose 3 * 3) := by ring
    _ = (n + 3) * (2 * (n + 2).choose 2) := by
      rw [← Nat.add_one_mul_choose_eq (n + 2) 2]
      ring
    _ = _ := by rw [choose2]; ring

private theorem choose4 (n : Nat) :
    24 * (n + 4).choose 4 = (n + 4) * (n + 3) * (n + 2) * (n + 1) := by
  calc
    _ = 6 * ((n + 4).choose 4 * 4) := by ring
    _ = (n + 4) * (6 * (n + 3).choose 3) := by
      rw [← Nat.add_one_mul_choose_eq (n + 3) 3]
      ring
    _ = _ := by rw [choose3]; ring

private theorem cayley (d : Nat) (hd : 4 ≤ d) :
    12 * totalSmoothQuadrisecants d = (d - 2) * (d - 3) * (d - 3) * (d - 4) := by
  by_cases h : 7 ≤ d
  · let n := d - 7
    have e : d = n + 7 := by dsimp [n]; omega
    rw [total_formula, e]
    change 12 * (2 * (n + 4).choose 4 + 3 * (n + 4).choose 3 + (n + 4).choose 2) =
      (n + 5) * (n + 4) * (n + 4) * (n + 3)
    calc
      _ = 24 * (n + 4).choose 4 + 6 * (6 * (n + 4).choose 3) +
          6 * (2 * (n + 4).choose 2) := by ring
      _ = _ := by rw [choose4 n, choose3 (n + 1), choose2 (n + 2)]; ring
  · interval_cases d <;> decide

private theorem wong (d : Nat) (hd : 2 ≤ d) :
    2 * choose d 4 = totalSmoothQuadrisecants d + (d - 2) * choose (d - 2) 2 := by
  by_cases h : 7 ≤ d
  · let n := d - 7
    have e : d = n + 7 := by dsimp [n]; omega
    rw [choose_agrees, choose_agrees, total_formula, e]
    change 2 * (n + 7).choose 4 =
      2 * (n + 4).choose 4 + 3 * (n + 4).choose 3 + (n + 4).choose 2 +
        (n + 5) * (n + 5).choose 2
    have he :
        12 * (2 * (n + 7).choose 4) =
          12 * (2 * (n + 4).choose 4 + 3 * (n + 4).choose 3 + (n + 4).choose 2 +
            (n + 5) * (n + 5).choose 2) := by
      calc
        _ = 24 * (n + 7).choose 4 := by ring
        _ = (n + 7) * (n + 6) * (n + 5) * (n + 4) := choose4 (n + 3)
        _ = 24 * (n + 4).choose 4 + 6 * (6 * (n + 4).choose 3) +
              6 * (2 * (n + 4).choose 2) + 6 * ((n + 5) * (2 * (n + 5).choose 2)) := by
            rw [choose4 n, choose3 (n + 1), choose2 (n + 2), choose2 (n + 3)]
            ring
        _ = _ := by ring
    omega
  · interval_cases d <;> decide

end OMA.Mo423445

open OMA.Mo423445

theorem OMA.solution : type_of% @OMA.S_mo_423445.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, cayley, wong⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, on_A⟩ <;>
      norm_num [PluckerVec.OnGrassmannian, PluckerVec.IsNonzero, LinesMeet, pluckerPair,
        skewA0, skewA1, skewA2, skewA3, lineE0E1, lineE2E3, ProjEq]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, on_B⟩ <;>
      norm_num [PluckerVec.OnGrassmannian, PluckerVec.IsNonzero, LinesMeet, pluckerPair,
        lineE0E1, lineE1E2, lineB2, lineB3, lineE1E3, lineE0E2, PassesThroughE1]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, on_C⟩ <;>
      norm_num [PluckerVec.OnGrassmannian, PluckerVec.IsNonzero, LinesMeet, pluckerPair,
        lineE0E1, lineE1E2, lineB2, lineC3, lineE1E3, lineE0E2,
        PassesThroughE1, PassesThroughE3]
  · refine ⟨?_, ?_, ?_, on_D⟩ <;>
      norm_num [LinesMeet, pluckerPair, lineE0E1, lineE1E2, lineE2E3]
  · intro d
    refine ⟨?_, ?_, ?_, ?_, ?_, all_counts d⟩
    · simpa only [choose_agrees] using skew4_formula d
    · simpa only [choose_agrees] using onePair_formula d
    · simpa only [choose_agrees] using twoDisjPairs_formula d
    · simpa only [choose_agrees] using chain3Plus1_formula d
    · intro _
      simpa only [Nat.choose_one_right] using chain4_formula d
