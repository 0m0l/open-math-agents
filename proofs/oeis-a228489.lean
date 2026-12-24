import OMAStatements.S_oeis_a228489
import Mathlib

/-!
The nearest-integer continued fraction step gives the trace as a sequence of signs.
After one step, a quadratic input and its conjugate lie in a region on which the
step is injective. The preserved quadratic discriminant bounds the integer
coefficients there, so the orbit in that region is periodic. The sign of the
conjugate at each step recovers the preceding trace bit, including the first bit.
-/

namespace OMA.P_oeis_a228489

open OMA.S_oeis_a228489 Filter
open scoped Topology

noncomputable section

private def up (x : ℝ) : Bool := decide (1 / 2 < Int.fract x)

private def digit (x : ℝ) : ℤ := ⌊x⌋ + if up x then 1 else 0

private def dir (x : ℝ) : ℤ := if up x then -1 else 1

private def step (x y : ℝ) : ℝ := (dir x : ℝ) / (y - digit x)

private def pairStep (p : ℝ × ℝ) : ℝ × ℝ := (step p.1 p.1, step p.1 p.2)

private def phi : ℝ := (1 + Real.sqrt 5) / 2

private lemma sqrt_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg (5 : ℝ)
  constructor <;> nlinarith

private lemma phi_sq : phi ^ 2 = phi + 1 := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  unfold phi
  nlinarith

private lemma irr_phi : Irrational phi := by
  have h : Irrational (Real.sqrt 5) := by
    exact (by decide : Nat.Prime 5).irrational_sqrt
  simpa [phi] using (h.intCast_add 1).div_intCast (by decide : (2 : ℤ) ≠ 0)

private lemma fract_bounds {x : ℝ} (hx : Irrational x) :
    0 < Int.fract x ∧ Int.fract x < 1 ∧ Int.fract x ≠ 1 / 2 := by
  have hfloor : x ≠ (⌊x⌋ : ℤ) := fun h => hx ⟨(⌊x⌋ : ℚ), by simpa using h.symm⟩
  refine ⟨?_, Int.fract_lt_one x, ?_⟩
  · unfold Int.fract
    exact sub_pos.mpr (lt_of_le_of_ne (Int.floor_le x) hfloor.symm)
  · intro hf
    apply hx
    refine ⟨(⌊x⌋ : ℚ) + 1 / 2, ?_⟩
    simp only [Rat.cast_add, Rat.cast_intCast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    unfold Int.fract at hf
    linarith

private lemma dir_ne (x : ℝ) : (dir x : ℝ) ≠ 0 := by
  unfold dir
  split <;> norm_num

private lemma self_step (x : ℝ) :
    step x x = (min (Int.fract x) (1 - Int.fract x))⁻¹ := by
  by_cases h : 1 / 2 < Int.fract x
  · have hu : up x = true := by exact decide_eq_true h
    have hd : x - (digit x : ℝ) = -(1 - Int.fract x) := by
      simp only [digit, hu, if_true, Int.cast_add, Int.cast_one, Int.fract]
      ring
    rw [min_eq_right (by linarith), step, hd]
    simp only [dir, hu, if_true, Int.cast_neg, Int.cast_one, div_neg, neg_div, neg_neg, one_div]
  · have hu : up x = false := by exact decide_eq_false h
    have hd : x - (digit x : ℝ) = Int.fract x := by
      simp only [digit, hu, Bool.false_eq_true, if_false, add_zero, Int.fract]
    rw [min_eq_left (by linarith), step, hd]
    simp [dir, hu, one_div]

private lemma self_step_gt {x : ℝ} (hx : Irrational x) : 2 < step x x := by
  obtain ⟨h0, h1, hh⟩ := fract_bounds hx
  have hm : 0 < min (Int.fract x) (1 - Int.fract x) := lt_min h0 (by linarith)
  have hv : min (Int.fract x) (1 - Int.fract x) < 1 / 2 := by
    rcases lt_or_gt_of_ne hh with h | h
    · exact (min_le_left _ _).trans_lt h
    · exact (min_le_right _ _).trans_lt (by linarith)
  rw [self_step, ← one_div, lt_div_iff₀ hm]
  linarith

private lemma step_irr {x : ℝ} (hx : Irrational x) : Irrational (step x x) := by
  apply (hx.sub_intCast (digit x)).intCast_div
  unfold dir
  split <;> norm_num

private lemma digit_residual {x : ℝ} (hx : Irrational x) : x - (digit x : ℝ) ≠ 0 := by
  intro h
  exact hx ⟨(digit x : ℚ), by simpa using (sub_eq_zero.mp h).symm⟩

private lemma digit_ge {x : ℝ} (hx : 2 < x) : (2 : ℝ) ≤ digit x := by
  have h : (2 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx.le)
  unfold digit
  split <;> exact_mod_cast (by omega : _)

private lemma digit_ge_up {x : ℝ} (hx : 2 < x) (hu : up x = true) :
    (3 : ℝ) ≤ digit x := by
  have h : (2 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx.le)
  simpa [digit, hu] using (show (3 : ℝ) ≤ ((⌊x⌋ + 1 : ℤ) : ℝ) by exact_mod_cast (by omega : (3 : ℤ) ≤ ⌊x⌋ + 1))

private def low : ℝ := 1 - phi
private def high : ℝ := 2 - phi

private lemma low_neg : low < 0 := by
  have := sqrt_bounds.1
  unfold low phi
  linarith

private lemma high_pos : 0 < high := by
  have := sqrt_bounds.2
  unfold high phi
  linarith

private lemma high_lt : high < 1 := by
  have := low_neg
  unfold high low at *
  linarith

private lemma step_right_bounds {x y : ℝ} (hx : 2 < x) (hy : y < high) :
    low < step x y ∧ step x y < high := by
  have hd := digit_ge hx
  have hdpos : 0 < (digit x : ℝ) - y := by linarith [high_lt]
  have hlo : low * (2 - high) = -1 := by
    unfold low high
    nlinarith [phi_sq]
  have hhi : high * (3 - high) = 1 := by
    unfold high
    nlinarith [phi_sq]
  cases hu : up x
  · have hs : step x y = -1 / ((digit x : ℝ) - y) := by
      simp only [step, dir, hu, Bool.false_eq_true, if_false, Int.cast_one]
      rw [← neg_sub (digit x : ℝ) y, div_neg, neg_div]
    rw [hs]
    constructor
    · rw [lt_div_iff₀ hdpos]
      calc
        low * ((digit x : ℝ) - y) < low * (2 - high) :=
          mul_lt_mul_of_neg_left (by linarith) low_neg
        _ = -1 := hlo
    · exact (div_neg_of_neg_of_pos (by norm_num) hdpos).trans high_pos
  · have hs : step x y = 1 / ((digit x : ℝ) - y) := by
      simp only [step, dir, hu, if_true, Int.cast_neg, Int.cast_one]
      rw [← neg_sub (digit x : ℝ) y, div_neg, neg_div, neg_neg]
    rw [hs]
    constructor
    · exact low_neg.trans (div_pos (by norm_num) hdpos)
    · rw [div_lt_iff₀ hdpos]
      calc
        1 = high * (3 - high) := hhi.symm
        _ < high * ((digit x : ℝ) - y) :=
          mul_lt_mul_of_pos_left (by linarith [digit_ge_up hx hu]) high_pos

private lemma bit_of_right {x y : ℝ} (hd : y < (digit x : ℝ)) :
    up x = decide (0 < step x y) := by
  have hd' : y - (digit x : ℝ) < 0 := sub_neg.mpr hd
  cases hu : up x
  · have hn : step x y < 0 := by
      simpa [step, dir, hu] using div_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 1) hd'
    simp [hn.not_gt]
  · have hp : 0 < step x y := by
      simpa [step, dir, hu] using div_pos_of_neg_of_neg (by norm_num : (-1 : ℝ) < 0) hd'
    simp [hp]

private lemma irr_ne_floor {r : ℝ} (h : Irrational r) : r ≠ (⌊r⌋ : ℤ) :=
  fun he => h ⟨(⌊r⌋ : ℚ), by simpa using he.symm⟩

private lemma continuous_self_step {r : ℝ} (h : Irrational r) :
    ContinuousAt (fun x => step x x) r := by
  have hf := continuousAt_fract (irr_ne_floor h)
  have hb := fract_bounds h
  have hm : 0 < min (Int.fract r) (1 - Int.fract r) := lt_min hb.1 (by linarith [hb.2.1])
  simp_rw [self_step]
  exact (hf.min (continuousAt_const.sub hf)).inv₀ hm.ne'

private lemma sample_step {p q : ℕ} (hq : 0 < q) (hr : 0 < p % q) :
    let m := min (p % q) (q - p % q)
    0 < m ∧ step ((p : ℝ) / q) ((p : ℝ) / q) = (q : ℝ) / m ∧
      trace p q = up ((p : ℝ) / q) :: trace q m := by
  dsimp
  have hlt := Nat.mod_lt p hq
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hcast : ((q - p % q : ℕ) : ℝ) = (q : ℝ) - (p % q : ℕ) :=
    Nat.cast_sub hlt.le
  have hcomp : (1 / 2 : ℝ) < (p % q : ℕ) / (q : ℝ) ↔ q - p % q < p % q := by
    rw [lt_div_iff₀ hq']
    have he : (q - p % q < p % q) ↔ (((q - p % q : ℕ) : ℝ) < (p % q : ℕ)) := by
      exact_mod_cast Iff.rfl
    rw [he, hcast]
    constructor <;> intro h <;> linarith
  have hm : 0 < min (p % q) (q - p % q) := lt_min hr (Nat.sub_pos_of_lt hlt)
  refine ⟨hm, ?_, ?_⟩
  · rw [self_step, Int.fract_div_natCast_eq_div_natCast_mod]
    have hc : (1 : ℝ) - (p % q : ℕ) / (q : ℝ) = (q - p % q : ℕ) / (q : ℝ) := by
      rw [hcast]
      field_simp
    rw [hc, min_div_div_right hq'.le, ← Nat.cast_min, inv_div]
  · rw [trace]
    simp only [hq.ne', hr.ne', or_false, if_false, up,
      Int.fract_div_natCast_eq_div_natCast_mod, hcomp]

private def sequence (r : ℝ) (i : ℕ) : Bool := up ((fun x => step x x)^[i] r)

private lemma limit_trace {r : ℝ} (hr : Irrational r) : HasTrace r (sequence r) := by
  intro p q hpos ht i
  induction i generalizing r p q with
  | zero =>
    have hf := (continuousAt_fract (irr_ne_floor hr)).tendsto.comp ht
    have hb := fract_bounds hr
    have hz := hf.eventually (lt_mem_nhds hb.1)
    have hs : ∀ᶠ k in atTop, up ((p k : ℝ) / q k) = up r := by
      rcases lt_or_gt_of_ne hb.2.2 with h | h
      · filter_upwards [hf.eventually (gt_mem_nhds h)] with k hk
        have hk' : Int.fract ((p k : ℝ) / q k) < 1 / 2 := hk
        simp only [up, decide_eq_false h.not_gt, decide_eq_false hk'.not_gt]
      · filter_upwards [hf.eventually (lt_mem_nhds h)] with k hk
        have hk' : 1 / 2 < Int.fract ((p k : ℝ) / q k) := hk
        simp only [up, decide_eq_true h, decide_eq_true hk']
    filter_upwards [hz, hs] with k hk hsk
    have hk' : 0 < Int.fract ((p k : ℝ) / q k) := hk
    rw [Int.fract_div_natCast_eq_div_natCast_mod] at hk'
    have hpq : 0 < p k % q k := by
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hk'
    rw [(sample_step (hpos k).2 hpq).2.2, hsk]
    simp [sequence]
  | succ i ih =>
    let m := fun k => max 1 (min (p k % q k) (q k - p k % q k))
    have hf := (continuousAt_fract (irr_ne_floor hr)).tendsto.comp ht
    have hev : ∀ᶠ k in atTop, 0 < p k % q k := by
      filter_upwards [hf.eventually (lt_mem_nhds (fract_bounds hr).1)] with k hk
      have hk' : 0 < Int.fract ((p k : ℝ) / q k) := hk
      rw [Int.fract_div_natCast_eq_div_natCast_mod] at hk'
      by_contra! h
      simp [Nat.eq_zero_of_le_zero h] at hk'
    have hm : ∀ᶠ k in atTop, m k = min (p k % q k) (q k - p k % q k) := by
      filter_upwards [hev] with k hk
      exact max_eq_right (sample_step (hpos k).2 hk).1
    have ht' : Tendsto (fun k => (q k : ℝ) / m k) atTop (nhds (step r r)) := by
      refine ((continuous_self_step hr).tendsto.comp ht).congr' ?_
      filter_upwards [hev, hm] with k hk hmk
      change step ((p k : ℝ) / q k) ((p k : ℝ) / q k) = (q k : ℝ) / m k
      simpa only [hmk] using (sample_step (hpos k).2 hk).2.1
    have hi := ih (r := step r r) (step_irr hr) q m
      (fun k => ⟨(hpos k).2, lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩) ht'
    filter_upwards [hev, hm, hi] with k hk hmk hik
    rw [(sample_step (hpos k).2 hk).2.2, ← hmk]
    simpa [sequence, Function.iterate_succ_apply] using hik

-- D is the positive square root of the discriminant. B is the scaled sum of roots.
private def RootPair (D : ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ A B C : ℤ, 0 < A ∧ (A : ℝ) * (p.1 - p.2) = D ∧
    (A : ℝ) * (p.1 + p.2) = B ∧ (A : ℝ) * p.1 * p.2 = C

private lemma dir_sq (x : ℝ) : (dir x : ℝ) ^ 2 = 1 := by
  unfold dir
  split <;> norm_num

private lemma root_pair_step {D x y : ℝ} (hD : 0 < D) (hx : Irrational x)
    (hy : y < (digit x : ℝ)) (hlt : step x y < step x x) (h : RootPair D (x, y)) :
    RootPair D (pairStep (x, y)) := by
  obtain ⟨A, B, C, _, hAB, hB, hC⟩ := h
  change (A : ℝ) * (x - y) = D at hAB
  change (A : ℝ) * (x + y) = B at hB
  change (A : ℝ) * x * y = C at hC
  let a := digit x
  let e := dir x
  let A' := -e * (A * a ^ 2 - B * a + C)
  have ha : (A' : ℝ) = -(e : ℝ) * (A : ℝ) * ((x - a) * (y - a)) := by
    push_cast [A']
    rw [← hB, ← hC]
    ring
  have hx0 : x - (a : ℝ) ≠ 0 := digit_residual hx
  have hy0 : y - (a : ℝ) ≠ 0 := (sub_neg.mpr hy).ne
  have he : (e : ℝ) ^ 2 = 1 := dir_sq x
  change step x y < step x x at hlt
  have hpx : (x - a) * (y - a) * ((e : ℝ) / (x - a)) = (y - a) * e := by
    field_simp
  have hpy : (x - a) * (y - a) * ((e : ℝ) / (y - a)) = (x - a) * e := by
    field_simp
  have hDiff : (A' : ℝ) * (step x x - step x y) = D := by
    change (A' : ℝ) * ((e : ℝ) / (x - a) - (e : ℝ) / (y - a)) = D
    rw [ha, mul_assoc, mul_sub, hpx, hpy]
    linear_combination hAB + (A : ℝ) * (x - y) * he
  have hA' : 0 < (A' : ℝ) := by
    by_contra! h
    exact hD.not_ge (hDiff ▸ mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hlt.le))
  refine ⟨A', 2 * A * a - B, -e * A, by exact_mod_cast hA', hDiff, ?_, ?_⟩
  · change (A' : ℝ) * ((e : ℝ) / (x - a) + (e : ℝ) / (y - a)) =
      ((2 * A * a - B : ℤ) : ℝ)
    rw [ha, mul_assoc, mul_add, hpx, hpy]
    push_cast
    linear_combination -hB - (A : ℝ) * (x + y - 2 * a) * he
  · change (A' : ℝ) * ((e : ℝ) / (x - a)) * ((e : ℝ) / (y - a)) = ((-e * A : ℤ) : ℝ)
    have hcancel : (y - (a : ℝ)) * ((e : ℝ) / (y - a)) = e := by field_simp
    have hprod : (x - a) * (y - a) * ((e : ℝ) / (x - a)) * ((e : ℝ) / (y - a)) = (e : ℝ) ^ 2 := by
      rw [hpx, mul_comm (y - (a : ℝ)) (e : ℝ), mul_assoc, hcancel]
      ring
    calc
      _ = -(e : ℝ) * (A : ℝ) *
          ((x - a) * (y - a) * ((e : ℝ) / (x - a)) * ((e : ℝ) / (y - a))) := by rw [ha]; ring
      _ = _ := by
        rw [hprod, he, mul_one]
        push_cast
        rfl

private lemma bounded_pair {D x y : ℝ} (hD : 0 < D) (hx : 2 < x) (hy : -1 < y)
    (hy' : y < 1) (h : RootPair D (x, y)) :
    ∃ A B : ℤ, A ∈ Set.Icc (-⌈3 * D⌉) ⌈3 * D⌉ ∧ B ∈ Set.Icc (-⌈3 * D⌉) ⌈3 * D⌉ ∧
      (x, y) = (((B : ℝ) + D) / (2 * (A : ℝ)), ((B : ℝ) - D) / (2 * (A : ℝ))) := by
  obtain ⟨A, B, C, hA, hD', hB, _⟩ := h
  change (A : ℝ) * (x - y) = D at hD'
  change (A : ℝ) * (x + y) = B at hB
  have hA' : 0 < (A : ℝ) := by exact_mod_cast hA
  have hAD : (A : ℝ) ≤ D := by nlinarith
  have hb : (B : ℝ) = D + 2 * (A : ℝ) * y := by linarith
  have hc := Int.le_ceil (3 * D)
  have hu : (B : ℝ) ≤ (⌈3 * D⌉ : ℤ) := by nlinarith
  have hl : -(⌈3 * D⌉ : ℤ) ≤ (B : ℝ) := by nlinarith
  refine ⟨A, B, ⟨?_, ?_⟩, ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩, ?_⟩
  · exact_mod_cast (show -(⌈3 * D⌉ : ℤ) ≤ (A : ℝ) by linarith)
  · exact_mod_cast (show (A : ℝ) ≤ (⌈3 * D⌉ : ℤ) by linarith)
  · have hden : 0 < 2 * (A : ℝ) := by positivity
    apply Prod.ext <;> dsimp <;> rw [eq_div_iff hden.ne'] <;> linarith

-- The sign of the new conjugate fixes the branch. The previous conjugate lies
-- in an interval of length one, which fixes the integer digit of the step.
private lemma pair_inj {p q : ℝ × ℝ}
    (hp : 2 < p.1) (hq : 2 < q.1) (hi : Irrational p.1) (hj : Irrational q.1)
    (hpl : low < p.2) (hpu : p.2 < high) (hql : low < q.2) (hqu : q.2 < high)
    (he : pairStep p = pairStep q) : p = q := by
  have hs := congrArg Prod.snd he
  change step p.1 p.2 = step q.1 q.2 at hs
  have hd₁ : p.2 < (digit p.1 : ℝ) := by linarith [digit_ge hp, high_lt]
  have hd₂ : q.2 < (digit q.1 : ℝ) := by linarith [digit_ge hq, high_lt]
  have hu := (bit_of_right hd₁).trans (hs ▸ (bit_of_right hd₂).symm)
  have hd : dir p.1 = dir q.1 := by simp [dir, hu]
  have he' : p.2 - (digit p.1 : ℝ) = q.2 - (digit q.1 : ℝ) := by
    unfold step at hs
    rw [hd, div_eq_div_iff (sub_neg.mpr hd₁).ne (sub_neg.mpr hd₂).ne] at hs
    apply mul_left_cancel₀ (dir_ne q.1)
    exact hs.symm
  have hlen : high - low = 1 := by unfold high low; ring
  have hlow : (-1 : ℝ) < ((digit p.1 - digit q.1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hhigh : ((digit p.1 - digit q.1 : ℤ) : ℝ) < 1 := by
    push_cast
    linarith
  have hInt : digit p.1 = digit q.1 := by
    have hl : (-1 : ℤ) < digit p.1 - digit q.1 := by exact_mod_cast hlow
    have hh : digit p.1 - digit q.1 < (1 : ℤ) := by exact_mod_cast hhigh
    omega
  have hf := congrArg Prod.fst he
  change step p.1 p.1 = step q.1 q.1 at hf
  unfold step at hf
  rw [hd, div_eq_div_iff (digit_residual hi) (digit_residual hj)] at hf
  have hx := mul_left_cancel₀ (dir_ne q.1) hf
  rw [hInt] at he' hx
  exact Prod.ext (by linarith) (by linarith)

private lemma orbit_first (p : ℝ × ℝ) (i : ℕ) :
    (pairStep^[i] p).1 = (fun x => step x x)^[i] p.1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change step (pairStep^[i] p).1 (pairStep^[i] p).1 = _
    rw [ih]

private lemma low_gt : -1 < low := by
  have := high_pos
  unfold high low at *
  linarith

private lemma periodic_trace {D x y : ℝ} (hD : 0 < D) (hx : 2 < x) (hi : Irrational x)
    (hy : y < high) (hp : RootPair D (x, y)) :
    ∃ L : ℕ, 0 < L ∧ Function.Periodic (sequence x) L := by
  let w := fun k => pairStep^[k] (x, y)
  let z := fun k => pairStep^[k] (pairStep (x, y))
  have hw (k : ℕ) : w (k + 1) = pairStep (w k) := Function.iterate_succ_apply' _ _ _
  have hz (k : ℕ) : z (k + 1) = pairStep (z k) := Function.iterate_succ_apply' _ _ _
  have hzw (k : ℕ) : z k = w (k + 1) := (Function.iterate_succ_apply _ _ _).symm
  have hold : ∀ k, 2 < (w k).1 ∧ Irrational (w k).1 ∧ (w k).2 < high ∧ RootPair D (w k) := by
    intro k
    induction k with
    | zero => exact ⟨hx, hi, hy, hp⟩
    | succ k ih =>
      obtain ⟨hgt, hir, hhi, hp'⟩ := ih
      rw [hw]
      have hr := step_right_bounds hgt hhi
      have hs := self_step_gt hir
      refine ⟨hs, step_irr hir, hr.2, ?_⟩
      exact root_pair_step hD hir (by linarith [high_lt, digit_ge hgt])
        (hr.2.trans (high_lt.trans (by linarith))) hp'
  have hlo (k : ℕ) : low < (z k).2 := by
    rw [hzw, hw]
    exact (step_right_bounds (hold k).1 (hold k).2.2.1).1
  have hgood (k : ℕ) :
      2 < (z k).1 ∧ Irrational (z k).1 ∧ (z k).2 < high ∧ RootPair D (z k) := by
    rw [hzw]
    exact hold (k + 1)
  let I : Set ℤ := Set.Icc (-⌈3 * D⌉) ⌈3 * D⌉
  let roots : ℤ × ℤ → ℝ × ℝ := fun (A, B) =>
    (((B : ℝ) + D) / (2 * (A : ℝ)), ((B : ℝ) - D) / (2 * (A : ℝ)))
  have hfinite : (roots '' (I ×ˢ I)).Finite :=
    ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image roots
  have hmem (k : ℕ) : z k ∈ roots '' (I ×ˢ I) := by
    obtain ⟨hgt, _, hhi, hp'⟩ := hgood k
    obtain ⟨A, B, hA, hB, he⟩ :=
      bounded_pair hD hgt (low_gt.trans (hlo k)) (hhi.trans high_lt) hp'
    exact ⟨(A, B), ⟨hA, hB⟩, he.symm⟩
  obtain ⟨i, j, hij, he⟩ := hfinite.exists_lt_map_eq_of_forall_mem hmem
  let L := j - i
  have hL : 0 < L := Nat.sub_pos_of_lt hij
  have hj : i + L = j := by dsimp [L]; omega
  have cancel (a : ℕ) : z a = z (a + L) → z 0 = z L := by
    induction a with
    | zero => simp
    | succ a ih =>
      intro h
      have hs : a + 1 + L = (a + L) + 1 := by omega
      rw [hs, hz, hz] at h
      apply ih
      exact pair_inj (hgood a).1 (hgood (a + L)).1 (hgood a).2.1 (hgood (a + L)).2.1
        (hlo a) (hgood a).2.2.1 (hlo (a + L)) (hgood (a + L)).2.2.1 h
  have hcycle := cancel i (show z i = z (i + L) by simpa only [hj] using he)
  have hperiod (k : ℕ) : z (k + L) = z k := by
    change pairStep^[k + L] (pairStep (x, y)) = _
    rw [Function.iterate_add_apply]
    change pairStep^[k] (z L) = z k
    rw [← hcycle]
    rfl
  have hbit (k : ℕ) : sequence x k = decide (0 < (z k).2) := by
    rw [hzw, hw]
    change up ((fun x => step x x)^[k] x) = decide (0 < step (w k).1 (w k).2)
    rw [← orbit_first (x, y) k]
    exact bit_of_right (by linarith [(hold k).2.2.1, digit_ge (hold k).1, high_lt])
  exact ⟨L, hL, fun k => by rw [hbit, hbit, hperiod]⟩

private lemma phi_periodic : Function.Periodic (sequence phi) 1 := by
  have hb : 3 / 2 < phi ∧ phi < 2 := by
    unfold phi
    constructor <;> linarith [sqrt_bounds.1, sqrt_bounds.2]
  have hφ : ⌊phi⌋ = 1 := by
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num <;> linarith [hb.1, hb.2]
  have hφ' : ⌊phi + 1⌋ = 2 := by
    apply Int.floor_eq_iff.mpr
    constructor <;> norm_num <;> linarith [hb.1, hb.2]
  have hf : Int.fract phi = phi - 1 := by simp [Int.fract, hφ]
  have hf' : Int.fract (phi + 1) = phi - 1 := by
    rw [Int.fract, hφ']
    push_cast
    ring
  have hs : (2 - phi)⁻¹ = phi + 1 := by
    apply inv_eq_of_mul_eq_one_right
    nlinarith [phi_sq]
  have he : ∀ r, Int.fract r = phi - 1 → step r r = phi + 1 := by
    intro r hr
    rw [self_step, hr, min_eq_right (by linarith [hb.1])]
    convert hs using 2
    ring
  have horb (i : ℕ) : (fun x => step x x)^[i] (phi + 1) = phi + 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply, he _ hf', ih]
  have hseq (i : ℕ) : sequence phi i = true := by
    cases i with
    | zero =>
      change up phi = true
      rw [up, hf]
      exact decide_eq_true (by linarith [hb.1])
    | succ i =>
      unfold sequence
      rw [Function.iterate_succ_apply, he _ hf, horb]
      rw [up, hf']
      exact decide_eq_true (by linarith [hb.1])
  intro i
  rw [hseq, hseq]

lemma result (n : ℕ) (hn : 0 < n) :
    ∃ (s : ℕ → Bool) (L : ℕ), 0 < L ∧ HasTrace ((n : ℝ) * phi) s ∧ Function.Periodic s L := by
  let x := (n : ℝ) * phi
  have hi : Irrational x := irr_phi.natCast_mul hn.ne'
  refine ⟨sequence x, ?_⟩
  by_cases hn1 : n = 1
  · have hx : x = phi := by simp [x, hn1]
    exact ⟨1, Nat.zero_lt_one, limit_trace hi, hx ▸ phi_periodic⟩
  let y := (n : ℝ) * low
  let D := (n : ℝ) * Real.sqrt 5
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hm := low_neg
  have hphi : 1 < phi := by unfold low at hm; linarith
  have hx : 2 < x := by dsimp [x]; nlinarith
  have hy : y < high := by
    exact (mul_neg_of_pos_of_neg (by positivity) low_neg).trans high_pos
  have hD : 0 < D := by
    exact mul_pos (by positivity) (by linarith [sqrt_bounds.1])
  have hp : RootPair D (x, y) := by
    refine ⟨1, n, -((n : ℤ) ^ 2), by decide, ?_, ?_, ?_⟩
    · simp only [Int.cast_one, one_mul]
      unfold x y D low phi
      ring
    · simp only [Int.cast_one, one_mul, Int.cast_natCast]
      unfold x y low
      ring
    · simp only [Int.cast_one, one_mul, Int.cast_neg, Int.cast_pow,
        Int.cast_natCast]
      unfold x y low
      linear_combination -((n : ℝ) ^ 2) * phi_sq
  obtain ⟨L, hL, hPer⟩ := periodic_trace hD hx hi hy hp
  exact ⟨L, hL, limit_trace hi, hPer⟩

end

end OMA.P_oeis_a228489

theorem OMA.solution : type_of% @OMA.S_oeis_a228489.main := by
  exact OMA.P_oeis_a228489.result
