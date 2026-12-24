import OMAReductions.R_oeis_a087677_R1_H1_R1_H2_R1_H1_R1

-- Reduction oeis-a087677.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step oeis-a087677.R1.H1.R1.H2.R1.H1.R1.H1
-- Credit: @ksepehr

namespace OMA.R_oeis_a087677_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# A real-power obstruction for approximate multiplication

Put A₀ = 1, Aⱼ₊₁ = floor(n Aⱼ/3), and Rⱼ = n Aⱼ mod 3.
The first reduction by @PieLord757 gives the rational orbit n Aⱼ/3.
The prefix subdivision is from @mushfique-dgist.

If all carries Rⱼ avoid zero, the normalized intervals
  (((n−3)Aⱼ−2)/(n/3)^j, ((n−3)Aⱼ−1)/(n/3)^j)
are nested. Both endpoints move strictly infinitely often, since two
identical words of length t force 3^t to divide the difference of their
starting states. A common point divided by n−3 gives x in (0,1).
Now the fractional parts of x(n/3)^j occupy two open intervals of total
length 6/(n(n−3)). Each interval is visited arbitrarily late.

This replaces a continuing ternary subdivision by a bounded integer
calculation and a problem about fractional parts of real powers.
Background: Lagarias and Sloane, Approximate Squaring, section 5.
-/

/-- A bounded arithmetic check on nine further ternary digits of the parameter. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n < 3^22 →
    n % 1594323 ∈ ([197215,1260097,374362,1437244,610558,1141999,787705,1319146,807388,1338829,984535,1515976,157849,689290,334996,866437,13507,1076389,899242,1430683,249703,781144,426850,958291,623680,1155121,446533,977974,328435,1391317,505582,1568464,87865,1150747,973600,1505041,324061,855502,501208,1032649,48499,579940,402793,1465675,698038,1229479,520891,1052332,271573,1334455,448720,1511602,684916,1216357,862063,1393504,232207,763648,409354,940795,881746,1413187,1058893,1590334,600352,1131793,423205,954646,305107,1367989,482254,1545136,226375,757816,403522,934963,875914,1407355,1053061,1584502,784060,1315501,961207,1492648,134521,665962,311668,843109,587230,1118671,764377,1295818,173887,1236769,351034,1413916,64537,1127419,950272,1481713,300733,832174,477880,1009321,25171,556612,379465,1442347,674710,1206151,497563,1029004,248245,1311127,425392,1488274,661588,1193029,838735,1370176,208879,740320,386026,917467,858418,1389859,1035565,1567006] : List ℕ) →
    ∃ j < 91, n * (fun a : ℕ => n*a/3)^[j] 1 % 3 = 0

/-- Escape from the two thin intervals when both are visited arbitrarily late. -/
def H2 : Prop := ∀ n : ℕ, 3^22 ≤ n → n % 1594323 ∈ ([197215,1260097,374362,1437244,610558,1141999,787705,1319146,807388,1338829,984535,1515976,157849,689290,334996,866437,13507,1076389,899242,1430683,249703,781144,426850,958291,623680,1155121,446533,977974,328435,1391317,505582,1568464,87865,1150747,973600,1505041,324061,855502,501208,1032649,48499,579940,402793,1465675,698038,1229479,520891,1052332,271573,1334455,448720,1511602,684916,1216357,862063,1393504,232207,763648,409354,940795,881746,1413187,1058893,1590334,600352,1131793,423205,954646,305107,1367989,482254,1545136,226375,757816,403522,934963,875914,1407355,1053061,1584502,784060,1315501,961207,1492648,134521,665962,311668,843109,587230,1118671,764377,1295818,173887,1236769,351034,1413916,64537,1127419,950272,1481713,300733,832174,477880,1009321,25171,556612,379465,1442347,674710,1206151,497563,1029004,248245,1311127,425392,1488274,661588,1193029,838735,1370176,208879,740320,386026,917467,858418,1389859,1035565,1567006] : List ℕ) →
    ∀ x : ℝ, 0 < x → x < 1 →
    let y := fun j : ℕ => ((n:ℝ)-3) * (1 - Int.fract (x*((n:ℝ)/3)^j))
    let left := fun j : ℕ => 1 < y j ∧ y j < 1 + 3/(n:ℝ)
    let right := fun j : ℕ => 2 - 3/(n:ℝ) < y j ∧ y j < 2
    (∀ i, ∃ j ≥ i, left j) → (∀ i, ∃ j ≥ i, right j) →
    ∃ j, ¬left j ∧ ¬right j

lemma windows {n : ℕ} (hn : 6 ≤ n) (A R : ℕ → ℕ)
    (initial : A 0 = 1) (h3 : ¬ 3 ∣ n)
    (step : ∀ j, 3 * A (j+1) + R j = n * A j)
    (small : ∀ j, R j < 3) (avoid : ∀ k, R k ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧
    let y := fun j : ℕ => ((n:ℝ)-3) * (1 - Int.fract (x*((n:ℝ)/3)^j))
    (∀ j, 1 < y j ∧ y j < 2) ∧
    (∀ j, R j = 1 → y j < 1 + 3/(n:ℝ)) ∧
    (∀ j, R j = 2 → 2 - 3/(n:ℝ) < y j) ∧
    ∀ i, (∃ j ≥ i, R j = 1) ∧ (∃ j ≥ i, R j = 2) := by
  have rises : StrictMono A := by
    apply strictMono_nat_of_lt_succ
    have one (j : ℕ) : 1 ≤ A j := by
      induction j with
      | zero => exact initial.ge
      | succ j ih =>
        have h₁ := step j
        have h₂ : R j < 3 := small j
        nlinarith
    intro j
    have h₁ := step j
    have h₂ : R j < 3 := small j
    nlinarith [one j]
  have same_string {a b t : ℕ} (ha : a < b)
      (he : ∀ i < t, R (a+i) = R (b+i)) :
      3^t ∣ A b - A a := by
    induction t generalizing a b with
    | zero => simp
    | succ t ih =>
      have hr : R a = R b := he 0 (by omega)
      have h₁ := step a
      have h₂ := step b
      have h₃ := ih (a:=a+1) (b:=b+1) (by omega) fun i hi => by
        rw [add_assoc, add_assoc]
        exact he (1+i) (by omega)
      have hh : n * (A b - A a) = 3 * (A (b+1) - A (a+1)) := by
        rw [Nat.mul_sub, Nat.mul_sub]
        omega
      have ht : 3^(t+1) ∣ n * (A b - A a) := by
        rw [hh, pow_succ']
        exact Nat.mul_dvd_mul_left _ h₃
      exact ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left (t+1)).dvd_of_dvd_mul_left ht

  have no_repeat {a b : ℕ} (ha : a < b) :
      ∃ j < Nat.log 3 (A b) + 1, R (a+j) ≠ R (b+j) := by
    by_contra! h
    have dvd := same_string ha h
    have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt (rises ha)) dvd
    have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 3) (A b)
    omega
  have both (j : ℕ) :
      (∃ i ≥ j, R i = 1) ∧ (∃ i ≥ j, R i = 2) := by
    obtain ⟨i,_,hi⟩ := no_repeat (show j < j+1 by omega)
    have h₁ := avoid (j+i)
    have h₂ := avoid (j+1+i)
    have h₃ : R (j+i) < 3 := small (j+i)
    have h₄ : R (j+1+i) < 3 := small (j+1+i)
    rcases (show R (j+i) = 1 ∨ R (j+i) = 2 by omega) with h|h
    · exact ⟨⟨_,by omega,h⟩,⟨j+1+i,by omega,by omega⟩⟩
    · exact ⟨⟨j+1+i,by omega,by omega⟩,⟨_,by omega,h⟩⟩
  let edge (w : ℝ) (j : ℕ) : ℝ :=
    (((n:ℝ)-3) * A j - w) / ((n:ℝ)/3)^j

  have gap (w : ℝ) (j : ℕ) :
      edge w (j+1) - edge w j =
        ((n:ℝ)-3) * (w - R j) / (3*((n:ℝ)/3)^(j+1)) := by
    have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hr : 3 * (A (j+1) : ℝ) + R j = (n:ℝ) * A j := by
      exact_mod_cast step j
    have ha : (A (j+1) : ℝ) = ((n:ℝ) * A j - R j) / 3 := by linarith
    unfold edge
    rw [ha, pow_succ]
    field_simp
    ring
  have squeeze :
      ∃ x : ℝ, 0 < x ∧ x < 1 ∧ ∀ j : ℕ,
        1 < ((n:ℝ)-3) * (A j - x*((n:ℝ)/3)^j) ∧
        ((n:ℝ)-3) * (A j - x*((n:ℝ)/3)^j) < 2 := by
    have n6 : 6 ≤ (n:ℝ) := by exact_mod_cast hn
    have np : 0 < (n:ℝ) := by linarith
    have nd : 0 < (n:ℝ)-3 := by linarith
    have lo : Monotone (edge 2) := by
      apply monotone_nat_of_le_succ
      intro i
      have hb : (R i : ℝ) ≤ 2 := by
        exact_mod_cast Nat.le_of_lt_succ (show R i < 3 from small i)
      rw [← sub_nonneg, gap]
      exact div_nonneg (mul_nonneg nd.le (sub_nonneg.mpr hb)) (by positivity)
    have hi : Antitone (edge 1) := by
      apply antitone_nat_of_succ_le
      intro i
      have hb : 1 ≤ (R i : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (avoid i)
      rw [← sub_nonpos, gap]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos nd.le (sub_nonpos.mpr hb)) (by positivity)
    have cross (i j : ℕ) : edge 2 i < edge 1 j := by
      apply lt_of_le_of_lt (lo (le_max_left i j))
      apply lt_of_lt_of_le _ (hi (le_max_right i j))
      unfold edge
      exact (div_lt_div_iff_of_pos_right (by positivity)).mpr (by linarith)
    let z := sSup (Set.range (edge 2))
    have above (i : ℕ) : edge 2 i ≤ z :=
      le_csSup (show BddAbove (Set.range (edge 2)) from
        ⟨edge 1 0, by rintro _ ⟨k,rfl⟩; exact (cross k 0).le⟩) (Set.mem_range_self i)
    have below (j : ℕ) : z ≤ edge 1 j := by
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨i,rfl⟩
      exact (cross i j).le
    have bounds (j : ℕ) : edge 2 j < z ∧ z < edge 1 j := by
      obtain ⟨⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := both j
      constructor
      · apply lt_of_le_of_lt (lo ha)
        apply lt_of_lt_of_le _ (above (a+1))
        rw [← sub_pos, gap, ea, Nat.cast_one]
        exact div_pos (mul_pos nd (by norm_num)) (by positivity)
      · apply lt_of_lt_of_le _ (hi hb)
        apply lt_of_le_of_lt (below (b+1))
        rw [← sub_neg, gap, eb]
        exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg nd (by norm_num)) (by positivity)
    have origin := bounds 0
    simp [edge, initial] at origin
    refine ⟨z / ((n:ℝ)-3), div_pos (by linarith) nd,
      (div_lt_iff₀ nd).mpr (by linarith), fun j => ?_⟩
    have idn : ((n:ℝ)-3) * (A j - z / ((n:ℝ)-3) * ((n:ℝ)/3)^j) =
        ((n:ℝ)-3) * A j - z*((n:ℝ)/3)^j := by field_simp
    rw [idn]
    have h := bounds j
    unfold edge at h
    rw [div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)] at h
    constructor <;> linarith
  obtain ⟨x,hx,h1,h⟩ := squeeze
  have n6 : 6 ≤ (n:ℝ) := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  let y := fun j : ℕ => ((n:ℝ)-3) * (1 - Int.fract (x*((n:ℝ)/3)^j))
  have expr (j : ℕ) : y j = ((n:ℝ)-3) * (A j - x*((n:ℝ)/3)^j) := by
    have H := h j
    have nd : 3 ≤ (n:ℝ)-3 := by linarith
    have hf : ⌊x*((n:ℝ)/3)^j⌋ = (A j : ℤ)-1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor
      · by_contra! hh
        have := mul_le_mul nd (by linarith : 1 ≤ A j - x*((n:ℝ)/3)^j)
          (by norm_num) (by linarith)
        linarith
      · by_contra! hh
        have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ (n:ℝ)-3)
          (by linarith : A j - x*((n:ℝ)/3)^j ≤ 0)
        linarith
    unfold y
    rw [Int.fract, hf]
    push_cast
    ring
  have whole (j : ℕ) : 1 < y j ∧ y j < 2 := by rw [expr]; exact h j
  have relation (j : ℕ) :
      (n:ℝ)*y j = 3*y (j+1) + ((n:ℝ)-3)*R j := by
    have hr : 3 * (A (j+1) : ℝ) + R j = (n:ℝ) * A j := by
      exact_mod_cast step j
    rw [expr, expr, pow_succ]
    linear_combination (3 - (n:ℝ)) * hr
  refine ⟨x,hx,h1,whole,?_,?_,both⟩
  · intro j hj
    change y j < 1 + 3/(n:ℝ)
    have e := relation j
    rw [hj, Nat.cast_one] at e
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ np]
    linarith [(whole (j+1)).2]
  · intro j hj
    change 2 - 3/(n:ℝ) < y j
    have e := relation j
    rw [hj] at e
    push_cast at e
    rw [sub_lt_comm, lt_div_iff₀ np]
    linarith [(whole (j+1)).1]

theorem main : H1 → H2 → OMA.R_oeis_a087677_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro hfin hpow n hn hr
  let A := fun j : ℕ => (fun a : ℕ => n*a/3)^[j] 1
  let R := fun j : ℕ => n * A j % 3
  have reach (j : ℕ) (h : R j = 0) :
      ((fun x : ℚ => ((n : ℚ) / 3) * ⌊x⌋)^[j] ((n : ℚ) / 3)).den = 1 := by
    rw [OMA.R_oeis_a087677_R1.orbit_eq]
    exact OMA.R_oeis_a087677_R1.den_one _ (Nat.dvd_of_mod_eq_zero h)
  by_cases hs : n < 3^22
  · obtain ⟨j,_,hj⟩ := hfin n hn hs hr
    exact ⟨j,reach j hj⟩
  by_contra none
  have avoid (j : ℕ) : R j ≠ 0 := fun hj => none ⟨j,reach j hj⟩
  have small (j : ℕ) : R j < 3 := Nat.mod_lt _ (by decide)
  have h3 : ¬ 3 ∣ n := by
    intro h
    apply avoid 0
    simpa [R,A] using (Nat.dvd_iff_mod_eq_zero.mp h)
  have step (j : ℕ) : 3 * A (j+1) + R j = n * A j := by
    unfold R A
    rw [Function.iterate_succ_apply']
    exact Nat.div_add_mod _ _
  obtain ⟨x,hx,h1,whole,left,right,both⟩ := windows hn A R rfl h3 step small avoid
  have h := hpow n (le_of_not_gt hs) hr x hx h1
  dsimp only at h
  obtain ⟨j,l,r⟩ := h
    (fun i => by
      obtain ⟨a,ha,ea⟩ := (both i).1
      exact ⟨a,ha,(whole a).1,left a ea⟩)
    (fun i => by
      obtain ⟨a,ha,ea⟩ := (both i).2
      exact ⟨a,ha,right a ea,(whole a).2⟩)
  rcases (show R j = 1 ∨ R j = 2 by have := small j; have := avoid j; omega) with e | e
  · exact l ⟨(whole j).1,left j e⟩
  · exact r ⟨right j e,(whole j).2⟩

end OMA.R_oeis_a087677_R1_H1_R1_H2_R1_H1_R1_H1_R1
