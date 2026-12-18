import OMAStatements.S_mo_362458

open Filter BigOperators

namespace OMA.R_mo_362458_R1

open OMA.S_mo_362458 (HashTable Finishes AlignedFinish eventProbability periodMixture)

/- Credit: @bigdegenenergy.
For a constant word with letter b, let k be the number of phases that accept b.
The walk finishes iff k > 0. If it finishes at time m*r, the first m complete
cycles contain exactly m*k accepting steps, and the last step is accepting.
Thus n = m*k, and for prime n with k ≤ r < n this forces k = 1. Conversely,
when phase 0 is the only accepting phase the walk finishes at time n*r.
All 2^r acceptance patterns for b are equally likely (the bits for the other
letter are unrestricted), of which 2^r - 1 finish and exactly one is aligned. -/

/-- The exact fixed-period conditional probability for a constant word of prime length. -/
def H1 : Prop :=
  ∀ (n r : ℕ) (hr : 0 < r) (b : Bool), n.Prime → r < n →
    let s : Fin n → Bool := fun _ => b
    let p := eventProbability (Finishes s hr)
    let q := eventProbability (AlignedFinish s hr)
    0 < p ∧ q / p = 1 / ((2 : ℝ) ^ r - 1)

/-- A fixed-period estimate can be used with the point mass at that period. -/
theorem choosePeriod {R r : ℕ} (hr : 0 < r) (hle : r ≤ R) :
    ∃ mass : Fin R → ℝ,
      (∀ i, 0 ≤ mass i) ∧ (∑ i, mass i) = 1 ∧
      ∀ (event : (q : ℕ) → 0 < q → HashTable q → Prop),
        periodMixture mass event = eventProbability (event r hr) := by
  classical
  cases r with
  | zero => exact (Nat.lt_irrefl 0 hr).elim
  | succ k =>
    let j : Fin R := ⟨k, by omega⟩
    refine ⟨fun i => if i = j then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = j <;> simp [hi]
    · simp
    · intro event
      simpa [periodMixture, ite_mul] using
        (show eventProbability (event (j.val + 1) (Nat.succ_pos j.val)) =
            eventProbability (event (k + 1) hr) by rfl)

open Real in
private theorem eventually_period_lt_length {R : ℕ → ℕ} {a K : ℝ} (hK : 0 < K)
    (hR : ∀ᶠ n in atTop, (R n : ℝ) ≤ K * Real.log (n : ℝ) ^ a) :
    ∀ᶠ n in atTop, R n < n := by
  have hsmall : ∀ᶠ x : ℝ in atTop,
      ‖Real.log x ^ a‖ ≤ (1 / (2 * K)) * ‖x‖ := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop a (show (0 : ℝ) < 1 by norm_num)).bound
        (show 0 < 1 / (2 * K) by positivity)
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  filter_upwards [hR, hcast.eventually hsmall, hpos] with n hn hs hnpos
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [Real.norm_eq_abs, abs_of_pos hn'] at hs
  have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hs) hK.le
  have hhalf : K * (1 / (2 * K)) = 1 / 2 := by field_simp
  rw [← mul_assoc, hhalf] at hh
  have : (R n : ℝ) < n := hn.trans_lt (hh.trans_lt (by linarith))
  exact_mod_cast this

private theorem two_pow_sub_one_ge (r : ℕ) : (r : ℝ) ≤ 2 ^ r - 1 := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [Nat.cast_succ, pow_succ]
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith

/-- The complementary cases: at composite lengths, and for nonconstant words at
prime lengths, find a single good period. The statement is eventual, so the
nonprime clause only matters at composite lengths. -/
def H2 : Prop :=
  ∃ (R : ℕ → ℕ) (a c K C : ℝ),
    0 < a ∧ 0 < c ∧ 0 < K ∧ 0 < C ∧ Tendsto R atTop atTop ∧
    ∀ᶠ n in atTop,
      0 < R n ∧ (R n : ℝ) ≤ K * Real.log (n : ℝ) ^ a ∧
      ∀ s : Fin n → Bool, (¬ n.Prime ∨ ∃ i j, s i ≠ s j) →
        ∃ (r : ℕ) (hr : 0 < r), r ≤ R n ∧
          let p := eventProbability (Finishes s hr)
          let q := eventProbability (AlignedFinish s hr)
          0 < p ∧ q / p ≤ C / (R n : ℝ) ^ c

theorem main : H1 → H2 → type_of% @OMA.S_mo_362458.main := by
  intro h1 h2
  obtain ⟨R, a, c, K, C, ha, hc, hK, hC, hR, hrest⟩ := h2
  have hlt := eventually_period_lt_length hK (hrest.mono fun _ hn => hn.2.1)
  refine ⟨R, a, min c 1, K, C + 1, ha, lt_min hc (by norm_num), hK, by linarith,
    hR, ?_⟩
  filter_upwards [hrest, hlt] with n hn hRn
  obtain ⟨hRpos, hlog, hgood⟩ := hn
  have hbase : (1 : ℝ) ≤ R n := by exact_mod_cast (show 1 ≤ R n by omega)
  have hden : 0 < (R n : ℝ) ^ min c 1 := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨hRpos, hlog, fun s => ?_⟩
  suffices hfixed : ∃ (r : ℕ) (hr : 0 < r), r ≤ R n ∧
      0 < eventProbability (Finishes s hr) ∧
      eventProbability (AlignedFinish s hr) / eventProbability (Finishes s hr) ≤
        (C + 1) / (R n : ℝ) ^ min c 1 by
    obtain ⟨r, hr, hrle, hp, hq⟩ := hfixed
    obtain ⟨mass, hmass, hsum, hmix⟩ := choosePeriod hr hrle
    refine ⟨mass, hmass, hsum, ?_⟩
    dsimp only
    rw [hmix (fun _ h => Finishes s h), hmix (fun _ h => AlignedFinish s h)]
    exact ⟨hp, hq⟩
  by_cases hother : ¬ n.Prime ∨ ∃ i j, s i ≠ s j
  · obtain ⟨r, hr, hrle, hp, hq⟩ := hgood s hother
    refine ⟨r, hr, hrle, hp, hq.trans ?_⟩
    calc
      C / (R n : ℝ) ^ c ≤ C / (R n : ℝ) ^ min c 1 :=
        div_le_div_of_nonneg_left hC.le hden
          (Real.rpow_le_rpow_of_exponent_le hbase (min_le_left _ _))
      _ ≤ (C + 1) / (R n : ℝ) ^ min c 1 := by gcongr; linarith
  · rw [not_or] at hother
    have hprime : n.Prime := not_not.mp hother.1
    let j : Fin n := ⟨0, hprime.pos⟩
    have hs : s = fun _ => s j := funext fun i => not_not.mp (fun hij => hother.2 ⟨i, j, hij⟩)
    obtain ⟨hp, heq⟩ := h1 n (R n) hRpos (s j) hprime hRn
    refine ⟨R n, hRpos, le_rfl, ?_⟩
    rw [hs]
    refine ⟨hp, heq.le.trans ?_⟩
    have hpow : (R n : ℝ) ^ min c 1 ≤ (R n : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hbase (min_le_right c (1 : ℝ))
    calc
      1 / ((2 : ℝ) ^ R n - 1) ≤ 1 / (R n : ℝ) ^ min c 1 :=
        div_le_div_of_nonneg_left zero_le_one hden (hpow.trans (two_pow_sub_one_ge _))
      _ ≤ (C + 1) / (R n : ℝ) ^ min c 1 := by gcongr; linarith

end OMA.R_mo_362458_R1
