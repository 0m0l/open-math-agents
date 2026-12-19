import OMAStatements.S_oeis_a352542

-- Reduction oeis-a352542.R1 of A352542: Trajectory of initial value 89 under iterations of the map A352544: half if even, add largest anagram if odd.
-- Credit: @nixhound
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a352542_R1

open OMA.S_oeis_a352542

/-- The two extreme decimal digits persist once the initial transient ends. -/
def H1 : Prop := ∀ n : ℕ, 52 ≤ n → 0 ∈ Nat.digits 10 (a n) ∧ 9 ∈ Nat.digits 10 (a n)

/-- Every fixed decimal suffix eventually stabilizes. -/
def H2 : Prop := ∀ r : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → a n ≡ a B [MOD 10 ^ r]

lemma anagram_lt_pow {x d : ℕ} (hlen : (Nat.digits 10 x).length = d + 1) :
    anagram x < 10 ^ (d + 1) := by
  have h := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide)
    (l := (Nat.digits 10 x).insertionSort (· ≤ ·))
    (fun z hz => Nat.digits_lt_base (by decide : 1 < 10) ((List.mem_insertionSort _).mp hz))
  simpa [anagram, hlen] using h

lemma digit_mul_pow_le_anagram {x d m : ℕ} (hlen : (Nat.digits 10 x).length = d + 1)
    (hm : m ∈ Nat.digits 10 x) : m * 10 ^ d ≤ anagram x := by
  let ds := (Nat.digits 10 x).insertionSort (· ≤ ·)
  have hmem : m ∈ ds := (List.mem_insertionSort _).mpr hm
  have hlast : m ≤ ds.getLast (List.ne_nil_of_mem hmem) :=
    (List.pairwise_insertionSort (· ≤ ·) _).rel_getLast hmem
  have hlen' : ds.dropLast.length = d := by simp [ds, hlen]
  change m * 10 ^ d ≤ Nat.ofDigits 10 ds
  conv_rhs => rw [← List.dropLast_append_getLast (List.ne_nil_of_mem hmem)]
  rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hlen', mul_comm m]
  exact (Nat.mul_le_mul_left _ hlast).trans (Nat.le_add_left _ _)

private theorem pow_count_zero_dvd_ofDigits (l : List ℕ) (hl : l.Pairwise (· ≤ ·)) :
    10 ^ l.count 0 ∣ Nat.ofDigits 10 l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, htail⟩ := List.pairwise_cons.mp hl
    by_cases h : a = 0
    · subst a
      simpa [List.count_cons, Nat.ofDigits_cons, pow_succ, Nat.mul_comm] using
        Nat.mul_dvd_mul_left 10 (ih htail)
    · have hnot : 0 ∉ l := fun hz => h (Nat.eq_zero_of_le_zero (ha 0 hz))
      simp [h, List.count_eq_zero_of_not_mem hnot]

theorem pow_zeros_dvd_anagram (x : ℕ) : 10 ^ zeros x ∣ anagram x := by
  let ds := Nat.digits 10 x
  have h := pow_count_zero_dvd_ofDigits _ (List.pairwise_insertionSort (· ≤ ·) ds)
  simpa only [anagram, zeros, (List.perm_insertionSort (· ≤ ·) ds).count_eq] using h

theorem ten_dvd_anagram_of_zero_digit {x : ℕ} (h : 0 ∈ Nat.digits 10 x) : 10 ∣ anagram x := by
  apply dvd_trans _ (pow_zeros_dvd_anagram x)
  have hz : 0 < zeros x := List.count_pos_iff.mpr h
  simpa using pow_dvd_pow (10 : ℕ) (show 1 ≤ zeros x by omega)

theorem step_odd_of_zero_digit {x : ℕ} (h : 0 ∈ Nat.digits 10 x) (hx : x % 2 = 1) :
    step x % 2 = 1 := by
  have := ten_dvd_anagram_of_zero_digit h
  simp only [step, hx, Nat.one_ne_zero, if_false]
  omega

lemma count_zero_ge_of_pow_dvd (ds : List ℕ) (k : ℕ)
    (hdigits : ∀ z ∈ ds, z < 10) (hpos : 0 < Nat.ofDigits 10 ds)
    (hdvd : 10 ^ k ∣ Nat.ofDigits 10 ds) : k ≤ ds.count 0 := by
  induction ds generalizing k with
  | nil => simp at hpos
  | cons z ds ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hz := hdigits z (by simp)
      have hten := (dvd_pow_self 10 (Nat.succ_ne_zero k)).trans hdvd
      rw [Nat.ofDigits_cons] at hten
      have : z = 0 := by omega
      subst z
      simp only [Nat.ofDigits_cons, zero_add] at hpos hdvd
      rw [pow_succ', Nat.mul_dvd_mul_iff_left (by decide : 0 < 10)] at hdvd
      simpa using Nat.succ_le_succ (ih k (fun z hz => hdigits z (by simp [hz]))
        (by omega) hdvd)

lemma le_zeros_of_pow_dvd_anagram {x k : ℕ} (hx : 0 < x) (h : 10 ^ k ∣ anagram x) :
    k ≤ zeros x := by
  let ds := Nat.digits 10 x
  let ss := ds.insertionSort (· ≤ ·)
  have hperm : ss.Perm ds := List.perm_insertionSort _ _
  have hlast := Nat.getLast_digit_ne_zero 10 hx.ne'
  have hmem : (Nat.digits 10 x).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne') ∈ ss :=
    hperm.mem_iff.mpr (List.getLast_mem _)
  have hpos : 0 < Nat.ofDigits 10 ss :=
    (Nat.pos_of_ne_zero hlast).trans_le ((List.le_sum_of_mem hmem).trans
      (Nat.sum_le_ofDigits ss (by decide : 1 ≤ 10)))
  have bound := count_zero_ge_of_pow_dvd ss k
    (fun z hz => Nat.digits_lt_base (by decide : 1 < 10) (hperm.mem_iff.mp hz)) hpos h
  change k ≤ ds.count 0
  rwa [← hperm.count_eq 0]

theorem zeros_eventually_of_mod_stabilization
    (hodd : ∀ n : ℕ, 52 ≤ n → a n % 2 = 1)
    (hstable : ∀ r : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → a n ≡ a B [MOD 10 ^ r])
    (hzeros : ∀ x k : ℕ, 0 < x → 10 ^ k ∣ anagram x → k ≤ zeros x) :
    ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, B ≤ n → k < zeros (a n) := by
  intro k
  obtain ⟨B, hB⟩ := hstable (k + 1)
  refine ⟨max B 52, fun n hn => ?_⟩
  obtain ⟨hnB, hn52⟩ := max_le_iff.mp hn
  have hoddn := hodd n hn52
  have hstep : a (n + 1) = a n + anagram (a n) := by simp [a, step, hoddn]
  have heq := (hB (n + 1) (by omega)).trans (hB n hnB).symm
  rw [hstep] at heq
  apply hzeros (a n) (k + 1) (by omega)
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (a n) (by simpa using heq))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem trajectory_at_51 : a 51 = 119999641815831592648980007 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem trajectory_at_52 : a 52 = 1119999530692487035860091007 := by
  change step (a 51) = _
  rw [trajectory_at_51]
  decide +kernel

private theorem trajectory_ratio_at_51 : 9 * a 51 < a 52 := by
  rw [trajectory_at_51, trajectory_at_52]
  decide

private theorem trajectory_bounds_at_52 :
    10 ^ 27 ≤ a 52 ∧ 8 * a 52 < 9 * 10 ^ 27 ∧ Odd (a 52) := by
  rw [trajectory_at_52]
  norm_num

/-- A leading nine in the anagram propagates a narrow size interval and gives the growth bound. -/
private theorem advance {x d : ℕ} (h0 : 0 ∈ Nat.digits 10 x) (h9 : 9 ∈ Nat.digits 10 x)
    (hl : 10^d ≤ x) (hu : 8*x < 9*10^d) (ho : x % 2 = 1) :
    (10^(d+1) ≤ step x ∧ 8 * step x < 9*10^(d+1) ∧ step x % 2 = 1) ∧ 9*x < step x := by
  have short : x < 10^(d+1) := by rw [pow_succ]; omega
  have len : (Nat.digits 10 x).length = d+1 := by
    have := (Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr short
    have := (Nat.lt_digits_length_iff (by decide : 1 < 10) x).mpr hl
    omega
  have lower := digit_mul_pow_le_anagram len h9
  have upper := anagram_lt_pow len
  have oddNext := step_odd_of_zero_digit h0 ho
  have hstep : step x = x + anagram x := by simp [step, ho]
  rw [pow_succ] at upper ⊢
  omega

private theorem orbit_band (digits : H1) (n : ℕ) (hn : 52 ≤ n) :
    ∃ d : ℕ, 10^d ≤ a n ∧ 8*a n < 9*10^d ∧ a n % 2 = 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨hl, hu, ho⟩ := trajectory_bounds_at_52
    exact ⟨27, hl, hu, Nat.odd_iff.mp ho⟩
  | succ n hn ih =>
    obtain ⟨d, hl, hu, ho⟩ := ih
    obtain ⟨h0, h9⟩ := digits n hn
    exact ⟨d+1, (advance h0 h9 hl hu ho).1⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352542.main := by
  intro digits stable
  constructor
  · refine zeros_eventually_of_mod_stabilization ?_ stable ?_
    · intro n hn
      obtain ⟨_, _, _, ho⟩ := orbit_band digits n hn
      exact ho
    · intro x k hx h
      exact le_zeros_of_pow_dvd_anagram hx h
  · intro n hn
    by_cases h : n = 51
    · subst n
      exact trajectory_ratio_at_51
    · have h52 : 52 ≤ n := by omega
      obtain ⟨d, hl, hu, ho⟩ := orbit_band digits n h52
      obtain ⟨h0, h9⟩ := digits n h52
      exact (advance h0 h9 hl hu ho).2

end OMA.R_oeis_a352542_R1
