import OMAReductions.R_mo_206581_R2

/-!
Clark Kimberling's second differences, https://mathoverflow.net/questions/206581.
Statement by @jagraj28, finite reduction by @bigdegenenergy.
The table is indexed from zero. At each step we check primality and exclude
every earlier candidate strictly above the extrapolated lower bound.
-/

open OMA.S_mo_206581

private def entry (i : ℕ) : ℕ :=
  [2, 3, 5, 11, 19, 29, 41, 59, 79, 101, 127, 157, 191, 227, 269, 313, 359, 409, 461,
   521, 587, 659, 733, 809, 887, 967, 1049, 1151, 1259, 1373, 1489, 1607, 1733, 1861,
   1993, 2129, 2267, 2411, 2557, 2707, 2861, 3019, 3181, 3347, 3517, 3691, 3877, 4073,
   4271, 4481, 4703, 4931, 5167, 5407, 5651, 5897, 6151, 6421, 6701, 6983, 7283, 7589,
   7901, 8219, 8539, 8861, 9187, 9521, 9857, 10211, 10567, 10937][i]?.getD 0

private def test (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 105).all fun d =>
    decide (2 ≤ d → d * d ≤ n → ¬ d ∣ n)

private theorem test_iff {n : ℕ} (hn : n ≤ 11000) : test n = true ↔ n.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.prime_def_le_sqrt, Nat.le_sqrt]
  have h : n.sqrt < 105 := Nat.sqrt_lt.mpr (by omega)
  exact and_congr_right fun _ => ⟨fun f d hd hs =>
    f d (lt_of_le_of_lt (Nat.le_sqrt.mpr hs) h) hd hs, fun f d _ => f d⟩

private def valid (a b c : ℕ) : Bool :=
  decide (c ≤ 11000 ∧ test c = true ∧ 2*b < c+a) &&
    (List.range (c - (2*b - a + 1))).all (fun j => !(test (2*b - a + 1 + j)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certified :
    (List.range 70).all (fun i => valid (entry i) (entry (i+1)) (entry (i+2))) = true := by
  decide +kernel

private lemma least {a b c : ℕ} (h : valid a b c = true) :
    sInf {q : ℕ | q.Prime ∧ 2*b < q+a} = c := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  apply IsLeast.csInf_eq
  obtain ⟨⟨hc, ht, hb⟩, hgap⟩ := h
  refine ⟨⟨(test_iff hc).mp ht, hb⟩, ?_⟩
  intro q hq
  change q.Prime ∧ 2*b < q+a at hq
  by_contra! he
  have hp := hq.1.two_le
  have hn := hgap (q - (2*b - a + 1)) (by omega)
  rw [show 2*b - a + 1 + (q - (2*b - a + 1)) = q by omega] at hn
  have hpq := (test_iff (n := q) (by omega)).mpr hq.1
  simp [hpq] at hn

private lemma correct (i : ℕ) (hi : i < 72) : p i = entry i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => rw [p]; rfl
    | 1 => rw [p]; rfl
    | i+2 =>
      rw [p, ih (i+1) (by omega) (by omega), ih i (by omega) (by omega)]
      exact least (List.all_eq_true.mp certified i (List.mem_range.mpr (by omega)))

private def witness (k : ℕ) : ℕ :=
  [0, 2, 1, 5, 17, 45, 44, 69, 55, 58, 25][k]?.getD 0

private theorem values : (List.range 11).all (fun k =>
    let n := witness k
    decide (1 ≤ k → n < 70 ∧ (entry (n+2) : ℤ) - 2 * entry (n+1) + entry n = 2*k)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_206581_R2.H1 := by
  intro k hk h
  obtain ⟨hn, he⟩ := (of_decide_eq_true
    (List.all_eq_true.mp values k (List.mem_range.mpr (by omega)))) hk
  refine ⟨witness k, hn, ?_⟩
  rw [s, correct _ (by omega), correct _ (by omega), correct _ (by omega)]
  exact he
