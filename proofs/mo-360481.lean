import OMAStatements.S_mo_360481
import Mathlib

theorem X360481_step (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    a ≤ Real.sqrt (a * b) ∧ Real.sqrt (a * b) ≤ (a + b) / 2 ∧ (a + b) / 2 ≤ b ∧
      (a + b) / 2 - Real.sqrt (a * b) ≤ (b - a) / 2 := by
  have h1 : a ≤ Real.sqrt (a * b) := by
    have : Real.sqrt (a * a) ≤ Real.sqrt (a * b) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_mul_self ha] at this
  have h2 : Real.sqrt (a * b) ≤ (a + b) / 2 := by
    have : Real.sqrt (a * b) ≤ Real.sqrt ((a + b) / 2 * ((a + b) / 2)) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a - b)])
    rwa [Real.sqrt_mul_self (by linarith)] at this
  refine ⟨h1, h2, by linarith, by linarith⟩

open OMA.S_mo_360481 in
theorem X360481_props (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ n,
    0 ≤ (bracket x y n).1 ∧ (bracket x y n).1 ≤ (bracket x y n).2 ∧
    (bracket x y n).1 ≤ (bracket x y (n + 1)).1 ∧ (bracket x y (n + 1)).2 ≤ (bracket x y n).2 ∧
    ((bracket x y n).2 - (bracket x y n).1) * 2 ^ n ≤ (bracket x y 0).2 - (bracket x y 0).1 := by
  intro n
  induction n with
  | zero =>
    have h0 : 0 ≤ (bracket x y 0).1 := by simp [bracket]; exact ⟨hx, hy⟩
    have h1 : (bracket x y 0).1 ≤ (bracket x y 0).2 := by simp [bracket]
    obtain ⟨s1, s2, s3, s4⟩ := X360481_step _ _ h0 h1
    refine ⟨h0, h1, ?_, ?_, by simp⟩
    · simp only [bracket] at s1 ⊢; exact s1
    · simp only [bracket] at s3 ⊢; exact s3
  | succ n ih =>
    obtain ⟨h0, h1, -, -, h5⟩ := ih
    obtain ⟨s1, s2, s3, s4⟩ := X360481_step _ _ h0 h1
    have e : bracket x y (n + 1) = (Real.sqrt ((bracket x y n).1 * (bracket x y n).2),
        ((bracket x y n).1 + (bracket x y n).2) / 2) := rfl
    have h0' : 0 ≤ (bracket x y (n + 1)).1 := by rw [e]; exact Real.sqrt_nonneg _
    have h1' : (bracket x y (n + 1)).1 ≤ (bracket x y (n + 1)).2 := by rw [e]; exact s2
    obtain ⟨t1, t2, t3, t4⟩ := X360481_step _ _ h0' h1'
    have e2 : bracket x y (n + 1 + 1) = (Real.sqrt ((bracket x y (n + 1)).1 * (bracket x y (n + 1)).2),
        ((bracket x y (n + 1)).1 + (bracket x y (n + 1)).2) / 2) := rfl
    refine ⟨h0', h1', ?_, ?_, ?_⟩
    · rw [e2]; exact t1
    · rw [e2]; exact t3
    · rw [e, pow_succ]
      simp only
      nlinarith [pow_pos (by norm_num : (0:ℝ) < 2) n]

open OMA.S_mo_360481 in
theorem X360481_agm (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ n,
    (bracket x y n).1 ≤ agm x y ∧ agm x y ≤ (bracket x y n).2 := by
  have P := X360481_props x y hx hy
  have monoL : Monotone (fun n => (bracket x y n).1) :=
    monotone_nat_of_le_succ (fun n => (P n).2.2.1)
  have antiU : Antitone (fun n => (bracket x y n).2) :=
    antitone_nat_of_succ_le (fun n => (P n).2.2.2.1)
  have LU : ∀ n m, (bracket x y n).1 ≤ (bracket x y m).2 := by
    intro n m
    calc (bracket x y n).1 ≤ (bracket x y (max n m)).1 := monoL (le_max_left _ _)
      _ ≤ (bracket x y (max n m)).2 := (P _).2.1
      _ ≤ (bracket x y m).2 := antiU (le_max_right _ _)
  have bdd : BddAbove (Set.range (fun n => (bracket x y n).1)) := by
    refine ⟨(bracket x y 0).2, ?_⟩
    rintro _ ⟨n, rfl⟩; exact LU n 0
  intro n
  constructor
  · exact le_csSup bdd ⟨n, rfl⟩
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k, rfl⟩; exact LU k n

open OMA.S_mo_360481 in
theorem OMA.solution : type_of% @OMA.S_mo_360481.main := by
  intro b ε f p q hε hp hq hpb hqb
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨a, d, c, e, hal, hA⟩
    have hx : (0 : ℝ) ≤ (a : ℝ) / d := by positivity
    have hy : (0 : ℝ) ≤ (c : ℝ) / e := by positivity
    set x := (a : ℝ) / d
    set y := (c : ℝ) / e
    have P := X360481_props x y hx hy
    have G := X360481_agm x y hx hy
    set A := agm x y
    rw [abs_sub_lt_iff] at hA
    set δ := min (A - ((p : ℝ) / q - ε)) (((p : ℝ) / q + ε) - A) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    set D := (bracket x y 0).2 - (bracket x y 0).1
    obtain ⟨n, hn⟩ := exists_nat_gt (D / δ)
    have hn2 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hD : D < δ * 2 ^ n := by
      rw [div_lt_iff₀ hδ0] at hn; nlinarith
    have hgap : (bracket x y n).2 - (bracket x y n).1 < δ := by
      have := (P n).2.2.2.2
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      by_contra hc; push Not at hc
      nlinarith
    have hd1 : δ ≤ A - ((p : ℝ) / q - ε) := min_le_left _ _
    have hd2 : δ ≤ ((p : ℝ) / q + ε) - A := min_le_right _ _
    obtain ⟨g1, g2⟩ := G n
    refine ⟨n, a, d, c, e, hal, ?_, ?_⟩
    · linarith
    · linarith
  · rintro ⟨n, a, d, c, e, hal, hz⟩
    refine ⟨a, d, c, e, hal, ?_⟩
    have hx : (0 : ℝ) ≤ (a : ℝ) / d := by positivity
    have hy : (0 : ℝ) ≤ (c : ℝ) / e := by positivity
    obtain ⟨g1, g2⟩ := X360481_agm _ _ hx hy n
    have hz' : (p : ℝ) / q - ε < (bracket ((a : ℝ) / d) ((c : ℝ) / e) n).1 ∧
        (bracket ((a : ℝ) / d) ((c : ℝ) / e) n).2 < (p : ℝ) / q + ε := hz
    rw [abs_sub_lt_iff]
    constructor <;> linarith [hz'.1, hz'.2]
  · intro _ _
    have hr : (0 : ℝ) ≤ (p : ℝ) / q := by positivity
    have hconst : ∀ n, bracket ((p : ℝ) / q) ((p : ℝ) / q) n = ((p : ℝ) / q, (p : ℝ) / q) := by
      intro n
      induction n with
      | zero => simp [bracket]
      | succ n ih =>
        show (Real.sqrt ((bracket _ _ n).1 * (bracket _ _ n).2), ((bracket _ _ n).1 + (bracket _ _ n).2) / 2) = _
        rw [ih]
        simp only [Real.sqrt_mul_self hr]
        congr 1; ring
    have : agm ((p : ℝ) / q) ((p : ℝ) / q) = (p : ℝ) / q := by
      unfold agm
      simp only [hconst]
      rw [Set.range_const, csSup_singleton]
    rw [this, sub_self, abs_zero]; exact hε
