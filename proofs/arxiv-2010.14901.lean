import OMAStatements.S_arxiv_2010_14901

open OMA.S_arxiv_2010_14901
open Filter Finset

namespace OMA.P_arxiv_2010_14901

noncomputable def gamma := Real.eulerMascheroniConstant

lemma harmonic_error (N : ℕ) (hn : 0 < N) :
    0 ≤ (harmonic N : ℝ) - Real.log N - gamma ∧
    (harmonic N : ℝ) - Real.log N - gamma ≤ 1 / (N : ℝ) := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' N
  rw [Real.eulerMascheroniSeq', if_neg hn.ne'] at h
  have h' := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant N
  rw [Real.eulerMascheroniSeq] at h'
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  have H := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (N : ℝ) + 1) hN)
  rw [Real.log_div (by positivity) hN.ne'] at H
  constructor
  · unfold gamma; linarith
  · unfold gamma
    calc
      _ ≤ Real.log ((N : ℝ) + 1) - Real.log N := by linarith
      _ ≤ ((N : ℝ) + 1) / N - 1 := H
      _ = _ := by field_simp; ring

def approx (k : ℕ) : ℚ :=
  let m := 2*k+6
  let N := 2^m
  harmonic N - (m : ℚ) * (harmonic (2*N) - harmonic N)

lemma scale_bound (k : ℕ) : (2:ℝ)*k+7 ≤ (2:ℝ)^(k+3) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [show k+1+3 = k+3+1 by omega, pow_succ]
    linarith [show (0:ℝ) ≤ k by positivity]

lemma approx_error (k : ℕ) :
    |(2 : ℝ)^k * ((approx k : ℝ) - gamma)| ≤ 1/8 := by
  let m := 2*k+6
  let N : ℕ := 2^m
  have hn : 0 < N := by dsimp [N]; positivity
  obtain ⟨h1,h2⟩ := harmonic_error N hn
  obtain ⟨h3,h4⟩ := harmonic_error (2*N) (by positivity)
  have hm : (0:ℝ) ≤ m := by positivity
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hl : Real.log (N : ℝ) = (m : ℝ) * Real.log 2 := by
    simp [N, Real.log_pow]
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hN.ne'] at h3 h4
  have hb : (m : ℝ) + 1 ≤ (2:ℝ)^(k+3) := by
    dsimp [m]
    push_cast
    linarith [scale_bound k]
  have hscale : (2:ℝ)^k * (((m:ℝ)+1)/(N:ℝ)) ≤ 1/8 := by
    have he : (N:ℝ) = (2:ℝ)^k * (2:ℝ)^(k+3) * 8 := by
      simp only [N, m, Nat.cast_pow, Nat.cast_ofNat]
      rw [show 2*k+6 = k+(k+3)+3 by omega, pow_add, pow_add]
      norm_num
    rw [← mul_div_assoc, div_le_iff₀ hN, he]
    nlinarith [mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ 2^k by positivity)]

  have H := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (m:ℝ)+1 by positivity)
  have H' := mul_le_mul_of_nonneg_left h4 hm
  have H1 := mul_nonneg hm h3
  have H2 := mul_nonneg (show (0:ℝ) ≤ (m:ℝ)+1 by positivity) h1
  have H3 : (m:ℝ)*(1/(2*(N:ℝ))) ≤ ((m:ℝ)+1)/(N:ℝ) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hN]
    nlinarith
  have er : (approx k : ℝ) - gamma =
      ((m:ℝ)+1)*((harmonic N:ℝ)-Real.log N-gamma) -
      (m:ℝ)*((harmonic (2*N):ℝ)-(Real.log 2+Real.log N)-gamma) := by
    change (↑(harmonic N - (m:ℚ)*(harmonic (2*N)-harmonic N)):ℝ) - gamma = _
    push_cast
    rw [hl]
    ring
  have hu : (approx k : ℝ) - gamma ≤ ((m:ℝ)+1)/(N:ℝ) := by
    rw [er]
    calc
      _ ≤ ((m:ℝ)+1)*(1/(N:ℝ)) := by linarith
      _ = _ := by ring
  have hd : -((m:ℝ)+1)/(N:ℝ) ≤ (approx k : ℝ) - gamma := by
    rw [er]
    rw [neg_div]
    linarith
  rw [abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ 2^k by positivity)
    rw [neg_div, mul_neg] at h
    linarith
  · exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans hscale

def harmE (e : Expr) : Expr :=
  .sum e (.div (.num 1) (.add (.var 0) (.num 1)))

def stageE : Expr := .add (.mul (.num 2) (.var 0)) (.num 6)
def sizeE : Expr := .powTwo stageE
def approxE : Expr :=
  .sub (harmE sizeE) (.mul stageE (.sub (harmE (.mul (.num 2) sizeE)) (harmE sizeE)))
def resE : Expr := .sub (.mul (.powTwo (.var 0)) approxE) (.var 1)
def digitE : Expr :=
  .branch resE (.num (3/4)) (.num 0) (.branch resE (.num (5/4)) (.num 1) (.num 2))

def digit (k : ℕ) (a : ℚ) : ℚ :=
  if 2^k * approx k - a ≤ 3/4 then 0 else
  if 2^k * approx k - a ≤ 5/4 then 1 else 2

lemma eval_harmE (v : List ℚ) (e : Expr) (n : ℕ) (h : eval v e = n) :
    eval v (harmE e) = harmonic n := by
  simp [harmE, eval, h, harmonic, one_div]

lemma eval_digitE (k : ℕ) (a i : ℚ) :
    eval [↑k,a,i] digitE = digit k a := by
  have hs : eval [↑k,a,i] stageE = (↑(2*k+6 : ℕ):ℚ) := by
    simp [stageE, eval]
  have hn : eval [↑k,a,i] sizeE = (↑(2^(2*k+6) : ℕ):ℚ) := by
    rw [sizeE, eval, hs, Nat.floor_natCast]
    push_cast
    rfl
  have hn' : eval [↑k,a,i] (.mul (.num 2) sizeE) = (↑(2*2^(2*k+6) : ℕ):ℚ) := by
    simp [eval, hn]
  have ha : eval [↑k,a,i] approxE = approx k := by
    simp only [approxE, eval, hs, eval_harmE _ _ _ hn, eval_harmE _ _ _ hn', approx]
  simp only [digitE, resE, eval, ha, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Nat.floor_natCast, digit]

def sampler : Sampler :=
  ⟨[], fun b => .branch (.var 0) (.num 0)
    (.next [.num 0, .num (if b then 1 else 0)])
    (if b then .next [.add (.mul (.num 2) (.var 1)) digitE, .var 2]
     else .branch digitE (.var 2) (.ret false) (.ret true))⟩

lemma mass_start (test : Bool → Bool) (n : ℕ) :
    mass sampler test (n+1) 0 [] =
      (mass sampler test n 1 [0,0] + mass sampler test n 1 [0,1])/2 := by
  simp [mass, sampler, contribution, eval]

lemma mass_step (test : Bool → Bool) (n k : ℕ) (hk : 0 < k) (a i : ℚ) :
    mass sampler test (n+1) k [a,i] =
    ((if test (decide (i < digit k a)) then 1 else 0) +
      mass sampler test n (k+1) [2*a+digit k a,i])/2 := by
  have h : ¬ (k:ℚ) ≤ 0 := by exact_mod_cast (not_le.mpr hk)
  simp only [mass, sampler, contribution, Bool.false_eq_true,
    if_false, if_true, eval, eval_digitE, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, h, List.map_cons, List.map_nil]
  split <;> rename_i hd
  · simp [not_lt.mpr hd]
  · simp [lt_of_not_ge hd]

lemma digit_bounds (k : ℕ) (a : ℚ) :
    digit k a = 0 ∨ digit k a = 1 ∨ digit k a = 2 := by
  unfold digit
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

noncomputable def resid (k : ℕ) (a : ℚ) : ℝ := 2^k * gamma - a

lemma resid_step (k : ℕ) (a : ℚ) :
    resid (k+1) (2*a+digit k a) = 2*resid k a - digit k a := by
  simp [resid, pow_succ]
  ring

lemma resid_bounds (k : ℕ) (a : ℚ) (h : resid k a ∈ Set.Icc (1/4) (7/4)) :
    resid (k+1) (2*a+digit k a) ∈ Set.Icc (1/4) (7/4) := by
  have he := approx_error k
  rw [abs_le] at he
  rw [resid_step]
  rcases h with ⟨hl,hu⟩
  unfold digit
  split <;> rename_i hd
  · have hd' : (2:ℝ)^k * (approx k:ℝ) - a ≤ 3/4 := by
      have H := (Rat.cast_le (K := ℝ)).mpr hd
      push_cast at H
      exact H
    simp only [Rat.cast_zero, sub_zero, Set.mem_Icc]
    unfold resid at *
    constructor <;> nlinarith
  · have hd' : 3/4 < (2:ℝ)^k * (approx k:ℝ) - a := by
      have H := (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge hd)
      push_cast at H
      exact H
    split <;> rename_i hd2
    · have hd2' : (2:ℝ)^k * (approx k:ℝ) - a ≤ 5/4 := by
        have H := (Rat.cast_le (K := ℝ)).mpr hd2
        push_cast at H
        exact H
      simp only [Rat.cast_one, Set.mem_Icc]
      unfold resid at *
      constructor <;> nlinarith
    · have hd2' : 5/4 < (2:ℝ)^k * (approx k:ℝ) - a := by
        have H := (Rat.cast_lt (K := ℝ)).mpr (lt_of_not_ge hd2)
        push_cast at H
        exact H
      simp only [Rat.cast_ofNat, Set.mem_Icc]
      unfold resid at *
      constructor <;> nlinarith

noncomputable def pairMass (test : Bool → Bool) (n k : ℕ) (a : ℚ) : ℝ :=
  mass sampler test n k [a,0] + mass sampler test n k [a,1]

lemma pair_step (n k : ℕ) (hk : 0 < k) (a : ℚ) :
    pairMass id (n+1) k a =
      ((digit k a : ℝ) + pairMass id n (k+1) (2*a+digit k a))/2 := by
  unfold pairMass
  rw [mass_step _ _ _ hk, mass_step _ _ _ hk]
  rcases digit_bounds k a with h|h|h <;> norm_num [h] <;> ring

lemma pair_error (n k : ℕ) (hk : 0 < k) (a : ℚ) (h : resid k a ∈ Set.Icc (1/4) (7/4)) :
    |pairMass id n k a - resid k a| ≤ 2*(1/2:ℝ)^n := by
  induction n generalizing k a with
  | zero =>
    simp [pairMass, mass, abs_le]
    obtain ⟨hl,hu⟩ := h
    exact ⟨by linarith, by linarith⟩
  | succ n ih =>
    rw [pair_step _ _ hk]
    have H := ih (k+1) (by omega) (2*a+digit k a) (resid_bounds k a h)
    rw [resid_step, abs_le] at H
    rw [abs_le, pow_succ]
    constructor <;> linarith [H.1,H.2]

lemma total (n k : ℕ) (hk : 0 < k) (a i : ℚ) :
    mass sampler (fun _ => true) n k [a,i] = 1-(1/2:ℝ)^n := by
  induction n generalizing k a i with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass_step _ _ _ hk, ih _ (by omega)]
    simp
    ring


lemma start_total (n : ℕ) :
    mass sampler (fun _ => true) (n+1) 0 sampler.initial = 1-(1/2:ℝ)^n := by
  change mass sampler (fun _ => true) (n+1) 0 [] = _
  rw [mass_start, total _ _ (by decide), total _ _ (by decide)]
  ring

lemma sum_total (m : ℕ) :
    ∑ n ∈ range (m+1), (1-mass sampler (fun _ => true) n 0 sampler.initial) =
      3 - 2*(1/2:ℝ)^m := by
  induction m with
  | zero => norm_num [mass]
  | succ m ih =>
    rw [sum_range_succ, ih, start_total, pow_succ]
    ring

end OMA.P_arxiv_2010_14901
open OMA.P_arxiv_2010_14901

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_14901.main := by
  have hz : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨sampler, ?_, ?_, ?_, ?_⟩
  · apply (tendsto_add_atTop_iff_nat 1).mp
    have h : resid 1 0 ∈ Set.Icc (1/4) (7/4) := by
      simp [resid, gamma, Set.mem_Icc]
      constructor <;> linarith [Real.one_half_lt_eulerMascheroniConstant,Real.eulerMascheroniConstant_lt_two_thirds]
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ hz
    intro n
    change dist (mass sampler id (n+1) 0 []) _ ≤ _
    rw [mass_start]
    have H := pair_error n 1 (by decide) 0 h
    rw [abs_le] at H
    simp only [resid, pairMass, gamma, pow_one, Rat.cast_zero, sub_zero] at H
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [H.1,H.2]
  · apply (tendsto_add_atTop_iff_nat 1).mp
    have H := (tendsto_const_nhds (x := (1:ℝ))).sub hz
    simpa only [start_total, sub_zero] using H
  · intro n
    rw [start_total]
    ring_nf
    exact le_rfl
  · intro m
    cases m with
    | zero => simp
    | succ m =>
      rw [sum_total]
      have h : (0:ℝ) ≤ (1/2)^m := by positivity
      linarith
