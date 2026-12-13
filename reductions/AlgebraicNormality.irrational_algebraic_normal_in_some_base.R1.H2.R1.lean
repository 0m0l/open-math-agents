import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1

/-! Integer square-root blocks and a second-moment criterion for normality. -/
open Filter NormalNumber
open scoped Topology BigOperators

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H2_R1



private theorem floor_prefix (d b n : ℕ) :
    ⌊(b : ℝ)^n * Real.sqrt d⌋₊ = (Nat.sqrt (d * (b ^ n) ^ 2)) := by
  rw [← Real.nat_floor_real_sqrt_eq_nat_sqrt]
  congr 1
  push_cast
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_comm]

private theorem prefix_div (d b n : ℕ) (hb : 2 ≤ b) :
    (Nat.sqrt (d * (b ^ (n+1)) ^ 2)) / b = (Nat.sqrt (d * (b ^ n) ^ 2)) := by
  rw [← floor_prefix, ← floor_prefix, ← Nat.floor_div_natCast]
  congr 1
  have h : (b : ℝ) ≠ 0 := by positivity
  rw [pow_succ]
  field_simp

private theorem prefix_digit (d b n : ℕ) :
    digitSeq b (Real.sqrt d) n = (Nat.sqrt (d * (b ^ (n+1)) ^ 2)) % b := by
  let x := Real.sqrt (d : ℝ)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have decomp : Int.fract x + (⌊x⌋₊ : ℝ) = x := by
    rw [natCast_floor_eq_intCast_floor hx, Int.fract_add_floor]
  have eqn : (b : ℝ)^(n+1) * x =
      (b : ℝ)^(n+1) * Int.fract x + ((b^(n+1) * ⌊x⌋₊ : ℕ) : ℝ) := by
    push_cast
    rw [← mul_add, decomp]
  change ⌊(b : ℝ)^(n+1) * Int.fract x⌋₊ % b = _
  rw [← floor_prefix]
  change _ = ⌊(b : ℝ)^(n+1) * x⌋₊ % b
  rw [eqn, Nat.floor_add_natCast (mul_nonneg (by positivity) (Int.fract_nonneg _))]
  simp [pow_succ, Nat.add_mod, Nat.mul_mod]

/-- A single second moment controls the error of each residue frequency. -/
private theorem collision_uniform {m : ℕ} (hm : 0 < m) (f : ℕ → Fin m)
    (lim : Tendsto (fun N : ℕ => ∑ r : Fin m,
       ((((Finset.range N).filter (fun i => f i = r)).card : ℝ) / N)^2)
      atTop (𝓝 (1 / (m : ℝ)))) (r : Fin m) :
    Tendsto (fun N : ℕ => (((Finset.range N).filter (fun i => f i = r)).card : ℝ) / N)
      atTop (𝓝 (1 / (m : ℝ))) := by
  let p (N : ℕ) (s : Fin m) : ℝ := ((Finset.range N).filter (fun i => f i = s)).card / (N : ℝ)
  let u := 1 / (m : ℝ)
  change Tendsto (fun N => ∑ s, (p N s)^2) atTop (𝓝 u) at lim
  change Tendsto (fun N => p N r) atTop (𝓝 u)
  have total (N : ℕ) (hN : 0 < N) : ∑ s, p N s = 1 := by
    have hc := Finset.sum_card_fiberwise_eq_card_filter (Finset.range N) Finset.univ f
    simp at hc
    dsimp [p]
    rw [← Finset.sum_div, ← Nat.cast_sum, hc, div_self (by positivity)]
  have hu : (m : ℝ) * u = 1 := by
    dsimp [u]
    field_simp
  have var : ∀ᶠ N : ℕ in atTop, (∑ s, (p N s - u)^2) = (∑ s, (p N s)^2) - u := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    calc
      _ = ∑ s, ((p N s)^2 - p N s * (2*u) + u^2) := by
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, total N hN]
        simp [sq, ← mul_assoc, hu]
        ring
  have vlim : Tendsto (fun N => ∑ s, (p N s - u)^2) atTop (𝓝 0) :=
    (show Tendsto (fun N => (∑ s, (p N s)^2) - u) atTop (𝓝 0) by
      simpa using lim.sub_const u).congr' (var.mono fun _ h => h.symm)
  have slim : Tendsto (fun N => (p N r - u)^2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _)
      (fun N => Finset.single_le_sum (f := fun s => (p N s - u)^2)
        (fun s _ => sq_nonneg _) (Finset.mem_univ r)) vlim
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa [Function.comp_def, Real.dist_eq, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp slim

private theorem collision_count {m : ℕ} (f : ℕ → Fin m) (N : ℕ) :
    (((Finset.range N) ×ˢ (Finset.range N)).filter (fun ij => f ij.1 = f ij.2)).card =
      ∑ r : Fin m, (((Finset.range N).filter (fun i => f i = r)).card)^2 := by
  classical
  let s := Finset.range N
  let pairs := (s ×ˢ s).filter (fun ij => f ij.1 = f ij.2)
  have part := Finset.sum_card_fiberwise_eq_card_filter pairs Finset.univ (fun ij => f ij.1)
  simp only [Finset.mem_univ] at part
  calc
    _ = ∑ r, (pairs.filter (fun ij => f ij.1 = r)).card := by simpa [pairs,s] using part.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      have eqn : pairs.filter (fun ij => f ij.1 = r) =
          (s.filter (fun i => f i = r)) ×ˢ (s.filter (fun i => f i = r)) := by
        ext ij
        simp [pairs]
        grind
      rw [eqn, Finset.card_product, sq]

/-- Monotonicity of an unnormalized pair count interpolates square cutoffs. -/
private theorem square_cutoffs (C : ℕ → ℝ) (mono : Monotone C) (pos : ∀ n, 0 ≤ C n)
    (u : ℝ) (sample : Tendsto (fun s : ℕ => C (s^2) / (s : ℝ)^4) atTop (𝓝 u)) :
    Tendsto (fun n : ℕ => C n / (n : ℝ)^2) atTop (𝓝 u) := by
  have root : Tendsto Nat.sqrt atTop atTop := tendsto_atTop.mpr fun n =>
    (eventually_ge_atTop (n*n)).mono fun _ h => Nat.le_sqrt.mpr h
  have expand : Tendsto (fun s : ℕ => (1 + 1/(s : ℝ))^4) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat).pow 4
  have loLim : Tendsto (fun s : ℕ => C (s^2) / ((s : ℝ)+1)^4) atTop (𝓝 u) := by
    refine (show Tendsto _ _ (𝓝 u) by simpa using sample.div expand (by norm_num : (1 : ℝ) ≠ 0)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    dsimp
    field_simp
  have hiLim : Tendsto (fun s : ℕ => C ((s+1)^2) / (s : ℝ)^4) atTop (𝓝 u) := by
    have h := (sample.comp (tendsto_add_atTop_nat 1)).mul expand
    refine (show Tendsto _ _ (𝓝 u) by simpa only [mul_one] using h).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    dsimp
    push_cast
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (loLim.comp root) (hiLim.comp root)
  all_goals
    filter_upwards [eventually_ge_atTop 1] with n hn
    let s := n.sqrt
    have hs : 0 < s := Nat.le_sqrt.mpr (by simpa using hn : 1*1 ≤ n)
    have h₁ : s^2 ≤ n := by simpa [sq,s] using Nat.sqrt_le n
    have h₂ : n ≤ (s+1)^2 := by simpa [sq,s] using (Nat.lt_succ_sqrt n).le
    have m₁ := mono h₁
    have m₂ := mono h₂
    have a : (s : ℝ)^2 ≤ n := by exact_mod_cast h₁
    have b : (n : ℝ) ≤ ((s : ℝ)+1)^2 := by exact_mod_cast h₂
    have al : (s : ℝ)^4 ≤ (n : ℝ)^2 := by nlinarith [sq_le_sq' (by nlinarith [sq_nonneg (s : ℝ), Nat.cast_nonneg (α := ℝ) n] : - (n : ℝ) ≤ (s : ℝ)^2) a]
    have be : (n : ℝ)^2 ≤ ((s : ℝ)+1)^4 := by nlinarith [sq_le_sq' (by nlinarith [sq_nonneg ((s : ℝ)+1)] : -(((s : ℝ)+1)^2) ≤ (n : ℝ)) b]
  · exact div_le_div₀ (pos _) m₁ (by positivity) be
  · exact div_le_div₀ (pos _) m₂ (by positivity) al

/-- Integer separation for an approximation to a nonrational quadratic radical. -/
private theorem radical_separation (d : ℕ) (hd : 2 ≤ d) (sf : Squarefree d)
    (q p : ℤ) (hq : 0 < q) :
    1 ≤ |(q : ℝ) * Real.sqrt d - p| * |(q : ℝ) * Real.sqrt d + p| := by
  have ir : Irrational (Real.sqrt d) := irrational_sqrt_natCast_iff.mpr (by
    rintro ⟨a,heq⟩
    have unit := sf a (heq ▸ dvd_refl _)
    have ha := Nat.isUnit_iff.mp unit
    simp [ha] at heq
    omega)
  have mult := ir.intCast_mul (ne_of_gt hq)
  have zne : q^2 * (d : ℤ) - p^2 ≠ 0 := by
    intro z
    have eqn : ((q : ℝ) * Real.sqrt d)^2 = (p : ℝ)^2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact_mod_cast sub_eq_zero.mp z
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eqn with e | e
    · exact mult.ne_int p e
    · exact mult.ne_int (-p) (by simpa using e)
  have lo : (1 : ℝ) ≤ |(q : ℝ)^2 * d - (p : ℝ)^2| := by exact_mod_cast Int.one_le_abs zne
  rw [mul_comm (|_|) (|_|), ← abs_mul, ← sq_sub_sq, mul_pow, Real.sq_sqrt (by positivity)]
  exact lo

/-- If equal length-k integer blocks start at different places i < j, their
length is bounded by the distance between the two powers of the base. -/
theorem collision_separation (d b i j k : ℕ) (hd : 2 ≤ d) (sf : Squarefree d)
    (hb : 2 ≤ b) (hij : i < j)
    (same : Nat.sqrt (d * (b ^ (i+k))^2) % b^k =
            Nat.sqrt (d * (b ^ (j+k))^2) % b^k) :
    (b : ℝ)^k < 2 * ((b : ℝ)^j - (b : ℝ)^i) * Real.sqrt d + 1 := by
  let x := Real.sqrt (d : ℝ)
  let M := b^k
  let F (s : ℕ) := ⌊(b : ℝ)^s * x⌋₊
  let p : ℤ := (F (j+k) / M : ℕ) - (F (i+k) / M : ℕ)
  let q : ℤ := (b^j : ℕ) - (b^i : ℕ)
  have hi : b^i < b^j := pow_lt_pow_right₀ (by omega) hij
  have hq : 0 < q := by
    apply sub_pos.mpr
    exact_mod_cast hi
  have hMr : (M : ℝ) ≥ 1 := by
    dsimp [M]
    exact_mod_cast Nat.one_le_pow k b (by omega)
  have rem : F (i+k) % M = F (j+k) % M := by simpa only [F,x,M,floor_prefix] using same
  have divrel : (M : ℤ) * p = (F (j+k) : ℤ) - F (i+k) := by
    have hi' := Nat.mod_add_div (F (i+k)) M
    have hj' := Nat.mod_add_div (F (j+k)) M
    rw [rem] at hi'
    have addI : ((F (j+k) % M : ℕ) : ℤ) + (M : ℤ) * ((F (i+k) / M : ℕ) : ℤ) = F (i+k) := by exact_mod_cast hi'
    have addJ : ((F (j+k) % M : ℕ) : ℤ) + (M : ℤ) * ((F (j+k) / M : ℕ) : ℤ) = F (j+k) := by exact_mod_cast hj'
    unfold p
    rw [mul_sub]
    linarith only [addI,addJ]
  have dr : (M : ℝ) * p = (F (j+k) : ℝ) - F (i+k) := by exact_mod_cast divrel
  have low (s : ℕ) : (F s : ℝ) ≤ (b : ℝ)^s * x := Nat.floor_le (by dsimp [x]; positivity)
  have high (s : ℕ) : (b : ℝ)^s * x < F s + 1 := Nat.lt_floor_add_one _
  have scale (s : ℕ) : (b : ℝ)^(s+k) * x = (M : ℝ) * ((b : ℝ)^s * x) := by
    simp [M,pow_add]
    ring
  have qr : (q : ℝ) = (b : ℝ)^j - (b : ℝ)^i := by simp [q]
  have gap : (M : ℝ) * |(q : ℝ)*x - p| < 1 := by
    rw [← abs_of_nonneg (show 0 ≤ (M : ℝ) by positivity), ← abs_mul, abs_lt]
    rw [mul_sub, dr, qr, sub_mul, mul_sub, ← scale, ← scale]
    constructor <;> linarith [low (i+k),low (j+k),high (i+k),high (j+k)]
  have unitGap : |(q : ℝ)*x-p| < 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hMr (abs_nonneg ((q : ℝ)*x-p))]
  have hpos : 0 ≤ (q : ℝ)*x := by dsimp [x]; positivity
  have upper : |(q : ℝ)*x+p| ≤ 2*((q : ℝ)*x)+1 := by
    obtain ⟨hl,hr⟩ := abs_lt.mp unitGap
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  change (b : ℝ)^k < 2 * ((b : ℝ)^j - (b : ℝ)^i) * x + 1
  rw [← qr]
  by_contra! contra
  have large : |(q : ℝ)*x+p| ≤ (M : ℝ) := by
    have eqM : (M : ℝ) = (b : ℝ)^k := by simp [M]
    rw [eqM]
    linarith
  have lo := radical_separation d hd sf q p hq
  change 1 ≤ |(q : ℝ)*x-p| * |(q : ℝ)*x+p| at lo
  nlinarith [mul_le_mul_of_nonneg_left large (abs_nonneg ((q : ℝ)*x-p))]
/-- Read any fractional word of a real square root from one integer square root. -/
def H1 : Prop :=
  ∀ (d b k : ℕ), 2 ≤ b → ∀ w : Fin k → ℕ, (∀ j, w j < b) →
    ∃ r < b ^ k, ∀ i : ℕ,
      (∀ j : Fin k, digitSeq b (Real.sqrt d) (i + j) = w j) ↔
        Nat.sqrt (d * (b ^ (i + k)) ^ 2) % b ^ k = r

/-- At square sample sizes, count equal integer residues in ordered pairs
of starting positions. One limit per length suffices. -/
def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → Squarefree d → ∃ b : ℕ, 2 ≤ b ∧ ∀ k : ℕ,
    Tendsto (fun s : ℕ => ((((Finset.range (s^2)) ×ˢ (Finset.range (s^2))).filter
      (fun ij => Nat.sqrt (d * (b ^ (ij.1 + k)) ^ 2) % b ^ k =
        Nat.sqrt (d * (b ^ (ij.2 + k)) ^ 2) % b ^ k)).card : ℝ) / (s : ℝ)^4)
      atTop (𝓝 (1 / (b : ℝ) ^ k))


theorem main : H1 → H2 → OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1.H2 := by
  intro words collisions d hd hfree
  obtain ⟨b,hb,energy⟩ := collisions d hd hfree
  refine ⟨b,hb,?_⟩
  intro k w hw
  obtain ⟨r,hr,readWord⟩ := words d b k hb w hw
  have hm : 0 < b^k := pow_pos (by omega) _
  let f (i : ℕ) : Fin (b^k) := ⟨Nat.sqrt (d * (b ^ (i + k)) ^ 2) % b ^ k, Nat.mod_lt _ hm⟩
  let C (N : ℕ) : ℝ := (((Finset.range N ×ˢ Finset.range N).filter
    (fun ij => f ij.1 = f ij.2)).card : ℕ)
  have mono : Monotone C := by
    intro N N' h
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    exact Finset.filter_subset_filter _ (Finset.product_subset_product
      (Finset.range_mono h) (Finset.range_mono h))
  have allSizes := square_cutoffs C mono (fun N => by dsimp [C]; positivity)
    (1 / (b : ℝ)^k) (by simpa only [C, Fin.ext_iff, f] using energy k)
  have distribution := collision_uniform hm f (by
    simpa only [C, collision_count, Nat.cast_sum, Nat.cast_pow, div_pow, Finset.sum_div] using allSizes)
    ⟨r,hr⟩
  simpa only [Fin.ext_iff, Nat.cast_pow, f, readWord] using distribution
/-- Every fractional word has an exact residue test, including words with leading zeros. -/
theorem read_words : H1 := by
  intro d b k hb
  induction k with
  | zero =>
    intro w hw
    exact ⟨0, by simp, fun i => by simp [Nat.mod_one]⟩
  | succ k ih =>
    intro w hw
    obtain ⟨r, hr, matchPrefix⟩ := ih (fun j => w j.castSucc) (fun j => hw j.castSucc)
    let a := w (Fin.last k)
    have ha : a < b := hw _
    refine ⟨a + b * r, ?_, ?_⟩
    · rw [pow_succ']
      nlinarith [Nat.mul_le_mul_left b (Nat.succ_le_of_lt hr)]
    intro i
    rw [Fin.forall_fin_succ', pow_succ' b k, Nat.mod_mul, ← Nat.add_assoc, prefix_div d b (i+k) hb,
      ← prefix_digit]
    change ((_ ∧ digitSeq b (Real.sqrt d) (i+k) = a) ↔ _)
    simp only [Fin.val_castSucc]
    rw [matchPrefix i]
    constructor
    · rintro ⟨h₁,h₂⟩
      rw [h₁,h₂]
    · intro eqn
      have hd : digitSeq b (Real.sqrt d) (i+k) < b := Nat.mod_lt _ (by omega)
      have last := congrArg (· % b) eqn
      have first := congrArg (· / b) eqn
      simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt ha] at last
      simp [Nat.add_mul_div_left, Nat.div_eq_of_lt hd, Nat.div_eq_of_lt ha, show 0 < b by omega] at first
      exact ⟨first,last⟩

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H2_R1
