import OMAReductions.R_mo_415268_R1

-- Step mo-415268.R1.H1: hypothesis H1 of reduction mo-415268.R1
-- Credit: @vavo
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/283999
-- @damred's rational representation using @vavo's A266003 identity
-- and the positive interval and scaling idea of @wtho704.
namespace Sun432
private lemma npow2 (x : ℚ) (n : ℕ) : padicNorm 2 (x^n) = padicNorm 2 x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

private lemma two : padicNorm 2 2 = 1/2 := by
  simpa using padicNorm.padicNorm_p (p := 2) (by decide)

private lemma dominant {x y : ℚ} (h : padicNorm 2 y < padicNorm 2 x) :
    padicNorm 2 (x + y) = padicNorm 2 x := by
  rw [padicNorm.add_eq_max_of_ne h.ne', max_eq_left h.le]

private def X (t : ℚ) : ℚ :=
  273903400289868888 - 842542139179356*t - 159844837636*t^3

private def Y (t : ℚ) : ℚ :=
  49899689105819382984*t^2 + 3542999930643019271040*t
    - 2904860234359028*t^4 - 319078437813708635165796

private def Z (t : ℚ) : ℚ :=
  154463613264133357959544*t^6 - 4133519457922912722166957224*t^4
    - 275842226201373767598715911936*t^3 + 40726968030169615910194447936968*t^2
    + 2821829003060403578231537898489216*t - 141273114472394136716414864533333272

private def D : ℚ := 2^16 * 3^4 * 7^2 * 11^12 * 17^9 * 1069^12

private theorem identity (t : ℚ) : X t ^ 4 + Y t ^ 3 + Z t ^ 2 = D * (t - 32) := by
  unfold X Y Z D
  ring

private theorem positive (t : ℚ) (hl : 64 ≤ t) (hu : t ≤ 65) :
    0 < X t ∧ 0 < Y t ∧ 0 < Z t := by
  have ht : 0 ≤ t := by linarith
  have h2 := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 64) hl 2
  have h3 := pow_le_pow_left₀ ht hu 3
  have h4 := pow_le_pow_left₀ ht hu 4
  have h6 := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 64) hl 6
  unfold X Y Z
  exact ⟨by linarith only [hu, h3], by linarith only [hl, h2, h4],
    by linarith only [hl, h2, h3, h4, h6]⟩

/-- Every positive rational lies in a rational twelfth-power dilate of [32,33]. -/
private theorem scale (x : ℚ) (hx : 0 < x) :
    ∃ q : ℚ, 0 < q ∧ padicNorm 2 q = 1 ∧ 32 ≤ x / q^12 ∧ x / q^12 ≤ 33 := by
  let b : ℚ := 1001 / 999
  have hb : 0 < b := by norm_num [b]
  obtain ⟨k, hlo, hhi⟩ := exists_mem_Ico_zpow
    (by positivity : 0 < x / 32) (by norm_num [b] : 1 < b^12)
  have he : (b^12)^k = (b^k)^12 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul']
  rw [zpow_add₀ (by positivity : b^12 ≠ 0), zpow_one, he] at hhi
  rw [he] at hlo
  have hq : 0 < (b^k)^12 := by positivity
  refine ⟨b^k, by positivity, ?_, (le_div_iff₀ hq).2 ?_, (div_le_iff₀ hq).2 ?_⟩
  · have hb1 : padicNorm 2 b = 1 := by
      unfold b
      rw [padicNorm.div, show padicNorm 2 1001 = 1 from (padicNorm.nat_eq_one_iff 1001).mpr (by decide),
          show padicNorm 2 999 = 1 from (padicNorm.nat_eq_one_iff 999).mpr (by decide), div_one]
    cases k with
    | ofNat i => simp [npow2, hb1]
    | negSucc i => rw [zpow_negSucc, inv_eq_one_div, padicNorm.div, padicNorm.one, npow2, hb1, one_pow, div_one]
  · linarith only [hlo]
  · have hb' : b^12 ≤ 33 / 32 := by norm_num [b]
    linarith only [hhi, mul_le_mul_of_nonneg_left hb' hq.le]

/-- A finite fibre would have a point of maximal 2-adic abscissa norm.
Doubling at that point multiplies the norm by four. -/
private lemma infiniteFiber {A x y : ℚ} (h : y^2 = x^3 + A)
    (ha : padicNorm 2 A < padicNorm 2 x ^ 3) :
    {P : ℚ × ℚ | P.2^2 = P.1^3 + A}.Infinite := by
  intro hf
  obtain ⟨⟨u,v⟩, huv, hmax⟩ := Set.exists_max_image _ (fun p : ℚ × ℚ => padicNorm 2 p.1) hf
    ⟨(x,y),h⟩
  change v^2 = u^3 + A at huv
  have hux : padicNorm 2 x ≤ padicNorm 2 u := by
    by_contra! hlt
    exact hlt.not_ge (hmax (x,y) h)
  have hu := ha.trans_le (pow_le_pow_left₀ (padicNorm.nonneg _) hux 3)
  have up : 0 < padicNorm 2 u := by
    by_contra! hle
    have hz := le_antisymm hle (padicNorm.nonneg _)
    rw [hz] at hu
    linarith [padicNorm.nonneg (p := 2) A]
  have hv : padicNorm 2 v ^ 2 = padicNorm 2 u ^ 3 := by
    rw [← npow2, huv, dominant (by rw [npow2]; exact hu), npow2]
  have vn : v ≠ 0 := by
    intro he
    rw [he, padicNorm.zero] at hv
    exact (by positivity : 0 < padicNorm 2 u ^ 3).ne' (by simpa using hv.symm)
  let s := 3*u^2/(2*v)
  let w := s^2 - 2*u
  have hs : padicNorm 2 (s^2) = 4 * padicNorm 2 u := by
    have three : padicNorm 2 3 = 1 := (padicNorm.nat_eq_one_iff 3).mpr (by decide)
    unfold s
    rw [npow2, padicNorm.div, padicNorm.mul, padicNorm.mul, three, two,
      npow2, div_pow, mul_pow, mul_pow, hv]
    field_simp
    ring
  have hw : padicNorm 2 w = 4 * padicNorm 2 u := by
    unfold w
    rw [sub_eq_add_neg, dominant, hs]
    rw [padicNorm.neg, padicNorm.mul, two, hs]
    linarith
  have hmem : (w, s*(u-w)-v) ∈ {P : ℚ × ℚ | P.2^2 = P.1^3 + A} := by
    change (s*(u-w)-v)^2 = w^3 + A
    have ht : 2*v*s = 3*u^2 := by unfold s; field_simp
    unfold w
    linear_combination huv + (s^2 - 3*u) * ht
  have hw' : padicNorm 2 u < padicNorm 2 w := by linarith
  exact hw'.not_ge (hmax _ hmem)

private lemma bound (n : ℕ) (t : ℚ) (k : ℕ) :
    padicNorm 2 (n * t^k) ≤ padicNorm 2 t ^ k := by
  rw [padicNorm.mul, npow2]
  exact mul_le_of_le_one_left (pow_nonneg (padicNorm.nonneg _) _) (padicNorm.of_nat _)

-- The leading coefficients of X and Y both have 2-adic norm 1/4.
-- The fourth power of X is therefore strictly smaller in norm than the cube of Y.
private lemma coordinates (t : ℚ) (ht : 16 < padicNorm 2 t) :
    padicNorm 2 (X t) ≤ padicNorm 2 t ^ 3 / 4 ∧
    padicNorm 2 (Y t) = padicNorm 2 t ^ 4 / 4 := by
  let T := padicNorm 2 t
  have ht' : 16 < T := ht
  have h1 : 1 ≤ T := by linarith
  have h2 : T ≤ T^2 := by nlinarith
  have h3 : T^2 < T^3/4 := by nlinarith [mul_lt_mul_of_pos_right ht' (by positivity : 0 < T^2)]
  have h4 : T^2 < T^4/4 := by nlinarith [show T^3 ≤ T^4 from pow_le_pow_right₀ h1 (by decide : 3 ≤ 4)]
  have hc (a : ℕ) (ha : ¬ 2 ∣ a) : padicNorm 2 (4*a) = 1/4 := by
    rw [show (4:ℚ) = 2^2 by norm_num, padicNorm.mul, npow2, two,
      (padicNorm.nat_eq_one_iff a).mpr ha]
    norm_num
  have hx : padicNorm 2 159844837636 = 1/4 := by
    convert hc 39961209409 (by decide) using 2; norm_num
  have hy : padicNorm 2 2904860234359028 = 1/4 := by
    convert hc 726215058589757 (by decide) using 2; norm_num
  constructor
  · unfold X
    apply padicNorm.sub.trans
    apply max_le
    · apply padicNorm.sub.trans
      apply max_le
      · exact (show padicNorm 2 273903400289868888 ≤ 1 from padicNorm.of_nat 273903400289868888).trans
          (h1.trans (h2.trans h3.le))
      · simpa using (bound 842542139179356 t 1).trans (by simpa using h2.trans h3.le : T^1 ≤ T^3/4)
    · rw [padicNorm.mul, hx, npow2]
      exact le_of_eq (by ring)
  · unfold Y
    rw [show ∀ a b c : ℚ, a - b - c = -b + (a-c) by intros; ring, dominant]
    · rw [padicNorm.neg, padicNorm.mul, hy, npow2]; ring
    rw [padicNorm.neg, padicNorm.mul, hy, npow2, one_div, inv_mul_eq_div]
    apply lt_of_le_of_lt padicNorm.sub
    apply max_lt
    · apply lt_of_le_of_lt padicNorm.nonarchimedean
      apply max_lt
      · exact (bound 49899689105819382984 t 2).trans_lt h4
      · simpa using (bound 3542999930643019271040 t 1).trans_lt
          (by simpa using h2.trans_lt h4 : T^1 < T^4/4)
    · exact (show padicNorm 2 319078437813708635165796 ≤ 1 from
        padicNorm.of_nat 319078437813708635165796).trans_lt (h1.trans_lt (h2.trans_lt h4))

-- Scaling by powers of 1001/999 preserves the norm. The factor 2^16 in D
-- dominates the at most eleven factors of 2 in n.
private lemma parameter (n : ℕ) (hn : ¬ 2^12 ∣ n) (q : ℚ) (hq : padicNorm 2 q = 1) :
    16 < padicNorm 2 (n / D / q^12 + 32) := by
  have hn' : ¬ ((↑(2^12 : ℕ) : ℤ) ∣ (n : ℤ)) := by exact_mod_cast hn
  have low := lt_of_not_ge (mt (padicNorm.dvd_iff_norm_le (p := 2) (n := 12)
      (z := (n : ℤ))).mpr hn')
  norm_num at low
  have hd : padicNorm 2 D = 1/65536 := by
    let d : ℕ := 3^4 * 7^2 * 11^12 * 17^9 * 1069^12
    have hodd : padicNorm 2 d = 1 := (padicNorm.nat_eq_one_iff d).mpr (by decide)
    rw [show D = 2^16 * d by norm_num [D,d], padicNorm.mul, hodd, npow2, two]
    norm_num
  have hi : 16 < padicNorm 2 (n / D / q^12) := by
    rw [padicNorm.div, padicNorm.div, npow2, hq, hd]
    norm_num
    linarith
  rw [dominant ((show padicNorm 2 32 ≤ 1 from padicNorm.of_nat 32).trans_lt
    ((by norm_num : (1:ℚ) < 16).trans hi))]
  exact hi

theorem solve : OMA.R_mo_415268_R1.H1 := by
  intro n hn hf
  have hn' : 0 < n := by omega
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨q, hq, hq1, hl, hu⟩ := scale (n / D) (by positivity)
  let t : ℚ := n / D / q^12 + 32
  have ht : 16 < padicNorm 2 t := parameter n (hf 2 (by decide)) _ hq1
  obtain ⟨hx,hy,hz⟩ := positive t (by unfold t; linarith) (by unfold t; linarith)
  let x := q^3 * X t
  let y := q^4 * Y t
  let z := q^6 * Z t
  have he : (n : ℚ) = x^4 + y^3 + z^2 := by
    calc
      (n : ℚ) = q^12 * (D * (t - 32)) := by
        unfold t
        rw [add_sub_cancel_right]
        field_simp
      _ = _ := by rw [← identity]; unfold x y z; ring
  refine ⟨x, by unfold x; positivity, ?_, Or.inr (Or.inr ?_)⟩
  · have hy' : 0 < y := by unfold y; positivity
    linarith [sq_nonneg z,(by positivity : 0 < y^3)]
  · apply infiniteFiber (x := -y) (y := z)
    · linear_combination -he
    obtain ⟨hX,hY⟩ := coordinates t ht
    unfold x y
    rw [padicNorm.neg, padicNorm.mul, npow2, hq1, one_pow, one_mul, hY]
    apply lt_of_le_of_lt padicNorm.sub
    apply max_lt
    · apply lt_of_le_of_lt (padicNorm.of_nat n)
      have hp := pow_lt_pow_left₀ ht (by norm_num) (by decide : (4 : ℕ) ≠ 0)
      exact one_lt_pow₀ (by linarith) (by decide)
    · rw [npow2, padicNorm.mul, npow2, hq1, one_pow, one_mul]
      apply lt_of_le_of_lt (pow_le_pow_left₀ (padicNorm.nonneg _) hX 4)
      have hp : 0 < padicNorm 2 t := by linarith
      linarith only [show 0 < padicNorm 2 t ^ 12 by positivity]

end Sun432

theorem OMA.solution : OMA.R_mo_415268_R1.H1 := Sun432.solve

