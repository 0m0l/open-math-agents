import OMAStatements.S_mo_161284

namespace OMA.ZeroSum

open OMA.S_mo_161284 Filter Finset Real

private theorem core {T g : ℝ} (hT : 0 < T) (hg : 0 < g) (h : g ≤ T) :
    (39/100 : ℝ) / T ≤ kernel T g := by
  let x := g/T
  have hx : 0 ≤ x := (div_pos hg hT).le
  have h1 : x ≤ 1 := (div_le_one hT).mpr h
  have cube : x^3 ≤ x := by
    calc x^3 ≤ x^2 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1)]
         _ ≤ x := by nlinarith [mul_nonneg hx (sub_nonneg.mpr h1)]
  have s : 5/6*x ≤ sin x := by linarith [sin_ge_sub_cube hx]
  have t : 23/48*x ≤ sin (x/2) := by
    nlinarith [sin_ge_sub_cube (by positivity : 0 ≤ x/2)]
  have product := mul_le_mul s t (by positivity : 0 ≤ 23/48*x) (by linarith : 0 ≤ sin x)
  have low : 39/100 * x^2 ≤ sin x * sin (x/2) := by nlinarith [sq_nonneg x]
  change 39/100/T ≤ T*(sin x * sin (x/2))/g^2
  apply (le_div_iff₀ (sq_pos_of_pos hg)).mpr
  have scale := mul_le_mul_of_nonneg_left low hT.le
  dsimp [x] at scale
  convert scale using 1
  field_simp

private theorem inner {T g : ℝ} (hT : 0 < T) (hg : 0 < g) (h : g ≤ 3*T) :
    0 ≤ kernel T g := by
  have h' : g/T ≤ 3 := (div_le_iff₀ hT).mpr h
  have h0 : 0 ≤ g/T := (div_pos hg hT).le
  exact div_nonneg (mul_nonneg hT.le (mul_nonneg
    (sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_gt_three]))
    (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_gt_three])))) (sq_nonneg g)

private theorem invSum {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) :
    ∑ i ∈ Ico u v, (1:ℝ)/((i:ℝ)+1)^2 ≤ 1/(u:ℝ) := by
  suffices h : ∑ i ∈ Ico u v, (1:ℝ)/((i:ℝ)+1)^2 ≤ 1/(u:ℝ) - 1/(v:ℝ) by
    linarith [show 0 ≤ 1/(v:ℝ) by positivity]
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    rw [sum_Ico_succ_top huv]
    have hv : (0:ℝ) < v := by exact_mod_cast (lt_of_lt_of_le hu huv)
    have diff : (1:ℝ)/((v:ℝ)+1)^2 ≤ 1/(v:ℝ) - 1/((v:ℝ)+1) := by
      field_simp
      nlinarith
    push_cast
    linarith

private theorem term {T g K : ℝ} {i : ℕ} (hT : 0 < T) (hg : 0 < g) (_hK : 0 ≤ K)
    (hi : (i:ℝ)+1 ≤ K*g) :
    -(T*K^2 / ((i:ℝ)+1)^2) ≤ kernel T g := by
  have hb : -1 ≤ sin (g/T) * sin ((g/T)/2) := by
    have hab := mul_le_mul (abs_sin_le_one (g/T)) (abs_sin_le_one ((g/T)/2))
      (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    rw [← abs_mul,one_mul] at hab
    exact (abs_le.mp hab).1
  have hr : 1/g ≤ K/((i:ℝ)+1) := (div_le_div_iff₀ hg (by positivity)).mpr (by linarith)
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1/g) hr 2
  rw [div_pow,one_pow,div_pow] at hsq
  unfold kernel
  calc
    _ ≤ -(T*(1/g^2)) := by
      rw [mul_div_assoc]
      exact neg_le_neg (mul_le_mul_of_nonneg_left hsq hT.le)
    _ ≤ _ := by
      rw [← neg_mul, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hb hT.le]) (sq_nonneg g)

private theorem tailBound {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) {T K : ℝ}
    (hT : 0 < T) (hK : 0 ≤ K) (g : ℕ → ℝ) (hg : ∀ i, 0 < g i)
    (hi : ∀ i ∈ Ico u v, (i:ℝ)+1 ≤ K*g i) :
    -(T*K^2/(u:ℝ)) ≤ ∑ i ∈ Ico u v, kernel T (g i) := by
  have m := mul_le_mul_of_nonneg_left (invSum hu huv) (by positivity : 0 ≤ T*K^2)
  calc
    _ ≤ -(T*K^2 * (∑ i ∈ Ico u v, 1/((i:ℝ)+1)^2)) := by
      simpa [div_eq_mul_inv] using neg_le_neg m
    _ = ∑ i ∈ Ico u v, -(T*K^2/((i:ℝ)+1)^2) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply sum_congr rfl
      intro i _
      ring
    _ ≤ _ := sum_le_sum fun i h => term hT (hg i) hK (hi i h)

private theorem estimate {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (Z : Zeros χ)
    {c R T : ℝ} (hc : 0 < c) (hR : R ≤ T) (hT : 300 ≤ T)
    (hlog : 100 * log 300 ≤ log T)
    (law : ∀ x ≥ R, 99/100*c*x*log x ≤ (Z.count x : ℝ) ∧
      (Z.count x : ℝ) ≤ 101/100*c*x*log x) :
    c/25*log T ≤ 4 * ∑ i ∈ range (Z.count (T^2)), kernel T (Z.root i).im := by
  let D := c*log T
  have tpos : 0 < T := by linarith
  have lpos : 0 < log T := log_pos (by linarith)
  have dpos : 0 < D := mul_pos hc lpos
  let S := Z.count T
  let U := Z.count (3*T)
  let V := Z.count (300*T)
  let W := Z.count (T^2)
  let f := fun i => kernel T (Z.root i).im
  have mono : Monotone Z.count := by
    intro x y h
    by_contra! hn
    exact (lt_irrefl (Z.count y)) ((Z.initial _ _).mpr (((Z.initial _ _).mp hn).trans h))
  have su : S ≤ U := mono (by linarith : T ≤ 3*T)
  have uv : U ≤ V := mono (by linarith : 3*T ≤ 300*T)
  have vw : V ≤ W := mono (by nlinarith [mul_nonneg tpos.le (sub_nonneg.mpr hT)] : 300*T ≤ T^2)
  have lo (k : ℝ) (hk : 1 ≤ k) : 99/100*k*T*D ≤ (Z.count (k*T) : ℝ) := by
    have hkt : T ≤ k*T := le_mul_of_one_le_left tpos.le hk
    have l := Real.log_le_log tpos hkt
    have hh := (law _ (hR.trans hkt)).1
    have hn : 0 ≤ 99/100*c*(k*T) := by positivity
    dsimp [D]
    linarith [mul_le_mul_of_nonneg_left l hn]
  have hs : 99/100*T*D ≤ (S:ℝ) := by simpa [S] using lo 1 (by norm_num)
  have hu : 99/100*3*T*D ≤ (U:ℝ) := lo 3 (by norm_num)
  have hv : 99/100*300*T*D ≤ (V:ℝ) := lo 300 (by norm_num)
  have upos : 0 < U := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 99/100*3*T*D) hu)
  have vpos : 0 < V := by omega
  have mass : 39/100*(99/100)*D ≤ ∑ i ∈ range S, f i := by
    calc
      _ ≤ (S:ℝ)*(39/100/T) := by
        rw [← mul_div_assoc (S:ℝ) (39/100) T]
        apply (le_div_iff₀ tpos).mpr
        linarith [mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 39/100)]
      _ = ∑ _i ∈ range S, (39/100:ℝ)/T := by simp
      _ ≤ _ := sum_le_sum fun i hi => core tpos (Z.positive i) ((Z.initial _ _).mp (mem_range.mp hi))
  have middle : 0 ≤ ∑ i ∈ Ico S U, f i := sum_nonneg fun i hi =>
    inner tpos (Z.positive i) ((Z.initial _ _).mp (mem_Ico.mp hi).2)
  have ord (i : ℕ) (hi : U ≤ i) :
      (i:ℝ)+1 ≤ 101/100*c*(Z.root i).im*log (Z.root i).im := by
    have ge : 3*T < (Z.root i).im := lt_of_not_ge fun h =>
      (Nat.not_lt_of_ge hi) ((Z.initial _ _).mpr h)
    have hh := (law _ (by linarith)).2
    have hn : i+1 ≤ Z.count (Z.root i).im := (Z.initial _ _).mpr le_rfl
    exact (by exact_mod_cast hn : (i:ℝ)+1 ≤ (Z.count (Z.root i).im : ℝ)).trans hh
  have a := tailBound upos uv tpos (by positivity : 0 ≤ 103/100*D)
    (fun i => (Z.root i).im) Z.positive (by
      intro i hi
      have h := mem_Ico.mp hi
      have lg := log_le_log (Z.positive i) ((Z.initial _ _).mp h.2)
      rw [log_mul (by norm_num : (300:ℝ) ≠ 0) tpos.ne'] at lg
      have b : 101/100*log (Z.root i).im ≤ 103/100*log T := by linarith
      have g := mul_le_mul_of_nonneg_left b (mul_nonneg hc.le (Z.positive i).le)
      dsimp [D]
      linarith [ord i h.1])
  have b := tailBound vpos vw tpos (by positivity : 0 ≤ 202/100*D)
    (fun i => (Z.root i).im) Z.positive (by
      intro i hi
      have h := mem_Ico.mp hi
      have lg := log_le_log (Z.positive i) ((Z.initial _ _).mp h.2)
      rw [log_pow] at lg
      have hz := Z.positive i
      have g := mul_le_mul_of_nonneg_left lg (by positivity : 0 ≤ 101/100*c*(Z.root i).im)
      dsimp [D]
      linarith [ord i (uv.trans h.1)])
  have a' : T*(103/100*D)^2/(U:ℝ) ≤ 36/100*D := by
    apply (div_le_iff₀ (by exact_mod_cast upos : (0:ℝ) < U)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 36/100*D),
      mul_nonneg tpos.le (sq_nonneg D)]
  have b' : T*(202/100*D)^2/(V:ℝ) ≤ 15/1000*D := by
    apply (div_le_iff₀ (by exact_mod_cast vpos : (0:ℝ) < V)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 15/1000*D),
      mul_nonneg tpos.le (sq_nonneg D)]
  change c/25*log T ≤ 4* ∑ i ∈ range W, f i
  rw [← sum_range_add_sum_Ico f vw, ← sum_range_add_sum_Ico f uv, ← sum_range_add_sum_Ico f su]
  change -(T*(103/100*D)^2/(U:ℝ)) ≤ ∑ i ∈ Ico U V, f i at a
  change -(T*(202/100*D)^2/(V:ℝ)) ≤ ∑ i ∈ Ico V W, f i at b
  have idD : c/25*log T = D/25 := by dsimp [D]; ring
  rw [idD]
  linarith

end OMA.ZeroSum

open OMA.ZeroSum OMA.S_mo_161284 Filter Real in
theorem OMA.solution : type_of% @OMA.S_mo_161284.main := by
  intro q _ χ _ Z c hc hlim
  have lower := (tendsto_order.mp hlim).1 (99/100*c) (by linarith)
  have upper := (tendsto_order.mp hlim).2 (101/100*c) (by linarith)
  have ev : ∀ᶠ x : ℝ in atTop, 99/100*c*x*log x ≤ (Z.count x:ℝ) ∧
      (Z.count x:ℝ) ≤ 101/100*c*x*log x := by
    filter_upwards [lower,upper,eventually_gt_atTop (1:ℝ)] with x hl hu hx
    have hp : 0 < x*log x := mul_pos (by linarith) (log_pos hx)
    exact ⟨by linarith [(lt_div_iff₀ hp).mp hl],by linarith [(div_lt_iff₀ hp).mp hu]⟩
  obtain ⟨R,hR⟩ := eventually_atTop.mp ev
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop (300:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (100*log 300))] with T hr ht hl
  exact estimate Z hc hr ht hl hR

