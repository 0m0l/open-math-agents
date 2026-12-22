import FormalConjectures.ErdosProblems.«264»

section
open Filter Asymptotics Set
open scoped Topology Asymptotics

private noncomputable def wd (F : ℕ → ℕ) (n : ℕ) : ℕ := min (F (n - 1)) ⌊(F n : ℝ) / F (n - 1)⌋₊

private noncomputable def tl (d : ℕ → ℤ) (m : ℕ) : ℝ := ∑' k : ℕ, (1 : ℝ) / (d (m + k) : ℝ)

private def Bd (F w : ℕ → ℕ) (C m : ℕ) (d : ℕ → ℤ) : Prop :=
  ∀ n, m ≤ n → (F n : ℤ) - C ≤ d n ∧ d n ≤ (F n : ℤ) + w n + C

private def Gr (F w : ℕ → ℕ) (C m : ℕ) : Prop :=
  ∀ n, m ≤ n → 1 ≤ F n ∧ (256 : ℝ) * F n ≤ F (n + 1) ∧ C ≤ w n ∧ (w n : ℝ) ≤ (F n : ℝ) / 4 ∧ (w (n + 1) : ℝ) ≤ (F (n + 1) : ℝ) / F n

private lemma sh_rat {F : ℕ → ℕ} (hF : Tendsto (fun n => (F (n + 1) : ℝ) / F n) atTop atTop) :
    Tendsto (fun n => (F n : ℝ) / F (n - 1)) atTop atTop :=
  (hF.comp (tendsto_sub_atTop_nat 1)).congr' <| by
    filter_upwards [eventually_ge_atTop 1] with n hn
    change (F (n - 1 + 1) : ℝ) / F (n - 1) = _; rw [Nat.sub_add_cancel hn]

private lemma t_nat {F : ℕ → ℕ} (hF : Tendsto (fun n => (F (n + 1) : ℝ) / F n) atTop atTop) : Tendsto F atTop atTop :=
  tendsto_natCast_atTop_iff.1 <| tendsto_atTop_mono (fun n => by
    by_cases hy : F (n - 1) = 0; · simp [hy]
    have h1 : (1 : ℝ) ≤ F (n - 1) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hy
    exact (div_le_iff₀ (zero_lt_one.trans_le h1)).2 (le_mul_of_one_le_right (by positivity) h1)) (sh_rat hF)

private lemma bd_bds {F w : ℕ → ℕ} {C m : ℕ} {d : ℕ → ℤ} (hG : Gr F w C m) (hd : Bd F w C m d) {n : ℕ} (hn : m ≤ n) :
    (F n : ℝ) / 2 ≤ d n ∧ (d n : ℝ) ≤ 2 * F n := by
  have h := hd n hn; have hlo : (F n : ℝ) - C ≤ d n := by exact_mod_cast h.1
  have hhi : (d n : ℝ) ≤ F n + w n + C := by exact_mod_cast h.2
  obtain ⟨h1, _, hC, hw, _⟩ := hG n hn; have : (C : ℝ) ≤ w n := by exact_mod_cast hC
  have : (0 : ℝ) < F n := by exact_mod_cast h1
  exact ⟨by linarith, by linarith⟩

private lemma geo {F w : ℕ → ℕ} {C m : ℕ} (hG : Gr F w C m) {n : ℕ} (hn : m ≤ n) (k : ℕ) :
    (F n : ℝ) * 2 ^ k ≤ F (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, Nat.add_succ]
    have := (hG (n + k) (by omega)).2.1; have : (0 : ℝ) ≤ F (n + k) := Nat.cast_nonneg _
    linarith

private lemma sum_fr {F w : ℕ → ℕ} {C m : ℕ} {d : ℕ → ℤ} (hG : Gr F w C m) (hd : Bd F w C m d) {n : ℕ} (hn : m ≤ n) :
    Summable fun k : ℕ => (1 : ℝ) / (d (n + k) : ℝ) := by
  have hF : (0 : ℝ) < F n := by exact_mod_cast (hG n hn).1
  refine Summable.of_nonneg_of_le (f := fun k : ℕ => (2 / (F n : ℝ)) * (1 / 2) ^ k) (fun k => ?_) (fun k => ?_) (summable_geometric_two.mul_left _)
  · have : (0 : ℝ) < F (n + k) := by exact_mod_cast (hG (n + k) (by omega)).1
    have := (bd_bds hG hd (by omega : m ≤ n + k)).1; exact one_div_nonneg.2 (by linarith)
  · have hL := (bd_bds hG hd (by omega : m ≤ n + k)).1; have hG' := geo hG hn k
    calc (1 : ℝ) / (d (n + k) : ℝ) ≤ 1 / (((F n : ℝ) * 2 ^ k) / 2) := one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = _ := by rw [div_div_eq_mul_div, one_mul, div_pow, one_pow, mul_div_assoc', mul_one, div_div]

private lemma rsub {a b : ℤ} (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) :
    |(1 : ℝ) / a - 1 / b| = |(b : ℝ) - a| / ((a : ℝ) * b) := by
  rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one, abs_div, abs_of_pos (mul_pos ha hb)]

private lemma nxt_gap {F w : ℕ → ℕ} {C m : ℕ} {d e : ℕ → ℤ} (hG : Gr F w C m) (hd : Bd F w C m d) (he : Bd F w C m e)
    {n : ℕ} (hn : m ≤ n) : |(1 : ℝ) / d (n + 1) - 1 / e (n + 1)| ≤ (12 / 256 : ℝ) / (F n : ℝ) ^ 2 := by
  have hn' : m ≤ n + 1 := by omega
  have hp : (0 : ℝ) < F n := by exact_mod_cast (hG n hn).1
  have hp' : (0 : ℝ) < F (n + 1) := by exact_mod_cast (hG (n + 1) hn').1
  have hdL := (bd_bds hG hd hn').1; have heL := (bd_bds hG he hn').1
  have hdP : (0 : ℝ) < d (n + 1) := by linarith
  have heP : (0 : ℝ) < e (n + 1) := by linarith
  have hC : (C : ℝ) ≤ w (n + 1) := by exact_mod_cast (hG (n + 1) hn').2.2.1
  have hd1 := hd (n + 1) hn'; have he1 := he (n + 1) hn'
  have hdlo : (F (n + 1) : ℝ) - C ≤ d (n + 1) := by exact_mod_cast hd1.1
  have hdhi : (d (n + 1) : ℝ) ≤ F (n + 1) + w (n + 1) + C := by exact_mod_cast hd1.2
  have helo : (F (n + 1) : ℝ) - C ≤ e (n + 1) := by exact_mod_cast he1.1
  have hehi : (e (n + 1) : ℝ) ≤ F (n + 1) + w (n + 1) + C := by exact_mod_cast he1.2
  have hA : |(e (n + 1) : ℝ) - d (n + 1)| ≤ 3 * w (n + 1) := abs_le.2 ⟨by linarith, by linarith⟩
  have hP1 : (F (n + 1) : ℝ) ^ 2 / 4 ≤ (d (n + 1) : ℝ) * e (n + 1) := by
    nlinarith only [mul_le_mul hdL heL (by positivity : 0 ≤ (F (n + 1) : ℝ) / 2) hdP.le]
  have hP2 : (256 : ℝ) * (F n : ℝ) ^ 2 ≤ (F n : ℝ) * F (n + 1) := by
    nlinarith only [mul_le_mul_of_nonneg_left (hG n hn).2.1 hp.le]
  rw [rsub hdP heP]
  calc _ ≤ (3 * (w (n + 1) : ℝ)) / ((d (n + 1) : ℝ) * e (n + 1)) := div_le_div_of_nonneg_right hA (mul_pos hdP heP).le
    _ ≤ (3 * (w (n + 1) : ℝ)) / ((F (n + 1) : ℝ) ^ 2 / 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) hP1
    _ = 12 * (w (n + 1) : ℝ) / (F (n + 1) : ℝ) ^ 2 := by rw [div_div_eq_mul_div]; ring
    _ ≤ 12 * ((F (n + 1) : ℝ) / F n) / (F (n + 1) : ℝ) ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hG n hn).2.2.2.2 (by norm_num)) (by positivity)
    _ = 12 / ((F n : ℝ) * F (n + 1)) := by field_simp [hp.ne', hp'.ne']
    _ ≤ 12 / (256 * (F n : ℝ) ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hP2
    _ = _ := by rw [div_div]

private lemma tl_succ {F w : ℕ → ℕ} {C m : ℕ} {d : ℕ → ℤ} (hG : Gr F w C m) (hd : Bd F w C m d) {n : ℕ} (hn : m ≤ n) :
    tl d n = 1 / (d n : ℝ) + tl d (n + 1) := by
  unfold tl; simpa only [Nat.add_zero, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using (sum_fr hG hd hn).tsum_eq_zero_add

private lemma hd_eq {F w : ℕ → ℕ} {C m : ℕ} {d e : ℕ → ℤ} (hG : Gr F w C m) (hd : Bd F w C m d) (he : Bd F w C m e)
    {n : ℕ} (hn : m ≤ n) (hEq : tl d n = tl e n) : d n = e n := by
  by_contra hne
  have hF : (0 : ℝ) < F n := by exact_mod_cast (hG n hn).1
  obtain ⟨hdL, hdH⟩ := bd_bds hG hd hn; obtain ⟨heL, heH⟩ := bd_bds hG he hn
  have hdP : (0 : ℝ) < d n := by linarith
  have heP : (0 : ℝ) < e n := by linarith
  have hAbs : (1 : ℝ) ≤ |(e n : ℝ) - d n| := by exact_mod_cast (show (1 : ℤ) ≤ |e n - d n| by rw [le_abs]; omega)
  have hPr : (d n : ℝ) * e n ≤ 4 * (F n : ℝ) ^ 2 := by
    nlinarith only [mul_le_mul hdH heH heP.le (by positivity : 0 ≤ 2 * (F n : ℝ))]
  have hHd : (1 / 4 : ℝ) / (F n : ℝ) ^ 2 ≤ |(1 : ℝ) / d n - 1 / e n| := by
    rw [rsub hdP heP, div_div]
    exact (one_div_le_one_div_of_le (mul_pos hdP heP) hPr).trans (div_le_div_of_nonneg_right hAbs (mul_pos hdP heP).le)
  let r (k : ℕ) := (1 : ℝ) / d ((n + 1) + k) - 1 / e ((n + 1) + k)
  let A : ℝ := (12 / 256 : ℝ) / (F n : ℝ) ^ 2
  have hdS := sum_fr hG hd (by omega : m ≤ n + 1); have heS := sum_fr hG he (by omega : m ≤ n + 1)
  have hTl : |tl d (n + 1) - tl e (n + 1)| ≤ (24 / 256 : ℝ) / (F n : ℝ) ^ 2 := by
    rw [show tl d (n + 1) - tl e (n + 1) = ∑' k, r k from (hdS.tsum_sub heS).symm]
    calc |∑' k, r k| ≤ ∑' k, |r k| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (hdS.sub heS).norm
      _ ≤ ∑' k : ℕ, A * (1 / 2) ^ k := (hdS.sub heS).abs.tsum_le_tsum (fun k => by
        have hGeo := geo hG hn k
        have hB : (F n : ℝ) ≤ F (n + k) :=
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)) hF.le : (F n : ℝ) ≤ (F n : ℝ) * 2 ^ k).trans hGeo
        have hSq : (F n : ℝ) ^ 2 * 2 ^ k ≤ (F (n + k) : ℝ) ^ 2 := by
          simpa only [pow_two, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul hGeo hB hF.le (Nat.cast_nonneg _)
        dsimp only [r]; rw [show (n + 1) + k = (n + k) + 1 by omega]
        calc _ ≤ (12 / 256 : ℝ) / (F (n + k) : ℝ) ^ 2 := nxt_gap hG hd he (by omega)
          _ ≤ (12 / 256 : ℝ) / ((F n : ℝ) ^ 2 * 2 ^ k) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hSq
          _ = A * (1 / 2) ^ k := by dsimp [A]; field_simp; rw [← mul_pow]; norm_num) (summable_geometric_two.mul_left _)
      _ = _ := by rw [tsum_mul_left, tsum_geometric_two]; dsimp [A]; ring
  rw [tl_succ hG hd hn, tl_succ hG he hn] at hEq
  rw [show (1 : ℝ) / d n - 1 / e n = -(tl d (n + 1) - tl e (n + 1)) by linarith, abs_neg] at hHd
  exact not_lt_of_ge (hHd.trans hTl) (div_lt_div_of_pos_right (by norm_num) (by positivity))

private theorem uniq {F w : ℕ → ℕ} {C m : ℕ} {d e : ℕ → ℤ} (hG : Gr F w C m) (hd : Bd F w C m d) (he : Bd F w C m e)
    (hEq : tl d m = tl e m) : ∀ n, m ≤ n → d n = e n := by
  have hAll (k : ℕ) : tl d (m + k) = tl e (m + k) := by
    induction k with
    | zero => simpa using hEq
    | succ k ih =>
      have hm : m ≤ m + k := by omega
      have heq := hd_eq hG hd he hm ih
      rw [tl_succ hG hd hm, tl_succ hG he hm, heq] at ih; rw [Nat.add_succ]; exact add_left_cancel ih
  intro n hn; have h := hAll (n - m); rw [show m + (n - m) = n by omega] at h; exact hd_eq hG hd he hn h

theorem OMA.solution : type_of% @Erdos264.erdos_264.variants.ko_tao_pos := by
  intro F hF; classical
  let w := wd F
  have hPrev : Tendsto (fun n => F (n - 1)) atTop atTop := (t_nat hF).comp (tendsto_sub_atTop_nat 1)
  have hwt : Tendsto w atTop atTop := tendsto_atTop.2 fun k => by
    filter_upwards [tendsto_atTop.1 hPrev k, tendsto_atTop.1 ((tendsto_nat_floor_atTop (α := ℝ)).comp (sh_rat hF)) k] with n h1 h2
    exact le_min h1 h2
  have hcond (C : ℕ) : ∀ᶠ n in atTop, 1 ≤ F n ∧ (256 : ℝ) * F n ≤ F (n + 1) ∧ 2 * C < w n ∧
      (w n : ℝ) ≤ (F n : ℝ) / 4 ∧ (w (n + 1) : ℝ) ≤ (F (n + 1) : ℝ) / F n := by
    filter_upwards [tendsto_atTop.1 (t_nat hF) 1, tendsto_atTop.1 hF 256, tendsto_atTop.1 hwt (2 * C + 1),
      tendsto_atTop.1 (sh_rat hF) 4, tendsto_atTop.1 hPrev 1] with n hn h256 hw h4 hp
    have hFn : 0 < (F n : ℝ) := by exact_mod_cast hn
    have hFp : 0 < (F (n - 1) : ℝ) := by exact_mod_cast hp
    have h4' : 4 * (F (n - 1) : ℝ) ≤ F n := (le_div_iff₀ hFp).1 h4
    refine ⟨hn, (le_div_iff₀ hFn).1 h256, by omega, ?_, ?_⟩
    · have : (w n : ℝ) ≤ F (n - 1) := by exact_mod_cast min_le_left (F (n - 1)) _
      linarith
    · change (wd F (n + 1) : ℝ) ≤ _; unfold wd; rw [Nat.add_sub_cancel]
      exact (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  choose M hM using fun C : ℕ => eventually_atTop.1 (hcond C)
  have hG (C : ℕ) : Gr F w C (M C) := fun n hn => let ⟨h1, h2, h3, h4, h5⟩ := hM C n hn; ⟨h1, h2, by omega, h4, h5⟩
  let Good (C : ℕ) (q : ℚ) (d : ℕ → ℤ) : Prop := Bd F w C (M C) d ∧ tl d (M C) = q
  let slot (p : ℕ × ℚ) : ℕ := Nat.pair (M p.1) (Encodable.encode p)
  have hsl : Function.Injective slot := fun _ _ h => Encodable.encode_injective (Nat.pair_eq_pair.1 h).2
  have hMp (p : ℕ × ℚ) : M p.1 ≤ slot p := Nat.left_le_pair ..
  have hCh (p : ℕ × ℚ) : ∃ z : ℕ, (z = F (slot p) ∨ z = F (slot p) + w (slot p)) ∧
      ∀ d, Good p.1 p.2 d → ¬ |d (slot p) - (z : ℤ)| ≤ p.1 := by
    by_cases h : ∃ d, Good p.1 p.2 d
    · obtain ⟨d, hd⟩ := h
      have hw : 2 * p.1 < w (slot p) := (hM p.1 _ (hMp p)).2.2.1
      by_cases h1 : |d (slot p) - (F (slot p) : ℤ)| ≤ p.1
      · exact ⟨_, Or.inr rfl, fun e he h2 => by
          rw [uniq (hG p.1) he.1 hd.1 (he.2.trans hd.2.symm) _ (hMp p)] at h2
          have := (abs_le.1 h1).2; have := (abs_le.1 h2).1; omega⟩
      · exact ⟨_, Or.inl rfl, fun e he => by rwa [uniq (hG p.1) he.1 hd.1 (he.2.trans hd.2.symm) _ (hMp p)]⟩
    · exact ⟨F (slot p), Or.inl rfl, fun d hd => (h ⟨d, hd⟩).elim⟩
  choose z hz hg using hCh
  let a := Function.extend slot z F
  have ha : ∀ n, a n = F n ∨ a n = F n + w n := fun n =>
    if h : ∃ p, slot p = n then let ⟨p, e⟩ := h; e ▸ by simpa only [a, hsl.extend_apply] using hz p
    else Or.inl (Function.extend_apply' z F n h)
  refine ⟨a, fun b hA hB _ _ => ?_, ?_⟩
  · obtain ⟨u, hu⟩ := hA; obtain ⟨l, hl⟩ := hB
    let C := l.natAbs + u.natAbs
    have hb (n : ℕ) : |b n| ≤ (C : ℤ) := by
      have := hl ⟨n, rfl⟩; have := hu ⟨n, rfl⟩; apply abs_le.2; dsimp [C]; push_cast
      constructor <;> linarith [neg_abs_le l, le_abs_self u, abs_nonneg l, abs_nonneg u]
    let d (n : ℕ) : ℤ := (a n : ℤ) + b n
    have hd : Bd F w C (M C) d := fun n _ => by
      obtain ⟨h1, h2⟩ := abs_le.1 (hb n); rcases ha n with e | e <;> dsimp [d] <;> rw [e] <;> push_cast <;> omega
    have hsum : Summable fun n => (1 : ℝ) / (d n : ℝ) :=
      (summable_nat_add_iff (M C)).1 (by simpa only [Nat.add_comm (M C)] using sum_fr (hG C) hd le_rfl)
    simp only [← Int.cast_add]; change Irrational (∑' n, (1 : ℝ) / (d n : ℝ)); by_contra hrat
    obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hrat
    let q' := q - ∑ k ∈ Finset.range (M C), (1 : ℚ) / (d k : ℚ)
    have hq' : tl d (M C) = q' := by
      unfold tl; dsimp [q']; push_cast; rw [← hq, ← hsum.sum_add_tsum_nat_add (M C)]; simp [Nat.add_comm (M C)]
    exact hg (C, q') d ⟨hd, hq'⟩ (by simpa [d, a, hsl.extend_apply] using hb (slot (C, q')))
  · apply isEquivalent_of_tendsto_one; change Tendsto (fun n => (a n : ℝ) / F n) atTop (𝓝 1)
    have hwd : Tendsto (fun n => (w n : ℝ) / F n) atTop (𝓝 0) :=
      squeeze_zero (fun _ => by positivity) (fun n => div_le_div_of_nonneg_right (show (w n : ℝ) ≤ F (n - 1) by exact_mod_cast min_le_left (F (n - 1)) _) (by positivity))
        (by simpa only [Function.comp_def, inv_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (sh_rat hF))
    have h1 : Tendsto (fun n => 1 + (w n : ℝ) / F n) atTop (𝓝 1) := by simpa only [add_zero, Pi.add_def] using tendsto_const_nhds.add hwd
    have hB : ∀ᶠ n in atTop, 1 ≤ (a n : ℝ) / F n ∧ (a n : ℝ) / F n ≤ 1 + (w n : ℝ) / F n := by
      filter_upwards [tendsto_atTop.1 (t_nat hF) 1] with n hn
      have hn0 : (F n : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hn).ne'
      rcases ha n with e | e <;> simp [e, Nat.cast_add, add_div, hn0, le_add_of_nonneg_right (show (0 : ℝ) ≤ (w n : ℝ) / F n by positivity)]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (hB.mono fun _ h => h.1) (hB.mono fun _ h => h.2)

end
