import OMAReductions.R_mo_49937_R1

-- Credit: @qtyan0721. AI assistance: OpenAI Codex (GPT-6).
-- Source of the estimate used as an input: Grenié and Molteni,
-- An explicit Chebotarev density theorem under GRH, Thm 1.1 (1.5).
-- Only the interval deduction is being submitted here.
namespace OMA.R_mo_49937_R1_H2_R1
open Real Finset
open scoped NumberField Classical

/-- Analytic input for one conjugacy class. The constant c may be taken to be
    the group order divided by the class size. Only unramified powers count.
    This hypothesis contains no interval assertion or count of primes. -/
def H1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], IsGalois ℚ L →
    Module.finrank ℚ L ≤ 24 → ∀ σ : L ≃ₐ[ℚ] L,
    ∃ Q : ℕ → ℕ → Prop, (∀ p j : ℕ, Q p j ↔
      p.Prime ∧ ¬ p ∣ (NumberField.discr L).natAbs ∧
        ∃ (P : Ideal (𝓞 L)) (τ : L ≃ₐ[ℚ] L), P.IsPrime ∧ (p : 𝓞 L) ∈ P ∧
          ∀ z : 𝓞 L, (τ * σ * τ⁻¹) • z - z ^ (p ^ j) ∈ P
    ) ∧
    let D : ℝ := (NumberField.discr L).natAbs
    let n : ℝ := Module.finrank ℚ L
    ∃ c : ℝ, 1 ≤ c ∧ c ≤ n ∧ ∀ z : ℝ, 1 ≤ z →
      |c * (∑ p ∈ Icc 2 ⌊z⌋₊,
        (((Icc 1 ⌊log z / log p⌋₊).filter (Q p)).card : ℝ) * log p) - z| ≤
        √z * ((log z / (2 * π) + 2) * log D + (log z ^ 2 / (8 * π) + 2) * n)

/-- Algebraic transport of a residue power from a conjugate to a
    prescribed representative, valid without any distribution hypothesis. -/
def H2 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (σ τ : L ≃ₐ[ℚ] L)
    (p m : ℕ) (P : Ideal (𝓞 L)), P.IsPrime → (p : 𝓞 L) ∈ P →
    (∀ z : 𝓞 L, (τ * σ * τ⁻¹) • z - z ^ m ∈ P) →
    ∃ P' : Ideal (𝓞 L), P'.IsPrime ∧ (p : 𝓞 L) ∈ P' ∧
      ∀ z : 𝓞 L, ∃ w ∈ P', (w : L) = σ (z : L) - (z : L) ^ m

theorem log_window {x : ℝ} (hx : 10 ^ 9 ≤ x) :
    20.7 ≤ log x ∧ 31600 ≤ √x ∧ log x ^ 2 ≤ 0.0136 * √x := by
  have h0 : 0 < x := by linarith
  have hlow : 20.7 ≤ log ((10 : ℝ) ^ 9) := by
    rw [Real.log_pow, Real.log_ten_eq]
    norm_num
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hhigh : log ((10 : ℝ) ^ 9) ≤ 20.73 := by
    rw [Real.log_pow, Real.log_ten_eq]
    norm_num
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hl := hlow.trans (Real.log_le_log (by norm_num) hx)
  have hs : 31600 ≤ √((10 : ℝ)^9) := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hl, hs.trans (Real.sqrt_le_sqrt hx), ?_⟩
  let u := √(√(x / 10^9))
  have hu : 1 ≤ u := by
    have h : (1 : ℝ) ≤ x / 10^9 := (le_div_iff₀ (by norm_num)).mpr (by simpa)
    simpa [u] using Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)
  have ht : log x ≤ 20.73 * u := by
    have hz := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
    have heq : log u = ((log x - log (10 ^ 9)) / 2) / 2 := by
      unfold u
      rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity),
        Real.log_div h0.ne' (by norm_num)]
    rw [heq] at hz
    linarith
  have he : u ^ 2 * √((10:ℝ)^9) = √x := by
    unfold u
    rw [Real.sq_sqrt (by positivity), Real.sqrt_div h0.le, div_mul_cancel₀ _ (by positivity)]
  calc
    log x ^ 2 ≤ (20.73 * u) ^ 2 := pow_le_pow_left₀ (by linarith) ht 2
    _ ≤ 0.0136 * (u ^ 2 * √((10:ℝ)^9)) := by
        rw [mul_pow, mul_comm (u ^ 2), ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg u)
        exact le_trans (show (20.73 : ℝ)^2 ≤ 0.0136 * 31600 by norm_num)
          (mul_le_mul_of_nonneg_left hs (by norm_num))
    _ = _ := by rw [he]

theorem gm_point {x z D n : ℝ} (hx : 10 ^ 9 ≤ x) (hz : 1 ≤ z) (hzx : z ≤ x)
    (hd : 1 ≤ D) (hD : D ≤ x ^ 96) (hn : 0 ≤ n) (hn' : n ≤ 24) :
    (√z * ((log z / (2 * π) + 2) * log D + (log z ^ 2 / (8 * π) + 2) * n)) ≤ √z * (25.644 * log x ^ 2) := by
  have h0 : 0 < x := by linarith
  have ht := (log_window hx).1
  have htz := Real.log_le_log (by linarith : 0 < z) hzx
  have ht0 := Real.log_nonneg hz
  have hp := Real.pi_gt_d2
  have ha : log z / (2 * π) + 2 ≤ 0.256 * log x := by
    rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith only [htz, ht, mul_le_mul_of_nonneg_left hp.le
      (show 0 ≤ 0.256 * log x - 2 by linarith)]
  have hb : log z ^ 2 / (8 * π) + 2 ≤ 0.0445 * log x ^ 2 := by
    have hsq := pow_le_pow_left₀ (by norm_num) ht 2
    have hsq' := pow_le_pow_left₀ ht0 htz 2
    rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith only [hsq, hsq', mul_le_mul_of_nonneg_left hp.le
      (show 0 ≤ 0.0445 * log x ^ 2 - 2 by linarith)]
  have hd' : log D ≤ 96 * log x := by
    have h := Real.log_le_log (show 0 < D by linarith) hD
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h1 := mul_le_mul ha hd' (Real.log_nonneg hd) (by linarith)
  have h2 := mul_le_mul hb hn' hn (by positivity)
  linarith only [h1,h2]

theorem gm_interval {x D n a b : ℝ} (hx : 10 ^ 9 ≤ x)
    (hd : 1 ≤ D) (hD : D ≤ x ^ 96) (hn : 0 ≤ n) (hn' : n ≤ 24)
    (ha : |a - x| ≤ (√x * ((log x / (2 * π) + 2) * log D + (log x ^ 2 / (8 * π) + 2) * n))) (hb : |b - x/3| ≤ (√(x/3) * ((log (x/3) / (2 * π) + 2) * log D + (log (x/3) ^ 2 / (8 * π) + 2) * n))) :
    x/10 + 24 * (√x + 1) * log x < a - b := by
  have h0 : 0 < x := by linarith
  obtain ⟨ht, hs, ht2⟩ := log_window hx
  have hsq := Real.sq_sqrt h0.le
  have hsl : √(x/3) ≤ 0.578 * √x := by
    have hs' := Real.sq_sqrt (show 0 ≤ x/3 by linarith)
    nlinarith only [hsq, hs', h0, hs, Real.sqrt_nonneg (x/3)]
  have hA := (abs_le.mp (ha.trans (gm_point hx (by linarith) le_rfl hd hD hn hn'))).1
  have hB := (abs_le.mp (hb.trans (gm_point hx (by linarith) (by linarith) hd hD hn hn'))).2
  have hB' := mul_le_mul_of_nonneg_right hsl (sq_nonneg (log x))
  have hmul := mul_le_mul_of_nonneg_left ht2 (Real.sqrt_nonneg x)
  have hc : 24 * (√x + 1) ≤ 1.17 * √x * log x := by
    linarith only [hs, mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg x)]
  linarith only [hA,hB,hB',hmul,hsq,h0,
    mul_le_mul_of_nonneg_right hc (show 0 ≤ log x by linarith)]

/-- Even at the left end x = 10^9, the uniform lower bound exceeds 200000. -/
theorem many_threshold {x : ℝ} (hx : 10 ^ 9 ≤ x) : 200000 < x / (240 * log x) := by
  obtain ⟨ht,hs,ht2⟩ := log_window hx
  rw [lt_div_iff₀ (show 0 < 240 * log x by linarith)]
  have h1 := mul_le_mul_of_nonneg_right ht (show 0 ≤ log x by linarith)
  have h2 := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg x)
  have he := Real.sq_sqrt (show 0 ≤ x by linarith)
  linarith only [h1,h2,he,hs,ht2]


-- j belongs to the logarithmic cutoff precisely when p^j ≤ z.
-- We remove all powers above the square-root cutoff, and count one
-- possible prime at x separately. The lower endpoint is already removed.
set_option maxHeartbeats 1400000 in
theorem remove_powers (Q : ℕ → ℕ → Prop) {x : ℝ} (hx : 3 ≤ x) :
    let exps (Q : ℕ → ℕ → Prop) (p : ℕ) (z : ℝ) : Finset ℕ :=
      (Icc 1 ⌊log z / log p⌋₊).filter (Q p)
    let weight (Q : ℕ → ℕ → Prop) (p : ℕ) (z : ℝ) : ℝ :=
      ((exps Q p z).card : ℝ) * log p
    let psi (Q : ℕ → ℕ → Prop) (z : ℝ) : ℝ :=
      ∑ p ∈ Icc 2 ⌊z⌋₊, weight Q p z
    let selected (Q : ℕ → ℕ → Prop) (x : ℝ) : Finset ℕ :=
      (Icc 2 ⌊x⌋₊).filter (fun p => x / 3 < (p:ℝ) ∧ (p:ℝ) < x ∧ Q p 1)
    psi Q x - psi Q (x/3) ≤ (√x + 1 + ((selected Q x).card:ℝ)) * log x := by
  intro exps weight psi selected
  have mem_exps {Q : ℕ → ℕ → Prop} {p j : ℕ} {z : ℝ} (hp : 2 ≤ p) (hz : 1 ≤ z) :
      j ∈ exps Q p z ↔ 1 ≤ j ∧ (p:ℝ)^j ≤ z ∧ Q p j := by
    have hp' : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have hpos := Real.log_pos hp'
    have hz' : 0 < z := by linarith
    have hp0 : (0:ℝ) < p := by linarith
    simp only [exps, mem_filter, mem_Icc, Nat.le_floor_iff (div_nonneg (Real.log_nonneg hz) hpos.le),
      le_div_iff₀ hpos, ← Real.log_pow, Real.log_le_log_iff (pow_pos hp0 j) hz', and_assoc]

  have weight_bound (Q : ℕ → ℕ → Prop) {p : ℕ} {z : ℝ} (hp : 2 ≤ p) (hz : 1 ≤ z) :
      0 ≤ weight Q p z ∧ weight Q p z ≤ log z := by
    have hpos := Real.log_pos (show (1:ℝ) < p by exact_mod_cast (show 1 < p by omega))
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
    have hc : (exps Q p z).card ≤ ⌊log z / log p⌋₊ := by
      unfold exps
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
        (Finset.card_filter_le (Icc 1 ⌊log z / log p⌋₊) (Q p))
    exact (le_div_iff₀ hpos).mp ((Nat.le_floor_iff
      (div_nonneg (Real.log_nonneg hz) hpos.le)).mp hc)

  have psi_extend (Q : ℕ → ℕ → Prop) {z x : ℝ} (hz : 1 ≤ z) (hzx : z ≤ x) :
      psi Q z = ∑ p ∈ Icc 2 ⌊x⌋₊, weight Q p z := by
    unfold psi
    refine Finset.sum_subset (fun p hp => ?_) ?_
    · exact mem_Icc.mpr ⟨(mem_Icc.mp hp).1, (mem_Icc.mp hp).2.trans (Nat.floor_mono hzx)⟩
    intro p hp ho
    have hp2 := (mem_Icc.mp hp).1
    have h : exps Q p z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hj1,hjz,_⟩ := (mem_exps hp2 hz).mp hj
      have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      have hpz : (p:ℝ) ≤ z := (le_self_pow₀ hp1 (by omega : j ≠ 0)).trans hjz
      exact ho (mem_Icc.mpr ⟨hp2, Nat.le_floor hpz⟩)
    simp [weight,h]

  /- Nontrivial change outside the lower cutoff either comes from a small base,
      the open interval itself, or the possible prime at the top endpoint. -/
  have change_support (Q : ℕ → ℕ → Prop) {x : ℝ} (hx : 3 ≤ x)
      {p : ℕ} (hp : p ∈ Icc 2 ⌊x⌋₊) (h : weight Q p (x/3) < weight Q p x) :
      p ∈ (Icc 1 ⌊√x⌋₊ ∪ {⌊x⌋₊}) ∪ selected Q x := by
    have hp2 := (mem_Icc.mp hp).1
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
    have hns : ¬ exps Q p x ⊆ exps Q p (x/3) := by
      intro hsub
      exact (not_le_of_gt h) (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_card hsub)) (Real.log_nonneg hp1))
    obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hns
    obtain ⟨hj1,hjx,hq⟩ := (mem_exps hp2 (by linarith : 1 ≤ x)).mp hj
    have hjl : x/3 < (p:ℝ)^j := by
      exact lt_of_not_ge (fun hc => hj' ((mem_exps hp2 (by linarith : 1 ≤ x/3)).mpr ⟨hj1,hc,hq⟩))
    by_cases he : j = 1
    · subst j
      rw [pow_one] at hjl hjx
      rcases hjx.eq_or_lt with he | hlt
      · apply mem_union_left
        apply mem_union_right
        apply mem_singleton.mpr
        rw [← he, Nat.floor_natCast]
      · exact mem_union_right _ (mem_filter.mpr ⟨hp,hjl,hlt,hq⟩)
    · have h2 : (p:ℝ)^2 ≤ x := (pow_le_pow_right₀ hp1 (show 2 ≤ j by omega)).trans hjx
      apply mem_union_left
      apply mem_union_left
      exact mem_Icc.mpr ⟨by omega, Nat.le_floor (Real.le_sqrt_of_sq_le h2)⟩

  let U := Icc 2 ⌊x⌋₊
  let B := (Icc 1 ⌊√x⌋₊ ∪ {⌊x⌋₊}) ∪ selected Q x
  have hlt := Real.log_nonneg (show 1 ≤ x by linarith)
  have hb : (B.card : ℝ) ≤ √x + 1 + ((selected Q x).card:ℝ) := by
    have h1 := card_union_le (Icc 1 ⌊√x⌋₊) ({⌊x⌋₊} : Finset ℕ)
    have h2 := card_union_le (Icc 1 ⌊√x⌋₊ ∪ {⌊x⌋₊}) (selected Q x)
    change B.card ≤ _ at h2
    simp only [Nat.card_Icc, Nat.add_sub_cancel, card_singleton] at h1
    have hh : B.card ≤ ⌊√x⌋₊ + 1 + (selected Q x).card := by omega
    have hc : (B.card:ℝ) ≤ (⌊√x⌋₊:ℝ) + 1 + ((selected Q x).card:ℝ) := by exact_mod_cast hh
    linarith only [hc, Nat.floor_le (Real.sqrt_nonneg x)]
  rw [psi_extend Q (by linarith : 1 ≤ x/3) (by linarith : x/3 ≤ x)]
  unfold psi
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ U, if p ∈ B then log x else 0 := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases hpB : p ∈ B
      · rw [if_pos hpB]
        exact sub_le_iff_le_add.mpr (le_add_of_le_of_nonneg
          (weight_bound Q (mem_Icc.mp hp).1 (by linarith : 1 ≤ x)).2
          (weight_bound Q (mem_Icc.mp hp).1 (by linarith : 1 ≤ x/3)).1)
      · rw [if_neg hpB, sub_nonpos]
        exact le_of_not_gt (fun h => hpB (change_support Q hx hp h))
    _ = ((U.filter (· ∈ B)).card:ℝ) * log x := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have hs : U.filter (· ∈ B) ⊆ B := fun _ hp => (mem_filter.mp hp).2
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs)).trans hb) hlt

theorem count_from_weights {x D n c a b : ℝ} {s : ℕ} (hx : 10 ^ 9 ≤ x)
    (hd : 1 ≤ D) (hD : D ≤ x ^ 96) (hn : 0 ≤ n) (hn' : n ≤ 24)
    (hc : 0 ≤ c) (hc' : c ≤ 24)
    (ha : |c * a - x| ≤ (√x * ((log x / (2 * π) + 2) * log D + (log x ^ 2 / (8 * π) + 2) * n)))
    (hb : |c * b - x/3| ≤ (√(x/3) * ((log (x/3) / (2 * π) + 2) * log D + (log (x/3) ^ 2 / (8 * π) + 2) * n)))
    (hsum : a - b ≤ (√x + 1 + (s : ℝ)) * log x) :
    x / (240 * log x) < (s : ℝ) := by
  have hmain := gm_interval hx hd hD hn hn' ha hb
  have ht := (log_window hx).1
  have hl : 0 < log x := by linarith
  have hupper := mul_le_mul_of_nonneg_left hsum hc
  have hb' := mul_le_mul_of_nonneg_right hc'
    (show 0 ≤ (√x + 1 + (s : ℝ)) * log x by positivity)
  rw [div_lt_iff₀ (by positivity)]
  linarith only [hmain, hupper, hb']

theorem main : H1 → H2 → OMA.R_mo_49937_R1.H2 := by
  intro han htr x hx L fL nL hg hn hD σ
  obtain ⟨Q,hQ,c,hc,hcn,he⟩ := han L hg hn σ
  let S : Finset ℕ := (Icc 2 ⌊x⌋₊).filter (fun p : ℕ => x / 3 < (p:ℝ) ∧ (p:ℝ) < x ∧ Q p 1)
  have hd : (1:ℝ) ≤ (NumberField.discr L).natAbs := by
    have h := Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)
    exact_mod_cast (show 1 ≤ (NumberField.discr L).natAbs from h)
  have hn' : (Module.finrank ℚ L : ℝ) ≤ 24 := by exact_mod_cast hn
  have hr := remove_powers Q (show 3 ≤ x by linarith)
  have hc' : x / (240 * log x) < (S.card : ℝ) :=
    count_from_weights hx hd hD (Nat.cast_nonneg _) hn' (by linarith : 0 ≤ c) (hcn.trans hn')
      (he x (by linarith)) (he (x/3) (by linarith)) hr
  have hm : (200000:ℝ) < (S.card:ℝ) := lt_trans (many_threshold hx) hc'
  have hcard : 200000 < S.card := by exact_mod_cast hm
  obtain ⟨T,hTS,hT⟩ := Finset.exists_subset_card_eq (show 4 ≤ S.card by omega)
  refine ⟨T,hT,?_⟩
  intro p hp
  obtain ⟨_,hl,hu,hq⟩ := mem_filter.mp (hTS hp)
  obtain ⟨hp',_,P,τ,hP,hpP,hf⟩ := (hQ p 1).mp hq
  refine ⟨hp',hl,hu,htr L σ τ p p P hP hpP ?_⟩
  simpa only [pow_one] using hf

end OMA.R_mo_49937_R1_H2_R1
