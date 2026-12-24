import OMAStatements.S_mo_441068

open Filter Topology

/-! The block construction and general tracking theorem are from @Oceanswave (#122218).
Vanishing tracking error transfers convergence to the prescribed sequence itself. -/

namespace AbelTracking

noncomputable def mean (a : ℕ → ℝ) (s : ℝ) := (1 - s) * ∑' n, a n * s ^ n

private theorem summable_weights {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Icc 0 1)
    {s : ℝ} (hs : s ∈ Set.Ico 0 1) : Summable (fun n => a n * s ^ n) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (ha n).1 (pow_nonneg hs.1 _))
    (fun n => mul_le_of_le_one_left (pow_nonneg hs.1 _) (ha n).2)
    (summable_geometric_of_lt_one hs.1 hs.2)

private theorem block_lower {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Icc 0 1)
    {s : ℝ} (hs : s ∈ Set.Ico 0 1) {l u : ℕ} (hlu : l ≤ u) {c : ℝ}
    (hc : ∀ n ∈ Finset.Ico l u, a n = c) : c * (s ^ l - s ^ u) ≤ mean a s := by
  have h := (summable_weights ha hs).sum_le_tsum (Finset.Ico l u)
    (fun n _ => mul_nonneg (ha n).1 (pow_nonneg hs.1 n))
  have he : ∑ n ∈ Finset.Ico l u, a n * s ^ n = c * ∑ n ∈ Finset.Ico l u, s ^ n := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n hn => by rw [hc n hn])
  rw [he] at h
  rw [← geom_sum_Ico_mul_neg s hlu, ← mul_assoc, mul_comm _ (1-s)]
  exact mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.2.le)

/-- A block of constant coefficients controls its Abel mean by its missing geometric mass. -/
theorem block_error {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Icc 0 1)
    {s : ℝ} (hs : s ∈ Set.Ico 0 1) {l u : ℕ} (hlu : l ≤ u) {c : ℝ}
    (hc : c ∈ Set.Icc 0 1) (hb : ∀ n ∈ Finset.Ico l u, a n = c) :
    |mean a s - c| ≤ 1 - s ^ l + s ^ u := by
  have hlo := block_lower ha hs hlu hb
  have hhi := block_lower (a := fun n => 1-a n) (fun n => ⟨by linarith [(ha n).2], by linarith [(ha n).1]⟩)
    hs hlu (c := 1-c) (fun n hn => by rw [hb n hn])
  have hcomp : mean (fun n => 1-a n) s = 1 - mean a s := by
    unfold mean
    simp_rw [show ∀ n, (1-a n) * s^n = s^n - a n * s^n by intro n; ring]
    rw [(summable_geometric_of_lt_one hs.1 hs.2).tsum_sub (summable_weights ha hs),
      tsum_geometric_of_lt_one hs.1 hs.2, mul_sub, mul_inv_cancel₀ (sub_ne_zero.mpr hs.2.ne')]
  rw [hcomp] at hhi
  have hn : 0 ≤ 1 - s^l + s^u := by linarith [(pow_le_one₀ hs.1 hs.2.le : s^l ≤ 1), pow_nonneg hs.1 u]
  exact abs_le.mpr ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) hn],
    by nlinarith [mul_nonneg hc.1 hn]⟩

private theorem choose_block (l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℝ) (u : ℕ), s ∈ Set.Ioo 0 1 ∧ 1-ε < s ∧ l < u ∧ 1-s^l < ε ∧ s^u < ε := by
  have hi : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun x : ℝ => x ^ l) (𝓝[<] 1) (𝓝 1) := by simpa using hi.pow l
  have he : 1 - ε < 1 := sub_lt_self _ hε
  have hi' : ∀ᶠ x in 𝓝[<] (1:ℝ), x ∈ Set.Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨s, ⟨h0, h1⟩, hclose, hpow⟩ := (hi'.and
    ((hi.eventually_const_lt he).and (hp.eventually_const_lt he))).exists
  obtain ⟨u, hu, htail⟩ := ((eventually_gt_atTop l).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).eventually_lt_const hε)).exists
  exact ⟨s, u, ⟨h0,h1⟩, hclose, hu, by linarith, htail⟩

/-- The same radii can track any prescribed sequence in `(0,1]` with vanishing error. -/
theorem tracking : ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝[<] 1) ∧
    ∀ b : ℕ → ℝ, (∀ j, b j ∈ Set.Ioc 0 1) →
    ∃ a : ℕ → ℝ, (∀ n, a n ∈ Set.Ioc 0 1) ∧
      (∀ n, ∃ j, a n = b j) ∧
      ∀ j, |mean a (s j) - b j| ≤ 2 / ((j : ℝ) + 1) := by
  classical
  let ε (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)
  have step (j l : ℕ) := choose_block l (show 0 < ε j by dsimp [ε]; positivity)
  choose r next good using step
  let L : ℕ → ℕ := Nat.rec 0 (fun j l => next j l)
  let s (j : ℕ) := r j (L j)
  have hstep (j : ℕ) := good j (L j)
  have hL : StrictMono L := strictMono_nat_of_lt_succ fun j => (hstep j).2.2.1
  refine ⟨s, tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall (fun j => (hstep j).1.2)⟩, ?_⟩
  · have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlo : Tendsto (fun j => 1 - ε j) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub he
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun j => (hstep j).2.1.le) (fun j => (hstep j).1.2.le)
  · intro b hb
    let index (n : ℕ) : ℕ := @Nat.findGreatest (fun j => L j ≤ n) (fun j => Nat.decLe (L j) n) n
    let a (n : ℕ) := b (index n)
    refine ⟨a, fun n => hb _, fun n => ⟨index n, rfl⟩, ?_⟩
    intro j
    have hblock (n : ℕ) (hn : n ∈ Finset.Ico (L j) (L (j+1))) : a n = b j := by
      obtain ⟨hlo, hup⟩ := Finset.mem_Ico.mp hn
      apply congrArg b
      apply (@Nat.findGreatest_eq_iff j n (fun k : ℕ => L k ≤ n) (fun k => Nat.decLe (L k) n)).mpr
      exact ⟨(hL.id_le j).trans hlo, fun _ => hlo,
        fun k h _ => (hup.trans_le (hL.monotone h)).not_ge⟩
    have h := block_error (a := a) (fun n => ⟨(hb _).1.le, (hb _).2⟩)
      ⟨(hstep j).1.1.le, (hstep j).1.2⟩ (hL.monotone (Nat.le_succ j))
      ⟨(hb j).1.le, (hb j).2⟩ hblock
    have heq : 2 / ((j:ℝ)+1) = ε j + ε j := by dsimp [ε]; ring
    rw [heq]
    exact h.trans (add_le_add (hstep j).2.2.2.1.le (hstep j).2.2.2.2.le)

end AbelTracking

open AbelTracking in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441068.main) := by
  intro h
  obtain ⟨s, hs, track⟩ := tracking
  let b (j : ℕ) : ℝ := if j % 2 = 0 then 1 else 1/2
  have hb (j : ℕ) : b j ∈ Set.Ioc 0 1 := by unfold b; split <;> constructor <;> norm_num
  obtain ⟨a, ha, _, herr⟩ := track b hb
  obtain ⟨v, hv⟩ := h a ha
  have hbv : Tendsto b atTop (𝓝 v) := by
    apply (hv.comp hs).congr_dist
    simp only [Real.dist_eq]
    refine squeeze_zero (fun j => abs_nonneg _) herr ?_
    simpa [Function.comp_def] using
      (tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).comp (tendsto_add_atTop_nat 1)
  have same (r : ℕ) : v = b r := by
    have ht : Tendsto (fun j : ℕ => 2*j + r) atTop atTop :=
      tendsto_atTop_mono (fun j => show id j ≤ 2*j + r by simp only [id]; omega) tendsto_id
    apply tendsto_nhds_unique (hbv.comp ht)
    simp [Function.comp_def, b, Nat.add_mod]
  have := (same 0).symm.trans (same 1)
  norm_num [b] at this
