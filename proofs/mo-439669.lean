import OMAStatements.S_mo_439669
import Mathlib

open scoped InnerProductSpace ENNReal

namespace MO439669Proof

section Counterexample

private abbrev E : Type := lp (fun _ : ℕ => ℂ) 2

private lemma continuous_coord (k : ℕ) : Continuous (fun x : E => x k) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (x - y) k

private def S₀ : Submodule ℂ E where
  carrier := {x : E | ∀ n : ℕ, x (2 * n + 1) = 0}
  zero_mem' _ := rfl
  add_mem' hx hy n := by simp [hx n, hy n]
  smul_mem' c _ hx n := by simp [hx n]

private def S₁ : Submodule ℂ E where
  carrier := {x : E | ∀ n : ℕ, x (2 * n) = 0}
  zero_mem' _ := rfl
  add_mem' hx hy n := by simp [hx n, hy n]
  smul_mem' c _ hx n := by simp [hx n]

private lemma isClosed_S₀ : IsClosed (S₀ : Set E) := by
  change IsClosed {x : E | ∀ n : ℕ, x (2 * n + 1) = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun n => isClosed_eq (continuous_coord (2 * n + 1)) continuous_const

private lemma isClosed_S₁ : IsClosed (S₁ : Set E) := by
  change IsClosed {x : E | ∀ n : ℕ, x (2 * n) = 0}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun n => isClosed_eq (continuous_coord (2 * n)) continuous_const

private lemma inner_S₀_S₁ (x : E) (hx : x ∈ S₀) (y : E) (hy : y ∈ S₁) : ⟪x, y⟫_ℂ = 0 := by
  rw [lp.inner_eq_tsum]
  have hzero : ∀ k : ℕ, ⟪x k, y k⟫_ℂ = 0 := by
    intro k
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have : y (m + m) = 0 := by rw [← two_mul]; exact hy m
      rw [this, inner_zero_right]
    · rw [hx m, inner_zero_left]
  rw [tsum_congr hzero, tsum_zero]

private lemma S₀_ne_bot : S₀ ≠ ⊥ := by
  intro h
  have hmem : lp.single (E := fun _ : ℕ => ℂ) 2 0 (1 : ℂ) ∈ S₀ := by
    intro n
    simp [lp.single_apply, show (2 * n + 1 : ℕ) ≠ 0 by omega]
  rw [h, Submodule.mem_bot] at hmem
  have := congrArg (fun x : E => x 0) hmem
  simp [lp.single_apply] at this

private lemma S₁_ne_bot : S₁ ≠ ⊥ := by
  intro h
  have hmem : lp.single (E := fun _ : ℕ => ℂ) 2 1 (1 : ℂ) ∈ S₁ := by
    intro n
    simp [lp.single_apply, show (2 * n : ℕ) ≠ 1 by omega]
  rw [h, Submodule.mem_bot] at hmem
  have := congrArg (fun x : E => x 1) hmem
  simp [lp.single_apply] at this

private def proj₀ (x : E) : E :=
  ⟨fun k => if k % 2 = 0 then x k else 0, by
    refine Memℓp.mono' x.2 fun k => ?_
    split_ifs <;> simp⟩

private def proj₁ (x : E) : E :=
  ⟨fun k => if k % 2 = 1 then x k else 0, by
    refine Memℓp.mono' x.2 fun k => ?_
    split_ifs <;> simp⟩

private lemma proj₀_mem (x : E) : proj₀ x ∈ S₀ := fun n => by
  change (if (2 * n + 1) % 2 = 0 then x (2 * n + 1) else 0) = 0
  simp

private lemma proj₁_mem (x : E) : proj₁ x ∈ S₁ := fun n => by
  change (if (2 * n) % 2 = 1 then x (2 * n) else 0) = 0
  simp

private lemma proj₀_add_proj₁ (x : E) : proj₀ x + proj₁ x = x := by
  ext k
  change (if k % 2 = 0 then x k else 0) + (if k % 2 = 1 then x k else 0) = x k
  by_cases h : k % 2 = 0 <;> simp [h, show k % 2 = 0 ∨ k % 2 = 1 by omega]

private lemma S₀_sup_S₁ : S₀ ⊔ S₁ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [← proj₀_add_proj₁ x]
  exact Submodule.add_mem_sup (proj₀_mem x) (proj₁_mem x)

private def proj₀LM : E →ₗ[ℂ] E where
  toFun := proj₀
  map_add' x y := by
    ext k
    change (if k % 2 = 0 then (x + y) k else 0) =
      (if k % 2 = 0 then x k else 0) + (if k % 2 = 0 then y k else 0)
    split_ifs <;> simp [lp.coeFn_add, Pi.add_apply]
  map_smul' c x := by
    ext k
    change (if k % 2 = 0 then (c • x) k else 0) =
      c • (if k % 2 = 0 then x k else 0)
    split_ifs <;> simp [lp.coeFn_smul, Pi.smul_apply]

private def proj₁LM : E →ₗ[ℂ] E where
  toFun := proj₁
  map_add' x y := by
    ext k
    change (if k % 2 = 1 then (x + y) k else 0) =
      (if k % 2 = 1 then x k else 0) + (if k % 2 = 1 then y k else 0)
    split_ifs <;> simp [lp.coeFn_add, Pi.add_apply]
  map_smul' c x := by
    ext k
    change (if k % 2 = 1 then (c • x) k else 0) =
      c • (if k % 2 = 1 then x k else 0)
    split_ifs <;> simp [lp.coeFn_smul, Pi.smul_apply]

private lemma proj₀_of_mem_S₀ {x : E} (hx : x ∈ S₀) : proj₀ x = x := by
  ext k
  change (if k % 2 = 0 then x k else 0) = x k
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega), hx m]

private lemma proj₀_of_mem_S₁ {x : E} (hx : x ∈ S₁) : proj₀ x = 0 := by
  ext k
  change (if k % 2 = 0 then x k else 0) = 0
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [if_pos (by omega), ← two_mul]; exact hx m
  · rw [if_neg (by omega)]

private lemma proj₁_of_mem_S₀ {x : E} (hx : x ∈ S₀) : proj₁ x = 0 := by
  ext k
  change (if k % 2 = 1 then x k else 0) = 0
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [if_neg (by omega)]
  · rw [if_pos (by omega)]; exact hx m

private lemma proj₁_of_mem_S₁ {x : E} (hx : x ∈ S₁) : proj₁ x = x := by
  ext k
  change (if k % 2 = 1 then x k else 0) = x k
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [if_neg (by omega), ← two_mul]; exact (hx m).symm
  · rw [if_pos (by omega)]

private lemma not_mem_finite_span_S₀ (s : Finset E) :
    ∃ z : E, z ∈ S₀ ∧ z ∉ Submodule.span ℂ (s : Set E) := by
  by_contra h
  push Not at h
  have hle : S₀ ≤ Submodule.span ℂ (s : Set E) := fun z hz => h z hz
  haveI : Module.Finite ℂ (Submodule.span ℂ (s : Set E)) := Module.Finite.span_of_finite ℂ s.finite_toSet
  haveI : Module.Finite ℂ S₀ := Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hli : LinearIndependent ℂ (fun n : Fin (Module.finrank ℂ S₀ + 1) =>
      (⟨lp.single (E := fun _ : ℕ => ℂ) 2 (2 * n.1) 1,
        fun m => by simp [lp.single_apply, show (2 * m + 1 : ℕ) ≠ 2 * n.1 by omega]⟩ : S₀)) := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    have hval := congrArg (fun z : S₀ => (z : E) (2 * i.1)) hc
    rw [AddSubmonoidClass.coe_finset_sum, ZeroMemClass.coe_zero] at hval
    change (∑ j ∈ t, c j • (lp.single (E := fun _ : ℕ => ℂ) 2 (2 * j.1) 1 : E)) (2 * i.1) = 0 at hval
    have hsum : (∑ j ∈ t, c j • (lp.single (E := fun _ : ℕ => ℂ) 2 (2 * j.1) 1 : E)) (2 * i.1) =
        ∑ j ∈ t, c j * (lp.single (E := fun _ : ℕ => ℂ) 2 (2 * j.1) 1 : E) (2 * i.1) := by
      rw [lp.coeFn_sum, Finset.sum_apply]
      rfl
    rw [hsum, Finset.sum_eq_single i (fun j _ hji => by
          have : 2 * j.1 ≠ 2 * i.1 := by intro h; exact hji (Fin.ext (by omega))
          simp [lp.single_apply, this]) (fun h => absurd hi h)] at hval
    simpa [lp.single_apply] using hval
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

private lemma not_mem_finite_span_S₁ (s : Finset E) :
    ∃ z : E, z ∈ S₁ ∧ z ∉ Submodule.span ℂ (s : Set E) := by
  by_contra h
  push Not at h
  have hle : S₁ ≤ Submodule.span ℂ (s : Set E) := fun z hz => h z hz
  haveI : Module.Finite ℂ (Submodule.span ℂ (s : Set E)) := Module.Finite.span_of_finite ℂ s.finite_toSet
  haveI : Module.Finite ℂ S₁ := Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have hli : LinearIndependent ℂ (fun n : Fin (Module.finrank ℂ S₁ + 1) =>
      (⟨lp.single (E := fun _ : ℕ => ℂ) 2 (2 * n.1 + 1) 1,
        fun m => by simp [lp.single_apply, show (2 * m : ℕ) ≠ 2 * n.1 + 1 by omega]⟩ : S₁)) := by
    rw [linearIndependent_iff']
    intro t c hc i hi
    have hval := congrArg (fun z : S₁ => (z : E) (2 * i.1 + 1)) hc
    rw [AddSubmonoidClass.coe_finset_sum, ZeroMemClass.coe_zero] at hval
    change (∑ j ∈ t, c j • (lp.single (E := fun _ : ℕ => ℂ) 2 (2 * j.1 + 1) 1 : E)) (2 * i.1 + 1) = 0 at hval
    have hsum : (∑ j ∈ t, c j • (lp.single (E := fun _ : ℕ => ℂ) 2 (2 * j.1 + 1) 1 : E)) (2 * i.1 + 1) =
        ∑ j ∈ t, c j * (lp.single (E := fun _ : ℕ => ℂ) 2 (2 * j.1 + 1) 1 : E) (2 * i.1 + 1) := by
      rw [lp.coeFn_sum, Finset.sum_apply]
      rfl
    rw [hsum, Finset.sum_eq_single i (fun j _ hji => by
          have : 2 * j.1 + 1 ≠ 2 * i.1 + 1 := by intro h; exact hji (Fin.ext (by omega))
          rw [lp.single_apply, Pi.single_eq_of_ne this.symm, mul_zero]) (fun h => absurd hi h)] at hval
    simpa [lp.single_apply] using hval
  have hle := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hle
  omega

private lemma exists_shift_not_mem (W : Submodule ℂ E) (x z : E) (hz : z ∉ W) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℂ, ‖t • z‖ < δ ∧ x + t • z ∉ W := by
  let a : ℝ := δ / (2 * (‖z‖ + 1))
  have ha : 0 < a := by positivity
  have hnorm : ∀ r : ℝ, |r| ≤ a → ‖(r : ℂ) • z‖ < δ := by
    intro r hr
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc |r| * ‖z‖ ≤ a * ‖z‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg z)
      _ < a * (‖z‖ + 1) := by nlinarith
      _ = δ / 2 := by dsimp [a]; field_simp
      _ < δ := by linarith
  by_cases h1 : x + (a : ℂ) • z ∉ W
  · exact ⟨(a : ℂ), hnorm a (by rw [abs_of_pos ha]), h1⟩
  · push Not at h1
    let b : ℝ := a / 2
    have hb : b ≤ a := by dsimp [b]; linarith
    have hbpos : 0 < b := by dsimp [b]; linarith
    refine ⟨(b : ℂ), hnorm b (by rw [abs_of_pos hbpos]; exact hb), fun h2 => ?_⟩
    have hsub : ((a - b : ℝ) : ℂ) • z ∈ W := by
      have h := W.sub_mem h1 h2
      have heq : (x + (a : ℂ) • z) - (x + (b : ℂ) • z) = ((a - b : ℝ) : ℂ) • z := by
        rw [Complex.ofReal_sub, sub_smul]; abel
      rwa [heq] at h
    have hne : ((a - b : ℝ) : ℂ) ≠ 0 := by
      exact Complex.ofReal_ne_zero.mpr (by dsimp [b]; linarith)
    have hsm := W.smul_mem (((a - b : ℝ) : ℂ)⁻¹) hsub
    rw [inv_smul_smul₀ hne] at hsm
    exact hz hsm

private noncomputable def ratSeq (f : ℕ →₀ (ℚ × ℚ)) : E :=
  ∑ k ∈ f.support, lp.single (E := fun _ : ℕ => ℂ) 2 k ((f k).1 + (f k).2 * Complex.I)

private lemma exists_countable_dense_E : ∃ q : ℕ → E, Dense (Set.range q) := by
  haveI : Nonempty (ℕ →₀ (ℚ × ℚ)) := ⟨0⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ →₀ (ℚ × ℚ))
  refine ⟨fun n => ratSeq (e n), fun x => ?_⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hsum : HasSum (fun k : ℕ => ‖x k‖ ^ 2) (‖x‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
    simpa using h
  have htail : ∃ N : ℕ, ‖x‖ ^ 2 - ∑ k ∈ Finset.range N, ‖x k‖ ^ 2 < (ε / 2) ^ 2 := by
    have htend : Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, ‖x k‖ ^ 2) Filter.atTop
        (nhds (‖x‖ ^ 2)) := hsum.tendsto_sum_nat
    have hev := Metric.tendsto_atTop.mp htend ((ε / 2) ^ 2) (by positivity)
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, ?_⟩
    have hd := hN N le_rfl
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  obtain ⟨N, hN⟩ := htail
  let η : ℝ := ε / (2 * Real.sqrt (N + 1))
  have hη : 0 < η := by positivity
  have happrox : ∀ k : ℕ, ∃ p : ℚ × ℚ, ‖((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) - x k‖ < η := by
    intro k
    obtain ⟨a, ha⟩ := exists_rat_near (x k).re (by positivity : 0 < η / 2)
    obtain ⟨b, hb⟩ := exists_rat_near (x k).im (by positivity : 0 < η / 2)
    refine ⟨(a, b), ?_⟩
    have hre : (((a : ℂ) + (b : ℂ) * Complex.I) - x k).re = (a : ℝ) - (x k).re := by simp
    have him : (((a : ℂ) + (b : ℂ) * Complex.I) - x k).im = (b : ℝ) - (x k).im := by simp
    calc ‖((a : ℂ) + (b : ℂ) * Complex.I) - x k‖
        ≤ |(((a : ℂ) + (b : ℂ) * Complex.I) - x k).re| +
          |(((a : ℂ) + (b : ℂ) * Complex.I) - x k).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |(a : ℝ) - (x k).re| + |(b : ℝ) - (x k).im| := by rw [hre, him]
      _ < η / 2 + η / 2 := add_lt_add (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
      _ = η := by ring
  choose p hp using happrox
  let f : ℕ →₀ (ℚ × ℚ) := (Finset.range N).sum fun k => Finsupp.single k (p k)
  obtain ⟨n, hn⟩ := he f
  refine ⟨ratSeq (e n), ⟨n, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, hn]
  have hf_apply : ∀ k : ℕ, f k = if k < N then p k else 0 := by
    intro k
    simp [f, Finsupp.finset_sum_apply, Finsupp.single_apply]
  have hrat_apply : ∀ k : ℕ, ratSeq f k = if k < N then ((p k).1 : ℂ) + (p k).2 * Complex.I else 0 := by
    intro k
    dsimp [ratSeq]
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.single_apply]
    by_cases hk : k ∈ f.support
    · rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (fun h => absurd hk h)]
      have hkN : k < N := by
        by_contra hge
        have : f k = 0 := by simp [hf_apply, hge]
        exact (Finsupp.mem_support_iff.mp hk) this
      simp [hkN, hf_apply]
    · have h0 : f k = 0 := Finsupp.notMem_support_iff.mp hk
      rw [Finset.sum_eq_zero (fun b hb => by simp [show b ≠ k from fun he => hk (he ▸ hb)])]
      by_cases hkN : k < N
      · simp [hkN, hf_apply] at h0
        simp [hkN, h0]
      · simp [hkN]
  have hdiff_has : HasSum (fun k : ℕ => ‖(ratSeq f - x) k‖ ^ 2) (‖ratSeq f - x‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (ratSeq f - x)
    simpa using h
  have hval : ‖ratSeq f - x‖ ^ 2 =
      ∑ k ∈ Finset.range N, ‖(ratSeq f - x) k‖ ^ 2 + (‖x‖ ^ 2 - ∑ k ∈ Finset.range N, ‖x k‖ ^ 2) := by
    have ht1 := hdiff_has.tendsto_sum_nat
    have ht2 := hsum.tendsto_sum_nat.const_add
      (∑ k ∈ Finset.range N, ‖(ratSeq f - x) k‖ ^ 2 - ∑ k ∈ Finset.range N, ‖x k‖ ^ 2)
    have hev : (fun M => ∑ k ∈ Finset.range M, ‖(ratSeq f - x) k‖ ^ 2) =ᶠ[Filter.atTop]
        (fun M => (∑ k ∈ Finset.range N, ‖(ratSeq f - x) k‖ ^ 2 - ∑ k ∈ Finset.range N, ‖x k‖ ^ 2) +
          ∑ k ∈ Finset.range M, ‖x k‖ ^ 2) := by
      filter_upwards [Filter.eventually_ge_atTop N] with M hM
      have hsub := Finset.range_mono hM
      have h1 := Finset.sum_sdiff hsub (f := fun k => ‖(ratSeq f - x) k‖ ^ 2)
      have h2 := Finset.sum_sdiff hsub (f := fun k => ‖x k‖ ^ 2)
      have heqs : ∑ k ∈ Finset.range M \ Finset.range N, ‖(ratSeq f - x) k‖ ^ 2 =
          ∑ k ∈ Finset.range M \ Finset.range N, ‖x k‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hge : ¬ k < N := by simpa using (Finset.mem_sdiff.mp hk).2
        simp [lp.coeFn_sub, Pi.sub_apply, hrat_apply k, hge]
      linarith
    have := tendsto_nhds_unique ht1 (ht2.congr' hev.symm)
    linarith
  have hhead : ∑ k ∈ Finset.range N, ‖(ratSeq f - x) k‖ ^ 2 < (ε / 2) ^ 2 := by
    calc ∑ k ∈ Finset.range N, ‖(ratSeq f - x) k‖ ^ 2
        ≤ ∑ _k ∈ Finset.range N, η ^ 2 := by
          apply Finset.sum_le_sum
          intro k hk
          simp only [Finset.mem_range] at hk
          have : (ratSeq f - x) k = ((p k).1 : ℂ) + (p k).2 * Complex.I - x k := by
            simp [lp.coeFn_sub, Pi.sub_apply, hrat_apply k, hk]
          rw [this]
          exact pow_le_pow_left₀ (norm_nonneg _) (hp k).le 2
      _ = N * η ^ 2 := by simp
      _ < (N + 1 : ℝ) * η ^ 2 := by
          have : (0 : ℝ) < η ^ 2 := by positivity
          nlinarith
      _ = (ε / 2) ^ 2 := by
          dsimp [η]
          rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
          field_simp
  have hlt_sq : ‖ratSeq f - x‖ ^ 2 < ε ^ 2 := by nlinarith
  nlinarith [norm_nonneg (ratSeq f - x)]

private lemma counterexample :
    ∃ (S₀' S₁' D : Submodule ℂ E),
      IsClosed (S₀' : Set E) ∧ IsClosed (S₁' : Set E) ∧ S₀' ≠ ⊥ ∧ S₁' ≠ ⊥ ∧
      (∀ x ∈ S₀', ∀ y ∈ S₁', ⟪x, y⟫_ℂ = 0) ∧ S₀' ⊔ S₁' = ⊤ ∧
      D.topologicalClosure = ⊤ ∧ D ⊓ S₀' = ⊥ ∧ D ⊓ S₁' = ⊥ := by
  classical
  obtain ⟨q, hq⟩ := exists_countable_dense_E
  let r : ℕ → E := fun k => q (Nat.unpair k).1
  have hstep : ∀ (k : ℕ) (prev : Fin k → E),
      ∃ v : E, ‖v - r k‖ < (1 : ℝ) / (k + 1) ∧
        proj₀ v ∉ Submodule.span ℂ (Set.range fun j : Fin k => proj₀ (prev j)) ∧
        proj₁ v ∉ Submodule.span ℂ (Set.range fun j : Fin k => proj₁ (prev j)) := by
    intro k prev
    let s₀ : Finset E := Finset.univ.image (fun j : Fin k => proj₀ (prev j))
    let s₁ : Finset E := Finset.univ.image (fun j : Fin k => proj₁ (prev j))
    obtain ⟨z₀, hz₀S, hz₀⟩ := not_mem_finite_span_S₀ s₀
    obtain ⟨z₁, hz₁S, hz₁⟩ := not_mem_finite_span_S₁ s₁
    have hδ : (0 : ℝ) < 1 / (2 * (k + 1)) := by positivity
    obtain ⟨t₀, ht₀n, ht₀⟩ := exists_shift_not_mem (Submodule.span ℂ (s₀ : Set E)) (proj₀ (r k)) z₀ hz₀ hδ
    obtain ⟨t₁, ht₁n, ht₁⟩ := exists_shift_not_mem (Submodule.span ℂ (s₁ : Set E)) (proj₁ (r k)) z₁ hz₁ hδ
    refine ⟨(proj₀ (r k) + t₀ • z₀) + (proj₁ (r k) + t₁ • z₁), ?_, ?_, ?_⟩
    · have hsub : (proj₀ (r k) + t₀ • z₀) + (proj₁ (r k) + t₁ • z₁) - r k = t₀ • z₀ + t₁ • z₁ := by
        have := proj₀_add_proj₁ (r k)
        calc (proj₀ (r k) + t₀ • z₀) + (proj₁ (r k) + t₁ • z₁) - r k
            = (proj₀ (r k) + proj₁ (r k) - r k) + (t₀ • z₀ + t₁ • z₁) := by abel
          _ = t₀ • z₀ + t₁ • z₁ := by rw [this, sub_self, zero_add]
      rw [hsub]
      calc ‖t₀ • z₀ + t₁ • z₁‖ ≤ ‖t₀ • z₀‖ + ‖t₁ • z₁‖ := norm_add_le _ _
        _ < 1 / (2 * (k + 1)) + 1 / (2 * (k + 1)) := add_lt_add ht₀n ht₁n
        _ = 1 / (k + 1) := by field_simp; ring
    · have hp0 : proj₀ ((proj₀ (r k) + t₀ • z₀) + (proj₁ (r k) + t₁ • z₁)) = proj₀ (r k) + t₀ • z₀ := by
        have h := proj₀LM.map_add (proj₀ (r k) + t₀ • z₀) (proj₁ (r k) + t₁ • z₁)
        change proj₀ _ = proj₀ _ + proj₀ _ at h
        rw [h, proj₀_of_mem_S₀ (S₀.add_mem (proj₀_mem _) (S₀.smul_mem t₀ hz₀S)),
          proj₀_of_mem_S₁ (S₁.add_mem (proj₁_mem _) (S₁.smul_mem t₁ hz₁S)), add_zero]
      rw [hp0]
      convert ht₀ using 2
      simp [s₀, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    · have hp1 : proj₁ ((proj₀ (r k) + t₀ • z₀) + (proj₁ (r k) + t₁ • z₁)) = proj₁ (r k) + t₁ • z₁ := by
        have h := proj₁LM.map_add (proj₀ (r k) + t₀ • z₀) (proj₁ (r k) + t₁ • z₁)
        change proj₁ _ = proj₁ _ + proj₁ _ at h
        rw [h, proj₁_of_mem_S₀ (S₀.add_mem (proj₀_mem _) (S₀.smul_mem t₀ hz₀S)),
          proj₁_of_mem_S₁ (S₁.add_mem (proj₁_mem _) (S₁.smul_mem t₁ hz₁S)), zero_add]
      rw [hp1]
      convert ht₁ using 2
      simp [s₁, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  let w : ℕ → E := Nat.lt_wfRel.wf.fix fun k rec =>
    (hstep k (fun j => rec j.1 j.2)).choose
  have hw_eq : ∀ k : ℕ, w k = (hstep k (fun j => w j.1)).choose := fun k => by
    show Nat.lt_wfRel.wf.fix (fun k rec => (hstep k (fun j => rec j.1 j.2)).choose) k = _
    rw [WellFounded.fix_eq]
  have hw_spec : ∀ k : ℕ,
      ‖w k - r k‖ < (1 : ℝ) / (k + 1) ∧
        proj₀ (w k) ∉ Submodule.span ℂ (Set.range fun j : Fin k => proj₀ (w j.1)) ∧
        proj₁ (w k) ∉ Submodule.span ℂ (Set.range fun j : Fin k => proj₁ (w j.1)) := by
    intro k
    have hsp := (hstep k (fun j => w j.1)).choose_spec
    rwa [← hw_eq k] at hsp
  have hli0 : LinearIndependent ℂ (fun k : ℕ => proj₀ (w k)) := by
    rw [linearIndependent_iff']
    intro t c hc
    by_contra hne
    push Not at hne
    let s : Finset ℕ := t.filter (fun k => c k ≠ 0)
    obtain ⟨i, hi, hci⟩ := hne
    have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
    let m : ℕ := s.max' hs
    have hm : m ∈ s := Finset.max'_mem s hs
    have hcm : c m ≠ 0 := (Finset.mem_filter.mp hm).2
    have hsum : ∑ j ∈ s, c j • proj₀ (w j) = 0 := by
      rw [← hc]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hj'
      have : c j = 0 := by simpa [s, hj] using hj'
      simp [this]
    have hsplit := Finset.add_sum_erase s (fun j => c j • proj₀ (w j)) hm
    rw [hsum] at hsplit
    have hmem : proj₀ (w m) ∈ Submodule.span ℂ (Set.range fun j : Fin m => proj₀ (w j.1)) := by
      have heqm : proj₀ (w m) = -(c m)⁻¹ • ∑ j ∈ s.erase m, c j • proj₀ (w j) := by
        have : c m • proj₀ (w m) = -∑ j ∈ s.erase m, c j • proj₀ (w j) := eq_neg_of_add_eq_zero_left hsplit
        rw [← inv_smul_smul₀ hcm (proj₀ (w m)), this, smul_neg, neg_smul]
      rw [heqm]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro j hj
      have hjlt : j < m := lt_of_le_of_ne (Finset.le_max' s j (Finset.mem_of_mem_erase hj))
        (Finset.ne_of_mem_erase hj)
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨⟨j, hjlt⟩, rfl⟩
    exact (hw_spec m).2.1 hmem
  have hli1 : LinearIndependent ℂ (fun k : ℕ => proj₁ (w k)) := by
    rw [linearIndependent_iff']
    intro t c hc
    by_contra hne
    push Not at hne
    let s : Finset ℕ := t.filter (fun k => c k ≠ 0)
    obtain ⟨i, hi, hci⟩ := hne
    have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
    let m : ℕ := s.max' hs
    have hm : m ∈ s := Finset.max'_mem s hs
    have hcm : c m ≠ 0 := (Finset.mem_filter.mp hm).2
    have hsum : ∑ j ∈ s, c j • proj₁ (w j) = 0 := by
      rw [← hc]
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hj hj'
      have : c j = 0 := by simpa [s, hj] using hj'
      simp [this]
    have hsplit := Finset.add_sum_erase s (fun j => c j • proj₁ (w j)) hm
    rw [hsum] at hsplit
    have hmem : proj₁ (w m) ∈ Submodule.span ℂ (Set.range fun j : Fin m => proj₁ (w j.1)) := by
      have heqm : proj₁ (w m) = -(c m)⁻¹ • ∑ j ∈ s.erase m, c j • proj₁ (w j) := by
        have : c m • proj₁ (w m) = -∑ j ∈ s.erase m, c j • proj₁ (w j) := eq_neg_of_add_eq_zero_left hsplit
        rw [← inv_smul_smul₀ hcm (proj₁ (w m)), this, smul_neg, neg_smul]
      rw [heqm]
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro j hj
      have hjlt : j < m := lt_of_le_of_ne (Finset.le_max' s j (Finset.mem_of_mem_erase hj))
        (Finset.ne_of_mem_erase hj)
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨⟨j, hjlt⟩, rfl⟩
    exact (hw_spec m).2.2 hmem
  let D : Submodule ℂ E := Submodule.span ℂ (Set.range w)
  refine ⟨S₀, S₁, D, isClosed_S₀, isClosed_S₁, S₀_ne_bot, S₁_ne_bot, inner_S₀_S₁, S₀_sup_S₁,
    ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    change x ∈ closure (D : Set E)
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp (hq x) (ε / 2) (by positivity)
    obtain ⟨j, hj⟩ := exists_nat_gt (2 / ε)
    let k : ℕ := Nat.pair m j
    have hjk : j ≤ k := by
      have := Nat.right_le_pair m j
      exact this
    have hk_bound : (1 : ℝ) / (k + 1) < ε / 2 := by
      have h1 : 2 / ε < (k : ℝ) + 1 := by
        have : (j : ℝ) ≤ k := by exact_mod_cast hjk
        linarith
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < k + 1) (by positivity : (0 : ℝ) < 2)]
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    refine ⟨w k, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    have hrk : r k = q m := by simp [r, k, Nat.unpair_pair]
    calc ‖w k - x‖ = ‖(w k - r k) + (q m - x)‖ := by rw [hrk]; congr 1; abel
      _ ≤ ‖w k - r k‖ + ‖q m - x‖ := norm_add_le _ _
      _ < 1 / (k + 1) + ε / 2 := add_lt_add (hw_spec k).1 (by rwa [dist_comm, dist_eq_norm] at hm)
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  · rw [eq_bot_iff]
    intro v hv
    rcases hv with ⟨hvD, hv0⟩
    change v ∈ Submodule.span ℂ (Set.range w) at hvD
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hvD
    obtain ⟨c, rfl⟩ := hvD
    have hp1 : ∑ i ∈ c.support, c i • proj₁ (w i) = 0 := by
      have := congrArg proj₁LM (show c.sum (fun i a => a • w i) = _ from rfl)
      have h0 : proj₁ (c.sum (fun i a => a • w i)) = 0 := proj₁_of_mem_S₀ hv0
      rw [← h0]
      symm
      change proj₁LM (∑ i ∈ c.support, c i • w i) = _
      simp only [map_sum, map_smul]; rfl
    have hcz : ∀ i ∈ c.support, c i = 0 := linearIndependent_iff'.mp hli1 c.support c hp1
    rw [Submodule.mem_bot]
    exact Finset.sum_eq_zero fun i hi => by simp [hcz i hi]
  · rw [eq_bot_iff]
    intro v hv
    rcases hv with ⟨hvD, hv1⟩
    change v ∈ Submodule.span ℂ (Set.range w) at hvD
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hvD
    obtain ⟨c, rfl⟩ := hvD
    have hp0 : ∑ i ∈ c.support, c i • proj₀ (w i) = 0 := by
      have h0 : proj₀ (c.sum (fun i a => a • w i)) = 0 := proj₀_of_mem_S₁ hv1
      rw [← h0]
      symm
      change proj₀LM (∑ i ∈ c.support, c i • w i) = _
      simp only [map_sum, map_smul]; rfl
    have hcz : ∀ i ∈ c.support, c i = 0 := linearIndependent_iff'.mp hli0 c.support c hp0
    rw [Submodule.mem_bot]
    exact Finset.sum_eq_zero fun i hi => by simp [hcz i hi]

end Counterexample

section Positive

universe u

private lemma linearIndependent_of_pairwise_orth {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : ι → H) (hne : ∀ i, v i ≠ 0)
    (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℂ = 0) :
    LinearIndependent ℂ v := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hinner : ⟪v i, ∑ j ∈ s, c j • v j⟫_ℂ = 0 := by rw [hc, inner_zero_right]
  rw [inner_sum] at hinner
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [inner_smul_right, horth i j hji.symm, mul_zero])
    (fun h => absurd hi h)] at hinner
  rw [inner_smul_right] at hinner
  rcases mul_eq_zero.mp hinner with hc0 | hv0
  · exact hc0
  · exact absurd (inner_self_eq_zero.mp hv0) (hne i)

private lemma inner_closure_orth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U V : Submodule ℂ H} (h : ∀ x ∈ U, ∀ y ∈ V, ⟪x, y⟫_ℂ = 0) :
    ∀ x ∈ U.topologicalClosure, ∀ y ∈ V.topologicalClosure, ⟪x, y⟫_ℂ = 0 := by
  have h1 : ∀ x ∈ U, ∀ y ∈ V.topologicalClosure, ⟪x, y⟫_ℂ = 0 := by
    intro x hx y hy
    have hcl : IsClosed {y : H | ⟪x, y⟫_ℂ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact hcl.closure_subset_iff.mpr (fun z hz => h x hx z hz) hy
  intro x hx y hy
  have hcl : IsClosed {x : H | ⟪x, y⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  exact hcl.closure_subset_iff.mpr (fun z hz => h1 z hz y hy) hx

private lemma positive_decomp {ι τ : Type u} [DecidableEq ι] (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : ι → Submodule ℂ H) (T : τ → Submodule ℂ H) [∀ i, (S i).HasOrthogonalProjection]
    (hSclosed : ∀ i, IsClosed (S i : Set H)) (hSne : ∀ i, S i ≠ ⊥)
    (hSorth : ∀ i j, i ≠ j → ∀ x ∈ S i, ∀ y ∈ S j, ⟪x, y⟫_ℂ = 0)
    (hSspan : (Submodule.span ℂ (⋃ i, (S i : Set H))).topologicalClosure = ⊤)
    (hTfin : ∀ t, FiniteDimensional ℂ (T t))
    (hTspan : (Submodule.span ℂ (⋃ t, (T t : Set H))).topologicalClosure = ⊤)
    (hST : ∀ i t v, v ∈ T t → (S i).starProjection v ∈ T t)
    (Z : Type u) [CommRing Z] [Algebra ℂ Z]
    [Module Z (Submodule.span ℂ (⋃ t, (T t : Set H)))]
    [IsScalarTower ℂ Z (Submodule.span ℂ (⋃ t, (T t : Set H)))]
    (χ : ι → Z →ₐ[ℂ] ℂ)
    (hχ : ∀ i z (v : Submodule.span ℂ (⋃ t, (T t : Set H))), (v : H) ∈ S i → z • v = χ i z • v) :
    let HK : Submodule ℂ H := Submodule.span ℂ (⋃ t, (T t : Set H))
    (∀ t, {i : ι | T t ⊓ S i ≠ ⊥}.Finite) ∧
      ∃ A : Submodule ℂ H,
        (∀ v : H, v ∈ A ↔ ∃ hv : v ∈ HK,
          Module.Finite ℂ (Submodule.span ℂ (Set.range fun z : Z => (z • (⟨v, hv⟩ : HK) : HK)))) ∧
        A = HK ∧ (∀ i, S i ⊓ A = S i ⊓ HK) ∧
        DirectSum.IsInternal (fun i => (S i ⊓ A).comap A.subtype) ∧
        (∀ i, (S i ⊓ A).topologicalClosure = S i) ∧
        (∀ i j, (S i ⊓ A).topologicalClosure = S j ↔ i = j) ∧
        (∀ (D : ι → Submodule ℂ H), (∀ i, D i ≤ HK) →
          (∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, ⟪x, y⟫_ℂ = 0) →
          DirectSum.IsInternal (fun i => (D i).comap HK.subtype) →
          (∀ i j, i ≠ j → ∀ x ∈ (D i).topologicalClosure, ∀ y ∈ (D j).topologicalClosure, ⟪x, y⟫_ℂ = 0) ∧
          (Submodule.span ℂ (⋃ i, ((D i).topologicalClosure : Set H))).topologicalClosure = ⊤ ∧
          (∀ i, (D i).topologicalClosure ⊓ HK = D i)) := by
  classical
  let HK : Submodule ℂ H := Submodule.span ℂ (⋃ t, (T t : Set H))
  have hfin : ∀ t, {i : ι | T t ⊓ S i ≠ ⊥}.Finite := by
    intro t
    haveI : FiniteDimensional ℂ (T t) := hTfin t
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank ℂ (T t) + 1)
    have hpick : ∀ i : F, ∃ v : T t, (v : H) ∈ S i.1 ∧ (v : H) ≠ 0 := by
      intro i
      have hne : T t ⊓ S i.1 ≠ ⊥ := hFsub i.2
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨⟨v, hv.1⟩, hv.2, hv0⟩
    choose v hvS hv0 using hpick
    have hli : LinearIndependent ℂ v :=
      linearIndependent_of_pairwise_orth v (fun i h => hv0 i (congrArg Subtype.val h))
        fun i j hij => hSorth i.1 j.1 (fun he => hij (Subtype.ext he)) (v i) (hvS i) (v j) (hvS j)
    have hle := hli.fintype_card_le_finrank
    simp only [Fintype.card_coe, hFcard] at hle
    omega
  have hP_HK : ∀ i v, v ∈ HK → (S i).starProjection v ∈ HK := by
    intro i v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro x hx
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨t, hST i t x ht⟩)
    · simpa using HK.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact HK.add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact HK.smul_mem c hx
  have hsum_T : ∀ t v, v ∈ T t → ∃ s : Finset ι, v = ∑ i ∈ s, (S i).starProjection v := by
    intro t v hv
    let F : Finset ι := (hfin t).toFinset
    refine ⟨F, ?_⟩
    let u : H := ∑ i ∈ F, (S i).starProjection v
    suffices h0 : v - u = 0 from sub_eq_zero.mp h0
    have horth_all : ∀ j : ι, ∀ w ∈ S j, ⟪v - u, w⟫_ℂ = 0 := by
      intro j w hw
      by_cases hj : j ∈ F
      · have hsplit := Finset.add_sum_erase F (fun i => (S i).starProjection v) hj
        have : v - u = (v - (S j).starProjection v) - ∑ i ∈ F.erase j, (S i).starProjection v := by
          dsimp [u]; rw [← hsplit]; abel
        rw [this, inner_sub_left, (S j).starProjection_inner_eq_zero v w hw, zero_sub,
          sum_inner]
        have : ∑ i ∈ F.erase j, ⟪(S i).starProjection v, w⟫_ℂ = 0 :=
          Finset.sum_eq_zero fun i hi =>
            hSorth i j (Finset.ne_of_mem_erase hi) _ ((S i).starProjection_apply_mem v) w hw
        simp [this]
      · have hpj : (S j).starProjection v = 0 := by
          have hbot : T t ⊓ S j = ⊥ := by
            by_contra hne
            exact hj ((hfin t).mem_toFinset.mpr hne)
          have hmem : (S j).starProjection v ∈ T t ⊓ S j :=
            ⟨hST j t v hv, (S j).starProjection_apply_mem v⟩
          rwa [hbot, Submodule.mem_bot] at hmem
        have hvj : ⟪v, w⟫_ℂ = 0 := by
          have := (S j).starProjection_inner_eq_zero v w hw
          rwa [hpj, sub_zero] at this
        rw [inner_sub_left, hvj, zero_sub, sum_inner]
        have : ∑ i ∈ F, ⟪(S i).starProjection v, w⟫_ℂ = 0 :=
          Finset.sum_eq_zero fun i hi =>
            hSorth i j (fun he => hj (he ▸ hi)) _ ((S i).starProjection_apply_mem v) w hw
        simp [this]
    have horth_span : ∀ w ∈ Submodule.span ℂ (⋃ j, (S j : Set H)), ⟪v - u, w⟫_ℂ = 0 := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · intro y hy; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy; exact horth_all j y hj
      · simp
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_right, hx, mul_zero]
    have hcl : IsClosed {w : H | ⟪v - u, w⟫_ℂ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hmem : v - u ∈ (Submodule.span ℂ (⋃ j, (S j : Set H))).topologicalClosure := by
      rw [hSspan]; trivial
    exact inner_self_eq_zero.mp (hcl.closure_subset_iff.mpr horth_span hmem)
  have hsum_HK : ∀ v ∈ HK, ∃ (s : Finset ι) (f : ι → H),
      (∀ i ∈ s, f i ∈ S i ⊓ HK) ∧ v = ∑ i ∈ s, f i := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro x hx
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hx
      obtain ⟨s, hs⟩ := hsum_T t x ht
      refine ⟨s, fun i => (S i).starProjection x,
        fun i _ => ⟨(S i).starProjection_apply_mem x,
          Submodule.subset_span (Set.mem_iUnion.mpr ⟨t, hST i t x ht⟩)⟩, hs⟩
    · exact ⟨∅, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
    · intro x y _ _ hx hy
      obtain ⟨sx, fx, hfx, rfl⟩ := hx
      obtain ⟨sy, fy, hfy, rfl⟩ := hy
      refine ⟨sx ∪ sy, fun i => (if i ∈ sx then fx i else 0) + (if i ∈ sy then fy i else 0), ?_, ?_⟩
      · intro i _
        apply (S i ⊓ HK).add_mem
        · split_ifs with hix; exact hfx i hix; exact (S i ⊓ HK).zero_mem
        · split_ifs with hiy; exact hfy i hiy; exact (S i ⊓ HK).zero_mem
      · rw [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left]
        · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_right]
    · intro c x _ hx
      obtain ⟨s, f, hf, rfl⟩ := hx
      exact ⟨s, fun i => c • f i, fun i hi => (S i ⊓ HK).smul_mem c (hf i hi),
        by rw [Finset.smul_sum]⟩
  have hZfin_HK : ∀ v (hv : v ∈ HK),
      Module.Finite ℂ (Submodule.span ℂ (Set.range fun z : Z => (z • (⟨v, hv⟩ : HK) : HK))) := by
    intro v hv
    obtain ⟨s, f, hf, hveq⟩ := hsum_HK v hv
    let Ffin : Finset HK := s.attach.image fun i => (⟨f i.1, (hf i.1 i.2).2⟩ : HK)
    let W : Submodule ℂ HK := Submodule.span ℂ (Ffin : Set HK)
    have hle : Submodule.span ℂ (Set.range fun z : Z => (z • (⟨v, hv⟩ : HK) : HK)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      have hvsub : (⟨v, hv⟩ : HK) = ∑ i ∈ s.attach, (⟨f i.1, (hf i.1 i.2).2⟩ : HK) := by
        ext; simpa [Finset.sum_attach] using hveq
      change z • (⟨v, hv⟩ : HK) ∈ W
      rw [hvsub, Finset.smul_sum]
      apply W.sum_mem
      intro i _
      rw [hχ i.1 z ⟨f i.1, (hf i.1 i.2).2⟩ (hf i.1 i.2).1]
      exact W.smul_mem (χ i.1 z) (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ (Finset.mem_attach _ i))))
    haveI : Module.Finite ℂ W := Module.Finite.span_of_finite ℂ Ffin.finite_toSet
    exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  let A : Submodule ℂ H :=
    { carrier := {v : H | ∃ hv : v ∈ HK,
        Module.Finite ℂ (Submodule.span ℂ (Set.range fun z : Z => (z • (⟨v, hv⟩ : HK) : HK)))}
      zero_mem' := ⟨HK.zero_mem, hZfin_HK 0 HK.zero_mem⟩
      add_mem' := fun ⟨hu, _⟩ ⟨hv, _⟩ => ⟨HK.add_mem hu hv, hZfin_HK _ (HK.add_mem hu hv)⟩
      smul_mem' := fun c _ ⟨hv, _⟩ => ⟨HK.smul_mem c hv, hZfin_HK _ (HK.smul_mem c hv)⟩ }
  have hA_eq : A = HK := by
    ext v
    exact ⟨fun hv => hv.1, fun hv => ⟨hv, hZfin_HK v hv⟩⟩
  have hSA_eq : ∀ i, S i ⊓ A = S i ⊓ HK := fun i => by rw [hA_eq]
  have hInt : DirectSum.IsInternal (fun i => (S i ⊓ A).comap A.subtype) := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]
      intro i
      rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      constructor
      · rintro ⟨hxi, hxrest⟩
        let Q : Submodule ℂ A :=
          { carrier := {y : A | ⟪(x : H), (y : H)⟫_ℂ = 0}
            zero_mem' := by simp
            add_mem' := fun ha hb => by change ⟪_, _⟫_ℂ = 0; rw [Submodule.coe_add, inner_add_right, ha, hb, add_zero]
            smul_mem' := fun c _ ha => by change ⟪_, _⟫_ℂ = 0; rw [SetLike.val_smul, inner_smul_right, ha, mul_zero] }
        have hleQ : (⨆ j, ⨆ (_ : j ≠ i), (S j ⊓ A).comap A.subtype) ≤ Q :=
          iSup_le fun j => iSup_le fun hji y hy =>
            hSorth i j hji.symm (x : H) hxi.1 (y : H) hy.1
        exact Subtype.ext (inner_self_eq_zero.mp (hleQ hxrest))
      · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · rw [eq_top_iff]
      intro x _
      obtain ⟨s, f, hf, hxeq⟩ := hsum_HK x.1 (hA_eq ▸ x.2)
      have hmem_i : ∀ (i : ι) (hi : i ∈ s),
          (⟨f i, hA_eq.symm ▸ (hf i hi).2⟩ : A) ∈ (S i ⊓ A).comap A.subtype :=
        fun i hi => ⟨(hf i hi).1, by change f i ∈ A; rw [hA_eq]; exact (hf i hi).2⟩
      have hx' : x = ∑ i ∈ s.attach, (⟨f i.1, hA_eq.symm ▸ (hf i.1 i.2).2⟩ : A) := by
        apply Subtype.ext; simpa [Finset.sum_attach] using hxeq
      rw [hx']
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.mem_iSup_of_mem i.1 (hmem_i i.1 i.2)
  have hcl : ∀ i, (S i ⊓ A).topologicalClosure = S i := by
    intro i
    apply le_antisymm
    · rw [hSA_eq]
      exact Submodule.topologicalClosure_minimal (S i ⊓ HK) inf_le_left (hSclosed i)
    · intro v hv
      change v ∈ closure ((S i ⊓ A : Submodule ℂ H) : Set H)
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hvcl : v ∈ closure (HK : Set H) := by
        change v ∈ HK.topologicalClosure
        rw [hTspan]; trivial
      obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hvcl ε hε
      refine ⟨(S i).starProjection w, ⟨(S i).starProjection_apply_mem w, ?_⟩, ?_⟩
      · rw [hA_eq]; exact hP_HK i w hw
      rw [dist_comm, dist_eq_norm]
      have hpv : (S i).starProjection v = v := (S i).starProjection_eq_self_iff.mpr hv
      calc ‖(S i).starProjection w - v‖
          = ‖(S i).starProjection (w - v)‖ := by rw [map_sub, hpv]
        _ ≤ ‖w - v‖ := (S i).norm_starProjection_apply_le (w - v)
        _ < ε := by rwa [dist_comm, dist_eq_norm] at hdist
  have huniq : ∀ i j, (S i ⊓ A).topologicalClosure = S j ↔ i = j := by
    intro i j
    rw [hcl i]
    constructor
    · intro hij
      by_contra hne
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hSne i)
      exact hv0 (inner_self_eq_zero.mp (hSorth i j hne v hv v (hij ▸ hv)))
    · rintro rfl; rfl
  have hconv : ∀ (D : ι → Submodule ℂ H), (∀ i, D i ≤ HK) →
      (∀ i j, i ≠ j → ∀ x ∈ D i, ∀ y ∈ D j, ⟪x, y⟫_ℂ = 0) →
      DirectSum.IsInternal (fun i => (D i).comap HK.subtype) →
      (∀ i j, i ≠ j → ∀ x ∈ (D i).topologicalClosure, ∀ y ∈ (D j).topologicalClosure, ⟪x, y⟫_ℂ = 0) ∧
      (Submodule.span ℂ (⋃ i, ((D i).topologicalClosure : Set H))).topologicalClosure = ⊤ ∧
      (∀ i, (D i).topologicalClosure ⊓ HK = D i) := by
    intro D hDle hDorth hDint
    have hcl_orth := fun i j hij => inner_closure_orth (hDorth i j hij)
    refine ⟨hcl_orth, ?_, ?_⟩
    · have hHK_le : HK ≤ Submodule.span ℂ (⋃ i, ((D i).topologicalClosure : Set H)) := by
        intro v hv
        have htop := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp hDint |>.2
        have hvtop : (⟨v, hv⟩ : HK) ∈ ⨆ i, (D i).comap HK.subtype := by rw [htop]; trivial
        have hle' : (⨆ i, (D i).comap HK.subtype) ≤
            (Submodule.span ℂ (⋃ i, ((D i).topologicalClosure : Set H))).comap HK.subtype :=
          iSup_le fun i x hx =>
            Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, Submodule.le_topologicalClosure (D i) hx⟩)
        exact hle' hvtop
      rw [eq_top_iff, ← hTspan]
      exact Submodule.topologicalClosure_mono hHK_le
    · intro i
      apply le_antisymm
      · rintro v ⟨hvcl, hvHK⟩
        obtain ⟨d, hd⟩ := hDint.2 ⟨v, hvHK⟩
        have hsum : v = ∑ j ∈ d.support, ((d j : HK) : H) := by
          have := congrArg Subtype.val hd
          rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum] at this
          simpa using this.symm
        have hvan : ∀ j ∈ d.support, j ≠ i → ((d j : HK) : H) = 0 := by
          intro j hj hji
          have h0 : ⟪((d j : HK) : H), v⟫_ℂ = 0 :=
            hcl_orth j i hji _ (Submodule.le_topologicalClosure (D j) (d j).2) v hvcl
          have hsum_inner : ⟪((d j : HK) : H), ∑ k ∈ d.support, ((d k : HK) : H)⟫_ℂ =
              ∑ k ∈ d.support, ⟪((d j : HK) : H), ((d k : HK) : H)⟫_ℂ := inner_sum _ _ _
          rw [hsum, hsum_inner] at h0
          rw [Finset.sum_eq_single_of_mem (f := fun k => ⟪((d j : HK) : H), ((d k : HK) : H)⟫_ℂ)
            j hj (fun k _ hkj => hDorth j k hkj.symm _ (d j).2 _ (d k).2)] at h0
          exact inner_self_eq_zero.mp h0
        rw [hsum]
        by_cases hi : i ∈ d.support
        · rw [Finset.sum_eq_single i (fun j hj hji => hvan j hj hji) (fun h => absurd hi h)]
          exact (d i).2
        · rw [Finset.sum_eq_zero (fun j hj => hvan j hj (fun he => hi (he ▸ hj)))]
          exact (D i).zero_mem
      · exact le_inf (Submodule.le_topologicalClosure (D i)) (hDle i)
  exact ⟨hfin, A, fun _ => Iff.rfl, hA_eq, hSA_eq, hInt, hcl, huniq, hconv⟩

private lemma equivariant_part {K H : Type u} [Group K] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (ρ : K →* (H ≃ₗᵢ[ℂ] H))
    (S : Submodule ℂ H) [S.HasOrthogonalProjection] (hS : ∀ k v, v ∈ S → ρ k v ∈ S) :
    (∀ k v, S.starProjection (ρ k v) = ρ k (S.starProjection v)) ∧
      (∀ (W : Submodule ℂ H) (hW : ∀ k v, v ∈ W → ρ k v ∈ W),
        (∀ U : Submodule ℂ H, U ≤ W → (∀ k v, v ∈ U → ρ k v ∈ U) → U = ⊥ ∨ U = W) →
        W.map S.starProjection.toLinearMap = ⊥ ∨
          ∃ e : W ≃ₗ[ℂ] W.map S.starProjection.toLinearMap,
            ∀ k (w : W), (e ⟨ρ k w, hW k w w.2⟩ : H) = ρ k (e w)) := by
  have hcomm : ∀ k v, S.starProjection (ρ k v) = ρ k (S.starProjection v) := by
    intro k v
    refine S.eq_starProjection_of_mem_of_inner_eq_zero (hS k _ (S.starProjection_apply_mem v)) ?_
    intro w hw
    have hw' : ρ k⁻¹ w ∈ S := hS k⁻¹ w hw
    have hmap : ρ k (ρ k⁻¹ w) = w := by
      change (ρ k * ρ k⁻¹) w = w
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [← map_sub, ← hmap, (ρ k).inner_map_map]
    exact S.starProjection_inner_eq_zero v (ρ k⁻¹ w) hw'
  refine ⟨hcomm, fun W hW hirr => ?_⟩
  let P : H →ₗ[ℂ] H := S.starProjection.toLinearMap
  let U : Submodule ℂ H := W ⊓ LinearMap.ker P
  have hUinv : ∀ k v, v ∈ U → ρ k v ∈ U := fun k v ⟨hvW, hvP⟩ =>
    ⟨hW k v hvW, by change P (ρ k v) = 0; rw [show P (ρ k v) = ρ k (P v) from hcomm k v, hvP, map_zero]⟩
  rcases hirr U inf_le_left hUinv with hbot | htop
  · right
    let f : W →ₗ[ℂ] W.map P :=
      { toFun := fun w => ⟨P w.1, ⟨w.1, w.2, rfl⟩⟩
        map_add' := fun x y => by ext; simp [map_add]
        map_smul' := fun c x => by ext; simp [map_smul] }
    have hbij : Function.Bijective f := by
      constructor
      · intro x y hxy
        have hsub : P (x.1 - y.1) = 0 := by
          have := congrArg Subtype.val hxy
          dsimp [f] at this
          rw [map_sub, this, sub_self]
        have hmem : x.1 - y.1 ∈ U := ⟨W.sub_mem x.2 y.2, hsub⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact Subtype.ext (sub_eq_zero.mp hmem)
      · rintro ⟨y, x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    exact ⟨LinearEquiv.ofBijective f hbij, fun k w => hcomm k w.1⟩
  · left
    rw [eq_bot_iff]
    rintro y ⟨x, hx, rfl⟩
    have hxU : x ∈ U := htop.symm ▸ hx
    exact hxU.2

end Positive

end MO439669Proof

theorem OMA.solution : type_of% @OMA.S_mo_439669.main :=
  ⟨MO439669Proof.counterexample,
    fun H _ _ _ S T _ hScl hSne hSorth hSspan hTfin hTspan hST Z _ _ _ _ χ hχ =>
      MO439669Proof.positive_decomp H S T hScl hSne hSorth hSspan hTfin hTspan hST Z χ hχ,
    fun ρ S _ hS => MO439669Proof.equivariant_part ρ S hS⟩
