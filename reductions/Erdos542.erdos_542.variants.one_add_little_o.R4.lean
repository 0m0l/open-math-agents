import FormalConjectures.ErdosProblems.«542»

/-!
# Reduction of Erdős Problem 542 (asymptotic `1 + o(1)` form)

Reduces the asymptotic reciprocal-sum bound for LCM-free subsets of `{1, …, n}` to four
self-contained analytic and combinatorial number theory hypotheses via a divisibility-chain
weighted dual inequality and a mod-210 six-bin prime-threshold tail drive.
-/

namespace OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R4

open scoped Classical

/-- Hypothesis 1: explicit Chebyshev bounds for the summatory von Mangoldt function,
explicit Mertens ratio and absolute bounds for the prime-complement product, and the
three global Mertens-product inequalities governing the elementary linear sieve. -/
def H1 : Prop :=
  let psi : ℝ → ℝ := fun x ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
  let mD : ℝ → ℝ := fun x ↦ ∏ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))
  let mM : ℝ → ℝ := fun x ↦ Real.exp Real.eulerMascheroniConstant * mD x * Real.log x
  let mTier : ℝ → ℝ → Prop := fun X E ↦
    (∀ y x : ℝ, X ≤ y → y ≤ x →
      |Real.log ((mD x * Real.log x) / (mD y * Real.log y))| ≤ E / Real.log y) ∧
    (∀ y : ℝ, X ≤ y →
      |Real.log (mD y * Real.log y) + Real.eulerMascheroniConstant| ≤ E / Real.log y)
  (∀ x : ℝ, 31250000 ≤ x → (9849 / 10000 : ℝ) * x ≤ psi x ∧ psi x ≤ (10123 / 10000 : ℝ) * x) ∧
  (∀ x : ℝ, (10 : ℝ) ^ 14 ≤ x → (9871 / 10000 : ℝ) * x ≤ psi x ∧ psi x ≤ (10104 / 10000 : ℝ) * x) ∧
  mTier 125000000 (23 / 100) ∧
  mTier 4000000000000000 (19 / 100) ∧
  (∀ p : ℕ, p.Prime → 3 ≤ p → mM (p : ℝ) < 1032 / 1000) ∧
  (∀ w : ℝ, 61 < w → 385 / 100 < 4 * mM w) ∧
  (∀ z : ℕ, 6 ≤ z → 84 / 100 < mM (z : ℝ))

/-- Hypothesis 2: elementary Mertens linear-sieve exponential tail bound for dyadic-squared
rough-integer reciprocal sums from the global and threshold Mertens product estimates. -/
def H2 : Prop :=
  let mD : ℝ → ℝ := fun x ↦ ∏ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))
  let mM : ℝ → ℝ := fun x ↦ Real.exp Real.eulerMascheroniConstant * mD x * Real.log x
  let winU : ℕ → ℝ → ℝ := fun P x ↦
    ∑ u ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun u : ℕ ↦ P ≤ u.minFac ∧ x < 4 * (u : ℝ)), 1 / (u : ℝ)
  let R1 : ℝ := Real.log (125000000 : ℝ)
  (∀ p : ℕ, p.Prime → 3 ≤ p → mM (p : ℝ) < 1032 / 1000) →
  (∀ w : ℝ, 61 < w → 385 / 100 < 4 * mM w) →
  (∀ z : ℕ, 6 ≤ z → 84 / 100 < mM (z : ℝ)) →
  (∀ y x : ℝ, 125000000 ≤ y → y ≤ x →
    |Real.log ((mD x * Real.log x) / (mD y * Real.log y))| ≤ (23 / 100 : ℝ) / Real.log y) →
  (∀ y : ℝ, 125000000 ≤ y →
    |Real.log (mD y * Real.log y) + Real.eulerMascheroniConstant| ≤ (23 / 100 : ℝ) / Real.log y) →
  ∀ P : ℕ, 125000000 ≤ P →
  ∀ s : ℝ, 6 * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹ ≤ s →
    winU P ((P : ℝ) ^ s) / (mD (P : ℝ) * Real.log 4) - 1 ≤
      1070 * Real.exp (-(9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) * s)

/-- Hypothesis 3: existence of finite-support nonnegative five-level mod-210 base dual
weights satisfying global dual feasibility, six-bin headroom at quotients 2 through 7,
objective excess in the target window, and explicit harmonic total-variation decay. -/
def H3 : Prop :=
  let beta4 : ℕ → ℕ := fun u ↦
    if Nat.gcd u 210 = 1 then 4 else if Nat.gcd u 30 = 1 then 3
    else if Nat.gcd u 6 = 1 then 2 else if Nat.gcd u 2 = 1 then 1 else 0
  let alphaNum : ℕ → ℕ := fun j ↦
    if j = 0 then 105 else if j = 1 then 35 else if j = 2 then 14
    else if j = 3 then 8 else 48
  let dualA : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ := fun W k b ↦
    ∑ u ∈ Finset.Icc 2 (b / 2), W (min k (beta4 u)) (b / u) / (u : ℝ)
  let lam4 : (ℕ → ℕ → ℝ) → ℕ → ℝ := fun W B₀ ↦
    ∑ j ∈ Finset.range 5, ((alphaNum j : ℝ) / 210) *
      ∑ q ∈ Finset.Icc 2 B₀, W j q * Real.log (((q : ℝ) + 1) / (q : ℝ))
  ∃ (B₀ : ℕ) (W : ℕ → ℕ → ℝ),
    7 ≤ B₀ ∧
    (∀ j < 5, ∀ q : ℕ, 0 ≤ W j q) ∧
    (∀ j < 5, ∀ q : ℕ, q < 2 ∨ B₀ < q → W j q = 0) ∧
    (∀ k < 5, ∀ b : ℕ, 2 ≤ b → 1 ≤ W k b + dualA W k b) ∧
    (∀ q ∈ Finset.Icc 2 7, (11 / 512 : ℝ) ≤ W 4 q ∧ 1 + 11 / 512 ≤ W 4 q + dualA W 4 q) ∧
    3145 / 10000000 < lam4 W B₀ - 1 ∧ lam4 W B₀ - 1 < 3155 / 10000000 ∧
    (∀ b : ℕ, 250000000 ≤ b → |dualA W 4 b - lam4 W B₀| ≤ 8500 / (b : ℝ))

/-- Hypothesis 4: existence of a monotone decaying tail-drive envelope closing the six-bin
headroom budget and all large-cofactor rough-window excess inequalities from the explicit
Chebyshev, Mertens, and linear-sieve bounds. -/
def H4 : Prop :=
  let psi : ℝ → ℝ := fun x ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n
  let mD : ℝ → ℝ := fun x ↦ ∏ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))
  let mTier : ℝ → ℝ → Prop := fun X E ↦
    (∀ y x : ℝ, X ≤ y → y ≤ x →
      |Real.log ((mD x * Real.log x) / (mD y * Real.log y))| ≤ E / Real.log y) ∧
    (∀ y : ℝ, X ≤ y →
      |Real.log (mD y * Real.log y) + Real.eulerMascheroniConstant| ≤ E / Real.log y)
  let winU : ℕ → ℝ → ℝ := fun P x ↦
    ∑ u ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun u : ℕ ↦ P ≤ u.minFac ∧ x < 4 * (u : ℝ)), 1 / (u : ℝ)
  let R1 : ℝ := Real.log (125000000 : ℝ)
  let tP : ℕ → ℕ := fun ℓ ↦ ⌈Real.exp (R1 * Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)))⌉₊
  let tL : ℕ → ℕ := fun b ↦ ((Finset.Icc 1 (b / 2)).filter (fun ℓ ↦ tP ℓ ≤ b / 2)).sup id
  (∀ x : ℝ, 31250000 ≤ x → (9849 / 10000 : ℝ) * x ≤ psi x ∧ psi x ≤ (10123 / 10000 : ℝ) * x) →
  (∀ x : ℝ, (10 : ℝ) ^ 14 ≤ x → (9871 / 10000 : ℝ) * x ≤ psi x ∧ psi x ≤ (10104 / 10000 : ℝ) * x) →
  mTier 125000000 (23 / 100) →
  mTier 4000000000000000 (19 / 100) →
  (∀ P : ℕ, 125000000 ≤ P → ∀ s : ℝ, 6 * (1 + 1 / ((125000000 : ℝ) * R1))⁻¹ ≤ s →
    winU P ((P : ℝ) ^ s) / (mD (P : ℝ) * Real.log 4) - 1 ≤
      1070 * Real.exp (-(9 / 5 : ℝ) * Real.exp (-(23 / 100 : ℝ) / R1) * s)) →
  ∀ ε₀ : ℝ, 3145 / 10000000 < ε₀ → ε₀ < 3155 / 10000000 →
  ∃ Z : ℕ → ℝ, Z 0 = 1 ∧ (∀ m : ℕ, 0 < Z m) ∧ (∀ m : ℕ, Z (m + 1) ≤ Z m) ∧
    Filter.Tendsto Z Filter.atTop (nhds 0) ∧
    (∀ N : ℕ, 1 ≤ N →
      ∑ ℓ ∈ Finset.Icc 1 N, ε₀ * (Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4) ≤ 11 / 512) ∧
    (∀ b : ℕ, 250000000 ≤ b →
      8500 / (b : ℝ) + ∑ ℓ ∈ Finset.Icc 1 (tL b),
        ε₀ * (Z (ℓ - 1) - Z ℓ) *
          max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
        ε₀ * Z (tL b))

section
open Finset Filter

private lemma ap_harmonic_le {x : ℝ} (hx : 0 < x) {M : ℕ} (hM : 1 ≤ M) (r : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ∑ m ∈ (Icc 1 ⌊x / (q : ℝ)⌋₊).filter (fun m : ℕ ↦ x / ((q : ℝ) + 1) < (m : ℝ) ∧ m % M = r % M),
      (1 : ℝ) / (m : ℝ) ≤
      (1 / (M : ℝ)) * Real.log (((q : ℝ) + 1) / (q : ℝ)) + ((q : ℝ) + 1) / x := by
  set L : ℝ := x / ((q : ℝ) + 1)
  set U : ℝ := x / (q : ℝ)
  set S : Finset ℕ := (Icc 1 ⌊U⌋₊).filter (fun m : ℕ ↦ L < (m : ℝ) ∧ m % M = r % M)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hL_pos : 0 < L := by positivity
  have hLU : L < U := div_lt_div_of_pos_left hx hq_pos (by linarith)
  have hlog_pos : 0 < Real.log (((q : ℝ) + 1) / (q : ℝ)) :=
    Real.log_pos (by rw [one_lt_div hq_pos]; linarith)
  rcases S.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, sum_empty]; positivity
  · let m₁ : ℕ := S.min' hne
    let mₜ : ℕ := S.max' hne
    have hm₁_mem : m₁ ∈ S := min'_mem S hne
    have hmₜ_mem : mₜ ∈ S := max'_mem S hne
    have hm₁_L : L < (m₁ : ℝ) := (mem_filter.mp hm₁_mem).2.1
    have hmₜ_U : (mₜ : ℝ) ≤ U :=
      (Nat.le_floor_iff (by positivity)).mp (mem_Icc.mp (mem_filter.mp hmₜ_mem).1).2
    have hm₁_pos : 0 < (m₁ : ℝ) := lt_trans hL_pos hm₁_L
    have hm₁_first : (1 : ℝ) / (m₁ : ℝ) ≤ ((q : ℝ) + 1) / x := by
      have : (1 : ℝ) / (m₁ : ℝ) ≤ 1 / L := one_div_le_one_div_of_le hL_pos hm₁_L.le
      simpa only [L, one_div_div] using this
    rw [← add_sum_erase S _ hm₁_mem]
    have hstep_int : ∀ k : ℕ, 1 ≤ k →
        (1 : ℝ) / ((m₁ : ℝ) + (k : ℝ) * (M : ℝ)) ≤
          (1 / (M : ℝ)) * (Real.log ((m₁ : ℝ) + (k : ℝ) * (M : ℝ)) -
            Real.log ((m₁ : ℝ) + ((k - 1 : ℕ) : ℝ) * (M : ℝ))) := by
      intro k hk
      set a : ℝ := (m₁ : ℝ) + ((k - 1 : ℕ) : ℝ) * (M : ℝ)
      set b : ℝ := (m₁ : ℝ) + (k : ℝ) * (M : ℝ)
      have ha_pos : 0 < a := by positivity
      have hb_pos : 0 < b := by positivity
      have hba : b - a = (M : ℝ) := by
        simp only [a, b, Nat.cast_sub hk]; ring
      have h1 : (M : ℝ) / b ≤ Real.log (b / a) := by
        have hsub := Real.log_le_sub_one_of_pos (div_pos ha_pos hb_pos)
        rw [Real.log_div ha_pos.ne' hb_pos.ne'] at hsub
        rw [Real.log_div hb_pos.ne' ha_pos.ne']
        have : 1 - a / b = (M : ℝ) / b := by field_simp; linarith
        linarith
      rw [Real.log_div hb_pos.ne' ha_pos.ne'] at h1
      rw [one_div_mul_eq_div, le_div_iff₀ hM_pos]
      have : (1 : ℝ) / b * (M : ℝ) = (M : ℝ) / b := one_div_mul_eq_div b (M : ℝ)
      linarith
    let K : ℕ := (mₜ - m₁) / M
    have hsub_erase : S.erase m₁ ⊆ (Icc 1 K).image (fun k ↦ m₁ + k * M) := by
      intro m hm
      obtain ⟨hne1, hmS⟩ := mem_erase.mp hm
      have hgt : m₁ < m := lt_of_le_of_ne (min'_le S m hmS) hne1.symm
      have hle : m ≤ mₜ := le_max' S m hmS
      have hmod : m % M = m₁ % M :=
        (mem_filter.mp hmS).2.2.trans (mem_filter.mp hm₁_mem).2.2.symm
      have hdvd : M ∣ m - m₁ := by
        have h1 := Nat.div_add_mod m M
        have h2 := Nat.div_add_mod m₁ M
        refine ⟨m / M - m₁ / M, ?_⟩
        rw [Nat.mul_sub_left_distrib]; omega
      obtain ⟨k, hk_eq⟩ := hdvd
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hp
        · simp at hk_eq; omega
        · exact hp
      have hkK : k ≤ K := by
        have : k * M ≤ mₜ - m₁ := by rw [mul_comm, ← hk_eq]; omega
        exact (Nat.le_div_iff_mul_le hM).mpr this
      exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk1, hkK⟩, by rw [mul_comm]; omega⟩
    have hinj : Function.Injective (fun k : ℕ ↦ m₁ + k * M) := fun k₁ k₂ h ↦
      Nat.eq_of_mul_eq_mul_right hM (Nat.add_left_cancel h)
    have htele : ∀ n : ℕ, ∑ k ∈ Icc 1 n,
        (Real.log ((m₁ : ℝ) + (k : ℝ) * (M : ℝ)) -
          Real.log ((m₁ : ℝ) + ((k - 1 : ℕ) : ℝ) * (M : ℝ))) =
        Real.log ((m₁ : ℝ) + (n : ℝ) * (M : ℝ)) - Real.log (m₁ : ℝ) := by
      intro n; induction n with
      | zero => simp
      | succ j ih =>
        have hsp : Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hsp, sum_insert (by simp), ih, Nat.add_sub_cancel]; push_cast; ring
    have htail : ∑ m ∈ S.erase m₁, (1 : ℝ) / (m : ℝ) ≤
        (1 / (M : ℝ)) * Real.log (((q : ℝ) + 1) / (q : ℝ)) := by
      calc
        ∑ m ∈ S.erase m₁, (1 : ℝ) / (m : ℝ)
          ≤ ∑ m ∈ (Icc 1 K).image (fun k ↦ m₁ + k * M), (1 : ℝ) / (m : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub_erase fun _ _ _ ↦ by positivity
        _ = ∑ k ∈ Icc 1 K, (1 : ℝ) / ((m₁ : ℝ) + (k : ℝ) * (M : ℝ)) := by
            rw [sum_image fun a _ b _ h ↦ hinj h]
            refine sum_congr rfl fun k _ ↦ by push_cast; rfl
        _ ≤ ∑ k ∈ Icc 1 K, (1 / (M : ℝ)) *
              (Real.log ((m₁ : ℝ) + (k : ℝ) * (M : ℝ)) -
                Real.log ((m₁ : ℝ) + ((k - 1 : ℕ) : ℝ) * (M : ℝ))) :=
            sum_le_sum fun k hk ↦ hstep_int k (mem_Icc.mp hk).1
        _ = (1 / (M : ℝ)) * (Real.log ((m₁ : ℝ) + (K : ℝ) * (M : ℝ)) - Real.log (m₁ : ℝ)) := by
            rw [← mul_sum, htele K]
        _ ≤ (1 / (M : ℝ)) * (Real.log U - Real.log L) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have htop : (m₁ : ℝ) + (K : ℝ) * (M : ℝ) ≤ (mₜ : ℝ) := by
              have hle_m : m₁ ≤ mₜ := min'_le S mₜ hmₜ_mem
              have hnat : m₁ + K * M ≤ mₜ := by
                have := Nat.div_mul_le_self (mₜ - m₁) M
                dsimp only [K]; omega
              exact_mod_cast hnat
            have hl1 : Real.log ((m₁ : ℝ) + (K : ℝ) * (M : ℝ)) ≤ Real.log U :=
              Real.log_le_log (by positivity) (htop.trans hmₜ_U)
            have hl2 : Real.log L ≤ Real.log (m₁ : ℝ) := Real.log_le_log hL_pos hm₁_L.le
            linarith
        _ = (1 / (M : ℝ)) * Real.log (((q : ℝ) + 1) / (q : ℝ)) := by
            congr 1
            rw [← Real.log_div (lt_trans hL_pos hLU).ne' hL_pos.ne']
            congr 1; simp only [L, U]; field_simp
    linarith


private lemma chainBeta_spec {L : ℕ} {piC cBeta : ℕ → ℕ}
    (hcB : ∀ m, cBeta m = ((Icc 0 L).filter fun k ↦ Nat.Coprime m (piC k)).sup id)
    (hpiC0 : piC 0 = 1) (hdvd : ∀ k < L, piC k ∣ piC (k + 1)) (m : ℕ) :
    cBeta m ≤ L ∧ ∀ k ≤ L, k ≤ cBeta m ↔ Nat.Coprime m (piC k) := by
  rw [hcB m]
  have hdvd_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L) : piC i ∣ piC j := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    induction d with
    | zero => exact dvd_rfl
    | succ t ih => exact (ih (by omega)).trans (hdvd (i + t) (by omega))
  set F := (Icc 0 L).filter fun k ↦ Nat.Coprime m (piC k)
  have h0F : 0 ∈ F := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, Nat.zero_le L⟩, by simp [hpiC0]⟩
  have hle : F.sup id ≤ L := Finset.sup_le fun k hk ↦ (mem_Icc.mp (mem_filter.mp hk).1).2
  have hmem : F.sup id ∈ F := by
    obtain ⟨b, hb, hsup⟩ := exists_mem_eq_sup F ⟨0, h0F⟩ id
    simpa only [id] using hsup.symm ▸ hb
  have hcop_top : Nat.Coprime m (piC (F.sup id)) := (mem_filter.mp hmem).2
  refine ⟨hle, fun k hk ↦ ⟨fun hkb ↦ ?_, fun hck ↦ le_sup (f := id)
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le k, hk⟩, hck⟩)⟩⟩
  exact hcop_top.coprime_dvd_right (hdvd_le hkb hle)

private lemma chainBeta_mul {L : ℕ} {piC cBeta : ℕ → ℕ}
    (hcB : ∀ m, cBeta m = ((Icc 0 L).filter fun k ↦ Nat.Coprime m (piC k)).sup id)
    (hpiC0 : piC 0 = 1) (hdvd : ∀ k < L, piC k ∣ piC (k + 1)) (a u : ℕ) :
    cBeta (a * u) = Nat.min (cBeta a) (cBeta u) := by
  obtain ⟨haL, ha⟩ := chainBeta_spec hcB hpiC0 hdvd a
  obtain ⟨huL, hu⟩ := chainBeta_spec hcB hpiC0 hdvd u
  obtain ⟨hauL, hau⟩ := chainBeta_spec hcB hpiC0 hdvd (a * u)
  refine le_antisymm ?_ ?_
  · exact le_min ((ha _ hauL).mpr ((Nat.coprime_mul_iff_left.mp ((hau _ hauL).mp le_rfl)).1))
      ((hu _ hauL).mpr ((Nat.coprime_mul_iff_left.mp ((hau _ hauL).mp le_rfl)).2))
  · have hmL : Nat.min (cBeta a) (cBeta u) ≤ L := (min_le_left _ _).trans haL
    exact (hau _ hmL).mpr (Nat.coprime_mul_iff_left.mpr
      ⟨(ha _ hmL).mp (min_le_left _ _), (hu _ hmL).mp (min_le_right _ _)⟩)

private lemma chainBeta_mod {L : ℕ} {piC cBeta : ℕ → ℕ}
    (hcB : ∀ m, cBeta m = ((Icc 0 L).filter fun k ↦ Nat.Coprime m (piC k)).sup id)
    (_hpiC0 : piC 0 = 1) (hdvd : ∀ k < L, piC k ∣ piC (k + 1)) (m : ℕ) :
    cBeta m = cBeta (m % piC L) := by
  have hdvd_L : ∀ {k j : ℕ}, k ≤ j → j ≤ L → piC k ∣ piC j := by
    intro k j hkj hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    clear hkj
    induction d with
    | zero => exact dvd_rfl
    | succ t ih => exact (ih (by omega)).trans (hdvd (k + t) (by omega))
  rw [hcB m, hcB (m % piC L)]
  congr 1; ext k
  simp only [mem_filter, mem_Icc, and_congr_right_iff]
  rintro ⟨_, hk⟩
  have hmod : m % piC L % piC k = m % piC k := Nat.mod_mod_of_dvd m (hdvd_L hk le_rfl)
  simp only [Nat.Coprime]
  rw [Nat.gcd_comm m (piC k), Nat.gcd_comm (m % piC L) (piC k),
    Nat.gcd_rec (piC k) m, Nat.gcd_rec (piC k) (m % piC L), hmod]

private lemma divisibility_chain_dual {L : ℕ} {piC cBeta : ℕ → ℕ} {cAlpha : ℕ → ℝ}
    (hcB : ∀ m, cBeta m = ((Icc 0 L).filter fun k ↦ Nat.Coprime m (piC k)).sup id)
    (hcA : ∀ j, cAlpha j = (((Icc 1 (piC L)).filter fun r ↦ cBeta r = j).card : ℝ) / (piC L : ℝ))
    (hpiC0 : piC 0 = 1)
    (hpiC_pos : 1 ≤ piC L) (hdvd : ∀ k < L, piC k ∣ piC (k + 1))
    {B₀ : ℕ} (W : ℕ → ℕ → ℝ)
    (hW_nn : ∀ j ≤ L, ∀ q : ℕ, 0 ≤ W j q)
    (hW_supp : ∀ j ≤ L, ∀ q : ℕ, q < 2 ∨ B₀ < q → W j q = 0)
    (hdual : ∀ k ≤ L, ∀ b : ℕ, 2 ≤ b →
      1 ≤ W k b + ∑ u ∈ Icc 2 (b / 2), W (Nat.min k (cBeta u)) (b / u) / (u : ℝ))
    {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ} (hA : Erdos542.IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤
      (∑ j ∈ Icc 0 L, cAlpha j *
        ∑ q ∈ Icc 2 B₀, W j q * Real.log (((q : ℝ) + 1) / (q : ℝ))) +
      ((piC L : ℝ) / (2 * (n : ℝ))) *
        ∑ j ∈ Icc 0 L, cAlpha j *
          ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * W j q := by
  let M : ℕ := piC L
  let β : ℕ → ℕ := cBeta
  let ω : ℕ → ℝ := fun m ↦ W (β m) (2 * n / m) / (m : ℝ)
  have hβ_le (m : ℕ) : β m ≤ L := (chainBeta_spec hcB hpiC0 hdvd m).1
  have hω_nn (m : ℕ) : 0 ≤ ω m := div_nonneg (hW_nn (β m) (hβ_le m) _) (Nat.cast_nonneg m)
  -- Step 1: pairwise disjoint multiple sets M(a) ⊆ Icc 1 n
  let multSet (a : ℕ) : Finset ℕ := (Icc 1 (n / a)).image (a * ·)
  have hsub (a : ℕ) (ha : a ∈ A) : multSet a ⊆ Icc 1 n := by
    obtain ⟨ha1, _⟩ := mem_Icc.mp (hA.1 ha)
    intro m hm
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hm
    obtain ⟨hu1, hun⟩ := mem_Icc.mp hu
    exact mem_Icc.mpr ⟨Nat.mul_pos ha1 hu1,
      (Nat.mul_le_mul_left a hun).trans (Nat.mul_div_le n a)⟩
  have hdisj : (A : Set ℕ).PairwiseDisjoint multSet := by
    intro a₁ ha₁ a₂ ha₂ hne
    refine disjoint_left.mpr fun m hm₁ hm₂ ↦ ?_
    have hm_le : m ≤ n := (mem_Icc.mp (hsub a₁ (mem_coe.mp ha₁) hm₁)).2
    have hm_pos : 1 ≤ m := (mem_Icc.mp (hsub a₁ (mem_coe.mp ha₁) hm₁)).1
    obtain ⟨u₁, _, he₁⟩ := mem_image.mp hm₁
    obtain ⟨u₂, _, he₂⟩ := mem_image.mp hm₂
    have hlcm_dvd : Nat.lcm a₁ a₂ ∣ m := Nat.lcm_dvd ⟨u₁, he₁.symm⟩ ⟨u₂, he₂.symm⟩
    have hlcm_le : Nat.lcm a₁ a₂ ≤ n := (Nat.le_of_dvd hm_pos hlcm_dvd).trans hm_le
    exact absurd (hA.2 ha₁ ha₂ hne) (not_lt.mpr hlcm_le)
  -- Step 2: per-element lower bound 1/a ≤ ∑_{m ∈ multSet a} ω m
  have hper_a (a : ℕ) (ha : a ∈ A) : (1 : ℝ) / (a : ℝ) ≤ ∑ m ∈ multSet a, ω m := by
    obtain ⟨ha1, han⟩ := mem_Icc.mp (hA.1 ha)
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
    let b : ℕ := 2 * n / a
    have hb2 : 2 ≤ b := (Nat.le_div_iff_mul_le ha1).mpr (by omega)
    have hb2_le : b / 2 ≤ n / a := by
      rw [Nat.div_div_eq_div_mul]
      have : 2 * n / (a * 2) = n / a := by
        rw [mul_comm a 2]; exact Nat.mul_div_mul_left n a (by decide)
      rw [this]
    let subU : Finset ℕ := Icc 1 (b / 2)
    have himg_sub : subU.image (a * ·) ⊆ multSet a :=
      image_subset_image (Icc_subset_Icc_right hb2_le)
    have hsum_ge : ∑ m ∈ subU.image (a * ·), ω m ≤ ∑ m ∈ multSet a, ω m :=
      sum_le_sum_of_subset_of_nonneg himg_sub fun m _ _ ↦ hω_nn m
    have hsum_eq : ∑ m ∈ subU.image (a * ·), ω m =
        (1 / (a : ℝ)) *
          (W (β a) b + ∑ u ∈ Icc 2 (b / 2), W (Nat.min (β a) (β u)) (b / u) / (u : ℝ)) := by
      rw [sum_image fun u₁ _ u₂ _ h ↦ Nat.eq_of_mul_eq_mul_left ha1 h]
      have hsp : subU = insert 1 (Icc 2 (b / 2)) := by
        ext u; simp only [subU, mem_Icc, mem_insert]; omega
      rw [hsp, sum_insert (by simp), mul_add, mul_sum]
      congr 1
      · simp only [ω, mul_one, b]; ring
      · refine sum_congr rfl fun u _ ↦ ?_
        have hdiv : 2 * n / (a * u) = b / u := (Nat.div_div_eq_div_mul (2 * n) a u).symm
        have hβm : β (a * u) = Nat.min (β a) (β u) := chainBeta_mul hcB hpiC0 hdvd a u
        simp only [ω, hdiv, hβm, Nat.cast_mul]; ring
    have hd := hdual (β a) (hβ_le a) b hb2
    have h1 : (1 : ℝ) / (a : ℝ) ≤ ∑ m ∈ subU.image (a * ·), ω m := by
      rw [hsum_eq]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ 1 / a)
    exact h1.trans hsum_ge
  have hA_le : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ ∑ m ∈ Icc 1 n, ω m := by
    calc
      ∑ a ∈ A, (1 : ℝ) / (a : ℝ)
        ≤ ∑ a ∈ A, ∑ m ∈ multSet a, ω m := sum_le_sum hper_a
      _ = ∑ m ∈ A.biUnion multSet, ω m := (sum_biUnion hdisj).symm
      _ ≤ ∑ m ∈ Icc 1 n, ω m :=
          sum_le_sum_of_subset_of_nonneg
            (biUnion_subset.mpr hsub) (fun m _ _ ↦ hω_nn m)
  -- Step 3: group ∑_{m=1}^n ω m by (j, q, r) and apply Lemma 1.1
  let Sqr (q r : ℕ) : Finset ℕ :=
    (Icc 1 ⌊(2 * (n : ℝ)) / (q : ℝ)⌋₊).filter
      fun m ↦ (2 * (n : ℝ)) / ((q : ℝ) + 1) < (m : ℝ) ∧ m % M = r % M
  have hmem_Sqr {m : ℕ} (hm : m ∈ Icc 1 n) (q r : ℕ) (hq : 2 * n / m = q)
      (hr : r ∈ Icc 1 M) (hmod : m % M = r % M) : m ∈ Sqr q r := by
    obtain ⟨hm1, _⟩ := mem_Icc.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hq_pos : 0 < q := by
      have : 2 ≤ 2 * n / m := (Nat.le_div_iff_mul_le hm1).mpr (by omega)
      omega
    have hqm : q * m ≤ 2 * n := hq ▸ Nat.div_mul_le_self (2 * n) m
    have hq1m : 2 * n < (q + 1) * m := by
      rw [← hq]; have := Nat.lt_div_mul_add (a := 2 * n) hm1; linarith
    have hm_fl : m ≤ ⌊(2 * (n : ℝ)) / (q : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (Nat.cast_pos.mpr hq_pos)]
      have : (m : ℝ) * (q : ℝ) ≤ 2 * (n : ℝ) := by rw [mul_comm]; exact_mod_cast hqm
      exact this
    have hm_gt : (2 * (n : ℝ)) / ((q : ℝ) + 1) < (m : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      have : 2 * (n : ℝ) < ((q : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hq1m
      linarith
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hm1, hm_fl⟩, hm_gt, hmod⟩
  have hres_unique (m : ℕ) : ∃! r : ℕ, r ∈ Icc 1 M ∧ m % M = r % M := by
    let r₀ : ℕ := if m % M = 0 then M else m % M
    have hr₀_mem : r₀ ∈ Icc 1 M := by
      dsimp only [r₀]
      split_ifs with h0
      · exact mem_Icc.mpr ⟨hpiC_pos, le_rfl⟩
      · exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero h0, (Nat.mod_lt m hpiC_pos).le⟩
    have hr₀_mod : m % M = r₀ % M := by
      dsimp only [r₀]
      split_ifs with h0
      · rw [h0, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt (Nat.mod_lt m hpiC_pos)]
    refine ⟨r₀, ⟨hr₀_mem, hr₀_mod⟩, fun r ⟨hrI, hrm⟩ ↦ ?_⟩
    obtain ⟨hr1, hrM⟩ := mem_Icc.mp hrI
    obtain ⟨hr01, hr0M⟩ := mem_Icc.mp hr₀_mem
    have heq : r % M = r₀ % M := hrm.symm.trans hr₀_mod
    by_cases h1 : r = M <;> by_cases h2 : r₀ = M
    · omega
    · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rw [h2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
  have hβ_res {m r : ℕ} (hrm : m % M = r % M) : β m = β r := by
    dsimp only [β]
    rw [chainBeta_mod hcB hpiC0 hdvd m, chainBeta_mod hcB hpiC0 hdvd r]
    exact congrArg (cBeta) hrm
  have hgroup : ∑ m ∈ Icc 1 n, ω m ≤
      ∑ j ∈ Icc 0 L, ∑ q ∈ Icc 2 B₀, W j q *
        ∑ r ∈ (Icc 1 M).filter (fun r ↦ β r = j),
          ∑ m ∈ Sqr q r, (1 : ℝ) / (m : ℝ) := by
    have h1 : ∑ m ∈ Icc 1 n, ω m =
        ∑ j ∈ Icc 0 L, ∑ q ∈ Icc 2 B₀, W j q *
          ∑ r ∈ (Icc 1 M).filter (fun r ↦ β r = j),
            ∑ m ∈ (Icc 1 n).filter (fun m ↦ 2 * n / m = q ∧ m % M = r % M),
              (1 : ℝ) / (m : ℝ) := by
      calc
        ∑ m ∈ Icc 1 n, ω m
          = ∑ m ∈ Icc 1 n, ∑ j ∈ Icc 0 L, ∑ q ∈ Icc 2 B₀,
              ∑ r ∈ (Icc 1 M).filter (fun r ↦ β r = j),
                if 2 * n / m = q ∧ m % M = r % M then W j q / (m : ℝ) else 0 := by
            refine sum_congr rfl fun m hm ↦ ?_
            obtain ⟨r₀, ⟨hr₀I, hr₀m⟩, hr₀_uniq⟩ := hres_unique m
            have hβeq : β m = β r₀ := hβ_res hr₀m
            by_cases hqI : 2 * n / m ∈ Icc 2 B₀
            · rw [sum_eq_single_of_mem (β m) (mem_Icc.mpr ⟨Nat.zero_le _, hβ_le m⟩)
                (fun j _ hne ↦ sum_eq_zero fun q _ ↦ sum_eq_zero fun r hr ↦ if_neg fun h ↦
                  hne ((hβ_res h.2).trans (mem_filter.mp hr).2).symm)]
              rw [sum_eq_single_of_mem (2 * n / m) hqI
                (fun q _ hne ↦ sum_eq_zero fun r _ ↦ if_neg fun h ↦ hne h.1.symm)]
              rw [sum_eq_single_of_mem r₀ (mem_filter.mpr ⟨hr₀I, hβeq.symm⟩)
                (fun r hr hne ↦ if_neg fun h ↦ hne (hr₀_uniq r ⟨(mem_filter.mp hr).1, h.2⟩)),
                if_pos ⟨rfl, hr₀m⟩]
            · have hW0 : W (β m) (2 * n / m) = 0 :=
                hW_supp (β m) (hβ_le m) _ (by simp only [mem_Icc, not_and_or, not_le] at hqI; omega)
              simp only [ω, hW0, zero_div]
              symm
              exact sum_eq_zero fun j _ ↦ sum_eq_zero fun q hq ↦ sum_eq_zero fun r _ ↦
                if_neg fun h : 2 * n / m = q ∧ m % M = r % M ↦ hqI (h.1.symm ▸ hq)
        _ = _ := by
            rw [sum_comm]
            refine sum_congr rfl fun j _ ↦ ?_
            rw [sum_comm]
            refine sum_congr rfl fun q _ ↦ ?_
            rw [mul_sum, sum_comm]
            refine sum_congr rfl fun r _ ↦ ?_
            rw [mul_sum, sum_filter]
            refine sum_congr rfl fun m _ ↦ by split_ifs <;> ring
    rw [h1]
    refine sum_le_sum fun j hj ↦ sum_le_sum fun q hq ↦
      mul_le_mul_of_nonneg_left (sum_le_sum fun r hr ↦
        sum_le_sum_of_subset_of_nonneg
          (fun m hm ↦ by
            obtain ⟨hmI, hqm, hrm⟩ := mem_filter.mp hm
            exact hmem_Sqr hmI q r hqm (mem_filter.mp hr).1 hrm)
          (fun _ _ _ ↦ by positivity))
        (hW_nn j (mem_Icc.mp hj).2 q)
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hpiC_pos
  have hap_bound : ∑ j ∈ Icc 0 L, ∑ q ∈ Icc 2 B₀, W j q *
        ∑ r ∈ (Icc 1 M).filter (fun r ↦ β r = j), ∑ m ∈ Sqr q r, (1 : ℝ) / (m : ℝ) ≤
      (∑ j ∈ Icc 0 L, cAlpha j *
        ∑ q ∈ Icc 2 B₀, W j q * Real.log (((q : ℝ) + 1) / (q : ℝ))) +
      ((M : ℝ) / (2 * (n : ℝ))) *
        ∑ j ∈ Icc 0 L, cAlpha j *
          ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * W j q := by
    calc
      _ ≤ ∑ j ∈ Icc 0 L, ∑ q ∈ Icc 2 B₀, W j q *
            ((((Icc 1 M).filter (fun r ↦ β r = j)).card : ℝ) *
              ((1 / (M : ℝ)) * Real.log (((q : ℝ) + 1) / (q : ℝ)) +
                ((q : ℝ) + 1) / (2 * (n : ℝ)))) := by
          refine sum_le_sum fun j hj ↦ sum_le_sum fun q hq ↦
            mul_le_mul_of_nonneg_left ?_ (hW_nn j (mem_Icc.mp hj).2 q)
          have hq1 : 1 ≤ q := le_trans (by decide) (mem_Icc.mp hq).1
          calc
            ∑ r ∈ (Icc 1 M).filter (fun r ↦ β r = j), ∑ m ∈ Sqr q r, (1 : ℝ) / (m : ℝ)
              ≤ ∑ _r ∈ (Icc 1 M).filter (fun r ↦ β r = j),
                  ((1 / (M : ℝ)) * Real.log (((q : ℝ) + 1) / (q : ℝ)) +
                    ((q : ℝ) + 1) / (2 * (n : ℝ))) :=
                sum_le_sum fun r _ ↦ ap_harmonic_le h2n_pos hpiC_pos r hq1
            _ = _ := by rw [sum_const, nsmul_eq_mul]
      _ = _ := by
          simp only [hcA, M, β]
          rw [mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun q _ ↦ by field_simp
  exact hA_le.trans (hgroup.trans hap_bound)



private lemma mD_pos (x : ℝ) :
    0 < ∏ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) :=
  prod_pos fun p hp ↦ by
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith

private lemma log_125M_gt_18 : (18 : ℝ) < Real.log (125000000 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h18 : Real.exp (18 : ℝ) = (Real.exp 1) ^ (18 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h18]
  exact lt_trans (pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide)) (by norm_num)

private lemma tP_strictMono {tP : ℕ → ℕ}
    (htP : ∀ ℓ, tP ℓ =
      ⌈Real.exp (Real.log (125000000 : ℝ) * Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)))⌉₊)
    {ℓ₁ ℓ₂ : ℕ} (h1 : 1 ≤ ℓ₁) (hlt : ℓ₁ < ℓ₂) :
    tP ℓ₁ < tP ℓ₂ := by
  set R1 : ℝ := Real.log (125000000 : ℝ)
  have hR1 : (18 : ℝ) < R1 := log_125M_gt_18
  let tR : ℕ → ℝ := fun ℓ ↦ R1 * Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100))
  have hstep : ∀ ℓ ≥ 1, tP ℓ < tP (ℓ + 1) := by
    intro ℓ hℓ
    have hrℓ_ge : R1 ≤ tR ℓ :=
      le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))
    have hexp_ge : (125000000 : ℝ) ≤ Real.exp (tR ℓ) := by
      calc (125000000 : ℝ) = Real.exp R1 := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (tR ℓ) := Real.exp_le_exp.mpr hrℓ_ge
    have hr_succ : tR (ℓ + 1) = tR ℓ * Real.exp (1 / 100) := by
      simp only [tR, Nat.add_sub_cancel]
      have : (ℓ : ℝ) * (1 / 100) = ((ℓ - 1 : ℕ) : ℝ) * (1 / 100) + 1 / 100 := by
        rw [Nat.cast_sub hℓ]; ring
      rw [this, Real.exp_add, mul_assoc]
    have heh : (101 / 100 : ℝ) ≤ Real.exp (1 / 100 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 100 : ℝ)]
    have hr_diff : tR ℓ + 9 / 50 ≤ tR (ℓ + 1) := by
      rw [hr_succ]
      have hle : tR ℓ * (101 / 100) ≤ tR ℓ * Real.exp (1 / 100) :=
        mul_le_mul_of_nonneg_left heh (by linarith)
      linarith
    have he9 : (59 / 50 : ℝ) ≤ Real.exp (9 / 50 : ℝ) := by
      linarith [Real.add_one_le_exp (9 / 50 : ℝ)]
    have hexp_gap : Real.exp (tR ℓ) + 1 < Real.exp (tR (ℓ + 1)) := by
      have ha : Real.exp (tR ℓ + 9 / 50) ≤ Real.exp (tR (ℓ + 1)) := Real.exp_le_exp.mpr hr_diff
      rw [Real.exp_add] at ha
      have hb : Real.exp (tR ℓ) * (59 / 50) ≤ Real.exp (tR ℓ) * Real.exp (9 / 50) :=
        mul_le_mul_of_nonneg_left he9 (by positivity)
      linarith
    rw [htP ℓ, htP (ℓ + 1)]
    have hceil_lt : ((⌈Real.exp (tR ℓ)⌉₊ : ℕ) : ℝ) < Real.exp (tR ℓ) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hle_ceil : Real.exp (tR (ℓ + 1)) ≤ ((⌈Real.exp (tR (ℓ + 1))⌉₊ : ℕ) : ℝ) :=
      Nat.le_ceil _
    exact_mod_cast lt_of_lt_of_le (lt_trans hceil_lt hexp_gap) hle_ceil
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  clear hlt
  induction d with
  | zero => exact hstep ℓ₁ h1
  | succ k ih => exact lt_trans ih (hstep (ℓ₁ + 1 + k) (by omega))

private lemma tP_one {tP : ℕ → ℕ}
    (htP : ∀ ℓ, tP ℓ =
      ⌈Real.exp (Real.log (125000000 : ℝ) * Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)))⌉₊) :
    tP 1 = 125000000 := by
  rw [htP 1]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one,
    Real.exp_log (show (0 : ℝ) < (125000000 : ℝ) by norm_num)]
  norm_num

private lemma tP_ge_self {tP : ℕ → ℕ}
    (htP : ∀ ℓ, tP ℓ =
      ⌈Real.exp (Real.log (125000000 : ℝ) * Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)))⌉₊)
    (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : ℓ ≤ tP ℓ := by
  induction ℓ with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [tP_one htP]; decide
    · have h1 := ih hk
      have h2 := tP_strictMono htP hk (show k < k + 1 by omega)
      omega

private lemma tL_spec {tP tL : ℕ → ℕ}
    (htP : ∀ ℓ, tP ℓ =
      ⌈Real.exp (Real.log (125000000 : ℝ) * Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)))⌉₊)
    (htL : ∀ b, tL b = ((Icc 1 (b / 2)).filter fun ℓ ↦ tP ℓ ≤ b / 2).sup id)
    {b : ℕ} (hb : 250000000 ≤ b) :
    1 ≤ tL b ∧ tP (tL b) ≤ b / 2 ∧ b / 2 < tP (tL b + 1) := by
  set F := (Icc 1 (b / 2)).filter fun ℓ ↦ tP ℓ ≤ b / 2
  have h1F : 1 ∈ F := mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by rw [tP_one htP]; omega⟩
  have h1le : 1 ≤ F.sup id := le_sup (f := id) h1F
  obtain ⟨m, hm, hsup⟩ := exists_mem_eq_sup F ⟨1, h1F⟩ id
  have hmem : tL b ∈ F := by rw [htL b]; simpa only [F, id] using hsup.symm ▸ hm
  have hPle : tP (tL b) ≤ b / 2 := (mem_filter.mp hmem).2
  have hPlt : b / 2 < tP (tL b + 1) := by
    by_contra! hle
    have hself : tL b + 1 ≤ b / 2 := (tP_ge_self htP _ (by omega)).trans hle
    have hin : tL b + 1 ∈ F := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hself⟩, hle⟩
    have : tL b + 1 ≤ tL b := (le_sup (f := id) hin).trans_eq (htL b).symm
    omega
  exact ⟨by rw [htL b]; exact h1le, hPle, hPlt⟩

private lemma primLt_pos (P : ℕ) : 1 ≤ ∏ p ∈ (range P).filter Nat.Prime, p :=
  Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun _ hp ↦ (mem_filter.mp hp).2.ne_zero)

private lemma primLt_dvd {P Q : ℕ} (h : P ≤ Q) :
    (∏ p ∈ (range P).filter Nat.Prime, p) ∣ (∏ p ∈ (range Q).filter Nat.Prime, p) :=
  prod_dvd_prod_of_subset _ _ _ (filter_subset_filter _ (range_mono h))

private lemma primLt_le_four_pow (P : ℕ) :
    (∏ p ∈ (range P).filter Nat.Prime, p) ≤ 4 ^ P := by
  have hdvd : (∏ p ∈ (range P).filter Nat.Prime, p) ∣ primorial P := by
    unfold primorial
    exact prod_dvd_prod_of_subset _ _ _ (filter_subset_filter _ fun x hx ↦
      mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hx)))
  exact (Nat.le_of_dvd (primorial_pos P) hdvd).trans (primorial_le_four_pow P)

private lemma coprime_primLt_iff {u P : ℕ} (hu : 2 ≤ u) :
    Nat.Coprime u (∏ p ∈ (range P).filter Nat.Prime, p) ↔ P ≤ u.minFac := by
  constructor
  · intro hcop
    by_contra! hlt
    have hpr : u.minFac.Prime := Nat.minFac_prime (by omega)
    have hd1 : u.minFac ∣ u := Nat.minFac_dvd u
    have hd2 : u.minFac ∣ ∏ p ∈ (range P).filter Nat.Prime, p :=
      dvd_prod_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hlt, hpr⟩)
    exact hpr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd2)
  · intro hge
    refine Nat.coprime_of_dvd' fun p hp hpu hpP ↦ ?_
    have h1 : P ≤ p := hge.trans (Nat.minFac_le_of_dvd hp.two_le hpu)
    have hmem : ∃ q ∈ (range P).filter Nat.Prime, p ∣ q := by
      have : ∀ S : Finset ℕ, p ∣ ∏ q ∈ S, q → ∃ q ∈ S, p ∣ q := by
        intro S; induction S using Finset.induction_on with
        | empty => intro hd; exact (hp.not_dvd_one hd).elim
        | @insert a s has ih =>
          intro hd; rw [prod_insert has] at hd
          rcases hp.dvd_mul.mp hd with h | h
          · exact ⟨a, mem_insert_self a s, h⟩
          · obtain ⟨q, hq, hqp⟩ := ih h
            exact ⟨q, mem_insert_of_mem hq, hqp⟩
      exact this _ hpP
    obtain ⟨q, hq, hpq⟩ := hmem
    obtain ⟨hqP, hqpr⟩ := mem_filter.mp hq
    have heq := (hqpr.dvd_iff_eq hp.ne_one).mp hpq
    have := mem_range.mp hqP; omega

private lemma card_coprime_div_eq_mD {P M : ℕ}
    (hdvd : (∏ p ∈ (range P).filter Nat.Prime, p) ∣ M) (hM : 1 ≤ M) :
    (((Icc 1 M).filter
      (fun r ↦ Nat.Coprime r (∏ p ∈ (range P).filter Nat.Prime, p))).card : ℝ) / (M : ℝ) =
      ∏ p ∈ (range ⌈(P : ℝ)⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ)) := by
  set Q := ∏ p ∈ (range P).filter Nat.Prime, p
  have hQ : 1 ≤ Q := primLt_pos P
  obtain ⟨K, rfl⟩ := hdvd
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · simp at hM
    · exact h
  have hcount : ((Icc 1 (Q * K)).filter (fun r ↦ Nat.Coprime r Q)).card =
      K * ((Icc 1 Q).filter (fun r ↦ Nat.Coprime r Q)).card := by
    have hbij : ((Icc 1 (Q * K)).filter (fun r ↦ Nat.Coprime r Q)).card =
        (range K ×ˢ ((Icc 1 Q).filter (fun r ↦ Nat.Coprime r Q))).card := by
      refine card_nbij' (fun x ↦ ((x - 1) / Q, (x - 1) % Q + 1))
        (fun p ↦ p.1 * Q + p.2) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxI, hxc⟩ := mem_filter.mp (mem_coe.mp hx)
        obtain ⟨hx1, hxQK⟩ := mem_Icc.mp hxI
        have hltK : (x - 1) / Q < K := (Nat.div_lt_iff_lt_mul hQ).mpr (by rw [mul_comm]; omega)
        have hmodQ : (x - 1) % Q < Q := Nat.mod_lt _ hQ
        have hxeq : x = Q * ((x - 1) / Q) + ((x - 1) % Q + 1) := by
          have := Nat.div_add_mod (x - 1) Q; omega
        have hcop' : Nat.Coprime ((x - 1) % Q + 1) Q := by
          rw [hxeq, Nat.coprime_mul_left_add_left] at hxc; exact hxc
        refine mem_coe.mpr (mem_product.mpr ⟨mem_range.mpr hltK,
          mem_filter.mpr ⟨mem_Icc.mpr ?_, hcop'⟩⟩)
        dsimp only; omega
      · intro p hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_coe.mp hp)
        have hkK : p.1 < K := mem_range.mp hp1
        obtain ⟨hrI, hrc⟩ := mem_filter.mp hp2
        obtain ⟨hr1, hrQ⟩ := mem_Icc.mp hrI
        have hle : p.1 * Q + p.2 ≤ Q * K := by
          have : (p.1 + 1) * Q ≤ K * Q := Nat.mul_le_mul_right Q (Nat.succ_le_of_lt hkK)
          nlinarith
        have hcop' : Nat.Coprime (p.1 * Q + p.2) Q := by
          rw [mul_comm p.1 Q, Nat.coprime_mul_left_add_left]; exact hrc
        exact mem_coe.mpr (mem_filter.mpr
          ⟨mem_Icc.mpr ⟨Nat.le_add_left_of_le hr1, hle⟩, hcop'⟩)
      · intro x hx
        have hx1 : 1 ≤ x := (mem_Icc.mp (mem_filter.mp (mem_coe.mp hx)).1).1
        dsimp only; have := Nat.div_add_mod (x - 1) Q; rw [mul_comm ((x - 1) / Q) Q]; omega
      · intro p hp
        obtain ⟨_, hp2⟩ := mem_product.mp (mem_coe.mp hp)
        obtain ⟨hr1, hrQ⟩ := mem_Icc.mp (mem_filter.mp hp2).1
        have hsub : p.1 * Q + p.2 - 1 = p.2 - 1 + p.1 * Q := by omega
        have hlt : p.2 - 1 < Q := by omega
        ext
        · dsimp only; rw [hsub, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hlt, zero_add]
        · dsimp only; rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]; omega
    rw [hbij, card_product, card_range]
  have htot : ((Icc 1 Q).filter (fun r ↦ Nat.Coprime r Q)).card = Nat.totient Q := by
    have h1 : Nat.totient Q = ((range Q).filter (Nat.Coprime Q)).card := rfl
    rw [h1]
    rcases eq_or_lt_of_le hQ with hQ1 | hQ2
    · rw [← hQ1]; decide
    · congr 1; ext r; simp only [mem_filter, mem_Icc, mem_range, Nat.coprime_comm]
      refine ⟨fun ⟨⟨_, hrQ⟩, hc⟩ ↦ ⟨?_, hc⟩, fun ⟨hrQ, hc⟩ ↦ ⟨⟨?_, hrQ.le⟩, hc⟩⟩
      · by_contra! h; have hr : r = Q := by omega
        subst hr; rw [Nat.coprime_self] at hc; omega
      · rcases Nat.eq_zero_or_pos r with rfl | hp
        · rw [Nat.coprime_zero_left] at hc; omega
        · exact hp
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [hcount, htot, Nat.cast_mul, Nat.cast_mul, mul_comm (Q : ℝ) (K : ℝ),
    mul_div_mul_left _ _ hK_pos.ne', Nat.ceil_natCast]
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (Nat.totient (∏ p ∈ S, p) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
        ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert p s hps ih =>
      intro hpr
      have hp := hpr p (mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hpr q (mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
        refine Nat.coprime_of_dvd' fun r hr hrp hrs ↦ ?_
        have hrp_eq := (hp.dvd_iff_eq hr.ne_one).mp hrp
        subst hrp_eq
        have : ∀ T : Finset ℕ, p ∣ ∏ q ∈ T, q → ∃ q ∈ T, p ∣ q := by
          intro T; induction T using Finset.induction_on with
          | empty => intro hd; exact (hp.not_dvd_one hd).elim
          | @insert a t hat iht =>
            intro hd; rw [prod_insert hat] at hd
            rcases hp.dvd_mul.mp hd with h | h
            · exact ⟨a, mem_insert_self a t, h⟩
            · obtain ⟨q, hq, hqr⟩ := iht h; exact ⟨q, mem_insert_of_mem hq, hqr⟩
        obtain ⟨q, hq, hrq⟩ := this s hrs
        exact absurd (((hs q hq).dvd_iff_eq hp.ne_one).mp hrq ▸ hq) hps
      rw [prod_insert hps, prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp,
        Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ih hs]
      congr 1
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]; field_simp
  exact hgen _ fun p hp ↦ (mem_filter.mp hp).2

private lemma beta4_card_div {beta4 alphaNum : ℕ → ℕ}
    (hb4 : ∀ u, beta4 u =
      if Nat.gcd u 210 = 1 then 4 else if Nat.gcd u 30 = 1 then 3
      else if Nat.gcd u 6 = 1 then 2 else if Nat.gcd u 2 = 1 then 1 else 0)
    (haN : ∀ j, alphaNum j =
      if j = 0 then 105 else if j = 1 then 35 else if j = 2 then 14
      else if j = 3 then 8 else 48)
    {M k : ℕ} (hk : k ≤ 3) (hdvd : 210 ∣ M) (hM : 1 ≤ M) :
    (((Icc 1 M).filter (fun r ↦ beta4 r = k)).card : ℝ) / (M : ℝ) =
      (alphaNum k : ℝ) / 210 := by
  obtain ⟨K, rfl⟩ := hdvd
  have hK : 1 ≤ K := by
    rcases Nat.eq_zero_or_pos K with rfl | h
    · simp at hM
    · exact h
  have hmod_b4 (x : ℕ) : beta4 x = beta4 (x % 210) := by
    rw [hb4 x, hb4 (x % 210)]
    have hg (d : ℕ) (hd : d ∣ 210) : Nat.gcd (x % 210) d = Nat.gcd x d := by
      rw [Nat.gcd_comm (x % 210) d, Nat.gcd_comm x d,
        Nat.gcd_rec d (x % 210), Nat.gcd_rec d x, Nat.mod_mod_of_dvd x hd]
    simp only [hg 2 (by decide), hg 6 (by decide), hg 30 (by decide), hg 210 dvd_rfl]
  have hper : ((Icc 1 (210 * K)).filter (fun r ↦ beta4 r = k)).card =
      K * ((range 210).filter (fun r ↦ beta4 r = k)).card := by
    suffices ((Icc 1 (210 * K)).filter (fun r ↦ beta4 r = k)).card =
        (range K ×ˢ ((range 210).filter (fun r ↦ beta4 r = k))).card by
      rw [this, card_product, card_range]
    refine card_nbij' (fun x ↦ ((x - 1) / 210, x % 210))
      (fun p ↦ p.1 * 210 + (if p.2 = 0 then 210 else p.2)) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxI, hxb⟩ := mem_filter.mp (mem_coe.mp hx)
      obtain ⟨hx1, hxM⟩ := mem_Icc.mp hxI
      have hltK : (x - 1) / 210 < K := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
      exact mem_coe.mpr (mem_product.mpr
        ⟨mem_range.mpr hltK,
         mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x (by decide)), (hmod_b4 x).symm.trans hxb⟩⟩)
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_coe.mp hp)
      have hkK := mem_range.mp hp1
      obtain ⟨hr210, hrb⟩ := mem_filter.mp hp2
      have hr_lt := mem_range.mp hr210
      set r' := if p.2 = 0 then 210 else p.2
      have hr'_bd : 1 ≤ r' ∧ r' ≤ 210 := by dsimp only [r']; split_ifs <;> omega
      have hmod : (p.1 * 210 + r') % 210 = p.2 := by
        rw [Nat.mul_add_mod', show r' % 210 = p.2 by
          dsimp only [r']; split_ifs with h0
          · rw [h0]
          · exact Nat.mod_eq_of_lt hr_lt]
      have hleM : p.1 * 210 + r' ≤ 210 * K := by
        have : (p.1 + 1) * 210 ≤ K * 210 := Nat.mul_le_mul_right 210 (Nat.succ_le_of_lt hkK)
        omega
      exact mem_coe.mpr (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨Nat.le_add_left_of_le hr'_bd.1, hleM⟩, by rw [hmod_b4, hmod, hrb]⟩)
    · intro x hx
      obtain ⟨hx1, _⟩ := mem_Icc.mp (mem_filter.mp (mem_coe.mp hx)).1
      dsimp only; have := Nat.div_add_mod (x - 1) 210
      by_cases h0 : x % 210 = 0
      · rw [if_pos h0]; omega
      · rw [if_neg h0]; omega
    · intro p hp
      obtain ⟨_, hp2⟩ := mem_product.mp (mem_coe.mp hp)
      have hr_lt := mem_range.mp (mem_filter.mp hp2).1
      ext <;> dsimp only <;> (split_ifs with h0 <;> omega)
  have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hper, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_comm (210 : ℝ) (K : ℝ),
    mul_div_mul_left _ _ hK_ne]
  congr 1
  let b4f : ℕ → ℕ := fun u ↦
    if Nat.gcd u 210 = 1 then 4 else if Nat.gcd u 30 = 1 then 3
    else if Nat.gcd u 6 = 1 then 2 else if Nat.gcd u 2 = 1 then 1 else 0
  have hfeq : (range 210).filter (fun r ↦ beta4 r = k) =
      (range 210).filter (fun r ↦ b4f r = k) :=
    filter_congr fun r _ ↦ by rw [hb4 r]
  rw [hfeq, haN k]
  have hcard : ((range 210).filter (fun r ↦ b4f r = k)).card =
      (if k = 0 then 105 else if k = 1 then 35 else if k = 2 then 14
       else if k = 3 then 8 else 48) := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  exact_mod_cast hcard

set_option maxHeartbeats 800000 in
private lemma tail_drive_bound
    {B₀ : ℕ} (hB₀ : 7 ≤ B₀) (W : ℕ → ℕ → ℝ) (Z : ℕ → ℝ)
    (hZ0 : Z 0 = 1) (_hZ_pos : ∀ m : ℕ, 0 < Z m) (hZ_anti : ∀ m : ℕ, Z (m + 1) ≤ Z m)
    (hW_nn : ∀ j < 5, ∀ q : ℕ, 0 ≤ W j q)
    (hW_supp : ∀ j < 5, ∀ q : ℕ, q < 2 ∨ B₀ < q → W j q = 0)
    {beta4 alphaNum tP tL : ℕ → ℕ}
    (hb4 : ∀ u, beta4 u =
      if Nat.gcd u 210 = 1 then 4 else if Nat.gcd u 30 = 1 then 3
      else if Nat.gcd u 6 = 1 then 2 else if Nat.gcd u 2 = 1 then 1 else 0)
    (haN : ∀ j, alphaNum j =
      if j = 0 then 105 else if j = 1 then 35 else if j = 2 then 14
      else if j = 3 then 8 else 48)
    (htP : ∀ ℓ, tP ℓ =
      ⌈Real.exp (Real.log (125000000 : ℝ) * Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)))⌉₊)
    (htL : ∀ b, tL b = ((Icc 1 (b / 2)).filter fun ℓ ↦ tP ℓ ≤ b / 2).sup id)
    {mD : ℝ → ℝ}
    (hmD : ∀ x, mD x = ∏ p ∈ (range ⌈x⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ)))
    {winU : ℕ → ℝ → ℝ}
    (hwU : ∀ P x, winU P x =
      ∑ u ∈ (Icc 2 ⌊x⌋₊).filter (fun u : ℕ ↦ P ≤ u.minFac ∧ x < 4 * (u : ℝ)), 1 / (u : ℝ))
    {dualA : ℕ → ℕ → ℝ}
    (hdA : ∀ k b, dualA k b = ∑ u ∈ Icc 2 (b / 2), W (min k (beta4 u)) (b / u) / (u : ℝ))
    {Λ₄ : ℝ}
    (hΛ : Λ₄ = ∑ j ∈ range 5, ((alphaNum j : ℝ) / 210) *
      ∑ q ∈ Icc 2 B₀, W j q * Real.log (((q : ℝ) + 1) / (q : ℝ)))
    (hε : 0 < Λ₄ - 1)
    (hB1 : ∀ k < 5, ∀ b : ℕ, 2 ≤ b → 1 ≤ W k b + dualA k b)
    (hB2 : ∀ q ∈ Icc 2 7, (11 / 512 : ℝ) ≤ W 4 q ∧ 1 + 11 / 512 ≤ W 4 q + dualA 4 q)
    (hA_bud : ∀ N : ℕ, 1 ≤ N →
      ∑ ℓ ∈ Icc 1 N, (Λ₄ - 1) * (Z (ℓ - 1) - Z ℓ) / (mD (tP ℓ : ℝ) * Real.log 4) ≤ 11 / 512)
    (hD' : ∀ b : ℕ, 250000000 ≤ b →
      max 0 (Λ₄ - dualA 4 b) +
        ∑ ℓ ∈ Icc 1 (tL b),
          (Λ₄ - 1) * (Z (ℓ - 1) - Z ℓ) *
            max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
        (Λ₄ - 1) * Z (tL b))
    {N : ℕ} (hN : 1 ≤ N) {n : ℕ} (hn : 1 ≤ n) {A : Finset ℕ} (hA : Erdos542.IsLcmFree n A) :
    ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤
      1 + (Λ₄ - 1) * Z N +
        ((∏ p ∈ (range (tP N)).filter Nat.Prime, p : ℕ) : ℝ) / (2 * (n : ℝ)) *
          (∑ j ∈ range 5, ((alphaNum j : ℝ) / 210) *
            ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * W j q) := by
  set ε₀ : ℝ := Λ₄ - 1
  let tY : ℕ → ℝ := fun ℓ ↦ ε₀ * (Z (ℓ - 1) - Z ℓ)
  let tDel : ℕ → ℝ := fun ℓ ↦ tY ℓ / (mD (tP ℓ : ℝ) * Real.log 4)
  let tG : ℕ → ℝ → ℝ := fun ℓ x ↦ winU (tP ℓ) x / (mD (tP ℓ : ℝ) * Real.log 4) - 1
  let aBase : ℕ → ℝ := fun j ↦ (alphaNum j : ℝ) / 210
  let primLt : ℕ → ℕ := fun P ↦ ∏ p ∈ (range P).filter Nat.Prime, p
  let bPi : ℕ → ℕ := fun k ↦
    if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 6 else if k = 3 then 30 else 210
  let piC : ℕ → ℕ := fun m ↦ if m ≤ 4 then bPi m else primLt (tP (m - 4))
  let cBeta : ℕ → ℕ := fun m ↦ ((Icc 0 (4 + N)).filter fun k ↦ Nat.Coprime m (piC k)).sup id
  let cAlpha : ℕ → ℝ := fun j ↦
    (((Icc 1 (piC (4 + N))).filter fun r ↦ cBeta r = j).card : ℝ) / (piC (4 + N) : ℝ)
  have hmD_pos (x : ℝ) : 0 < mD x := by rw [hmD x]; exact mD_pos x
  have hZ_antitone : Antitone Z := antitone_nat_of_succ_le hZ_anti
  have htY_nn {ℓ : ℕ} : 0 ≤ tY ℓ :=
    mul_nonneg hε.le (sub_nonneg.mpr (hZ_antitone (Nat.sub_le ℓ 1)))
  have htDel_nn {ℓ : ℕ} : 0 ≤ tDel ℓ :=
    div_nonneg htY_nn (mul_pos (hmD_pos _) (Real.log_pos (by norm_num))).le
  have hsum_tY (M : ℕ) : ∑ ℓ ∈ Icc 1 M, tY ℓ = ε₀ * (1 - Z M) := by
    induction M with
    | zero => simp [hZ0]
    | succ k ih =>
      have hsp : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext ℓ; simp only [mem_Icc, mem_insert]; omega
      rw [hsp, sum_insert (by simp), ih]; simp only [tY, Nat.add_sub_cancel]; ring
  have hwU_zero {P : ℕ} {x : ℝ} (hx : x < (P : ℝ)) : winU P x = 0 := by
    rw [hwU P x]
    refine sum_eq_zero fun u hu ↦ ?_
    obtain ⟨huI, hPmf, _⟩ := mem_filter.mp hu
    obtain ⟨hu2, hux⟩ := mem_Icc.mp huI
    have h1 : (u : ℝ) ≤ x := by
      rcases lt_or_ge x 0 with hlt | hnn
      · have : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega
      · exact (Nat.le_floor_iff hnn).mp hux
    have h2 : (P : ℝ) ≤ (u : ℝ) := by
      exact_mod_cast hPmf.trans (Nat.minFac_le (show 0 < u by omega))
    linarith
  have hpiC0 : piC 0 = 1 := rfl
  have hpiC_last : piC (4 + N) = primLt (tP N) := by
    simp only [piC, show ¬ 4 + N ≤ 4 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have hpiC_pos : 1 ≤ piC (4 + N) := hpiC_last ▸ primLt_pos _
  have h210_eq : primLt 8 = 210 := by
    have : (range 8).filter Nat.Prime = {2, 3, 5, 7} := by decide
    simp [primLt, this]
  have hP1_ge8 : 8 ≤ tP 1 := by rw [tP_one htP]; decide
  have hdvd : ∀ k < 4 + N, piC k ∣ piC (k + 1) := by
    intro k hk
    by_cases hk3 : k ≤ 3
    · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> norm_num [piC, bPi]
    · by_cases hk4 : k = 4
      · subst hk4
        simp only [piC, le_rfl, ↓reduceIte, show ¬ (5 ≤ 4) by decide, show 5 - 4 = 1 from rfl]
        change 210 ∣ primLt (tP 1)
        rw [← h210_eq]; exact primLt_dvd hP1_ge8
      · have h1 : ¬ k ≤ 4 := by omega
        have h2 : ¬ k + 1 ≤ 4 := by omega
        simp only [piC, h1, h2, ↓reduceIte]
        exact primLt_dvd (tP_strictMono htP (by omega) (show k - 4 < k + 1 - 4 by omega)).le
  have hβ_min4 (u : ℕ) : min 4 (cBeta u) = beta4 u := by
    obtain ⟨_, hsp⟩ := chainBeta_spec (fun _ ↦ rfl) hpiC0 hdvd u
    have hiff (k : ℕ) (hk : k ≤ 4) : k ≤ cBeta u ↔ Nat.gcd u (bPi k) = 1 := by
      have := hsp k (by omega)
      simpa only [piC, if_pos hk, Nat.Coprime] using this
    rw [hb4 u]
    by_cases c4 : Nat.gcd u 210 = 1
    · rw [if_pos c4]; exact min_eq_left ((hiff 4 le_rfl).mpr c4)
    · have nc4 : ¬ 4 ≤ cBeta u := fun h ↦ c4 ((hiff 4 le_rfl).mp h)
      rw [min_eq_right (by omega), if_neg c4]
      by_cases c3 : Nat.gcd u 30 = 1
      · rw [if_pos c3]; have := (hiff 3 (by decide)).mpr c3; omega
      · have nc3 : ¬ 3 ≤ cBeta u := fun h ↦ c3 ((hiff 3 (by decide)).mp h)
        rw [if_neg c3]
        by_cases c2 : Nat.gcd u 6 = 1
        · rw [if_pos c2]; have := (hiff 2 (by decide)).mpr c2; omega
        · have nc2 : ¬ 2 ≤ cBeta u := fun h ↦ c2 ((hiff 2 (by decide)).mp h)
          rw [if_neg c2]
          by_cases c1 : Nat.gcd u 2 = 1
          · rw [if_pos c1]; have := (hiff 1 (by decide)).mpr c1; omega
          · have nc1 : ¬ 1 ≤ cBeta u := fun h ↦ c1 ((hiff 1 (by decide)).mp h)
            rw [if_neg c1]; omega
  have hβ_ge_tail {u ℓ : ℕ} (hu : 2 ≤ u) (hℓ1 : 1 ≤ ℓ) (hℓN : ℓ ≤ N) :
      4 + ℓ ≤ cBeta u ↔ tP ℓ ≤ u.minFac := by
    rw [(chainBeta_spec (fun _ ↦ rfl) hpiC0 hdvd u).2 (4 + ℓ) (by omega)]
    simp only [piC, show ¬ 4 + ℓ ≤ 4 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    exact coprime_primLt_iff hu
  let Wext (m q : ℕ) : ℝ :=
    if m ≤ 4 then W m q
    else if q ∈ Icc 2 7 then W 4 q - ∑ ℓ ∈ Icc 1 (m - 4), tDel ℓ
    else W 4 q
  have hsum_le_c4 {j : ℕ} (hj : j ≤ N) : ∑ ℓ ∈ Icc 1 j, tDel ℓ ≤ (11 / 512 : ℝ) := by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · norm_num
    · exact hA_bud j hj1
  have hWext_nn : ∀ m ≤ 4 + N, ∀ q : ℕ, 0 ≤ Wext m q := by
    intro m hm q; dsimp only [Wext]
    split_ifs with hm4 hq7
    · exact hW_nn m (by omega) q
    · linarith [(hB2 q hq7).1, hsum_le_c4 (show m - 4 ≤ N by omega)]
    · exact hW_nn 4 (by decide) q
  have hWext_le : ∀ m ≤ 4 + N, ∀ q : ℕ, Wext m q ≤ W (min 4 m) q := by
    intro m _ q; dsimp only [Wext]
    split_ifs with hm4 hq7
    · rw [min_eq_right hm4]
    · rw [min_eq_left (by omega)]
      have hnn : 0 ≤ ∑ ℓ ∈ Icc 1 (m - 4), tDel ℓ :=
        sum_nonneg fun ℓ hℓ ↦ htDel_nn
      linarith
    · rw [min_eq_left (by omega)]
  have hWext_supp : ∀ m ≤ 4 + N, ∀ q : ℕ, q < 2 ∨ B₀ < q → Wext m q = 0 := by
    intro m _ q hq; dsimp only [Wext]
    split_ifs with hm4 hq7
    · exact hW_supp m (by omega) q hq
    · obtain ⟨h1, h2⟩ := mem_Icc.mp hq7; omega
    · exact hW_supp 4 (by decide) q hq
  -- Dual feasibility of Wext for all m ≤ 4 + N and b ≥ 2
  have hWext_dual : ∀ m ≤ 4 + N, ∀ b : ℕ, 2 ≤ b →
      1 ≤ Wext m b +
        ∑ u ∈ Icc 2 (b / 2), Wext (min m (cBeta u)) (b / u) / (u : ℝ) := by
    intro m hm b hb
    by_cases hm4 : m ≤ 4
    · have hw : Wext m b = W m b := if_pos hm4
      have hs : ∑ u ∈ Icc 2 (b / 2),
            Wext (min m (cBeta u)) (b / u) / (u : ℝ) =
          dualA m b := by
        rw [hdA m b]; refine sum_congr rfl fun u _ ↦ ?_
        have hle4 : min m (cBeta u) ≤ 4 := (min_le_left _ _).trans hm4
        have hmeq : min m (cBeta u) = min m (beta4 u) := by
          rw [← hβ_min4 u, ← min_assoc, min_eq_left hm4]
        dsimp only [Wext]
        rw [if_pos hle4, hmeq]
      rw [hw, hs]; exact hB1 m (by omega) b hb
    · set j := m - 4
      have hm_eq : m = 4 + j := by omega
      have hj1 : 1 ≤ j := by omega
      have hjN : j ≤ N := by omega
      -- Establish eq. (2.8)
      have hA_eq : ∑ u ∈ Icc 2 (b / 2),
            Wext (min m (cBeta u)) (b / u) / (u : ℝ) =
          dualA 4 b - ∑ ℓ ∈ Icc 1 j, tDel ℓ * winU (tP ℓ) ((b : ℝ) / 2) := by
        have hpt (u : ℕ) (hu : u ∈ Icc 2 (b / 2)) :
            Wext (min m (cBeta u)) (b / u) =
              W (beta4 u) (b / u) -
                ∑ ℓ ∈ Icc 1 j,
                  if b / u ∈ Icc 2 7 ∧ tP ℓ ≤ u.minFac then tDel ℓ else 0 := by
          have hu2 : 2 ≤ u := (mem_Icc.mp hu).1
          by_cases h4u : 4 < cBeta u
          · have hmin_gt : ¬ min m (cBeta u) ≤ 4 := by
              rw [le_iff_lt_or_eq, not_or]; simp only [min_lt_iff, min_eq_iff]; omega
            have hbeta4 : beta4 u = 4 := by rw [← hβ_min4 u]; exact min_eq_left h4u.le
            by_cases hq7 : b / u ∈ Icc 2 7
            · dsimp only [Wext]
              rw [if_neg hmin_gt, if_pos hq7, hbeta4]
              congr 1
              have hflt : ∑ ℓ ∈ Icc 1 j,
                    (if b / u ∈ Icc 2 7 ∧ tP ℓ ≤ u.minFac then tDel ℓ else 0) =
                  ∑ ℓ ∈ (Icc 1 j).filter (fun ℓ ↦ tP ℓ ≤ u.minFac), tDel ℓ := by
                rw [sum_filter]
                exact sum_congr rfl fun ℓ _ ↦ by simp only [hq7, true_and]
              rw [hflt]
              congr 1; ext ℓ
              simp only [mem_filter, mem_Icc]
              refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨⟨h1, h2⟩, hmf⟩ ↦ ⟨h1, ?_⟩⟩
              · have h2' : ℓ ≤ j ∧ 4 + ℓ ≤ cBeta u := by
                  have hml := le_min_iff.mp (show 4 + ℓ ≤ min m (cBeta u) by omega)
                  exact ⟨by omega, hml.2⟩
                exact ⟨⟨h1, h2'.1⟩, (hβ_ge_tail hu2 h1 (h2'.1.trans hjN)).mp h2'.2⟩
              · have hc := (hβ_ge_tail hu2 h1 (h2.trans hjN)).mpr hmf
                have hml : 4 + ℓ ≤ min m (cBeta u) := le_min (by omega) hc
                omega
            · dsimp only [Wext]
              rw [if_neg hmin_gt, if_neg hq7, hbeta4]
              have h0 : ∑ ℓ ∈ Icc 1 j,
                  (if b / u ∈ Icc 2 7 ∧ tP ℓ ≤ u.minFac then tDel ℓ else 0) = 0 :=
                sum_eq_zero fun ℓ _ ↦ if_neg fun h ↦ hq7 h.1
              rw [h0, sub_zero]
          · have hmin_le : min m (cBeta u) ≤ 4 :=
              (min_le_right _ _).trans (by omega)
            have hmeq : min m (cBeta u) = beta4 u := by
              rw [← hβ_min4 u, min_eq_right (by omega), min_eq_right (by omega)]
            dsimp only [Wext]
            rw [if_pos hmin_le, hmeq]
            have h0 : ∑ ℓ ∈ Icc 1 j,
                (if b / u ∈ Icc 2 7 ∧ tP ℓ ≤ u.minFac then tDel ℓ else 0) = 0 :=
              sum_eq_zero fun ℓ hℓ ↦ if_neg fun ⟨_, hmf⟩ ↦ by
                have hℓ1 := (mem_Icc.mp hℓ).1
                have := (hβ_ge_tail hu2 hℓ1 ((mem_Icc.mp hℓ).2.trans hjN)).mpr hmf
                omega
            rw [h0, sub_zero]
        have h1 : ∑ u ∈ Icc 2 (b / 2),
              Wext (min m (cBeta u)) (b / u) / (u : ℝ) =
            dualA 4 b -
              ∑ ℓ ∈ Icc 1 j, tDel ℓ *
                ∑ u ∈ (Icc 2 (b / 2)).filter (fun u ↦ b / u ∈ Icc 2 7 ∧ tP ℓ ≤ u.minFac),
                  (1 : ℝ) / (u : ℝ) := by
          calc
            _ = ∑ u ∈ Icc 2 (b / 2),
                  (W (beta4 u) (b / u) / (u : ℝ) -
                    ∑ ℓ ∈ Icc 1 j,
                      (if b / u ∈ Icc 2 7 ∧ tP ℓ ≤ u.minFac then tDel ℓ else 0) /
                        (u : ℝ)) :=
                sum_congr rfl fun u hu ↦ by rw [hpt u hu, sub_div, sum_div]
            _ = _ := by
                rw [sum_sub_distrib]
                have hb4_eq : dualA 4 b =
                    ∑ u ∈ Icc 2 (b / 2), W (beta4 u) (b / u) / (u : ℝ) := by
                  rw [hdA 4 b]
                  refine sum_congr rfl fun u _ ↦ ?_
                  have : beta4 u ≤ 4 := by rw [hb4 u]; split_ifs <;> decide
                  rw [min_eq_right this]
                rw [hb4_eq]
                congr 1
                rw [sum_comm]
                refine sum_congr rfl fun ℓ _ ↦ ?_
                rw [mul_sum, sum_filter]
                refine sum_congr rfl fun u _ ↦ by split_ifs <;> ring
        rw [h1]; congr 1
        refine sum_congr rfl fun ℓ _ ↦ ?_
        congr 1
        simp only [hwU]
        have hfl : ⌊(b : ℝ) / 2⌋₊ = b / 2 := by
          refine le_antisymm ?_ ?_
          · have h := Nat.floor_le (show (0 : ℝ) ≤ (b : ℝ) / 2 by positivity)
            rw [le_div_iff₀ (by norm_num)] at h
            have hnat : ⌊(b : ℝ) / 2⌋₊ * 2 ≤ b := by exact_mod_cast h
            omega
          · exact Nat.le_floor (by
              rw [le_div_iff₀ (by norm_num)]
              exact_mod_cast Nat.div_mul_le_self b 2)
        rw [hfl]; congr 1; ext u
        simp only [mem_filter, mem_Icc]
        refine ⟨fun ⟨⟨hu2, hub⟩, ⟨hq2, hq7⟩, hmf⟩ ↦ ⟨⟨hu2, hub⟩, hmf, ?_⟩,
          fun ⟨⟨hu2, hub⟩, hmf, hgt⟩ ↦ ⟨⟨hu2, hub⟩, ⟨?_, ?_⟩, hmf⟩⟩
        · have : b < 8 * u := by
            by_contra! h; have : 8 ≤ b / u := (Nat.le_div_iff_mul_le (by omega)).mpr h; omega
          have hreal : (b : ℝ) < 8 * (u : ℝ) := by exact_mod_cast this
          linarith
        · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        · have hreal : (b : ℝ) < 8 * (u : ℝ) := by linarith
          have hnat : b < 8 * u := by exact_mod_cast hreal
          by_contra! h8
          have : 8 * u ≤ b := (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
          omega
      rw [hA_eq]
      have hP_ge1 {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : 125000000 ≤ tP ℓ := by
        rw [← tP_one htP]
        rcases eq_or_lt_of_le hℓ with rfl | hlt
        · exact le_rfl
        · exact (tP_strictMono htP le_rfl hlt).le
      by_cases hb7 : b ≤ 7
      · -- Subcase 2a: 2 ≤ b ≤ 7
        have hzero : ∑ ℓ ∈ Icc 1 j, tDel ℓ * winU (tP ℓ) ((b : ℝ) / 2) = 0 :=
          sum_eq_zero fun ℓ hℓ ↦ by
            rw [hwU_zero (by
              have : (125000000 : ℝ) ≤ (tP ℓ : ℝ) := by
                have h125 : (125000000 : ℝ) ≤ (tP ℓ : ℝ) := by exact_mod_cast hP_ge1 (mem_Icc.mp hℓ).1
                linarith
              have : (b : ℝ) ≤ 7 := by exact_mod_cast hb7
              linarith), mul_zero]
        have hw : Wext m b = W 4 b - ∑ ℓ ∈ Icc 1 j, tDel ℓ := by
          simp only [Wext, if_neg hm4, if_pos (mem_Icc.mpr ⟨hb, hb7⟩), j]
        rw [hzero, sub_zero, hw]
        linarith [(hB2 b (mem_Icc.mpr ⟨hb, hb7⟩)).2, hsum_le_c4 hjN]
      · by_cases hb2P : b < 250000000
        · -- Subcase 2b: 8 ≤ b < 2 P₁
          have hzero : ∑ ℓ ∈ Icc 1 j, tDel ℓ * winU (tP ℓ) ((b : ℝ) / 2) = 0 :=
            sum_eq_zero fun ℓ hℓ ↦ by
              rw [hwU_zero (by
                have h1 : (125000000 : ℝ) ≤ (tP ℓ : ℝ) := by
                  exact_mod_cast hP_ge1 (mem_Icc.mp hℓ).1
                have h2 : (b : ℝ) < 2 * (125000000 : ℝ) := by exact_mod_cast hb2P
                linarith), mul_zero]
          have hw : Wext m b = W 4 b := by
            simp only [Wext, if_neg hm4, if_neg (show b ∉ Icc 2 7 by simp [mem_Icc]; omega)]
          rw [hzero, sub_zero, hw]; exact hB1 4 (by decide) b hb
        · -- Subcase 2c: b ≥ 2 P₁
          have hb_ge : 250000000 ≤ b := by omega
          obtain ⟨hL1, _, hLgt⟩ := tL_spec htP htL hb_ge
          set L := tL b
          set J := Nat.min j L
          have htrunc : ∑ ℓ ∈ Icc 1 j, tDel ℓ * winU (tP ℓ) ((b : ℝ) / 2) =
              ∑ ℓ ∈ Icc 1 J, (tY ℓ + tY ℓ * tG ℓ ((b : ℝ) / 2)) := by
            have hsubJ : Icc 1 J ⊆ Icc 1 j := Icc_subset_Icc_right (min_le_left j L)
            rw [← sum_subset hsubJ (fun ℓ hℓ hnot ↦ by
              have hgtL : L + 1 ≤ ℓ := by
                have h1 := mem_Icc.mp hℓ
                have h2 : ¬ ℓ ≤ min j L := fun h ↦ hnot (mem_Icc.mpr ⟨h1.1, h⟩)
                rw [le_min_iff, not_and_or] at h2
                omega
              have hPge : tP (L + 1) ≤ tP ℓ := by
                rcases eq_or_lt_of_le hgtL with rfl | hlt
                · exact le_rfl
                · exact (tP_strictMono htP (by omega) hlt).le
              have hltP : (b : ℝ) / 2 < (tP ℓ : ℝ) := by
                have hnat : b < 2 * tP ℓ := by have := hLgt.trans_le hPge; omega
                have hreal : (b : ℝ) < 2 * (tP ℓ : ℝ) := by exact_mod_cast hnat
                linarith
              rw [hwU_zero hltP, mul_zero])]
            refine sum_congr rfl fun ℓ _ ↦ ?_
            have hden : 0 < mD (tP ℓ : ℝ) * Real.log 4 :=
              mul_pos (hmD_pos _) (Real.log_pos (by norm_num))
            simp only [tDel, tG]
            field_simp; ring
          have hw_nn : 0 ≤ Wext m b := hWext_nn m hm b
          rw [htrunc, sum_add_distrib, hsum_tY]
          have hg_le : ∑ ℓ ∈ Icc 1 J, tY ℓ * tG ℓ ((b : ℝ) / 2) ≤
              ∑ ℓ ∈ Icc 1 L, tY ℓ * max 0 (tG ℓ ((b : ℝ) / 2)) :=
            (sum_le_sum fun ℓ hℓ ↦ mul_le_mul_of_nonneg_left (le_max_right _ _)
              htY_nn).trans
              (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (min_le_right j L))
                fun ℓ hℓ _ ↦ mul_nonneg htY_nn (le_max_left _ _))
          have hbase_le : Λ₄ - dualA 4 b ≤ max 0 (Λ₄ - dualA 4 b) := le_max_right _ _
          have hZ_ge : Z L ≤ Z J := hZ_antitone (min_le_right j L)
          have hD_b := hD' b hb_ge
          have hε_eq : ε₀ = Λ₄ - 1 := rfl
          nlinarith
  -- Apply Proposition 1.3 and compute the exact objective + C_W upper bound
  have hmain :=
    divisibility_chain_dual (fun _ ↦ rfl) (fun _ ↦ rfl) hpiC0 hpiC_pos hdvd Wext hWext_nn hWext_supp hWext_dual hn hA
  -- Density identities for α_m = cAlpha m
  have h210_dvd : 210 ∣ piC (4 + N) := by
    rw [hpiC_last, ← h210_eq]
    exact primLt_dvd (hP1_ge8.trans (by
      rcases eq_or_lt_of_le hN with rfl | hlt
      · exact le_rfl
      · exact (tP_strictMono htP le_rfl hlt).le))
  have hα_base (k : ℕ) (hk : k ≤ 3) : cAlpha k = aBase k := by
    dsimp only [cAlpha]
    have hflt : (Icc 1 (piC (4 + N))).filter (fun r ↦ cBeta r = k) =
        (Icc 1 (piC (4 + N))).filter (fun r ↦ beta4 r = k) := by
      ext r; simp only [mem_filter, and_congr_right_iff]; intro _
      rw [← hβ_min4 r, min_def]; split_ifs <;> omega
    rw [hflt]
    exact beta4_card_div hb4 haN hk h210_dvd hpiC_pos
  have hα_tail_sum : ∑ m ∈ Icc 4 (4 + N), cAlpha m = aBase 4 := by
    dsimp only [cAlpha]
    rw [← sum_div, ← Nat.cast_sum]
    have hdisj_f : (Icc 4 (4 + N) : Set ℕ).PairwiseDisjoint
        (fun m ↦ (Icc 1 (piC (4 + N))).filter (fun r ↦ cBeta r = m)) :=
      fun m₁ _ m₂ _ hne ↦ disjoint_left.mpr fun r h1 h2 ↦
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← card_biUnion hdisj_f]
    have hbiU : (Icc 4 (4 + N)).biUnion
          (fun m ↦ (Icc 1 (piC (4 + N))).filter (fun r ↦ cBeta r = m)) =
        (Icc 1 (piC (4 + N))).filter (fun r ↦ Nat.Coprime r (primLt 8)) := by
      ext r; simp only [mem_biUnion, mem_Icc, mem_filter]
      obtain ⟨hble, hbsp⟩ := chainBeta_spec (fun _ ↦ rfl) hpiC0 hdvd r
      have h4iff : 4 ≤ cBeta r ↔ Nat.Coprime r (primLt 8) := by
        rw [hbsp 4 (by omega), h210_eq]; rfl
      exact ⟨fun ⟨m, ⟨hm4, _⟩, hrI, hrm⟩ ↦ ⟨hrI, h4iff.mp (by omega)⟩,
        fun ⟨hrI, hc⟩ ↦ ⟨cBeta r, ⟨h4iff.mpr hc, hble⟩, hrI, rfl⟩⟩
    have hd8 : (∏ p ∈ (range 8).filter Nat.Prime, p) ∣ piC (4 + N) := by
      change primLt 8 ∣ piC (4 + N); rw [h210_eq]; exact h210_dvd
    rw [hbiU, card_coprime_div_eq_mD hd8 hpiC_pos]
    dsimp only [aBase]; rw [haN 4]
    rw [Nat.ceil_natCast]
    have : (range 8).filter Nat.Prime = {2, 3, 5, 7} := by decide
    rw [this]; norm_num
  have hα_ge_ell (ℓ : ℕ) (hℓ : ℓ ∈ Icc 1 N) :
      ∑ j ∈ Icc ℓ N, cAlpha (4 + j) = mD (tP ℓ : ℝ) := by
    obtain ⟨hℓ1, hℓN⟩ := mem_Icc.mp hℓ
    dsimp only [cAlpha]
    rw [← sum_div, ← Nat.cast_sum]
    have hdisj_f : (Icc ℓ N : Set ℕ).PairwiseDisjoint
        (fun j ↦ (Icc 1 (piC (4 + N))).filter (fun r ↦ cBeta r = 4 + j)) :=
      fun j₁ _ j₂ _ hne ↦ disjoint_left.mpr fun r h1 h2 ↦
        hne (Nat.add_left_cancel ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))
    rw [← card_biUnion hdisj_f]
    have hbiU : (Icc ℓ N).biUnion
          (fun j ↦ (Icc 1 (piC (4 + N))).filter (fun r ↦ cBeta r = 4 + j)) =
        (Icc 1 (piC (4 + N))).filter (fun r ↦ Nat.Coprime r (primLt (tP ℓ))) := by
      ext r; simp only [mem_biUnion, mem_Icc, mem_filter]
      obtain ⟨hble, hbsp⟩ := chainBeta_spec (fun _ ↦ rfl) hpiC0 hdvd r
      have hiff : 4 + ℓ ≤ cBeta r ↔ Nat.Coprime r (primLt (tP ℓ)) := by
        rw [hbsp (4 + ℓ) (by omega)]
        simp only [piC, show ¬ 4 + ℓ ≤ 4 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      exact ⟨fun ⟨j, ⟨hjℓ, _⟩, hrI, hrj⟩ ↦ ⟨hrI, hiff.mp (by omega)⟩,
        fun ⟨hrI, hc⟩ ↦ ⟨cBeta r - 4,
          ⟨by have := hiff.mpr hc; omega, by have : cBeta r ≤ 4 + N := (chainBeta_spec (cBeta := cBeta) (fun _ ↦ rfl) hpiC0 hdvd r).1; omega⟩, hrI, by have := hiff.mpr hc; omega⟩⟩
    have hPℓ_dvd : primLt (tP ℓ) ∣ piC (4 + N) := by
      rw [hpiC_last]
      rcases eq_or_lt_of_le hℓN with rfl | hlt
      · exact dvd_rfl
      · exact primLt_dvd (tP_strictMono htP hℓ1 hlt).le
    have hPℓ2 : 2 ≤ tP ℓ := le_trans (by decide) (hP1_ge8.trans (by
      rcases eq_or_lt_of_le hℓ1 with rfl | hlt
      · exact le_rfl
      · exact (tP_strictMono htP le_rfl hlt).le))
    rw [hbiU, card_coprime_div_eq_mD hPℓ_dvd hpiC_pos, ← hmD]
  -- Telescoping sum ∑_{q=2}^7 log((q+1)/q) = log 4
  have hlog4_sum : ∑ q ∈ Icc (2 : ℕ) 7, Real.log (((q : ℝ) + 1) / (q : ℝ)) = Real.log 4 := by
    have : Icc (2 : ℕ) 7 = {2, 3, 4, 5, 6, 7} := by decide
    rw [this]
    simp only [sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5, 6, 7} : Finset ℕ)),
      sum_insert (by decide : (3 : ℕ) ∉ ({4, 5, 6, 7} : Finset ℕ)),
      sum_insert (by decide : (4 : ℕ) ∉ ({5, 6, 7} : Finset ℕ)),
      sum_insert (by decide : (5 : ℕ) ∉ ({6, 7} : Finset ℕ)),
      sum_insert (by decide : (6 : ℕ) ∉ ({7} : Finset ℕ)),
      sum_singleton]
    push_cast
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  -- Split Icc 0 (4 + N) into Icc 0 3 and Icc 4 (4 + N)
  have hsplit_Icc (f : ℕ → ℝ) :
      ∑ m ∈ Icc 0 (4 + N), f m = (∑ k ∈ Icc 0 3, f k) + ∑ m ∈ Icc 4 (4 + N), f m := by
    have hun : Icc 0 (4 + N) = Icc 0 3 ∪ Icc 4 (4 + N) := by
      ext m; simp only [mem_Icc, mem_union]; omega
    rw [hun, sum_union (disjoint_left.mpr fun m h1 h2 ↦ by
      have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega)]
  have hsplit_tail (f : ℕ → ℝ) :
      ∑ m ∈ Icc 4 (4 + N), f m = f 4 + ∑ j ∈ Icc 1 N, f (4 + j) := by
    have h1 : Icc 4 (4 + N) = insert 4 (Icc 5 (4 + N)) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    rw [h1, sum_insert (by simp)]
    congr 1
    refine sum_nbij' (fun m ↦ m - 4) (fun j ↦ 4 + j)
      (fun m hm ↦ by
        have := mem_Icc.mp (mem_coe.mp hm); exact mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩))
      (fun j hj ↦ by
        have := mem_Icc.mp (mem_coe.mp hj); exact mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩))
      (fun m hm ↦ by have := (mem_Icc.mp (mem_coe.mp hm)).1; omega)
      (fun j _ ↦ by omega)
      (fun m hm ↦ by
        have := (mem_Icc.mp (mem_coe.mp hm)).1
        exact congrArg f (by omega))
  -- Exact objective identity: ∑_{m=0}^{4+N} α_m I_m = 1 + ε₀ * Z_N
  let Ibase (k : ℕ) : ℝ := ∑ q ∈ Icc 2 B₀, W k q * Real.log (((q : ℝ) + 1) / (q : ℝ))
  have hI_ext (j : ℕ) (hj : j ∈ Icc 1 N) :
      ∑ q ∈ Icc 2 B₀, Wext (4 + j) q * Real.log (((q : ℝ) + 1) / (q : ℝ)) =
        Ibase 4 - Real.log 4 * ∑ ℓ ∈ Icc 1 j, tDel ℓ := by
    have hsub7 : Icc 2 7 ⊆ Icc 2 B₀ := Icc_subset_Icc_right hB₀
    have hpt : ∀ q ∈ Icc 2 B₀,
        Wext (4 + j) q * Real.log (((q : ℝ) + 1) / (q : ℝ)) =
          W 4 q * Real.log (((q : ℝ) + 1) / (q : ℝ)) -
            (if q ∈ Icc 2 7 then (∑ ℓ ∈ Icc 1 j, tDel ℓ) *
              Real.log (((q : ℝ) + 1) / (q : ℝ)) else 0) := by
      intro q _
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      simp only [Wext, show ¬ 4 + j ≤ 4 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
      split_ifs <;> ring
    rw [sum_congr rfl hpt, sum_sub_distrib]
    congr 1
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub7, ← mul_sum, hlog4_sum,
      mul_comm]
  have hobj : ∑ m ∈ Icc 0 (4 + N), cAlpha m *
        ∑ q ∈ Icc 2 B₀, Wext m q * Real.log (((q : ℝ) + 1) / (q : ℝ)) =
      1 + ε₀ * Z N := by
    rw [hsplit_Icc]
    have hhead : ∑ k ∈ Icc 0 3, cAlpha k *
          ∑ q ∈ Icc 2 B₀, Wext k q * Real.log (((q : ℝ) + 1) / (q : ℝ)) =
        ∑ k ∈ range 4, aBase k * Ibase k := by
      have : Icc 0 3 = range 4 := by decide
      rw [this]
      refine sum_congr rfl fun k hk ↦ ?_
      have hk3 : k ≤ 3 := by have := mem_range.mp hk; omega
      rw [hα_base k hk3]
      congr 1; refine sum_congr rfl fun q _ ↦ by simp only [Wext, show k ≤ 4 by omega, ↓reduceIte]
    have htail : ∑ m ∈ Icc 4 (4 + N), cAlpha m *
          ∑ q ∈ Icc 2 B₀, Wext m q * Real.log (((q : ℝ) + 1) / (q : ℝ)) =
        aBase 4 * Ibase 4 - ∑ ℓ ∈ Icc 1 N, tY ℓ := by
      have h1 : ∑ m ∈ Icc 4 (4 + N), cAlpha m *
            ∑ q ∈ Icc 2 B₀, Wext m q * Real.log (((q : ℝ) + 1) / (q : ℝ)) =
          (∑ m ∈ Icc 4 (4 + N), cAlpha m) * Ibase 4 -
            Real.log 4 * ∑ j ∈ Icc 1 N, cAlpha (4 + j) *
              ∑ ℓ ∈ Icc 1 j, tDel ℓ := by
        rw [hsplit_tail, hsplit_tail (cAlpha)]
        have h4 : ∑ q ∈ Icc 2 B₀, Wext 4 q * Real.log (((q : ℝ) + 1) / (q : ℝ)) = Ibase 4 :=
          sum_congr rfl fun q _ ↦ by simp only [Wext, le_rfl, ↓reduceIte]
        rw [h4, sum_congr rfl fun j hj ↦ by rw [hI_ext j hj]]
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, mul_sum]
        have : ∑ x ∈ Icc 1 N, cAlpha (4 + x) *
              (Real.log 4 * ∑ ℓ ∈ Icc 1 x, tDel ℓ) =
            ∑ x ∈ Icc 1 N, Real.log 4 * (cAlpha (4 + x) *
              ∑ ℓ ∈ Icc 1 x, tDel ℓ) :=
          sum_congr rfl fun x _ ↦ by ring
        simp_rw [← mul_sum] at this ⊢
        linarith
      rw [h1, hα_tail_sum]
      congr 1
      have habel : ∑ j ∈ Icc 1 N, cAlpha (4 + j) *
            ∑ ℓ ∈ Icc 1 j, tDel ℓ =
          ∑ ℓ ∈ Icc 1 N, tDel ℓ *
            ∑ j ∈ Icc ℓ N, cAlpha (4 + j) := by
        calc
          _ = ∑ j ∈ Icc 1 N, ∑ ℓ ∈ Icc 1 N,
                if ℓ ≤ j then cAlpha (4 + j) * tDel ℓ else 0 := by
              refine sum_congr rfl fun j hj ↦ ?_
              rw [mul_sum, ← sum_filter]
              congr 1; ext ℓ; simp only [mem_filter, mem_Icc]
              have := (mem_Icc.mp hj).2; omega
          _ = _ := by
              rw [sum_comm]
              refine sum_congr rfl fun ℓ hℓ ↦ ?_
              rw [mul_sum, ← sum_filter]
              have hfeq : (Icc 1 N).filter (fun j ↦ ℓ ≤ j) = Icc ℓ N := by
                ext j; simp only [mem_filter, mem_Icc]; have := (mem_Icc.mp hℓ).1; omega
              rw [hfeq]
              exact sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [habel, mul_sum]
      refine sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [hα_ge_ell ℓ hℓ]; dsimp only [tDel]
      have hDne : mD (tP ℓ : ℝ) ≠ 0 := (hmD_pos _).ne'
      have hl4ne : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
    have hΛ_eq : (∑ k ∈ range 4, aBase k * Ibase k) + aBase 4 * Ibase 4 = Λ₄ := by
      rw [hΛ, sum_range_succ (n := 4)]
    rw [hhead, htail, hsum_tY]
    have hε_def : ε₀ = Λ₄ - 1 := rfl
    linarith
  -- Remainder constant bound: ≤ (∑ j ∈ range 5, aBase j * ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * W j q)
  have hcw : ∑ m ∈ Icc 0 (4 + N), cAlpha m *
        ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * Wext m q ≤ (∑ j ∈ range 5, aBase j * ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * W j q) := by
    let Cbase (k : ℕ) : ℝ := ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * W k q
    have hle1 : ∑ m ∈ Icc 0 (4 + N), cAlpha m *
          ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * Wext m q ≤
        ∑ m ∈ Icc 0 (4 + N), cAlpha m * Cbase (min 4 m) :=
      sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
        (sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
          (hWext_le m (mem_Icc.mp hm).2 q) (by positivity))
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have heq1 : ∑ m ∈ Icc 0 (4 + N), cAlpha m * Cbase (min 4 m) =
        (∑ j ∈ range 5, aBase j * ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * W j q) := by
      rw [hsplit_Icc]
      have hh : ∑ k ∈ Icc 0 3, cAlpha k * Cbase (min 4 k) =
          ∑ k ∈ range 4, aBase k * Cbase k := by
        rw [show Icc 0 3 = range 4 by decide]
        refine sum_congr rfl fun k hk ↦ by
          have hk3 : k ≤ 3 := by have := mem_range.mp hk; omega
          rw [hα_base k hk3, min_eq_right (by omega)]
      have ht : ∑ m ∈ Icc 4 (4 + N), cAlpha m * Cbase (min 4 m) =
          aBase 4 * Cbase 4 := by
        have : ∑ m ∈ Icc 4 (4 + N), cAlpha m * Cbase (min 4 m) =
            (∑ m ∈ Icc 4 (4 + N), cAlpha m) * Cbase 4 := by
          rw [sum_mul]
          exact sum_congr rfl fun m hm ↦ by rw [min_eq_left (mem_Icc.mp hm).1]
        rw [this, hα_tail_sum]
      rw [hh, ht, sum_range_succ (n := 4)]
    exact hle1.trans_eq heq1
  have hcw' : (∑ j ∈ Icc 0 (4 + N), cAlpha j * ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * Wext j q) ≤
      ∑ j ∈ range 5, ((alphaNum j : ℝ) / 210) * ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * W j q := hcw
  change ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤
    1 + ε₀ * Z N + (primLt (tP N) : ℝ) / (2 * (n : ℝ)) *
      ∑ j ∈ range 5, ((alphaNum j : ℝ) / 210) * ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * W j q
  have hmain0 : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤
      (∑ m ∈ Icc 0 (4 + N), cAlpha m * ∑ q ∈ Icc 2 B₀, Wext m q * Real.log (((q : ℝ) + 1) / (q : ℝ))) +
        (piC (4 + N) : ℝ) / (2 * (n : ℝ)) *
          ∑ j ∈ Icc 0 (4 + N), cAlpha j * ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * Wext j q := hmain
  have hmain' : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤
      1 + ε₀ * Z N + (primLt (tP N) : ℝ) / (2 * (n : ℝ)) *
        ∑ j ∈ Icc 0 (4 + N), cAlpha j * ∑ q ∈ Icc 2 B₀, ((q : ℝ) + 1) * Wext j q := by
    rw [hobj, hpiC_last] at hmain0; exact hmain0
  have hcoef_nn : (0 : ℝ) ≤ (primLt (tP N) : ℝ) / (2 * (n : ℝ)) :=
    div_nonneg (Nat.cast_nonneg _) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hcw' hcoef_nn]


end

/-- Combining the Chebyshev and Mertens estimates (`H1`), the linear-sieve rough-window tail
(`H2`), the mod-210 base dual weights (`H3`), and the decaying tail-drive closure (`H4`)
yields Erdős Problem 542 in asymptotic `1 + o(1)` form. -/
theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos542.erdos_542.variants.one_add_little_o := by
  intro h1 h2 h3 h4
  obtain ⟨hψ1, hψ2, hm1, hm2, hkap, hmu0, hz84⟩ := h1
  have hsieve := h2 hkap hmu0 hz84 hm1.1 hm1.2
  obtain ⟨B₀, W, hB₀, hW_nn, hW_supp, hB1, hB2, hε_lo, hε_hi, htv⟩ := h3
  let beta4 : ℕ → ℕ := fun u ↦
    if Nat.gcd u 210 = 1 then 4 else if Nat.gcd u 30 = 1 then 3
    else if Nat.gcd u 6 = 1 then 2 else if Nat.gcd u 2 = 1 then 1 else 0
  let alphaNum : ℕ → ℕ := fun j ↦
    if j = 0 then 105 else if j = 1 then 35 else if j = 2 then 14
    else if j = 3 then 8 else 48
  let dualA : ℕ → ℕ → ℝ := fun k b ↦
    ∑ u ∈ Finset.Icc 2 (b / 2), W (min k (beta4 u)) (b / u) / (u : ℝ)
  let Λ₄ : ℝ := ∑ j ∈ Finset.range 5, ((alphaNum j : ℝ) / 210) *
    ∑ q ∈ Finset.Icc 2 B₀, W j q * Real.log (((q : ℝ) + 1) / (q : ℝ))
  let mD : ℝ → ℝ := fun x ↦ ∏ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))
  let winU : ℕ → ℝ → ℝ := fun P x ↦
    ∑ u ∈ (Finset.Icc 2 ⌊x⌋₊).filter (fun u : ℕ ↦ P ≤ u.minFac ∧ x < 4 * (u : ℝ)), 1 / (u : ℝ)
  let R1 : ℝ := Real.log (125000000 : ℝ)
  let tP : ℕ → ℕ := fun ℓ ↦ ⌈Real.exp (R1 * Real.exp (((ℓ - 1 : ℕ) : ℝ) * (1 / 100)))⌉₊
  let tL : ℕ → ℕ := fun b ↦ ((Finset.Icc 1 (b / 2)).filter (fun ℓ ↦ tP ℓ ≤ b / 2)).sup id
  set ε₀ : ℝ := Λ₄ - 1
  obtain ⟨Z, hZ0, hZ_pos, hZ_anti, hZ_lim, hA_bud, hD_raw⟩ :=
    h4 hψ1 hψ2 hm1 hm2 hsieve ε₀ hε_lo hε_hi
  have hε_pos : 0 < ε₀ := by linarith
  have hD' : ∀ b : ℕ, 250000000 ≤ b →
      max 0 (Λ₄ - dualA 4 b) +
        ∑ ℓ ∈ Finset.Icc 1 (tL b),
          ε₀ * (Z (ℓ - 1) - Z ℓ) *
            max 0 (winU (tP ℓ) ((b : ℝ) / 2) / (mD (tP ℓ : ℝ) * Real.log 4) - 1) ≤
        ε₀ * Z (tL b) := by
    intro b hb
    have hmax : max 0 (Λ₄ - dualA 4 b) ≤ 8500 / (b : ℝ) :=
      max_le (by positivity) (by linarith [(abs_le.mp (htv b hb)).1])
    linarith [hD_raw b hb]
  let CW : ℝ := ∑ j ∈ Finset.range 5, ((alphaNum j : ℝ) / 210) *
    ∑ q ∈ Finset.Icc 2 B₀, ((q : ℝ) + 1) * W j q
  have hCW_nn : 0 ≤ CW :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun q _ ↦
        mul_nonneg (by positivity) (hW_nn j (Finset.mem_range.mp hj) q))
  let Nof : ℕ → ℕ := fun n ↦
    ((Finset.Icc 1 n).filter (fun m ↦ 4 ^ (tP m) ≤ Nat.sqrt n)).sup id
  let o : ℕ → ℝ := fun n ↦
    if 1 ≤ Nof n then ε₀ * Z (Nof n) + CW / (2 * Real.sqrt (n : ℝ))
    else ∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / (a : ℝ)
  have hN_tend : Filter.Tendsto Nof Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    let K : ℕ := max 1 M
    refine ⟨max K ((4 ^ (tP K)) * (4 ^ (tP K))), fun n hn ↦ ?_⟩
    have h1 : 1 ≤ K := le_max_left 1 M
    have hKn : K ≤ n := (le_max_left _ _).trans hn
    have hsq : 4 ^ (tP K) ≤ Nat.sqrt n :=
      Nat.le_sqrt.mpr ((le_max_right _ _).trans hn)
    have hmem : K ∈ (Finset.Icc 1 n).filter (fun m ↦ 4 ^ (tP m) ≤ Nat.sqrt n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hKn⟩, hsq⟩
    exact (le_max_right 1 M).trans (Finset.le_sup (f := id) hmem)
  refine ⟨o, ?_, ?_⟩
  · have ht1 : Filter.Tendsto (fun n : ℕ ↦ ε₀ * Z (Nof n)) Filter.atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_def] using (hZ_lim.comp hN_tend).const_mul ε₀
    have hsqrt_top : Filter.Tendsto (fun n : ℕ ↦ 2 * Real.sqrt (n : ℝ))
        Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨⌈(max 0 b) ^ 2⌉₊, fun n hn ↦ ?_⟩
      have hsq : max 0 b ≤ Real.sqrt (n : ℝ) :=
        Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (by exact_mod_cast hn))
      linarith [le_max_right 0 b, Real.sqrt_nonneg (n : ℝ)]
    have ht2 : Filter.Tendsto (fun n : ℕ ↦ CW / (2 * Real.sqrt (n : ℝ)))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hsqrt_top
    have hsum : Filter.Tendsto
        (fun n : ℕ ↦ ε₀ * Z (Nof n) + CW / (2 * Real.sqrt (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [add_zero] using ht1.add ht2
    refine hsum.congr' ?_
    filter_upwards [hN_tend.eventually (Filter.eventually_ge_atTop 1)] with n hn
    simp only [o, if_pos hn]
  · intro n A hA
    by_cases hN1 : 1 ≤ Nof n
    · simp only [o, if_pos hN1]
      set F := (Finset.Icc 1 n).filter (fun m ↦ 4 ^ (tP m) ≤ Nat.sqrt n)
      have hne : F.Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        have : Nof n = 0 := by simp [Nof, F, hem]
        omega
      obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup F hne id
      have hmem : Nof n ∈ F := by simpa only [Nof, F, id] using hsup.symm ▸ hm
      obtain ⟨hIn, h4le⟩ := Finset.mem_filter.mp hmem
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hIn).1.trans (Finset.mem_Icc.mp hIn).2
      have htd := tail_drive_bound hB₀ W Z hZ0 hZ_pos hZ_anti hW_nn hW_supp
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ ↦ fun _ ↦ rfl) (fun _ ↦ fun _ ↦ rfl) rfl hε_pos hB1 hB2 hA_bud hD' hN1 hn1 hA
      have hprim_le : ((∏ p ∈ (Finset.range (tP (Nof n))).filter Nat.Prime, p : ℕ) : ℝ) ≤
          Real.sqrt (n : ℝ) := by
        have hnat : (∏ p ∈ (Finset.range (tP (Nof n))).filter Nat.Prime, p) ≤ Nat.sqrt n :=
          (primLt_le_four_pow (tP (Nof n))).trans h4le
        have hcast : ((∏ p ∈ (Finset.range (tP (Nof n))).filter Nat.Prime, p : ℕ) : ℝ) ≤
            (Nat.sqrt n : ℝ) := by exact_mod_cast hnat
        refine hcast.trans (Real.le_sqrt_of_sq_le ?_)
        rw [sq]; exact_mod_cast Nat.sqrt_le n
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hdiv : ((∏ p ∈ (Finset.range (tP (Nof n))).filter Nat.Prime, p : ℕ) : ℝ) /
            (2 * (n : ℝ)) ≤ 1 / (2 * Real.sqrt (n : ℝ)) := by
        calc _ ≤ Real.sqrt (n : ℝ) / (2 * (n : ℝ)) :=
              div_le_div_of_nonneg_right hprim_le (by positivity)
          _ = 1 / (2 * Real.sqrt (n : ℝ)) := by
              rw [div_eq_div_iff (by positivity) (by positivity)]
              nlinarith [Real.mul_self_sqrt hn_pos.le]
      have hrem : ((∏ p ∈ (Finset.range (tP (Nof n))).filter Nat.Prime, p : ℕ) : ℝ) /
            (2 * (n : ℝ)) * CW ≤ CW / (2 * Real.sqrt (n : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hdiv hCW_nn
        simpa only [one_div_mul_eq_div] using this
      linarith
    · simp only [o, if_neg hN1]
      have hsub : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ ∑ a ∈ Finset.Icc 1 n, (1 : ℝ) / (a : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hA.1 fun _ _ _ ↦ by positivity
      linarith

end OMA.R_Erdos542_erdos_542_variants_one_add_little_o_R4
