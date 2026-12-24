import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R3.H1.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R4.H1.R3.H1
-- Credit: @megasnappyjay

/-!
# Amplified density increment and fixed-density Szemeredi reduction for dyadic shell bound (j+1)^3 |B| <= C 4^j (k >= 4)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3_H1_R2

open Erdos142 Filter Real
open scoped Topology

/-- Amplified geometric `k`-AP density increment for `k >= 4`: a sparse `k`-AP-free
subset of `[1, N]` with sufficient double-logarithmic length budget admits a
subprogression on which `p = max 2 (log (2N / |S|))` contracts by `1 - eta` while
losing at most `K * p ^ beta` in `log (log N)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    ∃ (β η K T R₀ : ℝ), 0 < β ∧ β < 1 ∧ 0 < η ∧ η < 1 ∧ 0 < K ∧
      ∀ (N : ℕ) (S : Finset ℕ),
        2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
        T < p → K * p ^ β + R₀ ≤ Real.log (Real.log (N : ℝ)) →
        ∃ (a q M : ℕ), 0 < q ∧ 2 ≤ M ∧
          (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
          let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
          let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
          0 < U.card ∧ p' ≤ (1 - η) * p ∧
            Real.log (Real.log (N : ℝ)) - K * p ^ β ≤ Real.log (Real.log (M : ℝ))

/-- Classical fixed-density Szemeredi theorem for progression lengths `k >= 4`:
every subset of `[1, N]` of density at least `delta > 0` contains a `k`-AP once `N` is
sufficiently large. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ (N : ℕ) (S : Finset ℕ),
    N₀ ≤ N → S ⊆ Finset.Icc 1 N → δ * (N : ℝ) ≤ (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      S.card = r k N := by
  let c : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hnon : c.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hprogression
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hprogression)).elim
  have hbound : BddAbove c := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hs, _, rfl⟩
    exact (Finset.card_mono hs).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hnon hbound
  exact ⟨S, hS, hfree, hcard⟩

lemma eliminate_descent {X : Type} (p : X → ℝ) (P : X → Prop)
    (hp : ∀ x, 0 ≤ p x)
    (decrease : ∀ x, P x → ∃ y, P y ∧ p y + 1 ≤ p x) :
    ∀ x, ¬ P x := by
  suffices H : ∀ n : ℕ, ∀ x, P x → ⌊p x⌋₊ = n → False from
    fun x hx ↦ H _ x hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hx he
    obtain ⟨y, hy, hdrop⟩ := decrease x hx
    have hlt : ⌊p y⌋₊ < ⌊p x⌋₊ := (Nat.floor_lt (hp y)).mpr (by
      linarith [Nat.lt_floor_add_one (p x)])
    exact ih _ (by simpa only [he] using hlt) y hy rfl

lemma progression_preimage_free {k a q M : ℕ} {S : Finset ℕ}
    (hk : 4 ≤ k) (hq : 0 < q)
    (hfree : ¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k, b + i * d ∈ S) :
    ¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k,
      b + i * d ∈ (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S) := by
  rintro ⟨b, d, hd, hmem⟩
  apply hfree
  have hb1 : 1 ≤ b := by simpa using (Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem 0 (by omega))).1).1
  refine ⟨a + (b - 1) * q, d * q, Nat.mul_pos hd hq, fun i hi ↦ ?_⟩
  have hmi := (Finset.mem_filter.mp (hmem i hi)).2
  have heq : a + (b + i * d - 1) * q = a + (b - 1) * q + i * (d * q) := by
    have : b + i * d - 1 = (b - 1) + i * d := by omega
    rw [this]; ring
  simpa only [heq] using hmi

lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  have h : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) h

lemma nat_lt_of_loglog_lt {M N : ℕ} (hM : 3 ≤ M) (hN : 2 ≤ N)
    (h : Real.log (Real.log (M : ℝ)) < Real.log (Real.log (N : ℝ))) : M < N := by
  have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogM : 1 < Real.log (M : ℝ) :=
    lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hM3)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hloglt : Real.log (M : ℝ) < Real.log (N : ℝ) :=
    (Real.log_lt_log_iff (by linarith) hlogN).mp h
  have hlt : (M : ℝ) < (N : ℝ) :=
    (Real.log_lt_log_iff (by linarith) (by linarith)).mp hloglt
  exact_mod_cast hlt

lemma no_budget_of_inc_szem (hinc : H1) (hszem : H2) {k : ℕ} (hk : 4 ≤ k) :
    ∃ (β C R : ℝ), 0 < β ∧ β < 1 ∧ 0 < C ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) →
        ¬ C * (max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))) ^ β + R ≤
          Real.log (Real.log (N : ℝ)) := by
  obtain ⟨β, η, K, T, R₀, hβ0, hβ1, hη0, hη1, hK, hstep⟩ := hinc k hk
  obtain ⟨N₀, hN₀⟩ := hszem k hk (2 * Real.exp (-T)) (by positivity)
  let θ : ℝ := (1 - η) ^ β
  have h1η0 : 0 < 1 - η := by linarith
  have h1η1 : 1 - η < 1 := by linarith
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos h1η0 β
  have hθ1 : θ < 1 := Real.rpow_lt_one h1η0.le h1η1 hβ0
  have h1θ0 : 0 < 1 - θ := by linarith
  let C : ℝ := K / (1 - θ)
  have hC0 : 0 < C := div_pos hK h1θ0
  have hKC : K ≤ C := by
    rw [show C = K / (1 - θ) from rfl, le_div_iff₀ h1θ0]; nlinarith
  have htel : C * θ + K = C := by dsimp [C]; field_simp [h1θ0.ne']; ring
  let M₀ : ℕ := max 3 N₀
  let R : ℝ := max R₀ (Real.log (Real.log (M₀ : ℝ)) + 1)
  have hR₀R : R₀ ≤ R := le_max_left _ _
  have hRM₀ : Real.log (Real.log (M₀ : ℝ)) < R := by
    have := le_max_right R₀ (Real.log (Real.log (M₀ : ℝ)) + 1); linarith
  refine ⟨β, C, R, hβ0, hβ1, hC0, ?_⟩
  let P : (ℕ × Finset ℕ) → Prop := fun x ↦
    2 ≤ x.1 ∧ x.2 ⊆ Finset.Icc 1 x.1 ∧ 0 < x.2.card ∧
      (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ x.2) ∧
      C * (max 2 (Real.log (2 * (x.1 : ℝ) / (x.2.card : ℝ)))) ^ β + R ≤
        Real.log (Real.log (x.1 : ℝ))
  let pot : (ℕ × Finset ℕ) → ℝ := fun x ↦
    max 2 (Real.log (2 * (x.1 : ℝ) / (x.2.card : ℝ))) / (2 * η)
  have hno : ∀ x, ¬ P x := by
    apply eliminate_descent pot P
    · intro x
      have hp2 : (2 : ℝ) ≤ max 2 (Real.log (2 * (x.1 : ℝ) / (x.2.card : ℝ))) := le_max_left _ _
      exact div_nonneg (by linarith) (by positivity)
    · rintro ⟨N, S⟩ ⟨hN, hS, hcard, hfree, hbud⟩
      set p : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) with hpdef
      have hp2 : (2 : ℝ) ≤ p := le_max_left _ _
      have hp0 : 0 < p := by linarith
      have hpβ0 : 0 ≤ p ^ β := Real.rpow_nonneg hp0.le β
      by_cases hT : T < p
      · have hKbud : K * p ^ β + R₀ ≤ Real.log (Real.log (N : ℝ)) := by
          have : K * p ^ β ≤ C * p ^ β := mul_le_mul_of_nonneg_right hKC hpβ0
          linarith
        obtain ⟨a, q, M, hq, hM, hP, hUcard, hp', hloss⟩ :=
          hstep N S hN hS hcard hfree hT hKbud
        let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
        set p' : ℝ := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ))) with hp'def
        have hp'2 : (2 : ℝ) ≤ p' := le_max_left _ _
        have hp'0 : 0 ≤ p' := by linarith
        have hUsub : U ⊆ Finset.Icc 1 M := Finset.filter_subset _ _
        have hUfree : ¬ ∃ b d : ℕ, 0 < d ∧ ∀ i < k, b + i * d ∈ U :=
          progression_preimage_free (by omega : 4 ≤ k) hq hfree
        have hp'β : p' ^ β ≤ θ * p ^ β := by
          calc p' ^ β ≤ ((1 - η) * p) ^ β := Real.rpow_le_rpow hp'0 hp' hβ0.le
            _ = θ * p ^ β := Real.mul_rpow h1η0.le hp0.le
        have hMbud : C * p' ^ β + R ≤ Real.log (Real.log (M : ℝ)) := by
          have h1 : C * p' ^ β ≤ C * θ * p ^ β := by
            have := mul_le_mul_of_nonneg_left hp'β hC0.le; linarith
          have h2 : C * θ * p ^ β + K * p ^ β = C * p ^ β := by
            calc C * θ * p ^ β + K * p ^ β = (C * θ + K) * p ^ β := by ring
              _ = C * p ^ β := by rw [htel]
          linarith
        have hdrop : pot (M, U) + 1 ≤ pot (N, S) := by
          change p' / (2 * η) + 1 ≤ p / (2 * η)
          have h2η : 0 < 2 * η := by positivity
          rw [show p' / (2 * η) + 1 = (p' + 2 * η) / (2 * η) by field_simp [h2η.ne']]
          exact div_le_div_of_nonneg_right (by nlinarith) h2η.le
        exact ⟨(M, U), ⟨hM, hUsub, hUcard, hUfree, hMbud⟩, hdrop⟩
      · exfalso
        have hpT : p ≤ T := not_lt.mp hT
        have hlogle : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ T :=
          (le_max_right _ _).trans hpT
        have hNpos : 0 < (N : ℝ) := by
          have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        have hSpos : 0 < (S.card : ℝ) := by exact_mod_cast hcard
        have hfracpos : 0 < 2 * (N : ℝ) / (S.card : ℝ) := by positivity
        have hexp : 2 * (N : ℝ) / (S.card : ℝ) ≤ Real.exp T := by
          have := Real.exp_le_exp.mpr hlogle
          rwa [Real.exp_log hfracpos] at this
        have hdens : 2 * Real.exp (-T) * (N : ℝ) ≤ (S.card : ℝ) := by
          have hmul := (div_le_iff₀ hSpos).mp hexp
          have hpos : 0 ≤ Real.exp (-T) := (Real.exp_pos (-T)).le
          have h1 := mul_le_mul_of_nonneg_left hmul hpos
          have h2 : Real.exp (-T) * Real.exp T = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          have h3 : Real.exp (-T) * (Real.exp T * (S.card : ℝ)) = (S.card : ℝ) := by
            rw [← mul_assoc, h2, one_mul]
          linarith
        have hCp0 : 0 ≤ C * p ^ β := mul_nonneg hC0.le hpβ0
        have hloglt : Real.log (Real.log (M₀ : ℝ)) < Real.log (Real.log (N : ℝ)) := by linarith
        have hMN : M₀ < N := nat_lt_of_loglog_lt (le_max_left 3 N₀) hN hloglt
        have hN₀N : N₀ ≤ N := le_trans (le_max_right 3 N₀) hMN.le
        exact hfree (hN₀ N S hN₀N hS hdens)
  intro N S hN hS hcard hfree hbud
  exact hno (N, S) ⟨hN, hS, hcard, hfree, hbud⟩

lemma main_ev : H1 → H2 → ∀ k : ℕ, 4 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) := by
  intro hinc hszem k hk
  obtain ⟨β, C, R, hβ0, hβ1, hC0, hnobud⟩ := no_budget_of_inc_szem hinc hszem hk
  let A : ℝ := 1 / β
  have hA1 : 1 < A := by dsimp [A]; rw [one_lt_div hβ0]; exact hβ1
  have hA0 : 0 < A := by linarith
  have hβA : β * A = 1 := by dsimp [A]; field_simp [hβ0.ne']
  let c₁ : ℝ := (2 * C)⁻¹ ^ A
  have hc₁0 : 0 < c₁ := Real.rpow_pos_of_pos (by positivity) A
  let c : ℝ := c₁ / 2
  have hc0 : 0 < c := by positivity
  refine ⟨A, c, hA1, hc0, ?_⟩
  have hll : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ)) ^ A) atTop atTop :=
    (tendsto_rpow_atTop hA0).comp hll
  have hthresh : ∀ᶠ N : ℕ in atTop,
      max (max 1 (2 * R)) (4 * C * (2 : ℝ) ^ β) < Real.log (Real.log (N : ℝ)) :=
    hll.eventually_gt_atTop _
  have habsorb : ∀ᶠ N : ℕ in atTop, Real.log 2 / c ≤ Real.log (Real.log (N : ℝ)) ^ A :=
    hpow.eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (2 : ℕ), hthresh, habsorb] with N hN hbig hlog2
  obtain ⟨S, hS, hfree, hcard⟩ := extremizer (by omega : 1 < k) N
  rw [← hcard]
  by_cases hzero : S.card = 0
  · rw [hzero, Nat.cast_zero]; positivity
  have hpos : 0 < S.card := Nat.pos_of_ne_zero hzero
  have hnok : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S :=
    no_positive_step (by omega : 1 < k) hfree
  set x : ℝ := Real.log (Real.log (N : ℝ)) with hxdef
  set p : ℝ := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) with hpdef
  have hx1 : 1 < x := lt_of_le_of_lt ((le_max_left 1 (2 * R)).trans (le_max_left _ _)) hbig
  have hx2R : 2 * R < x := lt_of_le_of_lt ((le_max_right 1 (2 * R)).trans (le_max_left _ _)) hbig
  have hx4C : 4 * C * (2 : ℝ) ^ β < x := lt_of_le_of_lt (le_max_right _ _) hbig
  have hfail : x < C * p ^ β + R := lt_of_not_ge (hnobud N S hN hS hpos hnok)
  have hhalf : x / (2 * C) < p ^ β := by
    rw [div_lt_iff₀ (by positivity : 0 < 2 * C)]; linarith
  have h2ltpβ : (2 : ℝ) ^ β < p ^ β := by
    have : (2 : ℝ) ^ β < x / (2 * C) := by
      rw [lt_div_iff₀ (by positivity : 0 < 2 * C)]; linarith
    exact this.trans hhalf
  have hp2lt : (2 : ℝ) < p := by
    by_contra hle
    have hp2 : p ≤ 2 := not_lt.mp hle
    have hp0 : 0 ≤ p := le_trans (by norm_num) (le_max_left 2 _)
    exact not_lt_of_ge (Real.rpow_le_rpow hp0 hp2 hβ0.le) h2ltpβ
  have hpeq : p = Real.log (2 * (N : ℝ) / (S.card : ℝ)) := by
    rcases max_choice 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) with h | h
    · exfalso; linarith
    · exact h
  have hpowp : c₁ * x ^ A ≤ p := by
    have hxC0 : 0 ≤ x / (2 * C) := by positivity
    have h1 := Real.rpow_le_rpow hxC0 hhalf.le hA0.le
    have h2 : (p ^ β) ^ A = p := by
      rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ p), hβA, Real.rpow_one]
    have h3 : (x / (2 * C)) ^ A = c₁ * x ^ A := by
      rw [div_eq_mul_inv, mul_comm x (2 * C)⁻¹, Real.mul_rpow (by positivity) (by linarith)]
    linarith
  have hlog2' : Real.log 2 ≤ c * x ^ A := by
    have := (div_le_iff₀ hc0).mp hlog2; linarith
  have hlogbound : Real.log 2 + c * x ^ A ≤ Real.log (2 * (N : ℝ) / (S.card : ℝ)) := by
    rw [← hpeq]
    have h2c : c₁ = 2 * c := by dsimp [c]; ring
    rw [h2c] at hpowp; linarith
  have hNpos : 0 < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hSpos : 0 < (S.card : ℝ) := by exact_mod_cast hpos
  have hexp : 2 * Real.exp (c * x ^ A) ≤ 2 * (N : ℝ) / (S.card : ℝ) := by
    have h1 := Real.exp_le_exp.mpr hlogbound
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_log (by positivity : 0 < 2 * (N : ℝ) / (S.card : ℝ))] at h1
    exact h1
  have hmul : (S.card : ℝ) * Real.exp (c * x ^ A) ≤ (N : ℝ) := by
    have h1 := (le_div_iff₀ hSpos).mp hexp; nlinarith
  have hfinal := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-c * x ^ A)).le
  have hcancel : Real.exp (c * x ^ A) * Real.exp (-c * x ^ A) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  calc (S.card : ℝ) = (S.card : ℝ) * (Real.exp (c * x ^ A) * Real.exp (-c * x ^ A)) := by
        rw [hcancel, mul_one]
    _ = (S.card : ℝ) * Real.exp (c * x ^ A) * Real.exp (-c * x ^ A) := by ring
    _ ≤ (N : ℝ) * Real.exp (-c * x ^ A) := hfinal

lemma main_dy4 : H1 → H2 → ∀ k : ℕ, 4 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ j : ℕ in atTop,
    (r k (4 ^ j) : ℝ) ≤ (4 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A) := by
  intro h1 h2 k hk
  obtain ⟨A, c, hA, hc, hev⟩ := main_ev h1 h2 k hk
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let c' : ℝ := c / (2 : ℝ) ^ A
  have hc' : 0 < c' := by positivity
  refine ⟨A, c', hA, hc', ?_⟩
  have hlogb : (0 : ℝ) < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hlogm : Tendsto (fun m : ℕ => Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hbm : Tendsto (fun m : ℕ => 4 ^ m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun m hm =>
      le_trans hm (Nat.lt_pow_self (a := 4) (n := m) (by norm_num)).le⟩
  filter_upwards [hbm.eventually_ge_atTop (max 3 N₀), eventually_ge_atTop 4,
    hlogm.eventually_ge_atTop (max 2 (-2 * Real.log (Real.log (4 : ℝ))))] with m hbmN hm4 hlm
  have hNge : N₀ ≤ 4 ^ m := le_trans (le_max_right 3 N₀) hbmN
  have hbound := hN₀ (4 ^ m) hNge
  have hbm_cast : ((4 ^ m : ℕ) : ℝ) = (4 : ℝ) ^ m := by push_cast; rfl
  rw [hbm_cast] at hbound
  refine hbound.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hlogm_ge2 : 2 ≤ Real.log (m : ℝ) := le_trans (le_max_left _ _) hlm
  have hlogm_ge_neg : -2 * Real.log (Real.log (4 : ℝ)) ≤ Real.log (m : ℝ) := le_trans (le_max_right _ _) hlm
  have hll_eq : Real.log (Real.log ((4 : ℝ) ^ m)) =
      Real.log (m : ℝ) + Real.log (Real.log (4 : ℝ)) := by
    rw [Real.log_pow, Real.log_mul (by positivity) hlogb.ne']
  have hll_ge : Real.log (m : ℝ) / 2 ≤ Real.log (Real.log ((4 : ℝ) ^ m)) := by linarith
  have hrpow : (Real.log (m : ℝ) / 2) ^ A ≤ Real.log (Real.log ((4 : ℝ) ^ m)) ^ A :=
    Real.rpow_le_rpow (by linarith) hll_ge (by linarith)
  rw [Real.div_rpow (by linarith) (by norm_num)] at hrpow
  have hmul := mul_le_mul_of_nonneg_left hrpow hc.le
  have hrew : c * (Real.log (m : ℝ) ^ A / (2 : ℝ) ^ A) = c' * Real.log (m : ℝ) ^ A := by
    dsimp [c']; ring
  linarith

lemma isAPFree_of_no_step {k : ℕ} (hk : 1 < k) {T : Finset ℕ}
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T) :
    (T : Set ℕ).IsAPOfLengthFree k := by
  intro s hs ⟨a, d, hcard, hmem⟩
  by_cases hd : d = 0
  · subst hd
    have hsub : s ⊆ {a} := by
      intro x hx; rw [hmem] at hx; obtain ⟨n, _, rfl⟩ := hx; simp
    have hle : s.encard ≤ 1 := (Set.encard_le_encard hsub).trans_eq (Set.encard_singleton a)
    change ENat.card s ≤ 1 at hle
    rwa [hcard] at hle
  · exfalso
    apply hfree
    refine ⟨a, d, Nat.pos_of_ne_zero hd, fun i hi => ?_⟩
    exact hs (by rw [hmem]; exact ⟨i, by exact_mod_cast hi, by simp⟩)

lemma card_le_r_local {k N : ℕ} {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 N) (hfree : (T : Set ℕ).IsAPOfLengthFree k) :
    T.card ≤ r k N := by
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    exact (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨T, hT, hfree, rfl⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3.H1 := by
  intro h1 h2 k hk
  obtain ⟨A, c, hA, hc, hev⟩ := main_dy4 h1 h2 k hk
  have hAm1 : 0 < A - 1 := by linarith
  have htend : Tendsto (fun j : ℕ => Real.log (j : ℝ) ^ (A - 1)) atTop atTop :=
    (tendsto_rpow_atTop hAm1).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev_j : ∀ᶠ j : ℕ in atTop,
      ((j : ℝ) + 1) ^ 3 * (r k (4 ^ j) : ℝ) ≤ (4 : ℝ) ^ j := by
    filter_upwards [hev, eventually_ge_atTop (4 : ℕ), htend.eventually_ge_atTop (6 / c)] with j hj hj4 hpow
    have hj4R : (4 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj4
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hlogj_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by linarith)
    have hlogjp1 : Real.log ((j : ℝ) + 1) ≤ 2 * Real.log (j : ℝ) := by
      have hsq : (j : ℝ) + 1 ≤ (j : ℝ) ^ 2 := by nlinarith
      have h1 := Real.log_le_log (by linarith) hsq
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    have hexp_ge : 3 * Real.log ((j : ℝ) + 1) ≤ c * Real.log (j : ℝ) ^ A := by
      have h1 : Real.log (j : ℝ) ^ A = Real.log (j : ℝ) ^ (A - 1) * Real.log (j : ℝ) := by
        conv_lhs => rw [show A = (A - 1) + 1 by ring]
        rw [Real.rpow_add hlogj_pos, Real.rpow_one]
      have h2 : 6 ≤ c * Real.log (j : ℝ) ^ (A - 1) := by
        have := mul_le_mul_of_nonneg_left hpow hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      rw [h1]; nlinarith
    have hrexp : Real.exp (-c * Real.log (j : ℝ) ^ A) ≤ (((j : ℝ) + 1) ^ 3)⁻¹ := by
      have hinv : (((j : ℝ) + 1) ^ 3)⁻¹ = Real.exp (-3 * Real.log ((j : ℝ) + 1)) := by
        rw [← Real.exp_log (pow_pos (by linarith : (0 : ℝ) < (j : ℝ) + 1) 3), ← Real.exp_neg, Real.log_pow]
        congr 1; norm_num
      rw [hinv]
      exact Real.exp_le_exp.mpr (by linarith)
    have hjp_pos : (0 : ℝ) < ((j : ℝ) + 1) ^ 3 := by positivity
    calc ((j : ℝ) + 1) ^ 3 * (r k (4 ^ j) : ℝ)
        ≤ ((j : ℝ) + 1) ^ 3 * ((4 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A)) :=
          mul_le_mul_of_nonneg_left hj hjp_pos.le
      _ ≤ ((j : ℝ) + 1) ^ 3 * ((4 : ℝ) ^ j * (((j : ℝ) + 1) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrexp (by positivity)) hjp_pos.le
      _ = (4 : ℝ) ^ j := by field_simp [hjp_pos.ne']
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hev_j
  let C : ℝ := max 1 (((J₀ : ℝ) + 1) ^ 3)
  refine ⟨C, fun j B hB hfree => ?_⟩
  have hBfin : B.Finite := (Set.finite_Ioc (4 * 4 ^ j) (5 * 4 ^ j)).subset hB
  let Bf : Finset ℕ := hBfin.toFinset
  have hBcard : B.ncard = Bf.card := by
    rw [Set.ncard_eq_toFinset_card B hBfin]
  let S : Finset ℕ := Bf.image (fun x => x - 4 * 4 ^ j)
  have hScard : S.card = Bf.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have hxB : x ∈ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j) := hB ((Set.Finite.mem_toFinset hBfin).mp hx)
    have hyB : y ∈ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j) := hB ((Set.Finite.mem_toFinset hBfin).mp hy)
    have hx1 : 4 * 4 ^ j < x := hxB.1
    have hy1 : 4 * 4 ^ j < y := hyB.1
    omega
  have hSsub : S ⊆ Finset.Icc 1 (4 ^ j) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hxB : x ∈ Set.Ioc (4 * 4 ^ j) (5 * 4 ^ j) := hB ((Set.Finite.mem_toFinset hBfin).mp hx)
    have hx1 : 4 * 4 ^ j < x := hxB.1
    have hx2 : x ≤ 5 * 4 ^ j := hxB.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hSfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
    rintro ⟨a, d, hd, hAP⟩
    apply hfree
    refine ⟨a + 4 * 4 ^ j, d, hd, fun i hi => ?_⟩
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hAP i hi)
    have hxB : x ∈ B := (Set.Finite.mem_toFinset hBfin).mp hx
    have hx1 : 4 * 4 ^ j < x := (hB hxB).1
    have heq : a + 4 * 4 ^ j + i * d = x := by omega
    rwa [heq]
  have hBle_r : B.ncard ≤ r k (4 ^ j) := by
    rw [hBcard, ← hScard]
    exact card_le_r_local hSsub (isAPFree_of_no_step (by omega) hSfree)
  have hBle_4j : B.ncard ≤ 4 ^ j := by
    rw [hBcard, ← hScard]
    exact (Finset.card_mono hSsub).trans_eq (Nat.card_Icc 1 (4 ^ j))
  by_cases hjJ : J₀ ≤ j
  · have h1 := hJ₀ j hjJ
    have h2 : ((j : ℝ) + 1) ^ 3 * (B.ncard : ℝ) ≤ (4 : ℝ) ^ j := by
      calc ((j : ℝ) + 1) ^ 3 * (B.ncard : ℝ)
          ≤ ((j : ℝ) + 1) ^ 3 * (r k (4 ^ j) : ℝ) :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hBle_r) (by positivity)
        _ ≤ (4 : ℝ) ^ j := h1
    have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
    calc ((j : ℝ) + 1) ^ 3 * (B.ncard : ℝ) ≤ (4 : ℝ) ^ j := h2
      _ = 1 * (4 : ℝ) ^ j := (one_mul _).symm
      _ ≤ C * (4 : ℝ) ^ j := mul_le_mul_of_nonneg_right hC1 (by positivity)
  · have hjle : (j : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast (by omega : j ≤ J₀)
    have hcub : ((j : ℝ) + 1) ^ 3 ≤ C :=
      (pow_le_pow_left₀ (by positivity) (by linarith) 3).trans (le_max_right _ _)
    have h4R : (B.ncard : ℝ) ≤ (4 : ℝ) ^ j := by exact_mod_cast hBle_4j
    exact mul_le_mul hcub h4R (Nat.cast_nonneg _) (by linarith [le_max_left (1 : ℝ) (((J₀ : ℝ) + 1) ^ 3)])

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R3_H1_R2
