import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R41.H2.R1.H1.R3 of step Erdos142.erdos_142.variants.lower.R41.H2.R1.H1
-- Credit: @megasnappyjay

/-!
# Amplified density increment and Szemeredi reduction for summability of j^s * r_k(2^j)/2^j (k >= 11)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R3

open Erdos142 Filter Real
open scoped Topology

/-- Amplified geometric `k`-AP density increment for `k >= 11`: a sparse `k`-AP-free
subset of `[1, N]` with sufficient double-logarithmic length budget admits a
subprogression on which `p = max 2 (log (2N / |S|))` contracts by `1 - eta` while
losing at most `K * p ^ beta` in `log (log N)`. -/
def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k →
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

/-- Classical fixed-density Szemeredi theorem for progression lengths `k >= 11`:
every subset of `[1, N]` of density at least `delta > 0` contains a `k`-AP once `N` is
sufficiently large. -/
def H2 : Prop :=
  ∀ k : ℕ, 11 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ (N : ℕ) (S : Finset ℕ),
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
    (hk : 2 ≤ k) (hq : 0 < q)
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

lemma no_budget_of_inc_szem (hinc : H1) (hszem : H2) {k : ℕ} (hk : 11 ≤ k) :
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
          progression_preimage_free (by omega : 2 ≤ k) hq hfree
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

lemma main_ev : H1 → H2 → ∀ k : ℕ, 11 ≤ k → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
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


lemma main_superpoly_N : H1 → H2 →
    ∀ k : ℕ, 11 ≤ k →
    ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) := main_ev



lemma card_le_r_v12 {k N : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ r k N := by
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨T, hT, _, rfl⟩
    exact (Finset.card_mono hT).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

lemma isAPFree_of_no_step_v12 {k : ℕ} (hk : 1 < k) {S : Set ℕ}
    (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S) :
    S.IsAPOfLengthFree k := by
  intro t ht ⟨a, d, hcard, hmem⟩
  by_cases hd : d = 0
  · subst hd
    have hsub : t ⊆ {a} := by intro x hx; rw [hmem] at hx; obtain ⟨n, _, rfl⟩ := hx; simp
    have hle : t.encard ≤ 1 := (Set.encard_le_encard hsub).trans_eq (Set.encard_singleton a)
    change ENat.card t ≤ 1 at hle
    rwa [hcard] at hle
  · exfalso
    apply hfree
    refine ⟨a, d, Nat.pos_of_ne_zero hd, fun i hi => ht ?_⟩
    rw [hmem]; exact ⟨i, by exact_mod_cast hi, by simp⟩

lemma polylog_beat_r : H1 → H2 → ∀ k : ℕ, 11 ≤ k → ∀ (C : ℝ), 0 < C → ∀ (P : ℕ),
    ∀ᶠ N : ℕ in atTop, C * Real.log (N : ℝ) ^ P * (r k N : ℝ) < (N : ℝ) := by
  intro h1 h2 k hk C hC P
  obtain ⟨A, c, hA, hc, hev⟩ := main_superpoly_N h1 h2 k hk
  have hAm1 : 0 < A - 1 := by linarith
  have hll : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have htend : Tendsto (fun N : ℕ => Real.log (Real.log (N : ℝ)) ^ (A - 1)) atTop atTop :=
    (tendsto_rpow_atTop hAm1).comp hll
  filter_upwards [hev, eventually_ge_atTop (16 : ℕ),
    hll.eventually_ge_atTop (max 1 (Real.log C + 1)),
    htend.eventually_ge_atTop (((P : ℝ) + 2) / c)] with N hN hN16 hll_ge hpow
  have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_gt1 : (1 : ℝ) < Real.log (N : ℝ) := by
    have h1' : Real.exp 1 < 16 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log 16 := Real.log_lt_log (Real.exp_pos 1) h1'
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) hN16R
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hll_ge1 : 1 ≤ Real.log (Real.log (N : ℝ)) := (le_max_left _ _).trans hll_ge
  have hll_geC : Real.log C + 1 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hll_ge
  have hexp_gt : Real.log C + (P : ℝ) * Real.log (Real.log (N : ℝ)) < c * Real.log (Real.log (N : ℝ)) ^ A := by
    have h1' : Real.log (Real.log (N : ℝ)) ^ A =
        Real.log (Real.log (N : ℝ)) ^ (A - 1) * Real.log (Real.log (N : ℝ)) := by
      conv_lhs => rw [show A = (A - 1) + 1 by ring]
      rw [Real.rpow_add hll_pos, Real.rpow_one]
    have h2' : (P : ℝ) + 2 ≤ c * Real.log (Real.log (N : ℝ)) ^ (A - 1) := by
      have := mul_le_mul_of_nonneg_left hpow hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    rw [h1']; nlinarith
  have hprod_lt : C * Real.log (N : ℝ) ^ P * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) < 1 := by
    have hCP : C * Real.log (N : ℝ) ^ P = Real.exp (Real.log C + (P : ℝ) * Real.log (Real.log (N : ℝ))) := by
      rw [Real.exp_add, Real.exp_log hC, Real.exp_nat_mul, Real.exp_log hlogN_pos]
    rw [hCP, ← Real.exp_add, Real.exp_lt_one_iff]
    linarith
  calc C * Real.log (N : ℝ) ^ P * (r k N : ℝ)
      ≤ C * Real.log (N : ℝ) ^ P * ((N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)) :=
        mul_le_mul_of_nonneg_left hN (by positivity)
    _ = (N : ℝ) * (C * Real.log (N : ℝ) ^ P * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)) := by ring
    _ < (N : ℝ) * 1 := mul_lt_mul_of_pos_left hprod_lt hN_pos
    _ = (N : ℝ) := mul_one _

lemma coloring_ap_of_beat {k N q : ℕ} (hk : 1 < k) (hN : 1 ≤ N)
    (hbeat : (q : ℝ) * (r k N : ℝ) < (N : ℝ)) (c : ℕ → Fin q) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ c (a + i * d) = c a := by
  have hq_pos : 0 < q := by
    by_contra h0; push_neg at h0
    have hq0 : q = 0 := by omega
    subst hq0; exact (c 1).elim0
  have hsum : ∑ col : Fin q, ((Finset.Icc 1 N).filter (fun x => c x = col)).card = N := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := Finset.Icc 1 N) (t := (Finset.univ : Finset (Fin q))) (f := c) (fun _ _ => Finset.mem_univ _)
    simpa [Nat.card_Icc] using h1.symm
  obtain ⟨col, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q))
    (fun col => ((Finset.Icc 1 N).filter (fun x => c x = col)).card) ⟨⟨0, hq_pos⟩, Finset.mem_univ _⟩
  let S := (Finset.Icc 1 N).filter (fun x => c x = col)
  have hS_ge : N ≤ q * S.card := by
    calc N = ∑ col' : Fin q, ((Finset.Icc 1 N).filter (fun x => c x = col')).card := hsum.symm
      _ ≤ ∑ _col' : Fin q, S.card := Finset.sum_le_sum fun col' _ => hmax col' (Finset.mem_univ _)
      _ = q * S.card := by simp
  have hS_gt_r : r k N < S.card := by
    have hqSR : (N : ℝ) ≤ (q : ℝ) * (S.card : ℝ) := by exact_mod_cast hS_ge
    have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
    have : (r k N : ℝ) < (S.card : ℝ) := lt_of_mul_lt_mul_left (lt_of_lt_of_le hbeat hqSR) hq_posR.le
    exact_mod_cast this
  by_contra hno
  have hS_free : (S : Set ℕ).IsAPOfLengthFree k := by
    refine isAPFree_of_no_step_v12 hk ?_
    rintro ⟨a, d, hd, hAP⟩
    apply hno
    refine ⟨a, d, hd, fun i hi => ?_⟩
    have hmi := Finset.mem_filter.mp (hAP i hi)
    have hm0 := Finset.mem_filter.mp (show a ∈ (Finset.Icc 1 N).filter (fun x => c x = col) by
      simpa [S] using hAP 0 (by omega))
    exact ⟨hmi.1, hmi.2.trans hm0.2.symm⟩
  have hle : S.card ≤ r k N := card_le_r_v12 (Finset.filter_subset _ _) hS_free
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1.H1 := by
  intro h1 h2
  refine ⟨1, by norm_num, fun k hk => ?_⟩
  have hpow : Tendsto (fun j : ℕ => 2 ^ j) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => hn.trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le⟩
  have hev : ∀ᶠ j : ℕ in atTop, (j : ℝ) ^ (1 : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) ≤ 64 / ((j : ℝ) + 1) ^ 2 := by
    filter_upwards [hpow.eventually (polylog_beat_r h1 h2 k (by omega) 1 (by norm_num) 4), eventually_ge_atTop (2 : ℕ)] with j hbeat hj2
    simp only [Real.rpow_one]
    have hlog_ge : (j : ℝ) / 2 ≤ Real.log ((2 ^ j : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      have hlogb : (1 / 2 : ℝ) ≤ Real.log (2 : ℝ) := by
        have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
          _ ≤ Real.log (2 : ℝ) := Real.log_le_log (Real.exp_pos _) h2
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      push_cast; nlinarith
    have hlog4 : (j : ℝ) * ((j : ℝ) + 1) ^ 2 ≤ 64 * Real.log ((2 ^ j : ℕ) : ℝ) ^ 4 := by
      have hj2R : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      have h1a : ((j : ℝ) + 1) ^ 2 ≤ 4 * (j : ℝ) ^ 2 := by nlinarith
      have h1b : (j : ℝ) * ((j : ℝ) + 1) ^ 2 ≤ 4 * (j : ℝ) ^ 3 := by nlinarith
      have h1c : (j : ℝ) ^ 3 ≤ (j : ℝ) ^ 4 := by nlinarith [sq_nonneg (j : ℝ)]
      have h1 : (j : ℝ) * ((j : ℝ) + 1) ^ 2 ≤ 4 * (j : ℝ) ^ 4 := by linarith
      have h4 : ((j : ℝ) / 2) ^ 4 ≤ Real.log ((2 ^ j : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hlog_ge 4
      linarith [show ((j : ℝ) / 2) ^ 4 = (j : ℝ) ^ 4 / 16 by ring]
    have hden : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hbeat' : Real.log ((2 ^ j : ℕ) : ℝ) ^ 4 * (r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j := by
      have hcast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by push_cast; rfl
      rw [one_mul] at hbeat; linarith [hbeat, hcast]
    rw [show (j : ℝ) * ((r k (2 ^ j) : ℝ) / (2 : ℝ) ^ j) = ((j : ℝ) * (r k (2 ^ j) : ℝ)) / (2 : ℝ) ^ j by ring,
        div_le_div_iff₀ hden (by positivity)]
    calc ((j : ℝ) * (r k (2 ^ j) : ℝ)) * ((j : ℝ) + 1) ^ 2
        = ((j : ℝ) * ((j : ℝ) + 1) ^ 2) * (r k (2 ^ j) : ℝ) := by ring
      _ ≤ (64 * Real.log ((2 ^ j : ℕ) : ℝ) ^ 4) * (r k (2 ^ j) : ℝ) :=
          mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg _)
      _ = 64 * (Real.log ((2 ^ j : ℕ) : ℝ) ^ 4 * (r k (2 ^ j) : ℝ)) := by ring
      _ ≤ 64 * (2 : ℝ) ^ j := by linarith [hbeat']
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  rw [← summable_nat_add_iff N₀]
  have hdom : Summable (fun j : ℕ => (64 : ℝ) / (((j + N₀ : ℕ) : ℝ) + 1) ^ 2) := by
    have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ)) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have h2 := (summable_nat_add_iff (N₀ + 1)).mpr h1
    refine (h2.mul_left 64).congr fun j => ?_
    push_cast; ring
  exact Summable.of_nonneg_of_le (fun j => by positivity) (fun j => hN₀ (j + N₀) (by omega)) hdom

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R1_H1_R3
