import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R2
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
Finite Abel summation for a reciprocal sum over positive integer gaps.
-/

-- Credit: @pRizz

namespace OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R2

open Filter Finset Erdos950
open scoped Topology Nat.Prime

private theorem telescope_inverse (d x : ℕ) (hdx : d ≤ x) :
    (∑ k ∈ Ico d x, ((k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹)) =
      (d : ℝ)⁻¹ - (x : ℝ)⁻¹ := by
  induction x, hdx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    rw [sum_Ico_succ_top hx, ih]
    ring

private theorem harmonic_tail (x : ℕ) (hx : 1 ≤ x) :
    (∑ k ∈ Ico 1 x, ((k + 1 : ℕ) : ℝ)⁻¹) = (harmonic x : ℝ) - 1 := by
  induction x, hx using Nat.le_induction with
  | base => simp [harmonic]
  | succ x hx ih =>
    rw [sum_Ico_succ_top hx, ih, harmonic_succ]
    push_cast
    ring

/-- An unweighted cumulative count bounds the contribution of all gaps
above a fixed cutoff to the reciprocal sum. -/
theorem tail_le_of_count {α : Type*} (pairs : Finset α) (d : α → ℕ)
    (D x : ℕ) (hD : 1 ≤ D) (hDx : D ≤ x)
    (hdist : ∀ y ∈ pairs, 1 ≤ d y ∧ d y ≤ x) (c : ℝ)
    (hcount : ∀ h : ℕ, D ≤ h → h ≤ x →
      ((pairs.filter (fun y => d y ≤ h)).card : ℝ) ≤ c * (h : ℝ)) :
    (∑ y ∈ pairs.filter (fun y => D < d y), (d y : ℝ)⁻¹) ≤
      c * (1 + Real.log (x : ℝ)) := by
  classical
  let tail := pairs.filter (fun y => D < d y)
  let w (k : ℕ) : ℝ := (k : ℝ)⁻¹ - ((k + 1 : ℕ) : ℝ)⁻¹
  have hj y (hy : y ∈ tail) :
      (d y : ℝ)⁻¹ = (x : ℝ)⁻¹ + ∑ k ∈ Ico D x, if d y ≤ k then w k else 0 := by
    obtain ⟨hyp, hyD⟩ := mem_filter.mp hy
    rw [← sum_filter]
    have hset : (Ico D x).filter (fun k => d y ≤ k) = Ico (d y) x := by
      ext k
      simp only [mem_filter, mem_Ico]
      omega
    rw [hset]
    have h := telescope_inverse (d y) x (hdist y hyp).2
    dsimp [w]
    linarith
  have hweighted (k : ℕ) :
      (∑ y ∈ tail, if d y ≤ k then w k else 0) =
        ((tail.filter (fun y => d y ≤ k)).card : ℝ) * w k := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hE :
      (∑ y ∈ tail, (d y : ℝ)⁻¹) =
        (tail.card : ℝ) * (x : ℝ)⁻¹ +
          ∑ k ∈ Ico D x, ((tail.filter (fun y => d y ≤ k)).card : ℝ) * w k := by
    calc
      _ = ∑ y ∈ tail, ((x : ℝ)⁻¹ + ∑ k ∈ Ico D x, if d y ≤ k then w k else 0) :=
        sum_congr rfl hj
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]; simp only [hweighted]
  have hw k (hk : k ∈ Ico D x) : 0 ≤ w k := by
    have hpos : (0 : ℝ) < k := by
      exact_mod_cast (show 0 < k by have := (mem_Ico.mp hk).1; omega)
    dsimp [w]
    apply sub_nonneg.mpr
    exact inv_anti₀ hpos (by push_cast; linarith)
  have hX : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have htail : (tail.card : ℝ) * (x : ℝ)⁻¹ ≤ c := by
    have hsub : tail ⊆ pairs.filter (fun y => d y ≤ x) := by
      intro y hy
      have hp := (mem_filter.mp hy).1
      exact mem_filter.mpr ⟨hp, (hdist y hp).2⟩
    have hb := (show (tail.card : ℝ) ≤ ((pairs.filter (fun y => d y ≤ x)).card : ℝ) by
      exact_mod_cast card_le_card hsub).trans (hcount x hDx le_rfl)
    simpa only [div_eq_mul_inv] using (div_le_iff₀ hX).2 hb
  have hterm k (hk : k ∈ Ico D x) :
      ((tail.filter (fun y => d y ≤ k)).card : ℝ) * w k ≤ c * ((k + 1 : ℕ) : ℝ)⁻¹ := by
    have hsub : tail.filter (fun y => d y ≤ k) ⊆ pairs.filter (fun y => d y ≤ k) := by
      intro y hy
      obtain ⟨hy₁, hy₂⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_filter.mp hy₁).1, hy₂⟩
    obtain ⟨hkD, hkx⟩ := mem_Ico.mp hk
    have hb := (show ((tail.filter (fun y => d y ≤ k)).card : ℝ) ≤
        ((pairs.filter (fun y => d y ≤ k)).card : ℝ) by exact_mod_cast card_le_card hsub).trans
      (hcount k hkD hkx.le)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hrel : (k : ℝ) * w k = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      dsimp [w]
      push_cast
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hkpos.ne', hk1]
      ring
    calc
      _ ≤ (c * (k : ℝ)) * w k := mul_le_mul_of_nonneg_right hb (hw k hk)
      _ = _ := by rw [mul_assoc, hrel]
  have hsum :
      (∑ k ∈ Ico D x, ((k + 1 : ℕ) : ℝ)⁻¹) ≤ Real.log (x : ℝ) := by
    calc
      _ ≤ ∑ k ∈ Ico 1 x, ((k + 1 : ℕ) : ℝ)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro k hk
          exact mem_Ico.mpr ⟨hD.trans (mem_Ico.mp hk).1, (mem_Ico.mp hk).2⟩
        · intros
          positivity
      _ = (harmonic x : ℝ) - 1 := harmonic_tail x (hD.trans hDx)
      _ ≤ _ := by linarith [harmonic_le_one_add_log x]
  have hcX : 0 ≤ c * (x : ℝ) :=
    (Nat.cast_nonneg _).trans (hcount x hDx le_rfl)
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_left hcX hX
  change (∑ y ∈ tail, (d y : ℝ)⁻¹) ≤ _
  rw [hE]
  calc
    _ ≤ c + ∑ k ∈ Ico D x, c * ((k + 1 : ℕ) : ℝ)⁻¹ :=
      add_le_add htail (sum_le_sum hterm)
    _ ≤ c * (1 + Real.log (x : ℝ)) := by
      rw [← mul_sum, mul_add, mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hc)

/-- Each ordered lower-prime contribution appears once. -/
theorem pair_energy (x : ℕ) :
    (∑ p ∈ x.primesBelow, f p) =
      ∑ z ∈ (x.primesBelow ×ˢ x.primesBelow).filter (fun z => z.2 < z.1),
        ((z.1 - z.2 : ℕ) : ℝ)⁻¹ := by
  classical
  rw [sum_filter, sum_product]
  apply sum_congr rfl
  intro p hp
  have hsub : p.primesBelow = x.primesBelow.filter (fun q => q < p) := by
    ext q
    simp only [Nat.mem_primesBelow, mem_filter]
    have hpx := (Nat.mem_primesBelow.mp hp).1
    constructor
    · rintro ⟨hq, hqP⟩
      exact ⟨⟨hq.trans hpx, hqP⟩, hq⟩
    · rintro ⟨⟨_, hqP⟩, hqp⟩
      exact ⟨hqp,hqP⟩
  rw [← sum_filter, ← hsub]
  have hf : f p = ∑ q ∈ p.primesBelow, 1 / ((p : ℝ) - q) := by
    simp only [f, Nat.primesBelow, Nat.prime_iff]
  rw [hf]
  apply sum_congr rfl
  intro q hq
  rw [Nat.cast_sub (Nat.mem_primesBelow.mp hq).1.le, one_div]

/-- Arbitrarily small initial power scales make an arbitrarily small
contribution to the normalized energy. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
  ∀ᶠ x : ℕ in atTop,
    let D := max 1 (min x ⌊(x : ℝ) ^ δ⌋₊)
    let pairs := (x.primesBelow ×ˢ x.primesBelow).filter (fun z => z.2 < z.1)
    (∑ z ∈ pairs.filter (fun z => z.1 - z.2 ≤ D), ((z.1-z.2 : ℕ) : ℝ)⁻¹) ≤
      ε * (π' x : ℝ)

/-- A sharp unweighted count for gaps on every remaining scale. -/
def H2 : Prop := ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ x : ℕ in atTop,
    let D := max 1 (min x ⌊(x : ℝ) ^ δ⌋₊)
    let pairs := (x.primesBelow ×ˢ x.primesBelow).filter (fun z => z.2 < z.1)
    ∀ h : ℕ, D ≤ h → h ≤ x →
      ((pairs.filter (fun z => z.1 - z.2 ≤ h)).card : ℝ) ≤
        (((1+ε) * (π' x : ℝ)) / Real.log x) * (h : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_variants_sum_primes_R2.H2 := by
  classical
  intro hshort hcount ε he
  let t := min (ε / 8) (1 / 8)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have htUpper : t ≤ 1 / 8 := min_le_right _ _
  have htBudget : t ≤ ε / 8 := min_le_left _ _
  obtain ⟨δ, hδ, hδ1, hsmall⟩ := hshort t ht
  have hlogs : ∀ᶠ x : ℕ in atTop, 1 / t ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hsmall, hcount δ hδ hδ1 t ht, hlogs, eventually_ge_atTop (2 : ℕ)]
    with x hsmall hcount hlog hx
  let D := max 1 (min x ⌊(x : ℝ) ^ δ⌋₊)
  let pairs := (x.primesBelow ×ˢ x.primesBelow).filter (fun z => z.2 < z.1)
  let d (z : ℕ × ℕ) := z.1 - z.2
  let c := ((1+t) * (π' x : ℝ)) / Real.log x
  have hD : 1 ≤ D := le_max_left _ _
  have hDx : D ≤ x := max_le (by omega) (min_le_left _ _)
  have hdist (z : ℕ × ℕ) (hz : z ∈ pairs) : 1 ≤ d z ∧ d z ≤ x := by
    obtain ⟨hpq, hlt⟩ := mem_filter.mp hz
    have hp := (Nat.mem_primesBelow.mp (mem_product.mp hpq).1).1
    dsimp [d]
    omega
  have htE := tail_le_of_count pairs d D x hD hDx hdist c hcount
  have hlogPos : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have htLog : 1 ≤ Real.log (x : ℝ) * t := (div_le_iff₀ ht).mp hlog
  have hratio : (1 + Real.log (x : ℝ)) / Real.log (x : ℝ) ≤ 1 + t := by
    apply (div_le_iff₀ hlogPos).2
    nlinarith
  have hcLog : c * (1 + Real.log (x : ℝ)) ≤ (1+t)^2 * (π' x : ℝ) := by
    calc
      _ = ((1 + Real.log (x : ℝ)) / Real.log (x : ℝ)) * ((1+t) * (π' x : ℝ)) := by
        dsimp [c]
        ring
      _ ≤ (1+t) * ((1+t) * (π' x : ℝ)) :=
        mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := by ring
  rw [pair_energy]
  change (∑ z ∈ pairs, (d z : ℝ)⁻¹) ≤ (1 + ε) * (π' x : ℝ)
  rw [← sum_filter_add_sum_filter_not pairs (fun z => d z ≤ D)]
  have hsmall' : (∑ z ∈ pairs.filter (fun z => d z ≤ D), (d z : ℝ)⁻¹) ≤ t * (π' x : ℝ) := hsmall
  have htE' : (∑ z ∈ pairs.filter (fun z => ¬ d z ≤ D), (d z : ℝ)⁻¹) ≤
      (1+t)^2 * (π' x : ℝ) := by
    simpa only [not_le] using htE.trans hcLog
  have hsq : t^2 ≤ t := by
    nlinarith [mul_nonneg ht.le (show 0 ≤ 1-t by linarith)]
  have hcoeff : t + (1+t)^2 ≤ 1 + ε := by nlinarith
  calc
    _ ≤ t * (π' x : ℝ) + (1+t)^2 * (π' x : ℝ) := add_le_add hsmall' htE'
    _ = (t + (1+t)^2) * (π' x : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity)

end OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R2
