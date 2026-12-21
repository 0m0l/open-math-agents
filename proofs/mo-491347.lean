import OMAStatements.S_mo_491347
import Mathlib.Analysis.Normed.Group.Bounded

open OMA.S_mo_491347 Filter Topology

namespace OMA.HCProof

variable {X : Type*} (H : HarishChandraSpace X)

private lemma weight_ge (x : X) : 1 ≤ 1 + H.sigma x :=
  le_add_of_nonneg_right (H.sigma_nonneg x)

private lemma converges (c : X → ℂ) (hc : IsTemperedCoeff H c) :
    SchwartzPairingConverges H c := by
  intro f hf
  obtain ⟨C, D, hC, hc'⟩ := hc
  obtain ⟨d, hs⟩ := H.xi_sq_summable
  obtain ⟨B, hB, hf'⟩ := hf (D + d)
  refine Summable.of_norm_bounded (hs.mul_left (B * C)) fun x => ?_
  have hw := zero_lt_one.trans_le (weight_ge H x)
  have hv := H.vol_pos x
  have hx := H.xi_pos x
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.le]
  calc
    H.vol x * ‖f x‖ * ‖c x‖
        ≤ H.vol x * (B * H.xi x / (1 + H.sigma x) ^ (D + d)) *
            (C * H.xi x * (1 + H.sigma x) ^ D) := by
          gcongr
          · exact hf' x
          · exact hc' x
    _ = B * C * (H.vol x * H.xi x ^ 2 / (1 + H.sigma x) ^ d) := by
          rw [pow_add]
          field_simp

private lemma test_function (s : ℕ → X) :
    ∃ f : X → ℂ, IsHCSchwartz H f ∧
      ∀ n : ℕ, H.xi (s n) / (1 + H.sigma (s n)) ^ n ≤ ‖f (s n)‖ := by
  classical
  let f : X → ℂ := fun x =>
    if h : ∃ n, s n = x then
      ((H.xi x / (1 + H.sigma x) ^ Nat.find h : ℝ) : ℂ)
    else 0
  have hnorm (x : X) (h : ∃ n, s n = x) :
      ‖f x‖ = H.xi x / (1 + H.sigma x) ^ Nat.find h := by
    have hw := zero_lt_one.trans_le (weight_ge H x)
    have hx := H.xi_pos x
    dsimp only [f]
    rw [dif_pos h, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨f, ?_, ?_⟩
  · intro d
    obtain ⟨B, hB⟩ := ((Set.finite_Iio d).image
      (fun k => (1 + H.sigma (s k)) ^ d)).bddAbove
    have hC : 1 ≤ max 1 B := le_max_left _ _
    refine ⟨max 1 B, zero_le_one.trans hC, fun x => ?_⟩
    have hw := weight_ge H x
    have hp := zero_lt_one.trans_le hw
    have hx := H.xi_pos x
    by_cases h : ∃ n, s n = x
    · rw [hnorm x h]
      by_cases hd : d ≤ Nat.find h
      · exact div_le_div₀ (by positivity) (le_mul_of_one_le_left hx.le hC)
          (by positivity) (pow_le_pow_right₀ hw hd)
      · have hb : (1 + H.sigma x) ^ d ≤ B :=
          hB ⟨Nat.find h, lt_of_not_ge hd,
            congrArg (fun y => (1 + H.sigma y) ^ d) (Nat.find_spec h)⟩
        calc
          _ ≤ H.xi x := div_le_self hx.le (one_le_pow₀ hw)
          _ ≤ max 1 B * H.xi x / (1 + H.sigma x) ^ d := by
            rw [le_div_iff₀ (by positivity), mul_comm]
            exact mul_le_mul_of_nonneg_right (hb.trans (le_max_right _ _)) hx.le
    · dsimp only [f]
      rw [dif_neg h, norm_zero]
      positivity
  · intro n
    have h : ∃ k, s k = s n := ⟨n, rfl⟩
    have hw := weight_ge H (s n)
    have hp := zero_lt_one.trans_le hw
    rw [hnorm _ h]
    exact div_le_div_of_nonneg_left (H.xi_pos _).le (by positivity)
      (pow_le_pow_right₀ hw (Nat.find_min' h rfl))

private lemma tempered (c : X → ℂ) (hc : SchwartzPairingConverges H c) :
    IsTemperedCoeff H c := by
  by_contra hn
  obtain ⟨a, d, ha, hl⟩ := H.vol_xi_sq_lower
  have bad (n : ℕ) : ∃ x, (n : ℝ) * H.xi x * (1 + H.sigma x) ^ (n + d) < ‖c x‖ := by
    by_contra! h
    exact hn ⟨n, n + d, Nat.cast_nonneg _, h⟩
  choose s hs using bad
  obtain ⟨f, hf, hfs⟩ := test_function H s
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto_cofinite
    (hc f hf).tendsto_cofinite_zero).exists_norm_le
  obtain ⟨n, hn'⟩ := exists_nat_gt (B / a)
  let x := s n
  have hw := zero_lt_one.trans_le (weight_ge H x)
  have hv := H.vol_pos x
  have hx := H.xi_pos x
  have hb : ‖(H.vol x : ℂ) * f x * c x‖ ≤ B := hB _ ⟨x, rfl⟩
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.le] at hb
  apply (not_le_of_gt ((div_lt_iff₀ ha).mp hn'))
  calc
    (n : ℝ) * a ≤ n * (H.vol x * H.xi x ^ 2 * (1 + H.sigma x) ^ d) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp (hl x)) (Nat.cast_nonneg _)
    _ = H.vol x * (H.xi x / (1 + H.sigma x) ^ n) *
        (n * H.xi x * (1 + H.sigma x) ^ (n + d)) := by
      rw [pow_add]
      field_simp
    _ ≤ H.vol x * ‖f x‖ * ‖c x‖ := by
      gcongr
      · exact hfs n
      · exact (hs n).le
    _ ≤ B := hb

private lemma pairing (c : X → ℂ) :
    SchwartzPairingConverges H c ↔ IsTemperedCoeff H c :=
  ⟨tempered H c, converges H c⟩

private noncomputable def lattice : HarishChandraSpace ℤ where
  vol := fun _ => 1
  sigma := fun n => |(n : ℝ)|
  xi := fun _ => 1
  vol_pos := fun _ => zero_lt_one
  sigma_nonneg := fun n => abs_nonneg (n : ℝ)
  xi_pos := fun _ => zero_lt_one
  xi_sq_summable := by
    refine ⟨2, ?_⟩
    have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have ht : Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ)) ^ 2) := by
      refine ((summable_nat_add_iff 1).mpr hs).congr fun n => ?_
      simp [add_comm]
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> refine ht.congr fun n => ?_ <;>
      simp [abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  vol_xi_sq_lower := ⟨1, 0, zero_lt_one, fun _ => by simp⟩

private lemma exp_bound {r C : ℝ} (D : ℕ)
    (h : ∀ k : ℕ, r ^ k ≤ C * (1 + (k : ℝ)) ^ D) : r ≤ 1 := by
  by_contra! hr
  have hr0 : 0 < r := zero_lt_one.trans hr
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt D hr).const_mul (r * C)
  rw [mul_zero] at ht
  obtain ⟨k, hk⟩ := ((ht.comp (tendsto_add_atTop_nat 1)).eventually
    (gt_mem_nhds zero_lt_one)).exists
  change r * C * (((k + 1 : ℕ) : ℝ) ^ D / r ^ (k + 1)) < 1 at hk
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul, pow_succ,
    Nat.cast_add, Nat.cast_one, add_comm (k : ℝ)] at hk
  exact hk.not_ge (by
    calc
      r ^ k * r ≤ C * (1 + (k : ℝ)) ^ D * r :=
        mul_le_mul_of_nonneg_right (h k) hr0.le
      _ = _ := by ring)

private lemma character (z : ℂ) (hz : z ≠ 0) :
    IsTemperedCoeff lattice (fun n : ℤ => z ^ n) ↔ ‖z‖ = 1 := by
  constructor
  · rintro ⟨C, D, _, hb⟩
    dsimp only [lattice] at hb
    apply le_antisymm
    · refine exp_bound (C := C) D fun k => ?_
      simpa [norm_zpow, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        using hb (k : ℤ)
    · apply (inv_le_one₀ (norm_pos_iff.mpr hz)).mp
      refine exp_bound (C := C) D fun k => ?_
      simpa [norm_zpow, zpow_neg, inv_pow, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
        using hb (-(k : ℤ))
  · intro hn
    refine ⟨1, 0, zero_le_one, fun n => ?_⟩
    simp [lattice, norm_zpow, hn]

end OMA.HCProof

open OMA.HCProof

theorem OMA.solution : type_of% @OMA.S_mo_491347.main := by
  refine ⟨fun H c => pairing H c, ?_⟩
  intro z hz
  simpa [SchwartzPairingConverges, IsHCSchwartz, lattice] using
    (pairing lattice (fun n : ℤ => z ^ n)).trans (character z hz)
