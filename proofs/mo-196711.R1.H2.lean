import OMAReductions.R_mo_196711_R1


open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MO196711

theorem gaussian_upper {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0}
    (law : HasLaw X (gaussianReal 0 v) P) (hv : 0 < (v : ℝ))
    {a : ℝ} (ha : 0 ≤ a) :
    P {ω | a ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * v)))) := by
  let t : ℝ := a / v
  have hm := mgf_gaussianReal law.map_eq t
  have hi : Integrable (fun ω => Real.exp (t * X ω)) P := by
    rw [← mgf_pos_iff, hm]
    exact Real.exp_pos _
  have h := measure_ge_le_exp_mul_mgf (X := X) (μ := P) a (div_nonneg ha hv.le) hi
  rw [hm, ← Real.exp_add] at h
  have he : -t * a + (0 * t + (v : ℝ) * t ^ 2 / 2) = -(a ^ 2 / (2 * v)) := by
    dsimp [t]
    field_simp [hv.ne']; ring
  rw [he] at h
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] using
    ENNReal.ofReal_le_ofReal h

theorem brownian_abs_increment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {s t : ℝ≥0} (hst : s ≠ t) {a : ℝ} (ha : 0 ≤ a) :
    P {ω | a ≤ |B t ω - B s ω|} ≤
      ENNReal.ofReal (Real.exp (-(a ^ 2 / (2 * dist (t : ℝ) s)))) * 2 := by
  have hd : 0 < ((nndist (t : ℝ) s : ℝ≥0) : ℝ) :=
    dist_pos.mpr (fun h => hst (Subtype.ext h.symm))
  have hd' : 0 < ((nndist (s : ℝ) t : ℝ≥0) : ℝ) := by simpa only [nndist_comm (s : ℝ) t] using hd
  have ht := gaussian_upper (hB.hasLaw_sub t s) hd ha
  have hs := gaussian_upper (hB.hasLaw_sub s t) hd' ha
  have he : {ω | a ≤ |B t ω - B s ω|} = {ω | a ≤ B t ω - B s ω} ∪ {ω | a ≤ B s ω - B t ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
    rw [neg_sub]
  rw [he]
  refine (measure_union_le _ _).trans ?_
  rw [mul_two]
  refine add_le_add ht ?_
  rw [← dist_comm (s : ℝ) t]
  exact hs

end MO196711


open Filter
open scoped Topology

namespace MO196711

private noncomputable def grid (n j : ℕ) : ℝ := (j : ℝ) / 2^n

private theorem grid_even (n j : ℕ) : grid (n+1) (2*j) = grid n j := by
  unfold grid
  push_cast
  rw [pow_succ]
  ring

private theorem floor_double (x : ℝ) (hx : 0 ≤ x) :
    ⌊2*x⌋₊ = 2*⌊x⌋₊ ∨ ⌊2*x⌋₊ = 2*⌊x⌋₊+1 := by
  have hy : 0 ≤ 2*x := by positivity
  have hl : 2*⌊x⌋₊ ≤ ⌊2*x⌋₊ := (Nat.le_floor_iff hy).2 (by push_cast; linarith [Nat.floor_le hx])
  have hu : ⌊2*x⌋₊ < 2*⌊x⌋₊+2 := (Nat.floor_lt hy).2 (by push_cast; linarith [Nat.lt_floor_add_one x])
  omega

private theorem grid_approx (u : ℝ) (hu : 0 ≤ u) :
    Tendsto (fun n : ℕ => grid n ⌊u * 2^n⌋₊) atTop (𝓝 u) := by
  have hp : Tendsto (fun n : ℕ => (1 / 2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hl : Tendsto (fun n : ℕ => u - (1 / 2 : ℝ)^n) atTop (𝓝 u) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hp
  apply hl.squeeze tendsto_const_nhds
  · intro n
    change u - (1 / 2 : ℝ)^n ≤ (⌊u * (2 : ℝ)^n⌋₊ : ℝ) / 2^n
    rw [div_pow, one_pow]
    apply le_of_lt
    apply (lt_div_iff₀ (by positivity)).2
    rw [sub_mul, div_mul_cancel₀ _ (by positivity)]
    linarith [Nat.lt_floor_add_one (u * (2 : ℝ)^n)]
  · intro n
    apply (div_le_iff₀ (by positivity)).2
    exact Nat.floor_le (by positivity)

theorem dyadic_chaining {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (edge : ∀ n j : ℕ, j < 2^n →
      |f (grid n (j+1)) - f (grid n j)| ≤ C * (3/4 : ℝ)^n)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : |f u - f 0| ≤ 4*C := by
  let j (n : ℕ) := ⌊u * 2^n⌋₊
  have hj (n : ℕ) : j n ≤ 2^n := by
    unfold j
    have h : u * (2 : ℝ)^n ≤ (2 : ℝ)^n := by nlinarith only [mul_le_mul_of_nonneg_right hu' (show 0 ≤ (2:ℝ)^n by positivity)]
    have he : u * (2 : ℝ)^n ≤ ((2^n : ℕ) : ℝ) := by exact_mod_cast h
    exact Nat.floor_le_of_le he
  have hd (n : ℕ) : j (n+1) = 2*j n ∨ j (n+1) = 2*j n + 1 := by
    unfold j
    rw [pow_succ, ← mul_assoc, mul_comm (u * (2:ℝ)^n) 2]
    exact floor_double _ (by positivity)
  have hb (n : ℕ) : |f (grid n (j n)) - f 0| ≤ C * (4 - 3*(3/4 : ℝ)^n) := by
    induction n with
    | zero =>
      rcases (show j 0 = 0 ∨ j 0 = 1 by have := hj 0; simp only [pow_zero] at this; omega) with hz | hz
      · rw [hz]; simpa [grid, show (4 : ℝ) - 3 = 1 by norm_num] using hC
      · rw [hz]
        simpa [grid, show (4 : ℝ) - 3 = 1 by norm_num] using edge 0 0 (by decide)
    | succ n ih =>
      have hn : |f (grid (n+1) (j (n+1))) - f (grid n (j n))| ≤ C * (3/4 : ℝ)^(n+1) := by
        rcases hd n with he | ho
        · rw [he, grid_even, sub_self, abs_zero]; positivity
        · rw [ho, ← grid_even n (j n)]
          exact edge _ _ (by have := hj (n+1); rw [ho] at this; omega)
      calc
        _ ≤ |f (grid (n+1) (j (n+1))) - f (grid n (j n))| + |f (grid n (j n)) - f 0| := abs_sub_le _ _ _
        _ ≤ C * (3/4 : ℝ)^(n+1) + C * (4 - 3*(3/4 : ℝ)^n) := add_le_add hn ih
        _ = _ := by rw [pow_succ]; ring
  refine le_of_tendsto' (((hf.tendsto u).comp (grid_approx u hu)).sub tendsto_const_nhds).abs (fun n => ?_)
  refine (hb n).trans ?_
  calc
    C * (4 - 3*(3/4 : ℝ)^n) ≤ C * 4 := mul_le_mul_of_nonneg_left (by nlinarith only [show 0 ≤ (3/4 : ℝ)^n by positivity]) hC
    _ = _ := mul_comm _ _



open Set

private theorem grid_nonneg (k j : ℕ) : 0 ≤ grid k j := by unfold grid; positivity

private theorem gap (k j : ℕ) :
    grid k (j+1) - grid k j = 1 / (2 : ℝ)^k := by
  unfold grid
  push_cast
  ring

private noncomputable def edgeEvent {Ω : Type} (B : ℝ≥0 → Ω → ℝ)
    (A : ℝ) (k : ℕ) (j : Fin (2^k)) : Set Ω :=
  {ω | A * (3/4 : ℝ)^k ≤ |B (Real.toNNReal (grid k (j.val+1))) ω -
    B (Real.toNNReal (grid k j.val)) ω|}

private theorem edge_prob {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    {A : ℝ} (hA : 0 ≤ A) (k : ℕ) (j : Fin (2^k)) :
    P (edgeEvent B A k j) ≤ ENNReal.ofReal (Real.exp (-(A^2/2) * (9/8 : ℝ)^k)) * 2 := by
  let s := Real.toNNReal (grid k j.val)
  let t := Real.toNNReal (grid k (j.val+1))
  have he : (t : ℝ) - (s : ℝ) = 1 / (2 : ℝ)^k := by
    change (↑(Real.toNNReal (grid k (j.val+1))) : ℝ) -
      (↑(Real.toNNReal (grid k j.val)) : ℝ) = 1 / (2 : ℝ)^k
    rw [Real.coe_toNNReal _ (grid_nonneg _ _), Real.coe_toNNReal _ (grid_nonneg _ _), gap]
  have hpos : 0 < (t : ℝ) - (s : ℝ) := by rw [he]; positivity
  have hst : s ≠ t := fun h => (ne_of_gt hpos) (by rw [h]; simp)
  have hd : dist (t : ℝ) s = 1 / (2 : ℝ)^k := by rw [Real.dist_eq, abs_of_pos hpos, he]
  have h := brownian_abs_increment hB hst (show 0 ≤ A * (3/4 : ℝ)^k by positivity)
  rw [hd] at h
  have alg : -((A * (3/4 : ℝ)^k)^2 / (2 * (1 / (2 : ℝ)^k))) = -(A^2/2) * (9/8 : ℝ)^k := by
    have hp : (2 : ℝ)^k ≠ 0 := by positivity
    have hpow : ((3/4 : ℝ)^k)^2 * (2 : ℝ)^k = (9/8 : ℝ)^k := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
    calc
      _ = -(A^2/2) * (((3/4 : ℝ)^k)^2 * (2 : ℝ)^k) := by field_simp [hp]
      _ = _ := by rw [hpow]
  rwa [alg] at h

private theorem level_bound {A : ℝ} (ha : 48 ≤ A^2) (k : ℕ) :
    ((2^k : ℕ) : ℝ) * (Real.exp (-(A^2/2) * (9/8 : ℝ)^k) * 2) ≤
      (2 * Real.exp (-(A^2/2))) * (1/2 : ℝ)^k := by
  have hb : 1 + (k : ℝ) / 8 ≤ (9/8 : ℝ)^k := by
    have h := one_add_mul_sub_le_pow (a := (9/8 : ℝ)) (by norm_num) k
    rw [show (9/8 : ℝ) - 1 = 1/8 by norm_num] at h
    simpa only [div_eq_mul_inv, one_mul] using h
  have hc : Real.exp (-(A^2/2) * (9/8 : ℝ)^k) ≤
      Real.exp (-(A^2/2)) * Real.exp (-(A^2/16))^k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ A^2/2 by positivity)]
  have hd : Real.exp (-(A^2/16)) ≤ 1/4 := by
    rw [Real.exp_neg]
    have he : (4 : ℝ) ≤ Real.exp (A^2/16) := by linarith [Real.add_one_le_exp (A^2/16)]
    simpa [one_div] using (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) he)
  have hh : Real.exp (-(A^2/16))^k ≤ (1/4 : ℝ)^k :=
    pow_le_pow_left₀ (Real.exp_pos _).le hd _
  push_cast
  calc
    _ ≤ (2 : ℝ)^k * (Real.exp (-(A^2/2)) * (1/4 : ℝ)^k * 2) := by
      gcongr
      exact hc.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)
    _ = _ := by
      have hp : (2 : ℝ)^k * (1/4 : ℝ)^k = (1/2 : ℝ)^k := by rw [← mul_pow]; norm_num
      linear_combination 2 * Real.exp (-(A^2/2)) * hp

theorem unit_brownian_max {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {A : ℝ} (hA : 0 ≤ A) (ha : 48 ≤ A^2) :
    P {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ 4*A < |B t ω - B 0 ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-(A^2/2))) := by
  let K := {ω | Continuous (fun t => B t ω)}
  let E := ⋃ k : ℕ, ⋃ j : Fin (2^k), edgeEvent B A k j
  have hn : P Kᶜ = 0 := ae_iff.mp hB.cont
  have hs : {ω | ∃ t : ℝ≥0, t ≤ 1 ∧ 4*A < |B t ω - B 0 ω|} ⊆ Kᶜ ∪ E := by
    rintro ω ⟨t, ht, hbad⟩
    by_cases hw : ω ∈ K
    · right
      by_contra hb
      have hed (k j : ℕ) (hj : j < 2^k) :
          |B (Real.toNNReal (grid k (j+1))) ω - B (Real.toNNReal (grid k j)) ω| ≤ A * (3/4 : ℝ)^k := by
        by_contra! h
        exact hb (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨⟨j,hj⟩, h.le⟩⟩)
      have hc : Continuous (fun u : ℝ => B (Real.toNNReal u) ω) :=
        (show Continuous (fun t => B t ω) from hw).comp continuous_real_toNNReal
      have hh := dyadic_chaining hc hA hed (u := (t : ℝ)) t.coe_nonneg (by exact_mod_cast ht)
      exact (not_lt_of_ge (by simpa using hh)) hbad
    · left; exact hw
  calc
    _ ≤ P (Kᶜ ∪ E) := measure_mono hs
    _ ≤ P Kᶜ + P E := measure_union_le _ _
    _ = P E := by rw [hn, zero_add]
    _ ≤ ∑' k : ℕ, P (⋃ j : Fin (2^k), edgeEvent B A k j) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 * Real.exp (-(A^2/2))) * (1/2 : ℝ)^k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      refine (measure_iUnion_le _).trans ?_
      refine (ENNReal.tsum_le_tsum (fun j => edge_prob hB.toIsPreBrownianReal hA k j)).trans ?_
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have ht : ENNReal.ofReal (((2^k : ℕ) : ℝ) * (Real.exp (-(A^2/2) * (9/8 : ℝ)^k) * 2)) =
          (↑(2^k : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-(A^2/2) * (9/8 : ℝ)^k)) * 2) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
          ENNReal.ofReal_mul (Real.exp_pos _).le]
        norm_num
      rw [← ht]
      exact ENNReal.ofReal_le_ofReal (level_bound ha k)
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_left _),
        tsum_mul_left, tsum_geometric_two]
      ring_nf

end MO196711


open Set
namespace MO196711

theorem scaled_brownian_max {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {A : ℝ} (hA : 0 ≤ A) (ha : 48 ≤ A^2) :
    P {ω | ∃ t : ℝ≥0, t ≤ T ∧ 4*A*Real.sqrt (T : ℝ) < |B t ω - B 0 ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-(A^2/2))) := by
  let C (t : ℝ≥0) (ω : Ω) : ℝ := (Real.sqrt (T : ℝ))⁻¹ * B (T*t) ω
  have hC : IsBrownianReal C P := hB.smul hT.ne'
  refine (measure_mono ?_).trans (unit_brownian_max hC hA ha)
  rintro ω ⟨t, ht, hbad⟩
  refine ⟨t/T, (div_le_one₀ hT).2 ht, ?_⟩
  have he : T * (t/T) = t := by rw [← mul_div_assoc, mul_comm T t, mul_div_cancel_right₀ _ hT.ne']
  have hs : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
  dsimp only [C]
  rw [he, mul_zero, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hs.le), ← div_eq_inv_mul]
  exact (lt_div_iff₀ hs).2 hbad

private noncomputable def dyad (n : ℕ) : ℝ≥0 := (1/2 : ℝ≥0)^n

private theorem dyad_pos (n : ℕ) : 0 < dyad n := by unfold dyad; positivity

private theorem dyad_cover {N : ℕ} {h : ℝ≥0} (hh : 0 < h) (hl : h < dyad N) :
    ∃ k : ℕ, dyad (N+k+1) ≤ h ∧ h ≤ dyad (N+k) := by
  classical
  have tend : Tendsto (fun k : ℕ => dyad (N+k+1)) atTop (𝓝 0) := by
    have H := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1/2 : ℝ≥0) < 1)).comp
      (tendsto_add_atTop_nat (N+1))
    simpa only [Function.comp_def, dyad, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using H
  have hex : ∃ k, dyad (N+k+1) ≤ h := (tend.eventually_lt_const hh).exists.imp fun _ h => h.le
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  by_cases hk : Nat.find hex = 0
  · simpa only [hk, Nat.add_zero] using hl.le
  · have hf : Nat.find hex - 1 < Nat.find hex := by omega
    have hm := Nat.find_min hex hf
    have he : N + (Nat.find hex - 1) + 1 = N + Nat.find hex := by omega
    rw [he] at hm
    exact (lt_of_not_ge hm).le

private theorem scale_floor {n : ℕ} {h : ℝ≥0} (hh : 0 < h)
    (hl : dyad (n+1) ≤ h) (hu : h ≤ dyad n) :
    Real.sqrt (dyad n : ℝ) * Real.sqrt ((n : ℝ) * Real.log 2) ≤
      Real.sqrt (2 * (h : ℝ) * Real.log (1 / (h : ℝ))) := by
  have hp : (0 : ℝ) < h := by exact_mod_cast hh
  have ht : (0 : ℝ) < dyad n := by exact_mod_cast dyad_pos n
  have hc : (dyad n : ℝ) = (1/2 : ℝ)^n := by simp [dyad]
  have hl' : (dyad n : ℝ) ≤ 2*(h : ℝ) := by
    have hle : (dyad (n+1) : ℝ) ≤ h := by exact_mod_cast hl
    have he : (dyad (n+1) : ℝ) = (dyad n : ℝ)/2 := by simp [dyad, pow_succ, div_eq_mul_inv]
    rw [he] at hle
    linarith
  have hle : (h : ℝ) ≤ dyad n := by exact_mod_cast hu
  have hlog : (n : ℝ) * Real.log 2 ≤ Real.log (1 / (h : ℝ)) := by
    have hm := Real.log_le_log (show 0 < 1 / (dyad n : ℝ) by positivity)
      (one_div_le_one_div_of_le hp hle)
    have he : 1 / (dyad n : ℝ) = (2 : ℝ)^n := by rw [hc, div_pow, one_pow, one_div_div]; simp
    rwa [he, Real.log_pow] at hm
  rw [← Real.sqrt_mul ht.le]
  exact Real.sqrt_le_sqrt (mul_le_mul hl' hlog (by positivity) (by positivity))

end MO196711


namespace MO196711

private noncomputable def amp (n : ℕ) : ℝ := Real.sqrt ((n : ℝ) * Real.log 2) / 8

private theorem amp_nonneg (n : ℕ) : 0 ≤ amp n := by unfold amp; positivity

private theorem amp_sq (n : ℕ) : (amp n)^2 = (n : ℝ) * Real.log 2 / 64 := by
  have h : 0 ≤ (n : ℝ) * Real.log 2 := by positivity
  rw [amp, div_pow, Real.sq_sqrt h]; norm_num

theorem origin_excursion {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (η : ℝ≥0) (hη : 0 < η) :
    ∃ r ∈ Ioo (0 : ℝ≥0) 1, P {ω | ∃ h ∈ Ioo 0 r,
      (B h ω - B 0 ω) / Real.sqrt (2 * (h : ℝ) * Real.log (1 / (h : ℝ))) < -(1/2 : ℝ)} ≤ (η : ℝ≥0∞) := by
  let q : ℝ := Real.exp (-(Real.log 2 / 128))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hηr : (0 : ℝ) < η := by exact_mod_cast hη
  obtain ⟨M, hM⟩ := exists_nat_gt ((3072 : ℝ) / Real.log 2)
  have hM' := (div_lt_iff₀ hlog).1 hM
  have htend : Tendsto (fun n : ℕ => (4*(1-q)⁻¹)*q^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀.le hq₁).const_mul (4*(1-q)⁻¹)
  obtain ⟨N, hN, hsmall⟩ := ((eventually_ge_atTop (max 1 M)).and (htend.eventually_lt_const hηr)).exists
  have hn : N ≠ 0 := by have := le_trans (le_max_left 1 M) hN; omega
  refine ⟨dyad N, ⟨dyad_pos N, pow_lt_one₀ (by norm_num : (0 : ℝ≥0) ≤ 1/2) (by norm_num) hn⟩, ?_⟩
  let E (k : ℕ) : Set Ω := {ω | ∃ t : ℝ≥0, t ≤ dyad (N+k) ∧
    4*amp (N+k)*Real.sqrt (dyad (N+k) : ℝ) < |B t ω - B 0 ω|}
  have hsub : {ω | ∃ h ∈ Ioo (0 : ℝ≥0) (dyad N),
      (B h ω - B 0 ω) / Real.sqrt (2 * (h : ℝ) * Real.log (1 / (h : ℝ))) < -(1/2 : ℝ)} ⊆ ⋃ k, E k := by
    rintro ω ⟨h, hh, hbad⟩
    obtain ⟨k, hlo, hhi⟩ := dyad_cover hh.1 hh.2
    refine mem_iUnion.2 ⟨k, h, hhi, ?_⟩
    have hp : (0 : ℝ) < h := by exact_mod_cast hh.1
    have hl : (h : ℝ) < 1 := by
      exact_mod_cast (hh.2.trans (pow_lt_one₀ (by norm_num : (0 : ℝ≥0) ≤ 1/2) (by norm_num) hn : dyad N < 1))
    have hs : 0 < Real.sqrt (2*(h : ℝ)*Real.log (1/(h : ℝ))) :=
      Real.sqrt_pos.2 (mul_pos (by positivity) (Real.log_pos ((one_lt_div hp).2 hl)))
    have hb := (div_lt_iff₀ hs).1 hbad
    have hf := scale_floor hh.1 hlo hhi
    have hneg : B h ω - B 0 ω < 0 := by linarith
    rw [abs_of_neg hneg]
    unfold amp
    nlinarith only [hb, hf]
  calc
    _ ≤ P (⋃ k, E k) := measure_mono hsub
    _ ≤ ∑' k, P (E k) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((4*q^N)*q^k) := by
      apply ENNReal.tsum_le_tsum
      intro k
      have hMN : (M : ℝ) ≤ ((N+k : ℕ) : ℝ) := by exact_mod_cast ((le_max_right 1 M).trans (hN.trans (Nat.le_add_right _ _)))
      have ha : 48 ≤ (amp (N+k))^2 := by
        rw [amp_sq]
        linarith [mul_le_mul_of_nonneg_right hMN hlog.le]
      have H := scaled_brownian_max hB (dyad_pos (N+k)) (amp_nonneg (N+k)) ha
      have he : Real.exp (-((amp (N+k))^2/2)) = q^N*q^k := by
        rw [amp_sq, ← pow_add, ← Real.exp_nat_mul]
        apply congrArg Real.exp
        ring
      rw [he, ← mul_assoc] at H
      exact H
    _ = ENNReal.ofReal ((4*(1-q)⁻¹)*q^N) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_geometric_of_lt_one hq₀.le hq₁).mul_left _), tsum_mul_left,
        tsum_geometric_of_lt_one hq₀.le hq₁]
      ring_nf
    _ ≤ _ := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hsmall.le

end MO196711


/-- Brownian scaling and a dyadic maximal estimate give a summable excursion tail at zero. -/
theorem OMA.solution : OMA.R_mo_196711_R1.H2 := by
  intro Ω _ P _ B hB η hη
  simpa only [OMA.S_mo_196711.ratio, zero_add] using MO196711.origin_excursion P B hB η hη
