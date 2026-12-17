import OMAStatements.S_arxiv_1810_05630
import Mathlib

open MeasureTheory

namespace OMA.Aux1810
open OMA.S_arxiv_1810_05630 MeasureTheory



def slice_lb (c ρ : ℝ) (z : ℤ) (hz : 2 ≤ z) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/4) :
    ENNReal.ofReal ρ ≤ volume {t : ℝ | t ∈ Set.Icc (0:ℝ) 1 ∧ ∃ n : ℤ, |(z:ℝ) * t + c - n| ≤ ρ} := by
  set n0 : ℤ := ⌈c + ρ⌉
  have hzR : (2:ℝ) ≤ z := by exact_mod_cast hz
  have hzpos : (0:ℝ) < z := by linarith
  let I : ℕ → Set ℝ := fun j => Set.Icc ((n0 + j - c - ρ)/z) ((n0 + j - c + ρ)/z)
  have hsub : (⋃ j ∈ Finset.range (z.toNat - 1), I j) ⊆
      {t : ℝ | t ∈ Set.Icc (0:ℝ) 1 ∧ ∃ n : ℤ, |(z:ℝ) * t + c - n| ≤ ρ} := by
    intro t ht
    simp only [Set.mem_iUnion, Finset.mem_range] at ht
    obtain ⟨j, hj, hjt⟩ := ht
    obtain ⟨h1, h2⟩ := hjt
    rw [div_le_iff₀ hzpos] at h1
    rw [le_div_iff₀ hzpos] at h2
    have hn0 : c + ρ ≤ n0 := Int.le_ceil _
    have hn0' : (n0:ℝ) < c + ρ + 1 := Int.ceil_lt_add_one _
    have hjz : (j:ℝ) + 2 ≤ z := by
      have : j + 1 < z.toNat := by omega
      have h3 : ((j:ℤ) + 2 ≤ z) := by omega
      exact_mod_cast h3
    refine ⟨⟨?_, ?_⟩, n0 + j, ?_⟩
    · nlinarith
    · nlinarith
    · rw [abs_le]; push_cast; constructor <;> nlinarith
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (z.toNat - 1))) I := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    obtain ⟨a1, a2⟩ := hti
    obtain ⟨b1, b2⟩ := htj
    rw [div_le_iff₀ hzpos] at a1 b1
    rw [le_div_iff₀ hzpos] at a2 b2
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have hmeas : volume (⋃ j ∈ Finset.range (z.toNat - 1), I j) = ∑ j ∈ Finset.range (z.toNat - 1), volume (I j) :=
    measure_biUnion_finset hdisj (fun j _ => measurableSet_Icc)
  have hvol : ∀ j, volume (I j) = ENNReal.ofReal (2 * ρ / z) := by
    intro j
    simp only [I, Real.volume_Icc]
    congr 1; field_simp; ring
  refine le_trans ?_ (measure_mono hsub)
  rw [hmeas]
  simp only [hvol, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hcast : ((z.toNat - 1 : ℕ) : ℝ) = (z:ℝ) - 1 := by
    have : ((z.toNat - 1 : ℕ) : ℤ) = z - 1 := by omega
    exact_mod_cast this
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), hcast]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc', le_div_iff₀ hzpos]
  nlinarith


def symm_eq (t:ℝ) (y : Fin 2 → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm (t, y) = ![y 0, y 1, t] := by
  ext i; fin_cases i <;> rfl

def cube_lb (w : Fin 3 → ℤ) (hz : 2 ≤ w 2) (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/4) :
    ENNReal.ofReal ρ ≤ volume {x : Fin 3 → ℝ | x ∈ Set.Icc (0 : Fin 3 → ℝ) 1 ∧
      ∃ n : ℤ, |∑ i, (w i : ℝ) * x i - n| ≤ ρ} := by
  set S := {x : Fin 3 → ℝ | x ∈ Set.Icc (0 : Fin 3 → ℝ) 1 ∧
      ∃ n : ℤ, |∑ i, (w i : ℝ) * x i - n| ≤ ρ}
  have hS : MeasurableSet S := by
    have : S = Set.Icc (0 : Fin 3 → ℝ) 1 ∩ ⋃ n : ℤ, (fun x : Fin 3 → ℝ => ∑ i, (w i : ℝ) * x i - n) ⁻¹' Set.Icc (-ρ) ρ := by
      ext x; simp [S, abs_le]
    rw [this]
    refine measurableSet_Icc.inter (MeasurableSet.iUnion fun n => ?_)
    exact measurableSet_Icc.preimage (by fun_prop)
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  rw [← hmp.measure_preimage hS.nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (hS.preimage hmp.measurable)]
  have key : ∀ y : Fin 2 → ℝ, y ∈ Set.Icc (0 : Fin 2 → ℝ) 1 →
      ENNReal.ofReal ρ ≤ volume ((fun x => (x, y)) ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm ⁻¹' S)) := by
    intro y hy
    refine le_trans (slice_lb ((w 0 : ℝ) * y 0 + (w 1 : ℝ) * y 1) ρ (w 2) hz hρ0 hρ) (measure_mono ?_)
    intro t ht
    obtain ⟨⟨ht0, ht1⟩, n, hn⟩ := ht
    obtain ⟨hy0, hy1⟩ := hy
    simp only [Set.mem_preimage, S, symm_eq]
    refine ⟨⟨?_, ?_⟩, n, ?_⟩
    · intro i; fin_cases i
      · exact hy0 0
      · exact hy0 1
      · exact ht0
    · intro i; fin_cases i
      · exact hy1 0
      · exact hy1 1
      · exact ht1
    · simp only [Fin.sum_univ_three]
      simp
      convert hn using 2; ring
  calc ENNReal.ofReal ρ = ∫⁻ y in Set.Icc (0 : Fin 2 → ℝ) 1, ENNReal.ofReal ρ := by
        simp [Real.volume_Icc_pi]
    _ ≤ ∫⁻ y in Set.Icc (0 : Fin 2 → ℝ) 1, volume ((fun x => (x, y)) ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm ⁻¹' S)) :=
        setLIntegral_mono' measurableSet_Icc key
    _ ≤ _ := setLIntegral_le_lintegral _ _

noncomputable def qf (a : Upper 3 → ℝ) (w : Fin 3 → ℤ) : ℝ := ∑ i, ∑ j, entry a i j * (w i : ℝ) * (w j : ℝ)

noncomputable def fM (w : Fin 3 → ℤ) (M : ℕ) : (Fin 3 → ℤ) →₀ ℂ :=
  Finsupp.onFinset ((Finset.Icc (-(M:ℤ)) M).image (fun m : ℤ => m • w))
    (fun k => if k ∈ (Finset.Icc (-(M:ℤ)) M).image (fun m : ℤ => m • w) then 1 else 0)
    (by intro k hk; by_contra h; exact hk (if_neg h))

def fM_support (w : Fin 3 → ℤ) (M : ℕ) :
    (fM w M).support = (Finset.Icc (-(M:ℤ)) M).image (fun m : ℤ => m • w) := by
  classical
  ext k; simp only [fM, Finsupp.mem_support_iff, Finsupp.onFinset_apply]
  by_cases h : k ∈ (Finset.Icc (-(M:ℤ)) M).image (fun m : ℤ => m • w)
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => one_ne_zero⟩
  · rw [if_neg h]; exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩

def fM_apply (w : Fin 3 → ℤ) (M : ℕ) (k) (hk : k ∈ (Finset.Icc (-(M:ℤ)) M).image (fun m : ℤ => m • w)) :
    fM w M k = 1 := by
  classical
  simp only [fM, Finsupp.onFinset_apply]; rw [if_pos hk]

def smul_inj (w : Fin 3 → ℤ) (hw : w 2 ≠ 0) : Function.Injective (fun m : ℤ => m • w) := by
  intro m n h
  have := congrFun h 2
  simp at this
  rcases this with h | h
  · exact h
  · exact absurd h hw

def evol_eq (a : Upper 3 → ℝ) (w : Fin 3 → ℤ) (hw : w 2 ≠ 0) (M : ℕ) (t : ℝ) (x : Fin 3 → ℝ) :
    evolution a (fM w M) t x = ∑ m ∈ Finset.Icc (-(M:ℤ)) M,
      Complex.exp ((2 * Real.pi * ((m:ℝ) * (∑ i, (w i : ℝ) * x i) - t * ((m:ℝ)^2 * qf a w)) : ℝ) * Complex.I) := by
  classical
  unfold evolution
  rw [fM_support, Finset.sum_image (fun m _ n _ h => smul_inj w hw h)]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [fM_apply w M _ (Finset.mem_image_of_mem _ hm), one_mul]
  have e1 : (∑ i, (((m • w) i : ℤ) : ℝ) * x i) = (m:ℝ) * ∑ i, (w i : ℝ) * x i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring
  have e2 : (∑ i, ∑ j, entry a i j * (((m • w) i : ℤ) : ℝ) * (((m • w) j : ℤ) : ℝ)) = (m:ℝ)^2 * qf a w := by
    simp only [qf, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]; ring
  rw [e1, e2]

def fM_norm (w : Fin 3 → ℤ) (hw : w 2 ≠ 0) (M : ℕ) :
    ∑ k ∈ (fM w M).support, ‖fM w M k‖ ^ 2 = 2 * M + 1 := by
  classical
  rw [fM_support, Finset.sum_image (fun m _ n _ h => smul_inj w hw h)]
  rw [Finset.sum_congr rfl (fun m hm => by rw [fM_apply w M _ (Finset.mem_image_of_mem _ hm)])]
  simp only [norm_one, one_pow, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
  have : (M:ℤ) + 1 - -(M:ℤ) = ((2*M+1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]; push_cast; ring

def cos_ge (y : ℝ) (hy : |y| ≤ 4/5) : 1/2 ≤ Real.cos y := by
  have h := Real.cos_bound (x := y) (by linarith)
  have h1 : |y|^2 ≤ 16/25 := by nlinarith [abs_nonneg y]
  have h2 : |y|^4 ≤ (16/25)^2 := by nlinarith [abs_nonneg y, sq_nonneg (|y|^2)]
  rw [abs_le] at h
  have : y^2 = |y|^2 := (sq_abs y).symm
  nlinarith

def u_lb (a : Upper 3 → ℝ) (w : Fin 3 → ℤ) (hw : w 2 ≠ 0) (M : ℕ) (hM : 1 ≤ M)
    (hq : (M:ℝ)^2 * |qf a w| ≤ 1/16) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (x : Fin 3 → ℝ)
    (hx : ∃ n : ℤ, |∑ i, (w i : ℝ) * x i - n| ≤ 1 / (16 * M)) :
    (M:ℝ) ≤ ‖evolution a (fM w M) t x‖ := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨ht0, ht1⟩ := ht
  set θ := ∑ i, (w i : ℝ) * x i
  rw [evol_eq a w hw M t x]
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  have hterm : ∀ m ∈ Finset.Icc (-(M:ℤ)) M, (1/2 : ℝ) ≤
      (Complex.exp ((2 * Real.pi * ((m:ℝ) * θ - t * ((m:ℝ)^2 * qf a w)) : ℝ) * Complex.I)).re := by
    intro m hm
    rw [Complex.exp_ofReal_mul_I_re]
    have hmM : |(m:ℝ)| ≤ M := by
      rw [Finset.mem_Icc] at hm; rw [abs_le]; constructor <;> exact_mod_cast (by omega)
    have e : 2 * Real.pi * ((m:ℝ) * θ - t * ((m:ℝ)^2 * qf a w)) =
        2 * Real.pi * ((m:ℝ) * (θ - n) - t * ((m:ℝ)^2 * qf a w)) + ((m * n : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [e, Real.cos_add_int_mul_two_pi]
    apply cos_ge
    have b1 : |(m:ℝ) * (θ - n)| ≤ 1/16 := by
      rw [abs_mul]
      calc |(m:ℝ)| * |θ - n| ≤ M * (1 / (16 * M)) := by gcongr
        _ = 1/16 := by field_simp
    have b2 : |t * ((m:ℝ)^2 * qf a w)| ≤ 1/16 := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg (sq_nonneg _)]
      have : (m:ℝ)^2 ≤ (M:ℝ)^2 := by rw [← sq_abs]; gcongr
      calc t * ((m:ℝ)^2 * |qf a w|) ≤ 1 * ((M:ℝ)^2 * |qf a w|) := by gcongr
        _ ≤ 1/16 := by linarith
    have hpi := Real.pi_lt_d2
    have hpi0 := Real.pi_pos
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
    have b3 : |(m:ℝ) * (θ - n) - t * ((m:ℝ)^2 * qf a w)| ≤ 1/8 := by
      calc _ ≤ |(m:ℝ) * (θ - n)| + |t * ((m:ℝ)^2 * qf a w)| := abs_sub _ _
        _ ≤ 1/8 := by linarith
    nlinarith [abs_nonneg ((m:ℝ) * (θ - n) - t * ((m:ℝ)^2 * qf a w))]
  calc (M:ℝ) ≤ ∑ m ∈ Finset.Icc (-(M:ℤ)) M, (1/2 : ℝ) := by
        simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        have : (M:ℤ) + 1 - -(M:ℤ) = ((2*M+1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]; push_cast; linarith
    _ ≤ _ := Finset.sum_le_sum hterm

def G_meas (w : Fin 3 → ℤ) (ρ : ℝ) : MeasurableSet {x : Fin 3 → ℝ | x ∈ Set.Icc (0 : Fin 3 → ℝ) 1 ∧
      ∃ n : ℤ, |∑ i, (w i : ℝ) * x i - n| ≤ ρ} := by
  have : {x : Fin 3 → ℝ | x ∈ Set.Icc (0 : Fin 3 → ℝ) 1 ∧
      ∃ n : ℤ, |∑ i, (w i : ℝ) * x i - n| ≤ ρ} = Set.Icc (0 : Fin 3 → ℝ) 1 ∩ ⋃ n : ℤ, (fun x : Fin 3 → ℝ => ∑ i, (w i : ℝ) * x i - n) ⁻¹' Set.Icc (-ρ) ρ := by
    ext x; simp [abs_le]
  rw [this]
  refine measurableSet_Icc.inter (MeasurableSet.iUnion fun n => ?_)
  exact measurableSet_Icc.preimage (by fun_prop)

def evol_cont (a : Upper 3 → ℝ) (f : (Fin 3 → ℤ) →₀ ℂ) :
    Continuous (fun p : ℝ × (Fin 3 → ℝ) => ‖evolution a f p.1 p.2‖ ^ (3:ℝ)) := by
  unfold evolution
  refine Continuous.rpow_const ?_ (fun _ => Or.inr (by norm_num))
  fun_prop

def evol_cont_x (a : Upper 3 → ℝ) (f : (Fin 3 → ℤ) →₀ ℂ) (t : ℝ) :
    Continuous (fun x : Fin 3 → ℝ => ‖evolution a f t x‖ ^ (3:ℝ)) := by
  unfold evolution
  refine Continuous.rpow_const ?_ (fun _ => Or.inr (by norm_num))
  fun_prop

def int_lb (a : Upper 3 → ℝ) (w : Fin 3 → ℤ) (hz : 2 ≤ w 2) (M : ℕ) (hM : 1 ≤ M)
    (hq : (M:ℝ)^2 * |qf a w| ≤ 1/16) :
    (M:ℝ)^2/16 ≤ ∫ t in Set.Icc (0:ℝ) 1, ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1,
      ‖evolution a (fM w M) t x‖ ^ (3:ℝ) := by
  have hw : w 2 ≠ 0 := by omega
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hc := evol_cont a (fM w M)
  set G := {x : Fin 3 → ℝ | x ∈ Set.Icc (0 : Fin 3 → ℝ) 1 ∧
      ∃ n : ℤ, |∑ i, (w i : ℝ) * x i - n| ≤ 1 / (16 * M)}
  have hGm : MeasurableSet G := G_meas w _
  have hGvol : ENNReal.ofReal (1 / (16 * M)) ≤ volume G :=
    cube_lb w hz _ (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hGfin : volume G ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (fun x hx => hx.1))
    rw [Real.volume_Icc_pi]; simp
  have hGreal : 1 / (16 * M) ≤ (volume G).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hGfin]; exact hGvol
  have inner : ∀ t ∈ Set.Icc (0:ℝ) 1, (M:ℝ)^2/16 ≤ ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1,
      ‖evolution a (fM w M) t x‖ ^ (3:ℝ) := by
    intro t ht
    have hct : Continuous (fun x : Fin 3 → ℝ => ‖evolution a (fM w M) t x‖ ^ (3:ℝ)) :=
      evol_cont_x a _ t
    calc (M:ℝ)^2/16 ≤ (volume G).toReal * (M:ℝ)^3 := by
          calc (M:ℝ)^2/16 = 1 / (16 * M) * (M:ℝ)^3 := by field_simp
            _ ≤ _ := by gcongr
      _ = ∫ x in G, (M:ℝ)^3 := by rw [setIntegral_const]; simp [Measure.real]
      _ ≤ ∫ x in G, ‖evolution a (fM w M) t x‖ ^ (3:ℝ) := by
          refine setIntegral_mono_on ?_ ?_ hGm ?_
          · exact integrableOn_const (by simpa using hGfin)
          · exact (hct.continuousOn.integrableOn_compact isCompact_Icc).mono_set (fun x hx => hx.1)
          · intro x hx
            have := u_lb a w hw M hM hq t ht x hx.2
            rw [show (M:ℝ)^3 = (M:ℝ)^(3:ℝ) by norm_cast]
            exact Real.rpow_le_rpow (by positivity) this (by norm_num)
      _ ≤ _ := by
          refine setIntegral_mono_set (hct.continuousOn.integrableOn_compact isCompact_Icc) ?_ ?_
          · exact Filter.Eventually.of_forall (fun x => by positivity)
          · exact Filter.Eventually.of_forall (fun x hx => hx.1)
  have hF : Continuous (fun t => ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖evolution a (fM w M) t x‖ ^ (3:ℝ)) :=
    continuous_parametric_integral_of_continuous (f := fun t x => ‖evolution a (fM w M) t x‖ ^ (3:ℝ)) hc isCompact_Icc
  calc (M:ℝ)^2/16 = ∫ t in Set.Icc (0:ℝ) 1, (M:ℝ)^2/16 := by
        rw [setIntegral_const]; simp [Measure.real]
    _ ≤ _ := setIntegral_mono_on (integrableOn_const (by simp)) (hF.continuousOn.integrableOn_compact isCompact_Icc)
        measurableSet_Icc inner

def Pd (d : ℕ) (a : Upper d → ℝ) : Prop :=
  ∀ p ε : ℝ, 2 ≤ p → 0 < ε →
    ∃ K : ℝ, 0 < K ∧
      ∀ (N T : ℝ), 1 ≤ N → 1 ≤ T →
        ∀ f : (Fin d → ℤ) →₀ ℂ,
          (∀ k ∈ f.support, ∑ i, (k i : ℝ) ^ 2 ≤ N ^ 2) →
          (∫ t in Set.Icc 0 T,
            ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
              ‖evolution a f t x‖ ^ p) ^ (1 / p) ≤
            K * N ^ ε *
              (N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) +
                T ^ (1 / p) * ∑ n ∈ Finset.range (d + 1),
                  N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p)) *
              Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2)

def rhs_bd (N : ℝ) (hN : 1 ≤ N) :
    (N ^ (((3:ℕ) : ℝ) / 2 - (((3:ℕ) : ℝ) + 2) / 3) +
      (1:ℝ) ^ (1 / (3:ℝ)) * ∑ n ∈ Finset.range (3 + 1),
        N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / 3)) ≤ 5 := by
  have h : ∀ e : ℝ, e ≤ 0 → N ^ e ≤ 1 := fun e he => Real.rpow_le_one_of_one_le_of_nonpos hN he
  simp only [Real.one_rpow, one_mul, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  refine le_trans (add_le_add (h _ ?_) (add_le_add (add_le_add (add_le_add (h _ ?_) (h _ ?_)) (h _ ?_)) (h _ ?_))) (by norm_num) <;> norm_num

def fail_at (a : Upper 3 → ℝ) (C : ℝ) (hC : 0 < C)
    (h : ∀ R : ℝ, ∃ w : Fin 3 → ℤ, R ≤ w 2 ∧ |w 0| ≤ w 2 ∧ |w 1| ≤ w 2 ∧ |qf a w| ≤ C / w 2) :
    ¬ Pd 3 a := by
  intro H
  obtain ⟨K, hK, hb⟩ := H 3 (1/36) (by norm_num) (by norm_num)
  set B : ℝ := 16^12 * (5*K)^36 * (128*C) * 3^18
  have hB : 0 < B := by positivity
  set Y : ℝ := B + 1
  obtain ⟨w, hzR, hw0, hw1, hqw⟩ := h (max 2 (16*C*(Y+1)^2))
  set z : ℝ := (w 2 : ℝ)
  have hz2 : (2:ℝ) ≤ z := le_trans (le_max_left _ _) hzR
  have hzY : 16*C*(Y+1)^2 ≤ z := le_trans (le_max_right _ _) hzR
  have hz2i : 2 ≤ w 2 := Int.cast_le.mp (show ((2:ℤ):ℝ) ≤ ((w 2:ℤ):ℝ) by push_cast; exact hz2)
  have hwne : w 2 ≠ 0 := by omega
  have hzpos : 0 < z := by linarith
  set M : ℕ := ⌊Real.sqrt (z / (16*C))⌋₊
  have hs0 : 0 ≤ Real.sqrt (z / (16*C)) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (z / (16*C)) ^ 2 = z / (16*C) := Real.sq_sqrt (by positivity)
  have hMle : (M:ℝ) ≤ Real.sqrt (z / (16*C)) := Nat.floor_le hs0
  have hMgt : Real.sqrt (z / (16*C)) < M + 1 := Nat.lt_floor_add_one _
  have hsY : Y + 1 ≤ Real.sqrt (z / (16*C)) := by
    rw [Real.le_sqrt (by positivity) (by positivity), le_div_iff₀ (by positivity)]; linarith
  have hMY : Y ≤ M := by linarith
  have hM1 : (1:ℝ) ≤ M := by have : (0:ℝ) < B := hB; linarith
  have hM1n : 1 ≤ M := by exact_mod_cast hM1
  have hMpos : (0:ℝ) < M := by linarith
  have hM2 : 16 * C * (M:ℝ)^2 ≤ z := by
    have : (M:ℝ)^2 ≤ z / (16*C) := by rw [← hsq]; gcongr
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hzM : z ≤ 64 * C * (M:ℝ)^2 := by
    have : z / (16*C) < ((M:ℝ)+1)^2 := by rw [← hsq]; gcongr
    rw [div_lt_iff₀ (by positivity)] at this
    have h4 : ((M:ℝ)+1)^2 ≤ 4*(M:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0:ℝ) ≤ 16 * C)]
  have hq : (M:ℝ)^2 * |qf a w| ≤ 1/16 := by
    calc (M:ℝ)^2 * |qf a w| ≤ (M:ℝ)^2 * (C / z) := by gcongr
      _ ≤ 1/16 := by rw [mul_div_assoc', div_le_iff₀ hzpos]; linarith
  -- N
  set S : ℝ := ∑ i, (w i : ℝ)^2
  have hw0' : |(w 0 : ℝ)| ≤ z := by
    have := (Int.cast_le (R := ℝ)).mpr hw0; rwa [Int.cast_abs] at this
  have hw1' : |(w 1 : ℝ)| ≤ z := by
    have := (Int.cast_le (R := ℝ)).mpr hw1; rwa [Int.cast_abs] at this
  have hS : S ≤ 3 * z^2 := by
    simp only [S, Fin.sum_univ_three]
    have a0 : (w 0 : ℝ)^2 ≤ z^2 := by rw [← sq_abs]; gcongr
    have a1 : (w 1 : ℝ)^2 ≤ z^2 := by rw [← sq_abs]; gcongr
    linarith
  have hS4 : z^2 ≤ S := by
    simp only [S, Fin.sum_univ_three]; nlinarith [sq_nonneg (w 0 : ℝ), sq_nonneg (w 1 : ℝ)]
  set N : ℝ := M * Real.sqrt S
  have hsqS : Real.sqrt S ^ 2 = S := Real.sq_sqrt (by nlinarith)
  have hN1 : 1 ≤ N := by
    have : z ≤ Real.sqrt S := Real.le_sqrt_of_sq_le hS4
    nlinarith
  have hNub : N ≤ 128 * C * (M:ℝ)^3 := by
    have : Real.sqrt S ≤ 2 * z := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    calc N ≤ M * (2 * z) := mul_le_mul_of_nonneg_left this hMpos.le
      _ ≤ M * (2 * (64 * C * (M:ℝ)^2)) := by gcongr
      _ = _ := by ring
  have hsupp : ∀ k ∈ (fM w M).support, ∑ i, (k i : ℝ) ^ 2 ≤ N ^ 2 := by
    intro k hk
    rw [fM_support] at hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    have hmM : (m:ℝ)^2 ≤ (M:ℝ)^2 := by
      rw [Finset.mem_Icc] at hm; rw [← sq_abs]
      have : |(m:ℝ)| ≤ M := by rw [abs_le]; constructor <;> exact_mod_cast (by omega)
      gcongr
    have e : ∑ i, (((m • w) i : ℤ) : ℝ) ^ 2 = (m:ℝ)^2 * S := by
      simp only [S, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Int.cast_mul]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [e, show N^2 = (M:ℝ)^2 * S by simp only [N]; rw [mul_pow, hsqS]]
    gcongr
  have main_ineq := hb N 1 hN1 le_rfl (fM w M) hsupp
  rw [fM_norm w hwne M] at main_ineq
  have hrhs := rhs_bd N hN1
  have hlhs := int_lb a w hz2i M hM1n hq
  -- combine
  set I := ∫ t in Set.Icc (0:ℝ) 1, ∫ x in Set.Icc (0 : Fin 3 → ℝ) 1, ‖evolution a (fM w M) t x‖ ^ (3:ℝ)
  have hL : ((M:ℝ)^2/16) ^ (1/(3:ℝ)) ≤ I ^ (1/(3:ℝ)) :=
    Real.rpow_le_rpow (by positivity) hlhs (by norm_num)
  have hNe : N ^ (1/(36:ℝ)) ≤ (128 * C * (M:ℝ)^3) ^ (1/(36:ℝ)) :=
    Real.rpow_le_rpow (by linarith) hNub (by norm_num)
  have hsq3 : Real.sqrt (2 * M + 1) ≤ Real.sqrt (3 * M) := Real.sqrt_le_sqrt (by linarith)
  have hparen0 : 0 ≤ (N ^ (((3:ℕ) : ℝ) / 2 - (((3:ℕ) : ℝ) + 2) / 3) +
      (1:ℝ) ^ (1 / (3:ℝ)) * ∑ n ∈ Finset.range (3 + 1),
        N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / 3)) := by positivity
  have key : ((M:ℝ)^2/16) ^ (1/(3:ℝ)) ≤ 5 * K * (128 * C * (M:ℝ)^3) ^ (1/(36:ℝ)) * Real.sqrt (3 * M) := by
    refine le_trans hL (le_trans main_ineq ?_)
    calc K * N ^ (1/(36:ℝ)) * (N ^ (((3:ℕ) : ℝ) / 2 - (((3:ℕ) : ℝ) + 2) / 3) +
      (1:ℝ) ^ (1 / (3:ℝ)) * ∑ n ∈ Finset.range (3 + 1),
        N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / 3)) * Real.sqrt (2 * M + 1)
        ≤ K * (128 * C * (M:ℝ)^3) ^ (1/(36:ℝ)) * 5 * Real.sqrt (3 * M) := by gcongr
      _ = _ := by ring
  -- raise to 36th power
  have key36 := pow_le_pow_left₀ (by positivity) key 36
  have l1 : (((M:ℝ)^2/16) ^ (1/(3:ℝ)))^36 = ((M:ℝ)^2/16)^12 := by
    rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have l2 : ((128 * C * (M:ℝ)^3) ^ (1/(36:ℝ)))^36 = 128 * C * (M:ℝ)^3 := by
    rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have l3 : (Real.sqrt (3 * M))^36 = (3 * (M:ℝ))^18 := by
    rw [show (36:ℕ) = 2 * 18 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
  rw [mul_pow, mul_pow, l1, l2, l3] at key36
  have hM3 : (M:ℝ) ≤ (M:ℝ)^3 := le_self_pow₀ hM1 (by norm_num)
  have hlt : B < (M:ℝ)^3 := by simp only [Y] at hMY; linarith
  have e1 : ((M:ℝ)^2/16)^12 = ((M:ℝ)^3 * (M:ℝ)^21) / 16^12 := by ring
  have e2 : (5*K)^36 * (128 * C * (M:ℝ)^3) * (3 * (M:ℝ))^18 = (B * (M:ℝ)^21) / 16^12 := by
    simp only [B]; ring
  rw [e1, e2] at key36
  have : (B * (M:ℝ)^21) / 16^12 < ((M:ℝ)^3 * (M:ℝ)^21) / 16^12 :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt (by positivity)) (by norm_num)
  linarith


def sum_antitone_le (f : ℕ → ℝ) (hf : Antitone f) (J : Finset ℕ) :
    ∑ j ∈ J, f j ≤ ∑ i ∈ Finset.range J.card, f i := by
  induction J using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has, Finset.sum_range_succ]
    have hcard : s.card ≤ a := by
      have : s ⊆ Finset.range a := fun x hx => Finset.mem_range.mpr (ha x hx)
      simpa using Finset.card_le_card this
    linarith [hf hcard]

def sqrt_sum (m : ℕ) : ∑ i ∈ Finset.range m, 1 / Real.sqrt ((i:ℝ) + 1) ≤ 2 * Real.sqrt m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : 1 / Real.sqrt ((k:ℝ) + 1) ≤ 2 * (Real.sqrt ((k:ℝ)+1) - Real.sqrt k) := by
      have hk1 : 0 < Real.sqrt ((k:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
      have hk0 : 0 ≤ Real.sqrt (k:ℝ) := Real.sqrt_nonneg _
      have hle : Real.sqrt (k:ℝ) ≤ Real.sqrt ((k:ℝ)+1) := Real.sqrt_le_sqrt (by linarith)
      have e1 : Real.sqrt ((k:ℝ)+1)^2 = (k:ℝ)+1 := Real.sq_sqrt (by positivity)
      have e0 : Real.sqrt (k:ℝ)^2 = (k:ℝ) := Real.sq_sqrt (by positivity)
      rw [div_le_iff₀ hk1]
      nlinarith
    push_cast
    linarith

noncomputable def phi (A : ℤ) : ℝ := 1 / Real.sqrt (max 1 |(A:ℝ)|)

def phi_le_one (A : ℤ) : phi A ≤ 1 := by
  unfold phi
  rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
  exact Real.one_le_sqrt.mpr (le_max_left _ _)

def phi_nonneg (A : ℤ) : 0 ≤ phi A := by unfold phi; positivity

def phi_le (A : ℤ) (r : ℝ) (hr : 1 ≤ r) (h : r ≤ |(A:ℝ)|) : phi A ≤ 1 / Real.sqrt r := by
  unfold phi
  apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
  exact Real.sqrt_le_sqrt (le_trans h (le_max_right _ _))

/-- sum over an injective image in ℕ of shifted values -/
def half_sum (D : ℝ) (hD : 1 ≤ D) (X : Finset ℤ) (n : ℕ) (hX : X.card ≤ n) (κ : ℤ → ℕ)
    (hκ : Set.InjOn κ X) (g : ℤ → ℝ) (hg : ∀ x ∈ X, g x ≤ 1 / Real.sqrt (D * ((κ x : ℝ) + 1))) :
    ∑ x ∈ X, g x ≤ 2 * Real.sqrt n / Real.sqrt D := by
  have hD0 : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by linarith)
  have f_anti : Antitone (fun i : ℕ => 1 / Real.sqrt ((i:ℝ) + 1)) := by
    intro i j hij
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
    apply Real.sqrt_le_sqrt; have : (i:ℝ) ≤ j := by exact_mod_cast hij
    linarith
  calc ∑ x ∈ X, g x ≤ ∑ x ∈ X, (1 / Real.sqrt D) * (1 / Real.sqrt ((κ x : ℝ) + 1)) := by
        refine Finset.sum_le_sum (fun x hx => le_trans (hg x hx) (le_of_eq ?_))
        rw [Real.sqrt_mul (by linarith)]; field_simp
    _ = (1 / Real.sqrt D) * ∑ j ∈ X.image κ, 1 / Real.sqrt ((j : ℝ) + 1) := by
        rw [← Finset.mul_sum, Finset.sum_image hκ]
    _ ≤ (1 / Real.sqrt D) * ∑ i ∈ Finset.range (X.image κ).card, 1 / Real.sqrt ((i : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_left (sum_antitone_le _ f_anti _) (by positivity)
    _ ≤ (1 / Real.sqrt D) * (2 * Real.sqrt n) := by
        gcongr
        refine le_trans (sqrt_sum _) ?_
        gcongr
        exact_mod_cast le_trans Finset.card_image_le hX
    _ = _ := by field_simp

def prog_sum (D c X0 : ℤ) (n : ℕ) (hD : 1 ≤ D) :
    ∑ x ∈ Finset.Ico X0 (X0 + n), phi (D * x - c) ≤ 2 + 4 * Real.sqrt n / Real.sqrt D := by
  set X := Finset.Ico X0 (X0 + n)
  set x0 := c / D
  have hDpos : 0 < D := by omega
  have h1 : D * x0 ≤ c := Int.mul_ediv_self_le hDpos.ne'
  have h2 : c < D * x0 + D := by
    have := Int.emod_lt_of_pos c hDpos; have := Int.mul_ediv_add_emod c D; linarith
  have hDR : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hXc : ∀ Y ⊆ X, Y.card ≤ n := fun Y hY => by
    have := Finset.card_le_card hY; simp [X] at this; omega
  set P := X.filter (fun x => x0 + 2 ≤ x)
  set Q := X.filter (fun x => x ≤ x0 - 1)
  set R := X.filter (fun x => ¬ (x0 + 2 ≤ x) ∧ ¬ (x ≤ x0 - 1))
  have split : ∑ x ∈ X, phi (D * x - c) = ∑ x ∈ P, phi (D * x - c) + ∑ x ∈ Q, phi (D * x - c) +
      ∑ x ∈ R, phi (D * x - c) := by
    rw [← Finset.sum_filter_add_sum_filter_not X (fun x => x0 + 2 ≤ x)]
    rw [← Finset.sum_filter_add_sum_filter_not (X.filter (fun x => ¬ (x0 + 2 ≤ x))) (fun x => x ≤ x0 - 1)]
    simp only [Finset.filter_filter, P, Q, R]
    have e : X.filter (fun x => ¬ (x0 + 2 ≤ x) ∧ x ≤ x0 - 1) = X.filter (fun x => x ≤ x0 - 1) := by
      apply Finset.filter_congr; intro x _; constructor
      · exact fun h => h.2
      · intro h; exact ⟨by omega, h⟩
    rw [e]; ring
  have hP : ∑ x ∈ P, phi (D * x - c) ≤ 2 * Real.sqrt n / Real.sqrt D := by
    apply half_sum (D:ℝ) hDR P n (hXc P (Finset.filter_subset _ _)) (fun x => (x - x0 - 2).toNat)
    · intro x hx y hy hxy
      simp only [P, Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only at hxy; omega
    · intro x hx
      simp only [P, Finset.mem_filter] at hx
      apply phi_le
      · have : (0:ℝ) ≤ ((x - x0 - 2).toNat : ℝ) := by positivity
        nlinarith
      · have e : (((x - x0 - 2).toNat : ℕ) : ℝ) + 1 = ((x - x0 - 1 : ℤ) : ℝ) := by
          have : ((x - x0 - 2).toNat : ℤ) + 1 = x - x0 - 1 := by omega
          exact_mod_cast this
        rw [e]
        have : D * (x - x0 - 1) ≤ D * x - c := by nlinarith
        have : (0:ℤ) ≤ D * (x - x0 - 1) := by nlinarith
        rw [abs_of_nonneg (by push_cast; exact_mod_cast (by linarith : (0:ℤ) ≤ D * x - c))]
        exact_mod_cast (by linarith : D * (x - x0 - 1) ≤ D * x - c)
  have hQ : ∑ x ∈ Q, phi (D * x - c) ≤ 2 * Real.sqrt n / Real.sqrt D := by
    apply half_sum (D:ℝ) hDR Q n (hXc Q (Finset.filter_subset _ _)) (fun x => (x0 - 1 - x).toNat)
    · intro x hx y hy hxy
      simp only [Q, Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only at hxy; omega
    · intro x hx
      simp only [Q, Finset.mem_filter] at hx
      apply phi_le
      · have : (0:ℝ) ≤ ((x0 - 1 - x).toNat : ℝ) := by positivity
        nlinarith
      · have e : (((x0 - 1 - x).toNat : ℕ) : ℝ) + 1 = ((x0 - x : ℤ) : ℝ) := by
          have : ((x0 - 1 - x).toNat : ℤ) + 1 = x0 - x := by omega
          exact_mod_cast this
        rw [e]
        have : D * (x0 - x) ≤ c - D * x := by nlinarith
        have : (0:ℤ) ≤ D * (x0 - x) := by nlinarith
        rw [abs_of_nonpos (by push_cast; exact_mod_cast (by linarith : D * x - c ≤ 0))]
        push_cast
        have := (Int.cast_le (R := ℝ)).mpr (by linarith : D * (x0 - x) ≤ c - D * x)
        push_cast at this; linarith
  have hR : ∑ x ∈ R, phi (D * x - c) ≤ 2 := by
    have hsub : R ⊆ {x0, x0 + 1} := by
      intro x hx; simp only [R, Finset.mem_filter] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    calc ∑ x ∈ R, phi (D * x - c) ≤ ∑ x ∈ R, (1:ℝ) := Finset.sum_le_sum (fun x _ => phi_le_one _)
      _ = R.card := by simp
      _ ≤ 2 := by
          have := le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
          exact_mod_cast this
  rw [split]
  have : 2 * Real.sqrt n / Real.sqrt D + 2 * Real.sqrt n / Real.sqrt D = 4 * Real.sqrt n / Real.sqrt D := by ring
  linarith


def bonf {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (E : ι → Set α) (hE : ∀ i, MeasurableSet (E i)) :
    ∑ i ∈ s, μ.real (E i) - ∑ i ∈ s, ∑ j ∈ s.erase i, μ.real (E i ∩ E j) ≤ μ.real (⋃ i ∈ s, E i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
    have hU : MeasurableSet (⋃ i ∈ s, E i) := Finset.measurableSet_biUnion s (fun i _ => hE i)
    have hun := measureReal_union_add_inter (μ := μ) (s := E a) hU (measure_ne_top _ _) (measure_ne_top _ _)
    have hint : μ.real (E a ∩ ⋃ i ∈ s, E i) ≤ ∑ j ∈ s, μ.real (E a ∩ E j) := by
      rw [Set.inter_iUnion₂]
      exact measureReal_biUnion_finset_le s _
    have hD : ∑ i ∈ s, ∑ j ∈ s.erase i, μ.real (E i ∩ E j) ≤
        ∑ i ∈ s, ∑ j ∈ (insert a s).erase i, μ.real (E i ∩ E j) := by
      apply Finset.sum_le_sum; intro i hi
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj; rw [Finset.mem_erase] at hj ⊢; exact ⟨hj.1, Finset.mem_insert_of_mem hj.2⟩
      · intro _ _ _; exact measureReal_nonneg
    linarith

def cnt_mult (a n d : ℕ) (hd : 0 < d) :
    ((Finset.Ico a (a + n)).filter (d ∣ ·)).card ≤ n / d + 1 := by
  have hinj : Set.InjOn (fun x => x / d) ((Finset.Ico a (a + n)).filter (d ∣ ·) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    simp only at hxy
    rw [← Nat.div_mul_cancel hx.2, ← Nat.div_mul_cancel hy.2, hxy]
  have hmap : ((Finset.Ico a (a + n)).filter (d ∣ ·)).image (fun x => x / d) ⊆
      Finset.Icc ((a + d - 1) / d) ((a + n - 1) / d) := by
    intro k hk
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Ico] at hk
    obtain ⟨x, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hk
    rw [Finset.mem_Icc]
    constructor
    · obtain ⟨m, rfl⟩ := h3
      rw [Nat.mul_div_cancel_left _ hd]
      rw [Nat.div_le_iff_le_mul_add_pred hd]; omega
    · exact Nat.div_le_div_right (by omega)
  have hcard := Finset.card_le_card hmap
  rw [Finset.card_image_of_injOn hinj] at hcard
  have hc := Nat.card_Icc ((a + d - 1) / d) ((a + n - 1) / d)
  have h1 : (a + n - 1) / d ≤ (a + d - 1) / d + n / d := by
    have e1 := Nat.div_add_mod (a + d - 1) d
    have e3 := Nat.mod_lt (a + d - 1) hd
    generalize hAdef : (a + d - 1) / d = A at e1 ⊢
    have hA : a ≤ d * A := by omega
    calc (a + n - 1) / d ≤ (d * A + (n - 1)) / d := Nat.div_le_div_right (by omega)
      _ = A + (n - 1) / d := by rw [Nat.mul_add_div hd]
      _ ≤ A + n / d := by gcongr; omega
  rw [hc] at hcard
  have hf : 0 ≤ n / d := Nat.zero_le _
  omega

def nonpar (n x y z x' y' z' : ℕ) (hz1 : 100 * n ≤ z) (hz2 : z < 101 * n)
    (hz1' : 100 * n ≤ z') (hz2' : z' < 101 * n) (hg : Nat.gcd (Nat.gcd x y) z ≤ 100)
    (hx : x * z' = x' * z) (hy : y * z' = y' * z) : z = z' := by
  by_contra hne
  have hzpos : 0 < z := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; omega
    · omega
  set g := Nat.gcd z z'
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hzpos
  have hcop := Nat.coprime_div_gcd_div_gcd (m := z) (n := z') hgpos
  set u := z / g
  set u' := z' / g
  have hzu : z = u * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left z z')).symm
  have hzu' : z' = u' * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right z z')).symm
  have hux : u ∣ x := by
    have : x * u' = x' * u := by
      have h := hx; rw [hzu, hzu'] at h
      have : (x * u') * g = (x' * u) * g := by linarith [h, mul_assoc x u' g, mul_assoc x' u g]
      exact Nat.eq_of_mul_eq_mul_right hgpos this
    have : u ∣ x * u' := ⟨x', by linarith [this, mul_comm x' u]⟩
    exact hcop.dvd_of_dvd_mul_right this
  have huy : u ∣ y := by
    have : y * u' = y' * u := by
      have h := hy; rw [hzu, hzu'] at h
      have : (y * u') * g = (y' * u) * g := by linarith [h, mul_assoc y u' g, mul_assoc y' u g]
      exact Nat.eq_of_mul_eq_mul_right hgpos this
    have : u ∣ y * u' := ⟨y', by linarith [this, mul_comm y' u]⟩
    exact hcop.dvd_of_dvd_mul_right this
  have huz : u ∣ z := ⟨g, by rw [hzu]⟩
  have hu100 : u ≤ 100 := le_trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hzpos)
    (Nat.dvd_gcd (Nat.dvd_gcd hux huy) huz)) hg
  have hgn : g < n := by
    rcases lt_or_gt_of_ne hne with h | h
    · have : g ∣ z' - z := Nat.dvd_sub (Nat.gcd_dvd_right z z') (Nat.gcd_dvd_left z z')
      have := Nat.le_of_dvd (by omega) this; omega
    · have : g ∣ z - z' := Nat.dvd_sub (Nat.gcd_dvd_left z z') (Nat.gcd_dvd_right z z')
      have := Nat.le_of_dvd (by omega) this; omega
  have : z ≤ 100 * (n - 1) := by
    rw [hzu]; calc u * g ≤ 100 * g := Nat.mul_le_mul_right _ hu100
      _ ≤ 100 * (n - 1) := Nat.mul_le_mul_left _ (by omega)
  omega

def tele (N : ℕ) (hN : 101 ≤ N) :
    ∑ d ∈ Finset.Ico 101 N, (1:ℝ) / ((d:ℝ) * ((d:ℝ) - 1)) = 1/100 - 1/((N:ℝ) - 1) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    have : (101:ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    have h1 : (k:ℝ) - 1 ≠ 0 := by linarith
    have h2 : (k:ℝ) ≠ 0 := by linarith
    have h3 : (k:ℝ) + 1 - 1 = k := by ring
    rw [h3]
    field_simp
    ring

def cube_series (N : ℕ) : ∑ d ∈ Finset.Ico 101 N, (1:ℝ) / (d:ℝ)^3 ≤ 1/10000 := by
  rcases le_or_gt N 101 with h | h
  · rw [Finset.Ico_eq_empty (by omega)]; simp
  · calc ∑ d ∈ Finset.Ico 101 N, (1:ℝ) / (d:ℝ)^3
        ≤ ∑ d ∈ Finset.Ico 101 N, (1/100) * ((1:ℝ) / ((d:ℝ) * ((d:ℝ) - 1))) := by
          apply Finset.sum_le_sum; intro d hd
          rw [Finset.mem_Ico] at hd
          have : (101:ℝ) ≤ d := by exact_mod_cast hd.1
          have h1 : (0:ℝ) < (d:ℝ) * ((d:ℝ) - 1) := by nlinarith
          rw [div_le_iff₀ (by positivity), show (1:ℝ)/100 * (1 / ((d:ℝ) * ((d:ℝ) - 1))) * (d:ℝ)^3
            = (d:ℝ)^3 / (100 * ((d:ℝ) * ((d:ℝ) - 1))) by field_simp]
          rw [le_div_iff₀ (by positivity)]
          nlinarith
      _ = (1/100) * (1/100 - 1/((N:ℝ) - 1)) := by rw [← Finset.mul_sum, tele N h.le]
      _ ≤ 1/10000 := by
          have : (101:ℝ) ≤ N := by exact_mod_cast h.le
          have : 0 ≤ 1/((N:ℝ) - 1) := by apply div_nonneg <;> linarith
          linarith

def boxN (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.Ico (60*n) (61*n) ×ˢ Finset.Ico (80*n) (81*n) ×ˢ Finset.Ico (100*n) (101*n)

def Wn (n : ℕ) : Finset (ℕ × ℕ × ℕ) := (boxN n).filter (fun p => Nat.gcd (Nat.gcd p.1 p.2.1) p.2.2 ≤ 100)

def cube_bd (n d : ℕ) (hd : 0 < d) : (((n / d + 1 : ℕ) : ℝ))^3 ≤ 8 * (n:ℝ)^3 / (d:ℝ)^3 + 1 := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  rcases le_or_gt d n with h | h
  · have h1 : ((n / d : ℕ) : ℝ) ≤ (n:ℝ) / d := Nat.cast_div_le
    have h2 : (1:ℝ) ≤ (n:ℝ) / d := by rw [le_div_iff₀ hdR]; simp; exact_mod_cast h
    have h3 : (((n / d + 1 : ℕ) : ℝ)) ≤ 2 * ((n:ℝ) / d) := by push_cast; linarith
    have h4 := pow_le_pow_left₀ (by positivity) h3 3
    have : (2 * ((n:ℝ) / d))^3 = 8 * (n:ℝ)^3 / (d:ℝ)^3 := by field_simp; ring
    linarith
  · rw [Nat.div_eq_of_lt h]; simp; positivity

def card_mult_box (n a d : ℕ) (hd : 0 < d) :
    (((Finset.Ico a (a + n)).filter (d ∣ ·)).card : ℝ) ≤ ((n / d + 1 : ℕ) : ℝ) := by
  exact_mod_cast cnt_mult a n d hd

def Wn_card (n : ℕ) : (n:ℝ)^3 - (8 * (n:ℝ)^3 / 10000 + 101 * n) ≤ (Wn n).card := by
  have hbox : (boxN n).card = n^3 := by
    simp only [boxN, Finset.card_product, Nat.card_Ico]
    have : 61 * n - 60 * n = n := by omega
    have : 81 * n - 80 * n = n := by omega
    have : 101 * n - 100 * n = n := by omega
    simp only [*]; ring
  set bad := (boxN n).filter (fun p => ¬ Nat.gcd (Nat.gcd p.1 p.2.1) p.2.2 ≤ 100)
  have hsplit : (Wn n).card + bad.card = n^3 := by
    rw [← hbox, Wn]; exact Finset.card_filter_add_card_filter_not _
  have hsub : bad ⊆ (Finset.Ico 101 (101*n)).biUnion (fun d =>
      ((Finset.Ico (60*n) (60*n + n)).filter (d ∣ ·)) ×ˢ ((Finset.Ico (80*n) (80*n+n)).filter (d ∣ ·)) ×ˢ
      ((Finset.Ico (100*n) (100*n+n)).filter (d ∣ ·))) := by
    intro p hp
    obtain ⟨x, y, z⟩ := p
    simp only [bad, boxN, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
    obtain ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩, hg⟩ := hp
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_product, Finset.mem_filter]
    set g := Nat.gcd (Nat.gcd x y) z
    have hzpos : 0 < z := by omega
    have hgz : g ≤ z := Nat.le_of_dvd hzpos (Nat.gcd_dvd_right _ _)
    refine ⟨g, ⟨by omega, by omega⟩, ⟨⟨by omega, by omega⟩, ?_⟩, ⟨⟨by omega, by omega⟩, ?_⟩, ⟨⟨by omega, by omega⟩, ?_⟩⟩
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    · exact Nat.gcd_dvd_right _ _
  have hbad : (bad.card : ℝ) ≤ 8 * (n:ℝ)^3 / 10000 + 101 * n := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := Finset.Ico 101 (101*n)) (t := fun d =>
      ((Finset.Ico (60*n) (60*n + n)).filter (d ∣ ·)) ×ˢ ((Finset.Ico (80*n) (80*n+n)).filter (d ∣ ·)) ×ˢ
      ((Finset.Ico (100*n) (100*n+n)).filter (d ∣ ·)))
    have h3 : (bad.card : ℝ) ≤ ∑ d ∈ Finset.Ico 101 (101*n), ((((Finset.Ico (60*n) (60*n + n)).filter (d ∣ ·)) ×ˢ ((Finset.Ico (80*n) (80*n+n)).filter (d ∣ ·)) ×ˢ
      ((Finset.Ico (100*n) (100*n+n)).filter (d ∣ ·))).card : ℝ) := by
      exact_mod_cast le_trans h1 h2
    refine le_trans h3 ?_
    calc ∑ d ∈ Finset.Ico 101 (101*n), ((((Finset.Ico (60*n) (60*n + n)).filter (d ∣ ·)) ×ˢ ((Finset.Ico (80*n) (80*n+n)).filter (d ∣ ·)) ×ˢ
      ((Finset.Ico (100*n) (100*n+n)).filter (d ∣ ·))).card : ℝ)
        ≤ ∑ d ∈ Finset.Ico 101 (101*n), (8 * (n:ℝ)^3 * (1 / (d:ℝ)^3) + 1) := by
          apply Finset.sum_le_sum; intro d hd
          rw [Finset.mem_Ico] at hd
          have hd0 : 0 < d := by omega
          simp only [Finset.card_product, Nat.cast_mul]
          have a1 := card_mult_box n (60*n) d hd0
          have a2 := card_mult_box n (80*n) d hd0
          have a3 := card_mult_box n (100*n) d hd0
          have := cube_bd n d hd0
          calc _ ≤ ((n / d + 1 : ℕ) : ℝ) * (((n / d + 1 : ℕ) : ℝ) * ((n / d + 1 : ℕ) : ℝ)) :=
                mul_le_mul a1 (mul_le_mul a2 a3 (by positivity) (by positivity)) (by positivity) (by positivity)
            _ = ((n / d + 1 : ℕ) : ℝ)^3 := by ring
            _ ≤ _ := by rw [mul_one_div]; exact this
      _ = 8 * (n:ℝ)^3 * ∑ d ∈ Finset.Ico 101 (101*n), (1 / (d:ℝ)^3) + (Finset.Ico 101 (101*n)).card := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]; simp
      _ ≤ 8 * (n:ℝ)^3 * (1/10000) + 101 * n := by
          gcongr
          · exact cube_series _
          · simp only [Nat.card_Ico]
            have : 101 * n - 101 ≤ 101 * n := Nat.sub_le _ _
            exact_mod_cast this
      _ = _ := by ring
  have : ((Wn n).card : ℝ) + bad.card = (n:ℝ)^3 := by exact_mod_cast hsplit
  linarith


def vol_le_of_slices {ι : Type*} [Fintype ι] [DecidableEq ι] (i0 : ι) (S T : Set (ι → ℝ))
    (hS : MeasurableSet S) (hT : MeasurableSet T) (c : ENNReal)
    (h : ∀ a : ι → ℝ, volume {y : ℝ | Function.update a i0 y ∈ S} ≤
      c * volume {y : ℝ | Function.update a i0 y ∈ T}) :
    volume S ≤ c * volume T := by
  have e1 : volume S = ∫⁻ x, S.indicator 1 x ∂(Measure.pi fun _ : ι => (volume : Measure ℝ)) := by
    rw [lintegral_indicator_one hS]; rfl
  have e2 : c * volume T = ∫⁻ x, (fun x => c * T.indicator 1 x) x ∂(Measure.pi fun _ : ι => (volume : Measure ℝ)) := by
    rw [lintegral_const_mul _ (measurable_one.indicator hT), lintegral_indicator_one hT]; rfl
  rw [e1, e2]
  refine lintegral_le_of_lmarginal_le {i0} (measurable_one.indicator hS)
    ((measurable_one.indicator hT).const_mul c) ?_
  intro a
  rw [lmarginal_singleton, lmarginal_singleton]
  have m : Measurable (fun y : ℝ => Function.update a i0 y) := measurable_update a
  have k1 : ∫⁻ y, S.indicator 1 (Function.update a i0 y) ∂(volume : Measure ℝ) =
      volume {y : ℝ | Function.update a i0 y ∈ S} := by
    have : (fun y => S.indicator (1 : (ι → ℝ) → ENNReal) (Function.update a i0 y)) =
        ((fun y => Function.update a i0 y) ⁻¹' S).indicator 1 := by
      ext y; by_cases hy : Function.update a i0 y ∈ S <;> simp [Set.indicator, hy]
    rw [this, lintegral_indicator_one (hS.preimage m)]; rfl
  have k2 : ∫⁻ y, c * T.indicator 1 (Function.update a i0 y) ∂(volume : Measure ℝ) =
      c * volume {y : ℝ | Function.update a i0 y ∈ T} := by
    have : (fun y => c * T.indicator (1 : (ι → ℝ) → ENNReal) (Function.update a i0 y)) =
        fun y => c * ((fun y => Function.update a i0 y) ⁻¹' T).indicator 1 y := by
      ext y; by_cases hy : Function.update a i0 y ∈ T <;> simp [Set.indicator, hy]
    rw [this, lintegral_const_mul _ (measurable_one.indicator (hT.preimage m)),
      lintegral_indicator_one (hT.preimage m)]; rfl
  simp only at k1 k2 ⊢
  rw [k1, k2]; exact h a



def i00 : Upper 3 := ⟨(0,0), by decide⟩
def i01 : Upper 3 := ⟨(0,1), by decide⟩
def i02 : Upper 3 := ⟨(0,2), by decide⟩
def i11 : Upper 3 := ⟨(1,1), by decide⟩
def i12 : Upper 3 := ⟨(1,2), by decide⟩
def i22 : Upper 3 := ⟨(2,2), by decide⟩

def qf_eq (a : Upper 3 → ℝ) (w : Fin 3 → ℤ) : qf a w =
    a i00 * (w 0:ℝ)^2 + a i11 * (w 1:ℝ)^2 + a i22 * (w 2:ℝ)^2 + 2 * a i01 * (w 0) * (w 1)
    + 2 * a i02 * (w 0) * (w 2) + 2 * a i12 * (w 1) * (w 2) := by
  simp only [qf, entry, Fin.sum_univ_three]
  have h1 : (⟨(min 0 1, max 0 1), le_trans (min_le_left _ _) (le_max_left _ _)⟩ : Upper 3) = i01 := rfl
  have h2 : (⟨(min 1 0, max 1 0), le_trans (min_le_left _ _) (le_max_left _ _)⟩ : Upper 3) = i01 := rfl
  have h3 : (⟨(min 0 2, max 0 2), le_trans (min_le_left _ _) (le_max_left _ _)⟩ : Upper 3) = i02 := rfl
  have h4 : (⟨(min 2 0, max 2 0), le_trans (min_le_left _ _) (le_max_left _ _)⟩ : Upper 3) = i02 := rfl
  have h5 : (⟨(min 1 2, max 1 2), le_trans (min_le_left _ _) (le_max_left _ _)⟩ : Upper 3) = i12 := rfl
  have h6 : (⟨(min 2 1, max 2 1), le_trans (min_le_left _ _) (le_max_left _ _)⟩ : Upper 3) = i12 := rfl
  have h7 : (⟨(min 0 0, max 0 0), le_trans (min_le_left _ _) (le_max_left _ _)⟩ : Upper 3) = i00 := rfl
  have h8 : (⟨(min 1 1, max 1 1), le_trans (min_le_left _ _) (le_max_left _ _)⟩ : Upper 3) = i11 := rfl
  have h9 : (⟨(min 2 2, max 2 2), le_trans (min_le_left _ _) (le_max_left _ _)⟩ : Upper 3) = i22 := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]; ring

noncomputable def lo (k : Upper 3) : ℝ := if k = i22 then -8/5 else if k = i00 ∨ k = i11 then 149/100 else -1/100
noncomputable def hi (k : Upper 3) : ℝ := if k = i22 then -7/5 else if k = i00 ∨ k = i11 then 151/100 else 1/100

def Bx : Set (Upper 3 → ℝ) := Set.pi Set.univ (fun k => Set.Icc (lo k) (hi k))

def Bx_meas : MeasurableSet Bx := MeasurableSet.univ_pi (fun _ => measurableSet_Icc)

def lo_lt_hi (k : Upper 3) : lo k < hi k := by
  unfold lo hi; split_ifs <;> norm_num

def vol_Bx_pos : 0 < volume Bx := by
  rw [Bx, volume_pi_pi]
  simp only [Real.volume_Icc]
  rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro k _
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lo_lt_hi k))).ne'

def vol_Bx_fin : volume Bx ≠ ⊤ := by
  rw [Bx, volume_pi_pi]
  simp only [Real.volume_Icc]
  exact ENNReal.prod_ne_top (fun _ _ => ENNReal.ofReal_ne_top)

def update_mem_Bx (a : Upper 3 → ℝ) (i : Upper 3) (y : ℝ) :
    Function.update a i y ∈ Bx ↔ y ∈ Set.Icc (lo i) (hi i) ∧ ∀ k, k ≠ i → a k ∈ Set.Icc (lo k) (hi k) := by
  simp only [Bx, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h
    refine ⟨by simpa using h i, fun k hk => by simpa [Function.update_of_ne hk] using h k⟩
  · rintro ⟨h1, h2⟩ k
    by_cases hk : k = i
    · subst hk; simpa using h1
    · simpa [Function.update_of_ne hk] using h2 k hk


def Sl (w : Fin 3 → ℤ) (η : ℝ) : Set (Upper 3 → ℝ) := {a | |qf a w| ≤ η}

def qf_meas (w : Fin 3 → ℤ) : Measurable (fun a : Upper 3 → ℝ => qf a w) := by
  unfold qf entry; fun_prop

def Sl_meas (w : Fin 3 → ℤ) (η : ℝ) : MeasurableSet (Sl w η) :=
  measurableSet_le ((qf_meas w).abs) measurable_const

def qf_update22 (a : Upper 3 → ℝ) (w : Fin 3 → ℤ) (y : ℝ) :
    qf (Function.update a i22 y) w = y * (w 2 : ℝ)^2 + (qf a w - a i22 * (w 2:ℝ)^2) := by
  rw [qf_eq, qf_eq]
  simp only [Function.update_self, Function.update_of_ne (show i00 ≠ i22 by decide),
    Function.update_of_ne (show i11 ≠ i22 by decide), Function.update_of_ne (show i01 ≠ i22 by decide),
    Function.update_of_ne (show i02 ≠ i22 by decide), Function.update_of_ne (show i12 ≠ i22 by decide)]
  ring

def Fam (n : ℕ) (w : Fin 3 → ℤ) : Prop :=
  60 * (n:ℤ) ≤ w 0 ∧ w 0 < 61 * n ∧ 80 * (n:ℤ) ≤ w 1 ∧ w 1 < 81 * n ∧ 100 * (n:ℤ) ≤ w 2 ∧ w 2 < 101 * n

def h_bounds_real (p00 p11 p01 p02 p12 x y z n : ℝ)
    (b00 : 149/100 ≤ p00 ∧ p00 ≤ 151/100) (b11 : 149/100 ≤ p11 ∧ p11 ≤ 151/100)
    (b01 : -1/100 ≤ p01 ∧ p01 ≤ 1/100) (b02 : -1/100 ≤ p02 ∧ p02 ≤ 1/100) (b12 : -1/100 ≤ p12 ∧ p12 ≤ 1/100)
    (hn : 0 ≤ n) (x1 : 60 * n ≤ x) (x2 : x ≤ 61 * n) (y1 : 80 * n ≤ y) (y2 : y ≤ 81 * n)
    (z1 : 100 * n ≤ z) (z2 : z ≤ 101 * n) :
    14500 * n^2 ≤ p00 * x^2 + p11 * y^2 + 2 * p01 * x * y + 2 * p02 * x * z + 2 * p12 * y * z ∧
    p00 * x^2 + p11 * y^2 + 2 * p01 * x * y + 2 * p02 * x * z + 2 * p12 * y * z ≤ 15920 * n^2 := by
  have px : 0 ≤ x := by linarith
  have py : 0 ≤ y := by linarith
  have pz : 0 ≤ z := by linarith
  have sx : 3600 * n^2 ≤ x^2 := by
    have := pow_le_pow_left₀ (by positivity) x1 2; linarith [show (60*n)^2 = 3600*n^2 by ring]
  have sx' : x^2 ≤ 3721 * n^2 := by
    have := pow_le_pow_left₀ px x2 2; linarith [show (61*n)^2 = 3721*n^2 by ring]
  have sy : 6400 * n^2 ≤ y^2 := by
    have := pow_le_pow_left₀ (by positivity) y1 2; linarith [show (80*n)^2 = 6400*n^2 by ring]
  have sy' : y^2 ≤ 6561 * n^2 := by
    have := pow_le_pow_left₀ py y2 2; linarith [show (81*n)^2 = 6561*n^2 by ring]
  have pxy : x * y ≤ 4941 * n^2 := by
    have := mul_le_mul x2 y2 py (by positivity); linarith [show 61*n*(81*n) = 4941*n^2 by ring]
  have pxz : x * z ≤ 6161 * n^2 := by
    have := mul_le_mul x2 z2 pz (by positivity); linarith [show 61*n*(101*n) = 6161*n^2 by ring]
  have pyz : y * z ≤ 8181 * n^2 := by
    have := mul_le_mul y2 z2 pz (by positivity); linarith [show 81*n*(101*n) = 8181*n^2 by ring]
  have pxy0 : 0 ≤ x * y := by positivity
  have pxz0 : 0 ≤ x * z := by positivity
  have pyz0 : 0 ≤ y * z := by positivity
  have t00 : 149/100 * x^2 ≤ p00 * x^2 ∧ p00 * x^2 ≤ 151/100 * x^2 :=
    ⟨mul_le_mul_of_nonneg_right b00.1 (sq_nonneg x), mul_le_mul_of_nonneg_right b00.2 (sq_nonneg x)⟩
  have t11 : 149/100 * y^2 ≤ p11 * y^2 ∧ p11 * y^2 ≤ 151/100 * y^2 :=
    ⟨mul_le_mul_of_nonneg_right b11.1 (sq_nonneg y), mul_le_mul_of_nonneg_right b11.2 (sq_nonneg y)⟩
  have t01 : -1/100 * (x*y) ≤ p01 * (x * y) ∧ p01 * (x*y) ≤ 1/100 * (x * y) :=
    ⟨mul_le_mul_of_nonneg_right b01.1 pxy0, mul_le_mul_of_nonneg_right b01.2 pxy0⟩
  have t02 : -1/100 * (x*z) ≤ p02 * (x * z) ∧ p02 * (x*z) ≤ 1/100 * (x * z) :=
    ⟨mul_le_mul_of_nonneg_right b02.1 pxz0, mul_le_mul_of_nonneg_right b02.2 pxz0⟩
  have t12 : -1/100 * (y*z) ≤ p12 * (y * z) ∧ p12 * (y*z) ≤ 1/100 * (y * z) :=
    ⟨mul_le_mul_of_nonneg_right b12.1 pyz0, mul_le_mul_of_nonneg_right b12.2 pyz0⟩
  have e : p00 * x^2 + p11 * y^2 + 2 * p01 * x * y + 2 * p02 * x * z + 2 * p12 * y * z =
    p00 * x^2 + p11 * y^2 + 2 * (p01 * (x * y)) + 2 * (p02 * (x * z)) + 2 * (p12 * (y * z)) := by ring
  rw [e]
  constructor <;> linarith [t00.1, t00.2, t11.1, t11.2, t01.1, t01.2, t02.1, t02.2, t12.1, t12.2]

def box_coords (a : Upper 3 → ℝ) (ha : ∀ k, k ≠ i22 → a k ∈ Set.Icc (lo k) (hi k)) :
    (149/100 ≤ a i00 ∧ a i00 ≤ 151/100) ∧ (149/100 ≤ a i11 ∧ a i11 ≤ 151/100) ∧
    (-1/100 ≤ a i01 ∧ a i01 ≤ 1/100) ∧ (-1/100 ≤ a i02 ∧ a i02 ≤ 1/100) ∧
    (-1/100 ≤ a i12 ∧ a i12 ≤ 1/100) := by
  have b00 := ha i00 (by decide); have b11 := ha i11 (by decide); have b01 := ha i01 (by decide)
  have b02 := ha i02 (by decide); have b12 := ha i12 (by decide)
  simp only [lo, hi, Set.mem_Icc] at b00 b11 b01 b02 b12
  rw [if_neg (by decide), if_pos (by decide)] at b00 b11
  rw [if_neg (by decide), if_neg (by decide)] at b01 b02 b12
  rw [if_neg (by decide), if_pos (by decide)] at b00 b11
  rw [if_neg (by decide), if_neg (by decide)] at b01 b02 b12
  exact ⟨b00, b11, b01, b02, b12⟩

def fam_real (n : ℕ) (w : Fin 3 → ℤ) (hw : Fam n w) :
    60 * (n:ℝ) ≤ w 0 ∧ (w 0:ℝ) ≤ 61 * n ∧ 80 * (n:ℝ) ≤ w 1 ∧ (w 1:ℝ) ≤ 81 * n ∧
    100 * (n:ℝ) ≤ w 2 ∧ (w 2:ℝ) ≤ 101 * n := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast h1
  · exact_mod_cast h2.le
  · exact_mod_cast h3
  · exact_mod_cast h4.le
  · exact_mod_cast h5
  · exact_mod_cast h6.le

def h_bounds (n : ℕ) (w : Fin 3 → ℤ) (hw : Fam n w) (a : Upper 3 → ℝ)
    (ha : ∀ k, k ≠ i22 → a k ∈ Set.Icc (lo k) (hi k)) :
    14500 * (n:ℝ)^2 ≤ qf a w - a i22 * (w 2:ℝ)^2 ∧ qf a w - a i22 * (w 2:ℝ)^2 ≤ 15920 * (n:ℝ)^2 := by
  obtain ⟨b00, b11, b01, b02, b12⟩ := box_coords a ha
  obtain ⟨x1, x2, y1, y2, z1, z2⟩ := fam_real n w hw
  have := h_bounds_real (a i00) (a i11) (a i01) (a i02) (a i12) (w 0) (w 1) (w 2) n b00 b11 b01 b02 b12
    (by positivity) x1 x2 y1 y2 z1 z2
  rw [qf_eq]
  constructor <;> linarith [this.1, this.2]

def lo22 : lo i22 = -8/5 := by simp [lo]
def hi22 : hi i22 = -7/5 := by simp [hi]

def slice_B_empty (a : Upper 3 → ℝ) (i : Upper 3) (ha : ¬ ∀ k, k ≠ i → a k ∈ Set.Icc (lo k) (hi k)) :
    {y : ℝ | Function.update a i y ∈ Bx} = ∅ := by
  ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h; exact ha ((update_mem_Bx a i y).mp h).2

def slice_B_full (a : Upper 3 → ℝ) (i : Upper 3) (ha : ∀ k, k ≠ i → a k ∈ Set.Icc (lo k) (hi k)) :
    {y : ℝ | Function.update a i y ∈ Bx} = Set.Icc (lo i) (hi i) := by
  ext y; simp only [Set.mem_ofPred_eq, update_mem_Bx]
  exact ⟨fun h => h.1, fun h => ⟨h, ha⟩⟩

def slab_lb (n : ℕ) (hn : 1 ≤ n) (w : Fin 3 → ℤ) (hw : Fam n w) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    volume Bx ≤ ENNReal.ofReal ((w 2:ℝ)^2/(10*η)) * volume (Bx ∩ Sl w η) := by
  apply vol_le_of_slices i22 Bx (Bx ∩ Sl w η) Bx_meas (Bx_meas.inter (Sl_meas _ _))
  intro a
  by_cases ha : ∀ k, k ≠ i22 → a k ∈ Set.Icc (lo k) (hi k)
  · rw [slice_B_full a i22 ha, Real.volume_Icc, lo22, hi22]
    obtain ⟨hb1, hb2⟩ := h_bounds n w hw a ha
    set h := qf a w - a i22 * (w 2:ℝ)^2
    obtain ⟨-, -, -, -, z1, z2⟩ := fam_real n w hw
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hz : 0 < (w 2:ℝ) := by nlinarith
    have hz2 : 0 < (w 2:ℝ)^2 := by positivity
    have hz2a : 10000 * (n:ℝ)^2 ≤ (w 2:ℝ)^2 := by
      have := pow_le_pow_left₀ (by positivity) z1 2; linarith [show (100*(n:ℝ))^2 = 10000*n^2 by ring]
    have hz2b : (w 2:ℝ)^2 ≤ 10201 * (n:ℝ)^2 := by
      have := pow_le_pow_left₀ hz.le z2 2; linarith [show (101*(n:ℝ))^2 = 10201*n^2 by ring]
    have hn2 : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith
    have sub : Set.Icc ((-h - η)/(w 2:ℝ)^2) ((-h + η)/(w 2:ℝ)^2) ⊆
        {y : ℝ | Function.update a i22 y ∈ Bx ∩ Sl w η} := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := hy
      rw [div_le_iff₀ hz2] at hy1
      rw [le_div_iff₀ hz2] at hy2
      refine ⟨(update_mem_Bx a i22 y).mpr ⟨⟨?_, ?_⟩, ha⟩, ?_⟩
      · rw [lo22]; nlinarith
      · rw [hi22]; nlinarith
      · show |qf (Function.update a i22 y) w| ≤ η
        rw [qf_update22, abs_le]; constructor <;> nlinarith
    refine le_trans ?_ (mul_le_mul_right (measure_mono sub) _)
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [show (-h + η) / (w 2:ℝ)^2 - (-h - η) / (w 2:ℝ)^2 = 2 * η / (w 2:ℝ)^2 by field_simp; ring]
    rw [show (w 2:ℝ)^2 / (10 * η) * (2 * η / (w 2:ℝ)^2) = 1/5 by field_simp; ring]
    norm_num
  · rw [slice_B_empty a i22 ha]; simp

def qf_update02 (a : Upper 3 → ℝ) (w : Fin 3 → ℤ) (y : ℝ) :
    qf (Function.update a i02 y) w = y * (2 * (w 0 : ℝ) * (w 2 : ℝ)) + (qf a w - a i02 * (2 * (w 0:ℝ) * (w 2:ℝ))) := by
  rw [qf_eq, qf_eq]
  simp only [Function.update_self, Function.update_of_ne (show i00 ≠ i02 by decide),
    Function.update_of_ne (show i11 ≠ i02 by decide), Function.update_of_ne (show i01 ≠ i02 by decide),
    Function.update_of_ne (show i22 ≠ i02 by decide), Function.update_of_ne (show i12 ≠ i02 by decide)]
  ring

def qf_update12 (a : Upper 3 → ℝ) (w : Fin 3 → ℤ) (y : ℝ) :
    qf (Function.update a i12 y) w = y * (2 * (w 1 : ℝ) * (w 2 : ℝ)) + (qf a w - a i12 * (2 * (w 1:ℝ) * (w 2:ℝ))) := by
  rw [qf_eq, qf_eq]
  simp only [Function.update_self, Function.update_of_ne (show i00 ≠ i12 by decide),
    Function.update_of_ne (show i11 ≠ i12 by decide), Function.update_of_ne (show i01 ≠ i12 by decide),
    Function.update_of_ne (show i22 ≠ i12 by decide), Function.update_of_ne (show i02 ≠ i12 by decide)]
  ring

def vol_affine (D R ε : ℝ) (hD : D ≠ 0) (hε : 0 ≤ ε) :
    volume {y : ℝ | |y * D + R| ≤ ε} = ENNReal.ofReal (2 * ε / |D|) := by
  have : {y : ℝ | |y * D + R| ≤ ε} = (fun y => D * y) ⁻¹' Set.Icc (-ε - R) (ε - R) := by
    ext y; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2, mul_comm y D]
  rw [this, Real.volume_preimage_mul_left hD, Real.volume_Icc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1; rw [abs_inv]; field_simp; ring

def slab_ub_generic (i : Upper 3) (T : Set (Upper 3 → ℝ)) (hT : MeasurableSet T) (D ε : ℝ)
    (hD : D ≠ 0) (hε : 0 ≤ ε) (R : (Upper 3 → ℝ) → ℝ)
    (hTdesc : ∀ a y, Function.update a i y ∈ T ↔ |y * D + R a| ≤ ε) :
    volume (Bx ∩ T) ≤ ENNReal.ofReal (2 * ε / (|D| * (hi i - lo i))) * volume Bx := by
  apply vol_le_of_slices i (Bx ∩ T) Bx (Bx_meas.inter hT) Bx_meas
  intro a
  by_cases ha : ∀ k, k ≠ i → a k ∈ Set.Icc (lo k) (hi k)
  · have hl := lo_lt_hi i
    rw [slice_B_full a i ha, Real.volume_Icc, ← ENNReal.ofReal_mul
      (div_nonneg (by linarith) (mul_nonneg (abs_nonneg _) (by linarith)))]
    calc volume {y : ℝ | Function.update a i y ∈ Bx ∩ T} ≤ volume {y : ℝ | |y * D + R a| ≤ ε} :=
          measure_mono (fun y hy => (hTdesc a y).mp hy.2)
      _ = ENNReal.ofReal (2 * ε / |D|) := vol_affine D (R a) ε hD hε
      _ = _ := by
          congr 1; have : hi i - lo i ≠ 0 := by linarith
          field_simp
  · have : {y : ℝ | Function.update a i y ∈ Bx ∩ T} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact ha ((update_mem_Bx a i y).mp h.1).2
    rw [this]; simp

def Tp (w w' : Fin 3 → ℤ) (ε : ℝ) : Set (Upper 3 → ℝ) :=
  {a | |qf a w / (w 2 : ℝ)^2 - qf a w' / (w' 2 : ℝ)^2| ≤ ε}

def Tp_meas (w w' : Fin 3 → ℤ) (ε : ℝ) : MeasurableSet (Tp w w' ε) :=
  measurableSet_le ((((qf_meas w).div_const _).sub ((qf_meas w').div_const _)).abs) measurable_const

def Tp_s (w w' : Fin 3 → ℤ) (ε : ℝ) (hz : (w 2 : ℝ) ≠ 0) (hz' : (w' 2 : ℝ) ≠ 0)
    (hA : (w 0 : ℝ) * w' 2 - w' 0 * w 2 ≠ 0) (hε : 0 ≤ ε) :
    volume (Bx ∩ Tp w w' ε) ≤ ENNReal.ofReal (50 * ε * |(w 2 : ℝ) * w' 2| / |(w 0 : ℝ) * w' 2 - w' 0 * w 2|) * volume Bx := by
  set D : ℝ := 2 * (w 0 : ℝ) / w 2 - 2 * (w' 0 : ℝ) / w' 2
  have hD : D ≠ 0 := by
    have : D = 2 * ((w 0 : ℝ) * w' 2 - w' 0 * w 2) / ((w 2:ℝ) * w' 2) := by simp only [D]; field_simp
    rw [this]; exact div_ne_zero (mul_ne_zero two_ne_zero hA) (mul_ne_zero hz hz')
  have := slab_ub_generic i02 (Tp w w' ε) (Tp_meas w w' ε) D ε hD hε
    (fun a => (qf a w - a i02 * (2 * (w 0:ℝ) * (w 2:ℝ))) / (w 2:ℝ)^2 -
      (qf a w' - a i02 * (2 * (w' 0:ℝ) * (w' 2:ℝ))) / (w' 2:ℝ)^2) (by
      intro a y
      simp only [Tp, Set.mem_ofPred_eq, qf_update02]
      have : (y * (2 * (w 0 : ℝ) * (w 2 : ℝ)) + (qf a w - a i02 * (2 * (w 0:ℝ) * (w 2:ℝ)))) / (w 2:ℝ)^2 -
          (y * (2 * (w' 0 : ℝ) * (w' 2 : ℝ)) + (qf a w' - a i02 * (2 * (w' 0:ℝ) * (w' 2:ℝ)))) / (w' 2:ℝ)^2
          = y * D + ((qf a w - a i02 * (2 * (w 0:ℝ) * (w 2:ℝ))) / (w 2:ℝ)^2 -
      (qf a w' - a i02 * (2 * (w' 0:ℝ) * (w' 2:ℝ))) / (w' 2:ℝ)^2) := by
        simp only [D]; field_simp; ring
      rw [this])
  refine le_trans this (le_of_eq ?_)
  congr 2
  have h02 : hi i02 - lo i02 = 1/50 := by
    rw [hi, lo, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; norm_num
  rw [h02]
  have : D = 2 * ((w 0 : ℝ) * w' 2 - w' 0 * w 2) / ((w 2:ℝ) * w' 2) := by simp only [D]; field_simp
  rw [this, abs_div, abs_mul]
  have h1 : |(w 2:ℝ) * w' 2| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero hz hz')
  have h2 : |(w 0 : ℝ) * w' 2 - w' 0 * w 2| ≠ 0 := abs_ne_zero.mpr hA
  field_simp
  ring

def Tp_t (w w' : Fin 3 → ℤ) (ε : ℝ) (hz : (w 2 : ℝ) ≠ 0) (hz' : (w' 2 : ℝ) ≠ 0)
    (hA : (w 1 : ℝ) * w' 2 - w' 1 * w 2 ≠ 0) (hε : 0 ≤ ε) :
    volume (Bx ∩ Tp w w' ε) ≤ ENNReal.ofReal (50 * ε * |(w 2 : ℝ) * w' 2| / |(w 1 : ℝ) * w' 2 - w' 1 * w 2|) * volume Bx := by
  set D : ℝ := 2 * (w 1 : ℝ) / w 2 - 2 * (w' 1 : ℝ) / w' 2
  have hD : D ≠ 0 := by
    have : D = 2 * ((w 1 : ℝ) * w' 2 - w' 1 * w 2) / ((w 2:ℝ) * w' 2) := by simp only [D]; field_simp
    rw [this]; exact div_ne_zero (mul_ne_zero two_ne_zero hA) (mul_ne_zero hz hz')
  have := slab_ub_generic i12 (Tp w w' ε) (Tp_meas w w' ε) D ε hD hε
    (fun a => (qf a w - a i12 * (2 * (w 1:ℝ) * (w 2:ℝ))) / (w 2:ℝ)^2 -
      (qf a w' - a i12 * (2 * (w' 1:ℝ) * (w' 2:ℝ))) / (w' 2:ℝ)^2) (by
      intro a y
      simp only [Tp, Set.mem_ofPred_eq, qf_update12]
      have : (y * (2 * (w 1 : ℝ) * (w 2 : ℝ)) + (qf a w - a i12 * (2 * (w 1:ℝ) * (w 2:ℝ)))) / (w 2:ℝ)^2 -
          (y * (2 * (w' 1 : ℝ) * (w' 2 : ℝ)) + (qf a w' - a i12 * (2 * (w' 1:ℝ) * (w' 2:ℝ)))) / (w' 2:ℝ)^2
          = y * D + ((qf a w - a i12 * (2 * (w 1:ℝ) * (w 2:ℝ))) / (w 2:ℝ)^2 -
      (qf a w' - a i12 * (2 * (w' 1:ℝ) * (w' 2:ℝ))) / (w' 2:ℝ)^2) := by
        simp only [D]; field_simp; ring
      rw [this])
  refine le_trans this (le_of_eq ?_)
  congr 2
  have h02 : hi i12 - lo i12 = 1/50 := by
    rw [hi, lo, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; norm_num
  rw [h02]
  have : D = 2 * ((w 1 : ℝ) * w' 2 - w' 1 * w 2) / ((w 2:ℝ) * w' 2) := by simp only [D]; field_simp
  rw [this, abs_div, abs_mul]
  have h1 : |(w 2:ℝ) * w' 2| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero hz hz')
  have h2 : |(w 1 : ℝ) * w' 2 - w' 1 * w 2| ≠ 0 := abs_ne_zero.mpr hA
  field_simp
  ring

def Tp_upd22 (w w' : Fin 3 → ℤ) (ε : ℝ) (hz : (w 2 : ℝ) ≠ 0) (hz' : (w' 2 : ℝ) ≠ 0) (a : Upper 3 → ℝ) (y : ℝ) :
    Function.update a i22 y ∈ Tp w w' ε ↔ a ∈ Tp w w' ε := by
  simp only [Tp, Set.mem_ofPred_eq, qf_update22]
  have : (y * (w 2:ℝ)^2 + (qf a w - a i22 * (w 2:ℝ)^2)) / (w 2:ℝ)^2 -
      (y * (w' 2:ℝ)^2 + (qf a w' - a i22 * (w' 2:ℝ)^2)) / (w' 2:ℝ)^2 = qf a w / (w 2:ℝ)^2 - qf a w' / (w' 2:ℝ)^2 := by
    field_simp; ring
  rw [this]

def pair1 (n : ℕ) (hn : 1 ≤ n) (w w' : Fin 3 → ℤ) (hw : Fam n w) (hw' : Fam n w') (η : ℝ) (hη0 : 0 < η) :
    volume (Bx ∩ Sl w η ∩ Sl w' η) ≤ ENNReal.ofReal (10 * η / (w 2:ℝ)^2) *
      volume (Bx ∩ Tp w w' (η / (w 2:ℝ)^2 + η / (w' 2:ℝ)^2)) := by
  obtain ⟨-, -, -, -, z1, -⟩ := fam_real n w hw
  obtain ⟨-, -, -, -, z1', -⟩ := fam_real n w' hw'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hz : (w 2:ℝ) ≠ 0 := by intro h; rw [h] at z1; linarith
  have hz' : (w' 2:ℝ) ≠ 0 := by intro h; rw [h] at z1'; linarith
  have hz2 : 0 < (w 2:ℝ)^2 := by positivity
  have hz2' : 0 < (w' 2:ℝ)^2 := by positivity
  set ε := η / (w 2:ℝ)^2 + η / (w' 2:ℝ)^2
  apply vol_le_of_slices i22 _ _ ((Bx_meas.inter (Sl_meas _ _)).inter (Sl_meas _ _)) (Bx_meas.inter (Tp_meas _ _ _))
  intro a
  by_cases hT : (∀ k, k ≠ i22 → a k ∈ Set.Icc (lo k) (hi k)) ∧ a ∈ Tp w w' ε
  · have e : {y : ℝ | Function.update a i22 y ∈ Bx ∩ Tp w w' ε} = Set.Icc (lo i22) (hi i22) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, update_mem_Bx, Tp_upd22 w w' ε hz hz']
      exact ⟨fun h => h.1.1, fun h => ⟨⟨h, hT.1⟩, hT.2⟩⟩
    rw [e, Real.volume_Icc, lo22, hi22, ← ENNReal.ofReal_mul (by positivity)]
    calc volume {y : ℝ | Function.update a i22 y ∈ Bx ∩ Sl w η ∩ Sl w' η}
        ≤ volume {y : ℝ | |y * (w 2:ℝ)^2 + (qf a w - a i22 * (w 2:ℝ)^2)| ≤ η} := by
          apply measure_mono; intro y hy
          have := hy.1.2; simp only [Sl, Set.mem_ofPred_eq, qf_update22] at this; exact this
      _ = ENNReal.ofReal (2 * η / |(w 2:ℝ)^2|) := vol_affine _ _ _ hz2.ne' hη0.le
      _ = _ := by congr 1; rw [abs_of_pos hz2]; field_simp; ring
  · have : {y : ℝ | Function.update a i22 y ∈ Bx ∩ Sl w η ∩ Sl w' η} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hB, h1⟩, h2⟩
      apply hT
      refine ⟨((update_mem_Bx a i22 y).mp hB).2, ?_⟩
      rw [← Tp_upd22 w w' ε hz hz' a y]
      simp only [Sl, Set.mem_ofPred_eq] at h1 h2
      simp only [Tp, Set.mem_ofPred_eq]
      have a1 : |qf (Function.update a i22 y) w / (w 2:ℝ)^2| ≤ η / (w 2:ℝ)^2 := by
        rw [abs_div, abs_of_pos hz2]; exact div_le_div_of_nonneg_right h1 hz2.le
      have a2 : |qf (Function.update a i22 y) w' / (w' 2:ℝ)^2| ≤ η / (w' 2:ℝ)^2 := by
        rw [abs_div, abs_of_pos hz2']; exact div_le_div_of_nonneg_right h2 hz2'.le
      exact le_trans (abs_sub _ _) (add_le_add a1 a2)
    rw [this]; simp


def entry_vals (a : Upper 3 → ℝ) :
    entry a 0 0 = a i00 ∧ entry a 0 1 = a i01 ∧ entry a 0 2 = a i02 ∧
    entry a 1 0 = a i01 ∧ entry a 1 1 = a i11 ∧ entry a 1 2 = a i12 ∧
    entry a 2 0 = a i02 ∧ entry a 2 1 = a i12 ∧ entry a 2 2 = a i22 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

def eig_aux (e d vi s : ℝ) (hv : 0 < |vi|) (hd : 7/5 ≤ |d|) (hs : |s| ≤ 1/50 * |vi|)
    (h : e * vi = d * vi + s) : 1 < |e| := by
  have : |e - d| * |vi| ≤ 1/50 * |vi| := by
    rw [← abs_mul, show (e - d) * vi = s by linarith]; exact hs
  have h2 : |e - d| ≤ 1/50 := le_of_mul_le_mul_right this hv
  have h3 : |d| ≤ |e| + |e - d| := by
    calc |d| = |e - (e - d)| := by ring_nf
      _ ≤ |e| + |e - d| := abs_sub _ _
  linarith

def off_bd (c u vi : ℝ) (hc : |c| ≤ 1/100) (hu : |u| ≤ |vi|) : |c * u| ≤ 1/100 * |vi| := by
  rw [abs_mul]; exact mul_le_mul hc hu (abs_nonneg _) (by norm_num)

def inRegion_of_Bx (a : Upper 3 → ℝ) (ha : a ∈ Bx) : InRegion a := by
  have hb : ∀ k, lo k ≤ a k ∧ a k ≤ hi k := fun k => ha k (Set.mem_univ k)
  have b00 := hb i00; have b11 := hb i11; have b22 := hb i22
  have b01 := hb i01; have b02 := hb i02; have b12 := hb i12
  simp only [lo, hi] at b00 b11 b22 b01 b02 b12
  rw [if_neg (by decide), if_pos (by decide)] at b00 b11
  rw [if_neg (by decide), if_neg (by decide)] at b01 b02 b12
  rw [if_neg (by decide), if_pos (by decide)] at b00 b11
  rw [if_neg (by decide), if_neg (by decide)] at b01 b02 b12
  rw [if_pos trivial, if_pos trivial] at b22
  have c01 : |a i01| ≤ 1/100 := abs_le.mpr ⟨by linarith, by linarith⟩
  have c02 : |a i02| ≤ 1/100 := abs_le.mpr ⟨by linarith, by linarith⟩
  have c12 : |a i12| ≤ 1/100 := abs_le.mpr ⟨by linarith, by linarith⟩
  have d00 : 7/5 ≤ |a i00| := by rw [abs_of_pos (by linarith)]; linarith
  have d11 : 7/5 ≤ |a i11| := by rw [abs_of_pos (by linarith)]; linarith
  have d22 : 7/5 ≤ |a i22| := by rw [abs_of_neg (by linarith)]; linarith
  constructor
  · intro ij
    obtain ⟨⟨i, j⟩, hij⟩ := ij
    have : ∀ k, |a k| ≤ 2 := by
      intro k; have := hb k; simp only [lo, hi] at this
      split_ifs at this <;> rw [abs_le] <;> constructor <;> linarith [this.1, this.2]
    exact this _
  · intro e v hv hev
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
    have hvi : 0 < |v i| := by
      by_contra h
      apply hv; funext k
      have := hi k (Finset.mem_univ k)
      have : |v k| = 0 := le_antisymm (by linarith [abs_nonneg (v i)]) (abs_nonneg _)
      simpa using this
    have h0 := hi 0 (Finset.mem_univ _); have h1 := hi 1 (Finset.mem_univ _); have h2 := hi 2 (Finset.mem_univ _)
    have r := hev i
    obtain ⟨q00, q01, q02, q10, q11, q12, q20, q21, q22⟩ := entry_vals a
    simp only [Fin.sum_univ_three] at r
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue] at r hvi h0 h1 h2
      rw [q00, q01, q02] at r
      have he : e * v 0 = a i00 * v 0 + (a i01 * v 1 + a i02 * v 2) := by rw [← r]; ring
      exact eig_aux e (a i00) (v 0) _ hvi d00
        (le_trans (abs_add_le _ _) (by linarith [off_bd _ _ _ c01 h1, off_bd _ _ _ c02 h2])) he
    · simp only [Fin.mk_one, Fin.isValue] at r hvi h0 h1 h2
      rw [q10, q11, q12] at r
      have he : e * v 1 = a i11 * v 1 + (a i01 * v 0 + a i12 * v 2) := by rw [← r]; ring
      exact eig_aux e (a i11) (v 1) _ hvi d11
        (le_trans (abs_add_le _ _) (by linarith [off_bd _ _ _ c01 h0, off_bd _ _ _ c12 h2])) he
    · simp only [Fin.reduceFinMk, Fin.isValue] at r hvi h0 h1 h2
      rw [q20, q21, q22] at r
      have he : e * v 2 = a i22 * v 2 + (a i02 * v 0 + a i12 * v 1) := by rw [← r]; ring
      exact eig_aux e (a i22) (v 2) _ hvi d22
        (le_trans (abs_add_le _ _) (by linarith [off_bd _ _ _ c02 h0, off_bd _ _ _ c12 h1])) he


-- NEW
def prog_sum_nat (D c : ℤ) (a n : ℕ) (hD : 1 ≤ D) :
    ∑ x ∈ Finset.Ico a (a + n), phi (D * (x:ℤ) - c) ≤ 2 + 4 * Real.sqrt n / Real.sqrt D := by
  have himg : (Finset.Ico a (a+n)).image (Nat.cast : ℕ → ℤ) = Finset.Ico (a:ℤ) ((a:ℤ) + n) := by
    ext y; simp only [Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; omega
    · intro h; exact ⟨y.toNat, ⟨by omega, by omega⟩, by omega⟩
  have := prog_sum D c a n hD
  rw [← himg, Finset.sum_image (fun x _ y _ h => by exact_mod_cast h)] at this
  exact this

def prog_sum_n (n : ℕ) (hn : 1 ≤ n) (z' a : ℕ) (hz : 100 * n ≤ z') (c : ℤ) :
    ∑ x ∈ Finset.Ico a (a + n), phi ((z':ℤ) * (x:ℤ) - c) ≤ 12/5 := by
  have hz1 : (1:ℤ) ≤ z' := by omega
  refine le_trans (prog_sum_nat z' c a n hz1) ?_
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hzR : (100:ℝ) * n ≤ z' := by exact_mod_cast hz
  have : Real.sqrt n / Real.sqrt (((z':ℤ):ℝ)) ≤ 1/10 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr (by push_cast; linarith))]
    have h100 : Real.sqrt (100 * n) = 10 * Real.sqrt n := by
      rw [Real.sqrt_mul (by norm_num), show (100:ℝ) = 10^2 by norm_num, Real.sqrt_sq (by norm_num)]
    have : Real.sqrt (100 * n) ≤ Real.sqrt (((z':ℤ):ℝ)) := Real.sqrt_le_sqrt (by push_cast; linarith)
    linarith
  have h4 : 4 * Real.sqrt n / Real.sqrt (((z':ℤ):ℝ)) ≤ 4/10 := by
    rw [mul_div_assoc]; linarith
  linarith

def inner_phi (n : ℕ) (hn : 1 ≤ n) (x' y' z' : ℕ) (hz : 100 * n ≤ z') :
    ∑ p ∈ boxN n, phi ((z':ℤ) * p.1 - (p.2.2:ℤ) * x') * phi ((z':ℤ) * p.2.1 - (p.2.2:ℤ) * y') ≤ (12/5)^2 * n := by
  unfold boxN
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]
  have e : ∀ x : ℕ, ∑ y ∈ Finset.Ico (80*n) (81*n), ∑ z ∈ Finset.Ico (100*n) (101*n),
      phi ((z':ℤ) * x - (z:ℤ) * x') * phi ((z':ℤ) * y - (z:ℤ) * y') =
      ∑ z ∈ Finset.Ico (100*n) (101*n), phi ((z':ℤ) * x - (z:ℤ) * x') *
        ∑ y ∈ Finset.Ico (80*n) (81*n), phi ((z':ℤ) * y - (z:ℤ) * y') := by
    intro x; rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  simp_rw [e]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  have hX : ∀ z : ℕ, ∑ x ∈ Finset.Ico (60*n) (61*n), phi ((z':ℤ) * x - (z:ℤ) * x') ≤ 12/5 := by
    intro z; have := prog_sum_n n hn z' (60*n) hz ((z:ℤ) * x'); rwa [show 60*n+n = 61*n by ring] at this
  have hY : ∀ z : ℕ, ∑ y ∈ Finset.Ico (80*n) (81*n), phi ((z':ℤ) * y - (z:ℤ) * y') ≤ 12/5 := by
    intro z; have := prog_sum_n n hn z' (80*n) hz ((z:ℤ) * y'); rwa [show 80*n+n = 81*n by ring] at this
  calc ∑ z ∈ Finset.Ico (100*n) (101*n), (∑ x ∈ Finset.Ico (60*n) (61*n), phi ((z':ℤ) * x - (z:ℤ) * x')) *
        ∑ y ∈ Finset.Ico (80*n) (81*n), phi ((z':ℤ) * y - (z:ℤ) * y')
      ≤ ∑ z ∈ Finset.Ico (100*n) (101*n), (12/5 : ℝ) * (12/5) := by
        apply Finset.sum_le_sum; intro z _
        exact mul_le_mul (hX z) (hY z) (Finset.sum_nonneg (fun _ _ => phi_nonneg _)) (by norm_num)
    _ = (12/5)^2 * n := by
        simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        rw [show 101 * n - 100 * n = n by omega]; ring


def wp (p : ℕ × ℕ × ℕ) : Fin 3 → ℤ := ![(p.1:ℤ), (p.2.1:ℤ), (p.2.2:ℤ)]

def fam_wp (n : ℕ) (p : ℕ × ℕ × ℕ) (hp : p ∈ boxN n) : Fam n (wp p) := by
  obtain ⟨x, y, z⟩ := p
  simp only [boxN, Finset.mem_product, Finset.mem_Ico] at hp
  simp only [Fam, wp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  omega

def phi_zero : phi 0 = 1 := by simp [phi]

def phi_of_ne (A : ℤ) (h : A ≠ 0) : phi A = 1 / Real.sqrt |(A:ℝ)| := by
  unfold phi
  have : (1:ℝ) ≤ |(A:ℝ)| := by
    have : (1:ℤ) ≤ |A| := Int.one_le_abs h
    exact_mod_cast this
  rw [max_eq_right this]

def Tp_bound (n : ℕ) (hn : 1 ≤ n) (p p' : ℕ × ℕ × ℕ) (hp : p ∈ Wn n) (hp' : p' ∈ Wn n) (hne : p ≠ p')
    (η : ℝ) (hη : 0 < η) :
    (volume (Bx ∩ Tp (wp p) (wp p') (η / (wp p 2:ℝ)^2 + η / (wp p' 2:ℝ)^2))).toReal ≤
      103 * η * (phi ((p'.2.2:ℤ) * p.1 - (p.2.2:ℤ) * p'.1) * phi ((p'.2.2:ℤ) * p.2.1 - (p.2.2:ℤ) * p'.2.1)) *
        (volume Bx).toReal := by
  have hpb : p ∈ boxN n := (Finset.mem_filter.mp hp).1
  have hpb' : p' ∈ boxN n := (Finset.mem_filter.mp hp').1
  have hg : Nat.gcd (Nat.gcd p.1 p.2.1) p.2.2 ≤ 100 := (Finset.mem_filter.mp hp).2
  obtain ⟨x, y, z⟩ := p
  obtain ⟨x', y', z'⟩ := p'
  simp only [boxN, Finset.mem_product, Finset.mem_Ico] at hpb hpb'
  simp only at hg ⊢
  have w0 : wp (x, y, z) 0 = x := rfl
  have w1 : wp (x, y, z) 1 = y := rfl
  have w2 : wp (x, y, z) 2 = z := rfl
  have w0' : wp (x', y', z') 0 = x' := rfl
  have w1' : wp (x', y', z') 1 = y' := rfl
  have w2' : wp (x', y', z') 2 = z' := rfl
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have zr1 : (100:ℝ) * n ≤ z := by exact_mod_cast hpb.2.2.1
  have zr2 : (z:ℝ) ≤ 101 * n := by exact_mod_cast hpb.2.2.2.le
  have zr1' : (100:ℝ) * n ≤ z' := by exact_mod_cast hpb'.2.2.1
  have zr2' : (z':ℝ) ≤ 101 * n := by exact_mod_cast hpb'.2.2.2.le
  have hz : ((wp (x,y,z) 2 : ℤ) : ℝ) ≠ 0 := by rw [w2]; push_cast; intro h; rw [h] at zr1; nlinarith
  have hz' : ((wp (x',y',z') 2 : ℤ) : ℝ) ≠ 0 := by rw [w2']; push_cast; intro h; rw [h] at zr1'; nlinarith
  set ε := η / ((wp (x,y,z) 2 : ℤ):ℝ)^2 + η / ((wp (x',y',z') 2 : ℤ):ℝ)^2
  have hε : 0 ≤ ε := by positivity
  set K := 50 * ε * |((wp (x,y,z) 2 : ℤ):ℝ) * ((wp (x',y',z') 2 : ℤ):ℝ)|
  have hK : K ≤ 103 * η := by
    simp only [K, ε, w2, w2']; push_cast
    have hzpos : (0:ℝ) < z := by nlinarith
    have hzpos' : (0:ℝ) < z' := by nlinarith
    rw [abs_of_pos (by positivity)]
    have e : 50 * (η / (z:ℝ)^2 + η / (z':ℝ)^2) * ((z:ℝ) * z') = 50 * η * ((z':ℝ) / z + (z:ℝ) / z') := by
      field_simp
    rw [e]
    have r1 : (z':ℝ) / z ≤ 101/100 := by rw [div_le_iff₀ hzpos]; nlinarith
    have r2 : (z:ℝ) / z' ≤ 101/100 := by rw [div_le_iff₀ hzpos']; nlinarith
    nlinarith
  have hK0 : 0 ≤ K := by positivity
  set A : ℤ := (z':ℤ) * x - (z:ℤ) * x'
  set B : ℤ := (z':ℤ) * y - (z:ℤ) * y'
  have hAeq : ((wp (x,y,z) 0 : ℤ):ℝ) * ((wp (x',y',z') 2 : ℤ):ℝ) - ((wp (x',y',z') 0 : ℤ):ℝ) * ((wp (x,y,z) 2 : ℤ):ℝ) = (A:ℝ) := by
    rw [w0, w2, w0', w2']; simp only [A]; push_cast; ring
  have hBeq : ((wp (x,y,z) 1 : ℤ):ℝ) * ((wp (x',y',z') 2 : ℤ):ℝ) - ((wp (x',y',z') 1 : ℤ):ℝ) * ((wp (x,y,z) 2 : ℤ):ℝ) = (B:ℝ) := by
    rw [w1, w2, w1', w2']; simp only [B]; push_cast; ring
  have hV0 : 0 ≤ (volume Bx).toReal := ENNReal.toReal_nonneg
  -- the two available bounds
  have bs : A ≠ 0 → (volume (Bx ∩ Tp (wp (x,y,z)) (wp (x',y',z')) ε)).toReal ≤ K / |(A:ℝ)| * (volume Bx).toReal := by
    intro hA
    have hA' : ((wp (x,y,z) 0 : ℤ):ℝ) * ((wp (x',y',z') 2 : ℤ):ℝ) - ((wp (x',y',z') 0 : ℤ):ℝ) * ((wp (x,y,z) 2 : ℤ):ℝ) ≠ 0 := by
      rw [hAeq]; exact_mod_cast hA
    have := Tp_s (wp (x,y,z)) (wp (x',y',z')) ε hz hz' hA' hε
    rw [hAeq] at this
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top vol_Bx_fin) this
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have bt : B ≠ 0 → (volume (Bx ∩ Tp (wp (x,y,z)) (wp (x',y',z')) ε)).toReal ≤ K / |(B:ℝ)| * (volume Bx).toReal := by
    intro hB
    have hB' : ((wp (x,y,z) 1 : ℤ):ℝ) * ((wp (x',y',z') 2 : ℤ):ℝ) - ((wp (x',y',z') 1 : ℤ):ℝ) * ((wp (x,y,z) 2 : ℤ):ℝ) ≠ 0 := by
      rw [hBeq]; exact_mod_cast hB
    have := Tp_t (wp (x,y,z)) (wp (x',y',z')) ε hz hz' hB' hε
    rw [hBeq] at this
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top vol_Bx_fin) this
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  have notboth : ¬ (A = 0 ∧ B = 0) := by
    rintro ⟨hA, hB⟩
    have hx : x * z' = x' * z := by
      have : (z':ℤ) * x = (z:ℤ) * x' := by simp only [A] at hA; linarith
      have : ((x * z' : ℕ) : ℤ) = ((x' * z : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have hy : y * z' = y' * z := by
      have : (z':ℤ) * y = (z:ℤ) * y' := by simp only [B] at hB; linarith
      have : ((y * z' : ℕ) : ℤ) = ((y' * z : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have hzz := nonpar n x y z x' y' z' hpb.2.2.1 hpb.2.2.2 hpb'.2.2.1 hpb'.2.2.2 hg hx hy
    subst hzz
    have hzpos : 0 < z := by omega
    have : x = x' := Nat.eq_of_mul_eq_mul_right hzpos hx
    have : y = y' := Nat.eq_of_mul_eq_mul_right hzpos hy
    subst_vars; exact hne rfl
  have sq1 : ∀ t : ℝ, 1 ≤ t → 1 / t ≤ 1 / Real.sqrt t := by
    intro t ht
    apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith))
    calc Real.sqrt t ≤ Real.sqrt (t * t) := Real.sqrt_le_sqrt (by nlinarith)
      _ = t := Real.sqrt_mul_self (by linarith)
  have abs1 : ∀ C : ℤ, C ≠ 0 → (1:ℝ) ≤ |(C:ℝ)| := fun C hC => by
    have : (1:ℤ) ≤ |C| := Int.one_le_abs hC
    exact_mod_cast this
  by_cases hA : A = 0
  · have hB : B ≠ 0 := fun hB => notboth ⟨hA, hB⟩
    rw [hA, phi_zero, one_mul, phi_of_ne B hB]
    refine le_trans (bt hB) ?_
    have := sq1 _ (abs1 B hB)
    gcongr
    calc K / |(B:ℝ)| = K * (1 / |(B:ℝ)|) := by ring
      _ ≤ (103 * η) * (1 / Real.sqrt |(B:ℝ)|) := mul_le_mul hK this (by positivity) (by positivity)
  · by_cases hB : B = 0
    · rw [hB, phi_zero, mul_one, phi_of_ne A hA]
      refine le_trans (bs hA) ?_
      have := sq1 _ (abs1 A hA)
      gcongr
      calc K / |(A:ℝ)| = K * (1 / |(A:ℝ)|) := by ring
        _ ≤ (103 * η) * (1 / Real.sqrt |(A:ℝ)|) := mul_le_mul hK this (by positivity) (by positivity)
    · rw [phi_of_ne A hA, phi_of_ne B hB]
      have hA1 := abs1 A hA
      have hB1 := abs1 B hB
      have key : ∀ (U W : ℝ), 1 ≤ U → 1 ≤ W → W ≤ U → 1 / U ≤ 1 / Real.sqrt U * (1 / Real.sqrt W) := by
        intro U W hU hW hWU
        rw [one_div_mul_one_div, ← Real.sqrt_mul (by linarith)]
        apply one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by nlinarith))
        calc Real.sqrt (U * W) ≤ Real.sqrt (U * U) := Real.sqrt_le_sqrt (by nlinarith)
          _ = U := Real.sqrt_mul_self (by linarith)
      rcases le_total |(B:ℝ)| |(A:ℝ)| with hle | hle
      · refine le_trans (bs hA) ?_
        gcongr
        calc K / |(A:ℝ)| = K * (1 / |(A:ℝ)|) := by ring
          _ ≤ (103 * η) * (1 / Real.sqrt |(A:ℝ)| * (1 / Real.sqrt |(B:ℝ)|)) :=
            mul_le_mul hK (key _ _ hA1 hB1 hle) (by positivity) (by positivity)
      · refine le_trans (bt hB) ?_
        gcongr
        calc K / |(B:ℝ)| = K * (1 / |(B:ℝ)|) := by ring
          _ ≤ (103 * η) * (1 / Real.sqrt |(A:ℝ)| * (1 / Real.sqrt |(B:ℝ)|)) := by
            rw [mul_comm (1 / Real.sqrt |(A:ℝ)|)]
            exact mul_le_mul hK (key _ _ hB1 hA1 hle) (by positivity) (by positivity)


def single_bound (n : ℕ) (hn : 1 ≤ n) (p : ℕ × ℕ × ℕ) (hp : p ∈ boxN n) (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    10 * η / (10201 * (n:ℝ)^2) * (volume Bx).toReal ≤ (volume (Bx ∩ Sl (wp p) η)).toReal := by
  have hw := fam_wp n p hp
  have h := slab_lb n hn (wp p) hw η hη0 hη1
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top vol_Bx_fin (measure_mono Set.inter_subset_left))) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  obtain ⟨-, -, -, -, z1, z2⟩ := fam_real n (wp p) hw
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hz : 0 < ((wp p 2 : ℤ):ℝ) := by nlinarith
  have hz2 : ((wp p 2 : ℤ):ℝ)^2 ≤ 10201 * (n:ℝ)^2 := by
    have := pow_le_pow_left₀ hz.le z2 2; nlinarith
  set m := (volume (Bx ∩ Sl (wp p) η)).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hV : 0 ≤ (volume Bx).toReal := ENNReal.toReal_nonneg
  -- V ≤ z^2/(10η) m  =>  10 η V / z^2 ≤ m
  have h3 : 10 * η * (volume Bx).toReal ≤ ((wp p 2 : ℤ):ℝ)^2 * m := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 10 * η)
    calc 10 * η * (volume Bx).toReal ≤ 10 * η * (((wp p 2 : ℤ):ℝ) ^ 2 / (10 * η) * m) := this
      _ = ((wp p 2 : ℤ):ℝ)^2 * m := by field_simp
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

def pair_bound (n : ℕ) (hn : 1 ≤ n) (p p' : ℕ × ℕ × ℕ) (hp : p ∈ Wn n) (hp' : p' ∈ Wn n) (hne : p ≠ p')
    (η : ℝ) (hη : 0 < η) :
    (volume (Bx ∩ Sl (wp p) η ∩ Sl (wp p') η)).toReal ≤
      η / (1000 * (n:ℝ)^2) * (103 * η) *
        (phi ((p'.2.2:ℤ) * p.1 - (p.2.2:ℤ) * p'.1) * phi ((p'.2.2:ℤ) * p.2.1 - (p.2.2:ℤ) * p'.2.1)) *
        (volume Bx).toReal := by
  have hpb : p ∈ boxN n := (Finset.mem_filter.mp hp).1
  have hpb' : p' ∈ boxN n := (Finset.mem_filter.mp hp').1
  have h1 := pair1 n hn (wp p) (wp p') (fam_wp n p hpb) (fam_wp n p' hpb') η hη
  have h1' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top vol_Bx_fin (measure_mono Set.inter_subset_left))) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1'
  have h2 := Tp_bound n hn p p' hp hp' hne η hη
  obtain ⟨-, -, -, -, z1, z2⟩ := fam_real n (wp p) (fam_wp n p hpb)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hz : 0 < ((wp p 2 : ℤ):ℝ) := by nlinarith
  have hz2 : 10000 * (n:ℝ)^2 ≤ ((wp p 2 : ℤ):ℝ)^2 := by
    have := pow_le_pow_left₀ (by positivity) z1 2; nlinarith
  have hc : 10 * η / ((wp p 2 : ℤ):ℝ)^2 ≤ η / (1000 * (n:ℝ)^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  refine le_trans h1' ?_
  have hT0 : 0 ≤ (volume (Bx ∩ Tp (wp p) (wp p') (η / ((wp p 2 : ℤ):ℝ)^2 + η / ((wp p' 2 : ℤ):ℝ)^2))).toReal :=
    ENNReal.toReal_nonneg
  calc 10 * η / ((wp p 2 : ℤ):ℝ)^2 * (volume (Bx ∩ Tp (wp p) (wp p') (η / ((wp p 2 : ℤ):ℝ)^2 + η / ((wp p' 2 : ℤ):ℝ)^2))).toReal
      ≤ η / (1000 * (n:ℝ)^2) * (103 * η * (phi ((p'.2.2:ℤ) * p.1 - (p.2.2:ℤ) * p'.1) * phi ((p'.2.2:ℤ) * p.2.1 - (p.2.2:ℤ) * p'.2.1)) *
        (volume Bx).toReal) := mul_le_mul hc h2 hT0 (by positivity)
    _ = _ := by ring


noncomputable def Fn (n : ℕ) : Set (Upper 3 → ℝ) := Bx ∩ ⋃ p ∈ Wn n, Sl (wp p) ((1/10000) / n)

def Fn_meas (n : ℕ) : MeasurableSet (Fn n) :=
  Bx_meas.inter (Finset.measurableSet_biUnion _ (fun p _ => Sl_meas _ _))

def per_n (n : ℕ) (hn : 200 ≤ n) : (volume Bx).toReal / 10^8 ≤ (volume (Fn n)).toReal := by
  haveI : IsFiniteMeasure (volume.restrict Bx) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact vol_Bx_fin.lt_top⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (200:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  set η : ℝ := (1/10000) / n
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [div_le_iff₀ hnpos]; linarith
  set V := (volume Bx).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hb := bonf (volume.restrict Bx) (Wn n) (fun p => Sl (wp p) η) (fun p => Sl_meas _ _)
  have eU : (volume.restrict Bx).real (⋃ p ∈ Wn n, Sl (wp p) η) = (volume (Fn n)).toReal := by
    rw [measureReal_restrict_apply (Finset.measurableSet_biUnion _ (fun p _ => Sl_meas _ _)),
      measureReal_def, Fn, Set.inter_comm]
  have e1 : ∀ p, (volume.restrict Bx).real (Sl (wp p) η) = (volume (Bx ∩ Sl (wp p) η)).toReal := by
    intro p; rw [measureReal_restrict_apply (Sl_meas _ _), measureReal_def, Set.inter_comm]
  have e2 : ∀ p p', (volume.restrict Bx).real (Sl (wp p) η ∩ Sl (wp p') η) =
      (volume (Bx ∩ Sl (wp p) η ∩ Sl (wp p') η)).toReal := by
    intro p p'; rw [measureReal_restrict_apply ((Sl_meas _ _).inter (Sl_meas _ _)), measureReal_def]
    congr 2; ext a; simp only [Set.mem_inter_iff]; tauto
  simp only [e1, e2] at hb
  rw [eU] at hb
  -- first sum
  have S1 : ((Wn n).card : ℝ) * (10 * η / (10201 * (n:ℝ)^2) * V) ≤
      ∑ p ∈ Wn n, (volume (Bx ∩ Sl (wp p) η)).toReal := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum (fun p hp => single_bound n hn1 p (Finset.mem_filter.mp hp).1 η hη0 hη1)
  -- second sum
  set c := η / (1000 * (n:ℝ)^2) * (103 * η)
  have hc : 0 ≤ c := by positivity
  set f : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ) → ℝ := fun p p' =>
    phi ((p'.2.2:ℤ) * p.1 - (p.2.2:ℤ) * p'.1) * phi ((p'.2.2:ℤ) * p.2.1 - (p.2.2:ℤ) * p'.2.1)
  have hf0 : ∀ p p', 0 ≤ f p p' := fun p p' => mul_nonneg (phi_nonneg _) (phi_nonneg _)
  have S2 : ∑ p ∈ Wn n, ∑ p' ∈ (Wn n).erase p, (volume (Bx ∩ Sl (wp p) η ∩ Sl (wp p') η)).toReal ≤
      c * V * ((12/5)^2 * n * (n:ℝ)^3) := by
    calc ∑ p ∈ Wn n, ∑ p' ∈ (Wn n).erase p, (volume (Bx ∩ Sl (wp p) η ∩ Sl (wp p') η)).toReal
        ≤ ∑ p ∈ Wn n, ∑ p' ∈ (Wn n).erase p, c * V * f p p' := by
          apply Finset.sum_le_sum; intro p hp; apply Finset.sum_le_sum; intro p' hp'
          have hne : p' ≠ p := (Finset.mem_erase.mp hp').1
          have := pair_bound n hn1 p p' hp (Finset.mem_erase.mp hp').2 (Ne.symm hne) η hη0
          calc _ ≤ _ := this
            _ = c * V * f p p' := by simp only [c, f]; ring
      _ ≤ ∑ p ∈ boxN n, ∑ p' ∈ boxN n, c * V * f p p' := by
          calc _ ≤ ∑ p ∈ Wn n, ∑ p' ∈ boxN n, c * V * f p p' := by
                apply Finset.sum_le_sum; intro p _
                apply Finset.sum_le_sum_of_subset_of_nonneg
                · exact (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
                · intro _ _ _; exact mul_nonneg (mul_nonneg hc hV) (hf0 _ _)
            _ ≤ _ := by
                apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                intro _ _ _; exact Finset.sum_nonneg (fun _ _ => mul_nonneg (mul_nonneg hc hV) (hf0 _ _))
      _ = c * V * ∑ p' ∈ boxN n, ∑ p ∈ boxN n, f p p' := by
          rw [Finset.sum_comm, Finset.mul_sum]; simp_rw [Finset.mul_sum]
      _ ≤ c * V * ∑ p' ∈ boxN n, ((12/5)^2 * (n:ℝ)) := by
          gcongr with p' hp'
          obtain ⟨x', y', z'⟩ := p'
          have hz : 100 * n ≤ z' := by
            simp only [boxN, Finset.mem_product, Finset.mem_Ico] at hp'; omega
          exact inner_phi n hn1 x' y' z' hz
      _ = c * V * ((12/5)^2 * n * (n:ℝ)^3) := by
          congr 1
          rw [Finset.sum_const, nsmul_eq_mul]
          have : (boxN n).card = n^3 := by
            simp only [boxN, Finset.card_product, Nat.card_Ico]
            rw [show 61 * n - 60 * n = n by omega, show 81 * n - 80 * n = n by omega,
              show 101 * n - 100 * n = n by omega]; ring
          rw [this]; push_cast; ring
  have hW := Wn_card n
  have hW' : 99/100 * (n:ℝ)^3 ≤ (Wn n).card := by
    have : 101 * (n:ℝ) ≤ 92/10000 * (n:ℝ)^3 := by nlinarith
    linarith
  -- arithmetic
  have T1 : 97/10^9 * V ≤ ((Wn n).card : ℝ) * (10 * η / (10201 * (n:ℝ)^2) * V) := by
    have e : 10 * η / (10201 * (n:ℝ)^2) = 1 / (10201000 * (n:ℝ)^3) := by
      simp only [η]; field_simp; ring
    rw [e]
    have : 97/10^9 ≤ ((Wn n).card : ℝ) * (1 / (10201000 * (n:ℝ)^3)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  have T2 : c * V * ((12/5)^2 * n * (n:ℝ)^3) ≤ 6/10^9 * V := by
    have e : c * ((12/5)^2 * n * (n:ℝ)^3) = 103 * (12/5)^2 / (1000 * 10^8) := by
      simp only [c, η]; field_simp; ring
    have : c * V * ((12/5)^2 * n * (n:ℝ)^3) = (c * ((12/5)^2 * n * (n:ℝ)^3)) * V := by ring
    rw [this, e]; nlinarith
  nlinarith


def Gs (N : ℕ) : Set (Upper 3 → ℝ) := ⋃ n, ⋃ (_ : max N 200 ≤ n), Fn n

def Gs_anti : Antitone Gs := by
  intro N M hNM a ha
  simp only [Gs, Set.mem_iUnion] at ha ⊢
  obtain ⟨n, hn, h⟩ := ha
  exact ⟨n, le_trans (max_le_max hNM le_rfl) hn, h⟩

def Gs_meas (N : ℕ) : MeasurableSet (Gs N) :=
  MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fun _ => Fn_meas n))

def Gs_sub (N : ℕ) : Gs N ⊆ Bx := by
  intro a ha; simp only [Gs, Set.mem_iUnion] at ha
  obtain ⟨n, _, h⟩ := ha; exact h.1

def G_pos : 0 < volume (⋂ N, Gs N) := by
  rw [Gs_anti.measure_iInter (fun N => (Gs_meas N).nullMeasurableSet)
    ⟨0, ne_top_of_le_ne_top vol_Bx_fin (measure_mono (Gs_sub 0))⟩]
  have hV : 0 < (volume Bx).toReal := ENNReal.toReal_pos vol_Bx_pos.ne' vol_Bx_fin
  have hlb : ∀ N, ENNReal.ofReal ((volume Bx).toReal / 10^8) ≤ volume (Gs N) := by
    intro N
    have h1 := per_n (max N 200) (le_max_right _ _)
    have hfin : volume (Fn (max N 200)) ≠ ⊤ :=
      ne_top_of_le_ne_top vol_Bx_fin (measure_mono Set.inter_subset_left)
    calc ENNReal.ofReal ((volume Bx).toReal / 10^8) ≤ volume (Fn (max N 200)) := by
          rw [ENNReal.ofReal_le_iff_le_toReal hfin]; exact h1
      _ ≤ volume (Gs N) := by
          apply measure_mono; intro a ha
          simp only [Gs, Set.mem_iUnion]; exact ⟨max N 200, le_rfl, ha⟩
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity)) (le_iInf hlb)

def G_fail (a : Upper 3 → ℝ) (ha : a ∈ ⋂ N, Gs N) : ¬ Pd 3 a := by
  apply fail_at a (101/10000) (by norm_num)
  intro R
  have hmem := Set.mem_iInter.mp ha (⌈R⌉₊ + 1)
  simp only [Gs, Fn, Set.mem_iUnion, Set.mem_inter_iff] at hmem
  obtain ⟨n, hn, -, p, hp, hsl⟩ := hmem
  have hpb := (Finset.mem_filter.mp hp).1
  obtain ⟨x, y, z⟩ := p
  simp only [boxN, Finset.mem_product, Finset.mem_Ico] at hpb
  refine ⟨wp (x, y, z), ?_, ?_, ?_, ?_⟩
  · show R ≤ ((z:ℤ):ℝ)
    have h1 : (⌈R⌉₊ + 1 : ℕ) ≤ z := by have := le_trans (le_max_left _ _) hn; omega
    have h2 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have h3 : ((⌈R⌉₊ + 1 : ℕ) : ℝ) ≤ (z:ℝ) := by exact_mod_cast h1
    push_cast at h3 ⊢; linarith
  · show |(x:ℤ)| ≤ (z:ℤ); rw [abs_of_nonneg (by positivity)]; omega
  · show |(y:ℤ)| ≤ (z:ℤ); rw [abs_of_nonneg (by positivity)]; omega
  · simp only [Sl, Set.mem_ofPred_eq] at hsl
    refine le_trans hsl ?_
    show (1/10000) / (n:ℝ) ≤ 101/10000 / ((z:ℤ):ℝ)
    have hn200 : 200 ≤ n := le_trans (le_max_right _ _) hn
    have h200 : (200:ℝ) ≤ n := by exact_mod_cast hn200
    have hnR : (0:ℝ) < n := by linarith
    have hz : (z:ℝ) < 101 * n := by exact_mod_cast hpb.2.2.2
    have h100 : (100 * n : ℝ) ≤ z := by exact_mod_cast hpb.2.2.1
    have hz0 : (0:ℝ) < z := by linarith
    push_cast
    rw [div_le_div_iff₀ hnR hz0]; linarith

def disproof_test : ¬ (∀ d : ℕ, 0 < d →
      ∀ᵐ a : Upper d → ℝ ∂volume, InRegion a →
        ∀ p ε : ℝ, 2 ≤ p → 0 < ε →
          ∃ K : ℝ, 0 < K ∧
            ∀ (N T : ℝ), 1 ≤ N → 1 ≤ T →
              ∀ f : (Fin d → ℤ) →₀ ℂ,
                (∀ k ∈ f.support, ∑ i, (k i : ℝ) ^ 2 ≤ N ^ 2) →
                (∫ t in Set.Icc 0 T,
                  ∫ x in Set.Icc (0 : Fin d → ℝ) 1,
                    ‖evolution a f t x‖ ^ p) ^ (1 / p) ≤
                  K * N ^ ε *
                    (N ^ ((d : ℝ) / 2 - ((d : ℝ) + 2) / p) +
                      T ^ (1 / p) * ∑ n ∈ Finset.range (d + 1),
                        N ^ ((n : ℝ) / 2 - ((n : ℝ) ^ 2 + 2 * n) / p)) *
                    Real.sqrt (∑ k ∈ f.support, ‖f k‖ ^ 2)) := by
  intro H
  have h3 : ∀ᵐ a : Upper 3 → ℝ ∂volume, InRegion a → Pd 3 a := H 3 (by norm_num)
  rw [ae_iff] at h3
  have hsub : (⋂ N, Gs N) ⊆ {a | ¬ (InRegion a → Pd 3 a)} := by
    intro a ha
    intro h
    exact G_fail a ha (h (inRegion_of_Bx a (Gs_sub 0 (Set.mem_iInter.mp ha 0))))
  have := measure_mono (μ := volume) hsub
  rw [h3] at this
  exact absurd (le_antisymm this (zero_le)) G_pos.ne'

end OMA.Aux1810

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1810_05630.main) :=
  OMA.Aux1810.disproof_test
