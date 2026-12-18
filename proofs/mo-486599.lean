import OMAStatements.S_mo_486599

open Filter MeasureTheory
open scoped Topology Nat

namespace OMA.S_mo_486599

private noncomputable def readCoeff (m : Mode) : Spectrum →+ ℂ where
  toFun p := p.coeff m
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] private theorem readCoeff_apply (p : Spectrum) (m : Mode) :
    readCoeff m p = p.coeff m := rfl

private noncomputable def cosine (m : Mode) : Spectrum :=
  .single m 1 + .single (-m) 1

private theorem wave_eq (n : ℕ) : wave n = cosine (mode n) + cosine (2 • mode n) := by
  simp [wave, packet, cosine]

private theorem cosine_real (m a : Mode) :
    (cosine m).coeff (-a) = star ((cosine m).coeff a) := by
  have h₁ : (m = -a) ↔ (-m = a) := by simpa using (neg_inj (a := m) (b := -a)).symm
  have h₂ : (-m = -a) ↔ (m = a) := neg_inj
  simp [cosine, Finsupp.single_apply, h₁, h₂, apply_ite star, add_comm]

private theorem wave_real (n j : ℕ) (m : Mode) :
    (j • wave n).coeff (-m) = star ((j • wave n).coeff m) := by
  change readCoeff (-m) (j • wave n) = star (readCoeff m (j • wave n))
  rw [map_nsmul, map_nsmul]
  simp [wave_eq, cosine_real, star_add]

private theorem testPair_add (z : Mode → ℂ) (p q : Spectrum) :
    testPair z (p + q) = testPair z p + testPair z q := by
  unfold testPair
  rw [AddMonoidAlgebra.coeff_add, map_add]

private theorem testPair_nsmul (z : Mode → ℂ) (p : Spectrum) (j : ℕ) :
    testPair z (j • p) = j • testPair z p := by
  induction j with
  | zero => simp [testPair]
  | succ j ih => rw [succ_nsmul, succ_nsmul, testPair_add, ih]

private theorem testPair_cosine (z : Mode → ℂ) (m : Mode) :
    testPair z (cosine m) = z m + z (-m) := by
  rw [cosine, testPair_add]
  unfold testPair
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.lsum_single,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]

private theorem wave_vanishes (j : ℕ) (z : Mode → ℂ)
    (hz : Tendsto z cofinite (𝓝 0)) :
    Tendsto (fun n => testPair z (j • wave n)) atTop (𝓝 0) := by
  have hu (a : ℤ) (ha : a ≠ 0) : Tendsto (fun n : ℕ => z (a * ((n : ℤ) + 1), 0))
      atTop (𝓝 0) := by
    have hi : Function.Injective (fun n : ℕ => (a * ((n : ℤ) + 1), (0 : ℤ))) := by
      intro v w h
      have h' := congrArg Prod.fst h
      simp only at h'
      exact_mod_cast add_right_cancel (mul_left_cancel₀ ha h')
    exact hz.comp (Nat.cofinite_eq_atTop ▸ hi.tendsto_cofinite)
  have h₁ : Tendsto (fun n => z (mode n)) atTop (𝓝 0) := by
    simpa [mode] using hu 1 (by norm_num)
  have h₂ : Tendsto (fun n => z (-mode n)) atTop (𝓝 0) := by
    simpa [mode] using hu (-1) (by norm_num)
  have h₃ : Tendsto (fun n => z (2 • mode n)) atTop (𝓝 0) := by
    simpa [mode, two_nsmul, two_mul] using hu 2 (by norm_num)
  have h₄ : Tendsto (fun n => z (-(2 • mode n))) atTop (𝓝 0) := by
    simpa [mode, two_nsmul, two_mul] using hu (-2) (by norm_num)
  simp only [wave_eq, testPair_nsmul, testPair_add, testPair_cosine]
  simpa only [add_zero, smul_zero] using
    (((h₁.add h₂).add (h₃.add h₄)).const_smul j)

private theorem wave_support (n N : ℕ) (hn : 2 * (n + 1) ≤ N) (m : Mode)
    (hm : m ∉ box N) : (wave n).coeff m = 0 := by
  have hm₁ : mode n ∈ box N := by
    simp [box, mode, Finset.mem_Icc]
    omega
  have hm₂ : -mode n ∈ box N := by
    simp [box, mode, Finset.mem_Icc]
    omega
  have hm₃ : 2 • mode n ∈ box N := by
    simp [box, mode, Finset.mem_Icc]
    omega
  have hm₄ : -(2 • mode n) ∈ box N := by
    simp [box, mode, Finset.mem_Icc]
    omega
  have ne (a : Mode) (ha : a ∈ box N) : a ≠ m := fun e => hm (e ▸ ha)
  simp only [wave_eq, cosine, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (ne _ hm₁),
    if_neg (ne _ hm₂), if_neg (ne _ hm₃), if_neg (ne _ hm₄), add_zero]

private theorem truncate_translate (h : Configuration) (n j N : ℕ)
    (hn : 2 * (n + 1) ≤ N) :
    truncate N (translate h (j • wave n)) = truncate N h + j • wave n := by
  apply AddMonoidAlgebra.coeff_injective
  ext m
  have hj : (j • wave n).coeff m = j • (wave n).coeff m := map_nsmul (readCoeff m) _ _
  by_cases hm : m ∈ box N
  · simp [truncate, translate, hm]
  · simp only [truncate, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, if_neg hm, hj,
      wave_support n N hn m hm, smul_zero, add_zero]

private theorem mul_has_term {A : Type*} [Semiring A] {p q a b : A}
    (hp : ∃ r, p = a + r) (hq : ∃ r, q = b + r) :
    ∃ r, p * q = a * b + r := by
  obtain ⟨r, rfl⟩ := hp
  obtain ⟨s, rfl⟩ := hq
  refine ⟨a * s + (r * b + r * s), ?_⟩
  simp only [add_mul, mul_add]
  ac_rfl

private theorem packet_pow_has_constant (n k : ℕ) (hk : 2 ≤ k) :
    ∃ r, packet n ^ k = 1 + r := by
  let T : Mode → AddMonoidAlgebra ℕ Mode := fun m => .single m 1
  let v := mode n
  have hp : ∃ r, packet n = T v + r := by
    exact ⟨T (-v) + (T (2 • v) + T (-(2 • v))), by simp [packet, T, v, add_assoc]⟩
  have hm : ∃ r, packet n = T (-v) + r := by
    refine ⟨T v + (T (2 • v) + T (-(2 • v))), ?_⟩
    dsimp [packet, T, v]
    ac_rfl
  have hd : ∃ r, packet n = T (-(2 • v)) + r := by
    refine ⟨T v + T (-v) + T (2 • v), ?_⟩
    dsimp [packet, T, v]
    ac_rfl
  have htwo : ∃ r, packet n ^ 2 = 1 + r := by
    simpa [pow_two, T, AddMonoidAlgebra.one_def] using mul_has_term hp hm
  have hthree : ∃ r, packet n ^ 3 = 1 + r := by
    have hv : v + v + -(2 • v) = 0 := by rw [two_nsmul, add_neg_cancel]
    have hpow : packet n ^ 3 = packet n * packet n * packet n := by
      calc
        packet n ^ 3 = packet n ^ 2 * packet n := pow_succ _ _
        _ = _ := by rw [pow_two]
    rw [hpow]
    simpa only [T, AddMonoidAlgebra.single_mul_single, one_mul, hv, AddMonoidAlgebra.one_def]
      using mul_has_term (mul_has_term hp hp) hd
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases eq_or_lt_of_le hk with rfl | h
    · exact htwo
    rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | h'
    · exact hthree
    have hs := mul_has_term (ih (k - 2) (by omega) (by omega)) htwo
    simpa [← pow_add, show k - 2 + 2 = k by omega] using hs

private theorem positive_defect (n k : ℕ) (hk : 2 ≤ k) :
    1 ≤ (((k ! : ℕ) : ℂ) * (wave n ^ k).coeff 0).re := by
  obtain ⟨r, hr⟩ := packet_pow_has_constant n k hk
  have h : 1 ≤ (packet n ^ k).coeff 0 := by
    rw [hr]
    simp [AddMonoidAlgebra.one_def]
  rw [wave, ← map_pow, AddMonoidAlgebra.coeff_mapRingHom]
  have hx : 1 ≤ k ! := Nat.succ_le_of_lt (Nat.factorial_pos k)
  have hp : 1 ≤ k ! * (packet n ^ k).coeff 0 := by
    simpa using Nat.mul_le_mul hx h
  simpa [Complex.mul_re, ← Nat.cast_mul] using (Nat.cast_le (α := ℝ)).2 hp

private theorem diff_pow {A : Type*} [CommRing A] (a b : A) {j k : ℕ} (h : j ≤ k) :
    (fwdDiff (1 : A))^[k] (fun t => (a + b * t) ^ j) =
      if j = k then (fun _ : A => b ^ k * (k ! : A)) else (0 : A → A) := by
  classical
  let B : ℕ → A := fun i => b ^ i * a ^ (j - i) * (j.choose i : A)
  have hexp : (fun t => (a + b * t) ^ j) =
      ∑ i ∈ Finset.range (j + 1), B i • (fun t : A => t ^ i) := by
    funext t
    rw [add_comm, add_pow, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    simp [B, smul_eq_mul, mul_pow]
    ring
  rw [hexp, fwdDiff_iter_finsetSum]
  simp only [fwdDiff_iter_const_smul]
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [if_pos rfl, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
      fwdDiff_iter_eq_factorial]
    · ext t
      simp [B, smul_eq_mul]
    · intro i hi
      rw [fwdDiff_iter_pow_eq_zero_of_lt (Finset.mem_range.mp hi), smul_zero]
  · rw [if_neg hlt.ne, Finset.sum_eq_zero]
    intro i hi
    rw [fwdDiff_iter_pow_eq_zero_of_lt (by have := Finset.mem_range.mp hi; omega), smul_zero]

private theorem wick_diff (k : ℕ) (c : ℝ) (a b : Spectrum) :
    (fwdDiff (1 : Spectrum))^[k] (fun t => wick k c (a + b * t)) =
      fun _ => b ^ k * (k ! : Spectrum) := by
  let C : ℕ → Spectrum := fun j => AddMonoidAlgebra.single 0
    (((Polynomial.hermite k).coeff j : ℂ) * (Real.sqrt c : ℂ) ^ (k - j))
  have hw : (fun t => wick k c (a + b * t)) =
      (fun t => (a + b * t) ^ k) + ∑ j ∈ Finset.range k, C j • (fun t => (a + b * t) ^ j) := by
    funext t
    simp [wick, C, Finset.sum_apply, smul_eq_mul]
  rw [hw, fwdDiff_iter_add, diff_pow _ _ (le_refl k), if_pos rfl, fwdDiff_iter_finsetSum]
  simp only [fwdDiff_iter_const_smul]
  rw [Finset.sum_eq_zero, add_zero]
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [diff_pow _ _ h.le, if_neg h.ne, smul_zero]

private def weight (k j : ℕ) : ℤ := (-1 : ℤ) ^ (k - j) * k.choose j

private theorem cutoff_difference (k N n : ℕ) (hN : 2 * (n + 1) ≤ N)
    (c : ℝ) (h : Configuration) :
    (∑ j ∈ Finset.range (k + 1), weight k j •
      pairedCutoff k c N (translate h (j • wave n))) =
        ((k ! : ℕ) : ℂ) * (wave n ^ k).coeff 0 := by
  let f : Spectrum → Spectrum := fun t => wick k c (truncate N h + wave n * t)
  have hd : (fwdDiff (1 : Spectrum))^[k] f 0 = wave n ^ k * (k ! : Spectrum) :=
    congrFun (wick_diff k c (truncate N h) (wave n)) 0
  have hsum : (∑ j ∈ Finset.range (k + 1), weight k j • f (0 + j • (1 : Spectrum))) =
      wave n ^ k * (k ! : Spectrum) := by
    simpa only [fwdDiff_iter_eq_sum_shift, weight] using hd
  calc
    _ = ∑ j ∈ Finset.range (k + 1), weight k j • readCoeff 0 (f (0 + j • (1 : Spectrum))) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      unfold pairedCutoff f
      simp only [readCoeff_apply, truncate_translate h n j N hN, zero_add, nsmul_one]
      rw [nsmul_eq_mul, mul_comm (wave n)]
    _ = readCoeff 0 (∑ j ∈ Finset.range (k + 1), weight k j • f (0 + j • (1 : Spectrum))) := by
      simp only [map_sum, map_zsmul]
    _ = readCoeff 0 (wave n ^ k * (k ! : Spectrum)) := congrArg (readCoeff 0) hsum
    _ = _ := by
      rw [mul_comm (wave n ^ k), ← nsmul_eq_mul, map_nsmul]
      simp only [readCoeff_apply, nsmul_eq_mul]

end OMA.S_mo_486599

open OMA.S_mo_486599

theorem OMA.solution : type_of% @OMA.S_mo_486599.main := by
  intro k hk variance cutoff hcutoff μ _ nonsingular F hlim
  have translated (n j : ℕ) : ∀ᵐ h ∂μ,
      Tendsto (fun N => pairedCutoff k (variance N) (cutoff N) (translate h (j • wave n)))
        atTop (𝓝 (F (translate h (j • wave n)))) :=
    nonsingular n j (s := {h | Tendsto (fun N => pairedCutoff k (variance N) (cutoff N) h)
      atTop (𝓝 (F h))}) hlim
  have hgood : ∀ᵐ h ∂μ, ∀ n j : ℕ,
      Tendsto (fun N => pairedCutoff k (variance N) (cutoff N) (translate h (j • wave n)))
        atTop (𝓝 (F (translate h (j • wave n)))) := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    exact translated n
  filter_upwards [hgood] with h hh
  intro hseq
  let D : ℕ → ℂ := fun n =>
    ∑ j ∈ Finset.range (k + 1), weight k j • F (translate h (j • wave n))
  have same (n : ℕ) : D n = ((k ! : ℕ) : ℂ) * (wave n ^ k).coeff 0 := by
    let A : ℕ → ℂ := fun N => ∑ j ∈ Finset.range (k + 1), weight k j •
      pairedCutoff k (variance N) (cutoff N) (translate h (j • wave n))
    have hA : Tendsto A atTop (𝓝 (D n)) :=
      tendsto_finsetSum _ fun j _ => (hh n j).const_smul (weight k j)
    have he : A =ᶠ[atTop] fun _ => ((k ! : ℕ) : ℂ) * (wave n ^ k).coeff 0 := by
      filter_upwards [hcutoff.eventually (eventually_ge_atTop (2 * (n + 1)))] with N hN
      exact cutoff_difference k (cutoff N) n hN (variance N) h
    exact tendsto_nhds_unique hA (tendsto_const_nhds.congr' he.symm)
  have zeroSum :
      (∑ j ∈ Finset.range (k + 1), weight k j • F h) = 0 := by
    have hz (t : ℕ) : (fwdDiff (1 : ℕ))^[t] (0 : ℕ → ℂ) = 0 := by
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [Function.iterate_succ_apply', ih]
        ext a
        simp [fwdDiff]
    have he : (fwdDiff (1 : ℕ))^[k] (fun _ => F h) (0 : ℕ) = 0 := by
      cases k with
      | zero => omega
      | succ k =>
        rw [Function.iterate_succ_apply, fwdDiff_const]
        exact congrFun (hz k) 0
    simpa [fwdDiff_iter_eq_sum_shift, weight] using he
  have hD : Tendsto D atTop (𝓝 0) := by
    rw [← zeroSum]
    exact tendsto_finsetSum _ fun j _ =>
      (hseq (fun n => j • wave n) (fun n m => wave_real n j m) (wave_vanishes j)).const_smul
        (weight k j)
  have hclosed : IsClosed {x : ℂ | 1 ≤ x.re} :=
    isClosed_le continuous_const Complex.continuous_re
  have hzero := hclosed.mem_of_tendsto hD (Eventually.of_forall fun n =>
    show 1 ≤ (D n).re by rw [same]; exact positive_defect n k hk)
  change (1 : ℝ) ≤ (0 : ℂ).re at hzero
  norm_num at hzero
