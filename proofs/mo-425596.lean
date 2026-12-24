import OMAStatements.S_mo_425596
import Mathlib

private lemma summable_exp_neg_sq_int {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ ↦ Real.exp (-c * (m : ℝ) ^ 2)) := by
  have hnat : Summable (fun k : ℕ ↦ Real.exp (-c * (k : ℝ) ^ 2)) := by
    have hg : Summable (fun k : ℕ ↦ (Real.exp (-c)) ^ k) :=
      summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) (Real.exp_lt_one_iff.mpr (by linarith))
    refine Summable.of_nonneg_of_le (fun _ ↦ le_of_lt (Real.exp_pos _)) (fun k ↦ ?_) hg
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (k : ℕ) ≤ k * k := by
        cases k with
        | zero => simp
        | succ k => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
      exact_mod_cast (by simpa [sq] using this : k ≤ k ^ 2)
    nlinarith
  refine summable_of_sum_le (c := 2 * ∑' k : ℕ, Real.exp (-c * (k : ℝ) ^ 2))
    (fun _ ↦ le_of_lt (Real.exp_pos _)) fun s ↦ ?_
  let sp : Finset ℕ := s.biUnion fun m ↦ if 0 ≤ m then {m.toNat} else ∅
  let sn : Finset ℕ := s.biUnion fun m ↦ if m < 0 then {(-m).toNat} else ∅
  have hle : ∑ m ∈ s, Real.exp (-c * (m : ℝ) ^ 2) ≤
      (∑ k ∈ sp, Real.exp (-c * (k : ℝ) ^ 2)) + ∑ k ∈ sn, Real.exp (-c * (k : ℝ) ^ 2) := by
    let sp0 := s.filter (fun m : ℤ ↦ 0 ≤ m)
    let sn0 := s.filter (fun m : ℤ ↦ m < 0)
    have hsplit : ∑ m ∈ s, Real.exp (-c * (m : ℝ) ^ 2) =
        (∑ m ∈ sp0, Real.exp (-c * (m : ℝ) ^ 2)) + ∑ m ∈ sn0, Real.exp (-c * (m : ℝ) ^ 2) := by
      have := Finset.sum_filter_add_sum_filter_not s (fun m : ℤ ↦ 0 ≤ m) (fun m ↦ Real.exp (-c * (m : ℝ) ^ 2))
      have hneg_eq : s.filter (fun m : ℤ ↦ ¬ 0 ≤ m) = sn0 := by
        ext m; simp [sn0]
      rw [hneg_eq] at this
      exact this.symm
    rw [hsplit]
    apply add_le_add
    · calc ∑ m ∈ sp0, Real.exp (-c * (m : ℝ) ^ 2)
          = ∑ k ∈ sp0.image Int.toNat, Real.exp (-c * (k : ℝ) ^ 2) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun m hm ↦ ?_
              have h0 : 0 ≤ m := (Finset.mem_filter.mp hm).2
              rw [show (m : ℝ) = (m.toNat : ℝ) by exact_mod_cast (Int.toNat_of_nonneg h0).symm]
            · intro a ha b hb h
              have ha0 : 0 ≤ a := (Finset.mem_filter.mp ha).2
              have hb0 : 0 ≤ b := (Finset.mem_filter.mp hb).2
              omega
        _ ≤ ∑ k ∈ sp, Real.exp (-c * (k : ℝ) ^ 2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
              have ⟨hms, h0⟩ := Finset.mem_filter.mp hm
              exact Finset.mem_biUnion.mpr ⟨m, hms, by simp [h0]⟩
            · intro _ _ _; exact le_of_lt (Real.exp_pos _)
    · calc ∑ m ∈ sn0, Real.exp (-c * (m : ℝ) ^ 2)
          = ∑ k ∈ sn0.image (fun m : ℤ ↦ (-m).toNat), Real.exp (-c * (k : ℝ) ^ 2) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun m hm ↦ ?_
              have h0 : m < 0 := (Finset.mem_filter.mp hm).2
              have hcast : ((-m).toNat : ℝ) = -(m : ℝ) := by
                have := Int.toNat_of_nonneg (show 0 ≤ -m by omega)
                exact_mod_cast this
              rw [hcast]; ring_nf
            · intro a ha b hb h
              have ha0 : a < 0 := (Finset.mem_filter.mp ha).2
              have hb0 : b < 0 := (Finset.mem_filter.mp hb).2
              dsimp only at h
              omega
        _ ≤ ∑ k ∈ sn, Real.exp (-c * (k : ℝ) ^ 2) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
              have ⟨hms, h0⟩ := Finset.mem_filter.mp hm
              exact Finset.mem_biUnion.mpr ⟨m, hms, by simp [h0]⟩
            · intro _ _ _; exact le_of_lt (Real.exp_pos _)
  have h1 : ∑ k ∈ sp, Real.exp (-c * (k : ℝ) ^ 2) ≤ ∑' k : ℕ, Real.exp (-c * (k : ℝ) ^ 2) :=
    hnat.sum_le_tsum sp (fun _ _ ↦ le_of_lt (Real.exp_pos _))
  have h2 : ∑ k ∈ sn, Real.exp (-c * (k : ℝ) ^ 2) ≤ ∑' k : ℕ, Real.exp (-c * (k : ℝ) ^ 2) :=
    hnat.sum_le_tsum sn (fun _ _ ↦ le_of_lt (Real.exp_pos _))
  linarith

private lemma summable_prod_exp_neg_sq {n : ℕ} {c : ℝ} (hc : 0 < c) :
    Summable (fun v : Fin n → ℤ ↦ Real.exp (-c * ∑ i : Fin n, (v i : ℝ) ^ 2)) := by
  induction n with
  | zero =>
    exact (hasSum_fintype (fun v : Fin 0 → ℤ ↦ Real.exp (-c * ∑ i : Fin 0, (v i : ℝ) ^ 2))).summable
  | succ n ih =>
    let he : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun v ↦ (v 0, fun i ↦ v i.succ)
        left_inv := fun ⟨a, b⟩ ↦ by ext <;> simp
        right_inv := fun v ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← he.summable_iff]
    have hmul : Summable (fun p : ℤ × (Fin n → ℤ) ↦
        Real.exp (-c * (p.1 : ℝ) ^ 2) * Real.exp (-c * ∑ i : Fin n, (p.2 i : ℝ) ^ 2)) :=
      Summable.mul_of_nonneg (summable_exp_neg_sq_int hc) ih
        (fun _ ↦ le_of_lt (Real.exp_pos _)) (fun _ ↦ le_of_lt (Real.exp_pos _))
    refine hmul.congr fun p ↦ ?_
    rw [← Real.exp_add]
    congr 1
    simp only [he, Equiv.coe_fn_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring

private lemma posDef_coercive {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.PosDef) :
    ∃ α : ℝ, 0 < α ∧ ∀ x : Fin n → ℝ,
      α * ∑ i : Fin n, (x i) ^ 2 ≤ ∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, one_pos, fun _ ↦ by simp⟩
  · have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    let q : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j
    have hq_cont : Continuous q := by
      apply continuous_finsetSum
      intro i _
      apply continuous_finsetSum
      intro j _
      exact ((continuous_apply i).mul continuous_const).mul (continuous_apply j)
    let S : Set (Fin n → ℝ) := {x | ∑ i : Fin n, (x i) ^ 2 = 1}
    have hS_compact : IsCompact S := by
      have hclosed : IsClosed S := isClosed_eq
        (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).pow 2) continuous_const
      have hcube : IsCompact (Set.univ.pi fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) :=
        isCompact_univ_pi fun _ ↦ isCompact_Icc
      refine hcube.of_isClosed_subset hclosed fun x hx i _ ↦ ?_
      have hsq : (x i) ^ 2 ≤ 1 := by
        have := Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
        linarith [Set.mem_ofPred.mp hx]
      exact ⟨by nlinarith, by nlinarith⟩
    have hS_nonempty : S.Nonempty := by
      refine ⟨fun i ↦ if i = ⟨0, Nat.pos_of_ne_zero hn⟩ then 1 else 0, ?_⟩
      simp [S]
    obtain ⟨x₀, hx₀S, hx₀_min⟩ := hS_compact.exists_isMinOn hS_nonempty hq_cont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have := Set.mem_ofPred.mp hx₀S
      simp [h0] at this
    have hα_pos : 0 < q x₀ := by
      have hpos := hB.dotProduct_mulVec_pos hx₀_ne
      simpa [q, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc] using hpos
    refine ⟨q x₀, hα_pos, fun x ↦ ?_⟩
    set r2 : ℝ := ∑ i : Fin n, (x i) ^ 2
    by_cases hr : r2 = 0
    · have hx0 : ∀ i : Fin n, x i = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (x i))).mp hr
        intro i
        exact sq_eq_zero_iff.mp (this i (Finset.mem_univ i))
      simp [hx0, hr]
    · have hr_pos : 0 < r2 := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)) (Ne.symm hr)
      set r : ℝ := Real.sqrt r2
      have hr_spos : 0 < r := Real.sqrt_pos.mpr hr_pos
      have hyS : (fun i ↦ x i / r) ∈ S := by
        show ∑ i : Fin n, (x i / r) ^ 2 = 1
        simp only [div_pow, ← Finset.sum_div]
        rw [show r ^ 2 = r2 from Real.sq_sqrt (le_of_lt hr_pos)]
        exact div_self (ne_of_gt hr_pos)
      have hmin : q x₀ ≤ q (fun i ↦ x i / r) := hx₀_min hyS
      have hscale : q (fun i ↦ x i / r) = q x / r2 := by
        simp only [q, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show r2 = r ^ 2 from (Real.sq_sqrt (le_of_lt hr_pos)).symm]
        ring
      rw [hscale] at hmin
      have := (le_div_iff₀ hr_pos).mp hmin
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_425596.main := by
  intro n B hB μ τ z
  dsimp only
  set qform : (Fin n → ℝ) → ℝ := fun x ↦ ∑ i : Fin n, ∑ j : Fin n, x i * B i j * x j
  set term : (Fin n → ℝ) → (Fin n → ℂ) → (Fin n → ℤ) → ℂ := fun μ' z' v ↦
    Complex.exp (Real.pi * Complex.I * (τ : ℂ) * (qform (fun i ↦ (v i : ℝ) + μ' i) : ℂ) +
      2 * Real.pi * Complex.I * ∑ i : Fin n, (((v i : ℝ) + μ' i : ℝ) : ℂ) * z' i)
  have hsum : Summable (fun v : Fin n → ℤ ↦ ‖term μ z v‖) := by
    obtain ⟨α, hα_pos, hα⟩ := posDef_coercive hB
    have hτim : 0 < τ.im := τ.2
    have hc_pos : 0 < Real.pi * τ.im * α / 4 := by positivity
    -- Bound qform (v + μ) ≥ (α/2) ‖v‖^2 - α ‖μ‖^2 using ‖v + μ‖^2 ≥ ‖v‖^2/2 - ‖μ‖^2
    -- And bound |2π ∑ (v_i + μ_i) Im(z_i)| ≤ (π τ.im α / 4) ‖v‖^2 + C₀
    set A : ℝ := Real.pi * τ.im
    set Mμ : ℝ := ∑ i : Fin n, (μ i) ^ 2
    set Mz : ℝ := ∑ i : Fin n, (2 * Real.pi * ‖z i‖) ^ 2
    set K : ℝ := Real.exp (A * α * Mμ + Mz / (A * α) + 2 * Real.pi * ∑ i : Fin n, |μ i| * ‖z i‖)
    have hbound : ∀ v : Fin n → ℤ,
        ‖term μ z v‖ ≤ K * Real.exp (-(Real.pi * τ.im * α / 4) * ∑ i : Fin n, (v i : ℝ) ^ 2) := by
      intro v
      show ‖Complex.exp _‖ ≤ _
      rw [Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hre : (Real.pi * Complex.I * (τ : ℂ) * (qform (fun i ↦ (v i : ℝ) + μ i) : ℂ) +
          2 * Real.pi * Complex.I * ∑ i : Fin n, (((v i : ℝ) + μ i : ℝ) : ℂ) * z i).re =
          -A * qform (fun i ↦ (v i : ℝ) + μ i) -
          2 * Real.pi * ∑ i : Fin n, ((v i : ℝ) + μ i) * (z i).im := by
        simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_sum, Complex.im_sum,
          mul_zero, zero_mul, sub_zero, zero_sub, mul_one, add_zero, zero_add]
        simp only [A, UpperHalfPlane.coe_im, Complex.re_ofNat, Complex.im_ofNat]
        ring
      rw [hre]
      have hq_lb : α * ∑ i : Fin n, ((v i : ℝ) + μ i) ^ 2 ≤ qform (fun i ↦ (v i : ℝ) + μ i) :=
        hα (fun i ↦ (v i : ℝ) + μ i)
      have hvmu : (1 / 2 : ℝ) * ∑ i : Fin n, (v i : ℝ) ^ 2 - Mμ ≤
          ∑ i : Fin n, ((v i : ℝ) + μ i) ^ 2 := by
        simp only [Mμ, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg ((v i : ℝ) + 2 * μ i)]
      have hlin_ub : -(2 * Real.pi * ∑ i : Fin n, ((v i : ℝ) + μ i) * (z i).im) ≤
          (A * α / 4) * ∑ i : Fin n, (v i : ℝ) ^ 2 + Mz / (A * α) +
          2 * Real.pi * ∑ i : Fin n, |μ i| * ‖z i‖ := by
        have h1 : ∀ i : Fin n, -((v i : ℝ) * (2 * Real.pi * (z i).im)) ≤
            (A * α / 4) * (v i : ℝ) ^ 2 + (2 * Real.pi * ‖z i‖) ^ 2 / (A * α) := fun i ↦ by
          have him : |(z i).im| ≤ ‖z i‖ := Complex.abs_im_le_norm (z i)
          have hAα : 0 < A * α := by positivity
          have hstep : -((v i : ℝ) * (2 * Real.pi * (z i).im)) ≤
              |(v i : ℝ)| * (2 * Real.pi * ‖z i‖) := by
            calc _ ≤ |(v i : ℝ) * (2 * Real.pi * (z i).im)| := neg_le_abs _
              _ = |(v i : ℝ)| * (2 * Real.pi * |(z i).im|) := by
                  rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
              _ ≤ |(v i : ℝ)| * (2 * Real.pi * ‖z i‖) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left him (by positivity)) (abs_nonneg _)
          have hsq : 0 ≤ (Real.sqrt (A * α) / 2 * |(v i : ℝ)| -
              (2 * Real.pi * ‖z i‖) / Real.sqrt (A * α)) ^ 2 := sq_nonneg _
          have hsA : Real.sqrt (A * α) ^ 2 = A * α := Real.sq_sqrt (le_of_lt hAα)
          have hsne : Real.sqrt (A * α) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hAα)
          have hamgm : |(v i : ℝ)| * (2 * Real.pi * ‖z i‖) ≤
              (A * α / 4) * (v i : ℝ) ^ 2 + (2 * Real.pi * ‖z i‖) ^ 2 / (A * α) := by
            have h1' : (Real.sqrt (A * α) / 2 * |(v i : ℝ)|) ^ 2 = (A * α / 4) * (v i : ℝ) ^ 2 := by
              rw [mul_pow, div_pow, hsA, sq_abs]; ring
            have h2' : ((2 * Real.pi * ‖z i‖) / Real.sqrt (A * α)) ^ 2 = (2 * Real.pi * ‖z i‖) ^ 2 / (A * α) := by
              rw [div_pow, hsA]
            have h3' : 2 * (Real.sqrt (A * α) / 2 * |(v i : ℝ)|) *
                ((2 * Real.pi * ‖z i‖) / Real.sqrt (A * α)) = |(v i : ℝ)| * (2 * Real.pi * ‖z i‖) := by
              field_simp [hsne]
            nlinarith [hsq, h1', h2', h3']
          linarith
        have h2 : ∀ i : Fin n, -(2 * Real.pi * (μ i * (z i).im)) ≤ 2 * Real.pi * (|μ i| * ‖z i‖) := fun i ↦ by
          have him : |(z i).im| ≤ ‖z i‖ := Complex.abs_im_le_norm (z i)
          have hstep : -(μ i * (z i).im) ≤ |μ i| * ‖z i‖ := by
            calc -(μ i * (z i).im) ≤ |μ i * (z i).im| := neg_le_abs _
              _ = |μ i| * |(z i).im| := abs_mul _ _
              _ ≤ |μ i| * ‖z i‖ := mul_le_mul_of_nonneg_left him (abs_nonneg _)
          nlinarith [Real.pi_pos]
        have hs1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h1 i
        have hs2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ h2 i
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hs1 hs2
        have hsplit : -(2 * Real.pi * ∑ i : Fin n, ((v i : ℝ) + μ i) * (z i).im) =
            (∑ i : Fin n, -((v i : ℝ) * (2 * Real.pi * (z i).im))) +
            (∑ i : Fin n, -(2 * Real.pi * (μ i * (z i).im))) := by
          simp only [← Finset.sum_add_distrib, Finset.mul_sum]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsplit]
        linarith
      have hA_pos : 0 < A := by positivity
      nlinarith [hq_lb, hvmu, hlin_ub, hA_pos, hα_pos]
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
      ((summable_prod_exp_neg_sq hc_pos).mul_left K)
  have hshift : ∀ v₀ : Fin n → ℤ,
      (∑' v : Fin n → ℤ, term (fun i ↦ μ i + (v₀ i : ℝ)) z v) =
      ∑' v : Fin n → ℤ, term μ z v := fun v₀ ↦ by
    rw [← (Equiv.addRight v₀).tsum_eq (term μ z)]
    refine tsum_congr fun v ↦ ?_
    simp only [term, Equiv.coe_addRight, Pi.add_apply, Int.cast_add]
    congr 2
    · simp only [qform]; congr 1; congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  have hqper : ∀ u : Fin n → ℝ, (∀ i : Fin n, ∃ k : ℤ, u i = (k : ℝ)) →
      (∑' v : Fin n → ℤ, term μ (fun i ↦ z i + (u i : ℂ)) v) =
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin n, ((μ i * u i : ℝ) : ℂ)) *
          ∑' v : Fin n → ℤ, term μ z v := fun u hu ↦ by
    rw [← tsum_mul_left]
    refine tsum_congr fun v ↦ ?_
    simp only [term, ← Complex.exp_add]
    have hvu : Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin n, ((v i : ℝ) * u i : ℝ)) = 1 := by
      have hint : ∃ m : ℤ, ∑ i : Fin n, ((v i : ℝ) * u i : ℝ) = (m : ℝ) := by
        choose k hk using hu
        refine ⟨∑ i : Fin n, v i * k i, ?_⟩
        push_cast
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hk i]
      obtain ⟨m, hm⟩ := hint
      rw [show (∑ i : Fin n, ((v i : ℝ) * u i : ℝ)) = (m : ℝ) from hm]
      rw [show 2 * ↑Real.pi * Complex.I * ((m : ℝ) : ℂ) = (m : ℤ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
      rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    have hsplit : Real.pi * Complex.I * (τ : ℂ) * (qform (fun i ↦ (v i : ℝ) + μ i) : ℂ) +
        2 * Real.pi * Complex.I * ∑ i : Fin n, (((v i : ℝ) + μ i : ℝ) : ℂ) * (z i + (u i : ℂ)) =
        (2 * Real.pi * Complex.I * ∑ i : Fin n, ((v i : ℝ) * u i : ℝ)) +
        ((2 * Real.pi * Complex.I * ∑ i : Fin n, ((μ i * u i : ℝ) : ℂ)) +
          (Real.pi * Complex.I * (τ : ℂ) * (qform (fun i ↦ (v i : ℝ) + μ i) : ℂ) +
            2 * Real.pi * Complex.I * ∑ i : Fin n, (((v i : ℝ) + μ i : ℝ) : ℂ) * z i)) := by
      have hs : ∑ i : Fin n, (((v i : ℝ) + μ i : ℝ) : ℂ) * (z i + (u i : ℂ)) =
          (∑ i : Fin n, (((v i : ℝ) * u i : ℝ) : ℂ)) +
          (∑ i : Fin n, ((μ i * u i : ℝ) : ℂ)) +
          (∑ i : Fin n, (((v i : ℝ) + μ i : ℝ) : ℂ) * z i) := by
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
      rw [hs]; push_cast; ring
    rw [hsplit, Complex.exp_add, hvu, one_mul]
  have hneg : (∑' v : Fin n → ℤ, term (fun i ↦ -μ i) (fun i ↦ -z i) v) =
      ∑' v : Fin n → ℤ, term μ z v := by
    rw [← (Equiv.neg (Fin n → ℤ)).tsum_eq (term μ z)]
    refine tsum_congr fun v ↦ ?_
    simp only [term, Equiv.neg_apply, Pi.neg_apply, Int.cast_neg]
    have hq_even : qform (fun i ↦ -(v i : ℝ) + μ i) = qform (fun i ↦ (v i : ℝ) + -μ i) := by
      simp only [qform]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hq_even]
    congr 2
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  exact ⟨hsum, hshift, hqper, hneg⟩
