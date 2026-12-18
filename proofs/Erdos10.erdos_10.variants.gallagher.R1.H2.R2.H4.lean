import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R2
import Mathlib

/- Step Erdos10.erdos_10.variants.gallagher.R1.H2.R2.H4 (Erdős 10, Gallagher variant), Lean 4 / Mathlib.
H4: major-arc mean square ⇒ second-moment estimate (Vaughan minor arcs, Selberg-Romanov mean square, Parseval and the choice of weights).
The modules of the Gallagher development are concatenated below in dependency order, restricted to
the declarations this step uses; each sits in its own section.
-/

section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
namespace Gallagher
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _
lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma eC_neg (x : ℝ) : eC (-x) = star (eC x) := by
  unfold eC
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
lemma eC_int (m : ℤ) : eC (m : ℝ) = 1 := by
  unfold eC
  have h : 2 * Real.pi * Complex.I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]
lemma eC_re (x : ℝ) : (eC x).re = Real.cos (2 * Real.pi * x) := by
  unfold eC
  have h : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]
lemma eC_zero : eC 0 = 1 := by
  simpa using eC_int 0
noncomputable def Gsum (L : ℕ) (α : ℝ) : ℂ :=
  ∑ ν ∈ Finset.Icc 1 L, eC (((2 ^ ν : ℕ) : ℝ) * α)
def tupleSum {k L : ℕ} (v : Fin k → Fin L) : ℕ :=
  ∑ i : Fin k, 2 ^ ((v i : ℕ) + 1)
def rkk (k L : ℕ) (n : ℤ) : ℕ :=
  ((Finset.univ : Finset ((Fin k → Fin L) × (Fin k → Fin L))).filter
    (fun p => (tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) = n)).card
lemma Gsum_eq_fin (L : ℕ) (α : ℝ) :
    Gsum L α = ∑ i : Fin L, eC (((2 ^ ((i : ℕ) + 1) : ℕ) : ℝ) * α) := by
  unfold Gsum
  symm
  refine Finset.sum_nbij (fun i : Fin L => (i : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩
  · intro i _ j _ h
    dsimp only at h
    exact Fin.ext (by omega)
  · intro ν hν
    have h1 := (Finset.mem_Icc.mp (Finset.mem_coe.mp hν)).1
    have h2 := (Finset.mem_Icc.mp (Finset.mem_coe.mp hν)).2
    exact ⟨⟨ν - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp; omega⟩
  · intro i _
    rfl
lemma Gsum_pow_eq (k L : ℕ) (α : ℝ) :
    (Gsum L α) ^ k = ∑ v : Fin k → Fin L, eC ((tupleSum v : ℝ) * α) := by
  rw [Gsum_eq_fin, Fintype.sum_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold tupleSum
  have hprod : ∀ s : Finset (Fin k),
      ∏ i ∈ s, eC (((2 ^ ((v i : ℕ) + 1) : ℕ) : ℝ) * α) =
        eC (((∑ i ∈ s, 2 ^ ((v i : ℕ) + 1) : ℕ) : ℝ) * α) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [eC_zero]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ih, Finset.sum_insert ha]
      push_cast
      rw [add_mul, eC_add]
  exact hprod Finset.univ
lemma tupleSum_le {k L : ℕ} (v : Fin k → Fin L) : tupleSum v ≤ k * 2 ^ L := by
  unfold tupleSum
  calc ∑ i : Fin k, 2 ^ ((v i : ℕ) + 1)
      ≤ ∑ _i : Fin k, 2 ^ L := by
        refine Finset.sum_le_sum fun i _ => Nat.pow_le_pow_right (by norm_num) (v i).isLt
    _ = k * 2 ^ L := by simp
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|
lemma distInt_le_abs_sub_int (x : ℝ) (m : ℤ) : distInt x ≤ |x - (m : ℝ)| := by
  unfold distInt
  by_cases hm : m = round x
  · rw [hm]
  · have hge1 : (1 : ℝ) ≤ |(m : ℝ) - (round x : ℝ)| := by
      have : (1 : ℤ) ≤ |m - round x| := by rw [le_abs]; omega
      exact_mod_cast this
    have htri : |(m : ℝ) - (round x : ℝ)| ≤ |x - (m : ℝ)| + |x - (round x : ℝ)| := by
      have : (m : ℝ) - (round x : ℝ) = (x - (round x : ℝ)) - (x - (m : ℝ)) := by ring
      rw [this]
      linarith [abs_sub (x - (round x : ℝ)) (x - (m : ℝ))]
    linarith [abs_sub_round x]
lemma distInt_add_int (x : ℝ) (m : ℤ) : distInt (x + m) = distInt x := by
  unfold distInt
  have hr : round (x + (m : ℝ)) = round x + m := round_add_intCast x m
  rw [hr]
  push_cast
  ring_nf
lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  refine le_antisymm ?_ ?_
  · calc distInt (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := distInt_le_abs_sub_int (-x) (-round x)
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distInt x := by rw [abs_neg]; rfl
  · calc distInt x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := distInt_le_abs_sub_int x (-round (-x))
      _ = |-((-x) - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distInt (-x) := by rw [abs_neg]; rfl
lemma distInt_add_le (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  calc distInt (x + y) ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| :=
        distInt_le_abs_sub_int (x + y) (round x + round y)
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _
lemma distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  rw [sub_eq_add_neg]
  exact (distInt_add_le x (-y)).trans_eq (by rw [distInt_neg])
lemma one_sub_cos_ge_eight_distInt_sq (x : ℝ) :
    8 * (distInt x) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * x) := by
  set u : ℝ := x - (round x : ℝ) with hu_def
  have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * u) := by
    have hx : 2 * Real.pi * x = 2 * Real.pi * u + (round x : ℤ) * (2 * Real.pi) := by
      dsimp [u]; ring
    rw [hx, Real.cos_add_int_mul_two_pi]
  rw [hcos]
  have htrig : 1 - Real.cos (2 * Real.pi * u) = 2 * (Real.sin (Real.pi * |u|)) ^ 2 := by
    have h1 : Real.cos (2 * Real.pi * u) = Real.cos (2 * (Real.pi * |u|)) := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h]; ring_nf
      · rw [abs_of_neg h, show 2 * (Real.pi * -u) = -(2 * Real.pi * u) by ring, Real.cos_neg]
    rw [h1, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi * |u|)]
  rw [htrig]
  have hu0 : 0 ≤ Real.pi * |u| := mul_nonneg Real.pi_pos.le (abs_nonneg u)
  have hu_le : Real.pi * |u| ≤ Real.pi / 2 := by
    have hhalf : |u| ≤ 1 / 2 := abs_sub_round x
    nlinarith [Real.pi_pos]
  have hsin : 2 * |u| ≤ Real.sin (Real.pi * |u|) := by
    have h := Real.mul_le_sin hu0 hu_le
    have heq : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp
    linarith
  have hsq : (2 * |u|) ^ 2 ≤ (Real.sin (Real.pi * |u|)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  have hdu : distInt x = |u| := rfl
  rw [hdu]
  nlinarith
lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - Real.cos (2 * Real.pi * x) := by
  linarith [Real.cos_le_one (2 * Real.pi * x)]
def bitAt (L d m : ℕ) : ℕ := (d / 2 ^ (L + 1 - m)) % 2
def transitions (L d : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (L - 1)).filter (fun ν => bitAt L d (ν + 1) ≠ bitAt L d (ν + 2))
lemma distInt_ge_quarter_of_bit_transition {L d ν : ℕ} {α : ℝ}
    (hν1 : 1 ≤ ν) (hνL : ν ≤ L - 1)
    (hlo : (d : ℝ) / (2 ^ (L + 1) : ℝ) ≤ α)
    (hhi : α < ((d + 1 : ℕ) : ℝ) / (2 ^ (L + 1) : ℝ))
    (htr : bitAt L d (ν + 1) ≠ bitAt L d (ν + 2)) :
    (1 / 4 : ℝ) ≤ distInt (((2 ^ ν : ℕ) : ℝ) * α) := by
  set k : ℕ := L - ν - 1 with hk_def
  have hLk : L + 1 = ν + (k + 2) := by omega
  have hL1 : L + 1 - (ν + 1) = k + 1 := by omega
  have hL2 : L + 1 - (ν + 2) = k := by omega
  set q : ℕ := d / 2 ^ (k + 2)
  set r : ℕ := d % 2 ^ (k + 2)
  have hd_eq : d = 2 ^ (k + 2) * q + r := (Nat.div_add_mod d (2 ^ (k + 2))).symm
  have hr_lt : r < 2 ^ (k + 2) := Nat.mod_lt d (by positivity)
  have hb1 : bitAt L d (ν + 1) = r / 2 ^ (k + 1) := by
    unfold bitAt
    rw [hL1, hd_eq, show 2 ^ (k + 2) * q + r = r + 2 ^ (k + 1) * (2 * q) by rw [pow_succ]; ring]
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    have hlt2 : r / 2 ^ (k + 1) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ, mul_comm] using hr_lt
    exact Nat.mod_eq_of_lt hlt2
  have hb2 : bitAt L d (ν + 2) = (r / 2 ^ k) % 2 := by
    unfold bitAt
    rw [hL2, hd_eq, show 2 ^ (k + 2) * q + r = r + 2 ^ k * (4 * q) by
      rw [pow_succ, pow_succ]; ring]
    rw [Nat.add_mul_div_left _ _ (by positivity)]
    have h4 : (r / 2 ^ k + 4 * q) % 2 = (r / 2 ^ k) % 2 := by
      rw [show 4 * q = 2 * (2 * q) by ring, Nat.add_mul_mod_self_left]
    exact h4
  set b1 : ℕ := r / 2 ^ (k + 1)
  set b2 : ℕ := (r / 2 ^ k) % 2
  have hb1_lt : b1 < 2 := by
    dsimp [b1]
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    simpa [pow_succ, mul_comm] using hr_lt
  have hb2_lt : b2 < 2 := Nat.mod_lt _ (by norm_num)
  have hr_div_eq : r / 2 ^ k = 2 * b1 + b2 := by
    have h1 : b1 = (r / 2 ^ k) / 2 := by
      dsimp [b1]; rw [pow_succ, Nat.div_div_eq_div_mul]
    have h2 := (Nat.div_add_mod (r / 2 ^ k) 2).symm
    omega
  have hr_bounds : (2 * b1 + b2) * 2 ^ k ≤ r ∧ r + 1 ≤ (2 * b1 + b2 + 1) * 2 ^ k := by
    have h1 := Nat.div_add_mod r (2 ^ k)
    have h2 := Nat.mod_lt r (show 0 < 2 ^ k by positivity)
    rw [hr_div_eq, mul_comm] at h1
    constructor
    · omega
    · rw [add_mul, one_mul]; omega
  have h2pow_pos : (0 : ℝ) < (2 ^ (k + 2) : ℝ) := by positivity
  have ht_lo : (q : ℝ) + (r : ℝ) / (2 ^ (k + 2) : ℝ) ≤ ((2 ^ ν : ℕ) : ℝ) * α := by
    have hmul := mul_le_mul_of_nonneg_left hlo (show (0 : ℝ) ≤ (2 ^ ν : ℕ) by positivity)
    refine le_trans ?_ hmul
    rw [hLk, pow_add]
    have hd_r : (d : ℝ) = (2 ^ (k + 2) : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hd_eq
    rw [hd_r]
    have h2v : (2 : ℝ) ^ ν ≠ 0 := by positivity
    have h2k2 : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
    push_cast
    field_simp [h2v, h2k2]
    ring_nf
    exact le_rfl
  have ht_hi : ((2 ^ ν : ℕ) : ℝ) * α < (q : ℝ) + ((r + 1 : ℕ) : ℝ) / (2 ^ (k + 2) : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hhi (show (0 : ℝ) < (2 ^ ν : ℕ) by positivity)
    refine lt_of_lt_of_le hmul ?_
    rw [hLk, pow_add]
    have hd_r : ((d + 1 : ℕ) : ℝ) = (2 ^ (k + 2) : ℝ) * (q : ℝ) + ((r + 1 : ℕ) : ℝ) := by
      have : d + 1 = 2 ^ (k + 2) * q + (r + 1) := by omega
      exact_mod_cast this
    rw [hd_r]
    have h2v : (2 : ℝ) ^ ν ≠ 0 := by positivity
    have h2k2 : (2 : ℝ) ^ (k + 2) ≠ 0 := by positivity
    push_cast
    field_simp [h2v, h2k2]
    ring_nf
    exact le_rfl
  have hne : b1 ≠ b2 := by rwa [← hb1, ← hb2]
  have hr_lo_r : ((2 * b1 + b2 : ℕ) : ℝ) * (2 ^ k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_bounds.1
  have hr_hi_r : ((r + 1 : ℕ) : ℝ) ≤ ((2 * b1 + b2 + 1 : ℕ) : ℝ) * (2 ^ k : ℝ) := by
    exact_mod_cast hr_bounds.2
  have h2k_eq : (2 ^ (k + 2) : ℝ) = 4 * (2 ^ k : ℝ) := by rw [pow_add]; ring
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hfrac_bounds : (1 / 4 : ℝ) ≤ ((2 ^ ν : ℕ) : ℝ) * α - (q : ℝ) ∧
      ((2 ^ ν : ℕ) : ℝ) * α - (q : ℝ) ≤ 3 / 4 := by
    have hcases : (b1 = 0 ∧ b2 = 1) ∨ (b1 = 1 ∧ b2 = 0) := by omega
    rcases hcases with ⟨hb10, hb21⟩ | ⟨hb11, hb20⟩
    · rw [hb10, hb21] at hr_lo_r hr_hi_r
      have h1 : (1 / 4 : ℝ) ≤ (r : ℝ) / (2 ^ (k + 2) : ℝ) := by
        rw [h2k_eq, le_div_iff₀ (by positivity)]
        norm_num at hr_lo_r; linarith
      have h2 : ((r + 1 : ℕ) : ℝ) / (2 ^ (k + 2) : ℝ) ≤ 1 / 2 := by
        rw [h2k_eq, div_le_iff₀ (by positivity)]
        push_cast; norm_num at hr_hi_r; linarith
      constructor <;> linarith
    · rw [hb11, hb20] at hr_lo_r hr_hi_r
      have h1 : (1 / 2 : ℝ) ≤ (r : ℝ) / (2 ^ (k + 2) : ℝ) := by
        rw [h2k_eq, le_div_iff₀ (by positivity)]
        norm_num at hr_lo_r; linarith
      have h2 : ((r + 1 : ℕ) : ℝ) / (2 ^ (k + 2) : ℝ) ≤ 3 / 4 := by
        rw [h2k_eq, div_le_iff₀ (by positivity)]
        push_cast; norm_num at hr_hi_r; linarith
      constructor <;> linarith
  set f : ℝ := ((2 ^ ν : ℕ) : ℝ) * α - (q : ℝ)
  have hdf : distInt (((2 ^ ν : ℕ) : ℝ) * α) = distInt f := by
    have hfeq : ((2 ^ ν : ℕ) : ℝ) * α = f + ((q : ℤ) : ℝ) := by dsimp [f]; push_cast; ring
    rw [hfeq, distInt_add_int]
  rw [hdf]
  unfold distInt
  set m : ℤ := round f
  rcases le_or_gt m 0 with hm | hm
  · have hm_r : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    have : 1 / 4 ≤ f - (m : ℝ) := by linarith [hfrac_bounds.1]
    exact le_trans this (le_abs_self _)
  · have hm1 : (1 : ℤ) ≤ m := hm
    have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have : 1 / 4 ≤ (m : ℝ) - f := by linarith [hfrac_bounds.2]
    exact le_trans this (by rw [abs_sub_comm]; exact le_abs_self _)
lemma bitAt_inj {L d1 d2 : ℕ} (hd1 : d1 < 2 ^ (L + 1)) (hd2 : d2 < 2 ^ (L + 1))
    (hbits : ∀ m, 1 ≤ m → m ≤ L + 1 → bitAt L d1 m = bitAt L d2 m) : d1 = d2 := by
  have hgen : ∀ k, k ≤ L + 1 → d1 / 2 ^ (L + 1 - k) = d2 / 2 ^ (L + 1 - k) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.sub_zero]
      rw [Nat.div_eq_of_lt hd1, Nat.div_eq_of_lt hd2]
    | succ k ih =>
      have hk' : k ≤ L + 1 := Nat.le_of_succ_le hk
      have hprev := ih hk'
      have hbit := hbits (k + 1) (Nat.succ_pos k) hk
      unfold bitAt at hbit
      have hpow : L + 1 - k = (L + 1 - (k + 1)) + 1 := by omega
      rw [hpow, pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hprev
      have hdiv1 := Nat.div_add_mod (d1 / 2 ^ (L + 1 - (k + 1))) 2
      have hdiv2 := Nat.div_add_mod (d2 / 2 ^ (L + 1 - (k + 1))) 2
      omega
  have hfinal := hgen (L + 1) le_rfl
  simpa using hfinal
lemma card_transitions_le (L M : ℕ) :
    ((Finset.range (2 ^ (L + 1))).filter (fun d => (transitions L d).card ≤ M)).card ≤
      4 * ∑ m ∈ Finset.range (M + 1), (L - 1).choose m := by
  set S := (Finset.range (2 ^ (L + 1))).filter (fun d => (transitions L d).card ≤ M)
  set T := (Finset.range 2) ×ˢ ((Finset.range 2) ×ˢ
    ((Finset.Icc 1 (L - 1)).powerset.filter (fun A => A.card ≤ M)))
  have hcard : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn
      (fun d => (bitAt L d 1, bitAt L d 2, transitions L d)) ?_ ?_
    · intro d hd
      have htr : (transitions L d).card ≤ M := (Finset.mem_filter.mp hd).2
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), htr⟩
    · intro d1 hd1 d2 hd2 heq
      have h1 : d1 < 2 ^ (L + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hd1).1
      have h2 : d2 < 2 ^ (L + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hd2).1
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hb1, hb2, htr⟩ := heq
      apply bitAt_inj h1 h2
      intro m hm1 hmL
      induction m with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; exact hb1
        by_cases hk1 : k = 1
        · subst hk1; exact hb2
        have hprev := ih (by omega) (by omega)
        have hν : k - 1 ∈ Finset.Icc 1 (L - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hiff : (k - 1 ∈ transitions L d1) ↔ (k - 1 ∈ transitions L d2) := by rw [htr]
        unfold transitions at hiff
        simp only [Finset.mem_filter, hν, true_and] at hiff
        have he1 : k - 1 + 1 = k := by omega
        have he2 : k - 1 + 2 = k + 1 := by omega
        rw [he1, he2] at hiff
        have hlt1 : bitAt L d1 (k + 1) < 2 := Nat.mod_lt _ (by norm_num)
        have hlt2 : bitAt L d2 (k + 1) < 2 := Nat.mod_lt _ (by norm_num)
        have hltk : bitAt L d1 k < 2 := Nat.mod_lt _ (by norm_num)
        rw [hprev] at hiff
        by_cases hneq : bitAt L d2 k ≠ bitAt L d1 (k + 1)
        · have hneq2 := hiff.mp hneq; omega
        · push Not at hneq
          have heq2 : ¬ (bitAt L d2 k ≠ bitAt L d2 (k + 1)) := fun h => by
            have := hiff.mpr h; exact this hneq
          push Not at heq2; omega
  refine hcard.trans ?_
  have hTcard : T.card = 4 * ((Finset.Icc 1 (L - 1)).powerset.filter (fun A => A.card ≤ M)).card := by
    simp only [T, Finset.card_product, Finset.card_range]
    ring
  rw [hTcard]
  have hpow : ((Finset.Icc 1 (L - 1)).powerset.filter (fun A => A.card ≤ M)).card =
      ∑ m ∈ Finset.range (M + 1), (L - 1).choose m := by
    have hsplit : (Finset.Icc 1 (L - 1)).powerset.filter (fun A => A.card ≤ M) =
        (Finset.range (M + 1)).biUnion (fun m => (Finset.Icc 1 (L - 1)).powersetCard m) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
      constructor
      · intro ⟨hsub, hle⟩; exact ⟨A.card, hle, hsub, rfl⟩
      · rintro ⟨m, hm, hsub, rfl⟩; exact ⟨hsub, hm⟩
    rw [hsplit, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.card_powersetCard, Nat.card_Icc]
      have : L - 1 + 1 - 1 = L - 1 := by omega
      rw [this]
    · intro m1 _ m2 _ hne
      change Disjoint ((Finset.Icc 1 (L - 1)).powersetCard m1) ((Finset.Icc 1 (L - 1)).powersetCard m2)
      rw [Finset.disjoint_left]
      intro A h1 h2
      exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  rw [hpow]
lemma sum_choose_le_exp {n M : ℕ} (hM1 : 1 ≤ M) (hMn : M ≤ n) :
    (∑ m ∈ Finset.range (M + 1), (n.choose m : ℝ)) ≤ (Real.exp 1 * (n : ℝ) / (M : ℝ)) ^ M := by
  set x : ℝ := (M : ℝ) / (n : ℝ) with hx_def
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hM1 hMn)
  have hxpos : 0 < x := div_pos hMpos hnpos
  have hxle : x ≤ 1 := (div_le_one hnpos).mpr (by exact_mod_cast hMn)
  have h1 : x ^ M * (∑ m ∈ Finset.range (M + 1), (n.choose m : ℝ)) ≤ (1 + x) ^ n := by
    rw [Finset.mul_sum]
    have hpow : (1 + x) ^ n = ∑ m ∈ Finset.range (n + 1), x ^ m * 1 ^ (n - m) * (n.choose m : ℝ) := by
      rw [add_comm, add_pow]
    rw [hpow]
    calc ∑ m ∈ Finset.range (M + 1), x ^ M * (n.choose m : ℝ)
        ≤ ∑ m ∈ Finset.range (M + 1), x ^ m * 1 ^ (n - m) * (n.choose m : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [one_pow, mul_one]
          have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hxpos.le hxle hmM)
            (Nat.cast_nonneg _)
      _ ≤ ∑ m ∈ Finset.range (n + 1), x ^ m * 1 ^ (n - m) * (n.choose m : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hMn)) ?_
          intro m _ _; positivity
  have h2 : (1 + x) ^ n ≤ Real.exp (M : ℝ) := by
    have h1x : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc (1 + x) ^ n ≤ (Real.exp x) ^ n := pow_le_pow_left₀ (by positivity) h1x n
      _ = Real.exp ((n : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (M : ℝ) := by
        congr 1; dsimp [x]; field_simp
  have h3 : x ^ M * (∑ m ∈ Finset.range (M + 1), (n.choose m : ℝ)) ≤ Real.exp (M : ℝ) :=
    h1.trans h2
  have h4 : (Real.exp 1 * (n : ℝ) / (M : ℝ)) ^ M = Real.exp (M : ℝ) / x ^ M := by
    rw [show Real.exp 1 * (n : ℝ) / (M : ℝ) = Real.exp 1 / x by dsimp [x]; field_simp]
    rw [div_pow, ← Real.exp_nat_mul, mul_one]
  rw [h4, le_div_iff₀ (pow_pos hxpos M)]
  linarith
lemma bad_indices_of_Gsum_large {L : ℕ} {α η : ℝ} (hL : 2 ≤ L)
    (hG : (1 - η) * (L : ℝ) ≤ ‖Gsum L α‖) :
    ((Finset.Icc 1 (L - 1)).filter (fun ν => (1 / 4 : ℝ) ≤ distInt (((2 ^ ν : ℕ) : ℝ) * α))).card ≤
      ⌊16 * η * (L : ℝ)⌋₊ := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  by_cases hG0 : Gsum L α = 0
  · rw [hG0, norm_zero] at hG
    have hη1 : 1 ≤ η := by nlinarith
    have hcard : ((Finset.Icc 1 (L - 1)).filter
        (fun ν => (1 / 4 : ℝ) ≤ distInt (((2 ^ ν : ℕ) : ℝ) * α))).card ≤ L := by
      calc _ ≤ (Finset.Icc 1 (L - 1)).card := Finset.card_filter_le _ _
        _ = L - 1 := by rw [Nat.card_Icc]; omega
        _ ≤ L := Nat.sub_le L 1
    exact Nat.le_floor (by
      have hcr : (((Finset.Icc 1 (L - 1)).filter
          (fun ν => (1 / 4 : ℝ) ≤ distInt (((2 ^ ν : ℕ) : ℝ) * α))).card : ℝ) ≤ L := by
        exact_mod_cast hcard
      nlinarith)
  set φ : ℝ := (Gsum L α).arg / (2 * Real.pi) with hφ_def
  have hrot : (Gsum L α * eC (-φ)).re = ‖Gsum L α‖ := by
    have harg : eC (-φ) = Complex.exp (-(Gsum L α).arg * Complex.I) := by
      unfold eC
      congr 1
      dsimp [φ]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      push_cast
      field_simp
    rw [harg]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (Gsum L α)
    have hmul : Gsum L α * Complex.exp (-(Gsum L α).arg * Complex.I) = (‖Gsum L α‖ : ℂ) := by
      calc Gsum L α * Complex.exp (-(Gsum L α).arg * Complex.I)
          = ((‖Gsum L α‖ : ℂ) * Complex.exp (((Gsum L α).arg : ℂ) * Complex.I)) *
              Complex.exp (-(Gsum L α).arg * Complex.I) := by rw [hpolar]
        _ = (‖Gsum L α‖ : ℂ) * Complex.exp (((Gsum L α).arg : ℂ) * Complex.I +
              -((Gsum L α).arg : ℂ) * Complex.I) := by rw [mul_assoc, ← Complex.exp_add]
        _ = (‖Gsum L α‖ : ℂ) := by
            rw [show ((Gsum L α).arg : ℂ) * Complex.I + -((Gsum L α).arg : ℂ) * Complex.I = 0 by ring,
              Complex.exp_zero, mul_one]
    rw [hmul, Complex.ofReal_re]
  have hsum_cos : ∑ ν ∈ Finset.Icc 1 L, (1 - Real.cos (2 * Real.pi * (((2 ^ ν : ℕ) : ℝ) * α - φ))) ≤
      η * (L : ℝ) := by
    have hre : (Gsum L α * eC (-φ)).re =
        ∑ ν ∈ Finset.Icc 1 L, Real.cos (2 * Real.pi * (((2 ^ ν : ℕ) : ℝ) * α - φ)) := by
      unfold Gsum
      rw [Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [← eC_add, ← sub_eq_add_neg, eC_re]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show L + 1 - 1 = L by omega, nsmul_eq_mul, mul_one, ← hre, hrot]
    linarith
  set B := (Finset.Icc 1 L).filter (fun ν => (1 / 8 : ℝ) ≤ distInt (((2 ^ ν : ℕ) : ℝ) * α - φ))
  have hB : (B.card : ℝ) ≤ 8 * η * (L : ℝ) := by
    have hlow : (B.card : ℝ) * (1 / 8 : ℝ) ≤
        ∑ ν ∈ B, (1 - Real.cos (2 * Real.pi * (((2 ^ ν : ℕ) : ℝ) * α - φ))) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun ν hν => ?_
      have hd := (Finset.mem_filter.mp hν).2
      have hsq : (1 / 8 : ℝ) ^ 2 ≤ (distInt (((2 ^ ν : ℕ) : ℝ) * α - φ)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hd 2
      linarith [one_sub_cos_ge_eight_distInt_sq (((2 ^ ν : ℕ) : ℝ) * α - φ)]
    have hsub : ∑ ν ∈ B, (1 - Real.cos (2 * Real.pi * (((2 ^ ν : ℕ) : ℝ) * α - φ))) ≤
        ∑ ν ∈ Finset.Icc 1 L, (1 - Real.cos (2 * Real.pi * (((2 ^ ν : ℕ) : ℝ) * α - φ))) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ν _ _ => one_sub_cos_nonneg _)
    linarith
  set Bad := (Finset.Icc 1 (L - 1)).filter
    (fun ν => (1 / 4 : ℝ) ≤ distInt (((2 ^ ν : ℕ) : ℝ) * α))
  have hBad_sub : Bad ⊆ B ∪ B.image (· - 1) := by
    intro ν hν
    obtain ⟨hνI, hdist⟩ := Finset.mem_filter.mp hν
    have hν1 := (Finset.mem_Icc.mp hνI).1
    have hνL := (Finset.mem_Icc.mp hνI).2
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    have h1 : ν ∉ B := hnot.1
    have h2 : ν + 1 ∉ B := by
      intro hmem
      exact hnot.2 (Finset.mem_image.mpr ⟨ν + 1, hmem, by omega⟩)
    have hlt1 : distInt (((2 ^ ν : ℕ) : ℝ) * α - φ) < 1 / 8 := by
      by_contra hge; push Not at hge
      exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hν1, by omega⟩, hge⟩)
    have hlt2 : distInt (((2 ^ (ν + 1) : ℕ) : ℝ) * α - φ) < 1 / 8 := by
      by_contra hge; push Not at hge
      exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hge⟩)
    have hdiff : ((2 ^ ν : ℕ) : ℝ) * α =
        (((2 ^ (ν + 1) : ℕ) : ℝ) * α - φ) - (((2 ^ ν : ℕ) : ℝ) * α - φ) := by
      rw [pow_succ]; push_cast; ring
    have htri := distInt_sub_le (((2 ^ (ν + 1) : ℕ) : ℝ) * α - φ) (((2 ^ ν : ℕ) : ℝ) * α - φ)
    rw [← hdiff] at htri
    linarith
  have hBad_card : Bad.card ≤ 2 * B.card := by
    calc Bad.card ≤ (B ∪ B.image (· - 1)).card := Finset.card_le_card hBad_sub
      _ ≤ B.card + (B.image (· - 1)).card := Finset.card_union_le _ _
      _ ≤ B.card + B.card := Nat.add_le_add_left Finset.card_image_le _
      _ = 2 * B.card := by ring
  refine Nat.le_floor ?_
  have hcr : (Bad.card : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hBad_card
  linarith
theorem measure_Gsum_large {L : ℕ} {η : ℝ} (hL : 2 ≤ L) (hη0 : 0 < η) (hη : η ≤ 1 / 64) :
    (volume ({α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - η) * (L : ℝ) ≤ ‖Gsum L α‖})).toReal ≤
      2 * (2 : ℝ) ^ (-(L : ℤ)) * Real.exp (32 * η * Real.log (Real.exp 1 / η) * (L : ℝ)) := by
  set M : ℕ := ⌊16 * η * (L : ℝ)⌋₊ with hM_def
  set S : Finset ℕ := (Finset.range (2 ^ (L + 1))).filter (fun d => (transitions L d).card ≤ M)
  set E : Set ℝ := {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - η) * (L : ℝ) ≤ ‖Gsum L α‖}
  have hcover : E ⊆ ({1} : Set ℝ) ∪ ⋃ d ∈ S, Set.Ico ((d : ℝ) / 2 ^ (L + 1)) (((d + 1 : ℕ) : ℝ) / 2 ^ (L + 1)) := by
    intro α ⟨hαI, hG⟩
    rcases eq_or_lt_of_le hαI.2 with rfl | hα1
    · exact Or.inl rfl
    · right
      set d : ℕ := ⌊α * (2 ^ (L + 1) : ℝ)⌋₊ with hd_def
      have h2pos : (0 : ℝ) < 2 ^ (L + 1) := by positivity
      have hd_lo : (d : ℝ) / 2 ^ (L + 1) ≤ α := by
        rw [div_le_iff₀ h2pos]
        exact Nat.floor_le (mul_nonneg hαI.1 h2pos.le)
      have hd_hi : α < ((d + 1 : ℕ) : ℝ) / 2 ^ (L + 1) := by
        rw [lt_div_iff₀ h2pos]
        push_cast
        exact Nat.lt_floor_add_one _
      have hd_lt : d < 2 ^ (L + 1) := by
        have hmul : α * (2 ^ (L + 1) : ℝ) < ((2 ^ (L + 1) : ℕ) : ℝ) := by
          push_cast; nlinarith
        exact (Nat.floor_lt (mul_nonneg hαI.1 h2pos.le)).mpr hmul
      have hd_mem : d ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd_lt, ?_⟩
        have htr_sub : transitions L d ⊆
            (Finset.Icc 1 (L - 1)).filter (fun ν => (1 / 4 : ℝ) ≤ distInt (((2 ^ ν : ℕ) : ℝ) * α)) := by
          intro ν hν
          obtain ⟨hνI, htr⟩ := Finset.mem_filter.mp hν
          refine Finset.mem_filter.mpr ⟨hνI, ?_⟩
          exact distInt_ge_quarter_of_bit_transition (Finset.mem_Icc.mp hνI).1
            (Finset.mem_Icc.mp hνI).2 hd_lo hd_hi htr
        exact (Finset.card_le_card htr_sub).trans (bad_indices_of_Gsum_large hL hG)
      exact Set.mem_biUnion hd_mem ⟨hd_lo, hd_hi⟩
  have hvol_le : volume E ≤ ∑ d ∈ S, volume (Set.Ico ((d : ℝ) / 2 ^ (L + 1)) (((d + 1 : ℕ) : ℝ) / 2 ^ (L + 1))) := by
    calc volume E ≤ volume (({1} : Set ℝ) ∪
          ⋃ d ∈ S, Set.Ico ((d : ℝ) / 2 ^ (L + 1)) (((d + 1 : ℕ) : ℝ) / 2 ^ (L + 1))) :=
        measure_mono hcover
      _ ≤ volume ({1} : Set ℝ) +
          volume (⋃ d ∈ S, Set.Ico ((d : ℝ) / 2 ^ (L + 1)) (((d + 1 : ℕ) : ℝ) / 2 ^ (L + 1))) :=
        measure_union_le _ _
      _ = volume (⋃ d ∈ S, Set.Ico ((d : ℝ) / 2 ^ (L + 1)) (((d + 1 : ℕ) : ℝ) / 2 ^ (L + 1))) := by
        simp
      _ ≤ ∑ d ∈ S, volume (Set.Ico ((d : ℝ) / 2 ^ (L + 1)) (((d + 1 : ℕ) : ℝ) / 2 ^ (L + 1))) :=
        measure_biUnion_finset_le S _
  have hvol_each : ∀ d ∈ S,
      volume (Set.Ico ((d : ℝ) / 2 ^ (L + 1)) (((d + 1 : ℕ) : ℝ) / 2 ^ (L + 1))) =
        ENNReal.ofReal ((2 : ℝ) ^ (-(L + 1 : ℤ))) := by
    intro d _
    rw [Real.volume_Ico]
    congr 1
    push_cast
    rw [show ((d : ℝ) + 1) / 2 ^ (L + 1) - (d : ℝ) / 2 ^ (L + 1) = 1 / 2 ^ (L + 1) by ring]
    rw [show (-(L + 1 : ℤ)) = -((L + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, one_div]
  have hvol_fin : volume E ≤ ENNReal.ofReal ((S.card : ℝ) * (2 : ℝ) ^ (-(L + 1 : ℤ))) := by
    refine hvol_le.trans ?_
    rw [Finset.sum_congr rfl hvol_each, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have htoReal : (volume E).toReal ≤ (S.card : ℝ) * (2 : ℝ) ^ (-(L + 1 : ℤ)) := by
    have hfin : ENNReal.ofReal ((S.card : ℝ) * (2 : ℝ) ^ (-(L + 1 : ℤ))) ≠ ⊤ :=
      ENNReal.ofReal_ne_top
    calc (volume E).toReal ≤ (ENNReal.ofReal ((S.card : ℝ) * (2 : ℝ) ^ (-(L + 1 : ℤ)))).toReal :=
          ENNReal.toReal_mono hfin hvol_fin
      _ = (S.card : ℝ) * (2 : ℝ) ^ (-(L + 1 : ℤ)) :=
          ENNReal.toReal_ofReal (by positivity)
  refine htoReal.trans ?_
  have hScard : (S.card : ℝ) ≤ 4 * ∑ m ∈ Finset.range (M + 1), ((L - 1).choose m : ℝ) := by
    exact_mod_cast card_transitions_le L M
  have hpow2 : (4 : ℝ) * (2 : ℝ) ^ (-(L + 1 : ℤ)) = 2 * (2 : ℝ) ^ (-(L : ℤ)) := by
    rw [show (-(L + 1 : ℤ)) = -(L : ℤ) + (-1 : ℤ) by omega, zpow_add₀ (by norm_num)]
    norm_num; ring
  have hsum_bound : (∑ m ∈ Finset.range (M + 1), ((L - 1).choose m : ℝ)) ≤
      Real.exp (32 * η * Real.log (Real.exp 1 / η) * (L : ℝ)) := by
    have hlog_ge : 1 ≤ Real.log (Real.exp 1 / η) := by
      have h1 : Real.exp 1 ≤ Real.exp 1 / η := by
        rw [le_div_iff₀ hη0]; nlinarith [Real.exp_pos 1]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 / η) := Real.log_le_log (Real.exp_pos 1) h1
    by_cases hM0 : M = 0
    · simp [hM0]
      have hlog0 : 0 ≤ Real.log (Real.exp 1 / η) := by linarith
      positivity
    · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
      have hMr : (M : ℝ) ≤ 16 * η * (L : ℝ) := Nat.floor_le (by positivity)
      have hML1 : M ≤ L - 1 := by
        have : (M : ℝ) ≤ (L : ℝ) / 4 := by nlinarith
        have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
        have : (M : ℝ) < (L : ℝ) := by linarith
        have : M < L := by exact_mod_cast this
        omega
      have hbin := sum_choose_le_exp hM1 hML1
      refine hbin.trans ?_
      have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
      have hL1pos : (0 : ℝ) < (L - 1 : ℕ) := by exact_mod_cast (by omega : 0 < L - 1)
      have hL1le : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
      have hbase_pos : 0 < Real.exp 1 * ((L - 1 : ℕ) : ℝ) / (M : ℝ) := by positivity
      rw [← Real.exp_log (pow_pos hbase_pos M), Real.log_pow]
      apply Real.exp_le_exp.mpr
      have h1 : (M : ℝ) * Real.log (Real.exp 1 * ((L - 1 : ℕ) : ℝ) / (M : ℝ)) ≤
          (M : ℝ) * Real.log (Real.exp 1 * (L : ℝ) / (M : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hMpos.le
        exact Real.log_le_log hbase_pos (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hL1le (Real.exp_pos 1).le) hMpos.le)
      refine h1.trans ?_
      set u : ℝ := (M : ℝ) / (L : ℝ) with hu_def
      have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
      have hu_pos : 0 < u := div_pos hMpos hLpos
      have hu_le : u ≤ 16 * η := (div_le_iff₀ hLpos).mpr hMr
      have h16η_le : 16 * η ≤ 1 := by linarith
      have hconc : u * Real.log (Real.exp 1 / u) ≤ (16 * η) * Real.log (Real.exp 1 / (16 * η)) := by
        have hmono : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ 1 →
            a * (1 - Real.log a) ≤ b * (1 - Real.log b) := by
          intro a b ha hab hb1
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · have hdiff : ∀ x ∈ Set.Icc a b,
                HasDerivAt (fun t => t * (1 - Real.log t)) (-Real.log x) x := by
              intro x hx
              have hxpos : 0 < x := lt_of_lt_of_le ha hx.1
              have h1 := (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log hxpos.ne'))
              have hderiv : 1 * (1 - Real.log x) + x * (0 - x⁻¹) = -Real.log x := by
                rw [zero_sub, mul_neg, mul_inv_cancel₀ hxpos.ne']; ring
              rw [← hderiv]
              exact h1
            have hderiv_nn : ∀ x ∈ Set.Ioo a b, 0 ≤ -Real.log x := by
              intro x hx
              have hxpos : 0 < x := lt_of_lt_of_le ha hx.1.le
              have hx1 : x ≤ 1 := le_trans hx.2.le hb1
              linarith [Real.log_nonpos hxpos.le hx1]
            have hcont : ContinuousOn (fun t => t * (1 - Real.log t)) (Set.Icc a b) :=
              fun x hx => (hdiff x hx).continuousAt.continuousWithinAt
            have hdiffOn : DifferentiableOn ℝ (fun t => t * (1 - Real.log t)) (interior (Set.Icc a b)) := by
              rw [interior_Icc]
              exact fun x hx => (hdiff x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
            exact monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiffOn
              (fun x hx => by
                rw [interior_Icc] at hx
                rw [(hdiff x (Set.Ioo_subset_Icc_self hx)).deriv]
                exact hderiv_nn x hx)
              (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
        have hstep := hmono u (16 * η) hu_pos hu_le h16η_le
        rw [Real.log_div (Real.exp_pos 1).ne' hu_pos.ne', Real.log_exp]
        rw [Real.log_div (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
        exact hstep
      have hlog_drop : Real.log (Real.exp 1 / (16 * η)) ≤ Real.log (Real.exp 1 / η) := by
        apply Real.log_le_log (by positivity)
        exact div_le_div_of_nonneg_left (Real.exp_pos 1).le hη0 (by linarith)
      have heqM : (M : ℝ) * Real.log (Real.exp 1 * (L : ℝ) / (M : ℝ)) =
          (u * Real.log (Real.exp 1 / u)) * (L : ℝ) := by
        have harg : Real.exp 1 * (L : ℝ) / (M : ℝ) = Real.exp 1 / u := by
          dsimp [u]; field_simp [hMpos.ne', hLpos.ne']
        rw [harg]
        dsimp [u]; field_simp [hLpos.ne']
      rw [heqM]
      have h16_le_32 : (16 * η) * Real.log (Real.exp 1 / (16 * η)) ≤
          32 * η * Real.log (Real.exp 1 / η) := by
        have h1' : (16 * η) * Real.log (Real.exp 1 / (16 * η)) ≤
            (16 * η) * Real.log (Real.exp 1 / η) :=
          mul_le_mul_of_nonneg_left hlog_drop (by positivity)
        nlinarith [hlog_ge]
      exact mul_le_mul_of_nonneg_right (hconc.trans h16_le_32) hLpos.le
  calc (S.card : ℝ) * (2 : ℝ) ^ (-(L + 1 : ℤ))
      ≤ (4 * ∑ m ∈ Finset.range (M + 1), ((L - 1).choose m : ℝ)) * (2 : ℝ) ^ (-(L + 1 : ℤ)) :=
        mul_le_mul_of_nonneg_right hScard (by positivity)
    _ = (4 * (2 : ℝ) ^ (-(L + 1 : ℤ))) * (∑ m ∈ Finset.range (M + 1), ((L - 1).choose m : ℝ)) := by
        ring
    _ = (2 * (2 : ℝ) ^ (-(L : ℤ))) * (∑ m ∈ Finset.range (M + 1), ((L - 1).choose m : ℝ)) := by
        rw [hpow2]
    _ ≤ (2 * (2 : ℝ) ^ (-(L : ℤ))) * Real.exp (32 * η * Real.log (Real.exp 1 / η) * (L : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
noncomputable def ord2 (q : ℕ) : ℕ := orderOf (2 : ZMod q)
lemma ord2_one : ord2 1 = 1 := by
  unfold ord2
  have h2 : (2 : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h2, orderOf_one]
lemma ord2_pos_of_odd {q : ℕ} (hq : Odd q) : 0 < ord2 q := by
  unfold ord2
  have hq0 : q ≠ 0 := by obtain ⟨k, rfl⟩ := hq; omega
  have : NeZero q := ⟨hq0⟩
  have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu_val : (u : ZMod q) = 2 := by
    simp [u, ZMod.coe_unitOfCoprime]
  rw [← hu_val, orderOf_units]
  exact orderOf_pos u
lemma dvd_two_pow_sub_one_iff {q m : ℕ} (hq : Odd q) :
    q ∣ (2 ^ m - 1) ↔ ord2 q ∣ m := by
  have hq0 : q ≠ 0 := by obtain ⟨k, rfl⟩ := hq; omega
  have : NeZero q := ⟨hq0⟩
  have h1le : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
    sub_eq_zero]
  exact orderOf_dvd_iff_pow_eq_one.symm
lemma ord2_ge_two_of_odd_gt_one {q : ℕ} (hq : Odd q) (hq1 : 1 < q) : 2 ≤ ord2 q := by
  have hpos := ord2_pos_of_odd hq
  by_contra hlt
  have heq : ord2 q = 1 := by omega
  have hdvd : q ∣ 2 ^ 1 - 1 := (dvd_two_pow_sub_one_iff hq).mpr (by rw [heq])
  have : q ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
  omega
lemma ord2_lcm_ge_left {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    ord2 a ≤ ord2 (Nat.lcm a b) := by
  have hlab : Odd (Nat.lcm a b) := by
    rw [Nat.odd_iff] at ha hb ⊢
    by_contra h
    have h2 : 2 ∣ Nat.lcm a b := by omega
    have h2' := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two
      (Nat.lcm_ne_zero (by omega) (by omega))).mp h2
    rw [Nat.factorization_lcm (by omega) (by omega), Finsupp.sup_apply] at h2'
    have ha2 : (a.factorization 2) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by omega)
    have hb2 : (b.factorization 2) = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by omega)
    simp [ha2, hb2] at h2'
  have hdvd : a ∣ 2 ^ ord2 (Nat.lcm a b) - 1 :=
    (Nat.dvd_lcm_left a b).trans ((dvd_two_pow_sub_one_iff hlab).mpr dvd_rfl)
  exact Nat.le_of_dvd (ord2_pos_of_odd hlab) ((dvd_two_pow_sub_one_iff ha).mp hdvd)
lemma sum_inv_primes_dyadic (j : ℕ) (hj : 1 ≤ j) :
    ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 4 / (j : ℝ) := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ∀ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ) ≤ (Real.log p / (2 ^ j : ℝ)) / ((j : ℝ) * Real.log 2) := by
    intro p hp
    have ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    have hplo := (Finset.mem_Ioc.mp hpI).1
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have h2j_lt : (2 : ℝ) ^ j < (p : ℝ) := by exact_mod_cast hplo
    have hlogp : (j : ℝ) * Real.log 2 ≤ Real.log (p : ℝ) := by
      calc (j : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ j) := (Real.log_pow 2 j).symm
        _ ≤ Real.log (p : ℝ) := Real.log_le_log (by positivity) h2j_lt.le
    rw [le_div_iff₀ (by positivity)]
    have hinv : (1 : ℝ) / (p : ℝ) ≤ 1 / (2 ^ j : ℝ) :=
      one_div_le_one_div_of_le (by positivity) h2j_lt.le
    calc (1 : ℝ) / (p : ℝ) * ((j : ℝ) * Real.log 2)
        ≤ (1 / (2 ^ j : ℝ)) * Real.log (p : ℝ) :=
          mul_le_mul hinv hlogp (by positivity) (by positivity)
      _ = Real.log (p : ℝ) / (2 ^ j : ℝ) := by ring
  calc ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
          (Real.log p / (2 ^ j : ℝ)) / ((j : ℝ) * Real.log 2) :=
        Finset.sum_le_sum h1
    _ = (∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log p) /
          ((2 ^ j : ℝ) * ((j : ℝ) * Real.log 2)) := by
        simp_rw [div_div, ← Finset.sum_div]
    _ ≤ (Chebyshev.theta (2 ^ (j + 1) : ℕ)) / ((2 ^ j : ℝ) * ((j : ℝ) * Real.log 2)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
          Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le))
        intro p hp
        obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp hpI).2, hpr⟩
    _ ≤ (Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ)) / ((2 ^ j : ℝ) * ((j : ℝ) * Real.log 2)) := by
        apply div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _))
          (by positivity)
    _ = 4 / (j : ℝ) := by
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [hlog4, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [h2j, hjpos.ne', hlog2.ne']
        ring
lemma harmonic_le_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ Real.log (n : ℝ) + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hih := ih hm1
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm1pos.ne' hmpos.ne']
        have hinv : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
            (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
        have hneg : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
            -Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg]
        have halg : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hm1pos.ne']; ring
        linarith
      linarith
lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith
lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)
lemma sum_inv_primes_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ Nat.primesLE n, (1 : ℝ) / (p : ℝ) ≤ 4 * Real.log (Real.log (n : ℝ) + 2) + 9 := by
  set K : ℕ := Nat.log 2 n with hK_def
  have hK1 : 1 ≤ K := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
  have hsub : Nat.primesLE n ⊆
      ({2} : Finset ℕ) ∪ (Finset.Icc 1 K).biUnion
        (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    have ⟨hpn, hpr⟩ := Nat.mem_primesLE.mp hp
    rcases eq_or_lt_of_le hpr.two_le with rfl | hp2
    · exact Finset.mem_union_left _ (Finset.mem_singleton_self 2)
    · refine Finset.mem_union_right _ ?_
      refine Finset.mem_biUnion.mpr ⟨Nat.log 2 (p - 1), ?_, ?_⟩
      · refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · exact Nat.le_log_of_pow_le (by norm_num) (by omega)
        · exact Nat.log_mono_right (by omega)
      · refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
        · have := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0)
          omega
        · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
          omega
  have h1 : ∑ p ∈ Nat.primesLE n, (1 : ℝ) / (p : ℝ) ≤
      (1 / 2 : ℝ) + ∑ j ∈ Finset.Icc 1 K,
        ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    calc ∑ p ∈ Nat.primesLE n, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ ({2} : Finset ℕ) ∪ (Finset.Icc 1 K).biUnion
            (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ (Finset.Icc 1 K).biUnion
            (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime), (1 : ℝ) / (p : ℝ) :=
          sum_union_le_of_nonneg (fun _ => by positivity)
      _ ≤ (1 / 2 : ℝ) + ∑ j ∈ Finset.Icc 1 K,
            ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
          simp only [Finset.sum_singleton, Nat.cast_ofNat]
          exact add_le_add le_rfl (sum_biUnion_le_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
            (fun _ => by positivity))
  have h2 : ∑ j ∈ Finset.Icc 1 K,
      ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      4 * (Real.log (K : ℝ) + 1) := by
    calc _ ≤ ∑ j ∈ Finset.Icc 1 K, (4 : ℝ) / (j : ℝ) :=
          Finset.sum_le_sum fun j hj => sum_inv_primes_dyadic j (Finset.mem_Icc.mp hj).1
      _ = 4 * ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 4 * (Real.log (K : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_le_log_add_one K hK1) (by norm_num)
  have hK_le : (K : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    have h2K : (2 : ℝ) ^ K ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have hlog := Real.log_le_log (by positivity) h2K
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog
  have hlogK : Real.log (K : ℝ) ≤ Real.log (Real.log (n : ℝ) + 2) + 1 := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hK_le2 : (K : ℝ) ≤ 2 * (Real.log (n : ℝ) + 2) := by
      have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      have hdiv : Real.log (n : ℝ) / Real.log 2 ≤ Real.log (n : ℝ) / (1 / 2) :=
        div_le_div_of_nonneg_left hln (by norm_num) hlog2_ge
      linarith
    calc Real.log (K : ℝ) ≤ Real.log (2 * (Real.log (n : ℝ) + 2)) :=
          Real.log_le_log (by exact_mod_cast hK1) hK_le2
      _ = Real.log 2 + Real.log (Real.log (n : ℝ) + 2) :=
          Real.log_mul (by norm_num) (by
            have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
            linarith)
      _ ≤ Real.log (Real.log (n : ℝ) + 2) + 1 := by linarith [Real.log_two_lt_d9]
  linarith
lemma prod_prime_ratio_le {M : ℕ} (hM : 3 ≤ M) :
    ((M : ℝ) / (M.totient : ℝ)) ≤ Real.exp 20 * (Real.log (Real.log (M : ℝ) + 2) + 2) ^ 8 := by
  have hM0 : M ≠ 0 := by omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hφpos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hprod_eq : (M : ℝ) / (M.totient : ℝ) =
      ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hcast : (M.totient : ℝ) = (M : ℝ) * ∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹) := by
      have hq := Nat.totient_eq_mul_prod_factors M
      have hcast_q : ((M.totient : ℚ) : ℝ) =
          (((M : ℚ) * ∏ p ∈ M.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
        exact_mod_cast hq
      simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
        Rat.cast_one, Rat.cast_inv] using hcast_q
    rw [hcast, div_mul_eq_div_div, div_self hMpos.ne', one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1]
  rw [hprod_eq]
  set y : ℕ := max 2 ⌈Real.log (M : ℝ)⌉₊
  have hy2 : 2 ≤ y := le_max_left _ _
  have hy_ge_log : Real.log (M : ℝ) ≤ (y : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈Real.log (M : ℝ)⌉₊)
  have hy_le_log : (y : ℝ) ≤ Real.log (M : ℝ) + 2 := by
    have hlogM1 : 1 ≤ Real.log (M : ℝ) := by
      have h3 : Real.exp 1 ≤ (M : ℝ) := by
        have hM3r : (3 : ℝ) ≤ M := by exact_mod_cast hM
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (M : ℝ) := Real.log_le_log (Real.exp_pos 1) h3
    have hceil : (⌈Real.log (M : ℝ)⌉₊ : ℝ) < Real.log (M : ℝ) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hmax : (y : ℝ) = max (2 : ℝ) (⌈Real.log (M : ℝ)⌉₊ : ℝ) := by
      dsimp [y]; push_cast; rfl
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  have hsplit := (Finset.prod_filter_mul_prod_filter_not M.primeFactors (fun p => p ≤ y)
    (fun p => (p : ℝ) / ((p : ℝ) - 1))).symm
  rw [hsplit]
  have hsmall : ∏ p ∈ M.primeFactors.filter (fun p => p ≤ y), ((p : ℝ) / ((p : ℝ) - 1)) ≤
      Real.exp 18 * (Real.log (Real.log (M : ℝ) + 2) + 2) ^ 8 := by
    have hstep : ∏ p ∈ M.primeFactors.filter (fun p => p ≤ y), ((p : ℝ) / ((p : ℝ) - 1)) ≤
        ∏ p ∈ Nat.primesLE y, Real.exp (2 / (p : ℝ)) := by
      have hsub : M.primeFactors.filter (fun p => p ≤ y) ⊆ Nat.primesLE y := by
        intro p hp
        obtain ⟨hpm, hpy⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primesLE.mpr ⟨hpy, Nat.prime_of_mem_primeFactors hpm⟩
      calc _ ≤ ∏ p ∈ M.primeFactors.filter (fun p => p ≤ y), Real.exp (2 / (p : ℝ)) := by
            refine Finset.prod_le_prod (fun p hp => by
              have h2 : (2 : ℝ) ≤ p := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
              have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              positivity) fun p hp => ?_
            have h2 : (2 : ℝ) ≤ p := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
            have hle : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 / (p : ℝ) := by
              rw [div_le_iff₀ (by linarith)]
              have : (1 + 2 / (p : ℝ)) * ((p : ℝ) - 1) = (p : ℝ) + 1 - 2 / (p : ℝ) := by
                field_simp; ring
              have : 2 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr h2
              linarith
            exact hle.trans (by linarith [Real.add_one_le_exp (2 / (p : ℝ))])
        _ ≤ ∏ p ∈ Nat.primesLE y, Real.exp (2 / (p : ℝ)) := by
            rw [← Finset.prod_sdiff hsub]
            exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
              (Finset.one_le_prod fun _ _ => Real.one_le_exp (by positivity))
    refine hstep.trans ?_
    rw [← Real.exp_sum]
    have hsum : ∑ p ∈ Nat.primesLE y, (2 : ℝ) / (p : ℝ) ≤
        8 * Real.log (Real.log (y : ℝ) + 2) + 18 := by
      have : ∑ p ∈ Nat.primesLE y, (2 : ℝ) / (p : ℝ) = 2 * ∑ p ∈ Nat.primesLE y, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [this]
      linarith [sum_inv_primes_le y hy2]
    calc Real.exp (∑ p ∈ Nat.primesLE y, (2 : ℝ) / (p : ℝ))
        ≤ Real.exp (8 * Real.log (Real.log (y : ℝ) + 2) + 18) := Real.exp_le_exp.mpr hsum
      _ = Real.exp 18 * Real.exp (8 * Real.log (Real.log (y : ℝ) + 2)) := by
          rw [Real.exp_add]; ring
      _ = Real.exp 18 * (Real.log (y : ℝ) + 2) ^ 8 := by
          rw [show (8 : ℝ) * Real.log (Real.log (y : ℝ) + 2) =
            ((8 : ℕ) : ℝ) * Real.log (Real.log (y : ℝ) + 2) by norm_num]
          rw [Real.exp_nat_mul, Real.exp_log (by
            have := Real.log_nonneg (show (1 : ℝ) ≤ y by exact_mod_cast (by omega : 1 ≤ y))
            linarith)]
      _ ≤ Real.exp 18 * (Real.log (Real.log (M : ℝ) + 2) + 2) ^ 8 := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 18).le
          apply pow_le_pow_left₀ (by
            have := Real.log_nonneg (show (1 : ℝ) ≤ y by exact_mod_cast (by omega : 1 ≤ y))
            linarith)
          linarith [Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_le_log]
  have hlarge : ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ≤ y), ((p : ℝ) / ((p : ℝ) - 1)) ≤ Real.exp 2 := by
    set Lset := M.primeFactors.filter (fun p => ¬ p ≤ y)
    have hprod_le_M : (∏ p ∈ Lset, p) ≤ M := by
      have hdvd : (∏ p ∈ Lset, p) ∣ M := by
        refine Finset.prod_primes_dvd M (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
          (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      exact Nat.le_of_dvd (by omega) hdvd
    have hcard_le : (Lset.card : ℝ) ≤ 2 * (y : ℝ) := by
      have hlow : (y : ℝ) ^ Lset.card ≤ (M : ℝ) := by
        have h1 : y ^ Lset.card ≤ ∏ p ∈ Lset, p := by
          calc y ^ Lset.card = ∏ _p ∈ Lset, y := by simp
            _ ≤ ∏ p ∈ Lset, p := Finset.prod_le_prod' fun p hp => by
              have := (Finset.mem_filter.mp hp).2; omega
        exact_mod_cast h1.trans hprod_le_M
      have hylog : (1 / 2 : ℝ) ≤ Real.log (y : ℝ) := by
        have h2y : (2 : ℝ) ≤ y := by exact_mod_cast hy2
        have hlog2 := Real.log_le_log (by norm_num) h2y
        linarith [Real.log_two_gt_d9]
      have hlog := Real.log_le_log (by positivity) hlow
      rw [Real.log_pow] at hlog
      have h1 : (Lset.card : ℝ) * (1 / 2 : ℝ) ≤ (Lset.card : ℝ) * Real.log (y : ℝ) :=
        mul_le_mul_of_nonneg_left hylog (Nat.cast_nonneg _)
      linarith [hy_ge_log]
    have hterm : ∀ p ∈ Lset, (p : ℝ) / ((p : ℝ) - 1) ≤ Real.exp (1 / (y : ℝ)) := by
      intro p hp
      have hpy : y + 1 ≤ p := by have := (Finset.mem_filter.mp hp).2; omega
      have hp1 : (y : ℝ) ≤ (p : ℝ) - 1 := by
        have : (y : ℝ) + 1 ≤ p := by exact_mod_cast hpy
        linarith
      have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
      have hfrac : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 1 / (y : ℝ) := by
        have : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
          have : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp; ring
        rw [this]
        exact add_le_add le_rfl (one_div_le_one_div_of_le hypos hp1)
      exact hfrac.trans (by linarith [Real.add_one_le_exp (1 / (y : ℝ))])
    calc ∏ p ∈ Lset, (p : ℝ) / ((p : ℝ) - 1)
        ≤ ∏ _p ∈ Lset, Real.exp (1 / (y : ℝ)) :=
          Finset.prod_le_prod (fun p hp => by
            have h2 : (2 : ℝ) ≤ p := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity) hterm
      _ = (Real.exp (1 / (y : ℝ))) ^ Lset.card := by simp
      _ = Real.exp ((Lset.card : ℝ) * (1 / (y : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 2 := by
          apply Real.exp_le_exp.mpr
          have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
          rw [mul_one_div, div_le_iff₀ hypos]
          linarith
  calc (∏ p ∈ M.primeFactors.filter (fun p => p ≤ y), (p : ℝ) / ((p : ℝ) - 1)) *
        (∏ p ∈ M.primeFactors.filter (fun p => ¬ p ≤ y), (p : ℝ) / ((p : ℝ) - 1))
      ≤ (Real.exp 18 * (Real.log (Real.log (M : ℝ) + 2) + 2) ^ 8) * Real.exp 2 :=
        mul_le_mul hsmall hlarge (Finset.prod_nonneg fun p hp => by
          have h2 : (2 : ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity) (by positivity)
    _ = Real.exp 20 * (Real.log (Real.log (M : ℝ) + 2) + 2) ^ 8 := by
        rw [show (20 : ℝ) = 18 + 2 by norm_num, Real.exp_add]; ring
lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have htel : ∀ n : ℕ, 1 ≤ n →
          ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ihr =>
          by_cases hr : r = 0
          · subst hr; norm_num
          · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr
            rw [Finset.sum_Icc_succ_top (by omega)]
            have hstep := ihr hr1
            have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
            have hr1pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
            have hcmp : (1 : ℝ) / (((r + 1 : ℕ) : ℝ) ^ 2) ≤
                1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
              push_cast
              have : 1 / (r : ℝ) - 1 / ((r : ℝ) + 1) = 1 / ((r : ℝ) * ((r : ℝ) + 1)) := by
                field_simp [hrpos.ne', hr1pos.ne']; ring
              rw [this]
              apply one_div_le_one_div_of_le (mul_pos hrpos hr1pos)
              nlinarith
            linarith
      have h := htel (m + 1) (by omega)
      have : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
lemma primeFactors_prod_of_prime {T : Finset ℕ} (hpr : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pr := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
    have hs_ne : (∏ p ∈ s, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hs_pr p hp).ne_zero
    rw [Finset.prod_insert ha, Nat.primeFactors_mul ha_pr.ne_zero hs_ne,
      Nat.Prime.primeFactors ha_pr, ih hs_pr, Finset.singleton_union]
lemma sum_sqfree_divisors_eq_prod {M : ℕ} (hM : M ≠ 0) :
    ∑ q ∈ M.divisors.filter Squarefree, ((q : ℝ) / ((q.totient : ℝ) ^ 2)) =
      ∏ p ∈ M.primeFactors, (1 + (p : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
  rw [Finset.prod_one_add]
  symm
  refine Finset.sum_nbij' (fun T : Finset ℕ => ∏ p ∈ T, p) (fun q => q.primeFactors)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hsub := Finset.mem_powerset.mp hT
    have hpr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hM⟩, ?_⟩
    · exact Finset.prod_primes_dvd M (fun p hp => (hpr p hp).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors (hsub hp))
    · exact Nat.squarefree_iff_prime_squarefree.mpr fun p hp => by
        intro hsq
        have hprod_ne : (∏ q ∈ T, q) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun q hq => (hpr q hq).ne_zero
        rw [← sq] at hsq
        have hfac := (Nat.Prime.pow_dvd_iff_le_factorization hp hprod_ne).mp hsq
        rw [Nat.factorization_prod (fun q hq => (hpr q hq).ne_zero), Finsupp.finsetSum_apply] at hfac
        have hsum_le : ∑ q ∈ T, (q.factorization p) ≤ 1 := by
          by_cases hpT : p ∈ T
          · rw [← Finset.add_sum_erase _ _ hpT]
            have h1 : p.factorization p = 1 := hp.factorization_self
            have h2 : ∑ q ∈ T.erase p, q.factorization p = 0 :=
              Finset.sum_eq_zero fun q hq => by
                have hqpr := hpr q (Finset.mem_of_mem_erase hq)
                have hne : q ≠ p := Finset.ne_of_mem_erase hq
                exact Nat.factorization_eq_zero_of_not_dvd
                  (fun hd => hne (((Nat.prime_dvd_prime_iff_eq hp hqpr).mp hd).symm))
            omega
          · have h2 : ∑ q ∈ T, q.factorization p = 0 :=
              Finset.sum_eq_zero fun q hq => by
                have hqpr := hpr q hq
                have hne : q ≠ p := fun h => hpT (h ▸ hq)
                exact Nat.factorization_eq_zero_of_not_dvd
                  (fun hd => hne (((Nat.prime_dvd_prime_iff_eq hp hqpr).mp hd).symm))
            omega
        omega
  · intro q hq
    obtain ⟨hdvd, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hdvd) hM)
  · intro T hT
    have hsub := Finset.mem_powerset.mp hT
    have hpr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    exact primeFactors_prod_of_prime hpr
  · intro q hq
    obtain ⟨hdvd, hsq⟩ := Finset.mem_filter.mp hq
    exact Nat.prod_primeFactors_of_squarefree hsq
  · intro T hT
    have hsub := Finset.mem_powerset.mp hT
    have hpr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    have htot : (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
      induction T using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have ha_pr := hpr a (Finset.mem_insert_self a s)
        have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hpr p (Finset.mem_insert_of_mem hp)
        have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
          Nat.Coprime.prod_right fun p hp =>
            (Nat.coprime_primes ha_pr (hs_pr p hp)).mpr fun h => ha (h ▸ hp)
        rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime ha_pr,
          ih (Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.subset_insert a s) hsub))
            (Finset.Subset.trans (Finset.subset_insert a s) hsub) hs_pr,
          Finset.prod_insert ha]
    rw [htot]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_pow]
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (hpr p hp).one_lt.le, Nat.cast_one]
theorem erdos_ord2_sum {x : ℕ} (hx : 1 ≤ x)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q ∧ ord2 q ≤ x) :
    ∑ q ∈ S, ((q : ℝ) / ((q.totient : ℝ) ^ 2)) ≤
      Real.exp 22 * (Real.log ((x : ℝ) ^ 2 + 2) + 2) ^ 8 := by
  set M := ∏ e ∈ Finset.Icc 1 x, (2 ^ e - 1)
  have hMpos : 0 < M := by
    refine Finset.prod_pos fun e he => ?_
    have he1 := (Finset.mem_Icc.mp he).1
    have : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he1
    omega
  have hS_sub : S ⊆ M.divisors.filter Squarefree := by
    intro q hq
    obtain ⟨hodd, hsq, hord⟩ := hS q hq
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hMpos.ne'⟩, hsq⟩
    have hord_pos := ord2_pos_of_odd hodd
    have hdvd1 : q ∣ 2 ^ ord2 q - 1 := (dvd_two_pow_sub_one_iff hodd).mpr dvd_rfl
    exact hdvd1.trans (Finset.dvd_prod_of_mem (fun e => 2 ^ e - 1)
      (Finset.mem_Icc.mpr ⟨hord_pos, hord⟩))
  have hsum_le : ∑ q ∈ S, ((q : ℝ) / ((q.totient : ℝ) ^ 2)) ≤
      ∏ p ∈ M.primeFactors, (1 + (p : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
    rw [← sum_sqfree_divisors_eq_prod hMpos.ne']
    exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun _ _ _ => by positivity)
  refine hsum_le.trans ?_
  have hfac : ∏ p ∈ M.primeFactors, (1 + (p : ℝ) / (((p : ℝ) - 1) ^ 2)) ≤
      (∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ M.primeFactors, (1 + 1 / (((p : ℝ) - 1) ^ 2))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hlhs : 1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2 = ((p : ℝ) ^ 2 - (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 := by
      field_simp [hp1.ne']; ring
    have hrhs : (p : ℝ) / ((p : ℝ) - 1) * (1 + 1 / ((p : ℝ) - 1) ^ 2) =
        ((p : ℝ) * (((p : ℝ) - 1) ^ 2 + 1)) / ((p : ℝ) - 1) ^ 3 := by
      field_simp [hp1.ne']
    rw [hlhs, hrhs, div_le_div_iff₀ (pow_pos hp1 2) (pow_pos hp1 3)]
    nlinarith
  refine hfac.trans ?_
  have hprod2 : ∏ p ∈ M.primeFactors, (1 + 1 / (((p : ℝ) - 1) ^ 2)) ≤ Real.exp 2 := by
    have h1 : ∏ p ∈ M.primeFactors, (1 + 1 / (((p : ℝ) - 1) ^ 2)) ≤
        ∏ p ∈ M.primeFactors, Real.exp (1 / (((p : ℝ) - 1) ^ 2)) :=
      Finset.prod_le_prod (fun _ _ => by positivity)
        (fun p _ => by linarith [Real.add_one_le_exp (1 / (((p : ℝ) - 1) ^ 2))])
    refine h1.trans ?_
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum_img : ∑ p ∈ M.primeFactors, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) =
        ∑ k ∈ M.primeFactors.image (fun p : ℕ => p - 1), (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2))]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have h1p : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_lt.le
        rw [Nat.cast_sub h1p, Nat.cast_one]
      · intro a ha b hb hab
        dsimp only at hab
        have ha1 := (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp ha)).two_le
        have hb1 := (Nat.prime_of_mem_primeFactors (Finset.mem_coe.mp hb)).two_le
        omega
    rw [hsum_img]
    have hsub : M.primeFactors.image (fun p : ℕ => p - 1) ⊆ Finset.Icc 1 M := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hle := Nat.le_of_dvd hMpos (Nat.dvd_of_mem_primeFactors hp)
      exact Finset.mem_Icc.mpr ⟨by have := hpr.two_le; omega, by omega⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (sum_inv_sq_le_two M)
  have hprod1 : ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      Real.exp 20 * (Real.log ((x : ℝ) ^ 2 + 2) + 2) ^ 8 := by
    by_cases hM3 : 3 ≤ M
    · have hM_le_2pow : M ≤ 2 ^ (x ^ 2) := by
        calc M = ∏ e ∈ Finset.Icc 1 x, (2 ^ e - 1) := rfl
          _ ≤ ∏ _e ∈ Finset.Icc 1 x, 2 ^ x := by
              refine Finset.prod_le_prod' fun e he => ?_
              have hex := (Finset.mem_Icc.mp he).2
              exact le_trans (Nat.sub_le _ 1) (Nat.pow_le_pow_right (by norm_num) hex)
          _ = (2 ^ x) ^ x := by
              rw [Finset.prod_const, Nat.card_Icc, show x + 1 - 1 = x by omega]
          _ = 2 ^ (x ^ 2) := by rw [← pow_mul, sq]
      have hlogM : Real.log (M : ℝ) ≤ (x : ℝ) ^ 2 := by
        have hM_r : (M : ℝ) ≤ (2 : ℝ) ^ (x ^ 2) := by exact_mod_cast hM_le_2pow
        calc Real.log (M : ℝ) ≤ Real.log ((2 : ℝ) ^ (x ^ 2)) :=
              Real.log_le_log (by exact_mod_cast hMpos) hM_r
          _ = ((x ^ 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (x ^ 2)
          _ ≤ (x : ℝ) ^ 2 := by
              push_cast
              have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
              nlinarith [sq_nonneg (x : ℝ)]
      have hprod_eq : ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
          (M : ℝ) / (M.totient : ℝ) := by
        have hcast : (M.totient : ℝ) = (M : ℝ) * ∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹) := by
          have hq := Nat.totient_eq_mul_prod_factors M
          have hcast_q : ((M.totient : ℚ) : ℝ) =
              (((M : ℚ) * ∏ p ∈ M.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
            exact_mod_cast hq
          simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
            Rat.cast_one, Rat.cast_inv] using hcast_q
        rw [hcast, div_mul_eq_div_div, div_self (by exact_mod_cast hMpos.ne'), one_div,
          ← Finset.prod_inv_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp0, hp1]
      rw [hprod_eq]
      refine (prod_prime_ratio_le hM3).trans ?_
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos 20).le
      apply pow_le_pow_left₀ (by
        have := Real.log_nonneg (show (1 : ℝ) ≤ Real.log (M : ℝ) + 2 by
          linarith [Real.log_nonneg (show (1 : ℝ) ≤ M by exact_mod_cast (by omega : 1 ≤ M))])
        linarith)
      have hlogM0 : 0 ≤ Real.log (M : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
      linarith [Real.log_le_log (by linarith) (show Real.log (M : ℝ) + 2 ≤ (x : ℝ) ^ 2 + 2 by linarith)]
    ·
      have hM_cases : M = 1 ∨ M = 2 := by omega
      have hle2 : ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤ 2 := by
        rcases hM_cases with hM1 | hM2
        · rw [hM1]; simp
        · rw [hM2, Nat.Prime.primeFactors Nat.prime_two]; norm_num
      have hlog_nn : 0 ≤ Real.log ((x : ℝ) ^ 2 + 2) :=
        Real.log_nonneg (by nlinarith [sq_nonneg (x : ℝ)])
      have hpow : (2 : ℝ) ≤ (Real.log ((x : ℝ) ^ 2 + 2) + 2) ^ 8 := by
        calc (2 : ℝ) ≤ 2 ^ 8 := by norm_num
          _ ≤ (Real.log ((x : ℝ) ^ 2 + 2) + 2) ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
      have he20 : (1 : ℝ) ≤ Real.exp 20 := Real.one_le_exp (by norm_num)
      nlinarith
  calc (∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
        (∏ p ∈ M.primeFactors, (1 + 1 / (((p : ℝ) - 1) ^ 2)))
      ≤ (Real.exp 20 * (Real.log ((x : ℝ) ^ 2 + 2) + 2) ^ 8) * Real.exp 2 :=
        mul_le_mul hprod1 hprod2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = Real.exp 22 * (Real.log ((x : ℝ) ^ 2 + 2) + 2) ^ 8 := by
        rw [show (22 : ℝ) = 20 + 2 by norm_num, Real.exp_add]; ring
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex
namespace Gallagher
theorem rkk_dvd_sum_le {k L q : ℕ} (hk : 1 ≤ k) (hq : Odd q) :
    ∑ n ∈ (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => (q : ℤ) ∣ n),
      rkk k L n ≤ L ^ (2 * k - 1) * (L / ord2 q + 1) := by
  have hq0 : q ≠ 0 := by obtain ⟨m, rfl⟩ := hq; omega
  have : NeZero q := ⟨hq0⟩
  set e : ℕ := ord2 q with he_def
  have hepos : 0 < e := ord2_pos_of_odd hq
  set Pairs := (Finset.univ : Finset ((Fin k → Fin L) × (Fin k → Fin L))).filter
    (fun p => (tupleSum p.1 : ZMod q) = (tupleSum p.2 : ZMod q))
  have hlhs_eq : ∑ n ∈ (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => (q : ℤ) ∣ n),
      rkk k L n = Pairs.card := by
    have hmaps : ∀ p ∈ Pairs,
        (tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) ∈
          (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => (q : ℤ) ∣ n) := by
      intro p hp
      have hmod := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · have h1 : (tupleSum p.1 : ℤ) ≤ (k * 2 ^ L : ℤ) := by exact_mod_cast tupleSum_le p.1
        have h2 : (tupleSum p.2 : ℤ) ≤ (k * 2 ^ L : ℤ) := by exact_mod_cast tupleSum_le p.2
        have h10 : (0 : ℤ) ≤ tupleSum p.1 := Nat.cast_nonneg _
        have h20 : (0 : ℤ) ≤ tupleSum p.2 := Nat.cast_nonneg _
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        exact sub_eq_zero.mpr hmod
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hqdvd : (q : ℤ) ∣ n := (Finset.mem_filter.mp hn).2
    unfold rkk
    congr 1
    ext p
    simp only [Pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun heq => ⟨?_, heq⟩, fun h => h.2⟩
    have h0 : ((n : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n q).mpr hqdvd
    rw [← heq] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  rw [hlhs_eq]
  let i0 : Fin k := ⟨0, by omega⟩
  let proj : ((Fin k → Fin L) × (Fin k → Fin L)) → ((Fin k → Fin L) × (Fin (k - 1) → Fin L)) :=
    fun p => (p.1, fun j => p.2 ⟨(j : ℕ) + 1, by omega⟩)
  have hcong : ∀ c : ZMod q,
      ((Finset.univ : Finset (Fin L)).filter (fun r : Fin L => (2 : ZMod q) ^ ((r : ℕ) + 1) = c)).card ≤
        L / e + 1 := by
    intro c
    set A : Finset (Fin L) := (Finset.univ : Finset (Fin L)).filter
      (fun r : Fin L => (2 : ZMod q) ^ ((r : ℕ) + 1) = c)
    have hle : A.card ≤ (Finset.range (L / e + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun r : Fin L => (r : ℕ) / e) ?_ ?_
      · intro r _
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right r.isLt.le)))
      · intro r1 hr1 r2 hr2 hdiv
        dsimp only at hdiv
        have h1 : (2 : ZMod q) ^ ((r1 : ℕ) + 1) = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hr1)).2
        have h2 : (2 : ZMod q) ^ ((r2 : ℕ) + 1) = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hr2)).2
        have hcop : Nat.Coprime 2 q := Nat.coprime_two_left.mpr hq
        have hu : IsUnit (2 : ZMod q) := (ZMod.isUnit_iff_coprime 2 q).mpr hcop
        have heq_mod : ∀ a b : ℕ, a ≤ b → a / e = b / e →
            (2 : ZMod q) ^ (a + 1) = (2 : ZMod q) ^ (b + 1) → a = b := by
          intro a b hab hqab hpow
          have hdiff : b - a < e := by
            have ha := Nat.div_add_mod a e
            have hb := Nat.div_add_mod b e
            have hmb := Nat.mod_lt b hepos
            rw [hqab] at ha
            omega
          have hpow' : (2 : ZMod q) ^ (a + 1) * (2 : ZMod q) ^ (b - a) = (2 : ZMod q) ^ (a + 1) * 1 := by
            rw [← pow_add, show a + 1 + (b - a) = b + 1 by omega, mul_one, hpow]
          have h1pow : (2 : ZMod q) ^ (b - a) = 1 :=
            (hu.pow (a + 1)).mul_left_cancel hpow'
          have hdvd : e ∣ b - a := orderOf_dvd_iff_pow_eq_one.mpr h1pow
          have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hdiff
          omega
        rcases le_total (r1 : ℕ) (r2 : ℕ) with hle | hle
        · exact Fin.ext (heq_mod r1 r2 hle hdiv (h1.trans h2.symm))
        · exact Fin.ext (heq_mod r2 r1 hle hdiv.symm (h2.trans h1.symm)).symm
    simpa only [Finset.card_range] using hle
  have hfib : ∀ y : (Fin k → Fin L) × (Fin (k - 1) → Fin L),
      (Pairs.filter (fun p => proj p = y)).card ≤ L / e + 1 := by
    intro y
    set c : ZMod q := (tupleSum y.1 : ZMod q) - ∑ j : Fin (k - 1), (2 : ZMod q) ^ ((y.2 j : ℕ) + 1)
    have hcard_le : (Pairs.filter (fun p => proj p = y)).card ≤
        ((Finset.univ : Finset (Fin L)).filter (fun r : Fin L => (2 : ZMod q) ^ ((r : ℕ) + 1) = c)).card := by
      refine Finset.card_le_card_of_injOn (fun p : (Fin k → Fin L) × (Fin k → Fin L) => p.2 i0) ?_ ?_
      · intro p hp
        obtain ⟨hpP, hpy⟩ := Finset.mem_filter.mp hp
        have hmod := (Finset.mem_filter.mp hpP).2
        have hp1 : p.1 = y.1 := congrArg Prod.fst hpy
        have hp2 : ∀ j : Fin (k - 1), p.2 ⟨(j : ℕ) + 1, by omega⟩ = y.2 j := fun j =>
          congrFun (congrArg Prod.snd hpy) j
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        have hsplit : (tupleSum p.2 : ZMod q) =
            (2 : ZMod q) ^ ((p.2 i0 : ℕ) + 1) +
              ∑ j : Fin (k - 1), (2 : ZMod q) ^ ((y.2 j : ℕ) + 1) := by
          unfold tupleSum
          push_cast
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          congr 1
          symm
          refine Finset.sum_bij (fun j (_ : j ∈ Finset.univ) => (⟨(j : ℕ) + 1, by omega⟩ : Fin k))
            ?_ ?_ ?_ ?_
          · intro j _
            exact Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega,
              Finset.mem_univ _⟩
          · intro j1 _ j2 _ h
            exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro i hi
            have hne := Finset.ne_of_mem_erase hi
            have h0 : (i : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
            exact ⟨⟨(i : ℕ) - 1, by have := i.isLt; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
          · intro j _; rw [hp2 j]
        rw [hp1, hsplit] at hmod
        dsimp [c]
        exact eq_sub_of_add_eq hmod.symm
      · intro p1 hp1 p2 hp2 h0
        dsimp only at h0
        obtain ⟨_, hy1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp1)
        obtain ⟨_, hy2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp2)
        refine Prod.ext ((congrArg Prod.fst hy1).trans (congrArg Prod.fst hy2).symm) ?_
        funext i
        by_cases hi0 : (i : ℕ) = 0
        · exact (Fin.ext hi0 : i = i0) ▸ h0
        · let j : Fin (k - 1) := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
          have hi_eq : i = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hi_eq]
          exact (congrFun (congrArg Prod.snd hy1) j).trans
            (congrFun (congrArg Prod.snd hy2) j).symm
    exact hcard_le.trans (hcong c)
  calc Pairs.card
      = ∑ y : (Fin k → Fin L) × (Fin (k - 1) → Fin L), (Pairs.filter (fun p => proj p = y)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
    _ ≤ ∑ _y : (Fin k → Fin L) × (Fin (k - 1) → Fin L), (L / e + 1) :=
        Finset.sum_le_sum fun y _ => hfib y
    _ = Fintype.card ((Fin k → Fin L) × (Fin (k - 1) → Fin L)) * (L / e + 1) := by simp
    _ = L ^ (2 * k - 1) * (L / e + 1) := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
        rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
lemma prod_one_add_inv_sq_le_exp_two (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * (((p : ℝ) - 1) ^ 2))) ≤ Real.exp 8 := by
  have h1 : ∀ p ∈ S,
      (2 * (p : ℝ) - 1) / ((p : ℝ) * (((p : ℝ) - 1) ^ 2)) ≤ 4 / (((p : ℝ) - 1) ^ 2) := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ (mul_pos hp0 (pow_pos hp1 2)) (pow_pos hp1 2)]
    nlinarith [pow_pos hp1 2]
  calc ∏ p ∈ S, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * (((p : ℝ) - 1) ^ 2)))
      ≤ ∏ p ∈ S, Real.exp (4 / (((p : ℝ) - 1) ^ 2)) := by
        refine Finset.prod_le_prod (fun p hp => by
          have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hnum : (0 : ℝ) < 2 * (p : ℝ) - 1 := by linarith
          positivity) fun p hp => (add_le_add le_rfl (h1 p hp)).trans
            (by linarith [Real.add_one_le_exp (4 / (((p : ℝ) - 1) ^ 2))])
    _ = Real.exp (∑ p ∈ S, 4 / (((p : ℝ) - 1) ^ 2)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 8 := by
        apply Real.exp_le_exp.mpr
        set M : ℕ := S.sup id + 1
        have hsum_img : ∑ p ∈ S, (4 : ℝ) / (((p : ℝ) - 1) ^ 2) =
            4 * ∑ k ∈ S.image (fun p : ℕ => p - 1), (1 : ℝ) / ((k : ℝ) ^ 2) := by
          rw [Finset.sum_image (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)), Finset.mul_sum]
          · refine Finset.sum_congr rfl fun p hp => ?_
            have h1p : 1 ≤ p := (hS p hp).one_lt.le
            rw [Nat.cast_sub h1p, Nat.cast_one]; ring
          · intro a ha b hb hab
            dsimp only at hab
            have ha2 := (hS a (Finset.mem_coe.mp ha)).two_le
            have hb2 := (hS b (Finset.mem_coe.mp hb)).two_le
            omega
        rw [hsum_img]
        have hsub : S.image (fun p : ℕ => p - 1) ⊆ Finset.Icc 1 M := by
          intro k hk
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
          have h2 := (hS p hp).two_le
          have hle : p ≤ S.sup id := Finset.le_sup (f := id) hp
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hle2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => by positivity)).trans (sum_inv_sq_le_two M)
        linarith
lemma sum_sqfree_q_div_totient_sq_le (P : ℕ) (hP : 1 ≤ P) :
    ∑ q ∈ (Finset.Icc 1 P).filter Squarefree, ((q : ℝ) / ((q.totient : ℝ) ^ 2)) ≤
      Real.exp 8 * (Real.log (P : ℝ) + 1) := by
  let f : ℕ → ℝ := fun d =>
    ∏ p ∈ d.primeFactors, ((2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2))
  have hf_nn : ∀ d, 0 ≤ f d := fun d => Finset.prod_nonneg fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hnum : (0 : ℝ) < 2 * (p : ℝ) - 1 := by linarith
    positivity
  have hident : ∀ q ∈ (Finset.Icc 1 P).filter Squarefree,
      ((q : ℝ) / ((q.totient : ℝ) ^ 2)) = (1 / (q : ℝ)) * ∑ d ∈ q.divisors, f d := by
    intro q hq
    obtain ⟨hqI, hsq⟩ := Finset.mem_filter.mp hq
    have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hqI).1; omega
    have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq0
    have htot : (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
      have h1 : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
        conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
        have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
            (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
          intro T hT
          induction T using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            have ha_pr := hT a (Finset.mem_insert_self a s)
            have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
            have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
              Nat.Coprime.prod_right fun p hp =>
                (Nat.coprime_primes ha_pr (hs_pr p hp)).mpr fun h => ha (h ▸ hp)
            rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime ha_pr,
              ih hs_pr, Finset.prod_insert ha]
        exact hgen q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
      rw [h1]; push_cast
      refine Finset.prod_congr rfl fun p hp => by
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.cast_one]
    have hqprod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
      push_cast; rfl
    have hsum_f : ∑ d ∈ q.divisors, f d =
        ∏ p ∈ q.primeFactors, (1 + (2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_nbij' (fun d => d.primeFactors) (fun T => ∏ p ∈ T, p) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hq0)
      · intro T hT
        have hsub := Finset.mem_powerset.mp hT
        exact Nat.mem_divisors.mpr ⟨Finset.prod_primes_dvd q
          (fun p hp => (Nat.prime_of_mem_primeFactors (hsub hp)).prime)
          (fun p hp => Nat.dvd_of_mem_primeFactors (hsub hp)), hq0⟩
      · intro d hd
        exact Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))
      · intro T hT
        exact primeFactors_prod_of_prime (fun p hp =>
          Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp))
      · intro d _; rfl
    rw [hsum_f]
    have hprod_eq : ∏ p ∈ q.primeFactors, (1 + (2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)) =
        ((q : ℝ) ^ 2) / ((q.totient : ℝ) ^ 2) := by
      rw [hqprod, htot, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp1]; ring
    rw [hprod_eq]
    field_simp [hqpos.ne']
  rw [Finset.sum_congr rfl hident]
  have hswap : ∑ q ∈ (Finset.Icc 1 P).filter Squarefree, (1 / (q : ℝ)) * ∑ d ∈ q.divisors, f d ≤
      (∑ d ∈ (Finset.Icc 1 P).filter Squarefree, f d / (d : ℝ)) * (Real.log (P : ℝ) + 1) := by
    have h1 : ∀ q ∈ (Finset.Icc 1 P).filter Squarefree,
        (1 / (q : ℝ)) * ∑ d ∈ q.divisors, f d =
          ∑ d ∈ (Finset.Icc 1 P).filter Squarefree, if d ∣ q then f d / (q : ℝ) else 0 := by
      intro q hq
      obtain ⟨hqI, hsq⟩ := Finset.mem_filter.mp hq
      have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hqI).1; omega
      have hqP := (Finset.mem_Icc.mp hqI).2
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hset : ((Finset.Icc 1 P).filter Squarefree).filter (fun d => d ∣ q) = q.divisors := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, _⟩, hd⟩; exact ⟨hd, hq0⟩
        · rintro ⟨hd, _⟩
          have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hq0)
          exact ⟨⟨⟨hdpos, (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hd).trans hqP⟩,
            hsq.squarefree_of_dvd hd⟩, hd⟩
      rw [hset]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun d hd => ?_
    obtain ⟨hdI, _⟩ := Finset.mem_filter.mp hd
    have hd1 := (Finset.mem_Icc.mp hdI).1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    rw [← Finset.sum_filter]
    have hinner : ∑ q ∈ ((Finset.Icc 1 P).filter Squarefree).filter (fun q => d ∣ q),
        f d / (q : ℝ) ≤ (f d / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 P, (1 : ℝ) / (m : ℝ) := by
      have hmaps : ∀ q ∈ ((Finset.Icc 1 P).filter Squarefree).filter (fun q => d ∣ q),
          q / d ∈ Finset.Icc 1 P := by
        intro q hq
        have hqI := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have hqd := (Finset.mem_filter.mp hq).2
        have hq1 := (Finset.mem_Icc.mp hqI).1
        have hqP := (Finset.mem_Icc.mp hqI).2
        have hdle : d ≤ q := Nat.le_of_dvd (by omega) hqd
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos hdle (by omega), (Nat.div_le_self q d).trans hqP⟩
      have hinj : Set.InjOn (fun q => q / d)
          ↑(((Finset.Icc 1 P).filter Squarefree).filter (fun q => d ∣ q)) := by
        intro q1 h1 q2 h2 hdiv
        dsimp only at hdiv
        have hd1' := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have hd2' := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        rw [← Nat.mul_div_cancel' hd1', ← Nat.mul_div_cancel' hd2', hdiv]
      calc ∑ q ∈ ((Finset.Icc 1 P).filter Squarefree).filter (fun q => d ∣ q), f d / (q : ℝ)
          = ∑ q ∈ ((Finset.Icc 1 P).filter Squarefree).filter (fun q => d ∣ q),
              (f d / (d : ℝ)) * (1 / ((q / d : ℕ) : ℝ)) := by
            refine Finset.sum_congr rfl fun q hq => ?_
            have hqd := (Finset.mem_filter.mp hq).2
            have heq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mul_div_cancel' hqd).symm
            rw [heq]; ring
        _ = (f d / (d : ℝ)) *
            ∑ m ∈ (((Finset.Icc 1 P).filter Squarefree).filter (fun q => d ∣ q)).image (fun q : ℕ => q / d),
              (1 : ℝ) / (m : ℝ) := by
            rw [← Finset.mul_sum, Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) hinj]
        _ ≤ (f d / (d : ℝ)) * ∑ m ∈ Finset.Icc 1 P, (1 : ℝ) / (m : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
                (fun _ _ _ => by positivity)) (div_nonneg (hf_nn d) hdpos.le)
    exact hinner.trans (mul_le_mul_of_nonneg_left (harmonic_le_log_add_one P hP)
      (div_nonneg (hf_nn d) hdpos.le))
  refine hswap.trans ?_
  have hf_sum : ∑ d ∈ (Finset.Icc 1 P).filter Squarefree, f d / (d : ℝ) ≤ Real.exp 8 := by
    have hprod : ∑ d ∈ (Finset.Icc 1 P).filter Squarefree, f d / (d : ℝ) ≤
        ∏ p ∈ Nat.primesLE P, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * (((p : ℝ) - 1) ^ 2))) := by
      rw [Finset.prod_one_add]
      have hmaps : ∀ d ∈ (Finset.Icc 1 P).filter Squarefree, d.primeFactors ∈ (Nat.primesLE P).powerset := by
        intro d hd
        obtain ⟨hdI, _⟩ := Finset.mem_filter.mp hd
        have hd1 := (Finset.mem_Icc.mp hdI).1
        have hdP := (Finset.mem_Icc.mp hdI).2
        refine Finset.mem_powerset.mpr fun p hp => Nat.mem_primesLE.mpr
          ⟨(Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hdP,
            Nat.prime_of_mem_primeFactors hp⟩
      have hinj : Set.InjOn (fun d : ℕ => d.primeFactors) ↑((Finset.Icc 1 P).filter Squarefree) := by
        intro d1 h1 d2 h2 heq
        dsimp only at heq
        have hsq1 := (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).2
        have hsq2 := (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).2
        rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, heq]
      have hterm : ∀ d ∈ (Finset.Icc 1 P).filter Squarefree,
          f d / (d : ℝ) = ∏ p ∈ d.primeFactors,
            ((2 * (p : ℝ) - 1) / ((p : ℝ) * (((p : ℝ) - 1) ^ 2))) := by
        intro d hd
        have hsq := (Finset.mem_filter.mp hd).2
        have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
          conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsq]
          push_cast; rfl
        dsimp [f]
        rw [hd_prod, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [div_div, mul_comm (((p : ℝ) - 1) ^ 2) (p : ℝ)]
      rw [Finset.sum_congr rfl hterm]
      have hsum_img := (Finset.sum_image (f := fun T : Finset ℕ =>
        ∏ p ∈ T, ((2 * (p : ℝ) - 1) / ((p : ℝ) * (((p : ℝ) - 1) ^ 2)))) hinj).symm
      rw [hsum_img]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun T hT _ =>
        Finset.prod_nonneg fun p hp => by
          have h2 : (2 : ℝ) ≤ p := by
            exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_powerset.mp hT hp)).two_le
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hnum : (0 : ℝ) < 2 * (p : ℝ) - 1 := by linarith
          positivity
    exact hprod.trans (prod_one_add_inv_sq_le_exp_two (Nat.primesLE P)
      (fun p hp => Nat.prime_of_mem_primesLE hp))
  exact mul_le_mul_of_nonneg_right hf_sum (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ P by exact_mod_cast hP); linarith)
lemma sum_ord2_rpow_tail_le {E : ℕ} {α : ℝ} (hE : 1 ≤ E) (hα : 1 / 2 ≤ α)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q ∧ E < ord2 q) :
    ∑ q ∈ S, ((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ α))) ≤
      Real.exp 22 * (2 : ℝ) ^ 60 * (Real.log ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α) := by
  set K : ℕ := Nat.log 2 (S.sup ord2 + 1) + 1
  have hcover : S ⊆ (Finset.range K).biUnion
      (fun m => S.filter (fun q => 2 ^ m * E < ord2 q ∧ ord2 q ≤ 2 ^ (m + 1) * E)) := by
    intro q hq
    have hgt := (hS q hq).2.2
    set r : ℕ := (ord2 q - 1) / E
    have hr1 : 1 ≤ r := Nat.div_pos (by omega) (by omega)
    set m : ℕ := Nat.log 2 r
    have hm_lt : m < K := by
      have hr_le : r ≤ S.sup ord2 := (Nat.div_le_self _ E).trans
        (le_trans (Nat.sub_le _ 1) (Finset.le_sup (f := ord2) hq))
      have : Nat.log 2 r ≤ Nat.log 2 (S.sup ord2 + 1) := Nat.log_mono_right (by omega)
      omega
    refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm_lt, Finset.mem_filter.mpr ⟨hq, ?_, ?_⟩⟩
    · have h1 : 2 ^ m ≤ r := Nat.pow_log_le_self 2 (by omega)
      have h2 : r * E ≤ ord2 q - 1 := Nat.div_mul_le_self _ E
      have h3 : 2 ^ m * E ≤ r * E := Nat.mul_le_mul_right E h1
      omega
    · have h1 : r < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
      have h2 : ord2 q - 1 < (r + 1) * E := by
        have hdiv : E * r + (ord2 q - 1) % E = ord2 q - 1 := Nat.div_add_mod (ord2 q - 1) E
        have hmod := Nat.mod_lt (ord2 q - 1) (show 0 < E by omega)
        nlinarith
      have h3 : (r + 1) * E ≤ 2 ^ (m + 1) * E := Nat.mul_le_mul_right E h1
      omega
  have hsum_dyadic : ∑ q ∈ S, ((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ α))) ≤
      ∑ m ∈ Finset.range K,
        (Real.exp 22 * (Real.log (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2) ^ 8) /
          (((2 ^ m * E : ℕ) : ℝ) ^ α) := by
    calc _ ≤ ∑ q ∈ (Finset.range K).biUnion
            (fun m => S.filter (fun q => 2 ^ m * E < ord2 q ∧ ord2 q ≤ 2 ^ (m + 1) * E)),
              ((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ α))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
      _ ≤ ∑ m ∈ Finset.range K,
            ∑ q ∈ S.filter (fun q => 2 ^ m * E < ord2 q ∧ ord2 q ≤ 2 ^ (m + 1) * E),
              ((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ α))) :=
          sum_biUnion_le_of_nonneg (fun _ => by positivity)
      _ ≤ ∑ m ∈ Finset.range K,
            (Real.exp 22 * (Real.log (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2) ^ 8) /
              (((2 ^ m * E : ℕ) : ℝ) ^ α) := by
          refine Finset.sum_le_sum fun m _ => ?_
          set Sm := S.filter (fun q => 2 ^ m * E < ord2 q ∧ ord2 q ≤ 2 ^ (m + 1) * E)
          have hlow : ∀ q ∈ Sm,
              ((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ α))) ≤
                ((q : ℝ) / ((q.totient : ℝ) ^ 2)) / (((2 ^ m * E : ℕ) : ℝ) ^ α) := by
            intro q hq
            have hlo := (Finset.mem_filter.mp hq).2.1
            rw [div_div]
            apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
            · have hpos : (0 : ℝ) < (q.totient : ℝ) := by
                have hodd := (hS q (Finset.mem_filter.mp hq).1).1
                have hqpos : 0 < q := by obtain ⟨t, rfl⟩ := hodd; omega
                exact_mod_cast Nat.totient_pos.mpr hqpos
              have hmpos : (0 : ℝ) < (2 ^ m * E : ℕ) := by positivity
              positivity
            · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
              exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlo.le) (by linarith)
          refine (Finset.sum_le_sum hlow).trans ?_
          rw [← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact erdos_ord2_sum (x := 2 ^ (m + 1) * E)
            (Nat.mul_pos (pow_pos (by norm_num) _) hE) Sm fun q hq => by
            obtain ⟨hqS, _, hhi⟩ := Finset.mem_filter.mp hq
            exact ⟨(hS q hqS).1, (hS q hqS).2.1, hhi⟩
  refine hsum_dyadic.trans ?_
  have hlog_step : ∀ m : ℕ,
      Real.log (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2 ≤
        2 * ((m : ℝ) + 2) * (Real.log ((E : ℝ) + 2) + 2) := by
    intro m
    have hEpos : (1 : ℝ) ≤ E := by exact_mod_cast hE
    have hlogE : 0 ≤ Real.log ((E : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h1 : (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) ≤ (2 : ℝ) ^ (2 * m + 2) * ((E : ℝ) + 2) ^ 2 := by
      push_cast
      have : (2 : ℝ) ^ (2 * m + 2) = ((2 : ℝ) ^ (m + 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
      rw [this, mul_pow]
      have h2ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      nlinarith
    have hlog1 : Real.log (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) ≤
        (2 * (m : ℝ) + 2) * Real.log 2 + 2 * Real.log ((E : ℝ) + 2) := by
      calc Real.log (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2)
          ≤ Real.log ((2 : ℝ) ^ (2 * m + 2) * ((E : ℝ) + 2) ^ 2) :=
            Real.log_le_log (by positivity) h1
        _ = Real.log ((2 : ℝ) ^ (2 * m + 2)) + Real.log (((E : ℝ) + 2) ^ 2) :=
            Real.log_mul (by positivity) (by positivity)
        _ = ((2 * m + 2 : ℕ) : ℝ) * Real.log 2 + (2 : ℕ) * Real.log ((E : ℝ) + 2) := by
            rw [Real.log_pow, Real.log_pow]
        _ = (2 * (m : ℝ) + 2) * Real.log 2 + 2 * Real.log ((E : ℝ) + 2) := by push_cast; ring
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hpoly_exp : ∀ m : ℕ, (((m : ℝ) + 2) ^ 8) / ((2 : ℝ) ^ ((m : ℝ) * α)) ≤
      (32 : ℝ) ^ 8 * ((15 / 16 : ℝ) ^ m) := by
    intro m
    have hm_le : (m : ℝ) + 2 ≤ 32 * ((33 / 32 : ℝ) ^ m) := by
      have hbern : 1 + (m : ℝ) * (1 / 32 : ℝ) ≤ (1 + (1 / 32 : ℝ)) ^ m :=
        one_add_mul_le_pow (by norm_num) m
      rw [show (1 : ℝ) + 1 / 32 = 33 / 32 by norm_num] at hbern
      linarith
    have hpow8 : ((m : ℝ) + 2) ^ 8 ≤ (32 : ℝ) ^ 8 * (((33 / 32 : ℝ) ^ 8) ^ m) := by
      calc ((m : ℝ) + 2) ^ 8 ≤ (32 * ((33 / 32 : ℝ) ^ m)) ^ 8 :=
            pow_le_pow_left₀ (by positivity) hm_le 8
        _ = (32 : ℝ) ^ 8 * (((33 / 32 : ℝ) ^ 8) ^ m) := by rw [mul_pow, pow_right_comm]
    have hden : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ m ≤ (2 : ℝ) ^ ((m : ℝ) * α) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) m, ← Real.rpow_mul (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hratio : ((33 / 32 : ℝ) ^ 8) / ((2 : ℝ) ^ (1 / 2 : ℝ)) ≤ 15 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : (((33 / 32 : ℝ) ^ 8)) ^ 2 ≤ ((15 / 16 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [sq_nonneg (((33 / 32 : ℝ) ^ 8) - (15 / 16 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)),
        show (0 : ℝ) ≤ (33 / 32 : ℝ) ^ 8 by positivity,
        show (0 : ℝ) ≤ (15 / 16 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) by positivity]
    calc (((m : ℝ) + 2) ^ 8) / ((2 : ℝ) ^ ((m : ℝ) * α))
        ≤ ((32 : ℝ) ^ 8 * (((33 / 32 : ℝ) ^ 8) ^ m)) / (((2 : ℝ) ^ (1 / 2 : ℝ)) ^ m) :=
          div_le_div₀ (by positivity) hpow8 (by positivity) hden
      _ = (32 : ℝ) ^ 8 * (((33 / 32 : ℝ) ^ 8) / ((2 : ℝ) ^ (1 / 2 : ℝ))) ^ m := by
          rw [mul_div_assoc, ← div_pow]
      _ ≤ (32 : ℝ) ^ 8 * ((15 / 16 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio m) (by positivity)
  have hEpos : (0 : ℝ) < E := by exact_mod_cast hE
  have hlogE_nn : 0 ≤ Real.log ((E : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hterm : ∀ m ∈ Finset.range K,
      (Real.exp 22 * (Real.log (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2) ^ 8) /
          (((2 ^ m * E : ℕ) : ℝ) ^ α) ≤
        (Real.exp 22 * (2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * (Real.log ((E : ℝ) + 2) + 2) ^ 8 /
          ((E : ℝ) ^ α)) * ((15 / 16 : ℝ) ^ m) := by
    intro m _
    have hden : (((2 ^ m * E : ℕ) : ℝ) ^ α) = (2 : ℝ) ^ ((m : ℝ) * α) * ((E : ℝ) ^ α) := by
      push_cast
      rw [Real.mul_rpow (by positivity) hEpos.le, ← Real.rpow_natCast (2 : ℝ) m,
        ← Real.rpow_mul (by norm_num)]
    have hnum : (Real.log (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2) ^ 8 ≤
        (2 : ℝ) ^ 8 * (((m : ℝ) + 2) ^ 8) * (Real.log ((E : ℝ) + 2) + 2) ^ 8 := by
      have hnn : 0 ≤ Real.log (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2 := by
        have hge1 : (1 : ℝ) ≤ (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) := by
          nlinarith [sq_nonneg (((2 ^ (m + 1) * E : ℕ) : ℝ))]
        linarith [Real.log_nonneg hge1]
      calc (Real.log (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2) ^ 8
          ≤ (2 * ((m : ℝ) + 2) * (Real.log ((E : ℝ) + 2) + 2)) ^ 8 :=
            pow_le_pow_left₀ hnn (hlog_step m) 8
        _ = (2 : ℝ) ^ 8 * (((m : ℝ) + 2) ^ 8) * (Real.log ((E : ℝ) + 2) + 2) ^ 8 := by ring
    rw [hden]
    calc (Real.exp 22 * (Real.log (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2) ^ 8) /
          ((2 : ℝ) ^ ((m : ℝ) * α) * (E : ℝ) ^ α)
        ≤ (Real.exp 22 * ((2 : ℝ) ^ 8 * (((m : ℝ) + 2) ^ 8) * (Real.log ((E : ℝ) + 2) + 2) ^ 8)) /
            ((2 : ℝ) ^ ((m : ℝ) * α) * (E : ℝ) ^ α) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hnum (Real.exp_pos 22).le
      _ = (Real.exp 22 * (2 : ℝ) ^ 8 * (Real.log ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α)) *
            ((((m : ℝ) + 2) ^ 8) / ((2 : ℝ) ^ ((m : ℝ) * α))) := by ring
      _ ≤ (Real.exp 22 * (2 : ℝ) ^ 8 * (Real.log ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α)) *
            ((32 : ℝ) ^ 8 * ((15 / 16 : ℝ) ^ m)) :=
          mul_le_mul_of_nonneg_left (hpoly_exp m) (by positivity)
      _ = (Real.exp 22 * (2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * (Real.log ((E : ℝ) + 2) + 2) ^ 8 /
            ((E : ℝ) ^ α)) * ((15 / 16 : ℝ) ^ m) := by ring
  have hgeom : ∑ m ∈ Finset.range K, (15 / 16 : ℝ) ^ m ≤ 16 := by
    rw [geom_sum_eq (by norm_num : (15 / 16 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (15 / 16 : ℝ) ^ K := by positivity
    have halg : ((15 / 16 : ℝ) ^ K - 1) / (15 / 16 - 1) = 16 * (1 - (15 / 16 : ℝ) ^ K) := by ring
    linarith
  calc ∑ m ∈ Finset.range K,
        (Real.exp 22 * (Real.log (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2) ^ 8) /
          (((2 ^ m * E : ℕ) : ℝ) ^ α)
      ≤ ∑ m ∈ Finset.range K,
          (Real.exp 22 * (2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * (Real.log ((E : ℝ) + 2) + 2) ^ 8 /
            ((E : ℝ) ^ α)) * ((15 / 16 : ℝ) ^ m) :=
        Finset.sum_le_sum hterm
    _ = (Real.exp 22 * (2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * (Real.log ((E : ℝ) + 2) + 2) ^ 8 /
          ((E : ℝ) ^ α)) * ∑ m ∈ Finset.range K, (15 / 16 : ℝ) ^ m := by
        rw [← Finset.mul_sum]
    _ ≤ (Real.exp 22 * (2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * (Real.log ((E : ℝ) + 2) + 2) ^ 8 /
          ((E : ℝ) ^ α)) * 16 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ Real.exp 22 * (2 : ℝ) ^ 60 * (Real.log ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α) := by
        have hconst : (2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * 16 ≤ (2 : ℝ) ^ 60 := by norm_num
        have hfac : 0 ≤ Real.exp 22 * (Real.log ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α) := by
          positivity
        calc (Real.exp 22 * (2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * (Real.log ((E : ℝ) + 2) + 2) ^ 8 /
              ((E : ℝ) ^ α)) * 16
            = (Real.exp 22 * (Real.log ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α)) *
                ((2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * 16) := by ring
          _ ≤ (Real.exp 22 * (Real.log ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α)) * (2 : ℝ) ^ 60 :=
              mul_le_mul_of_nonneg_left hconst hfac
          _ = Real.exp 22 * (2 : ℝ) ^ 60 * (Real.log ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α) := by
              ring
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex
namespace Gallagher
lemma totient_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_pr := hT a (Finset.mem_insert_self a s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes ha_pr (hs_pr p hp)).mpr fun h => ha (h ▸ hp)
    rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime ha_pr,
      ih hs_pr, Finset.prod_insert ha]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real
namespace Gallagher
lemma sum_log_div_prime_dyadic (j : ℕ) (_hj : 1 ≤ j) :
    ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
      Real.log (p : ℝ) / (p : ℝ) ≤ 4 * Real.log 2 := by
  have h1 : ∀ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
      Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / (2 ^ j : ℝ) := by
    intro p hp
    obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
    have hlo : (2 : ℝ) ^ j < (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hpI).1
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    exact div_le_div_of_nonneg_left hlog_nn (by positivity) hlo.le
  calc ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
        Real.log (p : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
          Real.log (p : ℝ) / (2 ^ j : ℝ) := Finset.sum_le_sum h1
    _ = (∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime, Real.log (p : ℝ)) /
          (2 ^ j : ℝ) := by rw [← Finset.sum_div]
    _ ≤ (Chebyshev.theta (2 ^ (j + 1) : ℕ)) / (2 ^ j : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
          Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le))
        intro p hp
        obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
        exact Nat.mem_primesLE.mpr ⟨(Finset.mem_Ioc.mp hpI).2, hpr⟩
    _ ≤ (Real.log 4 * ((2 ^ (j + 1) : ℕ) : ℝ)) / (2 ^ j : ℝ) :=
        div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)) (by positivity)
    _ = 4 * Real.log 2 := by
        have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        rw [hlog4, Nat.cast_pow, Nat.cast_ofNat, pow_succ]
        have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [h2j]
        ring
lemma sum_log_div_prime_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ m.primeFactors, Real.log (p : ℝ) / (p : ℝ) ≤
      4 * Real.log (Real.log (m : ℝ) + 2) + 2 := by
  have hm0 : m ≠ 0 := by omega
  have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  set z : ℕ := max 2 ⌈Real.log (m : ℝ)⌉₊
  have hz2 : 2 ≤ z := le_max_left _ _
  have hz_ge : Real.log (m : ℝ) ≤ (z : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 ⌈Real.log (m : ℝ)⌉₊)
  have hz_le : (z : ℝ) ≤ Real.log (m : ℝ) + 2 := by
    have hceil : (⌈Real.log (m : ℝ)⌉₊ : ℝ) < Real.log (m : ℝ) + 1 := Nat.ceil_lt_add_one hlogm_nn
    have hmax : (z : ℝ) = max (2 : ℝ) (⌈Real.log (m : ℝ)⌉₊ : ℝ) := by dsimp [z]; push_cast; rfl
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  rw [← Finset.sum_filter_add_sum_filter_not m.primeFactors (fun p => p ≤ z)]
  have hsmall : ∑ p ∈ m.primeFactors.filter (fun p => p ≤ z), Real.log (p : ℝ) / (p : ℝ) ≤
      4 * Real.log (Real.log (m : ℝ) + 2) + 1 := by
    set K : ℕ := Nat.log 2 z
    have hK1 : 1 ≤ K := Nat.le_log_of_pow_le (by norm_num) (by simpa using hz2)
    have hsub1 : m.primeFactors.filter (fun p => p ≤ z) ⊆ Nat.primesLE z := by
      intro p hp
      obtain ⟨hpm, hpz⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hpz, Nat.prime_of_mem_primeFactors hpm⟩
    have hsub2 : Nat.primesLE z ⊆
        ({2} : Finset ℕ) ∪ (Finset.Icc 1 K).biUnion
          (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
      intro p hp
      have ⟨hpz, hpr⟩ := Nat.mem_primesLE.mp hp
      rcases eq_or_lt_of_le hpr.two_le with rfl | hp2
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self 2)
      · refine Finset.mem_union_right _ ?_
        refine Finset.mem_biUnion.mpr ⟨Nat.log 2 (p - 1), ?_, ?_⟩
        · exact Finset.mem_Icc.mpr ⟨Nat.le_log_of_pow_le (by norm_num) (by omega),
            Nat.log_mono_right (by omega)⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpr⟩
          · have := Nat.pow_log_le_self 2 (by omega : p - 1 ≠ 0); omega
          · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1); omega
    have hf_nn : ∀ p : ℕ, 0 ≤ Real.log (p : ℝ) / (p : ℝ) := fun p => by
      by_cases hp0 : p = 0
      · subst hp0; simp
      · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hp0)) (Nat.cast_nonneg _)
    have hstep1 : ∑ p ∈ m.primeFactors.filter (fun p => p ≤ z), Real.log (p : ℝ) / (p : ℝ) ≤
        Real.log 2 / 2 + ∑ j ∈ Finset.Icc 1 K, (4 * Real.log 2) := by
      calc _ ≤ ∑ p ∈ ({2} : Finset ℕ) ∪ (Finset.Icc 1 K).biUnion
              (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime),
                Real.log (p : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (hsub1.trans hsub2) (fun p _ _ => hf_nn p)
        _ ≤ (∑ p ∈ ({2} : Finset ℕ), Real.log (p : ℝ) / (p : ℝ)) +
            ∑ p ∈ (Finset.Icc 1 K).biUnion
              (fun j => (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime),
                Real.log (p : ℝ) / (p : ℝ) := sum_union_le_of_nonneg hf_nn
        _ ≤ Real.log 2 / 2 + ∑ j ∈ Finset.Icc 1 K,
              ∑ p ∈ (Finset.Ioc (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime,
                Real.log (p : ℝ) / (p : ℝ) := by
            simp only [Finset.sum_singleton, Nat.cast_ofNat]
            exact add_le_add le_rfl (sum_biUnion_le_of_nonneg hf_nn)
        _ ≤ Real.log 2 / 2 + ∑ j ∈ Finset.Icc 1 K, (4 * Real.log 2) :=
            add_le_add le_rfl (Finset.sum_le_sum fun j hj =>
              sum_log_div_prime_dyadic j (Finset.mem_Icc.mp hj).1)
    have hKlog : (K : ℝ) * Real.log 2 ≤ Real.log (z : ℝ) := by
      have h2K : (2 : ℝ) ^ K ≤ (z : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : z ≠ 0)
      have h := Real.log_le_log (by positivity) h2K
      rwa [Real.log_pow] at h
    have hsumK : ∑ _j ∈ Finset.Icc 1 K, (4 * Real.log 2) = 4 * ((K : ℝ) * Real.log 2) := by
      rw [Finset.sum_const, Nat.card_Icc, show K + 1 - 1 = K by omega, nsmul_eq_mul]; ring
    have hlogz : Real.log (z : ℝ) ≤ Real.log (Real.log (m : ℝ) + 2) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < z)) hz_le
    have hlog2 : Real.log 2 / 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlarge : ∑ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ z), Real.log (p : ℝ) / (p : ℝ) ≤ 1 := by
    set Lset := m.primeFactors.filter (fun p => ¬ p ≤ z)
    have hzpos : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
    have hprod_le : (∏ p ∈ Lset, p) ≤ m := by
      have hdvd : (∏ p ∈ Lset, p) ∣ m :=
        Finset.prod_primes_dvd m
          (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
          (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      exact Nat.le_of_dvd (by omega) hdvd
    have h1 : ∀ p ∈ Lset, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (p : ℝ) / (z : ℝ) := by
      intro p hp
      have hgt : z < p := by have := (Finset.mem_filter.mp hp).2; omega
      have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt.le)
      exact div_le_div_of_nonneg_left hlog_nn hzpos (by exact_mod_cast hgt.le)
    have hsum_log : ∑ p ∈ Lset, Real.log (p : ℝ) = Real.log ((∏ p ∈ Lset, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
    have hprod_pos : (0 : ℝ) < (∏ p ∈ Lset, p : ℕ) := by
      exact_mod_cast Finset.prod_pos fun p hp =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
    calc ∑ p ∈ Lset, Real.log (p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ Lset, Real.log (p : ℝ) / (z : ℝ) := Finset.sum_le_sum h1
      _ = (∑ p ∈ Lset, Real.log (p : ℝ)) / (z : ℝ) := by rw [← Finset.sum_div]
      _ = Real.log ((∏ p ∈ Lset, p : ℕ) : ℝ) / (z : ℝ) := by rw [hsum_log]
      _ ≤ Real.log (m : ℝ) / (z : ℝ) :=
          div_le_div_of_nonneg_right (Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)) hzpos.le
      _ ≤ 1 := (div_le_one hzpos).mpr hz_ge
  linarith
lemma div_totient_eq_prod_primeFactors {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) / (m.totient : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hcast : (m.totient : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have hq := Nat.totient_eq_mul_prod_factors m
    have hcast_q : ((m.totient : ℚ) : ℝ) =
        (((m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by exact_mod_cast hq
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
      Rat.cast_one, Rat.cast_inv] using hcast_q
  rw [hcast, div_mul_eq_div_div, div_self hmpos.ne', one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1]
lemma sum_sqfree_divisors_inv_totient {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors.filter Squarefree, (1 : ℝ) / (d.totient : ℝ) =
      (m : ℝ) / (m.totient : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  rw [div_totient_eq_prod_primeFactors hm]
  have hprod : ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
      ∏ p ∈ m.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp1]; ring
  rw [hprod, Finset.prod_one_add]
  symm
  refine Finset.sum_nbij' (fun T : Finset ℕ => ∏ p ∈ T, p) (fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hsub := Finset.mem_powerset.mp hT
    have hpr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hm0⟩, ?_⟩
    · exact Finset.prod_primes_dvd m (fun p hp => (hpr p hp).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors (hsub hp))
    · exact Nat.squarefree_iff_prime_squarefree.mpr fun p hp hsq => by
        have hprod_ne : (∏ q ∈ T, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hpr q hq).ne_zero
        rw [← sq] at hsq
        have hfac := (Nat.Prime.pow_dvd_iff_le_factorization hp hprod_ne).mp hsq
        rw [Nat.factorization_prod (fun q hq => (hpr q hq).ne_zero), Finsupp.finsetSum_apply] at hfac
        have hsum_le : ∑ q ∈ T, (q.factorization p) ≤ 1 := by
          by_cases hpT : p ∈ T
          · rw [← Finset.add_sum_erase _ _ hpT]
            have h1 : p.factorization p = 1 := hp.factorization_self
            have h2 : ∑ q ∈ T.erase p, q.factorization p = 0 :=
              Finset.sum_eq_zero fun q hq => by
                have hqpr := hpr q (Finset.mem_of_mem_erase hq)
                have hne : q ≠ p := Finset.ne_of_mem_erase hq
                exact Nat.factorization_eq_zero_of_not_dvd
                  (fun hd => hne (((Nat.prime_dvd_prime_iff_eq hp hqpr).mp hd).symm))
            omega
          · have h2 : ∑ q ∈ T, q.factorization p = 0 :=
              Finset.sum_eq_zero fun q hq => by
                have hqpr := hpr q hq
                have hne : q ≠ p := fun h => hpT (h ▸ hq)
                exact Nat.factorization_eq_zero_of_not_dvd
                  (fun hd => hne (((Nat.prime_dvd_prime_iff_eq hp hqpr).mp hd).symm))
            omega
        omega
  · intro d hd
    exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hm0)
  · intro T hT
    exact primeFactors_prod_of_prime (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp))
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2
  · intro T hT
    have hpr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
    rw [totient_prod_primes hpr]
    push_cast
    rw [one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [one_div, Nat.cast_sub (hpr p hp).one_lt.le, Nat.cast_one]
lemma sum_log_div_totient_sqfree {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors.filter Squarefree, Real.log (d : ℝ) / (d.totient : ℝ) =
      ((m : ℝ) / (m.totient : ℝ)) * ∑ p ∈ m.primeFactors, Real.log (p : ℝ) / (p : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hbij : ∑ d ∈ m.divisors.filter Squarefree, Real.log (d : ℝ) / (d.totient : ℝ) =
      ∑ T ∈ m.primeFactors.powerset,
        (∑ p ∈ T, Real.log (p : ℝ)) * ∏ r ∈ T, ((1 : ℝ) / ((r : ℝ) - 1)) := by
    symm
    refine Finset.sum_nbij' (fun T : Finset ℕ => ∏ p ∈ T, p) (fun d => d.primeFactors)
      ?_ ?_ ?_ ?_ ?_
    · intro T hT
      have hsub := Finset.mem_powerset.mp hT
      have hpr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hm0⟩, ?_⟩
      · exact Finset.prod_primes_dvd m (fun p hp => (hpr p hp).prime)
          (fun p hp => Nat.dvd_of_mem_primeFactors (hsub hp))
      · exact Nat.squarefree_iff_prime_squarefree.mpr fun p hp hsq => by
          have hprod_ne : (∏ q ∈ T, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hpr q hq).ne_zero
          rw [← sq] at hsq
          have hfac := (Nat.Prime.pow_dvd_iff_le_factorization hp hprod_ne).mp hsq
          rw [Nat.factorization_prod (fun q hq => (hpr q hq).ne_zero), Finsupp.finsetSum_apply] at hfac
          have hsum_le : ∑ q ∈ T, (q.factorization p) ≤ 1 := by
            by_cases hpT : p ∈ T
            · rw [← Finset.add_sum_erase _ _ hpT]
              have h1 : p.factorization p = 1 := hp.factorization_self
              have h2 : ∑ q ∈ T.erase p, q.factorization p = 0 :=
                Finset.sum_eq_zero fun q hq => by
                  have hqpr := hpr q (Finset.mem_of_mem_erase hq)
                  have hne : q ≠ p := Finset.ne_of_mem_erase hq
                  exact Nat.factorization_eq_zero_of_not_dvd
                    (fun hd => hne (((Nat.prime_dvd_prime_iff_eq hp hqpr).mp hd).symm))
              omega
            · have h2 : ∑ q ∈ T, q.factorization p = 0 :=
                Finset.sum_eq_zero fun q hq => by
                  have hqpr := hpr q hq
                  have hne : q ≠ p := fun h => hpT (h ▸ hq)
                  exact Nat.factorization_eq_zero_of_not_dvd
                    (fun hd => hne (((Nat.prime_dvd_prime_iff_eq hp hqpr).mp hd).symm))
              omega
          omega
    · intro d hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hm0)
    · intro T hT
      exact primeFactors_prod_of_prime (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp))
    · intro d hd
      exact Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2
    · intro T hT
      have hpr : ∀ p ∈ T, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hT hp)
      rw [totient_prod_primes hpr, Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (hpr p hp).ne_zero)]
      rw [div_eq_mul_inv]
      congr 1
      push_cast
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [one_div, Nat.cast_sub (hpr p hp).one_lt.le, Nat.cast_one]
  rw [hbij]
  have hswap : ∑ T ∈ m.primeFactors.powerset,
      (∑ p ∈ T, Real.log (p : ℝ)) * ∏ r ∈ T, ((1 : ℝ) / ((r : ℝ) - 1)) =
      ∑ p ∈ m.primeFactors, Real.log (p : ℝ) *
        ∑ T ∈ m.primeFactors.powerset.filter (fun T => p ∈ T),
          ∏ r ∈ T, ((1 : ℝ) / ((r : ℝ) - 1)) := by
    have h1 : ∀ T ∈ m.primeFactors.powerset,
        (∑ p ∈ T, Real.log (p : ℝ)) * ∏ r ∈ T, ((1 : ℝ) / ((r : ℝ) - 1)) =
          ∑ p ∈ m.primeFactors, if p ∈ T then
            Real.log (p : ℝ) * ∏ r ∈ T, ((1 : ℝ) / ((r : ℝ) - 1)) else 0 := by
      intro T hT
      rw [← Finset.sum_filter, Finset.sum_mul]
      have hfilt : m.primeFactors.filter (fun p => p ∈ T) = T := by
        ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hp => Finset.mem_powerset.mp hT hp
      rw [hfilt]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hinner : ∑ T ∈ m.primeFactors.powerset.filter (fun T => p ∈ T),
      ∏ r ∈ T, ((1 : ℝ) / ((r : ℝ) - 1)) =
      ((1 : ℝ) / ((p : ℝ) - 1)) * ∏ r ∈ m.primeFactors.erase p, (1 + (1 : ℝ) / ((r : ℝ) - 1)) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_nbij' (fun T => T.erase p) (fun U => insert p U) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨hsub, _⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_powerset.mpr (Finset.erase_subset_erase p (Finset.mem_powerset.mp hsub))
    · intro U hU
      have hsub := Finset.mem_powerset.mp hU
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.mem_insert_self p U⟩
      exact Finset.insert_subset hp (hsub.trans (Finset.erase_subset p m.primeFactors))
    · intro T hT
      exact Finset.insert_erase (Finset.mem_filter.mp hT).2
    · intro U hU
      have hpU : p ∉ U := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hU h)).1 rfl
      exact Finset.erase_insert hpU
    · intro T hT
      exact (Finset.mul_prod_erase T _ (Finset.mem_filter.mp hT).2).symm
  rw [hinner, div_totient_eq_prod_primeFactors hm, ← Finset.mul_prod_erase m.primeFactors _ hp]
  have hprod_eq : ∏ r ∈ m.primeFactors.erase p, (1 + (1 : ℝ) / ((r : ℝ) - 1)) =
      ∏ r ∈ m.primeFactors.erase p, ((r : ℝ) / ((r : ℝ) - 1)) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have h2 : (2 : ℝ) ≤ r := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).two_le
    have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hr1]; ring
  rw [hprod_eq]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1]
theorem n_div_totient_trunc {m Λ : ℕ} (hm : 1 ≤ m) (hΛ : 2 ≤ Λ)
    (hlog : 2 * (4 * Real.log (Real.log (m : ℝ) + 2) + 2) ≤ Real.log (Λ : ℝ)) :
    (m : ℝ) / (m.totient : ℝ) ≤
      4 * ∑ d ∈ m.divisors.filter (fun d => Odd d ∧ Squarefree d ∧ d ≤ Λ),
        (1 : ℝ) / (d.totient : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  set a : ℕ := m.factorization 2
  set m0 : ℕ := m / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ m := Nat.ordProj_dvd m 2
  have hm_eq : 2 ^ a * m0 = m := Nat.mul_div_cancel' h2a_dvd
  have hm0_dvd : m0 ∣ m := ⟨2 ^ a, by linarith⟩
  have hm0_pos : 1 ≤ m0 :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm_eq; omega
  have hm0_le : m0 ≤ m := Nat.le_of_dvd (by omega) hm0_dvd
  have hm0_odd : Odd m0 := by
    rw [Nat.odd_iff]
    by_contra h
    have h2dvd : 2 ∣ m0 := by omega
    have h2a1 : 2 ^ (a + 1) ∣ m := by
      obtain ⟨t, ht⟩ := h2dvd
      refine ⟨t, ?_⟩
      rw [← hm_eq, ht, pow_succ]; ring
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mp h2a1
    omega
  have hm_le_2m0 : (m : ℝ) / (m.totient : ℝ) ≤ 2 * ((m0 : ℝ) / (m0.totient : ℝ)) := by
    rw [div_totient_eq_prod_primeFactors hm, div_totient_eq_prod_primeFactors hm0_pos]
    have hsub : m.primeFactors ⊆ insert 2 m0.primeFactors := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      rw [← hm_eq] at hpd
      rcases hpr.dvd_mul.mp hpd with h2 | hm0d
      · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp (hpr.dvd_of_dvd_pow h2)
        rw [hp2]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hpr, hm0d, by omega⟩)
    have h2_nmem : 2 ∉ m0.primeFactors := by
      intro h2m
      have h2d := Nat.dvd_of_mem_primeFactors h2m
      obtain ⟨t, ht⟩ := hm0_odd; omega
    calc ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))
        ≤ ∏ p ∈ insert 2 m0.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
          rw [← Finset.prod_sdiff hsub]
          refine le_mul_of_one_le_left (Finset.prod_nonneg fun p hp => by
            have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity) (Finset.one_le_prod fun p hp => by
            have hmem := (Finset.mem_sdiff.mp hp).1
            have h2 : (2 : ℝ) ≤ p := by
              rcases Finset.mem_insert.mp hmem with rfl | hpm
              · norm_num
              · exact_mod_cast (Nat.prime_of_mem_primeFactors hpm).two_le
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            rw [one_le_div hp1]; linarith)
      _ = 2 * ∏ p ∈ m0.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
          rw [Finset.prod_insert h2_nmem]; norm_num
  have hlogΛ_pos : 0 < Real.log (Λ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Λ))
  have htail : ∑ d ∈ (m0.divisors.filter Squarefree).filter (fun d => ¬ d ≤ Λ),
      (1 : ℝ) / (d.totient : ℝ) ≤ (1 / 2 : ℝ) * ((m0 : ℝ) / (m0.totient : ℝ)) := by
    have hmarkov : ∀ d ∈ (m0.divisors.filter Squarefree).filter (fun d => ¬ d ≤ Λ),
        (1 : ℝ) / (d.totient : ℝ) ≤ (Real.log (d : ℝ) / (d.totient : ℝ)) / Real.log (Λ : ℝ) := by
      intro d hd
      have hdΛ : (Λ : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by have := (Finset.mem_filter.mp hd).2; omega : Λ ≤ d)
      have hlogd : Real.log (Λ : ℝ) ≤ Real.log (d : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < Λ)) hdΛ
      have h1 : (1 : ℝ) ≤ Real.log (d : ℝ) / Real.log (Λ : ℝ) := (one_le_div hlogΛ_pos).mpr hlogd
      calc (1 : ℝ) / (d.totient : ℝ)
          = (1 : ℝ) * ((1 : ℝ) / (d.totient : ℝ)) := by ring
        _ ≤ (Real.log (d : ℝ) / Real.log (Λ : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (Real.log (d : ℝ) / (d.totient : ℝ)) / Real.log (Λ : ℝ) := by ring
    calc ∑ d ∈ (m0.divisors.filter Squarefree).filter (fun d => ¬ d ≤ Λ), (1 : ℝ) / (d.totient : ℝ)
        ≤ ∑ d ∈ (m0.divisors.filter Squarefree).filter (fun d => ¬ d ≤ Λ),
            (Real.log (d : ℝ) / (d.totient : ℝ)) / Real.log (Λ : ℝ) := Finset.sum_le_sum hmarkov
      _ = (∑ d ∈ (m0.divisors.filter Squarefree).filter (fun d => ¬ d ≤ Λ),
            Real.log (d : ℝ) / (d.totient : ℝ)) / Real.log (Λ : ℝ) := by rw [← Finset.sum_div]
      _ ≤ (∑ d ∈ m0.divisors.filter Squarefree, Real.log (d : ℝ) / (d.totient : ℝ)) /
            Real.log (Λ : ℝ) := by
          apply div_le_div_of_nonneg_right _ hlogΛ_pos.le
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d hd _ => ?_
          have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) (by omega)
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast hdpos)) (Nat.cast_nonneg _)
      _ = (((m0 : ℝ) / (m0.totient : ℝ)) * ∑ p ∈ m0.primeFactors, Real.log (p : ℝ) / (p : ℝ)) /
            Real.log (Λ : ℝ) := by rw [sum_log_div_totient_sqfree hm0_pos]
      _ ≤ (((m0 : ℝ) / (m0.totient : ℝ)) * (Real.log (Λ : ℝ) / 2)) / Real.log (Λ : ℝ) := by
          apply div_le_div_of_nonneg_right _ hlogΛ_pos.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hlog_mono : Real.log (Real.log (m0 : ℝ) + 2) ≤ Real.log (Real.log (m : ℝ) + 2) := by
            have h1 : Real.log (m0 : ℝ) ≤ Real.log (m : ℝ) :=
              Real.log_le_log (by exact_mod_cast hm0_pos) (by exact_mod_cast hm0_le)
            have hnn : 0 ≤ Real.log (m0 : ℝ) := Real.log_nonneg (by exact_mod_cast hm0_pos)
            exact Real.log_le_log (by linarith) (by linarith)
          linarith [sum_log_div_prime_le hm0_pos]
      _ = (1 / 2 : ℝ) * ((m0 : ℝ) / (m0.totient : ℝ)) := by field_simp [hlogΛ_pos.ne']
  have hsplit := Finset.sum_filter_add_sum_filter_not (m0.divisors.filter Squarefree)
    (fun d => d ≤ Λ) (fun d => (1 : ℝ) / (d.totient : ℝ))
  rw [sum_sqfree_divisors_inv_totient hm0_pos] at hsplit
  have hm0_le2 : (m0 : ℝ) / (m0.totient : ℝ) ≤
      2 * ∑ d ∈ (m0.divisors.filter Squarefree).filter (fun d => d ≤ Λ),
        (1 : ℝ) / (d.totient : ℝ) := by linarith
  have hsub_div : (m0.divisors.filter Squarefree).filter (fun d => d ≤ Λ) ⊆
      m.divisors.filter (fun d => Odd d ∧ Squarefree d ∧ d ≤ Λ) := by
    intro d hd
    obtain ⟨hd1, hdΛ⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdd, hdsq⟩ := Finset.mem_filter.mp hd1
    have hd_dvd_m0 := Nat.dvd_of_mem_divisors hdd
    have hd_odd : Odd d := by
      rw [Nat.odd_iff]
      by_contra h
      have h2 : 2 ∣ d := by omega
      have h2m0 : 2 ∣ m0 := h2.trans hd_dvd_m0
      obtain ⟨t, ht⟩ := hm0_odd; omega
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd_m0.trans hm0_dvd, hm0⟩, hd_odd, hdsq, hdΛ⟩
  have hsum_mono : ∑ d ∈ (m0.divisors.filter Squarefree).filter (fun d => d ≤ Λ), (1 : ℝ) / (d.totient : ℝ) ≤
      ∑ d ∈ m.divisors.filter (fun d => Odd d ∧ Squarefree d ∧ d ≤ Λ), (1 : ℝ) / (d.totient : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_div (fun _ _ _ => by positivity)
  linarith
theorem rkk_totient_dvd_avg {k L f : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L) (hkL : k ≤ 2 ^ L)
    (hf_odd : Odd f) (hf_sq : Squarefree f) :
    ∑ n ∈ (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => n ≠ 0 ∧ (f : ℤ) ∣ n),
      (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ)) ≤
      Real.exp 22 * (2 : ℝ) ^ 80 * (L : ℝ) ^ (2 * k) *
        (1 / ((ord2 f : ℝ) ^ (1 / 2 : ℝ)) + (Real.log ((L : ℝ) + 2) + 1) / (L : ℝ)) := by
  set Λ : ℕ := 100 * (2 * L + 2) ^ 10
  have hΛ2 : 2 ≤ Λ := by
    have : 1 ≤ (2 * L + 2) ^ 10 := one_le_pow₀ (by omega)
    dsimp [Λ]; omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hΛ_ok : ∀ m : ℕ, 1 ≤ m → m ≤ k * 2 ^ L →
      2 * (4 * Real.log (Real.log (m : ℝ) + 2) + 2) ≤ Real.log (Λ : ℝ) := by
    intro m hm1 hmle
    have hm_le2 : (m : ℝ) ≤ (2 : ℝ) ^ (2 * L) := by
      have hnat : m ≤ 2 ^ (2 * L) := by
        calc m ≤ k * 2 ^ L := hmle
          _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul_right _ hkL
          _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
      exact_mod_cast hnat
    have hlogm : Real.log (m : ℝ) ≤ 2 * (L : ℝ) := by
      calc Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ (2 * L)) :=
            Real.log_le_log (by exact_mod_cast hm1) hm_le2
        _ = ((2 * L : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * L)
        _ ≤ 2 * (L : ℝ) := by
            push_cast; have := Real.log_two_lt_d9; nlinarith
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    have hlog_mono : Real.log (Real.log (m : ℝ) + 2) ≤ Real.log (2 * (L : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog100 : (4 : ℝ) ≤ Real.log 100 := by
      have he4 : Real.exp 4 ≤ 100 := by
        have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h2 : Real.exp 4 = (Real.exp 1) ^ 4 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        calc (Real.exp 1) ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 4
          _ ≤ 100 := by norm_num
      calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
        _ ≤ Real.log 100 := Real.log_le_log (Real.exp_pos 4) he4
    have hlogΛ : Real.log (Λ : ℝ) = Real.log 100 + 10 * Real.log (2 * (L : ℝ) + 2) := by
      dsimp [Λ]; push_cast
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have hlog2L_nn : 0 ≤ Real.log (2 * (L : ℝ) + 2) := Real.log_nonneg (by linarith)
    linarith
  set Nset := (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => n ≠ 0 ∧ (f : ℤ) ∣ n)
  set Dset := (Finset.Icc 1 Λ).filter (fun d => Odd d ∧ Squarefree d)
  have hswap : ∑ n ∈ Nset, (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ)) ≤
      4 * ∑ d ∈ Dset, (1 / (d.totient : ℝ)) *
        ∑ n ∈ (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n),
          (rkk k L n : ℝ) := by
    have h1 : ∀ n ∈ Nset, (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ)) ≤
        4 * ∑ d ∈ Dset, if (d : ℤ) ∣ n then (rkk k L n : ℝ) / (d.totient : ℝ) else 0 := by
      intro n hn
      obtain ⟨hnI, hne0, _⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hne0)
      have hnle : n.natAbs ≤ k * 2 ^ L := by
        have hI := Finset.mem_Icc.mp hnI
        have hcast : ((k * 2 ^ L : ℕ) : ℤ) = (k : ℤ) * 2 ^ L := by push_cast; rfl
        omega
      have h7 := n_div_totient_trunc hn1 hΛ2 (hΛ_ok n.natAbs hn1 hnle)
      have hsub_d : n.natAbs.divisors.filter (fun d : ℕ => Odd d ∧ Squarefree d ∧ d ≤ Λ) ⊆
          Dset.filter (fun d : ℕ => (d : ℤ) ∣ n) := by
        intro d hd
        obtain ⟨hdd, hodd, hsq, hdΛ⟩ := Finset.mem_filter.mp hd
        have hd_dvd := Nat.dvd_of_mem_divisors hdd
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd hn1
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdΛ⟩, hodd, hsq⟩,
          Int.natCast_dvd.mpr hd_dvd⟩
      calc (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ))
          ≤ (rkk k L n : ℝ) * (4 * ∑ d ∈ n.natAbs.divisors.filter (fun d : ℕ => Odd d ∧ Squarefree d ∧ d ≤ Λ),
              (1 : ℝ) / (d.totient : ℝ)) := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg _)
        _ ≤ (rkk k L n : ℝ) * (4 * ∑ d ∈ Dset.filter (fun d : ℕ => (d : ℤ) ∣ n),
              (1 : ℝ) / (d.totient : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub_d (fun _ _ _ => by positivity)) (by norm_num)
        _ = 4 * ∑ d ∈ Dset.filter (fun d : ℕ => (d : ℤ) ∣ n), (rkk k L n : ℝ) / (d.totient : ℝ) := by
            rw [mul_left_comm, Finset.mul_sum]
            exact congrArg (4 * ·) (Finset.sum_congr rfl fun d _ => by ring)
        _ = 4 * ∑ d ∈ Dset, if (d : ℤ) ∣ n then (rkk k L n : ℝ) / (d.totient : ℝ) else 0 := by
            rw [Finset.sum_filter (s := Dset)]
    calc ∑ n ∈ Nset, (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ))
        ≤ ∑ n ∈ Nset, (4 * ∑ d ∈ Dset, if (d : ℤ) ∣ n then (rkk k L n : ℝ) / (d.totient : ℝ) else 0) :=
          Finset.sum_le_sum h1
      _ = 4 * ∑ d ∈ Dset, ∑ n ∈ Nset, if (d : ℤ) ∣ n then (rkk k L n : ℝ) / (d.totient : ℝ) else 0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ 4 * ∑ d ∈ Dset, (1 / (d.totient : ℝ)) *
            ∑ n ∈ (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n),
              (rkk k L n : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
          have hsub_n : Nset.filter (fun n => (d : ℤ) ∣ n) ⊆
              (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n) := by
            intro n hn
            obtain ⟨hnN, hdn⟩ := Finset.mem_filter.mp hn
            obtain ⟨hnI, _, hfn⟩ := Finset.mem_filter.mp hnN
            refine Finset.mem_filter.mpr ⟨hnI, ?_⟩
            exact Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp hfn) (Int.natCast_dvd.mp hdn))
          have hrew : ∑ n ∈ Nset.filter (fun n => (d : ℤ) ∣ n), (rkk k L n : ℝ) / (d.totient : ℝ) =
              ∑ n ∈ Nset.filter (fun n => (d : ℤ) ∣ n), (1 / (d.totient : ℝ)) * (rkk k L n : ℝ) :=
            Finset.sum_congr rfl fun _ _ => by ring
          rw [hrew]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub_n (fun _ _ _ => by positivity)
  refine hswap.trans ?_
  have hodd_lcm : ∀ d ∈ Dset, Odd (Nat.lcm f d) := by
    intro d hd
    have hd_odd := (Finset.mem_filter.mp hd).2.1
    rw [Nat.odd_iff] at hd_odd hf_odd ⊢
    by_contra h
    have h2 : 2 ∣ Nat.lcm f d := by omega
    have h2' := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two
      (Nat.lcm_ne_zero (by omega) (by omega))).mp h2
    rw [Nat.factorization_lcm (by omega) (by omega), Finsupp.sup_apply] at h2'
    have hf2 : f.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
    have hd2 : d.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
    simp [hf2, hd2] at h2'
  have hinner_le : ∀ d ∈ Dset,
      (1 / (d.totient : ℝ)) *
        ∑ n ∈ (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n),
          (rkk k L n : ℝ) ≤
        ((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)))) *
          ((L : ℝ) ^ (2 * k) / ((ord2 f : ℝ) ^ (1 / 2 : ℝ))) +
        ((d : ℝ) / ((d.totient : ℝ) ^ 2)) * ((L : ℝ) ^ (2 * k) / (L : ℝ)) := by
    intro d hd
    have hd_odd := (Finset.mem_filter.mp hd).2.1
    have hlab := hodd_lcm d hd
    have h5 : (∑ n ∈ (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n),
        (rkk k L n : ℝ)) ≤ (L : ℝ) ^ (2 * k) / (ord2 (Nat.lcm f d) : ℝ) + (L : ℝ) ^ (2 * k) / (L : ℝ) := by
      have hraw : (∑ n ∈ (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n),
          (rkk k L n : ℝ)) ≤ (L : ℝ) ^ (2 * k - 1) * (((L / ord2 (Nat.lcm f d) : ℕ) : ℝ) + 1) := by
        exact_mod_cast rkk_dvd_sum_le hk hlab
      have hdiv_le : ((L / ord2 (Nat.lcm f d) : ℕ) : ℝ) ≤ (L : ℝ) / (ord2 (Nat.lcm f d) : ℝ) := by
        have hepos : (0 : ℝ) < ord2 (Nat.lcm f d) := by exact_mod_cast ord2_pos_of_odd hlab
        rw [le_div_iff₀ hepos]; exact_mod_cast Nat.div_mul_le_self L (ord2 (Nat.lcm f d))
      have hLpow : (L : ℝ) ^ (2 * k - 1) * (L : ℝ) = (L : ℝ) ^ (2 * k) := by
        rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
      have hLdiv : (L : ℝ) ^ (2 * k - 1) = (L : ℝ) ^ (2 * k) / (L : ℝ) := by
        rw [eq_div_iff hLpos.ne', hLpow]
      calc _ ≤ (L : ℝ) ^ (2 * k - 1) * ((L : ℝ) / (ord2 (Nat.lcm f d) : ℝ) + 1) :=
            hraw.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        _ = ((L : ℝ) ^ (2 * k - 1) * (L : ℝ)) / (ord2 (Nat.lcm f d) : ℝ) + (L : ℝ) ^ (2 * k - 1) := by ring
        _ = (L : ℝ) ^ (2 * k) / (ord2 (Nat.lcm f d) : ℝ) + (L : ℝ) ^ (2 * k) / (L : ℝ) := by
            rw [hLpow, hLdiv]
    have hord_ge : ((ord2 f : ℝ) ^ (1 / 2 : ℝ)) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)) ≤
        (ord2 (Nat.lcm f d) : ℝ) := by
      have hf_le : (ord2 f : ℝ) ≤ ord2 (Nat.lcm f d) := by exact_mod_cast ord2_lcm_ge_left hf_odd hd_odd
      have hd_le : (ord2 d : ℝ) ≤ ord2 (Nat.lcm f d) := by
        rw [Nat.lcm_comm]; exact_mod_cast ord2_lcm_ge_left hd_odd hf_odd
      have hf_r : (ord2 f : ℝ) ^ (1 / 2 : ℝ) ≤ (ord2 (Nat.lcm f d) : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hf_le (by norm_num)
      have hd_r : (ord2 d : ℝ) ^ (1 / 2 : ℝ) ≤ (ord2 (Nat.lcm f d) : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hd_le (by norm_num)
      have hmul := mul_le_mul hf_r hd_r (by positivity) (by positivity)
      rw [← Real.rpow_add (by exact_mod_cast ord2_pos_of_odd hlab),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hmul
      exact hmul
    have hinv_le : (1 : ℝ) / (d.totient : ℝ) ≤ (d : ℝ) / ((d.totient : ℝ) ^ 2) := by
      have hdpos : 0 < d := by obtain ⟨t, rfl⟩ := hd_odd; omega
      have hφpos : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hdpos
      have hφle : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
      rw [div_le_div_iff₀ hφpos (pow_pos hφpos 2)]; nlinarith
    have hdiv_ord : (L : ℝ) ^ (2 * k) / (ord2 (Nat.lcm f d) : ℝ) ≤
        (L : ℝ) ^ (2 * k) / (((ord2 f : ℝ) ^ (1 / 2 : ℝ)) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast ord2_pos_of_odd hf_odd) _)
          (Real.rpow_pos_of_pos (by exact_mod_cast ord2_pos_of_odd hd_odd) _)) hord_ge
    calc (1 / (d.totient : ℝ)) *
          ∑ n ∈ (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n),
            (rkk k L n : ℝ)
        ≤ ((d : ℝ) / ((d.totient : ℝ) ^ 2)) *
            ((L : ℝ) ^ (2 * k) / (((ord2 f : ℝ) ^ (1 / 2 : ℝ)) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ))) +
              (L : ℝ) ^ (2 * k) / (L : ℝ)) :=
          mul_le_mul hinv_le (h5.trans (add_le_add hdiv_ord le_rfl))
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
      _ = ((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)))) *
            ((L : ℝ) ^ (2 * k) / ((ord2 f : ℝ) ^ (1 / 2 : ℝ))) +
          ((d : ℝ) / ((d.totient : ℝ) ^ 2)) * ((L : ℝ) ^ (2 * k) / (L : ℝ)) := by ring
  have hsum1 : ∑ d ∈ Dset, ((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)))) ≤
      Real.exp 22 * (2 : ℝ) ^ 77 := by
    rw [← Finset.sum_filter_add_sum_filter_not Dset (fun d => d = 1)]
    have hd1 : ∑ d ∈ Dset.filter (fun d => d = 1),
        ((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)))) ≤ 1 := by
      have hsub : Dset.filter (fun d => d = 1) ⊆ {1} := by
        intro d hd; exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hd).2
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
      simp [ord2_one]
    have hdgt1 : ∑ d ∈ Dset.filter (fun d => ¬ d = 1),
        ((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)))) ≤
        Real.exp 22 * (2 : ℝ) ^ 60 * (Real.log ((1 : ℝ) + 2) + 2) ^ 8 / ((1 : ℝ) ^ (1 / 2 : ℝ)) := by
      simpa only [Nat.cast_one] using
        sum_ord2_rpow_tail_le (E := 1) (α := 1 / 2) le_rfl le_rfl (Dset.filter (fun d => ¬ d = 1))
          fun d hd => by
            obtain ⟨hdD, hne1⟩ := Finset.mem_filter.mp hd
            obtain ⟨hdI, hodd, hsq⟩ := Finset.mem_filter.mp hdD
            have hd1' := (Finset.mem_Icc.mp hdI).1
            have hord2 := ord2_ge_two_of_odd_gt_one hodd (by omega)
            exact ⟨hodd, hsq, by omega⟩
    have hlog3 : Real.log ((1 : ℝ) + 2) + 2 ≤ 4 := by
      have h3le : Real.log 3 ≤ 2 := by
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by
          have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h2]; nlinarith
        calc Real.log 3 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h3
          _ = 2 := Real.log_exp 2
      have h12 : (1 : ℝ) + 2 = 3 := by norm_num
      rw [h12]; linarith
    have hpow4 : (Real.log ((1 : ℝ) + 2) + 2) ^ 8 ≤ (2 : ℝ) ^ 16 := by
      have hnn : 0 ≤ Real.log ((1 : ℝ) + 2) + 2 := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1 + 2); linarith
      calc (Real.log ((1 : ℝ) + 2) + 2) ^ 8 ≤ 4 ^ 8 := pow_le_pow_left₀ hnn hlog3 8
        _ = (2 : ℝ) ^ 16 := by norm_num
    rw [Real.one_rpow, div_one] at hdgt1
    have he22 : (1 : ℝ) ≤ Real.exp 22 := Real.one_le_exp (by norm_num)
    have hbd : Real.exp 22 * (2 : ℝ) ^ 60 * (Real.log ((1 : ℝ) + 2) + 2) ^ 8 ≤
        Real.exp 22 * (2 : ℝ) ^ 76 := by
      calc _ ≤ Real.exp 22 * (2 : ℝ) ^ 60 * (2 : ℝ) ^ 16 :=
            mul_le_mul_of_nonneg_left hpow4 (by positivity)
        _ = Real.exp 22 * (2 : ℝ) ^ 76 := by ring
    have h1_le : (1 : ℝ) ≤ Real.exp 22 * (2 : ℝ) ^ 76 := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ Real.exp 22 * (2 : ℝ) ^ 76 := mul_le_mul he22 (by norm_num) (by norm_num) (Real.exp_pos 22).le
    have h77 : Real.exp 22 * (2 : ℝ) ^ 76 + Real.exp 22 * (2 : ℝ) ^ 76 = Real.exp 22 * (2 : ℝ) ^ 77 := by ring
    exact (add_le_add hd1 (hdgt1.trans hbd)).trans (by linarith [h1_le, h77])
  have hsum2 : ∑ d ∈ Dset, ((d : ℝ) / ((d.totient : ℝ) ^ 2)) ≤
      Real.exp 8 * 20 * (Real.log ((L : ℝ) + 2) + 1) := by
    have hsub : Dset ⊆ (Finset.Icc 1 Λ).filter Squarefree := fun d hd => by
      obtain ⟨hI, _, hsq⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hI, hsq⟩
    have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (sum_sqfree_q_div_totient_sq_le Λ (by omega))
    have hlogΛ : Real.log (Λ : ℝ) + 1 ≤ 20 * (Real.log ((L : ℝ) + 2) + 1) := by
      have hlog100 : Real.log 100 ≤ 5 := by
        have h : (100 : ℝ) ≤ Real.exp 5 := by
          have h1' : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h5]
          calc (100 : ℝ) ≤ (27 / 10 : ℝ) ^ 5 := by norm_num
            _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1' 5
        calc Real.log 100 ≤ Real.log (Real.exp 5) := Real.log_le_log (by norm_num) h
          _ = 5 := Real.log_exp 5
      have hlog2L : Real.log (2 * (L : ℝ) + 2) ≤ Real.log 2 + Real.log ((L : ℝ) + 2) := by
        have hle : 2 * (L : ℝ) + 2 ≤ 2 * ((L : ℝ) + 2) := by linarith
        calc Real.log (2 * (L : ℝ) + 2) ≤ Real.log (2 * ((L : ℝ) + 2)) :=
              Real.log_le_log (by positivity) hle
          _ = Real.log 2 + Real.log ((L : ℝ) + 2) := Real.log_mul (by norm_num) (by positivity)
      have hlog_eq : Real.log (Λ : ℝ) = Real.log 100 + 10 * Real.log (2 * (L : ℝ) + 2) := by
        dsimp [Λ]; push_cast
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hlogL_nn : 0 ≤ Real.log ((L : ℝ) + 2) := Real.log_nonneg (by linarith)
      linarith
    calc _ ≤ Real.exp 8 * (Real.log (Λ : ℝ) + 1) := h1
      _ ≤ Real.exp 8 * (20 * (Real.log ((L : ℝ) + 2) + 1)) :=
          mul_le_mul_of_nonneg_left hlogΛ (Real.exp_pos 8).le
      _ = Real.exp 8 * 20 * (Real.log ((L : ℝ) + 2) + 1) := by ring
  have hc1 : 4 * (Real.exp 22 * (2 : ℝ) ^ 77) ≤ Real.exp 22 * (2 : ℝ) ^ 80 := by
    calc 4 * (Real.exp 22 * (2 : ℝ) ^ 77) = Real.exp 22 * (4 * (2 : ℝ) ^ 77) := by ring
      _ ≤ Real.exp 22 * (2 : ℝ) ^ 80 :=
          mul_le_mul_of_nonneg_left (by norm_num) (Real.exp_pos 22).le
  have hc2 : 4 * (Real.exp 8 * 20) ≤ Real.exp 22 * (2 : ℝ) ^ 80 := by
    have he : Real.exp 8 ≤ Real.exp 22 := Real.exp_le_exp.mpr (by norm_num)
    calc 4 * (Real.exp 8 * 20) = Real.exp 8 * 80 := by ring
      _ ≤ Real.exp 22 * (2 : ℝ) ^ 80 :=
          mul_le_mul he (by norm_num) (by norm_num) (Real.exp_pos 22).le
  calc 4 * ∑ d ∈ Dset, (1 / (d.totient : ℝ)) *
        ∑ n ∈ (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n),
          (rkk k L n : ℝ)
      ≤ 4 * ∑ d ∈ Dset, (((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)))) *
            ((L : ℝ) ^ (2 * k) / ((ord2 f : ℝ) ^ (1 / 2 : ℝ))) +
          ((d : ℝ) / ((d.totient : ℝ) ^ 2)) * ((L : ℝ) ^ (2 * k) / (L : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_le) (by norm_num)
    _ = (4 * ∑ d ∈ Dset, ((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ))))) *
          ((L : ℝ) ^ (2 * k) / ((ord2 f : ℝ) ^ (1 / 2 : ℝ))) +
        (4 * ∑ d ∈ Dset, ((d : ℝ) / ((d.totient : ℝ) ^ 2))) * ((L : ℝ) ^ (2 * k) / (L : ℝ)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]; ring
    _ ≤ (Real.exp 22 * (2 : ℝ) ^ 80) * ((L : ℝ) ^ (2 * k) / ((ord2 f : ℝ) ^ (1 / 2 : ℝ))) +
        (Real.exp 22 * (2 : ℝ) ^ 80 * (Real.log ((L : ℝ) + 2) + 1)) * ((L : ℝ) ^ (2 * k) / (L : ℝ)) := by
        have h1' : 4 * ∑ d ∈ Dset, ((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)))) ≤
            Real.exp 22 * (2 : ℝ) ^ 80 := (mul_le_mul_of_nonneg_left hsum1 (by norm_num)).trans hc1
        have h2' : 4 * ∑ d ∈ Dset, ((d : ℝ) / ((d.totient : ℝ) ^ 2)) ≤
            Real.exp 22 * (2 : ℝ) ^ 80 * (Real.log ((L : ℝ) + 2) + 1) := by
          have hnn : 0 ≤ Real.log ((L : ℝ) + 2) + 1 := by
            have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ (L : ℝ) + 2); linarith
          calc 4 * ∑ d ∈ Dset, ((d : ℝ) / ((d.totient : ℝ) ^ 2))
              ≤ 4 * (Real.exp 8 * 20 * (Real.log ((L : ℝ) + 2) + 1)) :=
                mul_le_mul_of_nonneg_left hsum2 (by norm_num)
            _ = (4 * (Real.exp 8 * 20)) * (Real.log ((L : ℝ) + 2) + 1) := by ring
            _ ≤ (Real.exp 22 * (2 : ℝ) ^ 80) * (Real.log ((L : ℝ) + 2) + 1) :=
                mul_le_mul_of_nonneg_right hc2 hnn
        exact add_le_add (mul_le_mul_of_nonneg_right h1' (by positivity))
          (mul_le_mul_of_nonneg_right h2' (by positivity))
    _ = Real.exp 22 * (2 : ℝ) ^ 80 * (L : ℝ) ^ (2 * k) *
          (1 / ((ord2 f : ℝ) ^ (1 / 2 : ℝ)) + (Real.log ((L : ℝ) + 2) + 1) / (L : ℝ)) := by ring
theorem rkk_totient_avg {k L : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L) (hkL : k ≤ 2 ^ L) :
    ∑ n ∈ (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => n ≠ 0),
      (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ)) ≤
      Real.exp 22 * (2 : ℝ) ^ 82 * (L : ℝ) ^ (2 * k) := by
  have h1 := rkk_totient_dvd_avg (f := 1) hk hL hkL odd_one squarefree_one
  have hfilt : (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => n ≠ 0 ∧ ((1 : ℕ) : ℤ) ∣ n) =
      (Finset.Icc (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => n ≠ 0) := by
    ext n; simp
  rw [hfilt, ord2_one, Nat.cast_one, Real.one_rpow, div_one] at h1
  refine h1.trans ?_
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hlog_le : (Real.log ((L : ℝ) + 2) + 1) / (L : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hLpos]
    have hlog : Real.log ((L : ℝ) + 2) ≤ (L : ℝ) + 1 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (L : ℝ) + 2)]
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have hfac : (1 : ℝ) + (Real.log ((L : ℝ) + 2) + 1) / (L : ℝ) ≤ 4 := by linarith
  calc Real.exp 22 * (2 : ℝ) ^ 80 * (L : ℝ) ^ (2 * k) *
        (1 + (Real.log ((L : ℝ) + 2) + 1) / (L : ℝ))
      ≤ Real.exp 22 * (2 : ℝ) ^ 80 * (L : ℝ) ^ (2 * k) * 4 :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
    _ = Real.exp 22 * (2 : ℝ) ^ 82 * (L : ℝ) ^ (2 * k) := by ring
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory ArithmeticFunction
namespace Gallagher
noncomputable def vonMangoldtSum (x : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ico 1 x, (vonMangoldt n : ℂ) * eC ((n : ℝ) * α)
noncomputable def oddPrimeLogSum (x : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ (Finset.range x).filter (fun p => p.Prime ∧ Odd p), (Real.log (p : ℝ) : ℂ) * eC ((p : ℝ) * α)
def majorArc (q a : ℕ) (Q : ℝ) : Set ℝ :=
  {α : ℝ | distInt (α - (a : ℝ) / (q : ℝ)) ≤ 1 / ((q : ℝ) * Q)}
def majorArcs (P : ℕ) (Q : ℝ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 P, ⋃ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q), majorArc q a Q
def largeGSet (L : ℕ) (η : ℝ) : Set ℝ :=
  {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - η) * (L : ℝ) ≤ ‖Gsum L α‖}
lemma continuous_eC_mul (c : ℝ) : Continuous (fun α : ℝ => eC (c * α)) := by
  unfold eC
  refine Complex.continuous_exp.comp ?_
  exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
lemma integral_eC_Icc_zero_one (m : ℤ) :
    ∫ α in Set.Icc (0 : ℝ) 1, eC ((m : ℝ) * α) = if m = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hm : m = 0
  · subst hm
    simp [eC_zero]
  · rw [if_neg hm]
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      have hm_c : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hm_c
    have hfun : (fun α : ℝ => eC ((m : ℝ) * α)) = (fun α : ℝ => Complex.exp (c * (α : ℂ))) := by
      ext α; unfold eC; congr 1; dsimp [c]; push_cast; ring
    rw [hfun]
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ)) / c) (Complex.exp (c * (α : ℂ))) α := by
      intro α _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c α := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul c
      have h2 := (h1.cexp).div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hint : IntervalIntegrable (fun α : ℝ => Complex.exp (c * (α : ℂ))) volume 0 1 :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hc1 : Complex.exp c = 1 := by
      have : c = (m : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [c]; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [hc1]
lemma parseval_finset_sum (S : Finset ℕ) (c : ℕ → ℂ) :
    ∫ α in Set.Icc (0 : ℝ) 1, ‖∑ n ∈ S, c n * eC ((n : ℝ) * α)‖ ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2 := by
  have hcont_c : Continuous (fun α : ℝ => ∑ n ∈ S, c n * eC ((n : ℝ) * α)) :=
    continuous_finsetSum S fun n _ => continuous_const.mul (continuous_eC_mul (n : ℝ))
  have hreal_c : (∫ α in Set.Icc (0 : ℝ) 1, ((‖∑ n ∈ S, c n * eC ((n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ n ∈ S, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have hpt : ∀ α : ℝ, ((‖∑ n ∈ S, c n * eC ((n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ S, ∑ m ∈ S, c n * star (c m) * eC ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
      intro α
      rw [Complex.sq_norm, ← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      rw [star_mul', ← eC_neg]
      calc c n * eC ((n : ℝ) * α) * (star (c m) * eC (-((m : ℝ) * α)))
          = c n * star (c m) * (eC ((n : ℝ) * α) * eC (-((m : ℝ) * α))) := by ring
        _ = c n * star (c m) * eC ((n : ℝ) * α + -((m : ℝ) * α)) := by rw [eC_add]
        _ = c n * star (c m) * eC ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by congr 2; push_cast; ring
    simp_rw [hpt]
    have hint_pair : ∀ n ∈ S, ∀ m ∈ S,
        IntegrableOn (fun α : ℝ => c n * star (c m) * eC ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α))
          (Set.Icc 0 1) volume := fun n _ m _ =>
      (continuous_const.mul (continuous_eC_mul _)).continuousOn.integrableOn_Icc
    rw [MeasureTheory.integral_finsetSum S (fun n hn =>
      integrable_finsetSum S fun m hm => hint_pair n hn m hm)]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [MeasureTheory.integral_finsetSum S (fun m hm => hint_pair n hn m hm)]
    have hterm : ∀ m ∈ S,
        ∫ α in Set.Icc (0 : ℝ) 1, c n * star (c m) * eC ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) =
          if m = n then ((‖c n‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro m _
      rw [MeasureTheory.integral_const_mul, integral_eC_Icc_zero_one ((n : ℤ) - (m : ℤ))]
      by_cases hmn : m = n
      · subst hmn
        simp [Complex.sq_norm, Complex.mul_conj]
      · have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
        simp [hne, hmn]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S n, if_pos hn]
  have hint_c : IntegrableOn (fun α : ℝ => ((‖∑ n ∈ S, c n * eC ((n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ))
      (Set.Icc (0 : ℝ) 1) volume :=
    (Complex.continuous_ofReal.comp (hcont_c.norm.pow 2)).continuousOn.integrableOn_Icc
  have hre := congrArg Complex.reCLM hreal_c
  rw [← Complex.reCLM.integral_comp_comm hint_c] at hre
  simp only [Complex.reCLM_apply, Complex.ofReal_re, Complex.re_sum] at hre
  exact hre
lemma norm_oddPrimeLogSum_sub_vonMangoldtSum_L2 {x : ℕ} (hx : 4 ≤ x) :
    ∫ α in Set.Icc (0 : ℝ) 1, ‖oddPrimeLogSum x α - vonMangoldtSum x α‖ ^ 2 ≤
      4 * (Real.log (x : ℝ)) ^ 2 * Real.sqrt (x : ℝ) := by
  let c : ℕ → ℂ := fun n =>
    if n.Prime ∧ Odd n then 0 else -((vonMangoldt n : ℝ) : ℂ)
  have hdiff : ∀ α : ℝ, oddPrimeLogSum x α - vonMangoldtSum x α =
      ∑ n ∈ Finset.Ico 1 x, c n * eC ((n : ℝ) * α) := by
    intro α
    unfold oddPrimeLogSum vonMangoldtSum
    have hfilt : (Finset.range x).filter (fun p => p.Prime ∧ Odd p) =
        (Finset.Ico 1 x).filter (fun p => p.Prime ∧ Odd p) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨hp, hpr, hodd⟩; exact ⟨⟨hpr.pos, hp⟩, hpr, hodd⟩
      · rintro ⟨⟨_, hp⟩, hpr, hodd⟩; exact ⟨hp, hpr, hodd⟩
    rw [hfilt, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [c]
    split_ifs with h
    · rw [vonMangoldt_apply_prime h.1]; ring
    · ring
  simp_rw [hdiff]
  rw [parseval_finset_sum]
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hterm : ∀ n ∈ Finset.Ico 1 x, ‖c n‖ ^ 2 ≤
      if n = 2 then (Real.log 2) ^ 2
      else if ¬ n.Prime then Real.log (x : ℝ) * vonMangoldt n else 0 := by
    intro n hn
    have hnx : n < x := (Finset.mem_Ico.mp hn).2
    dsimp [c]
    by_cases h2 : n = 2
    · subst h2
      have hnotodd : ¬ (Nat.Prime 2 ∧ Odd 2) := by rintro ⟨_, ⟨k, hk⟩⟩; omega
      rw [if_neg hnotodd, if_pos rfl, norm_neg, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg,
        vonMangoldt_apply_prime Nat.prime_two]
      exact le_rfl
    · rw [if_neg h2]
      by_cases hpr : n.Prime
      · have hodd : Odd n := hpr.odd_of_ne_two h2
        rw [if_pos ⟨hpr, hodd⟩, if_neg (not_not.mpr hpr), norm_zero, zero_pow (by norm_num)]
      · have hnot : ¬ (n.Prime ∧ Odd n) := fun h => hpr h.1
        rw [if_neg hnot, if_pos hpr, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg vonMangoldt_nonneg, sq]
        have hle : vonMangoldt n ≤ Real.log (x : ℝ) :=
          vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
            (by exact_mod_cast hnx.le))
        exact mul_le_mul_of_nonneg_right hle vonMangoldt_nonneg
  have hsum_le : ∑ n ∈ Finset.Ico 1 x, ‖c n‖ ^ 2 ≤
      (Real.log 2) ^ 2 + Real.log (x : ℝ) * (Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ)) := by
    calc ∑ n ∈ Finset.Ico 1 x, ‖c n‖ ^ 2
        ≤ ∑ n ∈ Finset.Ico 1 x,
            ((if n = 2 then (Real.log 2) ^ 2 else 0) +
              (if ¬ n.Prime then Real.log (x : ℝ) * vonMangoldt n else 0)) := by
          refine Finset.sum_le_sum fun n hn => (hterm n hn).trans ?_
          by_cases h2 : n = 2
          · subst h2; simp [Nat.prime_two]
          · simp [h2]
      _ = (∑ n ∈ Finset.Ico 1 x, if n = 2 then (Real.log 2) ^ 2 else 0) +
            ∑ n ∈ Finset.Ico 1 x, if ¬ n.Prime then Real.log (x : ℝ) * vonMangoldt n else 0 :=
          Finset.sum_add_distrib
      _ ≤ (Real.log 2) ^ 2 + Real.log (x : ℝ) * (Chebyshev.psi (x : ℝ) - Chebyshev.theta (x : ℝ)) := by
          have h2mem : (2 : ℕ) ∈ Finset.Ico 1 x := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          rw [Finset.sum_ite_eq' (Finset.Ico 1 x) 2, if_pos h2mem, ← Finset.sum_filter, ← Finset.mul_sum]
          apply add_le_add le_rfl
          apply mul_le_mul_of_nonneg_left _ hlogx_pos.le
          rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
          intro n hn
          obtain ⟨hnI, hnp⟩ := Finset.mem_filter.mp hn
          have hI := Finset.mem_Ico.mp hnI
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hnp⟩
  refine hsum_le.trans ?_
  have hpsi := (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx1)
  have hlog2_le : Real.log 2 ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ x))
  have hsq2 : (Real.log 2) ^ 2 ≤ (Real.log (x : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) hlog2_le 2
  have hsqrt1 : 1 ≤ Real.sqrt (x : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx1
  nlinarith [mul_le_mul_of_nonneg_left hpsi hlogx_pos.le, sq_nonneg (Real.log (x : ℝ))]
lemma continuous_distInt : Continuous distInt := by
  refine LipschitzWith.continuous (K := 1) fun x y => ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  have h1 : distInt x - distInt y ≤ |x - y| := by
    have h := distInt_sub_le x y
    have hxy : distInt (x - y) ≤ |x - y| := by
      have := distInt_le_abs_sub_int (x - y) 0; simpa using this
    linarith [show distInt x ≤ distInt y + distInt (x - y) by
      have := distInt_add_le y (x - y); simpa [add_sub_cancel] using this]
  have h2 : distInt y - distInt x ≤ |x - y| := by
    have hxy : distInt (y - x) ≤ |y - x| := by
      have := distInt_le_abs_sub_int (y - x) 0; simpa using this
    rw [abs_sub_comm] at hxy
    linarith [show distInt y ≤ distInt x + distInt (y - x) by
      have := distInt_add_le x (y - x); simpa [add_sub_cancel] using this]
  exact ⟨by linarith, h1⟩
lemma measurableSet_majorArc (q a : ℕ) (Q : ℝ) : MeasurableSet (majorArc q a Q) := by
  unfold majorArc
  exact isClosed_le (continuous_distInt.comp (continuous_id.sub continuous_const)) continuous_const
    |>.measurableSet
lemma measurableSet_majorArcs (P : ℕ) (Q : ℝ) : MeasurableSet (majorArcs P Q) := by
  unfold majorArcs
  refine Finset.measurableSet_biUnion _ fun q _ => Finset.measurableSet_biUnion _ fun a _ =>
    measurableSet_majorArc q a Q
lemma measurableSet_largeGSet (L : ℕ) (η : ℝ) : MeasurableSet (largeGSet L η) := by
  unfold largeGSet
  have hGcont : Continuous (fun α : ℝ => ‖Gsum L α‖) := by
    refine Continuous.norm ?_
    unfold Gsum
    exact continuous_finsetSum _ fun ν _ => continuous_eC_mul _
  exact measurableSet_Icc.inter (isClosed_le continuous_const hGcont).measurableSet
lemma integral_split_major_minor {f : ℝ → ℝ} (hf_int : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume)
    (P : ℕ) (Q : ℝ) (L : ℕ) (η : ℝ) :
    ∫ α in Set.Icc (0 : ℝ) 1, f α =
      (∫ α in Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q, f α) +
      (∫ α in (Set.Icc (0 : ℝ) 1 \ majorArcs P Q) ∩ largeGSet L η, f α) +
      (∫ α in (Set.Icc (0 : ℝ) 1 \ majorArcs P Q) \ largeGSet L η, f α) := by
  have hM := measurableSet_majorArcs P Q
  have hE := measurableSet_largeGSet L η
  have h1 : ∫ α in Set.Icc (0 : ℝ) 1, f α =
      (∫ α in Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q, f α) +
      (∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs P Q, f α) := by
    rw [← MeasureTheory.setIntegral_union
      (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ => h2.2 h1.2)
      (measurableSet_Icc.diff hM) (hf_int.mono_set Set.inter_subset_left)
      (hf_int.mono_set Set.sdiff_subset), Set.inter_union_sdiff]
  have hf_diff : IntegrableOn f (Set.Icc (0 : ℝ) 1 \ majorArcs P Q) volume :=
    hf_int.mono_set Set.sdiff_subset
  have h2 : ∫ α in Set.Icc (0 : ℝ) 1 \ majorArcs P Q, f α =
      (∫ α in (Set.Icc (0 : ℝ) 1 \ majorArcs P Q) ∩ largeGSet L η, f α) +
      (∫ α in (Set.Icc (0 : ℝ) 1 \ majorArcs P Q) \ largeGSet L η, f α) := by
    rw [← MeasureTheory.setIntegral_union
      (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ => h2.2 h1.2)
      ((measurableSet_Icc.diff hM).diff hE)
      (hf_diff.mono_set Set.inter_subset_left) (hf_diff.mono_set Set.sdiff_subset),
      Set.inter_union_sdiff]
  linarith
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Filter
namespace Gallagher
def RomanovMeanSquareStmt : Prop :=
  ∃ C_rom : ℝ, 0 < C_rom ∧ ∀ (x L : ℕ), 4 ≤ x → 1 ≤ L → 2 ^ L ≤ x →
    ∫ α in Set.Icc (0 : ℝ) 1, ‖vonMangoldtSum x α * Gsum L α‖ ^ 2 ≤
      C_rom * (x : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) * Real.log (x : ℝ))
def VaughanMinorArcStmt : Prop :=
  ∃ C_vau : ℝ, 0 < C_vau ∧ ∀ (x P : ℕ) (Q : ℝ) (α : ℝ),
    16 ≤ x → 1 ≤ P → (P : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) → Q = (x : ℝ) / (P : ℝ) →
    α ∉ majorArcs P Q →
    ‖vonMangoldtSum x α‖ ≤
      C_vau * (x : ℝ) * (Real.log (x : ℝ)) ^ 4 *
        ((P : ℝ) ^ (-(1 / 2 : ℝ)) + (x : ℝ) ^ (-(1 / 5 : ℝ)))
def MajorArcsMeanSquareStmt : Prop :=
  ∃ (C_maj c_maj θ₀ : ℝ), 0 < C_maj ∧ 0 < c_maj ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
    ∀ (k : ℕ) (θ : ℝ), 4 ≤ k → 0 < θ → θ ≤ θ₀ →
      ∀ᶠ x : ℕ in atTop,
        ∀ L : ℕ, Nat.sqrt k ≤ L → k ≤ 2 ^ L →
          k * 2 ^ L ≤ x / (Nat.log 2 x + 2) ^ 10 →
          Real.log (x : ℝ) / (2 * Real.log 2) ≤ (L : ℝ) →
          let P : ℕ := ⌊(x : ℝ) ^ θ⌋₊
          let Q : ℝ := (x : ℝ) / (P : ℝ)
          ∫ α in Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q,
            ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 ≤
            (2 + C_maj * (Real.exp (-c_maj / θ) +
              (Real.log ((Nat.sqrt k : ℝ) + 2) + 2) ^ 8 / (Nat.sqrt k : ℝ) +
              Real.exp (-(k : ℝ) / (8 * (Nat.sqrt k : ℝ))) *
                (Real.log (((Nat.sqrt k : ℝ) ^ 2) + 2) + 2) ^ 8 +
              θ)) * (x : ℝ) * (L : ℝ) ^ (2 * k)
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
namespace Gallagher
def mkTwoPowMultiset {k L : ℕ} (u : Fin k → Fin L) : Multiset ℕ :=
  Multiset.ofList (List.ofFn (fun i : Fin k => (u i : ℕ)))
lemma mkTwoPowMultiset_card {k L : ℕ} (u : Fin k → Fin L) :
    (mkTwoPowMultiset u).card = k := by
  unfold mkTwoPowMultiset
  simp
lemma mkTwoPowMultiset_two_mul_sum {k L : ℕ} (u : Fin k → Fin L) :
    2 * ((mkTwoPowMultiset u).map (fun i : ℕ => 2 ^ i)).sum = tupleSum u := by
  unfold mkTwoPowMultiset tupleSum
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [Function.comp_apply]
  rw [pow_succ]; ring
lemma norm_Gsum_le (L : ℕ) (α : ℝ) : ‖Gsum L α‖ ≤ (L : ℝ) := by
  unfold Gsum
  calc ‖∑ ν ∈ Finset.Icc 1 L, eC (((2 ^ ν : ℕ) : ℝ) * α)‖
      ≤ ∑ ν ∈ Finset.Icc 1 L, ‖eC (((2 ^ ν : ℕ) : ℝ) * α)‖ := norm_sum_le _ _
    _ = ∑ _ν ∈ Finset.Icc 1 L, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_eC _
    _ = (L : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, show L + 1 - 1 = L by omega, nsmul_eq_mul, mul_one]
lemma weighted_second_moment_le_parseval {k L N : ℕ} (hL : 1 ≤ L) :
    let v : ℕ → ℝ := fun j => if (2 * j + 1).Prime then Real.log (2 * j + 1 : ℕ) / 2 else 0
    let s : Multiset ℕ → ℕ := fun t => (t.map (fun i : ℕ => 2 ^ i)).sum
    let Q : Finset (Multiset ℕ) := (Finset.univ : Finset (Fin k → Fin L)).image mkTwoPowMultiset
    let a : Multiset ℕ → ℝ := fun t =>
      ((Finset.univ.filter (fun u : Fin k → Fin L => mkTwoPowMultiset u = t)).card : ℝ) /
        ((L : ℝ) ^ k)
    (∀ t ∈ Q, 0 ≤ a t ∧ t.card ≤ k ∧ 2 * s t ≤ k * 2 ^ L) ∧
    (∑ t ∈ Q, a t = 1) ∧
    4 * (L : ℝ) ^ (2 * k) *
      ∑ j ∈ Finset.range N, (∑ t ∈ Q, a t * (if s t ≤ j then v (j - s t) else 0)) ^ 2 ≤
      ∫ α in Set.Icc (0 : ℝ) 1, ‖oddPrimeLogSum (2 * N) α * (Gsum L α) ^ k‖ ^ 2 := by
  intro v s Q a
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hLk_pos : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hLpos k
  have hprops : ∀ t ∈ Q, 0 ≤ a t ∧ t.card ≤ k ∧ 2 * s t ≤ k * 2 ^ L := by
    intro t ht
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht
    refine ⟨by dsimp [a]; positivity, by rw [mkTwoPowMultiset_card], ?_⟩
    rw [show 2 * s (mkTwoPowMultiset u) = tupleSum u from mkTwoPowMultiset_two_mul_sum u]
    exact tupleSum_le u
  have hsum_a : ∑ t ∈ Q, a t = 1 := by
    dsimp [a]
    rw [← Finset.sum_div]
    have hfib : ∑ t ∈ Q, (Finset.univ.filter (fun u : Fin k → Fin L => mkTwoPowMultiset u = t)).card =
        (Finset.univ : Finset (Fin k → Fin L)).card := by
      symm
      exact Finset.card_eq_sum_card_fiberwise fun u _ => Finset.mem_image_of_mem mkTwoPowMultiset (Finset.mem_univ u)
    have hcard : ((Finset.univ : Finset (Fin k → Fin L)).card : ℝ) = (L : ℝ) ^ k := by
      simp [Fintype.card_fin]
    have hsum_cast : (∑ t ∈ Q, ((Finset.univ.filter (fun u : Fin k → Fin L => mkTwoPowMultiset u = t)).card : ℝ)) =
        (L : ℝ) ^ k := by
      rw [← Nat.cast_sum, hfib, hcard]
    rw [hsum_cast, div_self hLk_pos.ne']
  set M : ℕ := 2 * N + k * 2 ^ L + 1
  set Pset : Finset ℕ := (Finset.range (2 * N)).filter (fun p => p.Prime ∧ Odd p)
  let coeff : ℕ → ℂ := fun m =>
    ∑ x ∈ (Pset ×ˢ (Finset.univ : Finset (Fin k → Fin L))).filter (fun x => x.1 + tupleSum x.2 = m),
      (Real.log (x.1 : ℝ) : ℂ)
  have hexp : ∀ α : ℝ, oddPrimeLogSum (2 * N) α * (Gsum L α) ^ k =
      ∑ m ∈ Finset.range M, coeff m * eC ((m : ℝ) * α) := by
    intro α
    unfold oddPrimeLogSum
    rw [Gsum_pow_eq, Finset.sum_mul_sum, ← Finset.sum_product']
    have hterm : ∀ x : ℕ × (Fin k → Fin L),
        (Real.log (x.1 : ℝ) : ℂ) * eC ((x.1 : ℝ) * α) * eC ((tupleSum x.2 : ℝ) * α) =
          (Real.log (x.1 : ℝ) : ℂ) * eC (((x.1 + tupleSum x.2 : ℕ) : ℝ) * α) := by
      intro x
      rw [mul_assoc, ← eC_add]; congr 2; push_cast; ring
    simp_rw [hterm]
    have hmaps : ∀ x ∈ Pset ×ˢ (Finset.univ : Finset (Fin k → Fin L)),
        x.1 + tupleSum x.2 ∈ Finset.range M := by
      intro x hx
      have hp := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hx).1).1
      have hu := tupleSum_le x.2
      exact Finset.mem_range.mpr (by dsimp [M]; omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [coeff]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  have hcoeff_j : ∀ j ∈ Finset.range N,
      ‖coeff (2 * j + 1)‖ = 2 * (L : ℝ) ^ k *
        ∑ t ∈ Q, a t * (if s t ≤ j then v (j - s t) else 0) := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    have havg : 2 * (L : ℝ) ^ k * ∑ t ∈ Q, a t * (if s t ≤ j then v (j - s t) else 0) =
        ∑ u : Fin k → Fin L,
          if s (mkTwoPowMultiset u) ≤ j then 2 * v (j - s (mkTwoPowMultiset u)) else 0 := by
      have h1 : ∑ t ∈ Q, a t * (if s t ≤ j then v (j - s t) else 0) =
          (∑ t ∈ Q, ∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin L => mkTwoPowMultiset u = t),
            if s (mkTwoPowMultiset u) ≤ j then v (j - s (mkTwoPowMultiset u)) else 0) / (L : ℝ) ^ k := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hconst : ∑ u ∈ Finset.univ.filter (fun u : Fin k → Fin L => mkTwoPowMultiset u = t),
            (if s (mkTwoPowMultiset u) ≤ j then v (j - s (mkTwoPowMultiset u)) else 0) =
            ((Finset.univ.filter (fun u : Fin k → Fin L => mkTwoPowMultiset u = t)).card : ℝ) *
              (if s t ≤ j then v (j - s t) else 0) := by
          have hrew : ∀ u ∈ Finset.univ.filter (fun u : Fin k → Fin L => mkTwoPowMultiset u = t),
              (if s (mkTwoPowMultiset u) ≤ j then v (j - s (mkTwoPowMultiset u)) else 0) =
                (if s t ≤ j then v (j - s t) else 0) := by
            intro u hu; rw [(Finset.mem_filter.mp hu).2]
          rw [Finset.sum_congr rfl hrew, Finset.sum_const, nsmul_eq_mul]
        rw [hconst]; dsimp [a]; ring
      rw [h1, Finset.sum_fiberwise_of_maps_to (fun u _ => Finset.mem_image_of_mem mkTwoPowMultiset (Finset.mem_univ u))]
      rw [mul_assoc, mul_div_cancel₀ _ hLk_pos.ne', Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [havg]
    have hcoeff_eq : coeff (2 * j + 1) =
        ((∑ u : Fin k → Fin L,
          if s (mkTwoPowMultiset u) ≤ j then 2 * v (j - s (mkTwoPowMultiset u)) else 0 : ℝ) : ℂ) := by
      dsimp [coeff]
      rw [Complex.ofReal_sum, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only
      have hts : 2 * s (mkTwoPowMultiset u) = tupleSum u := mkTwoPowMultiset_two_mul_sum u
      by_cases hle : s (mkTwoPowMultiset u) ≤ j
      · rw [if_pos hle]
        set p0 : ℕ := 2 * (j - s (mkTwoPowMultiset u)) + 1
        have hp0_eq : p0 + tupleSum u = 2 * j + 1 := by
          dsimp [p0]; omega
        have hp0_lt : p0 < 2 * N := by dsimp [p0]; omega
        have hp0_odd : Odd p0 := ⟨j - s (mkTwoPowMultiset u), rfl⟩
        have huniq : ∀ p ∈ Pset, p + tupleSum u = 2 * j + 1 ↔ p = p0 := by
          intro p _; omega
        have hsum_p : ∑ p ∈ Pset, (if p + tupleSum u = 2 * j + 1 then (Real.log (p : ℝ) : ℂ) else 0) =
            if p0 ∈ Pset then (Real.log (p0 : ℝ) : ℂ) else 0 := by
          rw [Finset.sum_congr rfl fun p hp => by rw [if_congr (huniq p hp) rfl rfl]]
          rw [Finset.sum_ite_eq' Pset p0]
        rw [hsum_p]
        by_cases hpr : p0.Prime
        · have hp0_mem : p0 ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp0_lt, hpr, hp0_odd⟩
          rw [if_pos hp0_mem]
          dsimp [v, p0]
          rw [if_pos hpr]
          have h2mul : (2 : ℝ) * (Real.log (↑(2 * (j - s (mkTwoPowMultiset u)) + 1)) / 2) =
              Real.log (↑(2 * (j - s (mkTwoPowMultiset u)) + 1)) := by ring
          rw [h2mul]
        · have hp0_nmem : p0 ∉ Pset := fun h => hpr (Finset.mem_filter.mp h).2.1
          rw [if_neg hp0_nmem]
          dsimp [v, p0]
          rw [if_neg hpr]; simp
      · rw [if_neg hle, Complex.ofReal_zero]
        refine Finset.sum_eq_zero fun p _ => ?_
        have hne : p + tupleSum u ≠ 2 * j + 1 := by omega
        rw [if_neg hne]
    rw [hcoeff_eq, Complex.norm_real, Real.norm_of_nonneg]
    refine Finset.sum_nonneg fun u _ => ?_
    split_ifs
    · dsimp [v]; split_ifs with hpr
      · have h1 : (1 : ℝ) ≤ (2 * (j - s (mkTwoPowMultiset u)) + 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ _)
        have := Real.log_nonneg h1; linarith
      · norm_num
    · exact le_rfl
  refine ⟨hprops, hsum_a, ?_⟩
  simp_rw [hexp]
  rw [parseval_finset_sum]
  have hmaps_j : ∀ j ∈ Finset.range N, 2 * j + 1 ∈ Finset.range M := by
    intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_range.mpr (by dsimp [M]; omega)
  have hinj_j : Set.InjOn (fun j : ℕ => 2 * j + 1) ↑(Finset.range N) := fun _ _ _ _ h => by
    dsimp only at h; omega
  calc 4 * (L : ℝ) ^ (2 * k) *
        ∑ j ∈ Finset.range N, (∑ t ∈ Q, a t * (if s t ≤ j then v (j - s t) else 0)) ^ 2
      = ∑ j ∈ Finset.range N,
          (2 * (L : ℝ) ^ k * ∑ t ∈ Q, a t * (if s t ≤ j then v (j - s t) else 0)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2]; norm_num
    _ = ∑ j ∈ Finset.range N, ‖coeff (2 * j + 1)‖ ^ 2 :=
        Finset.sum_congr rfl fun j hj => by rw [hcoeff_j j hj]
    _ = ∑ m ∈ (Finset.range N).image (fun j : ℕ => 2 * j + 1), ‖coeff m‖ ^ 2 :=
        (Finset.sum_image (f := fun m : ℕ => ‖coeff m‖ ^ 2) hinj_j).symm
    _ ≤ ∑ m ∈ Finset.range M, ‖coeff m‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps_j)
          (fun _ _ _ => sq_nonneg _)
lemma oddPrime_integral_le_vonMangoldt_integral {x L k : ℕ} {t : ℝ} (hx : 4 ≤ x) (ht : 0 < t) :
    ∫ α in Set.Icc (0 : ℝ) 1, ‖oddPrimeLogSum x α * (Gsum L α) ^ k‖ ^ 2 ≤
      (1 + t) * (∫ α in Set.Icc (0 : ℝ) 1, ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2) +
      (1 + 1 / t) * (L : ℝ) ^ (2 * k) * (4 * (Real.log (x : ℝ)) ^ 2 * Real.sqrt (x : ℝ)) := by
  have hcont_S : Continuous (fun α : ℝ => oddPrimeLogSum x α) := by
    unfold oddPrimeLogSum
    exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_eC_mul (p : ℝ))
  have hcont_V : Continuous (fun α : ℝ => vonMangoldtSum x α) := by
    unfold vonMangoldtSum
    exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_eC_mul (n : ℝ))
  have hcont_G : Continuous (fun α : ℝ => (Gsum L α) ^ k) := by
    refine Continuous.pow ?_ k
    unfold Gsum
    exact continuous_finsetSum _ fun ν _ => continuous_eC_mul _
  have hint_lhs : IntegrableOn (fun α : ℝ => ‖oddPrimeLogSum x α * (Gsum L α) ^ k‖ ^ 2) (Set.Icc 0 1) volume :=
    ((hcont_S.mul hcont_G).norm.pow 2).continuousOn.integrableOn_Icc
  have hint_V : IntegrableOn (fun α : ℝ => ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2) (Set.Icc 0 1) volume :=
    ((hcont_V.mul hcont_G).norm.pow 2).continuousOn.integrableOn_Icc
  have hint_D : IntegrableOn (fun α : ℝ => ‖oddPrimeLogSum x α - vonMangoldtSum x α‖ ^ 2) (Set.Icc 0 1) volume :=
    ((hcont_S.sub hcont_V).norm.pow 2).continuousOn.integrableOn_Icc
  have hint_rhs : IntegrableOn (fun α : ℝ =>
      (1 + t) * ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 +
        (1 + 1 / t) * (L : ℝ) ^ (2 * k) * ‖oddPrimeLogSum x α - vonMangoldtSum x α‖ ^ 2)
      (Set.Icc 0 1) volume :=
    ((continuous_const.mul ((hcont_V.mul hcont_G).norm.pow 2)).add
      (continuous_const.mul ((hcont_S.sub hcont_V).norm.pow 2))).continuousOn.integrableOn_Icc
  have hpt : ∀ α : ℝ,
      ‖oddPrimeLogSum x α * (Gsum L α) ^ k‖ ^ 2 ≤
        (1 + t) * ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 +
        (1 + 1 / t) * (L : ℝ) ^ (2 * k) * ‖oddPrimeLogSum x α - vonMangoldtSum x α‖ ^ 2 := by
    intro α
    set A : ℝ := ‖vonMangoldtSum x α * (Gsum L α) ^ k‖
    set B : ℝ := ‖(oddPrimeLogSum x α - vonMangoldtSum x α) * (Gsum L α) ^ k‖
    have htri : ‖oddPrimeLogSum x α * (Gsum L α) ^ k‖ ≤ A + B := by
      have heq : oddPrimeLogSum x α * (Gsum L α) ^ k =
          vonMangoldtSum x α * (Gsum L α) ^ k +
          (oddPrimeLogSum x α - vonMangoldtSum x α) * (Gsum L α) ^ k := by ring
      rw [heq]; exact norm_add_le _ _
    have hamgm : (A + B) ^ 2 ≤ (1 + t) * A ^ 2 + (1 + 1 / t) * B ^ 2 := by
      have hsq : 0 ≤ (t * A - B) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
      have halg : (1 + t) * A ^ 2 + (1 + 1 / t) * B ^ 2 - (A + B) ^ 2 = (t * A - B) ^ 2 / t := by
        field_simp [ht.ne']; ring
      linarith
    have hB : B ^ 2 ≤ (L : ℝ) ^ (2 * k) * ‖oddPrimeLogSum x α - vonMangoldtSum x α‖ ^ 2 := by
      dsimp [B]
      rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm k 2, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_Gsum_le L α) (2 * k)) (sq_nonneg _)
    have hsq1 : ‖oddPrimeLogSum x α * (Gsum L α) ^ k‖ ^ 2 ≤ (A + B) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h1t : 0 ≤ 1 + 1 / t := by positivity
    nlinarith only [hsq1, hamgm, mul_le_mul_of_nonneg_left hB h1t]
  calc ∫ α in Set.Icc (0 : ℝ) 1, ‖oddPrimeLogSum x α * (Gsum L α) ^ k‖ ^ 2
      ≤ ∫ α in Set.Icc (0 : ℝ) 1,
          ((1 + t) * ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 +
            (1 + 1 / t) * (L : ℝ) ^ (2 * k) * ‖oddPrimeLogSum x α - vonMangoldtSum x α‖ ^ 2) :=
        MeasureTheory.setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc (fun α _ => hpt α)
    _ = (1 + t) * (∫ α in Set.Icc (0 : ℝ) 1, ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2) +
          (1 + 1 / t) * (L : ℝ) ^ (2 * k) *
            (∫ α in Set.Icc (0 : ℝ) 1, ‖oddPrimeLogSum x α - vonMangoldtSum x α‖ ^ 2) := by
        rw [MeasureTheory.integral_add (hint_V.const_mul _) (hint_D.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ ≤ (1 + t) * (∫ α in Set.Icc (0 : ℝ) 1, ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2) +
          (1 + 1 / t) * (L : ℝ) ^ (2 * k) * (4 * (Real.log (x : ℝ)) ^ 2 * Real.sqrt (x : ℝ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_oddPrimeLogSum_sub_vonMangoldtSum_L2 hx)
          (by positivity))
end Gallagher
end
section
open Real
namespace Gallagher
lemma exp_neg_le_inv {u : ℝ} (hu : 0 < u) : Real.exp (-u) ≤ 1 / u := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hu (by linarith [Real.add_one_le_exp u])
lemma log_le_rpow_div {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Real.log x ≤ x ^ c / c := by
  have h1 : Real.log (x ^ c) ≤ x ^ c - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx c)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hc]; linarith
lemma exists_good_k {C_rom C_maj c_maj θ₀ δ' : ℝ}
    (hCrom : 0 < C_rom) (hCmaj : 0 < C_maj) (hcmaj : 0 < c_maj) (hθ₀ : 0 < θ₀) (hδ' : 0 < δ') :
    ∃ k : ℕ, 4 ≤ k ∧
      let η : ℝ := Real.log (k : ℝ) / (k : ℝ)
      let θ : ℝ := 64 * η * Real.log (Real.exp 1 / η)
      0 < η ∧ η ≤ 1 / 64 ∧ 0 < θ ∧ θ ≤ θ₀ ∧
      C_rom * (1 - η) ^ (2 * k - 2) ≤ δ' / 4 ∧
      C_maj * (Real.exp (-c_maj / θ) +
        (Real.log ((Nat.sqrt k : ℝ) + 2) + 2) ^ 8 / (Nat.sqrt k : ℝ) +
        Real.exp (-(k : ℝ) / (8 * (Nat.sqrt k : ℝ))) *
          (Real.log (((Nat.sqrt k : ℝ) ^ 2) + 2) + 2) ^ 8 +
        θ) ≤ δ' / 4 := by
  let M_const : ℝ :=
    max (2048 / θ₀)
      (max (4 * C_rom / δ')
        (max (4 * C_maj * (2048 / c_maj + (2 : ℝ) ^ 64 + (2 : ℝ) ^ 64 + 2048) / δ') (2 ^ 16)))
  have hMpos : 0 < M_const := by
    have : (0 : ℝ) < 2 ^ 16 := by norm_num
    exact lt_of_lt_of_le this (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  let k : ℕ := max 16 (⌈M_const ^ 4⌉₊ + 1)
  have hk16 : 16 ≤ k := le_max_left _ _
  have hk4 : 4 ≤ k := by omega
  have hkr : (16 : ℝ) ≤ k := by exact_mod_cast hk16
  have hkpos : (0 : ℝ) < k := by linarith only [hkr]
  have hk_rpow : M_const ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : M_const ^ 4 ≤ (k : ℝ) := by
      have hceil : M_const ^ 4 ≤ (⌈M_const ^ 4⌉₊ : ℝ) := Nat.le_ceil _
      have hle : ⌈M_const ^ 4⌉₊ ≤ k := le_trans (Nat.le_succ _) (le_max_right _ _)
      exact hceil.trans (by exact_mod_cast hle)
    calc M_const = (M_const ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_mul hMpos.le]; norm_num
      _ ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hk_rpow_le_sqrt : (k : ℝ) ^ (1 / 4 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hkr]) (by norm_num)
  have hk_sqrt_le_k : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) := by
    calc (k : ℝ) ^ (1 / 2 : ℝ) ≤ (k : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hkr]) (by norm_num)
      _ = (k : ℝ) := Real.rpow_one _
  have hM_le_sqrt : M_const ≤ (k : ℝ) ^ (1 / 2 : ℝ) := hk_rpow.trans hk_rpow_le_sqrt
  have hM_le_k : M_const ≤ (k : ℝ) := hM_le_sqrt.trans hk_sqrt_le_k
  let η : ℝ := Real.log (k : ℝ) / (k : ℝ)
  let θ : ℝ := 64 * η * Real.log (Real.exp 1 / η)
  have hlogk_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
    have he : Real.exp 1 ≤ (k : ℝ) := by linarith only [hkr, Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hη0 : 0 < η := div_pos (by linarith only [hlogk_ge1]) hkpos
  have hlogk_rpow : Real.log (k : ℝ) ≤ 4 * (k : ℝ) ^ (1 / 4 : ℝ) := by
    have h := log_le_rpow_div hkpos (by norm_num : (0 : ℝ) < 1 / 4)
    linarith only [h]
  have hsq_half : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) := by
    rw [← Real.rpow_add hkpos]; norm_num
  have hη_le : η ≤ 4 / (k : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 : Real.log (k : ℝ) ≤ 4 * (k : ℝ) ^ (1 / 2 : ℝ) := by linarith only [hlogk_rpow, hk_rpow_le_sqrt]
    dsimp only [η]
    rw [div_le_div_iff₀ hkpos (Real.rpow_pos_of_pos hkpos _)]
    have hpos := Real.rpow_pos_of_pos hkpos (1 / 2 : ℝ)
    calc Real.log (k : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)
        ≤ (4 * (k : ℝ) ^ (1 / 2 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h1 hpos.le
      _ = 4 * ((k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 4 * (k : ℝ) := by rw [hsq_half]
  have hη64 : η ≤ 1 / 64 := by
    have h256 : (256 : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (2 : ℝ) ^ 16 ≤ M_const := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have h2 : (256 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
      linarith only [h1, h2, hM_le_sqrt]
    have hdiv : 4 / (k : ℝ) ^ (1 / 2 : ℝ) ≤ 1 / 64 := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hkpos _) (by norm_num)]; linarith only [h256]
    exact hη_le.trans hdiv
  have hlog_eη_pos : 1 ≤ Real.log (Real.exp 1 / η) := by
    have h1 : Real.exp 1 ≤ Real.exp 1 / η := by
      rw [le_div_iff₀ hη0]
      nlinarith only [hη64, Real.exp_pos 1]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 / η) := Real.log_le_log (Real.exp_pos 1) h1
  have hθ0 : 0 < θ := by
    dsimp only [θ]
    have hpos : 0 < Real.log (Real.exp 1 / η) := by linarith only [hlog_eη_pos]
    exact mul_pos (mul_pos (by norm_num) hη0) hpos
  have hθ_le : θ ≤ 2048 / (k : ℝ) ^ (1 / 2 : ℝ) := by
    have he_div_η : Real.exp 1 / η ≤ (k : ℝ) ^ 2 := by
      dsimp only [η]
      rw [div_div_eq_mul_div, div_le_iff₀ (by linarith only [hlogk_ge1] : 0 < Real.log (k : ℝ))]
      have he3 : Real.exp 1 ≤ 3 := by linarith only [Real.exp_one_lt_d9]
      nlinarith only [he3, hkr, hlogk_ge1]
    have hlog_le : Real.log (Real.exp 1 / η) ≤ 2 * Real.log (k : ℝ) := by
      calc Real.log (Real.exp 1 / η) ≤ Real.log ((k : ℝ) ^ 2) :=
            Real.log_le_log (div_pos (Real.exp_pos 1) hη0) he_div_η
        _ = 2 * Real.log (k : ℝ) := by rw [Real.log_pow]; norm_num
    have hsq_rpow : (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hkpos]; norm_num
    have hlog2 : (Real.log (k : ℝ)) ^ 2 ≤ 16 * (k : ℝ) ^ (1 / 2 : ℝ) := by
      calc (Real.log (k : ℝ)) ^ 2 ≤ (4 * (k : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hlogk_ge1]) hlogk_rpow 2
        _ = 16 * ((k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ)) := by ring
        _ = 16 * (k : ℝ) ^ (1 / 2 : ℝ) := by rw [hsq_rpow]
    calc θ = 64 * (Real.log (k : ℝ) / (k : ℝ)) * Real.log (Real.exp 1 / η) := rfl
      _ ≤ 64 * (Real.log (k : ℝ) / (k : ℝ)) * (2 * Real.log (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (by norm_num) hη0.le)
      _ = 128 * (Real.log (k : ℝ)) ^ 2 / (k : ℝ) := by ring
      _ ≤ 128 * (16 * (k : ℝ) ^ (1 / 2 : ℝ)) / (k : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog2 (by norm_num)) hkpos.le
      _ = 2048 / (k : ℝ) ^ (1 / 2 : ℝ) := by
          rw [div_eq_div_iff hkpos.ne' (Real.rpow_pos_of_pos hkpos _).ne']
          calc 128 * (16 * (k : ℝ) ^ (1 / 2 : ℝ)) * (k : ℝ) ^ (1 / 2 : ℝ)
              = 2048 * ((k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) := by ring
            _ = 2048 * (k : ℝ) := by rw [hsq_half]
  have hθ_le_θ0 : θ ≤ θ₀ := by
    have hM1 : 2048 / θ₀ ≤ M_const := le_max_left _ _
    have h1 : 2048 / θ₀ ≤ (k : ℝ) ^ (1 / 2 : ℝ) := hM1.trans hM_le_sqrt
    have h2 : 2048 / (k : ℝ) ^ (1 / 2 : ℝ) ≤ θ₀ :=
      (div_le_iff₀ (Real.rpow_pos_of_pos hkpos _)).mpr (by
        have h1' := (div_le_iff₀ hθ₀).mp h1
        linarith only [h1'])
    exact hθ_le.trans h2
  have hrom_decay : C_rom * (1 - η) ^ (2 * k - 2) ≤ δ' / 4 := by
    have h1η : 1 - η ≤ Real.exp (-η) := by
      have h := Real.add_one_le_exp (-η)
      linarith only [h]
    have hpow : (1 - η) ^ (2 * k - 2) ≤ 1 / (k : ℝ) := by
      have hge_k : (k : ℝ) ≤ ((2 * k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * k - 2)
      calc (1 - η) ^ (2 * k - 2) ≤ (Real.exp (-η)) ^ (2 * k - 2) :=
            pow_le_pow_left₀ (by linarith only [hη64]) h1η (2 * k - 2)
        _ = Real.exp (((2 * k - 2 : ℕ) : ℝ) * (-η)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (-Real.log (k : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hmul : (k : ℝ) * η = Real.log (k : ℝ) := mul_div_cancel₀ _ hkpos.ne'
            have hle := mul_le_mul_of_nonneg_right hge_k hη0.le
            linarith only [hmul, hle]
        _ = 1 / (k : ℝ) := by rw [Real.exp_neg, Real.exp_log hkpos, one_div]
    have hM2 : 4 * C_rom / δ' ≤ M_const := le_trans (le_max_left _ _) (le_max_right _ _)
    have h1 : 4 * C_rom / δ' ≤ (k : ℝ) := hM2.trans hM_le_k
    have h2 : C_rom * (1 / (k : ℝ)) ≤ δ' / 4 := by
      rw [mul_one_div, div_le_div_iff₀ hkpos (by norm_num)]
      have h1' := (div_le_iff₀ hδ').mp h1
      linarith only [h1']
    exact (mul_le_mul_of_nonneg_left hpow hCrom.le).trans h2
  have hsqrt_k_ge : (k : ℝ) ^ (1 / 2 : ℝ) / 2 ≤ (Nat.sqrt k : ℝ) := by
    have hsucc : (k : ℝ) < ((Nat.sqrt k + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (by rw [sq]; exact Nat.lt_succ_sqrt k : k < (Nat.sqrt k + 1) ^ 2)
    have hsq1 : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (Nat.sqrt k : ℝ) + 1 := by
      have hsq : ((k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ ((Nat.sqrt k : ℝ) + 1) ^ 2 := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hkpos.le]
        norm_num; push_cast at hsucc; linarith only [hsucc]
      nlinarith only [hsq, sq_nonneg ((k : ℝ) ^ (1 / 2 : ℝ) - ((Nat.sqrt k : ℝ) + 1)),
        Real.rpow_nonneg hkpos.le (1 / 2 : ℝ), Nat.cast_nonneg (α := ℝ) (Nat.sqrt k)]
    have hsk2 : (2 : ℝ) ≤ (Nat.sqrt k : ℝ) := by
      exact_mod_cast (Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ k))
    linarith only [hsq1, hsk2]
  have hsqrt_k_le : (Nat.sqrt k : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
    have hle : ((Nat.sqrt k : ℝ)) ^ 2 ≤ ((k : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((k : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hkpos.le]
      norm_num; exact_mod_cast (by rw [sq]; exact Nat.sqrt_le k)
    nlinarith only [hle, sq_nonneg ((Nat.sqrt k : ℝ) - (k : ℝ) ^ (1 / 2 : ℝ)),
      Real.rpow_nonneg hkpos.le (1 / 2 : ℝ), Nat.cast_nonneg (α := ℝ) (Nat.sqrt k)]
  have hsk_pos : (0 : ℝ) < (Nat.sqrt k : ℝ) := by
    have : 0 < Nat.sqrt k := Nat.sqrt_pos.mpr (by omega)
    exact_mod_cast this
  have ht1 : Real.exp (-c_maj / θ) ≤ (2048 / c_maj) / (k : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : Real.exp (-c_maj / θ) ≤ θ / c_maj := by
      rw [show -c_maj / θ = -(c_maj / θ) by ring]
      exact (exp_neg_le_inv (div_pos hcmaj hθ0)).trans_eq (by field_simp [hcmaj.ne', hθ0.ne'])
    calc Real.exp (-c_maj / θ) ≤ θ / c_maj := h1
      _ ≤ (2048 / (k : ℝ) ^ (1 / 2 : ℝ)) / c_maj := div_le_div_of_nonneg_right hθ_le hcmaj.le
      _ = (2048 / c_maj) / (k : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ ≤ (2048 / c_maj) / (k : ℝ) ^ (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hkpos _) hk_rpow_le_sqrt
  have hlog8_k : (Real.log ((k : ℝ) + 2) + 2) ^ 8 ≤ (2 : ℝ) ^ 58 * (k : ℝ) ^ (1 / 4 : ℝ) := by
    have hk2pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith only [hkpos]
    have h1 := log_le_rpow_div hk2pos (by norm_num : (0 : ℝ) < 1 / 32)
    have h2 : (1 : ℝ) ≤ ((k : ℝ) + 2) ^ (1 / 32 : ℝ) := Real.one_le_rpow (by linarith only [hkr]) (by norm_num)
    have h3 : Real.log ((k : ℝ) + 2) + 2 ≤ 34 * ((k : ℝ) + 2) ^ (1 / 32 : ℝ) := by linarith only [h1, h2]
    have hnn : 0 ≤ Real.log ((k : ℝ) + 2) + 2 := by
      have hl := Real.log_nonneg (by linarith only [hkr] : (1 : ℝ) ≤ (k : ℝ) + 2)
      linarith only [hl]
    have hk2 : (k : ℝ) + 2 ≤ 2 * (k : ℝ) := by linarith only [hkr]
    have hrpow_k2 : ((k : ℝ) + 2) ^ (1 / 4 : ℝ) ≤ 2 * (k : ℝ) ^ (1 / 4 : ℝ) := by
      calc ((k : ℝ) + 2) ^ (1 / 4 : ℝ) ≤ (2 * (k : ℝ)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow hk2pos.le hk2 (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hkpos.le
        _ ≤ 2 * (k : ℝ) ^ (1 / 4 : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hkpos.le _)
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
    calc (Real.log ((k : ℝ) + 2) + 2) ^ 8
        ≤ (34 * ((k : ℝ) + 2) ^ (1 / 32 : ℝ)) ^ 8 := pow_le_pow_left₀ hnn h3 8
      _ = 34 ^ 8 * (((k : ℝ) + 2) ^ (1 / 32 : ℝ)) ^ 8 := mul_pow _ _ _
      _ = 34 ^ 8 * ((k : ℝ) + 2) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_natCast (((k : ℝ) + 2) ^ (1 / 32 : ℝ)) 8, ← Real.rpow_mul hk2pos.le]; norm_num
      _ ≤ 34 ^ 8 * (2 * (k : ℝ) ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hrpow_k2 (by norm_num)
      _ ≤ (2 : ℝ) ^ 58 * (k : ℝ) ^ (1 / 4 : ℝ) := by
          have hc : (34 : ℝ) ^ 8 * 2 ≤ (2 : ℝ) ^ 58 := by norm_num
          nlinarith only [hc, Real.rpow_pos_of_pos hkpos (1 / 4 : ℝ)]
  have hpow_div : (k : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ) ^ (1 / 2 : ℝ) = 1 / (k : ℝ) ^ (1 / 4 : ℝ) := by
    have hsq : (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hkpos]; norm_num
    rw [← hsq]; field_simp [(Real.rpow_pos_of_pos hkpos (1 / 4 : ℝ)).ne']
  have ht2 : (Real.log ((Nat.sqrt k : ℝ) + 2) + 2) ^ 8 / (Nat.sqrt k : ℝ) ≤
      (2 : ℝ) ^ 64 / (k : ℝ) ^ (1 / 4 : ℝ) := by
    have hsk_le_k : (Nat.sqrt k : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sqrt_le_self k
    have hsk2_ge1 : (1 : ℝ) ≤ (Nat.sqrt k : ℝ) + 2 := by linarith only [hsk_pos]
    have hlog_le : Real.log ((Nat.sqrt k : ℝ) + 2) + 2 ≤ Real.log ((k : ℝ) + 2) + 2 := by
      have hl := Real.log_le_log (show (0 : ℝ) < (Nat.sqrt k : ℝ) + 2 by linarith only [hsk_pos])
        (show (Nat.sqrt k : ℝ) + 2 ≤ (k : ℝ) + 2 by linarith only [hsk_le_k])
      linarith only [hl]
    have hnn : 0 ≤ Real.log ((Nat.sqrt k : ℝ) + 2) + 2 := by
      have hl := Real.log_nonneg hsk2_ge1
      linarith only [hl]
    calc (Real.log ((Nat.sqrt k : ℝ) + 2) + 2) ^ 8 / (Nat.sqrt k : ℝ)
        ≤ ((2 : ℝ) ^ 58 * (k : ℝ) ^ (1 / 4 : ℝ)) / ((k : ℝ) ^ (1 / 2 : ℝ) / 2) :=
          div_le_div₀ (by positivity) ((pow_le_pow_left₀ hnn hlog_le 8).trans hlog8_k)
            (div_pos (Real.rpow_pos_of_pos hkpos _) (by norm_num)) hsqrt_k_ge
      _ = (2 : ℝ) ^ 59 * ((k : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = (2 : ℝ) ^ 59 / (k : ℝ) ^ (1 / 4 : ℝ) := by rw [hpow_div]; ring
      _ ≤ (2 : ℝ) ^ 64 / (k : ℝ) ^ (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) (Real.rpow_nonneg hkpos.le _)
  have ht3 : Real.exp (-(k : ℝ) / (8 * (Nat.sqrt k : ℝ))) *
      (Real.log (((Nat.sqrt k : ℝ) ^ 2) + 2) + 2) ^ 8 ≤ (2 : ℝ) ^ 64 / (k : ℝ) ^ (1 / 4 : ℝ) := by
    have hexp_le : Real.exp (-(k : ℝ) / (8 * (Nat.sqrt k : ℝ))) ≤ 8 / (k : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show -(k : ℝ) / (8 * (Nat.sqrt k : ℝ)) = -((k : ℝ) / (8 * (Nat.sqrt k : ℝ))) by ring]
      refine (exp_neg_le_inv (div_pos hkpos (mul_pos (by norm_num) hsk_pos))).trans ?_
      rw [one_div_div, div_le_div_iff₀ hkpos (Real.rpow_pos_of_pos hkpos _)]
      have hpos := Real.rpow_pos_of_pos hkpos (1 / 2 : ℝ)
      calc 8 * (Nat.sqrt k : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)
          ≤ 8 * (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_k_le (by norm_num)) hpos.le
        _ = 8 * ((k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = 8 * (k : ℝ) := by rw [hsq_half]
    have hsksq_le : (Nat.sqrt k : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast (by rw [sq]; exact Nat.sqrt_le k)
    have hsksq2_ge1 : (1 : ℝ) ≤ (Nat.sqrt k : ℝ) ^ 2 + 2 := by nlinarith only [sq_nonneg (Nat.sqrt k : ℝ)]
    have hlog_le : Real.log (((Nat.sqrt k : ℝ) ^ 2) + 2) + 2 ≤ Real.log ((k : ℝ) + 2) + 2 := by
      have hl := Real.log_le_log (show (0 : ℝ) < (Nat.sqrt k : ℝ) ^ 2 + 2 by linarith only [hsksq2_ge1])
        (show (Nat.sqrt k : ℝ) ^ 2 + 2 ≤ (k : ℝ) + 2 by linarith only [hsksq_le])
      linarith only [hl]
    have hnn : 0 ≤ Real.log (((Nat.sqrt k : ℝ) ^ 2) + 2) + 2 := by
      have hl := Real.log_nonneg hsksq2_ge1
      linarith only [hl]
    calc Real.exp (-(k : ℝ) / (8 * (Nat.sqrt k : ℝ))) * (Real.log (((Nat.sqrt k : ℝ) ^ 2) + 2) + 2) ^ 8
        ≤ (8 / (k : ℝ) ^ (1 / 2 : ℝ)) * ((2 : ℝ) ^ 58 * (k : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hexp_le ((pow_le_pow_left₀ hnn hlog_le 8).trans hlog8_k)
            (pow_nonneg hnn 8) (div_nonneg (by norm_num) (Real.rpow_nonneg hkpos.le _))
      _ = (2 : ℝ) ^ 61 * ((k : ℝ) ^ (1 / 4 : ℝ) / (k : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = (2 : ℝ) ^ 61 / (k : ℝ) ^ (1 / 4 : ℝ) := by rw [hpow_div]; ring
      _ ≤ (2 : ℝ) ^ 64 / (k : ℝ) ^ (1 / 4 : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) (Real.rpow_nonneg hkpos.le _)
  have ht4 : θ ≤ 2048 / (k : ℝ) ^ (1 / 4 : ℝ) :=
    hθ_le.trans (div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hkpos _) hk_rpow_le_sqrt)
  have hmaj_decay : C_maj * (Real.exp (-c_maj / θ) +
      (Real.log ((Nat.sqrt k : ℝ) + 2) + 2) ^ 8 / (Nat.sqrt k : ℝ) +
      Real.exp (-(k : ℝ) / (8 * (Nat.sqrt k : ℝ))) *
        (Real.log (((Nat.sqrt k : ℝ) ^ 2) + 2) + 2) ^ 8 +
      θ) ≤ δ' / 4 := by
    have hM3 : 4 * C_maj * (2048 / c_maj + (2 : ℝ) ^ 64 + (2 : ℝ) ^ 64 + 2048) / δ' ≤ M_const :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have h1 := hM3.trans hk_rpow
    have hsum : Real.exp (-c_maj / θ) +
        (Real.log ((Nat.sqrt k : ℝ) + 2) + 2) ^ 8 / (Nat.sqrt k : ℝ) +
        Real.exp (-(k : ℝ) / (8 * (Nat.sqrt k : ℝ))) *
          (Real.log (((Nat.sqrt k : ℝ) ^ 2) + 2) + 2) ^ 8 + θ ≤
        (2048 / c_maj + (2 : ℝ) ^ 64 + (2 : ℝ) ^ 64 + 2048) / (k : ℝ) ^ (1 / 4 : ℝ) := by
      have hadd : (2048 / c_maj) / (k : ℝ) ^ (1 / 4 : ℝ) + (2 : ℝ) ^ 64 / (k : ℝ) ^ (1 / 4 : ℝ) +
          (2 : ℝ) ^ 64 / (k : ℝ) ^ (1 / 4 : ℝ) + 2048 / (k : ℝ) ^ (1 / 4 : ℝ) =
          (2048 / c_maj + (2 : ℝ) ^ 64 + (2 : ℝ) ^ 64 + 2048) / (k : ℝ) ^ (1 / 4 : ℝ) := by ring
      linarith only [ht1, ht2, ht3, ht4, hadd]
    calc C_maj * _ ≤ C_maj * ((2048 / c_maj + (2 : ℝ) ^ 64 + (2 : ℝ) ^ 64 + 2048) / (k : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum hCmaj.le
      _ ≤ δ' / 4 := by
          rw [mul_div_assoc', div_le_div_iff₀ (Real.rpow_pos_of_pos hkpos _) (by norm_num)]
          have h1' := (div_le_iff₀ hδ').mp h1
          linarith only [h1']
  exact ⟨k, hk4, hη0, hη64, hθ0, hθ_le_θ0, hrom_decay, hmaj_decay⟩
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Filter
namespace Gallagher
private lemma piece2_vaughan_bound
    {C_vau δ' η θ : ℝ} {k x L D P : ℕ} {Q : ℝ}
    (hCvau : 0 < C_vau) (hδ'0 : 0 < δ') (hη0 : 0 < η) (hη64 : η ≤ 1 / 64)
    (hθ0 : 0 < θ) (hθ_le_100 : θ ≤ 1 / 100)
    (hθ_def : θ = 64 * η * Real.log (Real.exp 1 / η))
    (hx16 : 16 ≤ x) (hL2 : 2 ≤ L) (_hP1 : 1 ≤ P)
    (_hP_le : (P : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ))
    (hP_ge_half : (x : ℝ) ^ θ / 2 ≤ (P : ℝ))
    (_hQ_def : Q = (x : ℝ) / (P : ℝ))
    (hlogx_ge1 : 1 ≤ Real.log (x : ℝ))
    (hlog2x_le_2log : (Nat.log 2 x : ℝ) ≤ 2 * Real.log (x : ℝ))
    (hD_def : D = k * (Nat.log 2 x + 2) ^ 10)
    (h2L_le_x : 2 ^ L ≤ x) (hx_le_2L1_D : x ≤ 2 ^ (L + 1) * D)
    (hKvau_le : (36 * C_vau ^ 2 * (k : ℝ) * (5 : ℝ) ^ 10 * ((144 / θ) ^ 18) * (4 / δ')) ^ (8 / θ) ≤ (x : ℝ))
    (hvau : ∀ α : ℝ, α ∉ majorArcs P Q →
      ‖vonMangoldtSum x α‖ ≤
        C_vau * (x : ℝ) * (Real.log (x : ℝ)) ^ 4 * ((P : ℝ) ^ (-(1 / 2 : ℝ)) + (x : ℝ) ^ (-(1 / 5 : ℝ))))
    (hint_V : IntegrableOn (fun α : ℝ => ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2) (Set.Icc 0 1) volume) :
    ∫ α in (Set.Icc (0 : ℝ) 1 \ majorArcs P Q) ∩ largeGSet L η,
      ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 ≤
      (δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k) := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  let K_vau : ℝ := 36 * C_vau ^ 2 * (k : ℝ) * (5 : ℝ) ^ 10 * ((144 / θ) ^ 18) * (4 / δ')
  let S2 : Set ℝ := (Set.Icc (0 : ℝ) 1 \ majorArcs P Q) ∩ largeGSet L η
  have hS2_subE : S2 ⊆ largeGSet L η := Set.inter_subset_right
  have hS2_subI : S2 ⊆ Set.Icc 0 1 := Set.Subset.trans Set.inter_subset_left Set.sdiff_subset
  have hS2_meas : MeasurableSet S2 :=
    (measurableSet_Icc.diff (measurableSet_majorArcs P Q)).inter (measurableSet_largeGSet L η)
  have hpt2 : ∀ α ∈ S2,
      ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 ≤
        9 * C_vau ^ 2 * (x : ℝ) ^ 2 * (Real.log (x : ℝ)) ^ 8 * (x : ℝ) ^ (-θ) * (L : ℝ) ^ (2 * k) := by
    intro α hα
    have hv := hvau α hα.1.2
    have hPinv : (P : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (x : ℝ) ^ (-(θ / 2)) := by
      have h1 : ((x : ℝ) ^ θ / 2) ^ (-(1 / 2 : ℝ)) = (2 : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (-(θ / 2)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by norm_num),
          Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg,
          ← Real.rpow_mul hxpos.le]
        ring_nf
      have h2 : (P : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((x : ℝ) ^ θ / 2) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hP_ge_half (by norm_num)
      have h3 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
      calc (P : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (-(θ / 2)) := h1 ▸ h2
        _ ≤ 2 * (x : ℝ) ^ (-(θ / 2)) := mul_le_mul_of_nonneg_right h3 (by positivity)
    have hx15 : (x : ℝ) ^ (-(1 / 5 : ℝ)) ≤ (x : ℝ) ^ (-(θ / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hθ_le_100])
    have hv' : ‖vonMangoldtSum x α‖ ≤ 3 * C_vau * (x : ℝ) * (Real.log (x : ℝ)) ^ 4 * (x : ℝ) ^ (-(θ / 2)) := by
      calc ‖vonMangoldtSum x α‖
          ≤ C_vau * (x : ℝ) * (Real.log (x : ℝ)) ^ 4 * (3 * (x : ℝ) ^ (-(θ / 2))) :=
            hv.trans (mul_le_mul_of_nonneg_left (by linarith only [hPinv, hx15]) (by positivity))
        _ = 3 * C_vau * (x : ℝ) * (Real.log (x : ℝ)) ^ 4 * (x : ℝ) ^ (-(θ / 2)) := by ring
    have hv2 : ‖vonMangoldtSum x α‖ ^ 2 ≤
        9 * C_vau ^ 2 * (x : ℝ) ^ 2 * (Real.log (x : ℝ)) ^ 8 * (x : ℝ) ^ (-θ) := by
      have hsq_rpow : ((x : ℝ) ^ (-(θ / 2))) ^ 2 = (x : ℝ) ^ (-θ) := by
        rw [← Real.rpow_natCast ((x : ℝ) ^ (-(θ / 2))) 2, ← Real.rpow_mul hxpos.le]; congr 1; ring
      calc ‖vonMangoldtSum x α‖ ^ 2
          ≤ (3 * C_vau * (x : ℝ) * (Real.log (x : ℝ)) ^ 4 * (x : ℝ) ^ (-(θ / 2))) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hv' 2
        _ = 9 * C_vau ^ 2 * (x : ℝ) ^ 2 * (Real.log (x : ℝ)) ^ 8 * ((x : ℝ) ^ (-(θ / 2))) ^ 2 := by ring
        _ = 9 * C_vau ^ 2 * (x : ℝ) ^ 2 * (Real.log (x : ℝ)) ^ 8 * (x : ℝ) ^ (-θ) := by rw [hsq_rpow]
    have hG2k : ‖(Gsum L α) ^ k‖ ^ 2 ≤ (L : ℝ) ^ (2 * k) := by
      rw [norm_pow, ← pow_mul, mul_comm k 2]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_Gsum_le L α) (2 * k)
    rw [norm_mul, mul_pow]
    exact mul_le_mul hv2 hG2k (sq_nonneg _) (by positivity)
  have hvol_E : (volume S2).toReal ≤
      4 * (k : ℝ) * (5 : ℝ) ^ 10 * (Real.log (x : ℝ)) ^ 10 * (x : ℝ) ^ ((3 / 4 : ℝ) * θ) / (x : ℝ) := by
    have hfin_I : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by simp
    have hmono : (volume S2).toReal ≤ (volume (largeGSet L η)).toReal :=
      ENNReal.toReal_mono (ne_top_of_le_ne_top hfin_I (measure_mono fun _ h => h.1))
        (measure_mono hS2_subE)
    have hmeas2 := measure_Gsum_large hL2 hη0 hη64
    have h2negL : (2 : ℝ) ^ (-(L : ℤ)) ≤ 2 * (D : ℝ) / (x : ℝ) := by
      have hreal : (x : ℝ) ≤ (2 : ℝ) ^ (L + 1) * (D : ℝ) := by exact_mod_cast hx_le_2L1_D
      rw [zpow_neg, zpow_natCast, inv_eq_one_div, div_le_div_iff₀ (by positivity) hxpos]
      rw [pow_succ] at hreal
      linarith only [hreal]
    have hD_le : (D : ℝ) ≤ (k : ℝ) * (5 : ℝ) ^ 10 * (Real.log (x : ℝ)) ^ 10 := by
      have hbase : ((Nat.log 2 x + 2 : ℕ) : ℝ) ≤ 5 * Real.log (x : ℝ) := by
        push_cast; linarith only [hlog2x_le_2log, hlogx_ge1]
      calc (D : ℝ) = (k : ℝ) * ((Nat.log 2 x + 2 : ℕ) : ℝ) ^ 10 := by rw [hD_def]; push_cast; rfl
        _ ≤ (k : ℝ) * (5 * Real.log (x : ℝ)) ^ 10 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hbase 10) (Nat.cast_nonneg _)
        _ = (k : ℝ) * (5 : ℝ) ^ 10 * (Real.log (x : ℝ)) ^ 10 := by ring
    have hexp_le : Real.exp (32 * η * Real.log (Real.exp 1 / η) * (L : ℝ)) ≤ (x : ℝ) ^ ((3 / 4 : ℝ) * θ) := by
      have hL_le : (L : ℝ) ≤ Real.log (x : ℝ) / Real.log 2 := by
        have h2L_r : (2 : ℝ) ^ L ≤ (x : ℝ) := by exact_mod_cast h2L_le_x
        have h := Real.log_le_log (by positivity) h2L_r
        rw [Real.log_pow] at h
        exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr h
      have hlog2_ge : (2 / 3 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hL_le2 : (L : ℝ) ≤ (3 / 2 : ℝ) * Real.log (x : ℝ) := by
        have h1 : Real.log (x : ℝ) / Real.log 2 ≤ Real.log (x : ℝ) / (2 / 3 : ℝ) :=
          div_le_div_of_nonneg_left (by linarith only [hlogx_ge1]) (by norm_num) hlog2_ge
        linarith only [hL_le, h1]
      have harg : 32 * η * Real.log (Real.exp 1 / η) * (L : ℝ) ≤ ((3 / 4 : ℝ) * θ) * Real.log (x : ℝ) := by
        have hθ_half : 32 * η * Real.log (Real.exp 1 / η) = θ / 2 := by linarith only [hθ_def]
        rw [hθ_half]
        nlinarith only [hL_le2, hθ0]
      rw [Real.rpow_def_of_pos hxpos, mul_comm (Real.log (x : ℝ))]
      exact Real.exp_le_exp.mpr harg
    refine (hmono.trans hmeas2).trans ?_
    calc 2 * (2 : ℝ) ^ (-(L : ℤ)) * Real.exp (32 * η * Real.log (Real.exp 1 / η) * (L : ℝ))
        ≤ 2 * (2 * (D : ℝ) / (x : ℝ)) * (x : ℝ) ^ ((3 / 4 : ℝ) * θ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2negL (by norm_num)) hexp_le
            (Real.exp_pos _).le (by positivity)
      _ ≤ 2 * (2 * ((k : ℝ) * (5 : ℝ) ^ 10 * (Real.log (x : ℝ)) ^ 10) / (x : ℝ)) * (x : ℝ) ^ ((3 / 4 : ℝ) * θ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hD_le (by norm_num)) hxpos.le) (by norm_num)) (by positivity)
      _ = 4 * (k : ℝ) * (5 : ℝ) ^ 10 * (Real.log (x : ℝ)) ^ 10 * (x : ℝ) ^ ((3 / 4 : ℝ) * θ) / (x : ℝ) := by ring
  have hlog18 : (Real.log (x : ℝ)) ^ 18 ≤ ((144 / θ) ^ 18) * (x : ℝ) ^ (θ / 8) := by
    have h1 : Real.log (x : ℝ) ≤ (144 / θ) * (x : ℝ) ^ (θ / 144) := by
      have h := log_le_rpow_div hxpos (by positivity : (0 : ℝ) < θ / 144)
      exact h.trans_eq (by field_simp [hθ0.ne'])
    calc (Real.log (x : ℝ)) ^ 18 ≤ ((144 / θ) * (x : ℝ) ^ (θ / 144)) ^ 18 :=
          pow_le_pow_left₀ (by linarith only [hlogx_ge1]) h1 18
      _ = (144 / θ) ^ 18 * ((x : ℝ) ^ (θ / 144)) ^ 18 := mul_pow _ _ _
      _ = (144 / θ) ^ 18 * (x : ℝ) ^ (θ / 8) := by
          rw [← Real.rpow_natCast ((x : ℝ) ^ (θ / 144)) 18, ← Real.rpow_mul hxpos.le]
          congr 2; ring
  have hKvau_decay : K_vau * (x : ℝ) ^ (-(θ / 8)) ≤ 1 := by
    have hKvau_nn : 0 ≤ K_vau := by dsimp only [K_vau]; positivity
    have h2 : K_vau ≤ (x : ℝ) ^ (θ / 8) := by
      calc K_vau = (K_vau ^ (8 / θ)) ^ (θ / 8) := by
            rw [← Real.rpow_mul hKvau_nn, show (8 / θ) * (θ / 8) = 1 by field_simp [hθ0.ne'],
              Real.rpow_one]
        _ ≤ (x : ℝ) ^ (θ / 8) := Real.rpow_le_rpow (by positivity) hKvau_le (by positivity)
    rw [Real.rpow_neg hxpos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hxpos _), one_mul]
    exact h2
  have hrpow_comb : (x : ℝ) ^ (-θ) * (x : ℝ) ^ ((3 / 4 : ℝ) * θ) * (x : ℝ) ^ (θ / 8) =
      (x : ℝ) ^ (-(θ / 8)) := by
    rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
  have hvol_fin : volume S2 ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤) (measure_mono hS2_subI)
  calc ∫ α in S2, ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2
      ≤ ∫ _α in S2, (9 * C_vau ^ 2 * (x : ℝ) ^ 2 * (Real.log (x : ℝ)) ^ 8 * (x : ℝ) ^ (-θ) * (L : ℝ) ^ (2 * k)) :=
        MeasureTheory.setIntegral_mono_on (hint_V.mono_set hS2_subI)
          (integrableOn_const hvol_fin) hS2_meas hpt2
    _ = (volume S2).toReal *
          (9 * C_vau ^ 2 * (x : ℝ) ^ 2 * (Real.log (x : ℝ)) ^ 8 * (x : ℝ) ^ (-θ) * (L : ℝ) ^ (2 * k)) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]; simp [Measure.real]
    _ ≤ (4 * (k : ℝ) * (5 : ℝ) ^ 10 * (Real.log (x : ℝ)) ^ 10 * (x : ℝ) ^ ((3 / 4 : ℝ) * θ) / (x : ℝ)) *
          (9 * C_vau ^ 2 * (x : ℝ) ^ 2 * (Real.log (x : ℝ)) ^ 8 * (x : ℝ) ^ (-θ) * (L : ℝ) ^ (2 * k)) :=
        mul_le_mul_of_nonneg_right hvol_E (by positivity)
    _ = 36 * C_vau ^ 2 * (k : ℝ) * (5 : ℝ) ^ 10 * (Real.log (x : ℝ)) ^ 18 *
          ((x : ℝ) ^ (-θ) * (x : ℝ) ^ ((3 / 4 : ℝ) * θ)) * (x : ℝ) * (L : ℝ) ^ (2 * k) := by
        field_simp [hxpos.ne']; ring
    _ ≤ 36 * C_vau ^ 2 * (k : ℝ) * (5 : ℝ) ^ 10 * (((144 / θ) ^ 18) * (x : ℝ) ^ (θ / 8)) *
          ((x : ℝ) ^ (-θ) * (x : ℝ) ^ ((3 / 4 : ℝ) * θ)) * (x : ℝ) * (L : ℝ) ^ (2 * k) := by
        have hfac : 0 ≤ 36 * C_vau ^ 2 * (k : ℝ) * (5 : ℝ) ^ 10 := by positivity
        have htail : 0 ≤ ((x : ℝ) ^ (-θ) * (x : ℝ) ^ ((3 / 4 : ℝ) * θ)) * (x : ℝ) * (L : ℝ) ^ (2 * k) := by positivity
        calc _ = (36 * C_vau ^ 2 * (k : ℝ) * (5 : ℝ) ^ 10 * (Real.log (x : ℝ)) ^ 18) *
              (((x : ℝ) ^ (-θ) * (x : ℝ) ^ ((3 / 4 : ℝ) * θ)) * (x : ℝ) * (L : ℝ) ^ (2 * k)) := by ring
          _ ≤ (36 * C_vau ^ 2 * (k : ℝ) * (5 : ℝ) ^ 10 * (((144 / θ) ^ 18) * (x : ℝ) ^ (θ / 8))) *
              (((x : ℝ) ^ (-θ) * (x : ℝ) ^ ((3 / 4 : ℝ) * θ)) * (x : ℝ) * (L : ℝ) ^ (2 * k)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog18 hfac) htail
          _ = _ := by ring
    _ = (K_vau * (x : ℝ) ^ (-(θ / 8))) * ((δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k)) := by
        rw [← hrpow_comb]; dsimp only [K_vau]; field_simp [hδ'0.ne']
    _ ≤ (δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k) :=
        (mul_le_mul_of_nonneg_right hKvau_decay
          (by positivity : 0 ≤ (δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k))).trans_eq (one_mul _)
theorem gallagher_H2_of_interfaces
    (h_rom : RomanovMeanSquareStmt)
    (h_vau : VaughanMinorArcStmt)
    (h_maj : MajorArcsMeanSquareStmt) :
    let v := fun j : ℕ => if (2 * j + 1).Prime then Real.log (2 * j + 1 : ℕ) / 2 else 0
    let s : Multiset ℕ → ℕ := fun t : Multiset ℕ => (t.map (fun i : ℕ => 2 ^ i)).sum
    ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∀ᶠ N : ℕ in atTop,
      ∃ Q : Finset (Multiset ℕ), ∃ a : Multiset ℕ → ℝ,
        (∀ t ∈ Q, 0 ≤ a t ∧ t.card ≤ k ∧ (s t : ℝ) ≤ δ * N) ∧
        (∑ t ∈ Q, a t) = 1 ∧
        (∑ j ∈ Finset.range N, (∑ t ∈ Q, a t * (if s t ≤ j then v (j - s t) else 0)) ^ 2) ≤ (1 + δ) * N := by
  intro v s δ hδ
  obtain ⟨C_rom, hCrom, hrom⟩ := h_rom
  obtain ⟨C_vau, hCvau, hvau⟩ := h_vau
  obtain ⟨C_maj, c_maj, θ₀, hCmaj, hcmaj, hθ₀, hθ₀_le, hmaj⟩ := h_maj
  let δ' : ℝ := min δ 1
  have hδ'0 : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  obtain ⟨k, hk4, hη0, hη64, hθ0, hθ_le, hrom_decay, hmaj_decay⟩ :=
    exists_good_k (by positivity : 0 < 3 * C_rom) hCmaj hcmaj hθ₀ hδ'0
  let η : ℝ := Real.log (k : ℝ) / (k : ℝ)
  let θ : ℝ := 64 * η * Real.log (Real.exp 1 / η)
  change 0 < η at hη0
  change η ≤ 1 / 64 at hη64
  change 0 < θ at hθ0
  change θ ≤ θ₀ at hθ_le
  change (3 * C_rom) * (1 - η) ^ (2 * k - 2) ≤ δ' / 4 at hrom_decay
  change C_maj * (Real.exp (-c_maj / θ) +
    (Real.log ((Nat.sqrt k : ℝ) + 2) + 2) ^ 8 / (Nat.sqrt k : ℝ) +
    Real.exp (-(k : ℝ) / (8 * (Nat.sqrt k : ℝ))) *
      (Real.log (((Nat.sqrt k : ℝ) ^ 2) + 2) + 2) ^ 8 +
    θ) ≤ δ' / 4 at hmaj_decay
  refine ⟨k, ?_⟩
  have hmaj_N : ∀ᶠ N : ℕ in atTop,
      let x := 2 * N
      ∀ L : ℕ, Nat.sqrt k ≤ L → k ≤ 2 ^ L →
        k * 2 ^ L ≤ x / (Nat.log 2 x + 2) ^ 10 →
        Real.log (x : ℝ) / (2 * Real.log 2) ≤ (L : ℝ) →
        let P : ℕ := ⌊(x : ℝ) ^ θ⌋₊
        let Q : ℝ := (x : ℝ) / (P : ℝ)
        ∫ α in Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q,
          ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 ≤
          (2 + δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k) := by
    obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (hmaj k θ hk4 hθ0 hθ_le)
    refine Filter.eventually_atTop.mpr ⟨X0, fun N hN L h1 h2 h3 h4 => ?_⟩
    refine (hX0 (2 * N) (by omega) L h1 h2 h3 h4).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hmaj_decay]) (Nat.cast_nonneg _)) (by positivity)
  let K_vau : ℝ := 36 * C_vau ^ 2 * (k : ℝ) * (5 : ℝ) ^ 10 * ((144 / θ) ^ 18) * (4 / δ')
  let K_diff : ℝ := (1 + 16 / δ') * 4 * 16 ^ 2 * (16 / δ')
  let K_D : ℝ := 4 * (k : ℝ) ^ 2 * (130 : ℝ) ^ 20
  let N0 : ℕ := max 64 (max (2 ^ (2 * k + 16))
    (max (2 ^ (⌈4 / δ'⌉₊ + 1))
      (max (⌈(2 : ℝ) ^ (1 / θ)⌉₊ + 1)
        (max (⌈K_vau ^ (8 / θ)⌉₊ + 1)
          (max (⌈K_diff ^ 4⌉₊ + 1) (⌈K_D ^ 2⌉₊ + 1))))))
  filter_upwards [hmaj_N, Filter.eventually_ge_atTop N0] with N hmajN hN
  let x : ℕ := 2 * N
  have hN64 : 64 ≤ N := le_trans (le_max_left _ _) hN
  have hN2k : 2 ^ (2 * k + 16) ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hx16 : 16 ≤ x := by dsimp only [x]; omega
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let D : ℕ := k * (Nat.log 2 x + 2) ^ 10
  have hDpos : 1 ≤ D := Nat.mul_pos (by omega) (pow_pos (by omega) 10)
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by
    have h128 : (128 : ℝ) ≤ x := by exact_mod_cast (by dsimp only [x]; omega : 128 ≤ x)
    have he : Real.exp 1 ≤ (x : ℝ) := by linarith only [h128, Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (x : ℝ) := Real.log_le_log (Real.exp_pos 1) he
  have hlog2x_le_2log : (Nat.log 2 x : ℝ) ≤ 2 * Real.log (x : ℝ) := by
    have h2k : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0)
    have h := Real.log_le_log (by positivity) h2k
    rw [Real.log_pow] at h
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hmul : (Nat.log 2 x : ℝ) * (1 / 2 : ℝ) ≤ (Nat.log 2 x : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
    linarith only [h, hmul]
  have h4D2_le_x : 4 * D ^ 2 ≤ x := by
    have hlog_rpow : Real.log (x : ℝ) ≤ 64 * (x : ℝ) ^ (1 / 64 : ℝ) := by
      have h := log_le_rpow_div hxpos (by norm_num : (0 : ℝ) < 1 / 64); linarith only [h]
    have h1r : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 64 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have hbase : ((Nat.log 2 x + 2 : ℕ) : ℝ) ≤ 130 * (x : ℝ) ^ (1 / 64 : ℝ) := by
      push_cast; linarith only [hlog2x_le_2log, hlog_rpow, h1r]
    have hpow20 : (((Nat.log 2 x + 2 : ℕ) : ℝ) ^ 10) ^ 2 ≤ (130 : ℝ) ^ 20 * (x : ℝ) ^ (1 / 2 : ℝ) := by
      have h10 : ((Nat.log 2 x + 2 : ℕ) : ℝ) ^ 20 ≤ (130 : ℝ) ^ 20 * ((x : ℝ) ^ (1 / 64 : ℝ)) ^ 20 := by
        calc _ ≤ (130 * (x : ℝ) ^ (1 / 64 : ℝ)) ^ 20 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase 20
          _ = (130 : ℝ) ^ 20 * ((x : ℝ) ^ (1 / 64 : ℝ)) ^ 20 := mul_pow _ _ _
      have hrpow20 : ((x : ℝ) ^ (1 / 64 : ℝ)) ^ 20 ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ((x : ℝ) ^ (1 / 64 : ℝ)) 20, ← Real.rpow_mul hxpos.le]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      rw [← pow_mul]
      exact h10.trans (mul_le_mul_of_nonneg_left hrpow20 (by norm_num))
    have hKD_le : K_D ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
      have hN_KD : ⌈K_D ^ 2⌉₊ + 1 ≤ N :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)))))
      have h1 : K_D ^ 2 ≤ (x : ℝ) := by
        have hceil : K_D ^ 2 ≤ (⌈K_D ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        have hle : (⌈K_D ^ 2⌉₊ : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by dsimp only [x]; omega : ⌈K_D ^ 2⌉₊ ≤ x)
        exact hceil.trans hle
      have hsq : K_D ^ 2 ≤ ((x : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((x : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hxpos.le]; norm_num; exact h1
      nlinarith only [hsq, sq_nonneg (K_D - (x : ℝ) ^ (1 / 2 : ℝ)), show (0 : ℝ) ≤ K_D by dsimp only [K_D]; positivity,
        Real.rpow_nonneg hxpos.le (1 / 2 : ℝ)]
    have h4D2_r : (4 * (D : ℝ) ^ 2) ≤ (x : ℝ) := by
      have hsq : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) := by
        rw [← Real.rpow_add hxpos]; norm_num
      calc 4 * (D : ℝ) ^ 2
          = 4 * (k : ℝ) ^ 2 * (((Nat.log 2 x + 2 : ℕ) : ℝ) ^ 10) ^ 2 := by dsimp only [D]; push_cast; ring
        _ ≤ 4 * (k : ℝ) ^ 2 * ((130 : ℝ) ^ 20 * (x : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow20 (by positivity)
        _ = K_D * (x : ℝ) ^ (1 / 2 : ℝ) := by dsimp only [K_D]; ring
        _ ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hKD_le (Real.rpow_nonneg hxpos.le _)
        _ = (x : ℝ) := hsq
    exact_mod_cast h4D2_r
  let L : ℕ := Nat.log 2 (x / D)
  have hxD_pos : 4 ≤ x / D := by
    have hD1 : D ≤ D ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left D hDpos
    have : 4 * D ≤ x := by omega
    exact (Nat.le_div_iff_mul_le hDpos).mpr this
  have h2L_le_xD : 2 ^ L ≤ x / D := Nat.pow_log_le_self 2 (by omega)
  have hxD_lt_2L1 : x / D < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) (x / D)
  have hL2 : 2 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by simpa using hxD_pos)
  have hL1 : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hk2L_le : k * 2 ^ L ≤ x / (Nat.log 2 x + 2) ^ 10 := by
    have h1 : 2 ^ L * D ≤ x := (Nat.le_div_iff_mul_le hDpos).mp h2L_le_xD
    refine (Nat.le_div_iff_mul_le (pow_pos (by omega) 10)).mpr ?_
    have : k * 2 ^ L * (Nat.log 2 x + 2) ^ 10 = 2 ^ L * D := by dsimp only [D]; ring
    omega
  have h2L_le_x : 2 ^ L ≤ x := (Nat.le_mul_of_pos_left _ (by omega : 0 < k)).trans
    (hk2L_le.trans (Nat.div_le_self x _))
  have hx_le_2L1_D : x ≤ 2 ^ (L + 1) * D := by
    have h1 : x < (x / D + 1) * D := by
      have hdm := Nat.div_add_mod x D
      have hml := Nat.mod_lt x hDpos
      calc x = D * (x / D) + x % D := hdm.symm
        _ < D * (x / D) + D := Nat.add_lt_add_left hml _
        _ = (x / D + 1) * D := by ring
    exact (lt_of_lt_of_le h1 (Nat.mul_le_mul_right D hxD_lt_2L1)).le
  have h2L_ge_sqrt : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ L := by
    have hnat : x ≤ (2 ^ L) ^ 2 := by
      have h4 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
      have h5 : x ^ 2 ≤ (2 * 2 ^ L * D) ^ 2 := Nat.pow_le_pow_left (by rw [← h4]; exact hx_le_2L1_D) 2
      have h6 : (2 * 2 ^ L * D) ^ 2 = (4 * D ^ 2) * (2 ^ L) ^ 2 := by ring
      have h7 : x * x ≤ x * (2 ^ L) ^ 2 := by
        calc x * x = x ^ 2 := (sq x).symm
          _ ≤ (4 * D ^ 2) * (2 ^ L) ^ 2 := by rw [← h6]; exact h5
          _ ≤ x * (2 ^ L) ^ 2 := Nat.mul_le_mul_right _ h4D2_le_x
      exact Nat.le_of_mul_le_mul_left h7 (by omega)
    have hreal : ((x : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ L) ^ 2 := by
      rw [← Real.rpow_natCast ((x : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hxpos.le]; norm_num
      exact_mod_cast hnat
    nlinarith only [hreal, sq_nonneg ((x : ℝ) ^ (1 / 2 : ℝ) - (2 : ℝ) ^ L),
      Real.rpow_nonneg hxpos.le (1 / 2 : ℝ), show (0 : ℝ) ≤ (2 : ℝ) ^ L by positivity]
  have hL_ge_half : Real.log (x : ℝ) / (2 * Real.log 2) ≤ (L : ℝ) := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) h2L_ge_sqrt
    rw [Real.log_rpow hxpos, Real.log_pow] at hlog
    rw [div_le_iff₀ (mul_pos (by norm_num) (Real.log_pos (by norm_num)))]
    linarith only [hlog]
  have h2k8_le_2L : 2 ^ (k + 8) ≤ 2 ^ L := by
    have h1 : 2 ^ (2 * k + 16) ≤ x := by dsimp only [x]; omega
    have h2 : (2 : ℝ) ^ (k + 8) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq : ((2 : ℝ) ^ (k + 8)) ^ 2 ≤ ((x : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast ((x : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hxpos.le]; norm_num
        rw [← pow_mul, show (k + 8) * 2 = 2 * k + 16 by omega]
        exact_mod_cast h1
      nlinarith only [hsq, sq_nonneg ((2 : ℝ) ^ (k + 8) - (x : ℝ) ^ (1 / 2 : ℝ)),
        Real.rpow_nonneg hxpos.le (1 / 2 : ℝ), show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 8) by positivity]
    exact_mod_cast h2.trans h2L_ge_sqrt
  have hk_le_2L : k ≤ 2 ^ L := by
    have h4 : k < 2 ^ (k + 8) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    omega
  have hsqrtk_le_L : Nat.sqrt k ≤ L := by
    have h2 : k + 8 ≤ L := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2k8_le_2L
    have h3 : Nat.sqrt k ≤ k := Nat.sqrt_le_self k
    omega
  let P : ℕ := ⌊(x : ℝ) ^ θ⌋₊
  let Q : ℝ := (x : ℝ) / (P : ℝ)
  have hxθ_ge2 : (2 : ℝ) ≤ (x : ℝ) ^ θ := by
    have hN_θ : ⌈(2 : ℝ) ^ (1 / θ)⌉₊ + 1 ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) hN)))
    have h1 : (2 : ℝ) ^ (1 / θ) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp only [x]; omega : ⌈(2 : ℝ) ^ (1 / θ)⌉₊ ≤ x))
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / θ)) ^ θ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hθ0.ne', Real.rpow_one]
      _ ≤ (x : ℝ) ^ θ := Real.rpow_le_rpow (by positivity) h1 hθ0.le
  have hP1 : 1 ≤ P := by
    have : 2 ≤ P := Nat.le_floor hxθ_ge2; omega
  have hP_le : (P : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (P : ℝ) ≤ (x : ℝ) ^ θ := Nat.floor_le (by positivity)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hθ_le, hθ₀_le]))
  have hP_ge_half : (x : ℝ) ^ θ / 2 ≤ (P : ℝ) := by
    have hlt : (x : ℝ) ^ θ < (P : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hlt, hxθ_ge2]
  have hint_V : IntegrableOn (fun α : ℝ => ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2) (Set.Icc 0 1) volume := by
    have hV : Continuous (fun α : ℝ => vonMangoldtSum x α) := by
      unfold vonMangoldtSum
      exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_eC_mul (n : ℝ))
    have hG : Continuous (fun α : ℝ => (Gsum L α) ^ k) :=
      Continuous.pow (by unfold Gsum; exact continuous_finsetSum _ fun ν _ => continuous_eC_mul _) k
    exact ((hV.mul hG).norm.pow 2).continuousOn.integrableOn_Icc
  have hsplit := integral_split_major_minor hint_V P Q L η
  have hpiece1 : ∫ α in Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q, ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 ≤
      (2 + δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k) :=
    hmajN L hsqrtk_le_L hk_le_2L hk2L_le hL_ge_half
  have hpiece3 : ∫ α in (Set.Icc (0 : ℝ) 1 \ majorArcs P Q) \ largeGSet L η,
      ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 ≤
      (δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k) := by
    have hpt : ∀ α ∈ (Set.Icc (0 : ℝ) 1 \ majorArcs P Q) \ largeGSet L η,
        ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 ≤
          ((1 - η) * (L : ℝ)) ^ (2 * k - 2) * ‖vonMangoldtSum x α * Gsum L α‖ ^ 2 := by
      intro α hα
      have hI : α ∈ Set.Icc (0 : ℝ) 1 := hα.1.1
      have hnotE : α ∉ largeGSet L η := hα.2
      have hGlt : ‖Gsum L α‖ ≤ (1 - η) * (L : ℝ) := by
        by_contra hgt; push Not at hgt
        exact hnotE ⟨hI, hgt.le⟩
      have hpow_split : ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 =
          ‖Gsum L α‖ ^ (2 * k - 2) * ‖vonMangoldtSum x α * Gsum L α‖ ^ 2 := by
        rw [norm_mul, norm_mul, norm_pow, mul_pow, mul_pow, ← pow_mul, mul_comm k 2]
        have h2k : ‖Gsum L α‖ ^ (2 * k) = ‖Gsum L α‖ ^ (2 * k - 2) * ‖Gsum L α‖ ^ 2 := by
          rw [← pow_add, show 2 * k - 2 + 2 = 2 * k by omega]
        rw [h2k]; ring
      rw [hpow_split]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hGlt (2 * k - 2)) (sq_nonneg _)
    have hint_VG : IntegrableOn (fun α : ℝ => ‖vonMangoldtSum x α * Gsum L α‖ ^ 2) (Set.Icc 0 1) volume := by
      have hV : Continuous (fun α : ℝ => vonMangoldtSum x α) := by
        unfold vonMangoldtSum
        exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_eC_mul (n : ℝ))
      have hG : Continuous (fun α : ℝ => Gsum L α) := by
        unfold Gsum; exact continuous_finsetSum _ fun ν _ => continuous_eC_mul _
      exact ((hV.mul hG).norm.pow 2).continuousOn.integrableOn_Icc
    let S3 : Set ℝ := (Set.Icc (0 : ℝ) 1 \ majorArcs P Q) \ largeGSet L η
    have hS3_sub : S3 ⊆ Set.Icc 0 1 := Set.Subset.trans Set.sdiff_subset Set.sdiff_subset
    have hS3_meas : MeasurableSet S3 :=
      (measurableSet_Icc.diff (measurableSet_majorArcs P Q)).diff (measurableSet_largeGSet L η)
    have hL2k : (L : ℝ) ^ (2 * k - 2) * (L : ℝ) ^ 2 = (L : ℝ) ^ (2 * k) := by
      rw [← pow_add, show 2 * k - 2 + 2 = 2 * k by omega]
    have h1ηL_nn : 0 ≤ (1 - η) * (L : ℝ) := mul_nonneg (by linarith only [hη64]) hLpos.le
    have hrom_3L2 : C_rom * (x : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) * Real.log (x : ℝ)) ≤
        (3 * C_rom) * (x : ℝ) * (L : ℝ) ^ 2 := by
      have hlogx_le_2L : Real.log (x : ℝ) ≤ 2 * (L : ℝ) := by
        have h1 := (div_le_iff₀ (mul_pos (by norm_num) (Real.log_pos (by norm_num)))).mp hL_ge_half
        have h2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
        nlinarith only [h1, h2, hLpos]
      have hL2 : (L : ℝ) ^ 2 + (L : ℝ) * Real.log (x : ℝ) ≤ 3 * (L : ℝ) ^ 2 := by
        nlinarith only [hlogx_le_2L, hLpos]
      calc C_rom * (x : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) * Real.log (x : ℝ))
          ≤ C_rom * (x : ℝ) * (3 * (L : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hL2 (by positivity)
        _ = (3 * C_rom) * (x : ℝ) * (L : ℝ) ^ 2 := by ring
    calc ∫ α in S3, ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2
        ≤ ∫ α in S3, ((1 - η) * (L : ℝ)) ^ (2 * k - 2) * ‖vonMangoldtSum x α * Gsum L α‖ ^ 2 :=
          MeasureTheory.setIntegral_mono_on (hint_V.mono_set hS3_sub)
            ((hint_VG.mono_set hS3_sub).const_mul _) hS3_meas hpt
      _ = ((1 - η) * (L : ℝ)) ^ (2 * k - 2) * ∫ α in S3, ‖vonMangoldtSum x α * Gsum L α‖ ^ 2 :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ ((1 - η) * (L : ℝ)) ^ (2 * k - 2) * ∫ α in Set.Icc (0 : ℝ) 1, ‖vonMangoldtSum x α * Gsum L α‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (MeasureTheory.setIntegral_mono_set hint_VG
              (Filter.Eventually.of_forall fun _ => sq_nonneg _) hS3_sub.eventuallyLE)
            (pow_nonneg h1ηL_nn _)
      _ ≤ ((1 - η) * (L : ℝ)) ^ (2 * k - 2) * (C_rom * (x : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) * Real.log (x : ℝ))) :=
          mul_le_mul_of_nonneg_left (hrom x L (by omega) hL1 h2L_le_x) (pow_nonneg h1ηL_nn _)
      _ ≤ ((1 - η) * (L : ℝ)) ^ (2 * k - 2) * ((3 * C_rom) * (x : ℝ) * (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hrom_3L2 (pow_nonneg h1ηL_nn _)
      _ = ((3 * C_rom) * (1 - η) ^ (2 * k - 2)) * (x : ℝ) * ((L : ℝ) ^ (2 * k - 2) * (L : ℝ) ^ 2) := by
          rw [mul_pow]; ring
      _ = ((3 * C_rom) * (1 - η) ^ (2 * k - 2)) * (x : ℝ) * (L : ℝ) ^ (2 * k) := by rw [hL2k]
      _ ≤ (δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrom_decay hxpos.le) (by positivity)
  have hpiece2 : ∫ α in (Set.Icc (0 : ℝ) 1 \ majorArcs P Q) ∩ largeGSet L η,
      ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 ≤
      (δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k) := by
    have hN_vau : ⌈K_vau ^ (8 / θ)⌉₊ + 1 ≤ N :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))))
    have hKvau_le : K_vau ^ (8 / θ) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp only [x]; omega : ⌈K_vau ^ (8 / θ)⌉₊ ≤ x))
    exact piece2_vaughan_bound hCvau hδ'0 hη0 hη64 hθ0 (hθ_le.trans hθ₀_le) rfl hx16 hL2 hP1
      hP_le hP_ge_half rfl hlogx_ge1 hlog2x_le_2log rfl h2L_le_x hx_le_2L1_D hKvau_le
      (fun α hα => hvau x P Q α hx16 hP1 hP_le rfl hα) hint_V
  have hV_tot : ∫ α in Set.Icc (0 : ℝ) 1, ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 ≤
      (2 + 3 * δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k) := by
    have hadd : (2 + δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k) + (δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k) +
        (δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k) = (2 + 3 * δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k) := by ring
    linarith only [hsplit, hpiece1, hpiece2, hpiece3, hadd]
  have hdiff_small : (1 + 1 / (δ' / 16)) * (L : ℝ) ^ (2 * k) *
      (4 * (Real.log (x : ℝ)) ^ 2 * Real.sqrt (x : ℝ)) ≤
      (δ' / 16) * (x : ℝ) * (L : ℝ) ^ (2 * k) := by
    have hlogx : Real.log (x : ℝ) ≤ 16 * (x : ℝ) ^ (1 / 16 : ℝ) := by
      have h := log_le_rpow_div hxpos (by norm_num : (0 : ℝ) < 1 / 16); linarith only [h]
    have hlogx2 : (Real.log (x : ℝ)) ^ 2 ≤ 16 ^ 2 * (x : ℝ) ^ (1 / 8 : ℝ) := by
      calc (Real.log (x : ℝ)) ^ 2 ≤ (16 * (x : ℝ) ^ (1 / 16 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hlogx_ge1]) hlogx 2
        _ = 16 ^ 2 * ((x : ℝ) ^ (1 / 16 : ℝ)) ^ 2 := mul_pow _ _ _
        _ = 16 ^ 2 * (x : ℝ) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast ((x : ℝ) ^ (1 / 16 : ℝ)) 2, ← Real.rpow_mul hxpos.le]; norm_num
    have hKdiff : K_diff ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
      have hN_diff : ⌈K_diff ^ 4⌉₊ + 1 ≤ N :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)))))
      have hKdiff_pos : 0 < K_diff := by dsimp only [K_diff]; positivity
      have h1 : K_diff ^ 4 ≤ (x : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp only [x]; omega : ⌈K_diff ^ 4⌉₊ ≤ x))
      calc K_diff = (K_diff ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul hKdiff_pos.le]; norm_num
        _ ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hsqrt_eq : Real.sqrt (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (x : ℝ)
    have hpow_le : (x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) ≤ (x : ℝ) := by
      rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
      exact (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 8 : ℝ) + 1 / 2 + 1 / 4 ≤ 1)).trans_eq
        (Real.rpow_one _)
    have h1div : 1 + 1 / (δ' / 16) = 1 + 16 / δ' := by field_simp [hδ'0.ne']
    rw [h1div, hsqrt_eq]
    calc (1 + 16 / δ') * (L : ℝ) ^ (2 * k) * (4 * (Real.log (x : ℝ)) ^ 2 * (x : ℝ) ^ (1 / 2 : ℝ))
        ≤ (1 + 16 / δ') * (L : ℝ) ^ (2 * k) * (4 * (16 ^ 2 * (x : ℝ) ^ (1 / 8 : ℝ)) * (x : ℝ) ^ (1 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogx2 (by norm_num)) (by positivity)
      _ = (δ' / 16) * (K_diff * ((x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ))) * (L : ℝ) ^ (2 * k) := by
          dsimp only [K_diff]; field_simp [hδ'0.ne']
      _ ≤ (δ' / 16) * ((x : ℝ) ^ (1 / 4 : ℝ) * ((x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ))) * (L : ℝ) ^ (2 * k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKdiff (by positivity)) (by positivity)
      _ ≤ (δ' / 16) * (x : ℝ) * (L : ℝ) ^ (2 * k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hcomm : (x : ℝ) ^ (1 / 4 : ℝ) * ((x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ)) =
            (x : ℝ) ^ (1 / 8 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) := by ring
          linarith only [hpow_le, hcomm]
  have hSodd_tot : ∫ α in Set.Icc (0 : ℝ) 1, ‖oddPrimeLogSum x α * (Gsum L α) ^ k‖ ^ 2 ≤
      4 * (1 + δ') * (N : ℝ) * (L : ℝ) ^ (2 * k) := by
    have htr := oddPrime_integral_le_vonMangoldt_integral (L := L) (k := k) (t := δ' / 16)
      (by omega : 4 ≤ x) (by positivity)
    have hcoef : (1 + δ' / 16) * (2 + 3 * δ' / 4) + δ' / 16 ≤ 2 * (1 + δ') := by
      nlinarith only [hδ'0, hδ'1, sq_nonneg δ']
    have hx2N : (x : ℝ) = 2 * (N : ℝ) := by dsimp only [x]; push_cast; ring
    calc ∫ α in Set.Icc (0 : ℝ) 1, ‖oddPrimeLogSum x α * (Gsum L α) ^ k‖ ^ 2
        ≤ (1 + δ' / 16) * ((2 + 3 * δ' / 4) * (x : ℝ) * (L : ℝ) ^ (2 * k)) +
            (δ' / 16) * (x : ℝ) * (L : ℝ) ^ (2 * k) :=
          htr.trans (add_le_add (mul_le_mul_of_nonneg_left hV_tot (by positivity)) hdiff_small)
      _ = ((1 + δ' / 16) * (2 + 3 * δ' / 4) + δ' / 16) * (x : ℝ) * (L : ℝ) ^ (2 * k) := by ring
      _ ≤ (2 * (1 + δ')) * (x : ℝ) * (L : ℝ) ^ (2 * k) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hxpos.le) (by positivity)
      _ = 4 * (1 + δ') * (N : ℝ) * (L : ℝ) ^ (2 * k) := by rw [hx2N]; ring
  obtain ⟨hprops, hsum_a, hparseval⟩ := weighted_second_moment_le_parseval (k := k) (L := L) (N := N) hL1
  let Qm : Finset (Multiset ℕ) := (Finset.univ : Finset (Fin k → Fin L)).image mkTwoPowMultiset
  let am : Multiset ℕ → ℝ := fun t =>
    ((Finset.univ.filter (fun u : Fin k → Fin L => mkTwoPowMultiset u = t)).card : ℝ) / ((L : ℝ) ^ k)
  refine ⟨Qm, am, ?_, hsum_a, ?_⟩
  · intro t ht
    obtain ⟨ha0, hcard, h2s⟩ := hprops t ht
    refine ⟨ha0, hcard, ?_⟩
    have hlog10_ge : 1 / δ' ≤ ((Nat.log 2 x + 2 : ℕ) : ℝ) ^ 10 := by
      have hN_δ : 2 ^ (⌈4 / δ'⌉₊ + 1) ≤ N :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
      have hlog_nat : ⌈4 / δ'⌉₊ + 1 ≤ Nat.log 2 x :=
        Nat.le_log_of_pow_le (by norm_num) (by dsimp only [x]; omega)
      have hlog_r : 4 / δ' ≤ ((Nat.log 2 x + 2 : ℕ) : ℝ) := by
        have h1 : 4 / δ' ≤ (⌈4 / δ'⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : (⌈4 / δ'⌉₊ : ℝ) ≤ ((Nat.log 2 x + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈4 / δ'⌉₊ ≤ Nat.log 2 x + 2)
        linarith only [h1, h2]
      have hge1 : (1 : ℝ) ≤ ((Nat.log 2 x + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 x + 2)
      have hpow1 : ((Nat.log 2 x + 2 : ℕ) : ℝ) ≤ ((Nat.log 2 x + 2 : ℕ) : ℝ) ^ 10 := by
        calc ((Nat.log 2 x + 2 : ℕ) : ℝ) = ((Nat.log 2 x + 2 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ ((Nat.log 2 x + 2 : ℕ) : ℝ) ^ 10 := pow_le_pow_right₀ hge1 (by norm_num)
      have h14 : 1 / δ' ≤ 4 / δ' := div_le_div_of_nonneg_right (by norm_num) hδ'0.le
      linarith only [h14, hlog_r, hpow1]
    have h2s_le : (2 * (s t : ℝ)) * ((Nat.log 2 x + 2 : ℕ) : ℝ) ^ 10 ≤ (2 * (N : ℝ)) := by
      have hnat : 2 * s t * (Nat.log 2 x + 2) ^ 10 ≤ 2 * N := by
        have h1 : 2 * s t ≤ x / (Nat.log 2 x + 2) ^ 10 := h2s.trans hk2L_le
        exact (Nat.le_div_iff_mul_le (pow_pos (by omega) 10)).mp h1
      exact_mod_cast hnat
    have hs_le_δ' : (s t : ℝ) ≤ δ' * (N : ℝ) := by
      have h1 : (s t : ℝ) * (1 / δ') ≤ (N : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlog10_ge (Nat.cast_nonneg (α := ℝ) (s t))
        linarith only [hmul, h2s_le]
      rw [mul_one_div, div_le_iff₀ hδ'0] at h1
      linarith only [h1]
    exact hs_le_δ'.trans (mul_le_mul_of_nonneg_right hδ'δ hNpos.le)
  · have h4Lk : 0 < 4 * (L : ℝ) ^ (2 * k) := by positivity
    have hcomb : 4 * (L : ℝ) ^ (2 * k) *
        ∑ j ∈ Finset.range N, (∑ t ∈ Qm, am t * (if s t ≤ j then v (j - s t) else 0)) ^ 2 ≤
        4 * (L : ℝ) ^ (2 * k) * ((1 + δ') * (N : ℝ)) := by
      calc _ ≤ ∫ α in Set.Icc (0 : ℝ) 1, ‖oddPrimeLogSum x α * (Gsum L α) ^ k‖ ^ 2 := hparseval
        _ ≤ 4 * (1 + δ') * (N : ℝ) * (L : ℝ) ^ (2 * k) := hSodd_tot
        _ = 4 * (L : ℝ) ^ (2 * k) * ((1 + δ') * (N : ℝ)) := by ring
    have hle' : ∑ j ∈ Finset.range N, (∑ t ∈ Qm, am t * (if s t ≤ j then v (j - s t) else 0)) ^ 2 ≤
        (1 + δ') * (N : ℝ) := le_of_mul_le_mul_left hcomb h4Lk
    exact hle'.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ'δ]) hNpos.le)
end Gallagher
end
section
open scoped BigOperators Classical ArithmeticFunction.Moebius
open Finset Nat ArithmeticFunction BoundingSieve
namespace Gallagher
noncomputable def selbergDenom (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l
lemma selbergDenom_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    0 < selbergDenom s z := by
  unfold selbergDenom
  have h1mem : 1 ∈ s.prodPrimes.divisors.filter (· ≤ z) :=
    Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, hz⟩
  have h1pos : 0 < s.selbergTerms 1 := s.selbergTerms_pos (one_dvd _)
  have hle : s.selbergTerms 1 ≤ ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l :=
    Finset.single_le_sum (fun l hl => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1)).le) h1mem
  linarith
noncomputable def selbergW (s : BoundingSieve) (z : ℕ) (d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes ∧ d ≤ z then
    ((μ d : ℝ) / (selbergDenom s z * s.nu d)) *
      ∑ m ∈ s.prodPrimes.divisors.filter (fun m => d ∣ m ∧ m ≤ z), s.selbergTerms m
  else 0
lemma selbergW_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    selbergW s z 1 = 1 := by
  unfold selbergW
  rw [if_pos ⟨one_dvd _, hz⟩, ArithmeticFunction.moebius_apply_one, Int.cast_one, s.nu_mult.map_one, mul_one]
  have hfilt : s.prodPrimes.divisors.filter (fun m => 1 ∣ m ∧ m ≤ z) =
      s.prodPrimes.divisors.filter (· ≤ z) := by
    ext m; simp
  rw [hfilt]
  exact inv_mul_cancel₀ (selbergDenom_pos s hz).ne' |> fun h => by
    rw [one_div]; exact h
lemma selbergW_eq_zero_of_not_dvd (s : BoundingSieve) (z d : ℕ) (h : ¬ (d ∣ s.prodPrimes ∧ d ≤ z)) :
    selbergW s z d = 0 := by
  unfold selbergW; rw [if_neg h]
lemma sum_nu_mul_selbergW (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) {l : ℕ} (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergW s z d else 0) =
      if l ≤ z then ((μ l : ℝ) * s.selbergTerms l) / selbergDenom s z else 0 := by
  have hSpos : 0 < selbergDenom s z := selbergDenom_pos s hz
  have hterm : ∀ d ∈ s.prodPrimes.divisors,
      (if l ∣ d then s.nu d * selbergW s z d else 0) =
        ∑ m ∈ s.prodPrimes.divisors.filter (· ≤ z),
          if l ∣ d ∧ d ∣ m then ((μ d : ℝ) * s.selbergTerms m) / selbergDenom s z else 0 := by
    intro d hd
    have hdP : d ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hd
    have hnu0 : s.nu d ≠ 0 := s.nu_ne_zero hdP
    by_cases hld : l ∣ d
    · rw [if_pos hld]
      by_cases hdz : d ≤ z
      · unfold selbergW
        rw [if_pos ⟨hdP, hdz⟩]
        have hfilt : s.prodPrimes.divisors.filter (fun m => d ∣ m ∧ m ≤ z) =
            (s.prodPrimes.divisors.filter (· ≤ z)).filter (fun m => d ∣ m) := by
          ext m; simp only [Finset.mem_filter]; tauto
        rw [hfilt, ← mul_assoc, Finset.mul_sum, Finset.sum_filter (s := s.prodPrimes.divisors.filter (· ≤ z))]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hdm : d ∣ m
        · rw [if_pos hdm, if_pos ⟨hld, hdm⟩]
          field_simp [hSpos.ne', hnu0]
        · rw [if_neg hdm, if_neg (fun h => hdm h.2)]
      · unfold selbergW
        rw [if_neg (fun h => hdz h.2), mul_zero]
        symm
        refine Finset.sum_eq_zero fun m hm => ?_
        have hmz : m ≤ z := (Finset.mem_filter.mp hm).2
        have hmpos : 0 < m := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero
          (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1))
        rw [if_neg fun h => hdz ((Nat.le_of_dvd hmpos h.2).trans hmz)]
    · rw [if_neg hld]
      symm
      exact Finset.sum_eq_zero fun m _ => if_neg (fun h => hld h.1)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hinner : ∀ m ∈ s.prodPrimes.divisors.filter (· ≤ z),
      (∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d ∧ d ∣ m then ((μ d : ℝ) * s.selbergTerms m) / selbergDenom s z else 0) =
        if m = l then ((μ l : ℝ) * s.selbergTerms l) / selbergDenom s z else 0 := by
    intro m hm
    have hmP : m ∣ s.prodPrimes := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1
    have hm_sq : Squarefree m := s.squarefree_of_dvd_prodPrimes hmP
    have hfactor : ∀ d ∈ s.prodPrimes.divisors,
        (if l ∣ d ∧ d ∣ m then ((μ d : ℝ) * s.selbergTerms m) / selbergDenom s z else 0) =
          (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) * (s.selbergTerms m / selbergDenom s z) := by
      intro d _; split_ifs <;> ring
    rw [Finset.sum_congr rfl hfactor, ← Finset.sum_mul]
    by_cases hlm : l ∣ m
    · obtain ⟨k, rfl⟩ := hlm
      have hcop : Nat.Coprime l k := (Nat.squarefree_mul_iff.mp hm_sq).1
      have hk0 : k ≠ 0 := fun h => s.prodPrimes_ne_zero (by rw [h, mul_zero] at hmP; exact zero_dvd_iff.mp hmP)
      have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hl
      have hmu_sum : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d ∧ d ∣ l * k then (μ d : ℝ) else 0) =
          (μ l : ℝ) * ∑ e ∈ k.divisors, (μ e : ℝ) := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        symm
        refine Finset.sum_nbij (fun e => l * e) ?_ ?_ ?_ ?_
        · intro e he
          have hek : e ∣ k := Nat.dvd_of_mem_divisors he
          refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(mul_dvd_mul_left l hek).trans hmP,
            s.prodPrimes_ne_zero⟩, dvd_mul_right l e, mul_dvd_mul_left l hek⟩
        · intro e1 _ e2 _ h
          exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl0) h
        · intro d hd
          obtain ⟨_, ⟨e, rfl⟩, hdlk⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
          have hek : e ∣ k := (mul_dvd_mul_iff_left hl0).mp hdlk
          exact ⟨e, Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hek, hk0⟩), rfl⟩
        · intro e he
          have hek : e ∣ k := Nat.dvd_of_mem_divisors he
          have hcop_le : Nat.Coprime l e := hcop.coprime_dvd_right hek
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_le, Int.cast_mul]
      rw [hmu_sum]
      have hzeta : (∑ e ∈ k.divisors, (μ e : ℝ)) = if k = 1 then 1 else 0 := by
        have hz_int : (∑ e ∈ k.divisors, μ e) = if k = 1 then 1 else 0 := by
          have h := congrArg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
            Nat.sum_divisorsAntidiagonal (f := fun d e => μ d * (↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) e)] at h
          have hsum : ∑ d ∈ k.divisors, μ d * (↑(ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) (k / d) =
              ∑ d ∈ k.divisors, μ d := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd_le : d ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (Nat.dvd_of_mem_divisors hd)
            have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (Nat.pos_of_ne_zero hk0)
            have hne0 : k / d ≠ 0 := (Nat.div_pos hd_le hd_pos).ne'
            simp [ArithmeticFunction.zeta_apply, hne0]
          rwa [hsum] at h
        have hcast := congrArg (fun z : ℤ => (z : ℝ)) hz_int
        push_cast at hcast
        simpa [apply_ite] using hcast
      rw [hzeta]
      by_cases hk1 : k = 1
      · subst hk1; rw [mul_one, if_pos rfl, if_pos rfl]; ring
      · have hne : l * k ≠ l := by
          intro heq
          have : l * k = l * 1 := by simpa using heq
          exact hk1 (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl0) this)
        rw [if_neg hk1, if_neg hne, mul_zero, zero_mul]
    · have hne : m ≠ l := fun h => hlm (h ▸ dvd_rfl)
      rw [if_neg hne]
      have hzero : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun d _ => if_neg (fun h => hlm (h.1.trans h.2))
      rw [hzero, zero_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (s.prodPrimes.divisors.filter (· ≤ z)) l]
  by_cases hlz : l ≤ z
  · have hmem : l ∈ s.prodPrimes.divisors.filter (· ≤ z) :=
      Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hl, s.prodPrimes_ne_zero⟩, hlz⟩
    rw [if_pos hmem, if_pos hlz]
  · have hnmem : l ∉ s.prodPrimes.divisors.filter (· ≤ z) := fun h => hlz (Finset.mem_filter.mp h).2
    rw [if_neg hnmem, if_neg hlz]
lemma mainSum_selbergW (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (lambdaSquared (selbergW s z)) = (selbergDenom s z)⁻¹ := by
  have hSpos : 0 < selbergDenom s z := selbergDenom_pos s hz
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hterm : ∀ l ∈ s.prodPrimes.divisors,
      (s.selbergTerms l)⁻¹ * (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergW s z d else 0) ^ 2 =
        if l ≤ z then s.selbergTerms l / (selbergDenom s z) ^ 2 else 0 := by
    intro l hl
    have hlP : l ∣ s.prodPrimes := Nat.dvd_of_mem_divisors hl
    rw [sum_nu_mul_selbergW s hz hlP]
    by_cases hlz : l ≤ z
    · rw [if_pos hlz, if_pos hlz]
      have hsq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
      have hmu_sq : ((μ l : ℝ)) ^ 2 = 1 := by
        have : (μ l) ^ 2 = 1 := by
          rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, ← pow_mul, mul_comm, pow_mul]
          norm_num
        exact_mod_cast this
      have hgpos : 0 < s.selbergTerms l := s.selbergTerms_pos hlP
      rw [div_pow, mul_pow, hmu_sq, one_mul]
      field_simp [hgpos.ne', hSpos.ne']
    · rw [if_neg hlz, if_neg hlz]; simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_div]
  change selbergDenom s z / (selbergDenom s z) ^ 2 = (selbergDenom s z)⁻¹
  field_simp [hSpos.ne']
lemma abs_selbergW_le_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) (d : ℕ) :
    |selbergW s z d| ≤ 1 := by
  by_cases hd : d ∣ s.prodPrimes ∧ d ≤ z
  · obtain ⟨hdP, hdz⟩ := hd
    have hSpos : 0 < selbergDenom s z := selbergDenom_pos s hz
    have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
    have hd_sq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
    have hd0 : d ≠ 0 := hd_sq.ne_zero
    unfold selbergW
    rw [if_pos ⟨hdP, hdz⟩, abs_mul, abs_div, abs_of_pos (mul_pos hSpos hnu_pos)]
    have hmu1 : |(μ d : ℝ)| = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sq]
      push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hmu1]
    set T := s.prodPrimes.divisors.filter (fun m => d ∣ m ∧ m ≤ z)
    have hT_nn : 0 ≤ ∑ m ∈ T, s.selbergTerms m :=
      Finset.sum_nonneg fun m hm => (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)).le
    rw [abs_of_nonneg hT_nn, one_div_mul_eq_div, div_le_one (mul_pos hSpos hnu_pos)]
    set E := s.prodPrimes.divisors.filter (fun e => Nat.Coprime d e ∧ d * e ≤ z)
    have hT_eq : ∑ m ∈ T, s.selbergTerms m = s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun e => d * e) ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨heP, hcop, hde⟩ := Finset.mem_filter.mp he
        have he_dvd := Nat.dvd_of_mem_divisors heP
        have hdeP : d * e ∣ s.prodPrimes := hcop.mul_dvd_of_dvd_of_dvd hdP he_dvd
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdeP, s.prodPrimes_ne_zero⟩, dvd_mul_right d e, hde⟩
      · intro e1 _ e2 _ h
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) h
      · intro m hm
        obtain ⟨hmP, ⟨e, rfl⟩, hde⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hm)
        have hdeP := Nat.dvd_of_mem_divisors hmP
        have hcop : Nat.Coprime d e := (Nat.squarefree_mul_iff.mp (s.squarefree_of_dvd_prodPrimes hdeP)).1
        exact ⟨e, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_left e d).trans hdeP, s.prodPrimes_ne_zero⟩, hcop, hde⟩), rfl⟩
      · intro e he
        have hcop := (Finset.mem_filter.mp he).2.1
        exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
    have hS_ge : (s.selbergTerms d * (s.nu d)⁻¹) * (∑ e ∈ E, s.selbergTerms e) ≤ selbergDenom s z := by
      have hdiv_d : (∑ a ∈ d.divisors, s.selbergTerms a) = s.selbergTerms d * (s.nu d)⁻¹ := by
        have h := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP
        rw [← Finset.sum_filter, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hdP] at h
        exact h
      rw [← hdiv_d, Finset.sum_mul_sum, ← Finset.sum_product']
      have hmaps : ∀ p ∈ d.divisors ×ˢ E, p.1 * p.2 ∈ s.prodPrimes.divisors.filter (· ≤ z) := by
        intro p hp
        obtain ⟨ha, he⟩ := Finset.mem_product.mp hp
        have had : p.1 ∣ d := Nat.dvd_of_mem_divisors ha
        obtain ⟨heP, hcop, hde⟩ := Finset.mem_filter.mp he
        have hcop_ae : Nat.Coprime p.1 p.2 := hcop.coprime_dvd_left had
        have haeP : p.1 * p.2 ∣ s.prodPrimes := hcop_ae.mul_dvd_of_dvd_of_dvd (had.trans hdP) (Nat.dvd_of_mem_divisors heP)
        have ha_le : p.1 ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) had
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨haeP, s.prodPrimes_ne_zero⟩,
          (Nat.mul_le_mul_right p.2 ha_le).trans hde⟩
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(d.divisors ×ˢ E) := by
        intro p1 hp1 p2 hp2 heq
        dsimp only at heq
        obtain ⟨ha1, he1⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp1)
        obtain ⟨ha2, he2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp2)
        have hd1 : p1.1 ∣ d := Nat.dvd_of_mem_divisors ha1
        have hd2 : p2.1 ∣ d := Nat.dvd_of_mem_divisors ha2
        have hcop1 : Nat.Coprime d p1.2 := (Finset.mem_filter.mp he1).2.1
        have hcop2 : Nat.Coprime d p2.2 := (Finset.mem_filter.mp he2).2.1
        have h1dvd2 : p1.1 ∣ p2.1 := (hcop2.coprime_dvd_left hd1).dvd_of_dvd_mul_right ⟨p1.2, heq.symm⟩
        have h2dvd1 : p2.1 ∣ p1.1 := (hcop1.coprime_dvd_left hd2).dvd_of_dvd_mul_right ⟨p2.2, heq⟩
        have ha_eq : p1.1 = p2.1 := Nat.dvd_antisymm h1dvd2 h2dvd1
        have ha_pos : 0 < p1.1 := Nat.pos_of_dvd_of_pos hd1 (Nat.pos_of_ne_zero hd0)
        rw [ha_eq] at heq
        exact Prod.ext ha_eq (Nat.eq_of_mul_eq_mul_left (ha_eq ▸ ha_pos) heq)
      have hrew : ∑ p ∈ d.divisors ×ˢ E, s.selbergTerms p.1 * s.selbergTerms p.2 =
          ∑ m ∈ (d.divisors ×ˢ E).image (fun p : ℕ × ℕ => p.1 * p.2), s.selbergTerms m := by
        rw [Finset.sum_image (f := fun m => s.selbergTerms m) hinj]
        refine Finset.sum_congr rfl fun p hp => ?_
        obtain ⟨ha, he⟩ := Finset.mem_product.mp hp
        have hcop_ae : Nat.Coprime p.1 p.2 := (Finset.mem_filter.mp he).2.1.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)
        exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop_ae).symm
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun m hm _ =>
        (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hm).1)).le
    rw [hT_eq]
    have hmul := mul_le_mul_of_nonneg_right hS_ge hnu_pos.le
    calc s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e
        = (s.selbergTerms d * (s.nu d)⁻¹) * (∑ e ∈ E, s.selbergTerms e) * s.nu d := by
          field_simp [hnu_pos.ne']
      _ ≤ selbergDenom s z * s.nu d := hmul
  · rw [selbergW_eq_zero_of_not_dvd s z d hd, abs_zero]; norm_num
theorem siftedSum_le_selberg (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.siftedSum ≤
      s.totalMass / selbergDenom s z +
        ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
          ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z), |s.rem (Nat.lcm d1 d2)| := by
  have hmain := s.siftedSum_le_mainSum_errSum_of_upperMoebius (lambdaSquared (selbergW s z))
    (upperMoebius_lambdaSquared (selbergW s z) (selbergW_one s hz))
  rw [mainSum_selbergW s hz, ← div_eq_mul_inv] at hmain
  refine hmain.trans (add_le_add le_rfl ?_)
  unfold BoundingSieve.errSum
  set D := s.prodPrimes.divisors.filter (· ≤ z)
  have herr_each : ∀ d ∈ s.prodPrimes.divisors,
      |lambdaSquared (selbergW s z) d| * |s.rem d| ≤
        ∑ d1 ∈ D, ∑ d2 ∈ D, if d = Nat.lcm d1 d2 then |s.rem (Nat.lcm d1 d2)| else 0 := by
    intro d hd
    have hdP := Nat.dvd_of_mem_divisors hd
    unfold lambdaSquared
    have h1 : |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          if d = Nat.lcm d1 d2 then selbergW s z d1 * selbergW s z d2 else 0| ≤
        ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          if d = Nat.lcm d1 d2 then |selbergW s z d1 * selbergW s z d2| else 0 := by
      calc _ ≤ ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors,
              if d = Nat.lcm d1 d2 then selbergW s z d1 * selbergW s z d2 else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
              |if d = Nat.lcm d1 d2 then selbergW s z d1 * selbergW s z d2 else 0| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    have h2 : ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          (if d = Nat.lcm d1 d2 then |selbergW s z d1 * selbergW s z d2| else 0) ≤
        ∑ d1 ∈ D, ∑ d2 ∈ D, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
      have hsub : d.divisors ⊆ s.prodPrimes.divisors :=
        Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero hdP
      calc _ ≤ ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
            if d = Nat.lcm d1 d2 then |selbergW s z d1 * selbergW s z d2| else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
          |>.trans (Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
        _ = ∑ d1 ∈ D, ∑ d2 ∈ D,
            if d = Nat.lcm d1 d2 then |selbergW s z d1 * selbergW s z d2| else 0 := by
          have hzero1 : ∀ d1 ∈ s.prodPrimes.divisors, d1 ∉ D →
              (∑ d2 ∈ s.prodPrimes.divisors,
                if d = Nat.lcm d1 d2 then |selbergW s z d1 * selbergW s z d2| else 0) = 0 := by
            intro d1 hd1 hnd1
            have hnot : ¬ (d1 ∣ s.prodPrimes ∧ d1 ≤ z) := fun h =>
              hnd1 (Finset.mem_filter.mpr ⟨hd1, h.2⟩)
            refine Finset.sum_eq_zero fun d2 _ => ?_
            rw [selbergW_eq_zero_of_not_dvd s z d1 hnot, zero_mul, abs_zero, ite_self]
          rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero1]
          refine Finset.sum_congr rfl fun d1 _ => ?_
          have hzero2 : ∀ d2 ∈ s.prodPrimes.divisors, d2 ∉ D →
              (if d = Nat.lcm d1 d2 then |selbergW s z d1 * selbergW s z d2| else 0) = 0 := by
            intro d2 hd2 hnd2
            have hnot : ¬ (d2 ∣ s.prodPrimes ∧ d2 ≤ z) := fun h =>
              hnd2 (Finset.mem_filter.mpr ⟨hd2, h.2⟩)
            rw [selbergW_eq_zero_of_not_dvd s z d2 hnot, mul_zero, abs_zero, ite_self]
          exact (Finset.sum_subset (Finset.filter_subset _ _) hzero2).symm
        _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun d1 _ => Finset.sum_le_sum fun d2 _ => ?_
          split_ifs
          · rw [abs_mul]
            exact mul_le_one₀ (abs_selbergW_le_one s hz d1) (abs_nonneg _) (abs_selbergW_le_one s hz d2)
          · exact le_rfl
    calc |lambdaSquared (selbergW s z) d| * |s.rem d|
        ≤ (∑ d1 ∈ D, ∑ d2 ∈ D, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0) * |s.rem d| :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (abs_nonneg _)
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, if d = Nat.lcm d1 d2 then |s.rem (Nat.lcm d1 d2)| else 0 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d1 _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d2 _ => ?_
          split_ifs with h
          · rw [← h, one_mul]
          · simp
  calc ∑ d ∈ s.prodPrimes.divisors, |lambdaSquared (selbergW s z) d| * |s.rem d|
      ≤ ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ D, ∑ d2 ∈ D,
          if d = Nat.lcm d1 d2 then |s.rem (Nat.lcm d1 d2)| else 0 := Finset.sum_le_sum herr_each
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ d ∈ s.prodPrimes.divisors,
          if d = Nat.lcm d1 d2 then |s.rem (Nat.lcm d1 d2)| else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d1 _ => Finset.sum_comm
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (Nat.lcm d1 d2)| := by
        refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
        have hlcmP : Nat.lcm d1 d2 ∈ s.prodPrimes.divisors :=
          Nat.mem_divisors.mpr ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1)
            (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1), s.prodPrimes_ne_zero⟩
        rw [Finset.sum_ite_eq' s.prodPrimes.divisors (Nat.lcm d1 d2), if_pos hlcmP]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Nat Real
namespace Gallagher
lemma prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hq.not_dvd_one
  | @insert a s has ih =>
    rw [Finset.prod_insert has] at hdvd
    rcases hq.dvd_mul.mp hdvd with ha | hs
    · exact ⟨a, Finset.mem_insert_self a s, ha⟩
    · obtain ⟨i, hi, hqi⟩ := ih hs
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩
lemma sum_inv_ge_log_succ (m : ℕ) :
    Real.log ((m : ℝ) + 1) ≤ ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : Real.log ((m : ℝ) + 2) - Real.log ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      have hdiv : ((m : ℝ) + 2) / ((m : ℝ) + 1) = 1 + 1 / ((m : ℝ) + 1) := by
        field_simp [hm1.ne']; ring
      rw [← Real.log_div (by positivity) hm1.ne', hdiv]
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((m : ℝ) + 1))
      linarith only [h]
    push_cast
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    linarith only [ih, hstep]
private lemma geom_sum_inv_prime_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ e ∈ Finset.range (m + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith only [hp2]
  have hr_lt : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith only [hp2])]; linarith only [hp2]
  have hr_ne : (1 : ℝ) / (p : ℝ) ≠ 1 := hr_lt.ne
  rw [geom_sum_eq hr_ne]
  have hden_pos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith only [hr_lt]
  have hnum_le : 1 - ((1 : ℝ) / (p : ℝ)) ^ (m + 1) ≤ 1 := by
    have hnn : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (m + 1) := by positivity
    linarith only [hnn]
  have heq : (((1 : ℝ) / (p : ℝ)) ^ (m + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
      (1 - ((1 : ℝ) / (p : ℝ)) ^ (m + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
    rw [← neg_div_neg_eq]; ring
  rw [heq]
  have hle : (1 - ((1 : ℝ) / (p : ℝ)) ^ (m + 1)) / (1 - (1 : ℝ) / (p : ℝ)) ≤
      1 / (1 - (1 : ℝ) / (p : ℝ)) :=
    div_le_div_of_nonneg_right hnum_le hden_pos.le
  have hident : 1 / (1 - (1 : ℝ) / (p : ℝ)) = (p : ℝ) / ((p : ℝ) - 1) := by
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith only [hp2]
    field_simp [hp0, hp1]
  linarith only [hle, hident]
private lemma factorization_le_self {p u : ℕ} (hp : p.Prime) (hu : 1 ≤ u) :
    u.factorization p ≤ u := by
  have h2 : 2 ^ (u.factorization p) ≤ p ^ (u.factorization p) := Nat.pow_le_pow_left hp.two_le _
  have hdvd : p ^ (u.factorization p) ∣ u := Nat.ordProj_dvd u p
  have hle : p ^ (u.factorization p) ≤ u := Nat.le_of_dvd hu hdvd
  have hlt : u.factorization p < 2 ^ (u.factorization p) := Nat.lt_two_pow_self
  omega
private lemma div_ordProj_primeFactors {p u : ℕ} (hp : p.Prime) (hu : u ≠ 0) :
    (u / p ^ (u.factorization p)).primeFactors = u.primeFactors.erase p := by
  have hdvd : p ^ (u.factorization p) ∣ u := Nat.ordProj_dvd u p
  have hpow0 : p ^ (u.factorization p) ≠ 0 := pow_ne_zero _ hp.ne_zero
  set v := u / p ^ (u.factorization p)
  have hv_mul : p ^ (u.factorization p) * v = u := Nat.mul_div_cancel' hdvd
  have hv0 : v ≠ 0 := fun h => hu (by rw [h, mul_zero] at hv_mul; exact hv_mul.symm)
  have hndvd : ¬ p ∣ v := by
    intro hdv
    have hpow_dvd : p ^ (u.factorization p + 1) ∣ u := by
      rw [pow_succ]
      conv_rhs => rw [← hv_mul]
      exact mul_dvd_mul_left _ hdv
    have hle := (hp.pow_dvd_iff_le_factorization hu).mp hpow_dvd
    omega
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_erase, ne_eq]
  constructor
  · rintro ⟨hq, hqv, _⟩
    have hqu : q ∣ u := hqv.trans (Nat.div_dvd_of_dvd hdvd)
    have hqp : q ≠ p := fun h => hndvd (h ▸ hqv)
    exact ⟨hqp, hq, hqu, hu⟩
  · rintro ⟨hqp, hq, hqu, _⟩
    refine ⟨hq, ?_, hv0⟩
    rw [← hv_mul] at hqu
    rcases hq.dvd_mul.mp hqu with hqpow | hqv
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpow)) hqp
    · exact hqv
private lemma sum_inv_smooth_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (m : ℕ) :
    ∑ u ∈ (Finset.Icc 1 m).filter (fun u : ℕ => u.primeFactors ⊆ S), (1 : ℝ) / (u : ℝ) ≤
      ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (Finset.Icc 1 m).filter (fun u : ℕ => u.primeFactors ⊆ ∅) ⊆ {1} := by
      intro u hu
      obtain ⟨hI, hpf⟩ := Finset.mem_filter.mp hu
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hI).1
      have hemp : u.primeFactors = ∅ := Finset.subset_empty.mp hpf
      have heq1 : u = 1 := by
        by_contra hne
        have hgt : 1 < u := by omega
        obtain ⟨q, hq, hqu⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
        have : q ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqu, by omega⟩
        rw [hemp] at this; exact Finset.notMem_empty q this
      exact Finset.mem_singleton.mpr heq1
    calc _ ≤ ∑ u ∈ ({1} : Finset ℕ), (1 : ℝ) / (u : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS]
    let PS := (Finset.Icc 1 m).filter (fun u : ℕ => u.primeFactors ⊆ S)
    let PpS := (Finset.Icc 1 m).filter (fun u : ℕ => u.primeFactors ⊆ insert p S)
    let fmap : ℕ → ℕ × ℕ := fun u => (u.factorization p, u / p ^ (u.factorization p))
    have hmaps : ∀ u ∈ PpS, fmap u ∈ Finset.range (m + 1) ×ˢ PS := by
      intro u hu
      obtain ⟨hI, hpf⟩ := Finset.mem_filter.mp hu
      obtain ⟨hu1, hum⟩ := Finset.mem_Icc.mp hI
      have he_le : u.factorization p ≤ m := (factorization_le_self hp hu1).trans hum
      have hdvd : p ^ (u.factorization p) ∣ u := Nat.ordProj_dvd u p
      have hmul : p ^ (u.factorization p) * (u / p ^ (u.factorization p)) = u := Nat.mul_div_cancel' hdvd
      have hv1 : 1 ≤ u / p ^ (u.factorization p) :=
        Nat.div_pos (Nat.le_of_dvd hu1 hdvd) (pow_pos hp.pos _)
      have hvm : u / p ^ (u.factorization p) ≤ m := (Nat.div_le_self u _).trans hum
      have hvpf : (u / p ^ (u.factorization p)).primeFactors ⊆ S := by
        rw [div_ordProj_primeFactors hp (by omega)]
        intro q hq
        have ⟨hqp, hqu⟩ := Finset.mem_erase.mp hq
        rcases Finset.mem_insert.mp (hpf hqu) with rfl | hqS
        · exact absurd rfl hqp
        · exact hqS
      dsimp only [fmap]
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv1, hvm⟩, hvpf⟩⟩
    have hinj : Set.InjOn fmap ↑PpS := by
      intro u1 _ u2 _ heq
      have h1 : p ^ (u1.factorization p) * (u1 / p ^ (u1.factorization p)) = u1 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd u1 p)
      have h2 : p ^ (u2.factorization p) * (u2 / p ^ (u2.factorization p)) = u2 :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd u2 p)
      have hfst : u1.factorization p = u2.factorization p := congrArg Prod.fst heq
      have hsnd : u1 / p ^ (u1.factorization p) = u2 / p ^ (u2.factorization p) := congrArg Prod.snd heq
      rw [← h1, ← h2, hsnd, hfst]
    have hval : ∀ u ∈ PpS, (1 : ℝ) / (u : ℝ) =
        ((1 : ℝ) / (p : ℝ)) ^ (fmap u).1 * ((1 : ℝ) / ((fmap u).2 : ℝ)) := by
      intro u _
      have hmul : p ^ (u.factorization p) * (u / p ^ (u.factorization p)) = u :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd u p)
      have hr : (u : ℝ) = (p : ℝ) ^ (u.factorization p) * ((u / p ^ (u.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast hmul.symm
      dsimp only [fmap]
      rw [hr, one_div_pow, one_div_mul_one_div]
    calc ∑ u ∈ PpS, (1 : ℝ) / (u : ℝ)
        = ∑ u ∈ PpS, ((1 : ℝ) / (p : ℝ)) ^ (fmap u).1 * ((1 : ℝ) / ((fmap u).2 : ℝ)) :=
          Finset.sum_congr rfl hval
      _ = ∑ x ∈ PpS.image fmap, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) :=
          (Finset.sum_image (f := fun x : ℕ × ℕ => ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ))) hinj).symm
      _ ≤ ∑ x ∈ Finset.range (m + 1) ×ˢ PS, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity
      _ = (∑ e ∈ Finset.range (m + 1), ((1 : ℝ) / (p : ℝ)) ^ e) * (∑ v ∈ PS, (1 : ℝ) / (v : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
      _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) * (∏ q ∈ S, ((q : ℝ) / ((q : ℝ) - 1))) := by
          have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          exact mul_le_mul (geom_sum_inv_prime_le hp m) (ih hS') (Finset.sum_nonneg fun _ _ => by positivity)
            (div_nonneg (by linarith only [hp2]) (by linarith only [hp2]))
private lemma div_totient_eq_prod_primeFactors_local {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) / (m.totient : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hcast : (m.totient : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have hq := Nat.totient_eq_mul_prod_factors m
    have hcast_q : ((m.totient : ℚ) : ℝ) =
        (((m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by exact_mod_cast hq
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub,
      Rat.cast_one, Rat.cast_inv] using hcast_q
  rw [hcast, div_mul_eq_div_div, div_self hmpos.ne', one_div, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith only [h2]
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith only [h2]
  field_simp [hp0, hp1]
lemma sum_inv_coprime_ge {H : ℕ} (hH : 1 ≤ H) (m : ℕ) :
    ((H.totient : ℝ) / (H : ℝ)) * Real.log ((m : ℝ) + 1) ≤
      ∑ a ∈ (Finset.Icc 1 m).filter (fun a : ℕ => Nat.Coprime a H), (1 : ℝ) / (a : ℝ) := by
  let A := (Finset.Icc 1 m).filter (fun a : ℕ => Nat.Coprime a H)
  let U := (Finset.Icc 1 m).filter (fun u : ℕ => u.primeFactors ⊆ H.primeFactors)
  let ψ : ℕ → ℕ × ℕ := fun n =>
    (∏ p ∈ n.primeFactors \ H.primeFactors, p ^ (n.factorization p),
     ∏ p ∈ n.primeFactors ∩ H.primeFactors, p ^ (n.factorization p))
  have hprod_eq : ∀ n ∈ Finset.Icc 1 m, (ψ n).1 * (ψ n).2 = n := by
    intro n hn
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    dsimp only [ψ]
    rw [mul_comm, Finset.prod_inter_mul_prod_sdiff]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hmaps : ∀ n ∈ Finset.Icc 1 m, ψ n ∈ A ×ˢ U := by
    intro n hn
    obtain ⟨hn1, hnm⟩ := Finset.mem_Icc.mp hn
    have hmul := hprod_eq n hn
    have ha_pos : 1 ≤ (ψ n).1 := by
      dsimp only [ψ]
      exact Finset.one_le_prod' fun p hp =>
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos
    have hu_pos : 1 ≤ (ψ n).2 := by
      dsimp only [ψ]
      exact Finset.one_le_prod' fun p hp =>
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
    have ha_le : (ψ n).1 ≤ m := (Nat.le_of_dvd (by omega) ⟨(ψ n).2, hmul.symm⟩).trans hnm
    have hu_le : (ψ n).2 ≤ m := (Nat.le_of_dvd (by omega) ⟨(ψ n).1, by rw [mul_comm]; exact hmul.symm⟩).trans hnm
    have ha_cop : Nat.Coprime (ψ n).1 H := by
      refine Nat.coprime_of_dvd fun q hq hqa hqH => ?_
      dsimp only [ψ] at hqa
      have hqmem : q ∈ H.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqH, by omega⟩
      obtain ⟨p, hp, hqpow⟩ := prime_dvd_finset_prod hq hqa
      have hpeq : q = p := (Nat.prime_dvd_prime_iff_eq hq
        (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1)).mp (hq.dvd_of_dvd_pow hqpow)
      exact (Finset.mem_sdiff.mp hp).2 (hpeq ▸ hqmem)
    have hu_pf : (ψ n).2.primeFactors ⊆ H.primeFactors := by
      intro q hq
      have hqpr := Nat.prime_of_mem_primeFactors hq
      have hqdvd := Nat.dvd_of_mem_primeFactors hq
      dsimp only [ψ] at hqdvd
      obtain ⟨p, hp, hqpow⟩ := prime_dvd_finset_prod hqpr hqdvd
      have hpeq : q = p := (Nat.prime_dvd_prime_iff_eq hqpr
        (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1)).mp (hqpr.dvd_of_dvd_pow hqpow)
      exact hpeq ▸ (Finset.mem_inter.mp hp).2
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha_pos, ha_le⟩, ha_cop⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu_pos, hu_le⟩, hu_pf⟩⟩
  have hinj : Set.InjOn ψ ↑(Finset.Icc 1 m) := by
    intro n1 hn1 n2 hn2 heq
    rw [← hprod_eq n1 hn1, ← hprod_eq n2 hn2, heq]
  have hsum_le : ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) ≤
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ u ∈ U, (1 : ℝ) / (u : ℝ)) := by
    calc ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ Finset.Icc 1 m, ((1 : ℝ) / ((ψ n).1 : ℝ)) * ((1 : ℝ) / ((ψ n).2 : ℝ)) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hr : (n : ℝ) = ((ψ n).1 : ℝ) * ((ψ n).2 : ℝ) := by exact_mod_cast (hprod_eq n hn).symm
          rw [hr, one_div_mul_one_div]
      _ = ∑ x ∈ (Finset.Icc 1 m).image ψ, ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) :=
          (Finset.sum_image (f := fun x : ℕ × ℕ => ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ))) hinj).symm
      _ ≤ ∑ x ∈ A ×ˢ U, ((1 : ℝ) / (x.1 : ℝ)) * ((1 : ℝ) / (x.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity
      _ = (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ u ∈ U, (1 : ℝ) / (u : ℝ)) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
  have hU_le : ∑ u ∈ U, (1 : ℝ) / (u : ℝ) ≤ (H : ℝ) / (H.totient : ℝ) := by
    rw [div_totient_eq_prod_primeFactors_local hH]
    exact sum_inv_smooth_le H.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp) m
  have hA_nn : 0 ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hφpos : (0 : ℝ) < H.totient := by exact_mod_cast Nat.totient_pos.mpr hH
  have hcomb : Real.log ((m : ℝ) + 1) ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * ((H : ℝ) / (H.totient : ℝ)) :=
    (sum_inv_ge_log_succ m).trans (hsum_le.trans (mul_le_mul_of_nonneg_left hU_le hA_nn))
  calc ((H.totient : ℝ) / (H : ℝ)) * Real.log ((m : ℝ) + 1)
      ≤ ((H.totient : ℝ) / (H : ℝ)) * ((∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * ((H : ℝ) / (H.totient : ℝ))) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by field_simp [hHpos.ne', hφpos.ne']
lemma sum_inv_rad_eq_le {h : ℕ} (m : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    let A := (Finset.Icc 1 m).filter (fun a : ℕ => Nat.Coprime a h)
    let B := (Finset.Icc 1 m).filter (fun b : ℕ => Odd b)
    ∑ x ∈ (A ×ˢ B).filter (fun x : ℕ × ℕ => (x.1 * x.2).primeFactors = S),
      (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) ≤
      ∏ p ∈ S, (if p ∣ h then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2)) := by
  intro A B
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have hsub : (A ×ˢ B).filter (fun x : ℕ × ℕ => (x.1 * x.2).primeFactors = ∅) ⊆ {(1, 1)} := by
      intro x hx
      obtain ⟨hxAB, hpf⟩ := Finset.mem_filter.mp hx
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hxAB
      have ha1 : 1 ≤ x.1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
      have hb1 : 1 ≤ x.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
      have hmul1 : x.1 * x.2 = 1 := by
        by_contra hne
        obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
        have : q ∈ (x.1 * x.2).primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, by positivity⟩
        rw [hpf] at this; exact Finset.notMem_empty q this
      have hx1 : x.1 = 1 := (mul_eq_one.mp hmul1).1
      have hx2 : x.2 = 1 := (mul_eq_one.mp hmul1).2
      exact Finset.mem_singleton.mpr (Prod.ext hx1 hx2)
    calc _ ≤ ∑ x ∈ ({(1, 1)} : Finset (ℕ × ℕ)), (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | @insert p S hpS ih =>
    have ⟨hp, hp3⟩ := hS p (Finset.mem_insert_self p S)
    have hp_r3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hS' : ∀ q ∈ S, q.Prime ∧ 3 ≤ q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS]
    let FS := (A ×ˢ B).filter (fun x : ℕ × ℕ => (x.1 * x.2).primeFactors = S)
    let FpS := (A ×ˢ B).filter (fun x : ℕ × ℕ => (x.1 * x.2).primeFactors = insert p S)
    let Eset : Finset (ℕ × ℕ) :=
      if p ∣ h then ({0} : Finset ℕ) ×ˢ Finset.Icc 1 m
      else (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).erase (0, 0)
    let fmap : (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun x =>
      ((x.1.factorization p, x.2.factorization p),
       (x.1 / p ^ (x.1.factorization p), x.2 / p ^ (x.2.factorization p)))
    have hmaps : ∀ x ∈ FpS, fmap x ∈ Eset ×ˢ FS := by
      intro x hx
      obtain ⟨hxAB, hpf⟩ := Finset.mem_filter.mp hx
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hxAB
      obtain ⟨haI, ha_cop⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbI, hb_odd⟩ := Finset.mem_filter.mp hb
      obtain ⟨ha1, ham⟩ := Finset.mem_Icc.mp haI
      obtain ⟨hb1, hbm⟩ := Finset.mem_Icc.mp hbI
      have he_le : x.1.factorization p ≤ m := (factorization_le_self hp ha1).trans ham
      have hf_le : x.2.factorization p ≤ m := (factorization_le_self hp hb1).trans hbm
      have hda := Nat.ordProj_dvd x.1 p
      have hdb := Nat.ordProj_dvd x.2 p
      have hmula : p ^ (x.1.factorization p) * (x.1 / p ^ (x.1.factorization p)) = x.1 := Nat.mul_div_cancel' hda
      have hmulb : p ^ (x.2.factorization p) * (x.2 / p ^ (x.2.factorization p)) = x.2 := Nat.mul_div_cancel' hdb
      have ha'1 : 1 ≤ x.1 / p ^ (x.1.factorization p) :=
        Nat.div_pos (Nat.le_of_dvd ha1 hda) (pow_pos hp.pos _)
      have hb'1 : 1 ≤ x.2 / p ^ (x.2.factorization p) :=
        Nat.div_pos (Nat.le_of_dvd hb1 hdb) (pow_pos hp.pos _)
      have ha'_cop : Nat.Coprime (x.1 / p ^ (x.1.factorization p)) h :=
        ha_cop.coprime_dvd_left (Nat.div_dvd_of_dvd hda)
      have hb'_odd : Odd (x.2 / p ^ (x.2.factorization p)) := by
        rcases Nat.even_or_odd (x.2 / p ^ (x.2.factorization p)) with ⟨k, hk⟩ | hodd
        · exfalso
          have h2dvd : 2 ∣ x.2 := ⟨p ^ (x.2.factorization p) * k, by
            calc x.2 = p ^ (x.2.factorization p) * (x.2 / p ^ (x.2.factorization p)) := hmulb.symm
              _ = p ^ (x.2.factorization p) * (k + k) := by rw [hk]
              _ = 2 * (p ^ (x.2.factorization p) * k) := by ring⟩
          rcases hb_odd with ⟨r, hr⟩; rcases h2dvd with ⟨s, hs⟩; omega
        · exact hodd
      have hpf_prod : ((x.1 / p ^ (x.1.factorization p)) * (x.2 / p ^ (x.2.factorization p))).primeFactors = S := by
        have hdiv_eq : (x.1 / p ^ (x.1.factorization p)) * (x.2 / p ^ (x.2.factorization p)) =
            (x.1 * x.2) / p ^ ((x.1 * x.2).factorization p) := by
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, pow_add]
          exact Nat.div_mul_div_comm hda hdb
        rw [hdiv_eq, div_ordProj_primeFactors hp (by positivity), hpf, Finset.erase_insert hpS]
      have hpmem : p ∈ (x.1 * x.2).primeFactors := by rw [hpf]; exact Finset.mem_insert_self p S
      have hpdvd : p ∣ x.1 * x.2 := Nat.dvd_of_mem_primeFactors hpmem
      have hef_nz : (x.1.factorization p, x.2.factorization p) ≠ (0, 0) := by
        intro h00
        have he0 : x.1.factorization p = 0 := congrArg Prod.fst h00
        have hf0 : x.2.factorization p = 0 := congrArg Prod.snd h00
        have hprod0 : (x.1 * x.2).factorization p = 0 := by
          rw [Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply, he0, hf0]
        have hpos : 0 < (x.1 * x.2).factorization p :=
          hp.factorization_pos_of_dvd (by positivity) hpdvd
        omega
      have hE : (x.1.factorization p, x.2.factorization p) ∈ Eset := by
        dsimp only [Eset]
        split_ifs with hph
        · have he0 : x.1.factorization p = 0 := by
            by_contra hne
            have hpa : p ∣ x.1 := Nat.dvd_of_mem_primeFactors
              (Nat.mem_primeFactors.mpr ⟨hp, (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
                |> fun h => (pow_one p ▸ h), by omega⟩)
            exact hp.not_dvd_one (ha_cop.gcd_eq_one ▸ Nat.dvd_gcd hpa hph)
          have hf1 : 1 ≤ x.2.factorization p := by
            by_contra hf0; exact hef_nz (Prod.ext he0 (by omega))
          exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr he0, Finset.mem_Icc.mpr ⟨hf1, hf_le⟩⟩
        · exact Finset.mem_erase.mpr ⟨hef_nz, Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩⟩
      exact Finset.mem_product.mpr ⟨hE, Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha'1, (Nat.div_le_self _ _).trans ham⟩, ha'_cop⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb'1, (Nat.div_le_self _ _).trans hbm⟩, hb'_odd⟩⟩,
         hpf_prod⟩⟩
    have hinj : Set.InjOn fmap ↑FpS := by
      intro x1 _ x2 _ heq
      have h1a := Nat.mul_div_cancel' (Nat.ordProj_dvd x1.1 p)
      have h1b := Nat.mul_div_cancel' (Nat.ordProj_dvd x1.2 p)
      have h2a := Nat.mul_div_cancel' (Nat.ordProj_dvd x2.1 p)
      have h2b := Nat.mul_div_cancel' (Nat.ordProj_dvd x2.2 p)
      have he1 : x1.1.factorization p = x2.1.factorization p := congrArg (fun z => z.1.1) heq
      have he2 : x1.2.factorization p = x2.2.factorization p := congrArg (fun z => z.1.2) heq
      have ha' : x1.1 / p ^ (x1.1.factorization p) = x2.1 / p ^ (x2.1.factorization p) :=
        congrArg (fun z => z.2.1) heq
      have hb' : x1.2 / p ^ (x1.2.factorization p) = x2.2 / p ^ (x2.2.factorization p) :=
        congrArg (fun z => z.2.2) heq
      exact Prod.ext (by rw [← h1a, ← h2a, ha', he1]) (by rw [← h1b, ← h2b, hb', he2])
    have hEsum : ∑ ef ∈ Eset, ((1 : ℝ) / (p : ℝ)) ^ ef.1 * ((1 : ℝ) / (p : ℝ)) ^ ef.2 ≤
        if p ∣ h then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2) := by
      dsimp only [Eset]
      split_ifs with hph
      · rw [Finset.sum_product, Finset.sum_singleton]
        simp only [pow_zero, one_mul]
        have hgeom := geom_sum_inv_prime_le hp m
        have hsplit : ∑ f ∈ Finset.range (m + 1), ((1 : ℝ) / (p : ℝ)) ^ f =
            1 + ∑ f ∈ Finset.Icc 1 m, ((1 : ℝ) / (p : ℝ)) ^ f := by
          rw [show Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
          rw [Finset.sum_insert (by simp), pow_zero]
        have hident : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith only [hp_r3]
          field_simp [hp1]; ring
        linarith only [hgeom, hsplit, hident]
      · have h00 : (0, 0) ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1) := by simp
        have hsum_er : ∑ ef ∈ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).erase (0, 0),
              ((1 : ℝ) / (p : ℝ)) ^ ef.1 * ((1 : ℝ) / (p : ℝ)) ^ ef.2 =
            (∑ e ∈ Finset.range (m + 1), ((1 : ℝ) / (p : ℝ)) ^ e) ^ 2 - 1 := by
          have hadd := Finset.add_sum_erase (Finset.range (m + 1) ×ˢ Finset.range (m + 1))
            (fun ef : ℕ × ℕ => ((1 : ℝ) / (p : ℝ)) ^ ef.1 * ((1 : ℝ) / (p : ℝ)) ^ ef.2) h00
          have hprod : ∑ ef ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1),
              ((1 : ℝ) / (p : ℝ)) ^ ef.1 * ((1 : ℝ) / (p : ℝ)) ^ ef.2 =
              (∑ e ∈ Finset.range (m + 1), ((1 : ℝ) / (p : ℝ)) ^ e) ^ 2 := by
            rw [Finset.sum_product, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
          simp only [pow_zero, mul_one] at hadd
          linarith only [hadd, hprod]
        rw [hsum_er]
        have hgeom := geom_sum_inv_prime_le hp m
        have hsq : (∑ e ∈ Finset.range (m + 1), ((1 : ℝ) / (p : ℝ)) ^ e) ^ 2 ≤
            ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hgeom 2
        have halg : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 ≤ (2 : ℝ) / ((p : ℝ) - 2) := by
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp_r3]
          have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith only [hp_r3]
          have hdiff : (2 : ℝ) / ((p : ℝ) - 2) - (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1) =
              (p : ℝ) / (((p : ℝ) - 2) * ((p : ℝ) - 1) ^ 2) := by
            field_simp [hp1.ne', hp2.ne']; ring
          have hpos : 0 ≤ (p : ℝ) / (((p : ℝ) - 2) * ((p : ℝ) - 1) ^ 2) := by positivity
          linarith only [hdiff, hpos]
        linarith only [hsq, halg]
    have hval : ∀ x ∈ FpS, (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) =
        (((1 : ℝ) / (p : ℝ)) ^ (fmap x).1.1 * ((1 : ℝ) / (p : ℝ)) ^ (fmap x).1.2) *
          ((1 : ℝ) / (((fmap x).2.1 : ℝ) * ((fmap x).2.2 : ℝ))) := by
      intro x _
      have ha : (x.1 : ℝ) = (p : ℝ) ^ (x.1.factorization p) * ((x.1 / p ^ (x.1.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd x.1 p)).symm
      have hb : (x.2 : ℝ) = (p : ℝ) ^ (x.2.factorization p) * ((x.2 / p ^ (x.2.factorization p) : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.ordProj_dvd x.2 p)).symm
      dsimp only [fmap]
      rw [ha, hb]
      simp only [one_div, inv_pow, mul_inv]
      ring
    have hg_nn : 0 ≤ if p ∣ h then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2) := by
      split_ifs <;> exact div_nonneg (by norm_num) (by linarith only [hp_r3])
    calc ∑ x ∈ FpS, (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))
        = ∑ x ∈ FpS, ((((1 : ℝ) / (p : ℝ)) ^ (fmap x).1.1 * ((1 : ℝ) / (p : ℝ)) ^ (fmap x).1.2) *
            ((1 : ℝ) / (((fmap x).2.1 : ℝ) * ((fmap x).2.2 : ℝ)))) := Finset.sum_congr rfl hval
      _ = ∑ z ∈ FpS.image fmap, ((((1 : ℝ) / (p : ℝ)) ^ z.1.1 * ((1 : ℝ) / (p : ℝ)) ^ z.1.2) *
            ((1 : ℝ) / ((z.2.1 : ℝ) * (z.2.2 : ℝ)))) :=
          (Finset.sum_image (f := fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
            (((1 : ℝ) / (p : ℝ)) ^ z.1.1 * ((1 : ℝ) / (p : ℝ)) ^ z.1.2) *
              ((1 : ℝ) / ((z.2.1 : ℝ) * (z.2.2 : ℝ)))) hinj).symm
      _ ≤ ∑ z ∈ Eset ×ˢ FS, ((((1 : ℝ) / (p : ℝ)) ^ z.1.1 * ((1 : ℝ) / (p : ℝ)) ^ z.1.2) *
            ((1 : ℝ) / ((z.2.1 : ℝ) * (z.2.2 : ℝ)))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity
      _ = (∑ ef ∈ Eset, ((1 : ℝ) / (p : ℝ)) ^ ef.1 * ((1 : ℝ) / (p : ℝ)) ^ ef.2) *
            (∑ y ∈ FS, (1 : ℝ) / ((y.1 : ℝ) * (y.2 : ℝ))) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ef _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
      _ ≤ (if p ∣ h then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2)) *
            ∏ q ∈ S, (if q ∣ h then (1 : ℝ) / ((q : ℝ) - 1) else (2 : ℝ) / ((q : ℝ) - 2)) :=
          mul_le_mul hEsum (ih hS') (Finset.sum_nonneg fun _ _ => by positivity) hg_nn
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Nat Real ArithmeticFunction BoundingSieve
namespace Gallagher
noncomputable def primePairNu (h : ℕ) : ArithmeticFunction ℝ where
  toFun := fun n =>
    if n = 0 then 0 else (∏ p ∈ n.primeFactors, (if p ∣ h then (1 : ℝ) else 2)) / (n : ℝ)
  map_zero' := by simp
lemma primePairNu_isMultiplicative (h : ℕ) : (primePairNu h).IsMultiplicative := by
  refine ⟨by simp [primePairNu], fun {a b} hab => ?_⟩
  by_cases ha : a = 0
  · subst ha; simp [primePairNu]
  by_cases hb : b = 0
  · subst hb; simp [primePairNu]
  have hab0 : a * b ≠ 0 := mul_ne_zero ha hb
  change (if a * b = 0 then 0 else (∏ p ∈ (a * b).primeFactors, (if p ∣ h then (1 : ℝ) else 2)) / ((a * b : ℕ) : ℝ)) =
    (if a = 0 then 0 else (∏ p ∈ a.primeFactors, (if p ∣ h then (1 : ℝ) else 2)) / (a : ℝ)) *
    (if b = 0 then 0 else (∏ p ∈ b.primeFactors, (if p ∣ h then (1 : ℝ) else 2)) / (b : ℝ))
  rw [if_neg hab0, if_neg ha, if_neg hb, Nat.primeFactors_mul ha hb,
    Finset.prod_union hab.disjoint_primeFactors, Nat.cast_mul, mul_div_mul_comm]
lemma primePairNu_apply_prime (h : ℕ) {p : ℕ} (hp : p.Prime) :
    primePairNu h p = (if p ∣ h then (1 : ℝ) else 2) / (p : ℝ) := by
  change (if p = 0 then 0 else (∏ q ∈ p.primeFactors, (if q ∣ h then (1 : ℝ) else 2)) / (p : ℝ)) = _
  rw [if_neg hp.ne_zero, hp.primeFactors, Finset.prod_singleton]
def primePairProdPrimes (z : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 z).filter (fun p : ℕ => p.Prime ∧ Odd p), p
private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    have hp := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hpS, Nat.squarefree_mul_iff]
    refine ⟨?_, hp.squarefree, ih hS'⟩
    refine Nat.coprime_of_dvd fun q hq hqp hqprod => ?_
    have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    obtain ⟨r, hrS, hqr⟩ := prime_dvd_finset_prod hq hqprod
    have hreq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hS' r hrS)).mp hqr
    exact hpS (hqeq ▸ hreq ▸ hrS)
lemma prime_dvd_primePairProdPrimes {p z : ℕ} (hp : p.Prime) (hdvd : p ∣ primePairProdPrimes z) :
    Odd p ∧ p ≤ z := by
  unfold primePairProdPrimes at hdvd
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hdvd
  obtain ⟨hqI, hqpr, hqodd⟩ := Finset.mem_filter.mp hq
  have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqpr).mp hpq
  exact heq ▸ ⟨hqodd, (Finset.mem_Icc.mp hqI).2⟩
noncomputable def primePairSieve (x h z : ℕ) : BoundingSieve where
  support := (Finset.Icc 1 x).image (fun n : ℕ => n * (n + h))
  prodPrimes := primePairProdPrimes z
  prodPrimes_squarefree := squarefree_prod_primes _ fun _ hp => (Finset.mem_filter.mp hp).2.1
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (x : ℝ)
  nu := primePairNu h
  nu_mult := primePairNu_isMultiplicative h
  nu_pos_of_prime := fun p hp _ => by
    rw [primePairNu_apply_prime h hp]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    split_ifs <;> positivity
  nu_lt_one_of_prime := fun p hp hdvd => by
    rw [primePairNu_apply_prime h hp]
    have ⟨hodd, _⟩ := prime_dvd_primePairProdPrimes hp hdvd
    have hp3 : 3 ≤ p := by
      have h2 := hp.two_le
      rcases hodd with ⟨k, hk⟩; omega
    have hpr : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    rw [div_lt_one (by linarith only [hpr])]
    split_ifs <;> linarith only [hpr]
def cardModSol (h d : ℕ) : ℕ :=
  ((Finset.range d).filter (fun r : ℕ => d ∣ r * (r + h))).card
private lemma dvd_poly_iff_mod (h d n : ℕ) :
    d ∣ n * (n + h) ↔ d ∣ (n % d) * (n % d + h) := by
  have h1 : n ≡ n % d [MOD d] := (Nat.mod_modEq n d).symm
  have h2 : n + h ≡ n % d + h [MOD d] := h1.add_right h
  have h3 : n * (n + h) ≡ (n % d) * (n % d + h) [MOD d] := h1.mul h2
  change n * (n + h) % d = (n % d) * (n % d + h) % d at h3
  simp only [Nat.dvd_iff_mod_eq_zero, h3]
private lemma cardModSol_prime (h : ℕ) {p : ℕ} (hp : p.Prime) :
    cardModSol h p = if p ∣ h then 1 else 2 := by
  unfold cardModSol
  split_ifs with hph
  · have hfilt : (Finset.range p).filter (fun r : ℕ => p ∣ r * (r + h)) = {0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hrp, hd⟩
        rcases hp.dvd_mul.mp hd with hr | hrh
        · exact Nat.eq_zero_of_dvd_of_lt hr hrp
        · exact Nat.eq_zero_of_dvd_of_lt ((Nat.dvd_add_left hph).mp hrh) hrp
      · rintro rfl; exact ⟨hp.pos, by simp⟩
    rw [hfilt, Finset.card_singleton]
  · set r0 : ℕ := p - h % p
    have hmod_pos : 0 < h % p := Nat.pos_of_ne_zero (fun h0 => hph (Nat.dvd_of_mod_eq_zero h0))
    have hmod_lt : h % p < p := Nat.mod_lt h hp.pos
    have hr0_pos : 0 < r0 := by dsimp [r0]; omega
    have hr0_lt : r0 < p := by dsimp [r0]; omega
    have hr0_dvd : p ∣ r0 + h := by
      have hdm := Nat.div_add_mod h p
      refine ⟨h / p + 1, ?_⟩
      rw [Nat.mul_add, mul_one]; dsimp [r0]; omega
    have hfilt : (Finset.range p).filter (fun r : ℕ => p ∣ r * (r + h)) = {0, r0} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hrp, hd⟩
        rcases hp.dvd_mul.mp hd with hr | hrh
        · left; exact Nat.eq_zero_of_dvd_of_lt hr hrp
        · right
          have hmod_eq : (r + h % p) % p = 0 := by
            have := Nat.dvd_iff_mod_eq_zero.mp hrh
            simpa [Nat.add_mod] using this
          have hsum_dvd : p ∣ r + h % p := Nat.dvd_of_mod_eq_zero hmod_eq
          obtain ⟨k, hk⟩ := hsum_dvd
          have hk1 : k = 1 := by
            have : 0 < p * k := by omega
            have : p * k < p * 2 := by omega
            nlinarith only [hp.pos, this, hk, hrp, hmod_lt, hmod_pos]
          rw [hk1, mul_one] at hk
          dsimp [r0]; omega
      · rintro (rfl | rfl)
        · exact ⟨hp.pos, by simp⟩
        · exact ⟨hr0_lt, dvd_mul_of_dvd_right hr0_dvd r0⟩
    rw [hfilt, Finset.card_pair (by omega : (0 : ℕ) ≠ r0)]
private lemma cardModSol_mul_coprime (h : ℕ) {a b : ℕ} (hab : Nat.Coprime a b) :
    cardModSol h (a * b) = cardModSol h a * cardModSol h b := by
  by_cases ha : a = 0
  · subst ha; simp [cardModSol]
  by_cases hb : b = 0
  · subst hb; simp [cardModSol]
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
  let fmap : ℕ → ℕ × ℕ := fun r => (r % a, r % b)
  have hmaps_all : ∀ r ∈ Finset.range (a * b), fmap r ∈ Finset.range a ×ˢ Finset.range b := by
    intro r _
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r ha_pos),
      Finset.mem_range.mpr (Nat.mod_lt r hb_pos)⟩
  have hinj_all : Set.InjOn fmap ↑(Finset.range (a * b)) := by
    intro r1 hr1 r2 hr2 heq
    have h1lt := Finset.mem_range.mp (Finset.mem_coe.mp hr1)
    have h2lt := Finset.mem_range.mp (Finset.mem_coe.mp hr2)
    have hma : r1 ≡ r2 [MOD a] := congrArg Prod.fst heq
    have hmb : r1 ≡ r2 [MOD b] := congrArg Prod.snd heq
    have hmab : r1 ≡ r2 [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨hma, hmb⟩
    change r1 % (a * b) = r2 % (a * b) at hmab
    rwa [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hmab
  have himg_all : (Finset.range (a * b)).image fmap = Finset.range a ×ˢ Finset.range b := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps_all) ?_
    rw [Finset.card_image_of_injOn hinj_all, Finset.card_product,
      Finset.card_range, Finset.card_range, Finset.card_range]
  let Sa := (Finset.range a).filter (fun r : ℕ => a ∣ r * (r + h))
  let Sb := (Finset.range b).filter (fun r : ℕ => b ∣ r * (r + h))
  let Sab := (Finset.range (a * b)).filter (fun r : ℕ => a * b ∣ r * (r + h))
  have himg_sol : Sab.image fmap = Sa ×ˢ Sb := by
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Sab, Sa, Sb]
    constructor
    · rintro ⟨r, ⟨hr, hd⟩, hreq⟩
      have hu_eq : r % a = u := congrArg Prod.fst hreq
      have hv_eq : r % b = v := congrArg Prod.snd hreq
      have hda : a ∣ r * (r + h) := (dvd_mul_right a b).trans hd
      have hdb : b ∣ r * (r + h) := (dvd_mul_left b a).trans hd
      rw [← hu_eq, ← hv_eq]
      exact ⟨⟨Finset.mem_range.mpr (Nat.mod_lt r ha_pos), (dvd_poly_iff_mod h a r).mp hda⟩,
             ⟨Finset.mem_range.mpr (Nat.mod_lt r hb_pos), (dvd_poly_iff_mod h b r).mp hdb⟩⟩
    · rintro ⟨⟨hu, hda⟩, ⟨hv, hdb⟩⟩
      have hmem : (u, v) ∈ (Finset.range (a * b)).image fmap := by
        rw [himg_all]; exact Finset.mem_product.mpr ⟨hu, hv⟩
      obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp hmem
      have hra : r % a = u := congrArg Prod.fst hreq
      have hrb : r % b = v := congrArg Prod.snd hreq
      have hd1 : a ∣ r * (r + h) := (dvd_poly_iff_mod h a r).mpr (hra ▸ hda)
      have hd2 : b ∣ r * (r + h) := (dvd_poly_iff_mod h b r).mpr (hrb ▸ hdb)
      exact ⟨r, ⟨hr, hab.mul_dvd_of_dvd_of_dvd hd1 hd2⟩, hreq⟩
  have hinj_sol : Set.InjOn fmap ↑Sab := hinj_all.mono (Finset.filter_subset _ _)
  unfold cardModSol
  calc Sab.card = (Sab.image fmap).card := (Finset.card_image_of_injOn hinj_sol).symm
    _ = (Sa ×ˢ Sb).card := by rw [himg_sol]
    _ = Sa.card * Sb.card := Finset.card_product _ _
private lemma cardModSol_sqfree (h : ℕ) {d : ℕ} (hd : Squarefree d) :
    (cardModSol h d : ℝ) = ∏ p ∈ d.primeFactors, (if p ∣ h then (1 : ℝ) else 2) := by
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (cardModSol h (∏ p ∈ S, p) : ℝ) = ∏ p ∈ S, (if p ∣ h then (1 : ℝ) else 2) := by
    intro S hS
    induction S using Finset.induction_on with
    | empty =>
      simp [cardModSol]
    | @insert p S hpS ih =>
      have hp := hS p (Finset.mem_insert_self p S)
      have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
        refine Nat.coprime_of_dvd fun q hq hqp hqprod => ?_
        have hqeq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
        obtain ⟨r, hrS, hqr⟩ := prime_dvd_finset_prod hq hqprod
        have hreq : q = r := (Nat.prime_dvd_prime_iff_eq hq (hS' r hrS)).mp hqr
        exact hpS (hqeq ▸ hreq ▸ hrS)
      rw [Finset.prod_insert hpS, Finset.prod_insert hpS, cardModSol_mul_coprime h hcop,
        Nat.cast_mul, cardModSol_prime h hp, ih hS']
      congr 1; split_ifs <;> norm_num
  have h1 := hgen d.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp
  rwa [Nat.prod_primeFactors_of_squarefree hd] at h1
private lemma card_Icc_block_modSol (h d k : ℕ) (hd : 0 < d) :
    ((Finset.Icc (k + 1) (k + d)).filter (fun n : ℕ => d ∣ n * (n + h))).card = cardModSol h d := by
  let B := Finset.Icc (k + 1) (k + d)
  let fmap : ℕ → ℕ := fun n => n % d
  have hmaps : ∀ n ∈ B, fmap n ∈ Finset.range d := fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hd)
  have hinj : Set.InjOn fmap ↑B := by
    intro n1 hn1 n2 hn2 heq
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hn1)
    obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hn2)
    dsimp only [fmap] at heq
    have hq1 := Nat.div_add_mod n1 d
    have hq2 := Nat.div_add_mod n2 d
    have hqeq : n1 / d = n2 / d := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : d * (n1 / d + 1) ≤ d * (n2 / d) := Nat.mul_le_mul_left d hlt
        nlinarith only [hq1, hq2, heq, h1a, h1b, h2a, h2b, this]
      · have : d * (n2 / d + 1) ≤ d * (n1 / d) := Nat.mul_le_mul_left d hgt
        nlinarith only [hq1, hq2, heq, h1a, h1b, h2a, h2b, this]
    nlinarith only [hq1, hq2, hqeq, heq]
  have himg_all : B.image fmap = Finset.range d := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps) ?_
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, Nat.card_Icc]; omega
  have himg_sol : (B.filter (fun n : ℕ => d ∣ n * (n + h))).image fmap =
      (Finset.range d).filter (fun r : ℕ => d ∣ r * (r + h)) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨n, ⟨hn, hdvd⟩, rfl⟩
      exact ⟨Finset.mem_range.mpr (Nat.mod_lt n hd), (dvd_poly_iff_mod h d n).mp hdvd⟩
    · rintro ⟨hr, hdvd⟩
      have hmem : r ∈ B.image fmap := by rw [himg_all]; exact hr
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hmem
      exact ⟨n, ⟨hn, (dvd_poly_iff_mod h d n).mpr hdvd⟩, rfl⟩
  unfold cardModSol
  rw [← himg_sol, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
private lemma card_Icc_mul_modSol (h d q : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 (q * d)).filter (fun n : ℕ => d ∣ n * (n + h))).card = q * cardModSol h d := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hsplit : Finset.Icc 1 ((q + 1) * d) =
        Finset.Icc 1 (q * d) ∪ Finset.Icc (q * d + 1) (q * d + d) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      rw [Nat.add_mul, one_mul]; omega
    have hdisj : Disjoint (Finset.Icc 1 (q * d)) (Finset.Icc (q * d + 1) (q * d + d)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ih, card_Icc_block_modSol h d (q * d) hd, Nat.add_mul, one_mul]
lemma abs_primePairSieve_rem_le (x h z : ℕ) {d : ℕ} (hd : d ∣ primePairProdPrimes z) :
    |(primePairSieve x h z).rem d| ≤ (d : ℝ) := by
  have hd_sq : Squarefree d := (primePairSieve x h z).squarefree_of_dvd_prodPrimes hd
  have hd0 : d ≠ 0 := hd_sq.ne_zero
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hinj : Set.InjOn (fun n : ℕ => n * (n + h)) ↑(Finset.Icc 1 x) := by
    intro n1 _ n2 _ heq
    dsimp only at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : n1 * (n1 + h) < n2 * (n2 + h) := by nlinarith only [hlt]
      omega
    · have : n2 * (n2 + h) < n1 * (n1 + h) := by nlinarith only [hgt]
      omega
  have hmult : (primePairSieve x h z).multSum d =
      (((Finset.Icc 1 x).filter (fun n : ℕ => d ∣ n * (n + h))).card : ℝ) := by
    simp only [BoundingSieve.multSum, primePairSieve]
    rw [Finset.sum_image (f := fun m : ℕ => if d ∣ m then (1 : ℝ) else 0) hinj,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  set q : ℕ := x / d
  have hqd_le : q * d ≤ x := by
    have := Nat.div_mul_le_self x d; exact this
  have hx_lt : x < (q + 1) * d := by
    have hdm := Nat.div_add_mod x d
    have hml := Nat.mod_lt x hd_pos
    rw [Nat.add_mul, one_mul]; dsimp [q]; nlinarith only [hdm, hml]
  have hcard_ge : q * cardModSol h d ≤ ((Finset.Icc 1 x).filter (fun n : ℕ => d ∣ n * (n + h))).card := by
    rw [← card_Icc_mul_modSol h d q hd_pos]
    exact Finset.card_le_card (Finset.filter_subset_filter _ fun n hn =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hqd_le⟩)
  have hcard_le : ((Finset.Icc 1 x).filter (fun n : ℕ => d ∣ n * (n + h))).card ≤ (q + 1) * cardModSol h d := by
    rw [← card_Icc_mul_modSol h d (q + 1) hd_pos]
    exact Finset.card_le_card (Finset.filter_subset_filter _ fun n hn =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hx_lt.le⟩)
  have hnu_eq : (primePairSieve x h z).nu d = (cardModSol h d : ℝ) / (d : ℝ) := by
    change (if d = 0 then 0 else (∏ p ∈ d.primeFactors, (if p ∣ h then (1 : ℝ) else 2)) / (d : ℝ)) = _
    rw [if_neg hd0, cardModSol_sqfree h hd_sq]
  have hmain_ge : (q : ℝ) * (cardModSol h d : ℝ) ≤ (primePairSieve x h z).nu d * (x : ℝ) := by
    rw [hnu_eq, div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hd_pos : (0 : ℝ) < d)]
    have h1 : (q : ℝ) * (d : ℝ) ≤ (x : ℝ) := by exact_mod_cast hqd_le
    nlinarith only [h1, Nat.cast_nonneg (α := ℝ) (cardModSol h d)]
  have hmain_le : (primePairSieve x h z).nu d * (x : ℝ) ≤ ((q : ℝ) + 1) * (cardModSol h d : ℝ) := by
    rw [hnu_eq, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hd_pos : (0 : ℝ) < d)]
    have h1 : (x : ℝ) ≤ ((q : ℝ) + 1) * (d : ℝ) := by
      have : x ≤ (q + 1) * d := hx_lt.le
      exact_mod_cast this
    nlinarith only [h1, Nat.cast_nonneg (α := ℝ) (cardModSol h d)]
  have hcard_ge_r : (q : ℝ) * (cardModSol h d : ℝ) ≤ (primePairSieve x h z).multSum d := by
    rw [hmult]; exact_mod_cast hcard_ge
  have hcard_le_r : (primePairSieve x h z).multSum d ≤ ((q : ℝ) + 1) * (cardModSol h d : ℝ) := by
    rw [hmult]; exact_mod_cast hcard_le
  have hω_le_d : (cardModSol h d : ℝ) ≤ (d : ℝ) := by
    have : cardModSol h d ≤ d := by
      unfold cardModSol
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    exact_mod_cast this
  have htot : (primePairSieve x h z).totalMass = (x : ℝ) := rfl
  rw [BoundingSieve.rem, htot, abs_le]
  constructor <;> linarith only [hcard_ge_r, hcard_le_r, hmain_ge, hmain_le, hω_le_d]
lemma selbergTerms_primePairSieve (x h z : ℕ) {l : ℕ} (hl : l ∣ primePairProdPrimes z) :
    (primePairSieve x h z).selbergTerms l =
      ∏ p ∈ l.primeFactors, (if p ∣ h then (1 : ℝ) / ((p : ℝ) - 1) else (2 : ℝ) / ((p : ℝ) - 2)) := by
  have hl_sq := (primePairSieve x h z).squarefree_of_dvd_prodPrimes hl
  have hl0 : l ≠ 0 := hl_sq.ne_zero
  rw [BoundingSieve.selbergTerms_apply]
  have hnu : (primePairSieve x h z).nu l = ∏ p ∈ l.primeFactors, (primePairSieve x h z).nu p :=
    ((primePairSieve x h z).prod_primeFactors_nu hl).symm
  rw [hnu, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ primePairProdPrimes z := (Nat.dvd_of_mem_primeFactors hp).trans hl
  have ⟨hodd, _⟩ := prime_dvd_primePairProdPrimes hpr hpdvd
  have hp3 : 3 ≤ p := by have := hpr.two_le; rcases hodd with ⟨k, hk⟩; omega
  have hpr3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  change primePairNu h p * (1 - primePairNu h p)⁻¹ = _
  rw [primePairNu_apply_prime h hpr]
  split_ifs
  · have hp0 : (p : ℝ) ≠ 0 := by linarith only [hpr3]
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith only [hpr3]
    field_simp [hp0, hp1]
  · have hp0 : (p : ℝ) ≠ 0 := by linarith only [hpr3]
    have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith only [hpr3]
    field_simp [hp0, hp2]
lemma selbergDenom_primePairSieve_ge {x h m : ℕ} (hh_even : Even h) (hh_pos : 0 < h) (_hm : 1 ≤ m) :
    (1 / 2 : ℝ) * ((h.totient : ℝ) / (h : ℝ)) * (Real.log ((m : ℝ) + 1)) ^ 2 ≤
      selbergDenom (primePairSieve x h (m ^ 2)) (m ^ 2) := by
  let A := (Finset.Icc 1 m).filter (fun a : ℕ => Nat.Coprime a h)
  let B := (Finset.Icc 1 m).filter (fun b : ℕ => Odd b)
  let D := (primePairProdPrimes (m ^ 2)).divisors.filter (· ≤ m ^ 2)
  have hA : ((h.totient : ℝ) / (h : ℝ)) * Real.log ((m : ℝ) + 1) ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) :=
    sum_inv_coprime_ge hh_pos m
  have hB_eq : B = (Finset.Icc 1 m).filter (fun b : ℕ => Nat.Coprime b 2) := by
    ext b
    simp only [Finset.mem_filter, B]
    refine and_congr_right fun _ => ?_
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    constructor
    · rintro ⟨k, hk⟩ ⟨r, hr⟩; omega
    · intro hndvd
      rcases Nat.even_or_odd b with ⟨k, hk⟩ | hodd
      · exact absurd ⟨k, by omega⟩ hndvd
      · exact hodd
  have hB : (1 / 2 : ℝ) * Real.log ((m : ℝ) + 1) ≤ ∑ b ∈ B, (1 : ℝ) / (b : ℝ) := by
    rw [hB_eq]
    have h := sum_inv_coprime_ge (H := 2) (by omega) m
    simpa [Nat.totient_prime Nat.prime_two] using h
  have hlog_nn : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hprod_ge : (1 / 2 : ℝ) * ((h.totient : ℝ) / (h : ℝ)) * (Real.log ((m : ℝ) + 1)) ^ 2 ≤
      ∑ x ∈ A ×ˢ B, (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) := by
    have hmul := mul_le_mul hA hB (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    have hsum_eq : (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) =
        ∑ x ∈ A ×ˢ B, (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only; rw [one_div_mul_one_div]
    rw [← hsum_eq]
    calc (1 / 2 : ℝ) * ((h.totient : ℝ) / (h : ℝ)) * (Real.log ((m : ℝ) + 1)) ^ 2
        = ((h.totient : ℝ) / (h : ℝ) * Real.log ((m : ℝ) + 1)) * (1 / 2 * Real.log ((m : ℝ) + 1)) := by ring
      _ ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ b ∈ B, (1 : ℝ) / (b : ℝ)) := hmul
  let rad : ℕ × ℕ → ℕ := fun ab => ∏ p ∈ (ab.1 * ab.2).primeFactors, p
  have hmaps : ∀ ab ∈ A ×ˢ B, rad ab ∈ D := by
    intro ab hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨haI, ha_cop⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbI, hb_odd⟩ := Finset.mem_filter.mp hb
    obtain ⟨ha1, ham⟩ := Finset.mem_Icc.mp haI
    obtain ⟨hb1, hbm⟩ := Finset.mem_Icc.mp hbI
    have ha_odd : Odd ab.1 := by
      rcases Nat.even_or_odd ab.1 with ⟨k, hk⟩ | hodd
      · exfalso
        rcases hh_even with ⟨r, hr⟩
        have h2a : 2 ∣ ab.1 := ⟨k, by omega⟩
        have h2h : 2 ∣ h := ⟨r, by omega⟩
        exact Nat.prime_two.not_dvd_one (ha_cop.gcd_eq_one ▸ Nat.dvd_gcd h2a h2h)
      · exact hodd
    have hab_odd : Odd (ab.1 * ab.2) := ha_odd.mul hb_odd
    have hab_le : ab.1 * ab.2 ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul ham hbm
    have hrad_dvd_ab : rad ab ∣ ab.1 * ab.2 :=
      Finset.prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors hp)
    have hrad_le : rad ab ≤ m ^ 2 := (Nat.le_of_dvd (by positivity) hrad_dvd_ab).trans hab_le
    have hsub : (ab.1 * ab.2).primeFactors ⊆ (Finset.Icc 1 (m ^ 2)).filter (fun p : ℕ => p.Prime ∧ Odd p) := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ m ^ 2 := (Nat.le_of_dvd (by positivity) hpd).trans hab_le
      have hp_odd : Odd p := by
        rcases Nat.even_or_odd p with ⟨k, hk⟩ | hodd
        · exfalso
          have h2ab : 2 ∣ ab.1 * ab.2 := dvd_trans ⟨k, by omega⟩ hpd
          rcases hab_odd with ⟨r, hr⟩; rcases h2ab with ⟨s, hs⟩; omega
        · exact hodd
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hp_le⟩, hpr, hp_odd⟩
    have hrad_dvd_P : rad ab ∣ primePairProdPrimes (m ^ 2) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hrad_dvd_P, (primePairSieve x h (m ^ 2)).prodPrimes_ne_zero⟩, hrad_le⟩
  refine hprod_ge.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold selbergDenom
  refine Finset.sum_le_sum fun l hl => ?_
  have hlP : l ∣ primePairProdPrimes (m ^ 2) := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hl).1
  have hl_sq : Squarefree l := (primePairSieve x h (m ^ 2)).squarefree_of_dvd_prodPrimes hlP
  have hfilt_eq : (A ×ˢ B).filter (fun ab : ℕ × ℕ => rad ab = l) =
      (A ×ˢ B).filter (fun ab : ℕ × ℕ => (ab.1 * ab.2).primeFactors = l.primeFactors) := by
    ext ab
    simp only [Finset.mem_filter]
    refine and_congr_right fun hab => ?_
    constructor
    · intro hrad_eq
      rw [← hrad_eq]
      dsimp only [rad]
      ext p
      have hprod0 : ∏ q ∈ (ab.1 * ab.2).primeFactors, q ≠ 0 :=
        (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos).ne'
      constructor
      · intro hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        exact Nat.mem_primeFactors.mpr ⟨hpr, Finset.dvd_prod_of_mem _ hp, hprod0⟩
      · intro hp
        obtain ⟨hpr, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hpr hpd
        have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors hq)).mp hpq
        exact heq ▸ hq
    · intro hpf_eq
      dsimp only [rad]
      rw [hpf_eq]
      exact Nat.prod_primeFactors_of_squarefree hl_sq
  rw [hfilt_eq, selbergTerms_primePairSieve x h (m ^ 2) hlP]
  refine sum_inv_rad_eq_le m l.primeFactors fun p hp => ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have ⟨hodd, _⟩ := prime_dvd_primePairProdPrimes hpr ((Nat.dvd_of_mem_primeFactors hp).trans hlP)
  exact ⟨hpr, by have := hpr.two_le; rcases hodd with ⟨k, hk⟩; omega⟩
theorem prime_pair_count_le {x h : ℕ} (hx : 2 ≤ x) (hh_even : Even h) (hh_pos : 0 < h) :
    (((Finset.range x).filter (fun p : ℕ => p.Prime ∧ (p + h).Prime)).card : ℝ) ≤
      600 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((h : ℝ) / (h.totient : ℝ)) := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hh_ratio_ge1 : (1 : ℝ) ≤ (h : ℝ) / (h.totient : ℝ) := by
    have hφpos : (0 : ℝ) < h.totient := by exact_mod_cast Nat.totient_pos.mpr hh_pos
    rw [one_le_div hφpos]; exact_mod_cast Nat.totient_le h
  by_cases hx_small : x < 1024
  · have hcard_le : (((Finset.range x).filter (fun p : ℕ => p.Prime ∧ (p + h).Prime)).card : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    have hlog_le : Real.log (x : ℝ) ≤ 10 := by
      have h1024 : (x : ℝ) ≤ Real.exp 10 := by
        have hx_le : (x : ℝ) ≤ 1024 := by exact_mod_cast hx_small.le
        have he10 : (1024 : ℝ) ≤ Real.exp 10 := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          calc (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
            _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) he2 10
            _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        linarith only [hx_le, he10]
      calc Real.log (x : ℝ) ≤ Real.log (Real.exp 10) := Real.log_le_log hxpos h1024
        _ = 10 := Real.log_exp 10
    have hlog2_le : (Real.log (x : ℝ)) ^ 2 ≤ 100 := by
      calc (Real.log (x : ℝ)) ^ 2 ≤ (10 : ℝ) ^ 2 := pow_le_pow_left₀ hlogx_pos.le hlog_le 2
        _ = 100 := by norm_num
    have h1 : (x : ℝ) ≤ 100 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hlogx_pos)]
      nlinarith only [hlog2_le, hxpos]
    calc (((Finset.range x).filter (fun p : ℕ => p.Prime ∧ (p + h).Prime)).card : ℝ)
        ≤ (x : ℝ) := hcard_le
      _ ≤ 100 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := h1
      _ ≤ 600 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * 1 := by
          have : 0 ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by positivity
          linarith only [this]
      _ ≤ 600 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((h : ℝ) / (h.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left hh_ratio_ge1 (by positivity)
  · have hx1024 : 1024 ≤ x := by omega
    set m : ℕ := ⌊(x : ℝ) ^ (1 / 10 : ℝ)⌋₊
    have hx10_ge2 : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 10 : ℝ) := by
      have hx_ge : (2 : ℝ) ^ 10 ≤ (x : ℝ) := by norm_num; exact_mod_cast hx1024
      calc (2 : ℝ) = ((2 : ℝ) ^ (10 : ℝ)) ^ (1 / 10 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (x : ℝ) ^ (1 / 10 : ℝ) := by
            rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact Real.rpow_le_rpow (by positivity) hx_ge (by norm_num)
    have hm2 : 2 ≤ m := Nat.le_floor hx10_ge2
    have hm1 : 1 ≤ m := by omega
    set z : ℕ := m ^ 2
    have hz1 : 1 ≤ z := by dsimp [z]; nlinarith only [hm1]
    set s : BoundingSieve := primePairSieve x h z
    have hcount_le : (((Finset.range x).filter (fun p : ℕ => p.Prime ∧ (p + h).Prime)).card : ℝ) ≤
        (z : ℝ) + s.siftedSum := by
      let P_all := (Finset.range x).filter (fun p : ℕ => p.Prime ∧ (p + h).Prime)
      let P_small := P_all.filter (· ≤ z)
      let P_big := P_all.filter (fun p : ℕ => ¬ p ≤ z)
      have hcard_split : P_all.card = P_small.card + P_big.card :=
        (Finset.card_filter_add_card_filter_not (s := P_all) (· ≤ z)).symm
      have hsmall_le : P_small.card ≤ z := by
        have hsub : P_small ⊆ Finset.Icc 1 z := fun p hp => by
          obtain ⟨hpA, hpz⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hpA).2.1.pos, hpz⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      have hbig_le : (P_big.card : ℝ) ≤ s.siftedSum := by
        have hinj : Set.InjOn (fun n : ℕ => n * (n + h)) ↑P_big := by
          intro n1 _ n2 _ heq; dsimp only at heq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : n1 * (n1 + h) < n2 * (n2 + h) := by nlinarith only [hlt]
            omega
          · have : n2 * (n2 + h) < n1 * (n1 + h) := by nlinarith only [hgt]
            omega
        have hmaps : ∀ p ∈ P_big, p * (p + h) ∈ s.support.filter (fun m : ℕ => Nat.Coprime s.prodPrimes m) := by
          intro p hp
          obtain ⟨hpA, hp_gt⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpx, hpr, hph_pr⟩ := Finset.mem_filter.mp hpA
          have hmem_sup : p * (p + h) ∈ s.support :=
            Finset.mem_image.mpr ⟨p, Finset.mem_Icc.mpr ⟨hpr.pos, (Finset.mem_range.mp hpx).le⟩, rfl⟩
          have hcop : Nat.Coprime s.prodPrimes (p * (p + h)) := by
            refine Nat.coprime_of_dvd fun q hq hqP hqmul => ?_
            have ⟨_, hqz⟩ := prime_dvd_primePairProdPrimes hq hqP
            rcases hq.dvd_mul.mp hqmul with hqp | hqph
            · have : q = p := (Nat.prime_dvd_prime_iff_eq hq hpr).mp hqp
              omega
            · have : q = p + h := (Nat.prime_dvd_prime_iff_eq hq hph_pr).mp hqph
              omega
          exact Finset.mem_filter.mpr ⟨hmem_sup, hcop⟩
        have hcard_le_sift : P_big.card ≤ (s.support.filter (fun m : ℕ => Nat.Coprime s.prodPrimes m)).card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
        have hsift_eq : s.siftedSum =
            ((s.support.filter (fun m : ℕ => Nat.Coprime s.prodPrimes m)).card : ℝ) := by
          unfold BoundingSieve.siftedSum
          rw [← Finset.sum_filter]
          simp only [s, primePairSieve, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hsift_eq]; exact_mod_cast hcard_le_sift
      have hcast_split : (P_all.card : ℝ) = (P_small.card : ℝ) + (P_big.card : ℝ) := by
        exact_mod_cast hcard_split
      have hsmall_r : (P_small.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hsmall_le
      linarith only [hcast_split, hsmall_r, hbig_le]
    have hsel := siftedSum_le_selberg s hz1
    have hlogm_ge : Real.log (x : ℝ) / 10 ≤ Real.log ((m : ℝ) + 1) := by
      have hlt : (x : ℝ) ^ (1 / 10 : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hl := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hlt.le
      rw [Real.log_rpow hxpos] at hl
      linarith only [hl]
    have hdenom_ge : (1 / 200 : ℝ) * ((h.totient : ℝ) / (h : ℝ)) * (Real.log (x : ℝ)) ^ 2 ≤
        selbergDenom s z := by
      have hsq : (Real.log (x : ℝ)) ^ 2 / 100 ≤ (Real.log ((m : ℝ) + 1)) ^ 2 := by
        calc (Real.log (x : ℝ)) ^ 2 / 100 = (Real.log (x : ℝ) / 10) ^ 2 := by ring
          _ ≤ (Real.log ((m : ℝ) + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) hlogm_ge 2
      have h1 := selbergDenom_primePairSieve_ge (x := x) hh_even hh_pos hm1
      have hφpos : 0 ≤ (h.totient : ℝ) / (h : ℝ) := by positivity
      calc (1 / 200 : ℝ) * ((h.totient : ℝ) / (h : ℝ)) * (Real.log (x : ℝ)) ^ 2
          = (1 / 2 : ℝ) * ((h.totient : ℝ) / (h : ℝ)) * ((Real.log (x : ℝ)) ^ 2 / 100) := by ring
        _ ≤ (1 / 2 : ℝ) * ((h.totient : ℝ) / (h : ℝ)) * (Real.log ((m : ℝ) + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ selbergDenom s z := h1
    have hmain_le : s.totalMass / selbergDenom s z ≤
        200 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((h : ℝ) / (h.totient : ℝ)) := by
      have hφpos : (0 : ℝ) < h.totient := by exact_mod_cast Nat.totient_pos.mpr hh_pos
      have hhpos_r : (0 : ℝ) < h := by exact_mod_cast hh_pos
      have hden_pos : 0 < (1 / 200 : ℝ) * ((h.totient : ℝ) / (h : ℝ)) * (Real.log (x : ℝ)) ^ 2 := by positivity
      calc s.totalMass / selbergDenom s z
          = (x : ℝ) / selbergDenom s z := rfl
        _ ≤ (x : ℝ) / ((1 / 200 : ℝ) * ((h.totient : ℝ) / (h : ℝ)) * (Real.log (x : ℝ)) ^ 2) :=
            div_le_div_of_nonneg_left hxpos.le hden_pos hdenom_ge
        _ = 200 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((h : ℝ) / (h.totient : ℝ)) := by
            field_simp [hφpos.ne', hhpos_r.ne', hlogx_pos.ne']
    have herr_le : ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
        ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z), |s.rem (Nat.lcm d1 d2)| ≤ (z : ℝ) ^ 4 := by
      set D := s.prodPrimes.divisors.filter (· ≤ z)
      have hcardD : (D.card : ℝ) ≤ (z : ℝ) := by
        have hsub : D ⊆ Finset.Icc 1 z := fun d hd => by
          obtain ⟨hdP, hdz⟩ := Finset.mem_filter.mp hd
          have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero (Nat.dvd_of_mem_divisors hdP)
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd0, hdz⟩
        exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      have hterm : ∀ d1 ∈ D, ∀ d2 ∈ D, |s.rem (Nat.lcm d1 d2)| ≤ (z : ℝ) ^ 2 := by
        intro d1 hd1 d2 hd2
        have hd1P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd1).1
        have hd2P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd2).1
        have hd1z : d1 ≤ z := (Finset.mem_filter.mp hd1).2
        have hd2z : d2 ≤ z := (Finset.mem_filter.mp hd2).2
        have hlcmP : Nat.lcm d1 d2 ∣ primePairProdPrimes z := Nat.lcm_dvd hd1P hd2P
        have h1 := abs_primePairSieve_rem_le x h z hlcmP
        have hlcm_le : Nat.lcm d1 d2 ≤ z ^ 2 := by
          have hle1 : Nat.lcm d1 d2 ≤ d1 * d2 := by
            have h0 : 0 < d1 * d2 := Nat.mul_pos
              (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd1P))
              (Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd2P))
            exact Nat.le_of_dvd h0 (Nat.lcm_dvd (dvd_mul_right d1 d2) (dvd_mul_left d2 d1))
          rw [sq]; exact hle1.trans (Nat.mul_le_mul hd1z hd2z)
        exact h1.trans (by exact_mod_cast hlcm_le)
      calc ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (Nat.lcm d1 d2)|
          ≤ ∑ _d1 ∈ D, ∑ _d2 ∈ D, (z : ℝ) ^ 2 :=
            Finset.sum_le_sum fun d1 hd1 => Finset.sum_le_sum fun d2 hd2 => hterm d1 hd1 d2 hd2
        _ = (D.card : ℝ) * ((D.card : ℝ) * (z : ℝ) ^ 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (z : ℝ) * ((z : ℝ) * (z : ℝ) ^ 2) :=
            mul_le_mul hcardD (mul_le_mul_of_nonneg_right hcardD (by positivity)) (by positivity) (by positivity)
        _ = (z : ℝ) ^ 4 := by ring
    have hz4_le : (z : ℝ) ^ 4 ≤ 100 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
      have hm_le : (m : ℝ) ≤ (x : ℝ) ^ (1 / 10 : ℝ) := Nat.floor_le (by positivity)
      have hz4_x45 : (z : ℝ) ^ 4 ≤ (x : ℝ) ^ (4 / 5 : ℝ) := by
        calc (z : ℝ) ^ 4 = (m : ℝ) ^ 8 := by dsimp [z]; push_cast; ring
          _ ≤ ((x : ℝ) ^ (1 / 10 : ℝ)) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 8
          _ = (x : ℝ) ^ (4 / 5 : ℝ) := by
              rw [← Real.rpow_natCast ((x : ℝ) ^ (1 / 10 : ℝ)) 8, ← Real.rpow_mul hxpos.le]; norm_num
      have hlog_x10 : Real.log (x : ℝ) ≤ 10 * (x : ℝ) ^ (1 / 10 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (1 / 10 : ℝ))
        rw [Real.log_rpow hxpos] at h
        linarith only [h]
      have hlog2_x15 : (Real.log (x : ℝ)) ^ 2 ≤ 100 * (x : ℝ) ^ (1 / 5 : ℝ) := by
        calc (Real.log (x : ℝ)) ^ 2 ≤ (10 * (x : ℝ) ^ (1 / 10 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hlogx_pos.le hlog_x10 2
          _ = 100 * ((x : ℝ) ^ (1 / 10 : ℝ)) ^ 2 := by rw [mul_pow]; norm_num
          _ = 100 * (x : ℝ) ^ (1 / 5 : ℝ) := by
              rw [← Real.rpow_natCast ((x : ℝ) ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hxpos.le]; norm_num
      have hx45_le : (x : ℝ) ^ (4 / 5 : ℝ) ≤ 100 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
        rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hlogx_pos)]
        calc (x : ℝ) ^ (4 / 5 : ℝ) * (Real.log (x : ℝ)) ^ 2
            ≤ (x : ℝ) ^ (4 / 5 : ℝ) * (100 * (x : ℝ) ^ (1 / 5 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog2_x15 (by positivity)
          _ = 100 * ((x : ℝ) ^ (4 / 5 : ℝ) * (x : ℝ) ^ (1 / 5 : ℝ)) := by ring
          _ = 100 * (x : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      exact hz4_x45.trans hx45_le
    have hz_le_z4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by
      have hz1_r : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
      calc (z : ℝ) = (z : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (z : ℝ) ^ 4 := pow_le_pow_right₀ hz1_r (by norm_num)
    have hbase_nn : 0 ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by positivity
    have h400 : 200 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((h : ℝ) / (h.totient : ℝ)) +
        100 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) + 100 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) ≤
        600 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((h : ℝ) / (h.totient : ℝ)) := by
      have h200 : 200 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) ≤
          200 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((h : ℝ) / (h.totient : ℝ)) := by
        simpa using mul_le_mul_of_nonneg_left hh_ratio_ge1 (by positivity : 0 ≤ 200 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2))
      nlinarith only [h200, hbase_nn, hh_ratio_ge1]
    linarith only [hcount_le, hsel, hmain_le, herr_le, hz4_le, hz_le_z4, h400]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Nat
namespace Gallagher
private lemma rkk_one_zero (L : ℕ) : rkk 1 L 0 = L := by
  unfold rkk
  let diag : Fin L → (Fin 1 → Fin L) × (Fin 1 → Fin L) := fun i => (fun _ => i, fun _ => i)
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin L)),
      diag i ∈ Finset.univ.filter (fun p : (Fin 1 → Fin L) × (Fin 1 → Fin L) =>
        (tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) = 0) := by
    intro i _; simp [diag]
  have hsurj : ∀ p ∈ Finset.univ.filter (fun p : (Fin 1 → Fin L) × (Fin 1 → Fin L) =>
      (tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) = 0), ∃ i ∈ (Finset.univ : Finset (Fin L)), diag i = p := by
    intro p hp
    have hsub : (tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) = 0 := (Finset.mem_filter.mp hp).2
    have heq_ts : tupleSum p.1 = tupleSum p.2 := by omega
    unfold tupleSum at heq_ts
    simp only [Fin.sum_univ_one] at heq_ts
    have hpow : (p.1 0 : ℕ) + 1 = (p.2 0 : ℕ) + 1 := Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq_ts
    have h0 : p.1 0 = p.2 0 := Fin.ext (by omega)
    refine ⟨p.1 0, Finset.mem_univ _, Prod.ext ?_ ?_⟩
    · funext j; rw [Fin.eq_zero j]
    · funext j; rw [Fin.eq_zero j, h0]
  have hinj : Set.InjOn diag ↑(Finset.univ : Finset (Fin L)) := by
    intro i _ j _ h; exact congrArg (fun z => z.1 0) h
  have himg : (Finset.univ : Finset (Fin L)).image diag =
      Finset.univ.filter (fun p : (Fin 1 → Fin L) × (Fin 1 → Fin L) =>
        (tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) = 0) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact hmaps i (Finset.mem_univ i)
    · intro hp; obtain ⟨i, _, hi⟩ := hsurj p hp; exact ⟨i, hi⟩
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_univ, Fintype.card_fin]
private lemma rkk_neg (k L : ℕ) (n : ℤ) : rkk k L (-n) = rkk k L n := by
  unfold rkk
  let sw : (Fin k → Fin L) × (Fin k → Fin L) → (Fin k → Fin L) × (Fin k → Fin L) := fun p => (p.2, p.1)
  have himg : (Finset.univ.filter (fun p : (Fin k → Fin L) × (Fin k → Fin L) =>
        (tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) = n)).image sw =
      Finset.univ.filter (fun p : (Fin k → Fin L) × (Fin k → Fin L) =>
        (tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) = -n) := by
    ext ⟨u, v⟩
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, sw]
    constructor
    · rintro ⟨⟨a, b⟩, hab, hpair⟩
      dsimp only at hab
      have h1 : b = u := congrArg Prod.fst hpair
      have h2 : a = v := congrArg Prod.snd hpair
      subst h1; subst h2; omega
    · intro huv
      exact ⟨(v, u), by dsimp only; omega, rfl⟩
  have hinj : Set.InjOn sw ↑(Finset.univ.filter (fun p : (Fin k → Fin L) × (Fin k → Fin L) =>
      (tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) = n)) := by
    intro p1 _ p2 _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  rw [← himg, Finset.card_image_of_injOn hinj]
private lemma rkk_one_eq_zero_of_gt {L : ℕ} {h : ℕ} (hh : 2 ^ L < h) : rkk 1 L (h : ℤ) = 0 := by
  unfold rkk
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _
  have h1 := tupleSum_le p.1
  have h2 := tupleSum_le p.2
  simp only [one_mul] at h1 h2
  omega
private lemma oddPrimeLogSum_Gsum_L2 {x L : ℕ} (hx : 4 ≤ x) (hL : 1 ≤ L) :
    ∫ α in Set.Icc (0 : ℝ) 1, ‖oddPrimeLogSum x α * Gsum L α‖ ^ 2 ≤
      2 * (x : ℝ) * (L : ℝ) * Real.log (x : ℝ) +
      1200 * (Real.exp 22 * (2 : ℝ) ^ 82) * (x : ℝ) * (L : ℝ) ^ 2 := by
  let Pset : Finset ℕ := (Finset.range x).filter (fun p : ℕ => p.Prime ∧ Odd p)
  set M : ℕ := x + 2 ^ L + 1
  let U := (Finset.univ : Finset (Fin 1 → Fin L))
  let coeff : ℕ → ℂ := fun m =>
    ∑ z ∈ (Pset ×ˢ U).filter (fun z => z.1 + tupleSum z.2 = m), (Real.log (z.1 : ℝ) : ℂ)
  have hmaps_M : ∀ z ∈ Pset ×ˢ U, z.1 + tupleSum z.2 ∈ Finset.range M := by
    intro z hz
    have hp := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).1
    have hu := tupleSum_le z.2; simp only [one_mul] at hu
    exact Finset.mem_range.mpr (by dsimp [M]; omega)
  have hexp : ∀ α : ℝ, oddPrimeLogSum x α * Gsum L α =
      ∑ m ∈ Finset.range M, coeff m * eC ((m : ℝ) * α) := by
    intro α
    rw [show Gsum L α = (Gsum L α) ^ 1 from (pow_one _).symm, Gsum_pow_eq]
    unfold oddPrimeLogSum
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have hterm : ∀ z : ℕ × (Fin 1 → Fin L),
        (Real.log (z.1 : ℝ) : ℂ) * eC ((z.1 : ℝ) * α) * eC ((tupleSum z.2 : ℝ) * α) =
          (Real.log (z.1 : ℝ) : ℂ) * eC (((z.1 + tupleSum z.2 : ℕ) : ℝ) * α) := by
      intro z; rw [mul_assoc, ← eC_add]; congr 2; push_cast; ring
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_M]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [coeff]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.mp hz).2]
  simp_rw [hexp]
  rw [parseval_finset_sum]
  have hcorr : ∑ m ∈ Finset.range M, ‖coeff m‖ ^ 2 =
      ∑ p1 ∈ Pset, ∑ p2 ∈ Pset, (Real.log (p1 : ℝ) * Real.log (p2 : ℝ)) *
        (rkk 1 L ((p2 : ℤ) - (p1 : ℤ)) : ℝ) := by
    have hm_sq : ∀ m : ℕ, ‖coeff m‖ ^ 2 =
        ∑ z ∈ Pset ×ˢ U, ∑ w ∈ Pset ×ˢ U,
          if z.1 + tupleSum z.2 = m ∧ w.1 + tupleSum w.2 = m then
            Real.log (z.1 : ℝ) * Real.log (w.1 : ℝ) else 0 := by
      intro m
      let Sm := (Pset ×ˢ U).filter (fun z => z.1 + tupleSum z.2 = m)
      have hreal : coeff m = ((∑ z ∈ Sm, Real.log (z.1 : ℝ) : ℝ) : ℂ) := by
        dsimp only [coeff, Sm]; rw [Complex.ofReal_sum]
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq]
      dsimp only [Sm]
      rw [Finset.sum_filter, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases hz : z.1 + tupleSum z.2 = m <;> by_cases hw : w.1 + tupleSum w.2 = m <;> simp [hz, hw]
    simp_rw [hm_sq]
    rw [Finset.sum_comm]
    have hinner : ∀ z ∈ Pset ×ˢ U,
        (∑ m ∈ Finset.range M, ∑ w ∈ Pset ×ˢ U,
          if z.1 + tupleSum z.2 = m ∧ w.1 + tupleSum w.2 = m then
            Real.log (z.1 : ℝ) * Real.log (w.1 : ℝ) else 0) =
        ∑ w ∈ Pset ×ˢ U,
          if z.1 + tupleSum z.2 = w.1 + tupleSum w.2 then
            Real.log (z.1 : ℝ) * Real.log (w.1 : ℝ) else 0 := by
      intro z hz
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hzM := hmaps_M z hz
      by_cases heq : z.1 + tupleSum z.2 = w.1 + tupleSum w.2
      · rw [if_pos heq]
        have hrew : ∀ m ∈ Finset.range M,
            (if z.1 + tupleSum z.2 = m ∧ w.1 + tupleSum w.2 = m then
              Real.log (z.1 : ℝ) * Real.log (w.1 : ℝ) else 0) =
            if m = z.1 + tupleSum z.2 then Real.log (z.1 : ℝ) * Real.log (w.1 : ℝ) else 0 := by
          intro m _; by_cases hm : m = z.1 + tupleSum z.2
          · subst hm; simp [heq]
          · have h1 : ¬ (z.1 + tupleSum z.2 = m) := Ne.symm hm
            simp [hm, h1]
        rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' (Finset.range M) (z.1 + tupleSum z.2), if_pos hzM]
      · rw [if_neg heq]
        refine Finset.sum_eq_zero fun m _ => if_neg (fun h => heq (h.1.trans h.2.symm))
    rw [Finset.sum_congr rfl hinner]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    simp_rw [Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    have hcount : (∑ u1 ∈ U, ∑ u2 ∈ U,
        if p1 + tupleSum u1 = p2 + tupleSum u2 then Real.log (p1 : ℝ) * Real.log (p2 : ℝ) else 0) =
        (Real.log (p1 : ℝ) * Real.log (p2 : ℝ)) * (rkk 1 L ((p2 : ℤ) - (p1 : ℤ)) : ℝ) := by
      rw [← Finset.sum_product']
      have hrew : ∀ uv ∈ U ×ˢ U,
          (if p1 + tupleSum uv.1 = p2 + tupleSum uv.2 then Real.log (p1 : ℝ) * Real.log (p2 : ℝ) else 0) =
          if (tupleSum uv.1 : ℤ) - (tupleSum uv.2 : ℤ) = (p2 : ℤ) - (p1 : ℤ) then
            Real.log (p1 : ℝ) * Real.log (p2 : ℝ) else 0 := by
        intro uv _
        refine if_congr ⟨fun h => by omega, fun h => by omega⟩ rfl rfl
      rw [Finset.sum_congr rfl hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    exact hcount
  rw [hcorr]
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hsplit : ∑ p1 ∈ Pset, ∑ p2 ∈ Pset, (Real.log (p1 : ℝ) * Real.log (p2 : ℝ)) *
        (rkk 1 L ((p2 : ℤ) - (p1 : ℤ)) : ℝ) =
      (∑ p ∈ Pset, (Real.log (p : ℝ)) ^ 2 * (L : ℝ)) +
      2 * (∑ p1 ∈ Pset, ∑ p2 ∈ Pset, if p1 < p2 then
        (Real.log (p1 : ℝ) * Real.log (p2 : ℝ)) * (rkk 1 L ((p2 : ℤ) - (p1 : ℤ)) : ℝ) else 0) := by
    have htri : ∀ p1 ∈ Pset, ∀ p2 ∈ Pset,
        (Real.log (p1 : ℝ) * Real.log (p2 : ℝ)) * (rkk 1 L ((p2 : ℤ) - (p1 : ℤ)) : ℝ) =
        (if p1 = p2 then (Real.log (p1 : ℝ)) ^ 2 * (L : ℝ) else 0) +
        (if p1 < p2 then (Real.log (p1 : ℝ) * Real.log (p2 : ℝ)) * (rkk 1 L ((p2 : ℤ) - (p1 : ℤ)) : ℝ) else 0) +
        (if p2 < p1 then (Real.log (p1 : ℝ) * Real.log (p2 : ℝ)) * (rkk 1 L ((p2 : ℤ) - (p1 : ℤ)) : ℝ) else 0) := by
      intro p1 _ p2 _
      rcases lt_trichotomy p1 p2 with hlt | rfl | hgt
      · rw [if_neg hlt.ne, if_pos hlt, if_neg (not_lt.mpr hlt.le)]; ring
      · rw [if_pos rfl, if_neg (lt_irrefl _), sub_self, rkk_one_zero]; ring
      · rw [if_neg hgt.ne', if_neg (not_lt.mpr hgt.le), if_pos hgt]; ring
    have hsum3 := Finset.sum_congr rfl fun p1 hp1 => Finset.sum_congr rfl fun p2 hp2 => htri p1 hp1 p2 hp2
    rw [hsum3]
    simp_rw [Finset.sum_add_distrib]
    have hdiag : (∑ p1 ∈ Pset, ∑ p2 ∈ Pset, if p1 = p2 then (Real.log (p1 : ℝ)) ^ 2 * (L : ℝ) else 0) =
        ∑ p ∈ Pset, (Real.log (p : ℝ)) ^ 2 * (L : ℝ) := by
      refine Finset.sum_congr rfl fun p1 hp1 => ?_
      have hrew : ∀ p2 ∈ Pset,
          (if p1 = p2 then (Real.log (p1 : ℝ)) ^ 2 * (L : ℝ) else 0) =
          if p2 = p1 then (Real.log (p1 : ℝ)) ^ 2 * (L : ℝ) else 0 := fun p2 _ =>
        if_congr eq_comm rfl rfl
      rw [Finset.sum_congr rfl hrew, Finset.sum_ite_eq' Pset p1, if_pos hp1]
    have hsym : (∑ p1 ∈ Pset, ∑ p2 ∈ Pset, if p2 < p1 then
          (Real.log (p1 : ℝ) * Real.log (p2 : ℝ)) * (rkk 1 L ((p2 : ℤ) - (p1 : ℤ)) : ℝ) else 0) =
        ∑ p1 ∈ Pset, ∑ p2 ∈ Pset, if p1 < p2 then
          (Real.log (p1 : ℝ) * Real.log (p2 : ℝ)) * (rkk 1 L ((p2 : ℤ) - (p1 : ℤ)) : ℝ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ => ?_
      by_cases hlt : p1 < p2
      · rw [if_pos hlt, if_pos hlt]
        have hneg : (p1 : ℤ) - (p2 : ℤ) = -((p2 : ℤ) - (p1 : ℤ)) := by ring
        rw [hneg, rkk_neg]; ring
      · rw [if_neg hlt, if_neg hlt]
    rw [hdiag, hsym]; ring
  rw [hsplit]
  have hdiag_le : ∑ p ∈ Pset, (Real.log (p : ℝ)) ^ 2 * (L : ℝ) ≤ 2 * (x : ℝ) * (L : ℝ) * Real.log (x : ℝ) := by
    have htheta_le : ∑ p ∈ Pset, Real.log (p : ℝ) ≤ Chebyshev.theta (x : ℝ) := by
      unfold Chebyshev.theta
      rw [Nat.floor_natCast]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos)
      intro p hp
      obtain ⟨hpx, hpr, _⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpr.pos, (Finset.mem_range.mp hpx).le⟩, hpr⟩
    have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
      have : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      calc Real.log (4 : ℝ) ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) this
        _ = 2 := Real.log_exp 2
    have hth2x : Chebyshev.theta (x : ℝ) ≤ 2 * (x : ℝ) := by
      have h1 := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg x)
      nlinarith only [h1, hlog4, Nat.cast_nonneg (α := ℝ) x]
    have hterm_le : ∀ p ∈ Pset, (Real.log (p : ℝ)) ^ 2 * (L : ℝ) ≤ (Real.log (x : ℝ) * (L : ℝ)) * Real.log (p : ℝ) := by
      intro p hp
      obtain ⟨hpx, hpr, _⟩ := Finset.mem_filter.mp hp
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hpr.one_lt.le
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp1
      have hlogp_le : Real.log (p : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (Finset.mem_range.mp hpx).le)
      calc (Real.log (p : ℝ)) ^ 2 * (L : ℝ) = Real.log (p : ℝ) * (Real.log (p : ℝ) * (L : ℝ)) := by ring
        _ ≤ Real.log (x : ℝ) * (Real.log (p : ℝ) * (L : ℝ)) :=
            mul_le_mul_of_nonneg_right hlogp_le (mul_nonneg hlogp_nn (Nat.cast_nonneg L))
        _ = (Real.log (x : ℝ) * (L : ℝ)) * Real.log (p : ℝ) := by ring
    calc ∑ p ∈ Pset, (Real.log (p : ℝ)) ^ 2 * (L : ℝ)
        ≤ ∑ p ∈ Pset, (Real.log (x : ℝ) * (L : ℝ)) * Real.log (p : ℝ) := Finset.sum_le_sum hterm_le
      _ = (Real.log (x : ℝ) * (L : ℝ)) * ∑ p ∈ Pset, Real.log (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (Real.log (x : ℝ) * (L : ℝ)) * (2 * (x : ℝ)) :=
          mul_le_mul_of_nonneg_left (htheta_le.trans hth2x) (by positivity)
      _ = 2 * (x : ℝ) * (L : ℝ) * Real.log (x : ℝ) := by ring
  have hoff_le : ∑ p1 ∈ Pset, ∑ p2 ∈ Pset, (if p1 < p2 then
        (Real.log (p1 : ℝ) * Real.log (p2 : ℝ)) * (rkk 1 L ((p2 : ℤ) - (p1 : ℤ)) : ℝ) else 0) ≤
      600 * (Real.exp 22 * (2 : ℝ) ^ 82) * (x : ℝ) * (L : ℝ) ^ 2 := by
    let Pairs := (Pset ×ˢ Pset).filter (fun p : ℕ × ℕ => p.1 < p.2)
    let Hset := (Finset.Ico 1 x).filter Even
    have hmaps_H : ∀ p ∈ Pairs, p.2 - p.1 ∈ Hset := by
      intro p hp
      obtain ⟨hp12, hlt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
      have hp2x := Finset.mem_range.mp (Finset.mem_filter.mp hp2).1
      have hodd1 := (Finset.mem_filter.mp hp1).2.2
      have hodd2 := (Finset.mem_filter.mp hp2).2.2
      have heven : Even (p.2 - p.1) := by
        rcases hodd1 with ⟨a, ha⟩; rcases hodd2 with ⟨b, hb⟩
        exact ⟨b - a, by omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, heven⟩
    have hrew_pairs : (∑ p1 ∈ Pset, ∑ p2 ∈ Pset, if p1 < p2 then
          (Real.log (p1 : ℝ) * Real.log (p2 : ℝ)) * (rkk 1 L ((p2 : ℤ) - (p1 : ℤ)) : ℝ) else 0) =
        ∑ h ∈ Hset, ∑ p ∈ Pairs.filter (fun p : ℕ × ℕ => p.2 - p.1 = h),
          (Real.log (p.1 : ℝ) * Real.log (p.2 : ℝ)) * (rkk 1 L ((p.2 : ℤ) - (p.1 : ℤ)) : ℝ) := by
      rw [← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to hmaps_H]
    rw [hrew_pairs]
    have hfiber_le : ∀ h ∈ Hset,
        (∑ p ∈ Pairs.filter (fun p : ℕ × ℕ => p.2 - p.1 = h),
          (Real.log (p.1 : ℝ) * Real.log (p.2 : ℝ)) * (rkk 1 L ((p.2 : ℤ) - (p.1 : ℤ)) : ℝ)) ≤
        600 * (x : ℝ) * ((rkk 1 L (h : ℤ) : ℝ) * ((h : ℝ) / (h.totient : ℝ))) := by
      intro h hh
      obtain ⟨hhI, hh_even⟩ := Finset.mem_filter.mp hh
      have hh_pos : 0 < h := (Finset.mem_Ico.mp hhI).1
      have hcard_fib : (Pairs.filter (fun p : ℕ × ℕ => p.2 - p.1 = h)).card ≤
          ((Finset.range x).filter (fun p : ℕ => p.Prime ∧ (p + h).Prime)).card := by
        have hmaps_p : ∀ p ∈ Pairs.filter (fun p : ℕ × ℕ => p.2 - p.1 = h),
            p.1 ∈ (Finset.range x).filter (fun q : ℕ => q.Prime ∧ (q + h).Prime) := by
          intro p hp
          obtain ⟨hpP, hsub⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp12, hlt⟩ := Finset.mem_filter.mp hpP
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
          obtain ⟨h1x, h1pr, _⟩ := Finset.mem_filter.mp hp1
          obtain ⟨_, h2pr, _⟩ := Finset.mem_filter.mp hp2
          have hadd : p.1 + h = p.2 := by omega
          exact Finset.mem_filter.mpr ⟨h1x, h1pr, hadd ▸ h2pr⟩
        have hinj_p : Set.InjOn Prod.fst (↑(Pairs.filter (fun p : ℕ × ℕ => p.2 - p.1 = h)) : Set (ℕ × ℕ)) := by
          intro p1 hp1 p2 hp2 heq
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).2
          have hlt1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp1)).1).2
          have hlt2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp2)).1).2
          exact Prod.ext heq (by omega)
        rw [← Finset.card_image_of_injOn hinj_p]
        exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps_p)
      have hterm_h : ∀ p ∈ Pairs.filter (fun p : ℕ × ℕ => p.2 - p.1 = h),
          (Real.log (p.1 : ℝ) * Real.log (p.2 : ℝ)) * (rkk 1 L ((p.2 : ℤ) - (p.1 : ℤ)) : ℝ) ≤
          (Real.log (x : ℝ)) ^ 2 * (rkk 1 L (h : ℤ) : ℝ) := by
        intro p hp
        obtain ⟨hpP, hsub⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp12, hlt⟩ := Finset.mem_filter.mp hpP
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp12
        obtain ⟨h1x, h1pr, _⟩ := Finset.mem_filter.mp hp1
        obtain ⟨h2x, h2pr, _⟩ := Finset.mem_filter.mp hp2
        have hdiff_z : (p.2 : ℤ) - (p.1 : ℤ) = (h : ℤ) := by omega
        rw [hdiff_z]
        have hl1 : Real.log (p.1 : ℝ) ≤ Real.log (x : ℝ) :=
          Real.log_le_log (by exact_mod_cast h1pr.pos) (by exact_mod_cast (Finset.mem_range.mp h1x).le)
        have hl2 : Real.log (p.2 : ℝ) ≤ Real.log (x : ℝ) :=
          Real.log_le_log (by exact_mod_cast h2pr.pos) (by exact_mod_cast (Finset.mem_range.mp h2x).le)
        have hl1_nn : 0 ≤ Real.log (p.1 : ℝ) := Real.log_nonneg (by exact_mod_cast h1pr.one_lt.le)
        have hl2_nn : 0 ≤ Real.log (p.2 : ℝ) := Real.log_nonneg (by exact_mod_cast h2pr.one_lt.le)
        have hprod : Real.log (p.1 : ℝ) * Real.log (p.2 : ℝ) ≤ (Real.log (x : ℝ)) ^ 2 := by
          rw [sq]; exact mul_le_mul hl1 hl2 hl2_nn hlogx_pos.le
        exact mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _)
      have hsp := prime_pair_count_le (by omega : 2 ≤ x) hh_even hh_pos
      have hcard_r : ((Pairs.filter (fun p : ℕ × ℕ => p.2 - p.1 = h)).card : ℝ) ≤
          600 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((h : ℝ) / (h.totient : ℝ)) :=
        (by exact_mod_cast hcard_fib : ((Pairs.filter (fun p : ℕ × ℕ => p.2 - p.1 = h)).card : ℝ) ≤ _).trans hsp
      calc ∑ p ∈ Pairs.filter (fun p : ℕ × ℕ => p.2 - p.1 = h),
            (Real.log (p.1 : ℝ) * Real.log (p.2 : ℝ)) * (rkk 1 L ((p.2 : ℤ) - (p.1 : ℤ)) : ℝ)
          ≤ ∑ _p ∈ Pairs.filter (fun p : ℕ × ℕ => p.2 - p.1 = h), (Real.log (x : ℝ)) ^ 2 * (rkk 1 L (h : ℤ) : ℝ) :=
            Finset.sum_le_sum hterm_h
        _ = ((Pairs.filter (fun p : ℕ × ℕ => p.2 - p.1 = h)).card : ℝ) *
              ((Real.log (x : ℝ)) ^ 2 * (rkk 1 L (h : ℤ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (600 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((h : ℝ) / (h.totient : ℝ))) *
              ((Real.log (x : ℝ)) ^ 2 * (rkk 1 L (h : ℤ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_r (by positivity)
        _ = 600 * (x : ℝ) * ((rkk 1 L (h : ℤ) : ℝ) * ((h : ℝ) / (h.totient : ℝ))) := by
            field_simp [hlogx_pos.ne']
    let Hsmall := Hset.filter (· ≤ 2 ^ L)
    have hsum_H : ∑ h ∈ Hset, (rkk 1 L (h : ℤ) : ℝ) * ((h : ℝ) / (h.totient : ℝ)) ≤
        Real.exp 22 * (2 : ℝ) ^ 82 * (L : ℝ) ^ 2 := by
      have hzero : ∀ h ∈ Hset, h ∉ Hsmall →
          (rkk 1 L (h : ℤ) : ℝ) * ((h : ℝ) / (h.totient : ℝ)) = 0 := by
        intro h hh hns
        have hgt : 2 ^ L < h := by
          have : ¬ h ≤ 2 ^ L := fun hle => hns (Finset.mem_filter.mpr ⟨hh, hle⟩)
          omega
        rw [rkk_one_eq_zero_of_gt hgt, Nat.cast_zero, zero_mul]
      rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero]
      let Nset := (Finset.Icc (-(1 * 2 ^ L : ℤ)) (1 * 2 ^ L)).filter (fun n : ℤ => n ≠ 0)
      have hmaps_N : ∀ h ∈ Hsmall, (h : ℤ) ∈ Nset := by
        intro h hh
        obtain ⟨hhH, hle⟩ := Finset.mem_filter.mp hh
        have hpos := (Finset.mem_Ico.mp (Finset.mem_filter.mp hhH).1).1
        have hle_z : (h : ℤ) ≤ 1 * (2 : ℤ) ^ L := by
          rw [one_mul]; exact_mod_cast hle
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle_z⟩, by omega⟩
      have hinj_N : Set.InjOn (fun h : ℕ => (h : ℤ)) ↑Hsmall := fun _ _ _ _ heq => Int.ofNat.inj heq
      have havg := rkk_totient_avg (k := 1) (L := L) le_rfl hL (Nat.one_le_two_pow)
      calc ∑ h ∈ Hsmall, (rkk 1 L (h : ℤ) : ℝ) * ((h : ℝ) / (h.totient : ℝ))
          = ∑ h ∈ Hsmall, (rkk 1 L (h : ℤ) : ℝ) * ((((h : ℤ).natAbs : ℝ) / ((h : ℤ).natAbs.totient : ℝ))) := rfl
        _ = ∑ n ∈ Hsmall.image (fun h : ℕ => (h : ℤ)),
              (rkk 1 L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ)) :=
            (Finset.sum_image (f := fun n : ℤ => (rkk 1 L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ))) hinj_N).symm
        _ ≤ ∑ n ∈ Nset, (rkk 1 L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps_N) fun _ _ _ => by positivity
        _ ≤ Real.exp 22 * (2 : ℝ) ^ 82 * (L : ℝ) ^ (2 * 1) := havg
        _ = Real.exp 22 * (2 : ℝ) ^ 82 * (L : ℝ) ^ 2 := by ring
    calc ∑ h ∈ Hset, ∑ p ∈ Pairs.filter (fun p : ℕ × ℕ => p.2 - p.1 = h),
          (Real.log (p.1 : ℝ) * Real.log (p.2 : ℝ)) * (rkk 1 L ((p.2 : ℤ) - (p.1 : ℤ)) : ℝ)
        ≤ ∑ h ∈ Hset, (600 * (x : ℝ) * ((rkk 1 L (h : ℤ) : ℝ) * ((h : ℝ) / (h.totient : ℝ)))) :=
          Finset.sum_le_sum hfiber_le
      _ = 600 * (x : ℝ) * ∑ h ∈ Hset, (rkk 1 L (h : ℤ) : ℝ) * ((h : ℝ) / (h.totient : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 600 * (x : ℝ) * (Real.exp 22 * (2 : ℝ) ^ 82 * (L : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_H (by positivity)
      _ = 600 * (Real.exp 22 * (2 : ℝ) ^ 82) * (x : ℝ) * (L : ℝ) ^ 2 := by ring
  linarith only [hdiag_le, hoff_le]
theorem romanov_mean_square : RomanovMeanSquareStmt := by
  refine ⟨3000 * (Real.exp 22 * (2 : ℝ) ^ 82), by positivity, fun x L hx hL _ => ?_⟩
  have hcont_V : Continuous (fun α : ℝ => vonMangoldtSum x α) := by
    unfold vonMangoldtSum
    exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_eC_mul (n : ℝ))
  have hcont_S : Continuous (fun α : ℝ => oddPrimeLogSum x α) := by
    unfold oddPrimeLogSum
    exact continuous_finsetSum _ fun p _ => continuous_const.mul (continuous_eC_mul (p : ℝ))
  have hcont_G : Continuous (fun α : ℝ => Gsum L α) := by
    unfold Gsum
    exact continuous_finsetSum _ fun ν _ => continuous_eC_mul _
  have hint_V : IntegrableOn (fun α : ℝ => ‖vonMangoldtSum x α * Gsum L α‖ ^ 2) (Set.Icc 0 1) volume :=
    ((hcont_V.mul hcont_G).norm.pow 2).continuousOn.integrableOn_Icc
  have hint_S : IntegrableOn (fun α : ℝ => ‖oddPrimeLogSum x α * Gsum L α‖ ^ 2) (Set.Icc 0 1) volume :=
    ((hcont_S.mul hcont_G).norm.pow 2).continuousOn.integrableOn_Icc
  have hint_D : IntegrableOn (fun α : ℝ => ‖oddPrimeLogSum x α - vonMangoldtSum x α‖ ^ 2) (Set.Icc 0 1) volume :=
    ((hcont_S.sub hcont_V).norm.pow 2).continuousOn.integrableOn_Icc
  have hint_rhs : IntegrableOn (fun α : ℝ =>
      2 * ‖oddPrimeLogSum x α * Gsum L α‖ ^ 2 +
        2 * (L : ℝ) ^ 2 * ‖oddPrimeLogSum x α - vonMangoldtSum x α‖ ^ 2)
      (Set.Icc 0 1) volume :=
    ((continuous_const.mul ((hcont_S.mul hcont_G).norm.pow 2)).add
      (continuous_const.mul ((hcont_S.sub hcont_V).norm.pow 2))).continuousOn.integrableOn_Icc
  have hG_le : ∀ α : ℝ, ‖Gsum L α‖ ≤ (L : ℝ) := fun α => by
    unfold Gsum
    calc ‖∑ ν ∈ Finset.Icc 1 L, eC (((2 ^ ν : ℕ) : ℝ) * α)‖
        ≤ ∑ ν ∈ Finset.Icc 1 L, ‖eC (((2 ^ ν : ℕ) : ℝ) * α)‖ := norm_sum_le _ _
      _ = ∑ _ν ∈ Finset.Icc 1 L, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_eC _
      _ = (L : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, show L + 1 - 1 = L by omega, nsmul_eq_mul, mul_one]
  have hpt : ∀ α : ℝ,
      ‖vonMangoldtSum x α * Gsum L α‖ ^ 2 ≤
        2 * ‖oddPrimeLogSum x α * Gsum L α‖ ^ 2 +
        2 * (L : ℝ) ^ 2 * ‖oddPrimeLogSum x α - vonMangoldtSum x α‖ ^ 2 := by
    intro α
    set A : ℝ := ‖oddPrimeLogSum x α * Gsum L α‖
    set B : ℝ := ‖(oddPrimeLogSum x α - vonMangoldtSum x α) * Gsum L α‖
    have htri : ‖vonMangoldtSum x α * Gsum L α‖ ≤ A + B := by
      have heq : vonMangoldtSum x α * Gsum L α =
          oddPrimeLogSum x α * Gsum L α + (-(oddPrimeLogSum x α - vonMangoldtSum x α) * Gsum L α) := by ring
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [neg_mul, norm_neg]
    have hsq : ‖vonMangoldtSum x α * Gsum L α‖ ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [h1, sq_nonneg (A - B)]
    have hB : B ^ 2 ≤ (L : ℝ) ^ 2 * ‖oddPrimeLogSum x α - vonMangoldtSum x α‖ ^ 2 := by
      dsimp only [B]
      rw [norm_mul, mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hG_le α) 2) (sq_nonneg _)
    linarith only [hsq, hB]
  have hdiff_le : 2 * (L : ℝ) ^ 2 * (4 * (Real.log (x : ℝ)) ^ 2 * Real.sqrt (x : ℝ)) ≤
      128 * (x : ℝ) * (L : ℝ) ^ 2 := by
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
    have hlog_x4 : Real.log (x : ℝ) ≤ 4 * (x : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (1 / 4 : ℝ))
      rw [Real.log_rpow hxpos] at h
      linarith only [h]
    have hlog2_sqrt : (Real.log (x : ℝ)) ^ 2 * Real.sqrt (x : ℝ) ≤ 16 * (x : ℝ) := by
      have hlog2 : (Real.log (x : ℝ)) ^ 2 ≤ 16 * (x : ℝ) ^ (1 / 2 : ℝ) := by
        calc (Real.log (x : ℝ)) ^ 2 ≤ (4 * (x : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
              pow_le_pow_left₀ hlog_pos.le hlog_x4 2
          _ = 16 * ((x : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by rw [mul_pow]; norm_num
          _ = 16 * (x : ℝ) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast ((x : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hxpos.le]; norm_num
      rw [Real.sqrt_eq_rpow]
      calc (Real.log (x : ℝ)) ^ 2 * (x : ℝ) ^ (1 / 2 : ℝ)
          ≤ (16 * (x : ℝ) ^ (1 / 2 : ℝ)) * (x : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hlog2 (Real.rpow_nonneg hxpos.le _)
        _ = 16 * ((x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = 16 * (x : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    nlinarith only [hlog2_sqrt, sq_nonneg (L : ℝ)]
  have h1 : ∫ α in Set.Icc (0 : ℝ) 1, ‖vonMangoldtSum x α * Gsum L α‖ ^ 2 ≤
      2 * (2 * (x : ℝ) * (L : ℝ) * Real.log (x : ℝ) +
        1200 * (Real.exp 22 * (2 : ℝ) ^ 82) * (x : ℝ) * (L : ℝ) ^ 2) +
      128 * (x : ℝ) * (L : ℝ) ^ 2 := by
    calc ∫ α in Set.Icc (0 : ℝ) 1, ‖vonMangoldtSum x α * Gsum L α‖ ^ 2
        ≤ ∫ α in Set.Icc (0 : ℝ) 1,
            (2 * ‖oddPrimeLogSum x α * Gsum L α‖ ^ 2 +
              2 * (L : ℝ) ^ 2 * ‖oddPrimeLogSum x α - vonMangoldtSum x α‖ ^ 2) :=
          MeasureTheory.setIntegral_mono_on hint_V hint_rhs measurableSet_Icc (fun α _ => hpt α)
      _ = 2 * (∫ α in Set.Icc (0 : ℝ) 1, ‖oddPrimeLogSum x α * Gsum L α‖ ^ 2) +
            2 * (L : ℝ) ^ 2 * (∫ α in Set.Icc (0 : ℝ) 1, ‖oddPrimeLogSum x α - vonMangoldtSum x α‖ ^ 2) := by
          rw [MeasureTheory.integral_add (hint_S.const_mul _) (hint_D.const_mul _),
            MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      _ ≤ 2 * (2 * (x : ℝ) * (L : ℝ) * Real.log (x : ℝ) +
            1200 * (Real.exp 22 * (2 : ℝ) ^ 82) * (x : ℝ) * (L : ℝ) ^ 2) +
          2 * (L : ℝ) ^ 2 * (4 * (Real.log (x : ℝ)) ^ 2 * Real.sqrt (x : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left (oddPrimeLogSum_Gsum_L2 hx hL) (by norm_num))
            (mul_le_mul_of_nonneg_left (norm_oddPrimeLogSum_sub_vonMangoldtSum_L2 hx) (by positivity))
      _ ≤ _ := add_le_add le_rfl hdiff_le
  have hC_ge1 : (1 : ℝ) ≤ Real.exp 22 * (2 : ℝ) ^ 82 := by
    have h1 : (1 : ℝ) ≤ Real.exp 22 := Real.one_le_exp (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 82 := by norm_num
    nlinarith only [h1, h2]
  have hxL2_nn : 0 ≤ (x : ℝ) * (L : ℝ) ^ 2 := by positivity
  have hxLlog_nn : 0 ≤ (x : ℝ) * (L : ℝ) * Real.log (x : ℝ) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x)))
  refine h1.trans ?_
  have hrhs : 3000 * (Real.exp 22 * (2 : ℝ) ^ 82) * (x : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) * Real.log (x : ℝ)) =
      3000 * (Real.exp 22 * (2 : ℝ) ^ 82) * ((x : ℝ) * (L : ℝ) ^ 2) +
      3000 * (Real.exp 22 * (2 : ℝ) ^ 82) * ((x : ℝ) * (L : ℝ) * Real.log (x : ℝ)) := by ring
  rw [hrhs]
  nlinarith only [hC_ge1, hxL2_nn, hxLlog_nn]
end Gallagher
end
section
open Finset
open scoped BigOperators
namespace Gallagher
theorem sum_divisorsAntidiagonal_Icc_eq_hyperbola
    {A : Type*} [AddCommMonoid A] (F : ℕ → ℕ → A) (y : ℕ) :
    ∑ n ∈ Icc 1 y, ∑ pair ∈ Nat.divisorsAntidiagonal n, F pair.1 pair.2 =
      ∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m), F m k := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun x _ => Sigma.mk x.2.1 x.2.2)
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨hn, hp⟩
    rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hprod, _⟩
    have hm0 : x.2.1 ≠ 0 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
    have hk0 : x.2.2 ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
    apply Finset.mem_sigma.mpr
    constructor
    · exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hm0, by
        calc x.2.1 ≤ x.2.1 * x.2.2 := Nat.le_mul_of_pos_right x.2.1 (Nat.pos_of_ne_zero hk0)
          _ = x.1 := hprod
          _ ≤ y := (Finset.mem_Icc.mp hn).2⟩
    · apply Finset.mem_Icc.mpr
      constructor
      · exact Nat.one_le_iff_ne_zero.mpr hk0
      · apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hm0)).mpr
        simpa [Nat.mul_comm, hprod] using (Finset.mem_Icc.mp hn).2
  · intro x hx z hz heq
    rcases x with ⟨n, ⟨m, k⟩⟩
    rcases z with ⟨n', ⟨m', k'⟩⟩
    simp only [Sigma.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hxprod := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hx).2).1
    have hzprod := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hz).2).1
    have hnn : n = n' := hxprod.symm.trans hzprod
    cases hnn
    rfl
  · intro z hz
    rcases z with ⟨m, k⟩
    rcases Finset.mem_sigma.mp hz with ⟨hm, hk⟩
    have hmpos : 0 < m := (Finset.mem_Icc.mp hm).1
    have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hprod : m * k ≤ y := by
      have := (Nat.le_div_iff_mul_le hmpos).mp (Finset.mem_Icc.mp hk).2
      simpa [Nat.mul_comm] using this
    refine ⟨Sigma.mk (m * k) (m, k), ?_, ?_⟩
    · apply Finset.mem_sigma.mpr
      constructor
      · exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hmpos hkpos, hprod⟩
      · exact Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, (Nat.mul_pos hmpos hkpos).ne'⟩
    · rfl
  · intro x hx
    rfl
open ArithmeticFunction
def truncateLE {R : Type*} [Zero R] (a : ArithmeticFunction R) (cutoff : ℕ) :
    ArithmeticFunction R :=
  ⟨fun n => if n ≤ cutoff then a n else 0, by simp⟩
@[simp]
theorem truncateLE_apply {R : Type*} [Zero R] (a : ArithmeticFunction R) (cutoff n : ℕ) :
    truncateLE a cutoff n = if n ≤ cutoff then a n else 0 := rfl
noncomputable def lambdaHead (u : ℕ) : ArithmeticFunction ℝ :=
  truncateLE ArithmeticFunction.vonMangoldt u
noncomputable def moebiusHead (v : ℕ) : ArithmeticFunction ℝ :=
  truncateLE (ArithmeticFunction.moebius : ArithmeticFunction ℝ) v
noncomputable def typeI1Kernel (v : ℕ) : ArithmeticFunction ℝ :=
  moebiusHead v * ArithmeticFunction.log
noncomputable def typeI2Kernel (u v : ℕ) : ArithmeticFunction ℝ :=
  lambdaHead u * moebiusHead v * ArithmeticFunction.zeta
noncomputable def typeIIKernel (u v : ℕ) : ArithmeticFunction ℝ :=
  (ArithmeticFunction.log - lambdaHead u * ArithmeticFunction.zeta) *
    ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - moebiusHead v)
theorem vaughanKernelIdentity (u v : ℕ) :
    ArithmeticFunction.vonMangoldt =
      typeI1Kernel v - typeI2Kernel u v + typeIIKernel u v + lambdaHead u := by
  have hzetaMu : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
      (ArithmeticFunction.moebius : ArithmeticFunction ℝ) = 1 :=
    ArithmeticFunction.coe_zeta_mul_coe_moebius
  calc ArithmeticFunction.vonMangoldt =
        ArithmeticFunction.log * (ArithmeticFunction.moebius : ArithmeticFunction ℝ) :=
      ArithmeticFunction.log_mul_moebius_eq_vonMangoldt.symm
    _ = typeI1Kernel v - typeI2Kernel u v + typeIIKernel u v + lambdaHead u := by
      calc ArithmeticFunction.log * (ArithmeticFunction.moebius : ArithmeticFunction ℝ) =
            typeI1Kernel v - typeI2Kernel u v + typeIIKernel u v + lambdaHead u +
              lambdaHead u * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) *
                (ArithmeticFunction.moebius : ArithmeticFunction ℝ) - 1) := by
            unfold typeI1Kernel typeI2Kernel typeIIKernel
            ring
        _ = _ := by rw [hzetaMu]; simp
theorem typeI1Kernel_apply (v n : ℕ) :
    typeI1Kernel v n =
      ∑ pair ∈ Nat.divisorsAntidiagonal n,
        (if pair.1 ≤ v then ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) pair.1) else 0) *
          Real.log pair.2 := by
  unfold typeI1Kernel
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro pair _
  simp [moebiusHead, truncateLE, ArithmeticFunction.log_apply]
noncomputable def typeI2Coeff (u v t : ℕ) : ℝ :=
  ∑ factors ∈ Nat.divisorsAntidiagonal t,
    (if factors.1 ≤ u then ArithmeticFunction.vonMangoldt factors.1 else 0) *
      (if factors.2 ≤ v then ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) factors.2) else 0)
theorem typeI2Kernel_apply (u v n : ℕ) :
    typeI2Kernel u v n =
      ∑ pair ∈ Nat.divisorsAntidiagonal n,
        typeI2Coeff u v pair.1 * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) pair.2) := by
  unfold typeI2Kernel
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro pair _
  apply congrArg (fun value : ℝ => value * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) pair.2))
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro factors _
  simp [lambdaHead, moebiusHead, truncateLE]
theorem log_sub_lambdaHead_mul_zeta (u : ℕ) :
    ArithmeticFunction.log - lambdaHead u * ArithmeticFunction.zeta =
      (ArithmeticFunction.vonMangoldt - lambdaHead u) * ArithmeticFunction.zeta := by
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  ring
noncomputable def typeIILeftKernelCoefficient (u m : ℕ) : ℝ :=
  ∑ factors ∈ Nat.divisorsAntidiagonal m,
    (if factors.1 ≤ u then 0 else ArithmeticFunction.vonMangoldt factors.1) *
      ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) factors.2)
theorem typeIIKernel_apply_coefficients (u v n : ℕ) :
    typeIIKernel u v n =
      ∑ pair ∈ Nat.divisorsAntidiagonal n,
        typeIILeftKernelCoefficient u pair.1 *
          (if pair.2 ≤ v then 0 else ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) pair.2)) := by
  rw [typeIIKernel, log_sub_lambdaHead_mul_zeta, ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro pair _
  have hleft : ((ArithmeticFunction.vonMangoldt - lambdaHead u) * ArithmeticFunction.zeta) pair.1 =
      typeIILeftKernelCoefficient u pair.1 := by
    rw [ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro factors _
    have htail : (ArithmeticFunction.vonMangoldt - lambdaHead u) factors.1 =
        if factors.1 ≤ u then 0 else ArithmeticFunction.vonMangoldt factors.1 := by
      change ArithmeticFunction.vonMangoldt factors.1 -
        (if factors.1 ≤ u then ArithmeticFunction.vonMangoldt factors.1 else 0) = _
      by_cases hle : factors.1 ≤ u <;> simp [hle]
    rw [htail]
  have hright : ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) - moebiusHead v) pair.2 =
      if pair.2 ≤ v then 0 else ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) pair.2) := by
    change ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) pair.2) -
      (if pair.2 ≤ v then ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) pair.2) else 0) = _
    by_cases hle : pair.2 ≤ v <;> simp [hle]
  rw [hleft, hright]
theorem typeIILeftKernelCoefficient_nonneg (u m : ℕ) : 0 ≤ typeIILeftKernelCoefficient u m := by
  unfold typeIILeftKernelCoefficient
  apply Finset.sum_nonneg
  intro factors hfactors
  have hright : factors.2 ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hfactors
  by_cases hcutoff : factors.1 ≤ u
  · simp [hcutoff]
  · simp [hcutoff, ArithmeticFunction.zeta_apply_ne hright, ArithmeticFunction.vonMangoldt_nonneg]
theorem typeIILeftKernelCoefficient_le_log (u m : ℕ) :
    typeIILeftKernelCoefficient u m ≤ Real.log (m : ℝ) := by
  calc
    typeIILeftKernelCoefficient u m ≤
        ∑ factors ∈ Nat.divisorsAntidiagonal m,
          ArithmeticFunction.vonMangoldt factors.1 *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) factors.2) := by
      unfold typeIILeftKernelCoefficient
      apply Finset.sum_le_sum
      intro factors hfactors
      have hright : factors.2 ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hfactors
      by_cases hcutoff : factors.1 ≤ u
      · simp [hcutoff, ArithmeticFunction.zeta_apply_ne hright, ArithmeticFunction.vonMangoldt_nonneg]
      · simp [hcutoff]
    _ = (ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) m := by
      rw [ArithmeticFunction.mul_apply]
    _ = Real.log (m : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_mul_zeta]
      rfl
theorem typeIILeftKernelCoefficient_eq_zero_of_le {u m : ℕ} (hmu : m ≤ u) :
    typeIILeftKernelCoefficient u m = 0 := by
  unfold typeIILeftKernelCoefficient
  apply Finset.sum_eq_zero
  intro factors hfactors
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hfactors).1
  have hk0 : factors.2 ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hfactors
  have hle : factors.1 ≤ u := by
    have : factors.1 ≤ factors.1 * factors.2 := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk0)
    omega
  simp [hle]
theorem abs_typeI2Coeff_le_log (u v t : ℕ) : |typeI2Coeff u v t| ≤ Real.log (t : ℝ) := by
  unfold typeI2Coeff
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ factors ∈ Nat.divisorsAntidiagonal t,
        |(if factors.1 ≤ u then ArithmeticFunction.vonMangoldt factors.1 else 0) *
          (if factors.2 ≤ v then ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) factors.2) else 0)|
      ≤ ∑ factors ∈ Nat.divisorsAntidiagonal t,
          ArithmeticFunction.vonMangoldt factors.1 *
            ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) factors.2) := by
        apply Finset.sum_le_sum
        intro factors hfactors
        have hright : factors.2 ≠ 0 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hfactors
        rw [abs_mul, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hright,
          Nat.cast_one, mul_one]
        have hmu : |(if factors.2 ≤ v then
            ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) factors.2) else 0)| ≤ 1 := by
          split_ifs
          · rw [ArithmeticFunction.intCoe_apply]
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          · simp
        have hlam : |(if factors.1 ≤ u then ArithmeticFunction.vonMangoldt factors.1 else 0)| ≤
            ArithmeticFunction.vonMangoldt factors.1 := by
          split_ifs
          · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          · simp [ArithmeticFunction.vonMangoldt_nonneg]
        calc _ ≤ ArithmeticFunction.vonMangoldt factors.1 * 1 :=
              mul_le_mul hlam hmu (abs_nonneg _) ArithmeticFunction.vonMangoldt_nonneg
          _ = _ := mul_one _
    _ = (ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) t := by
      rw [ArithmeticFunction.mul_apply]
    _ = Real.log (t : ℝ) := by
      rw [ArithmeticFunction.vonMangoldt_mul_zeta]
      rfl
theorem typeI2Coeff_eq_zero_of_lt {u v t : ℕ} (ht : u * v < t) : typeI2Coeff u v t = 0 := by
  unfold typeI2Coeff
  apply Finset.sum_eq_zero
  intro factors hfactors
  have hprod := (Nat.mem_divisorsAntidiagonal.mp hfactors).1
  by_cases h1 : factors.1 ≤ u
  · by_cases h2 : factors.2 ≤ v
    · exfalso
      have : factors.1 * factors.2 ≤ u * v := Nat.mul_le_mul h1 h2
      omega
    · simp [h2]
  · simp [h1]
theorem sum_kernel_mul_eq_hyperbola (G : ℕ → ℕ → ℝ) (f : ℕ → ℂ) (y : ℕ) :
    ∑ n ∈ Icc 1 y, ((∑ pair ∈ Nat.divisorsAntidiagonal n, G pair.1 pair.2 : ℝ) : ℂ) * f n =
      ∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m), (G m k : ℂ) * f (m * k) := by
  rw [← sum_divisorsAntidiagonal_Icc_eq_hyperbola (fun m k => (G m k : ℂ) * f (m * k)) y]
  apply Finset.sum_congr rfl
  intro n _
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro pair hpair
  rw [(Nat.mem_divisorsAntidiagonal.mp hpair).1]
theorem mangoldt_sum_vaughan_split (u v y : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ Icc 1 y, (ArithmeticFunction.vonMangoldt n : ℂ) * f n =
      (∑ d ∈ Icc 1 y, ∑ m ∈ Icc 1 (y / d),
          (((if d ≤ v then ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) else 0) *
            Real.log m : ℝ) : ℂ) * f (d * m)) -
      (∑ t ∈ Icc 1 y, ∑ c ∈ Icc 1 (y / t), (typeI2Coeff u v t : ℂ) * f (t * c)) +
      (∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m),
          ((typeIILeftKernelCoefficient u m *
            (if k ≤ v then 0 else ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) k)) : ℝ) : ℂ) *
            f (m * k)) +
      ∑ n ∈ Icc 1 y, ((if n ≤ u then ArithmeticFunction.vonMangoldt n else 0 : ℝ) : ℂ) * f n := by
  have hsplit : ∀ n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) =
      (typeI1Kernel v n : ℂ) - (typeI2Kernel u v n : ℂ) + (typeIIKernel u v n : ℂ) +
        (lambdaHead u n : ℂ) := by
    intro n
    have hsub : ∀ (F G : ArithmeticFunction ℝ) (m : ℕ), (F - G) m = F m - G m := fun _ _ _ => rfl
    have h := congrArg (fun F : ArithmeticFunction ℝ => F n) (vaughanKernelIdentity u v)
    simp only [ArithmeticFunction.add_apply, hsub] at h
    rw [h]
    push_cast
    ring
  simp_rw [hsplit, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ n ∈ Icc 1 y, (typeI1Kernel v n : ℂ) * f n =
      ∑ d ∈ Icc 1 y, ∑ m ∈ Icc 1 (y / d),
        (((if d ≤ v then ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) else 0) *
          Real.log m : ℝ) : ℂ) * f (d * m) := by
    simp_rw [typeI1Kernel_apply]
    exact sum_kernel_mul_eq_hyperbola (fun d m =>
      (if d ≤ v then ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) else 0) * Real.log m) f y
  have h2 : ∑ n ∈ Icc 1 y, (typeI2Kernel u v n : ℂ) * f n =
      ∑ t ∈ Icc 1 y, ∑ c ∈ Icc 1 (y / t), (typeI2Coeff u v t : ℂ) * f (t * c) := by
    simp_rw [typeI2Kernel_apply]
    rw [sum_kernel_mul_eq_hyperbola (fun t c =>
      typeI2Coeff u v t * ((ArithmeticFunction.zeta : ArithmeticFunction ℝ) c)) f y]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro c hc
    have hc0 : c ≠ 0 := by have := (Finset.mem_Icc.mp hc).1; omega
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hc0]
  have h3 : ∑ n ∈ Icc 1 y, (typeIIKernel u v n : ℂ) * f n =
      ∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m),
        ((typeIILeftKernelCoefficient u m *
          (if k ≤ v then 0 else ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) k)) : ℝ) : ℂ) *
          f (m * k) := by
    simp_rw [typeIIKernel_apply_coefficients]
    exact sum_kernel_mul_eq_hyperbola (fun m k => typeIILeftKernelCoefficient u m *
      (if k ≤ v then 0 else ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) k))) f y
  have h4 : ∑ n ∈ Icc 1 y, (lambdaHead u n : ℂ) * f n =
      ∑ n ∈ Icc 1 y, ((if n ≤ u then ArithmeticFunction.vonMangoldt n else 0 : ℝ) : ℂ) * f n := by
    simp [lambdaHead]
  rw [h1, h2, h3, h4]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex Nat
namespace Gallagher
noncomputable abbrev vExp (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
noncomputable abbrev vDist (x : ℝ) : ℝ := |x - (round x : ℝ)|
noncomputable def expMin (M β : ℝ) : ℝ :=
  if vDist β = 0 then M else min M (1 / (2 * vDist β))
lemma expMin_nonneg {M : ℝ} (hM : 0 ≤ M) (β : ℝ) : 0 ≤ expMin M β := by
  unfold expMin
  split_ifs
  · exact hM
  · exact le_min hM (by positivity)
lemma expMin_le_left (M β : ℝ) : expMin M β ≤ M := by
  unfold expMin
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _
lemma expMin_mono {M1 M2 : ℝ} (h : M1 ≤ M2) (β : ℝ) : expMin M1 β ≤ expMin M2 β := by
  unfold expMin
  split_ifs
  · exact h
  · exact min_le_min_right _ h
lemma expMin_le_inv {M β c : ℝ} (hc : 0 < c) (hβ : c ≤ vDist β) :
    expMin M β ≤ 1 / (2 * c) := by
  have hne : vDist β ≠ 0 := by linarith only [hc, hβ]
  unfold expMin
  rw [if_neg hne]
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hβ]))
lemma norm_vExp (x : ℝ) : ‖vExp x‖ = 1 := by
  unfold vExp
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
lemma vExp_add (x y : ℝ) : vExp (x + y) = vExp x * vExp y := by
  unfold vExp; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma vExp_int (k : ℤ) : vExp (k : ℝ) = 1 := by
  unfold vExp
  have h : (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]
lemma vDist_le_abs_sub_int (x : ℝ) (k : ℤ) : vDist x ≤ |x - (k : ℝ)| :=
  round_le x k
lemma vDist_add_int (x : ℝ) (k : ℤ) : vDist (x + (k : ℝ)) = vDist x := by
  have h1 : vDist (x + (k : ℝ)) ≤ vDist x := by
    have := vDist_le_abs_sub_int (x + (k : ℝ)) (round x + k)
    push_cast at this
    simpa [add_sub_add_right_eq_sub] using this
  have h2 : vDist x ≤ vDist (x + (k : ℝ)) := by
    have := vDist_le_abs_sub_int x (round (x + (k : ℝ)) - k)
    push_cast at this
    have heq : x - ((round (x + (k : ℝ)) : ℝ) - (k : ℝ)) = (x + (k : ℝ)) - (round (x + (k : ℝ)) : ℝ) := by ring
    rwa [heq] at this
  linarith only [h1, h2]
lemma vDist_add_le (x y : ℝ) : vDist (x + y) ≤ vDist x + vDist y := by
  have h := vDist_le_abs_sub_int (x + y) (round x + round y)
  push_cast at h
  have heq : x + y - ((round x : ℝ) + (round y : ℝ)) = (x - (round x : ℝ)) + (y - (round y : ℝ)) := by ring
  rw [heq] at h
  exact h.trans (abs_add_le _ _)
lemma vDist_neg (x : ℝ) : vDist (-x) = vDist x := by
  have h1 : vDist (-x) ≤ vDist x := by
    have h := vDist_le_abs_sub_int (-x) (-round x)
    push_cast at h
    rw [show -x - -(round x : ℝ) = -(x - (round x : ℝ)) by ring, abs_neg] at h
    exact h
  have h2 : vDist x ≤ vDist (-x) := by
    have h := vDist_le_abs_sub_int x (-round (-x))
    push_cast at h
    rw [show x - -(round (-x) : ℝ) = -(-x - (round (-x) : ℝ)) by ring, abs_neg] at h
    exact h
  linarith only [h1, h2]
lemma vDist_ge_sub (x y : ℝ) : vDist x - |y| ≤ vDist (x + y) := by
  have h1 : vDist x ≤ vDist (x + y) + vDist (-y) := by
    have h := vDist_add_le (x + y) (-y)
    simpa [add_neg_cancel_right] using h
  have h2 : vDist (-y) ≤ |y| := by
    rw [vDist_neg]
    have := vDist_le_abs_sub_int y 0
    simpa using this
  linarith only [h1, h2]
lemma four_mul_vDist_le_norm_vExp_sub_one (β : ℝ) :
    4 * vDist β ≤ ‖vExp β - 1‖ := by
  set u : ℝ := β - (round β : ℝ)
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round β
  have hvexp_eq : vExp β = vExp u := by
    have hβ : β = u + (round β : ℝ) := by dsimp [u]; ring
    rw [hβ, vExp_add, vExp_int, mul_one]
  rw [hvexp_eq]
  have hfac : vExp u - 1 =
      Complex.exp ((Real.pi * u : ℝ) * Complex.I) *
        ((2 * Real.sin (Real.pi * u) : ℝ) * Complex.I) := by
    set θ : ℂ := ((Real.pi * u : ℝ) : ℂ)
    have hθ : vExp u = Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) := by
      unfold vExp; rw [← Complex.exp_add]; congr 1; simp only [θ]; push_cast; ring
    have hinv : Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I) = 1 := by
      rw [← Complex.exp_add, show θ * Complex.I + -θ * Complex.I = 0 by ring, Complex.exp_zero]
    have e1 := Complex.exp_mul_I θ
    have e2 := Complex.exp_mul_I (-θ)
    rw [Complex.cos_neg, Complex.sin_neg] at e2
    have hs : (((2 * Real.sin (Real.pi * u)) : ℝ) : ℂ) = 2 * Complex.sin θ := by
      simp only [θ]; push_cast; ring
    rw [hθ, hs]
    linear_combination hinv + Complex.exp (θ * Complex.I) * e1 - Complex.exp (θ * Complex.I) * e2
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hθ_nn : 0 ≤ Real.pi * |u| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
  have hθ_le : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith only [hu_le, Real.pi_pos]
  have hsin_eq : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |u|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (by linarith only [hθ_le, Real.pi_pos])
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at hsin_nn ⊢
      exact abs_of_nonneg hsin_nn
    · rw [abs_of_neg hu0, mul_neg, Real.sin_neg] at hsin_nn ⊢
      rw [← abs_neg, abs_of_nonneg hsin_nn]
  rw [hsin_eq]
  have hjordan := Real.mul_le_sin hθ_nn hθ_le
  have hsimp : 2 * (2 / Real.pi * (Real.pi * |u|)) = 4 * |u| := by
    field_simp [Real.pi_pos.ne']; ring
  linarith only [hjordan, hsimp]
lemma norm_sum_Icc_vExp_le (a b : ℕ) (β : ℝ) :
    ‖∑ m ∈ Finset.Icc a b, vExp ((m : ℝ) * β)‖ ≤ expMin (((b + 1 - a : ℕ) : ℝ)) β := by
  have htriv : ‖∑ m ∈ Finset.Icc a b, vExp ((m : ℝ) * β)‖ ≤ ((b + 1 - a : ℕ) : ℝ) := by
    calc ‖∑ m ∈ Finset.Icc a b, vExp ((m : ℝ) * β)‖
        ≤ ∑ m ∈ Finset.Icc a b, ‖vExp ((m : ℝ) * β)‖ := norm_sum_le _ _
      _ = ∑ _m ∈ Finset.Icc a b, (1 : ℝ) := Finset.sum_congr rfl fun _ _ => norm_vExp _
      _ = ((b + 1 - a : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  unfold expMin
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    clear htriv
    have hd_pos : 0 < vDist β := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    by_cases hab : a ≤ b
    · have htelesc : (vExp β - 1) * ∑ m ∈ Finset.Icc a b, vExp ((m : ℝ) * β) =
          vExp (((b + 1 : ℕ) : ℝ) * β) - vExp ((a : ℝ) * β) := by
        induction b, hab using Nat.le_induction with
        | base =>
          simp only [Finset.Icc_self, Finset.sum_singleton]
          rw [sub_mul, one_mul, ← vExp_add]
          congr 2; push_cast; ring
        | succ k hak ih =>
          rw [Finset.sum_Icc_succ_top (by omega : a ≤ k + 1), mul_add, ih]
          have hstep : (vExp β - 1) * vExp (((k + 1 : ℕ) : ℝ) * β) =
              vExp (((k + 1 + 1 : ℕ) : ℝ) * β) - vExp (((k + 1 : ℕ) : ℝ) * β) := by
            rw [sub_mul, one_mul, ← vExp_add]
            congr 2; push_cast; ring
          rw [hstep]; ring
      have hnorm_rhs : ‖(vExp β - 1) * ∑ m ∈ Finset.Icc a b, vExp ((m : ℝ) * β)‖ ≤ 2 := by
        rw [htelesc]
        calc ‖vExp (((b + 1 : ℕ) : ℝ) * β) - vExp ((a : ℝ) * β)‖
            ≤ ‖vExp (((b + 1 : ℕ) : ℝ) * β)‖ + ‖vExp ((a : ℝ) * β)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_vExp, norm_vExp]; norm_num
      rw [norm_mul] at hnorm_rhs
      have h4 := four_mul_vDist_le_norm_vExp_sub_one β
      have hmul : (4 * vDist β) * ‖∑ m ∈ Finset.Icc a b, vExp ((m : ℝ) * β)‖ ≤ 2 :=
        (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans hnorm_rhs
      rw [le_div_iff₀ (by positivity)]
      linarith only [hmul]
    · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
      rw [hemp, Finset.sum_empty, norm_zero]
      positivity
lemma norm_sum_Icc_log_vExp_le {M : ℕ} (hM : 1 ≤ M) (β : ℝ) :
    ‖∑ m ∈ Finset.Icc 1 M, (Real.log (m : ℝ) : ℂ) * vExp ((m : ℝ) * β)‖ ≤
      2 * Real.log (M : ℝ) * expMin (M : ℝ) β := by
  let S : ℕ → ℂ := fun k => ∑ j ∈ Finset.Icc 1 k, vExp ((j : ℝ) * β)
  have habel : ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Finset.Icc 1 N, (Real.log (m : ℝ) : ℂ) * vExp ((m : ℝ) * β) =
        (Real.log (N : ℝ) : ℂ) * S N -
        ∑ m ∈ Finset.Ico 1 N, ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * S m := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp [S]
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ k)]
      have hSsucc : S (k + 1) = S k + vExp (((k + 1 : ℕ) : ℝ) * β) :=
        Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1) (fun j : ℕ => vExp ((j : ℝ) * β))
      rw [hSsucc]
      push_cast; ring
  rw [habel M hM]
  have htelesc : ∀ N : ℕ, 1 ≤ N →
      ∑ m ∈ Finset.Ico 1 N, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) = Real.log (N : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k), ih]; ring
  have hS_le : ∀ k : ℕ, k ≤ M → ‖S k‖ ≤ expMin (M : ℝ) β := by
    intro k hk
    have h1 := norm_sum_Icc_vExp_le 1 k β
    have hle : ((k + 1 - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : k + 1 - 1 ≤ M)
    exact h1.trans (expMin_mono hle β)
  have hlog_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hsum_norm : ‖∑ m ∈ Finset.Ico 1 M, ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * S m‖ ≤
      Real.log (M : ℝ) * expMin (M : ℝ) β := by
    calc _ ≤ ∑ m ∈ Finset.Ico 1 M, ‖((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * S m‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ico 1 M, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) * expMin (M : ℝ) β := by
          refine Finset.sum_le_sum fun m hm => ?_
          obtain ⟨hm1, hmM⟩ := Finset.mem_Ico.mp hm
          have hdiff_nn : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
            have hle_m : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ m + 1)
            have := Real.log_le_log (by exact_mod_cast hm1 : (0 : ℝ) < m) hle_m
            linarith only [this]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
          exact mul_le_mul_of_nonneg_left (hS_le m hmM.le) hdiff_nn
      _ = (∑ m ∈ Finset.Ico 1 M, (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))) * expMin (M : ℝ) β :=
          (Finset.sum_mul _ _ _).symm
      _ = Real.log (M : ℝ) * expMin (M : ℝ) β := by rw [htelesc M hM]
  calc ‖(Real.log (M : ℝ) : ℂ) * S M -
          ∑ m ∈ Finset.Ico 1 M, ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * S m‖
      ≤ ‖(Real.log (M : ℝ) : ℂ) * S M‖ +
          ‖∑ m ∈ Finset.Ico 1 M, ((Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) : ℝ) : ℂ) * S m‖ :=
        norm_sub_le _ _
    _ ≤ Real.log (M : ℝ) * expMin (M : ℝ) β + Real.log (M : ℝ) * expMin (M : ℝ) β := by
        apply add_le_add _ hsum_norm
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
        exact mul_le_mul_of_nonneg_left (hS_le M le_rfl) hlog_nn
    _ = 2 * Real.log (M : ℝ) * expMin (M : ℝ) β := by ring
lemma sum_inv_le_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ≤ Real.log (n : ℝ) + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have hdiv : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk1pos.ne']; ring
      have h := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
      rw [Real.log_div hkpos.ne' hk1pos.ne', hdiv] at h
      linarith only [h]
    linarith only [ih, hstep]
lemma card_min_residue_le (q : ℕ) :
    ((Finset.range q).filter (fun s : ℕ => min s (q - s) ≤ 2)).card ≤ 5 := by
  have hsub : (Finset.range q).filter (fun s : ℕ => min s (q - s) ≤ 2) ⊆
      ({0, 1, 2, q - 2, q - 1} : Finset ℕ) := by
    intro s hs
    obtain ⟨hsq, hmin⟩ := Finset.mem_filter.mp hs
    have hlt := Finset.mem_range.mp hsq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hsub).trans (by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    simp)
lemma sum_union_le_of_nonneg_v {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith only [h, hnn]
lemma sum_biUnion_le_of_nonneg_v {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Finset α} {t : α → Finset β} {f : β → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    exact (sum_union_le_of_nonneg_v hf).trans (_root_.add_le_add le_rfl ih)
lemma sum_inv_min_residue_le {q : ℕ} (hq : 1 ≤ q) :
    ∑ s ∈ (Finset.range q).filter (fun s : ℕ => 1 ≤ min s (q - s)),
      (1 : ℝ) / ((min s (q - s) : ℕ) : ℝ) ≤ 2 * (Real.log (q : ℝ) + 1) := by
  let S := (Finset.range q).filter (fun s : ℕ => 1 ≤ min s (q - s))
  let S1 := S.filter (fun s : ℕ => 2 * s ≤ q)
  let S2 := S.filter (fun s : ℕ => ¬ 2 * s ≤ q)
  have hsplit : ∑ s ∈ S, (1 : ℝ) / ((min s (q - s) : ℕ) : ℝ) =
      (∑ s ∈ S1, (1 : ℝ) / ((min s (q - s) : ℕ) : ℝ)) + (∑ s ∈ S2, (1 : ℝ) / ((min s (q - s) : ℕ) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not S (fun s : ℕ => 2 * s ≤ q) _).symm
  have h1 : ∑ s ∈ S1, (1 : ℝ) / ((min s (q - s) : ℕ) : ℝ) ≤ Real.log (q : ℝ) + 1 := by
    have hrew : ∀ s ∈ S1, (1 : ℝ) / ((min s (q - s) : ℕ) : ℝ) = (1 : ℝ) / (s : ℝ) := by
      intro s hs
      have hle := (Finset.mem_filter.mp hs).2
      rw [Nat.min_eq_left (by omega : s ≤ q - s)]
    rw [Finset.sum_congr rfl hrew]
    have hsub : S1 ⊆ Finset.Icc 1 q := by
      intro s hs
      obtain ⟨hsS, _⟩ := Finset.mem_filter.mp hs
      obtain ⟨hsq, hmin⟩ := Finset.mem_filter.mp hsS
      have := Finset.mem_range.mp hsq
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      (sum_inv_le_log_add_one hq)
  have h2 : ∑ s ∈ S2, (1 : ℝ) / ((min s (q - s) : ℕ) : ℝ) ≤ Real.log (q : ℝ) + 1 := by
    have hrew : ∀ s ∈ S2, (1 : ℝ) / ((min s (q - s) : ℕ) : ℝ) = (1 : ℝ) / ((q - s : ℕ) : ℝ) := by
      intro s hs
      have hgt := (Finset.mem_filter.mp hs).2
      rw [Nat.min_eq_right (by omega : q - s ≤ s)]
    rw [Finset.sum_congr rfl hrew]
    have hmaps : ∀ s ∈ S2, q - s ∈ Finset.Icc 1 q := by
      intro s hs
      obtain ⟨hsS, _⟩ := Finset.mem_filter.mp hs
      obtain ⟨hsq, hmin⟩ := Finset.mem_filter.mp hsS
      have := Finset.mem_range.mp hsq
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun s : ℕ => q - s) ↑S2 := by
      intro s1 hs1 s2 hs2 heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs1)).1).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hs2)).1).1
      dsimp only at heq; omega
    calc ∑ s ∈ S2, (1 : ℝ) / ((q - s : ℕ) : ℝ)
        = ∑ j ∈ S2.image (fun s : ℕ => q - s), (1 : ℝ) / (j : ℝ) :=
          (Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ)) hinj).symm
      _ ≤ ∑ j ∈ Finset.Icc 1 q, (1 : ℝ) / (j : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity
      _ ≤ Real.log (q : ℝ) + 1 := sum_inv_le_log_add_one hq
  linarith only [hsplit, h1, h2]
lemma vDist_nat_div_eq {s q : ℕ} (hq : 1 ≤ q) (hs : s < q) :
    vDist ((s : ℝ) / (q : ℝ)) = ((min s (q - s) : ℕ) : ℝ) / (q : ℝ) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) / (q : ℝ) := by positivity
  have hs_lt1 : (s : ℝ) / (q : ℝ) < 1 := (div_lt_one hqpos).mpr (by exact_mod_cast hs)
  by_cases hle : 2 * s ≤ q
  · rw [Nat.min_eq_left (by omega : s ≤ q - s)]
    have h1 : vDist ((s : ℝ) / (q : ℝ)) ≤ (s : ℝ) / (q : ℝ) := by
      have h := vDist_le_abs_sub_int ((s : ℝ) / (q : ℝ)) 0
      simpa [abs_of_nonneg hs_nn] using h
    have h2 : (s : ℝ) / (q : ℝ) ≤ vDist ((s : ℝ) / (q : ℝ)) := by
      unfold vDist
      set k : ℤ := round ((s : ℝ) / (q : ℝ))
      by_cases hk0 : k ≤ 0
      · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
        rw [abs_of_nonneg (by linarith only [hs_nn, hkr])]; linarith only [hkr]
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have hs_half : (s : ℝ) / (q : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hqpos (by norm_num)]
          have : (2 : ℝ) * (s : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
          linarith only [this]
        rw [abs_of_nonpos (by linarith only [hs_lt1, hk1])]; linarith only [hs_half, hk1]
    linarith only [h1, h2]
  · rw [Nat.min_eq_right (by omega : q - s ≤ s)]
    have hsub_eq : ((q - s : ℕ) : ℝ) / (q : ℝ) = 1 - (s : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub hs.le]; field_simp [hqpos.ne']
    rw [hsub_eq]
    have h1 : vDist ((s : ℝ) / (q : ℝ)) ≤ 1 - (s : ℝ) / (q : ℝ) := by
      have h := vDist_le_abs_sub_int ((s : ℝ) / (q : ℝ)) 1
      push_cast at h
      rw [abs_of_nonpos (by linarith only [hs_lt1])] at h
      linarith only [h]
    have h2 : 1 - (s : ℝ) / (q : ℝ) ≤ vDist ((s : ℝ) / (q : ℝ)) := by
      unfold vDist
      set k : ℤ := round ((s : ℝ) / (q : ℝ))
      by_cases hk1 : 1 ≤ k
      · have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        rw [abs_of_nonpos (by linarith only [hs_lt1, hkr])]; linarith only [hkr]
      · have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
        have hs_half : 1 / 2 ≤ (s : ℝ) / (q : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hqpos]
          have : (q : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast (by omega : q ≤ 2 * s)
          linarith only [this]
        rw [abs_of_nonneg (by linarith only [hs_nn, hk0])]; linarith only [hs_half, hk0]
    linarith only [h1, h2]
lemma bij_linear_mod {q a : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q) (k0 : ℕ) (c0 : ℤ) :
    let fmap : ℕ → ℕ := fun r => (((r : ℤ) * (a : ℤ) + c0) % (q : ℤ)).toNat
    Set.InjOn fmap ↑(Finset.Icc (k0 + 1) (k0 + q)) ∧
    (Finset.Icc (k0 + 1) (k0 + q)).image fmap = Finset.range q := by
  intro fmap
  have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hmaps : ∀ r ∈ Finset.Icc (k0 + 1) (k0 + q), fmap r ∈ Finset.range q := by
    intro r _
    dsimp only [fmap]
    have hnn : 0 ≤ ((r : ℤ) * (a : ℤ) + c0) % (q : ℤ) := Int.emod_nonneg _ hq0.ne'
    have hlt : ((r : ℤ) * (a : ℤ) + c0) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hq0
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn fmap ↑(Finset.Icc (k0 + 1) (k0 + q)) := by
    intro r1 hr1 r2 hr2 heq
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hr1)
    obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hr2)
    dsimp only [fmap] at heq
    have hnn1 : 0 ≤ ((r1 : ℤ) * (a : ℤ) + c0) % (q : ℤ) := Int.emod_nonneg _ hq0.ne'
    have hnn2 : 0 ≤ ((r2 : ℤ) * (a : ℤ) + c0) % (q : ℤ) := Int.emod_nonneg _ hq0.ne'
    have hmod_eq : ((r1 : ℤ) * (a : ℤ) + c0) % (q : ℤ) = ((r2 : ℤ) * (a : ℤ) + c0) % (q : ℤ) := by omega
    have hqdvd : (q : ℤ) ∣ ((r1 : ℤ) - (r2 : ℤ)) * (a : ℤ) := by
      have h1 : (q : ℤ) ∣ ((r1 : ℤ) * (a : ℤ) + c0) - ((r2 : ℤ) * (a : ℤ) + c0) :=
        Int.ModEq.dvd (Int.ModEq.symm hmod_eq)
      simpa [show ((r1 : ℤ) * (a : ℤ) + c0) - ((r2 : ℤ) * (a : ℤ) + c0) =
        ((r1 : ℤ) - (r2 : ℤ)) * (a : ℤ) by ring] using h1
    have hq_dvd_diff : (q : ℤ) ∣ (r1 : ℤ) - (r2 : ℤ) := by
      have hcop_z : IsCoprime (q : ℤ) (a : ℤ) := (Nat.coprime_comm.mp hcop).isCoprime
      exact hcop_z.dvd_of_dvd_mul_right hqdvd
    have hq_nat : q ∣ ((r1 : ℤ) - (r2 : ℤ)).natAbs := Int.natCast_dvd.mp hq_dvd_diff
    have hlt_q : ((r1 : ℤ) - (r2 : ℤ)).natAbs < q := by omega
    have hzero : ((r1 : ℤ) - (r2 : ℤ)).natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hq_nat hlt_q
    omega
  refine ⟨hinj, Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmaps) ?_⟩
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, Nat.card_Icc]; omega
lemma sum_expMin_block_le {q a : ℕ} {α M : ℝ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    (happrox : vDist (α - (a : ℝ) / (q : ℝ)) ≤ 1 / (q : ℝ) ^ 2) (hM : 0 ≤ M) (k0 : ℕ) :
    ∑ r ∈ Finset.Icc (k0 + 1) (k0 + q), expMin M ((r : ℝ) * α) ≤
      5 * M + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  set m_int : ℤ := round (α - (a : ℝ) / (q : ℝ))
  set γ : ℝ := α - (a : ℝ) / (q : ℝ) - (m_int : ℝ)
  have hγ : |γ| ≤ 1 / (q : ℝ) ^ 2 := happrox
  set c0 : ℤ := round ((q : ℝ) * (k0 : ℝ) * γ)
  set δ0 : ℝ := (q : ℝ) * (k0 : ℝ) * γ - (c0 : ℝ)
  have hδ0 : |δ0| ≤ 1 / 2 := abs_sub_round _
  let fmap : ℕ → ℕ := fun r => (((r : ℤ) * (a : ℤ) + c0) % (q : ℤ)).toNat
  obtain ⟨hinj, himg⟩ := bij_linear_mod hq hcop k0 c0
  have hvdist_ge : ∀ r ∈ Finset.Icc (k0 + 1) (k0 + q),
      ((min (fmap r) (q - fmap r) : ℕ) : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) ≤ vDist ((r : ℝ) * α) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    have hnn : 0 ≤ ((r : ℤ) * (a : ℤ) + c0) % (q : ℤ) := Int.emod_nonneg _ hq0.ne'
    have hlt : ((r : ℤ) * (a : ℤ) + c0) % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ hq0
    have hf_lt : fmap r < q := by dsimp only [fmap]; omega
    have hf_cast : (fmap r : ℤ) = ((r : ℤ) * (a : ℤ) + c0) % (q : ℤ) := by dsimp only [fmap]; omega
    set t_int : ℤ := ((r : ℤ) * (a : ℤ) + c0) / (q : ℤ)
    have hdiv_eq : (r : ℤ) * (a : ℤ) + c0 = (q : ℤ) * t_int + (fmap r : ℤ) := by
      rw [hf_cast]; exact (Int.mul_ediv_add_emod _ _).symm
    have hrα : (r : ℝ) * α =
        ((fmap r : ℝ) / (q : ℝ) + (((r : ℝ) - (k0 : ℝ)) * γ + δ0 / (q : ℝ))) +
        (((r : ℤ) * m_int + t_int : ℤ) : ℝ) := by
      have hdiv_r : ((r : ℝ) * (a : ℝ) + (c0 : ℝ)) = (q : ℝ) * (t_int : ℝ) + (fmap r : ℝ) := by
        exact_mod_cast hdiv_eq
      have hα_eq : α = (a : ℝ) / (q : ℝ) + γ + (m_int : ℝ) := by dsimp [γ]; ring
      have hc0_eq : (c0 : ℝ) = (q : ℝ) * (k0 : ℝ) * γ - δ0 := by dsimp [δ0]; ring
      rw [hα_eq]; push_cast
      field_simp [hqpos.ne']
      linarith only [hdiv_r, hc0_eq,
        show (r : ℝ) * ((a : ℝ) + γ * (q : ℝ) + (m_int : ℝ) * (q : ℝ)) =
          ((r : ℝ) * (a : ℝ) + (c0 : ℝ)) - (c0 : ℝ) + (r : ℝ) * γ * (q : ℝ) + (r : ℝ) * (m_int : ℝ) * (q : ℝ) by ring,
        show (fmap r : ℝ) + (((r : ℝ) - (k0 : ℝ)) * γ * (q : ℝ) + δ0) + ((r : ℝ) * (m_int : ℝ) + (t_int : ℝ)) * (q : ℝ) =
          ((q : ℝ) * (t_int : ℝ) + (fmap r : ℝ)) - ((q : ℝ) * (k0 : ℝ) * γ - δ0) + (r : ℝ) * γ * (q : ℝ) + (r : ℝ) * (m_int : ℝ) * (q : ℝ) by ring]
    rw [hrα, vDist_add_int]
    have hpert : |((r : ℝ) - (k0 : ℝ)) * γ + δ0 / (q : ℝ)| ≤ 3 / (2 * (q : ℝ)) := by
      have hrk : |(r : ℝ) - (k0 : ℝ)| ≤ (q : ℝ) := by
        have h1 : (0 : ℝ) ≤ (r : ℝ) - (k0 : ℝ) := by
          have : (k0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : k0 ≤ r)
          linarith only [this]
        have h2 : (r : ℝ) - (k0 : ℝ) ≤ (q : ℝ) := by
          have : (r : ℝ) ≤ (k0 : ℝ) + (q : ℝ) := by exact_mod_cast hr2
          linarith only [this]
        rwa [abs_of_nonneg h1]
      have hterm1 : |((r : ℝ) - (k0 : ℝ)) * γ| ≤ 1 / (q : ℝ) := by
        rw [abs_mul]
        calc |(r : ℝ) - (k0 : ℝ)| * |γ| ≤ (q : ℝ) * (1 / (q : ℝ) ^ 2) :=
              mul_le_mul hrk hγ (abs_nonneg _) hqpos.le
          _ = 1 / (q : ℝ) := by field_simp [hqpos.ne']
      have hterm2 : |δ0 / (q : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
        rw [abs_div, abs_of_pos hqpos]
        calc |δ0| / (q : ℝ) ≤ (1 / 2) / (q : ℝ) := div_le_div_of_nonneg_right hδ0 hqpos.le
          _ = 1 / (2 * (q : ℝ)) := by ring
      have htri := abs_add_le (((r : ℝ) - (k0 : ℝ)) * γ) (δ0 / (q : ℝ))
      have hsum : 1 / (q : ℝ) + 1 / (2 * (q : ℝ)) = 3 / (2 * (q : ℝ)) := by field_simp [hqpos.ne']; ring
      linarith only [htri, hterm1, hterm2, hsum]
    have hge := vDist_ge_sub ((fmap r : ℝ) / (q : ℝ)) (((r : ℝ) - (k0 : ℝ)) * γ + δ0 / (q : ℝ))
    rw [vDist_nat_div_eq hq hf_lt] at hge
    linarith only [hge, hpert]
  have hterm_s : ∀ r ∈ Finset.Icc (k0 + 1) (k0 + q),
      expMin M ((r : ℝ) * α) ≤
        if min (fmap r) (q - fmap r) ≤ 2 then M else (q : ℝ) / ((min (fmap r) (q - fmap r) : ℕ) : ℝ) := by
    intro r hr
    split_ifs with hle
    · exact expMin_le_left M _
    · have hd3 : 3 ≤ min (fmap r) (q - fmap r) := by omega
      have hdr : (3 : ℝ) ≤ ((min (fmap r) (q - fmap r) : ℕ) : ℝ) := by exact_mod_cast hd3
      have hge1 := hvdist_ge r hr
      have hge2 : ((min (fmap r) (q - fmap r) : ℕ) : ℝ) / (2 * (q : ℝ)) ≤ vDist ((r : ℝ) * α) := by
        have hdiff : ((min (fmap r) (q - fmap r) : ℕ) : ℝ) / (q : ℝ) - 3 / (2 * (q : ℝ)) -
            ((min (fmap r) (q - fmap r) : ℕ) : ℝ) / (2 * (q : ℝ)) =
            (((min (fmap r) (q - fmap r) : ℕ) : ℝ) - 3) / (2 * (q : ℝ)) := by
          field_simp [hqpos.ne']; ring
        have hnn : 0 ≤ (((min (fmap r) (q - fmap r) : ℕ) : ℝ) - 3) / (2 * (q : ℝ)) :=
          div_nonneg (by linarith only [hdr]) (by positivity)
        linarith only [hge1, hdiff, hnn]
      have hpos : 0 < ((min (fmap r) (q - fmap r) : ℕ) : ℝ) / (2 * (q : ℝ)) := by positivity
      refine (expMin_le_inv hpos hge2).trans_eq ?_
      field_simp [hqpos.ne', (by linarith only [hdr] : ((min (fmap r) (q - fmap r) : ℕ) : ℝ) ≠ 0)]
  calc ∑ r ∈ Finset.Icc (k0 + 1) (k0 + q), expMin M ((r : ℝ) * α)
      ≤ ∑ r ∈ Finset.Icc (k0 + 1) (k0 + q),
          (if min (fmap r) (q - fmap r) ≤ 2 then M else (q : ℝ) / ((min (fmap r) (q - fmap r) : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm_s
    _ = ∑ s ∈ Finset.range q,
          (if min s (q - s) ≤ 2 then M else (q : ℝ) / ((min s (q - s) : ℕ) : ℝ)) := by
        rw [← himg]
        exact (Finset.sum_image (f := fun s : ℕ =>
          if min s (q - s) ≤ 2 then M else (q : ℝ) / ((min s (q - s) : ℕ) : ℝ)) hinj).symm
    _ ≤ ∑ s ∈ Finset.range q,
          ((if min s (q - s) ≤ 2 then M else 0) +
           (if 1 ≤ min s (q - s) then (q : ℝ) * ((1 : ℝ) / ((min s (q - s) : ℕ) : ℝ)) else 0)) := by
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases h2 : min s (q - s) ≤ 2
        · rw [if_pos h2, if_pos h2]
          have : 0 ≤ if 1 ≤ min s (q - s) then (q : ℝ) * ((1 : ℝ) / ((min s (q - s) : ℕ) : ℝ)) else 0 := by
            split_ifs <;> positivity
          linarith only [this]
        · have h1 : 1 ≤ min s (q - s) := by omega
          rw [if_neg h2, if_neg h2, if_pos h1, zero_add, mul_one_div]
    _ = (∑ s ∈ (Finset.range q).filter (fun s : ℕ => min s (q - s) ≤ 2), M) +
        (q : ℝ) * ∑ s ∈ (Finset.range q).filter (fun s : ℕ => 1 ≤ min s (q - s)),
          (1 : ℝ) / ((min s (q - s) : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
    _ ≤ 5 * M + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
        have hcard : (((Finset.range q).filter (fun s : ℕ => min s (q - s) ≤ 2)).card : ℝ) ≤ 5 := by
          exact_mod_cast card_min_residue_le q
        have hpart1 : ∑ _s ∈ (Finset.range q).filter (fun s : ℕ => min s (q - s) ≤ 2), M ≤ 5 * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard hM
        have hpart2 := mul_le_mul_of_nonneg_left (sum_inv_min_residue_le hq) hqpos.le
        linarith only [hpart1, hpart2]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex Nat
namespace Gallagher
lemma sum_expMin_const_le {q a : ℕ} {α M : ℝ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    (happrox : vDist (α - (a : ℝ) / (q : ℝ)) ≤ 1 / (q : ℝ) ^ 2) (hM : 0 ≤ M) (R : ℕ) :
    ∑ r ∈ Finset.Icc 1 R, expMin M ((r : ℝ) * α) ≤
      ((R : ℝ) / (q : ℝ) + 1) * (5 * M + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
  set B : ℕ := R / q + 1
  have hcover : Finset.Icc 1 R ⊆ (Finset.range B).biUnion (fun j => Finset.Icc (j * q + 1) (j * q + q)) := by
    intro r hr
    obtain ⟨hr1, hrR⟩ := Finset.mem_Icc.mp hr
    refine Finset.mem_biUnion.mpr ⟨(r - 1) / q, Finset.mem_range.mpr ?_, Finset.mem_Icc.mpr ?_⟩
    · have h1 : (r - 1) / q ≤ R / q := Nat.div_le_div_right (by omega)
      dsimp [B]; omega
    · have hdm := Nat.div_add_mod (r - 1) q
      have hml := Nat.mod_lt (r - 1) (by omega : 0 < q)
      have hcomm : (r - 1) / q * q = q * ((r - 1) / q) := mul_comm _ _
      omega
  have hB_le : (B : ℝ) ≤ (R : ℝ) / (q : ℝ) + 1 := by
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have h1 : ((R / q : ℕ) : ℝ) ≤ (R : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hqpos]
      exact_mod_cast Nat.div_mul_le_self R q
    dsimp [B]; push_cast; linarith only [h1]
  calc ∑ r ∈ Finset.Icc 1 R, expMin M ((r : ℝ) * α)
      ≤ ∑ r ∈ (Finset.range B).biUnion (fun j => Finset.Icc (j * q + 1) (j * q + q)), expMin M ((r : ℝ) * α) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => expMin_nonneg hM _
    _ ≤ ∑ j ∈ Finset.range B, ∑ r ∈ Finset.Icc (j * q + 1) (j * q + q), expMin M ((r : ℝ) * α) :=
        sum_biUnion_le_of_nonneg_v fun _ => expMin_nonneg hM _
    _ ≤ ∑ _j ∈ Finset.range B, (5 * M + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) :=
        Finset.sum_le_sum fun j _ => sum_expMin_block_le hq hcop happrox hM (j * q)
    _ = (B : ℝ) * (5 * M + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((R : ℝ) / (q : ℝ) + 1) * (5 * M + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
        have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
        exact mul_le_mul_of_nonneg_right hB_le (by positivity)
lemma sum_expMin_div_le {q a : ℕ} {α X : ℝ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    (happrox : vDist (α - (a : ℝ) / (q : ℝ)) ≤ 1 / (q : ℝ) ^ 2) (hX : 0 ≤ X) (D : ℕ) :
    ∑ d ∈ Finset.Icc 1 D, expMin (X / (d : ℝ)) ((d : ℝ) * α) ≤
      (15 * X / (q : ℝ) + 2 * (D : ℝ) + 4 * (q : ℝ)) * (Real.log ((D : ℝ) + (q : ℝ) + 1) + 1) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hlog_q_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hlog_q_le : Real.log (q : ℝ) ≤ Real.log ((D : ℝ) + (q : ℝ) + 1) :=
    Real.log_le_log hqpos (by linarith [Nat.cast_nonneg (α := ℝ) D])
  have hfirst_half : ∑ d ∈ Finset.Icc 1 (q / 2), expMin (X / (d : ℝ)) ((d : ℝ) * α) ≤
      2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    set m_int : ℤ := round (α - (a : ℝ) / (q : ℝ))
    set γ : ℝ := α - (a : ℝ) / (q : ℝ) - (m_int : ℝ)
    have hγ : |γ| ≤ 1 / (q : ℝ) ^ 2 := happrox
    let fmap : ℕ → ℕ := fun d => (d * a) % q
    have hmaps : ∀ d ∈ Finset.Icc 1 (q / 2),
        fmap d ∈ (Finset.range q).filter (fun s : ℕ => 1 ≤ min s (q - s)) := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
      have hlt : fmap d < q := Nat.mod_lt _ (by omega)
      have hnz : fmap d ≠ 0 := by
        intro h0
        have hqd : q ∣ d * a := Nat.dvd_of_mod_eq_zero h0
        have hqd' : q ∣ d := (Nat.coprime_comm.mp hcop).dvd_of_dvd_mul_right hqd
        have hle := Nat.le_of_dvd (by omega) hqd'
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by omega⟩
    have hinj : Set.InjOn fmap ↑(Finset.Icc 1 (q / 2)) := by
      intro d1 hd1 d2 hd2 heq
      obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hd1)
      obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp (Finset.mem_coe.mp hd2)
      have hmod : d1 * a ≡ d2 * a [MOD q] := heq
      have hmod' : d1 ≡ d2 [MOD q] := Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.mp hcop) hmod
      change d1 % q = d2 % q at hmod'
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'
    have hterm : ∀ d ∈ Finset.Icc 1 (q / 2),
        expMin (X / (d : ℝ)) ((d : ℝ) * α) ≤ (q : ℝ) / ((min (fmap d) (q - fmap d) : ℕ) : ℝ) := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := Finset.mem_Icc.mp hd
      have hfmem := hmaps d hd
      have hf_lt : fmap d < q := Finset.mem_range.mp (Finset.mem_filter.mp hfmem).1
      have hmin1 : 1 ≤ min (fmap d) (q - fmap d) := (Finset.mem_filter.mp hfmem).2
      have hmin_r1 : (1 : ℝ) ≤ ((min (fmap d) (q - fmap d) : ℕ) : ℝ) := by exact_mod_cast hmin1
      set t_nat : ℕ := (d * a) / q
      have hdα : (d : ℝ) * α = ((fmap d : ℝ) / (q : ℝ) + (d : ℝ) * γ) +
          (((t_nat : ℤ) + (d : ℤ) * m_int : ℤ) : ℝ) := by
        have hdm := Nat.div_add_mod (d * a) q
        have hdm_r : (q : ℝ) * (t_nat : ℝ) + (fmap d : ℝ) = (d : ℝ) * (a : ℝ) := by
          dsimp only [fmap, t_nat]; exact_mod_cast hdm
        have hα_eq : α = (a : ℝ) / (q : ℝ) + γ + (m_int : ℝ) := by dsimp [γ]; ring
        rw [hα_eq]; push_cast; field_simp [hqpos.ne']; linarith only [hdm_r,
          show (d : ℝ) * ((a : ℝ) + γ * (q : ℝ) + (m_int : ℝ) * (q : ℝ)) =
            (d : ℝ) * (a : ℝ) + (d : ℝ) * γ * (q : ℝ) + (d : ℝ) * (m_int : ℝ) * (q : ℝ) by ring,
          show (fmap d : ℝ) + (d : ℝ) * γ * (q : ℝ) + ((t_nat : ℝ) + (d : ℝ) * (m_int : ℝ)) * (q : ℝ) =
            ((q : ℝ) * (t_nat : ℝ) + (fmap d : ℝ)) + (d : ℝ) * γ * (q : ℝ) + (d : ℝ) * (m_int : ℝ) * (q : ℝ) by ring]
      have hpert : |(d : ℝ) * γ| ≤ 1 / (2 * (q : ℝ)) := by
        have hd_half : (d : ℝ) ≤ (q : ℝ) / 2 := by
          have : 2 * d ≤ q := by omega
          have hr : (2 : ℝ) * (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
          linarith only [hr]
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
        calc (d : ℝ) * |γ| ≤ ((q : ℝ) / 2) * (1 / (q : ℝ) ^ 2) :=
              mul_le_mul hd_half hγ (abs_nonneg _) (by positivity)
          _ = 1 / (2 * (q : ℝ)) := by field_simp [hqpos.ne']
      have hv_ge : ((min (fmap d) (q - fmap d) : ℕ) : ℝ) / (2 * (q : ℝ)) ≤ vDist ((d : ℝ) * α) := by
        rw [hdα, vDist_add_int]
        have hge := vDist_ge_sub ((fmap d : ℝ) / (q : ℝ)) ((d : ℝ) * γ)
        rw [vDist_nat_div_eq hq hf_lt] at hge
        have hdiff : ((min (fmap d) (q - fmap d) : ℕ) : ℝ) / (q : ℝ) - 1 / (2 * (q : ℝ)) -
            ((min (fmap d) (q - fmap d) : ℕ) : ℝ) / (2 * (q : ℝ)) =
            (((min (fmap d) (q - fmap d) : ℕ) : ℝ) - 1) / (2 * (q : ℝ)) := by
          field_simp [hqpos.ne']; ring
        have hnn : 0 ≤ (((min (fmap d) (q - fmap d) : ℕ) : ℝ) - 1) / (2 * (q : ℝ)) :=
          div_nonneg (by linarith only [hmin_r1]) (by positivity)
        linarith only [hge, hpert, hdiff, hnn]
      refine (expMin_le_inv (by positivity) hv_ge).trans_eq ?_
      field_simp [hqpos.ne', (by linarith only [hmin_r1] : ((min (fmap d) (q - fmap d) : ℕ) : ℝ) ≠ 0)]
    calc ∑ d ∈ Finset.Icc 1 (q / 2), expMin (X / (d : ℝ)) ((d : ℝ) * α)
        ≤ ∑ d ∈ Finset.Icc 1 (q / 2), (q : ℝ) * ((1 : ℝ) / ((min (fmap d) (q - fmap d) : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun d hd => (hterm d hd).trans_eq (by rw [mul_one_div])
      _ = (q : ℝ) * ∑ d ∈ Finset.Icc 1 (q / 2), (1 : ℝ) / ((min (fmap d) (q - fmap d) : ℕ) : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ = (q : ℝ) * ∑ s ∈ (Finset.Icc 1 (q / 2)).image fmap, (1 : ℝ) / ((min s (q - s) : ℕ) : ℝ) := by
          rw [Finset.sum_image (f := fun s : ℕ => (1 : ℝ) / ((min s (q - s) : ℕ) : ℝ)) hinj]
      _ ≤ (q : ℝ) * ∑ s ∈ (Finset.range q).filter (fun s : ℕ => 1 ≤ min s (q - s)),
            (1 : ℝ) / ((min s (q - s) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps) fun _ _ _ => by positivity)
            hqpos.le
      _ ≤ (q : ℝ) * (2 * (Real.log (q : ℝ) + 1)) := mul_le_mul_of_nonneg_left (sum_inv_min_residue_le hq) hqpos.le
      _ = 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by ring
  have hsecond_half : ∑ d ∈ Finset.Icc (q / 2 + 1) q, expMin (X / (d : ℝ)) ((d : ℝ) * α) ≤
      10 * X / (q : ℝ) + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
    have hmono : ∀ d ∈ Finset.Icc (q / 2 + 1) q,
        expMin (X / (d : ℝ)) ((d : ℝ) * α) ≤ expMin (2 * X / (q : ℝ)) ((d : ℝ) * α) := by
      intro d hd
      have hd_gt : q / 2 + 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have h2d : (q : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : q ≤ 2 * d)
      have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      refine expMin_mono ?_ _
      rw [div_le_div_iff₀ hdpos hqpos]
      nlinarith only [h2d, hX]
    have hsub : Finset.Icc (q / 2 + 1) q ⊆ Finset.Icc (0 + 1) (0 + q) := fun d hd => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc ∑ d ∈ Finset.Icc (q / 2 + 1) q, expMin (X / (d : ℝ)) ((d : ℝ) * α)
        ≤ ∑ d ∈ Finset.Icc (q / 2 + 1) q, expMin (2 * X / (q : ℝ)) ((d : ℝ) * α) := Finset.sum_le_sum hmono
      _ ≤ ∑ d ∈ Finset.Icc (0 + 1) (0 + q), expMin (2 * X / (q : ℝ)) ((d : ℝ) * α) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => expMin_nonneg (by positivity) _
      _ ≤ 5 * (2 * X / (q : ℝ)) + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) :=
          sum_expMin_block_le hq hcop happrox (by positivity) 0
      _ = 10 * X / (q : ℝ) + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by ring
  set K : ℕ := D / q
  have hcover : Finset.Icc 1 D ⊆
      (Finset.Icc 1 (q / 2) ∪ Finset.Icc (q / 2 + 1) q) ∪
      (Finset.Icc 1 K).biUnion (fun j => Finset.Icc (j * q + 1) (j * q + q)) := by
    intro d hd
    obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
    by_cases hdq : d ≤ q
    · refine Finset.mem_union_left _ ?_
      by_cases hhalf : d ≤ q / 2
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hd1, hhalf⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hdq⟩)
    · refine Finset.mem_union_right _ ?_
      refine Finset.mem_biUnion.mpr ⟨(d - 1) / q, Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩
      · constructor
        · exact Nat.div_pos (by omega) (by omega)
        · exact Nat.div_le_div_right (by omega)
      · have hdm := Nat.div_add_mod (d - 1) q
        have hml := Nat.mod_lt (d - 1) (by omega : 0 < q)
        have hcomm : (d - 1) / q * q = q * ((d - 1) / q) := mul_comm _ _
        omega
  have htail : ∑ j ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc (j * q + 1) (j * q + q),
        expMin (X / (d : ℝ)) ((d : ℝ) * α) ≤
      (5 * X / (q : ℝ)) * (Real.log ((D : ℝ) + (q : ℝ) + 1) + 1) +
      2 * (D : ℝ) * (Real.log (q : ℝ) + 1) := by
    have hblock : ∀ j ∈ Finset.Icc 1 K,
        ∑ d ∈ Finset.Icc (j * q + 1) (j * q + q), expMin (X / (d : ℝ)) ((d : ℝ) * α) ≤
        5 * (X / ((j : ℝ) * (q : ℝ))) + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1) := by
      intro j hj
      have hj1 := (Finset.mem_Icc.mp hj).1
      have hmono : ∀ d ∈ Finset.Icc (j * q + 1) (j * q + q),
          expMin (X / (d : ℝ)) ((d : ℝ) * α) ≤ expMin (X / ((j : ℝ) * (q : ℝ))) ((d : ℝ) * α) := by
        intro d hd
        have hd_ge : (j : ℝ) * (q : ℝ) ≤ (d : ℝ) := by
          have : j * q ≤ d := by have := (Finset.mem_Icc.mp hd).1; omega
          exact_mod_cast this
        exact expMin_mono (div_le_div_of_nonneg_left hX (mul_pos (by exact_mod_cast hj1) hqpos) hd_ge) _
      exact (Finset.sum_le_sum hmono).trans (sum_expMin_block_le hq hcop happrox (by positivity) (j * q))
    have hsum_inv_K : ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) ≤ Real.log ((D : ℝ) + (q : ℝ) + 1) + 1 := by
      by_cases hK0 : K = 0
      · rw [hK0]; simp
        have : 0 ≤ Real.log ((D : ℝ) + (q : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D, hqpos])
        linarith only [this]
      · have hKpos : 1 ≤ K := Nat.pos_of_ne_zero hK0
        refine (sum_inv_le_log_add_one hKpos).trans ?_
        have hKD : (K : ℝ) ≤ (D : ℝ) + (q : ℝ) + 1 := by
          have : K ≤ D := Nat.div_le_self D q
          have hr : (K : ℝ) ≤ (D : ℝ) := by exact_mod_cast this
          linarith only [hr, hqpos]
        have hl := Real.log_le_log (by exact_mod_cast hKpos) hKD
        linarith only [hl]
    have hKq : (K : ℝ) * (q : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self D q
    calc ∑ j ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc (j * q + 1) (j * q + q), expMin (X / (d : ℝ)) ((d : ℝ) * α)
        ≤ ∑ j ∈ Finset.Icc 1 K, ((5 * X / (q : ℝ)) * ((1 : ℝ) / (j : ℝ)) + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) :=
          Finset.sum_le_sum fun j hj => (hblock j hj).trans_eq (by ring)
      _ = (5 * X / (q : ℝ)) * (∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ)) +
            (K : ℝ) * (2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (5 * X / (q : ℝ)) * (Real.log ((D : ℝ) + (q : ℝ) + 1) + 1) +
            2 * (D : ℝ) * (Real.log (q : ℝ) + 1) := by
          refine _root_.add_le_add (mul_le_mul_of_nonneg_left hsum_inv_K (by positivity)) ?_
          have h2 : (K : ℝ) * (2 * (q : ℝ) * (Real.log (q : ℝ) + 1)) =
              2 * ((K : ℝ) * (q : ℝ)) * (Real.log (q : ℝ) + 1) := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKq (by norm_num)) (by positivity)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((D : ℝ) + (q : ℝ) + 1) + 1 := by
    have : 0 ≤ Real.log ((D : ℝ) + (q : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D, hqpos])
    linarith only [this]
  have hcomb : ∑ d ∈ Finset.Icc 1 D, expMin (X / (d : ℝ)) ((d : ℝ) * α) ≤
      10 * X / (q : ℝ) + (5 * X / (q : ℝ)) * (Real.log ((D : ℝ) + (q : ℝ) + 1) + 1) +
      (2 * (D : ℝ) + 4 * (q : ℝ)) * (Real.log (q : ℝ) + 1) := by
    have hnn : ∀ d : ℕ, 0 ≤ expMin (X / (d : ℝ)) ((d : ℝ) * α) := fun d => expMin_nonneg (by positivity) _
    have h1 : ∑ d ∈ Finset.Icc 1 D, expMin (X / (d : ℝ)) ((d : ℝ) * α) ≤
        (∑ d ∈ Finset.Icc 1 (q / 2), expMin (X / (d : ℝ)) ((d : ℝ) * α)) +
        (∑ d ∈ Finset.Icc (q / 2 + 1) q, expMin (X / (d : ℝ)) ((d : ℝ) * α)) +
        (∑ j ∈ Finset.Icc 1 K, ∑ d ∈ Finset.Icc (j * q + 1) (j * q + q), expMin (X / (d : ℝ)) ((d : ℝ) * α)) := by
      calc _ ≤ ∑ d ∈ (Finset.Icc 1 (q / 2) ∪ Finset.Icc (q / 2 + 1) q) ∪
              (Finset.Icc 1 K).biUnion (fun j => Finset.Icc (j * q + 1) (j * q + q)),
              expMin (X / (d : ℝ)) ((d : ℝ) * α) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun d _ _ => hnn d
        _ ≤ (∑ d ∈ Finset.Icc 1 (q / 2) ∪ Finset.Icc (q / 2 + 1) q, expMin (X / (d : ℝ)) ((d : ℝ) * α)) +
            (∑ d ∈ (Finset.Icc 1 K).biUnion (fun j => Finset.Icc (j * q + 1) (j * q + q)),
              expMin (X / (d : ℝ)) ((d : ℝ) * α)) := sum_union_le_of_nonneg_v hnn
        _ ≤ _ := _root_.add_le_add (sum_union_le_of_nonneg_v hnn)
            (sum_biUnion_le_of_nonneg_v hnn)
    linarith only [h1, hfirst_half, hsecond_half, htail]
  have h10 : 10 * X / (q : ℝ) ≤ (10 * X / (q : ℝ)) * (Real.log ((D : ℝ) + (q : ℝ) + 1) + 1) := by
    have := mul_le_mul_of_nonneg_left hlog_ge1 (by positivity : 0 ≤ 10 * X / (q : ℝ))
    linarith only [this]
  have hDq : (2 * (D : ℝ) + 4 * (q : ℝ)) * (Real.log (q : ℝ) + 1) ≤
      (2 * (D : ℝ) + 4 * (q : ℝ)) * (Real.log ((D : ℝ) + (q : ℝ) + 1) + 1) :=
    mul_le_mul_of_nonneg_left (by linarith only [hlog_q_le]) (by positivity)
  have hfac : (15 * X / (q : ℝ) + 2 * (D : ℝ) + 4 * (q : ℝ)) * (Real.log ((D : ℝ) + (q : ℝ) + 1) + 1) =
      (10 * X / (q : ℝ)) * (Real.log ((D : ℝ) + (q : ℝ) + 1) + 1) +
      (5 * X / (q : ℝ)) * (Real.log ((D : ℝ) + (q : ℝ) + 1) + 1) +
      (2 * (D : ℝ) + 4 * (q : ℝ)) * (Real.log ((D : ℝ) + (q : ℝ) + 1) + 1) := by ring
  linarith only [hcomb, h10, hDq, hfac]
end Gallagher
end
section
open Finset
open scoped BigOperators
namespace Gallagher
lemma vExp_natMul (d m : ℕ) (α : ℝ) :
    vExp (((d * m : ℕ) : ℝ) * α) = vExp ((m : ℝ) * ((d : ℝ) * α)) := by
  congr 1; push_cast; ring
lemma log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
lemma log_le_log_nat {m n : ℕ} (h : m ≤ n) : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [log_nat_nonneg]
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)
lemma natDiv_le_realDiv (y d : ℕ) : (((y / d : ℕ) : ℝ)) ≤ (y : ℝ) / (d : ℝ) := Nat.cast_div_le
lemma abs_moebius_real_le_one (d : ℕ) :
    |((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d)| ≤ 1 := by
  rw [ArithmeticFunction.intCoe_apply]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one
lemma sum_ite_le_sum_Icc {y v : ℕ} (g : ℕ → ℝ) (hg : ∀ d, 0 ≤ g d) :
    ∑ d ∈ Icc 1 y, (if d ≤ v then g d else 0) ≤ ∑ d ∈ Icc 1 v, g d := by
  rw [← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun d _ _ => hg d
  intro d hd
  obtain ⟨hd1, hdv⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd1).1, hdv⟩
lemma norm_inner_log_le (y d : ℕ) (hd : 1 ≤ d) (β : ℝ) :
    ‖∑ m ∈ Icc 1 (y / d), (Real.log (m : ℝ) : ℂ) * vExp ((m : ℝ) * β)‖ ≤
      2 * Real.log (y : ℝ) * expMin ((y : ℝ) / (d : ℝ)) β := by
  rcases Nat.eq_zero_or_pos (y / d) with h0 | hpos
  · rw [h0]
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (log_nat_nonneg y)) (expMin_nonneg (by positivity) β)
  · refine (norm_sum_Icc_log_vExp_le hpos β).trans ?_
    have hlog : Real.log (((y / d : ℕ) : ℝ)) ≤ Real.log (y : ℝ) := log_le_log_nat (Nat.div_le_self y d)
    have hexp : expMin (((y / d : ℕ) : ℝ)) β ≤ expMin ((y : ℝ) / (d : ℝ)) β :=
      expMin_mono (natDiv_le_realDiv y d) β
    have hexp0 : 0 ≤ expMin (((y / d : ℕ) : ℝ)) β := expMin_nonneg (by positivity) β
    have hlog0 : 0 ≤ Real.log (((y / d : ℕ) : ℝ)) := log_nat_nonneg _
    calc 2 * Real.log (((y / d : ℕ) : ℝ)) * expMin (((y / d : ℕ) : ℝ)) β
        ≤ 2 * Real.log (y : ℝ) * expMin (((y / d : ℕ) : ℝ)) β := by gcongr
      _ ≤ 2 * Real.log (y : ℝ) * expMin ((y : ℝ) / (d : ℝ)) β := by
        gcongr
lemma norm_inner_geom_le (y t : ℕ) (β : ℝ) :
    ‖∑ c ∈ Icc 1 (y / t), vExp ((c : ℝ) * β)‖ ≤ expMin ((y : ℝ) / (t : ℝ)) β := by
  refine (norm_sum_Icc_vExp_le 1 (y / t) β).trans ?_
  rw [Nat.add_sub_cancel]
  exact expMin_mono (natDiv_le_realDiv y t) β
theorem norm_typeI1_le {q a : ℕ} {α : ℝ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    (happrox : vDist (α - (a : ℝ) / (q : ℝ)) ≤ 1 / (q : ℝ) ^ 2) (v y : ℕ) :
    ‖∑ d ∈ Icc 1 y, ∑ m ∈ Icc 1 (y / d),
        (((if d ≤ v then ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) else 0) *
          Real.log m : ℝ) : ℂ) * vExp (((d * m : ℕ) : ℝ) * α)‖ ≤
      2 * Real.log (y : ℝ) *
        ((15 * (y : ℝ) / (q : ℝ) + 2 * (v : ℝ) + 4 * (q : ℝ)) *
          (Real.log ((v : ℝ) + (q : ℝ) + 1) + 1)) := by
  have hterm : ∀ d ∈ Icc 1 y,
      ‖∑ m ∈ Icc 1 (y / d),
        (((if d ≤ v then ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) else 0) *
          Real.log m : ℝ) : ℂ) * vExp (((d * m : ℕ) : ℝ) * α)‖ ≤
      if d ≤ v then 2 * Real.log (y : ℝ) * expMin ((y : ℝ) / (d : ℝ)) ((d : ℝ) * α) else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    split_ifs with hdv
    · have hrw : ∑ m ∈ Icc 1 (y / d),
            ((((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) * Real.log m : ℝ) : ℂ) *
              vExp (((d * m : ℕ) : ℝ) * α) =
          (((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d : ℝ) : ℂ) *
            ∑ m ∈ Icc 1 (y / d), (Real.log (m : ℝ) : ℂ) * vExp ((m : ℝ) * ((d : ℝ) * α)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        rw [vExp_natMul]; push_cast; ring
      rw [hrw, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hmu := abs_moebius_real_le_one d
      have hin := norm_inner_log_le y d hd1 ((d : ℝ) * α)
      calc _ ≤ 1 * ‖∑ m ∈ Icc 1 (y / d), (Real.log (m : ℝ) : ℂ) * vExp ((m : ℝ) * ((d : ℝ) * α))‖ :=
            mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hin
    · simp
  have hnn : ∀ d : ℕ, 0 ≤ 2 * Real.log (y : ℝ) * expMin ((y : ℝ) / (d : ℝ)) ((d : ℝ) * α) := fun d =>
    mul_nonneg (mul_nonneg (by norm_num) (log_nat_nonneg y)) (expMin_nonneg (by positivity) _)
  calc _ ≤ ∑ d ∈ Icc 1 y, ‖∑ m ∈ Icc 1 (y / d),
        (((if d ≤ v then ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) d) else 0) *
          Real.log m : ℝ) : ℂ) * vExp (((d * m : ℕ) : ℝ) * α)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Icc 1 y,
          (if d ≤ v then 2 * Real.log (y : ℝ) * expMin ((y : ℝ) / (d : ℝ)) ((d : ℝ) * α) else 0) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ d ∈ Icc 1 v, 2 * Real.log (y : ℝ) * expMin ((y : ℝ) / (d : ℝ)) ((d : ℝ) * α) :=
        sum_ite_le_sum_Icc _ hnn
    _ = 2 * Real.log (y : ℝ) * ∑ d ∈ Icc 1 v, expMin ((y : ℝ) / (d : ℝ)) ((d : ℝ) * α) := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_expMin_div_le hq hcop happrox (Nat.cast_nonneg y) v)
        (mul_nonneg (by norm_num) (log_nat_nonneg y))
theorem norm_typeI2_le {q a : ℕ} {α : ℝ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    (happrox : vDist (α - (a : ℝ) / (q : ℝ)) ≤ 1 / (q : ℝ) ^ 2) (u v y : ℕ) :
    ‖∑ t ∈ Icc 1 y, ∑ c ∈ Icc 1 (y / t), (typeI2Coeff u v t : ℂ) * vExp (((t * c : ℕ) : ℝ) * α)‖ ≤
      Real.log (y : ℝ) *
        ((15 * (y : ℝ) / (q : ℝ) + 2 * ((u * v : ℕ) : ℝ) + 4 * (q : ℝ)) *
          (Real.log (((u * v : ℕ) : ℝ) + (q : ℝ) + 1) + 1)) := by
  have hterm : ∀ t ∈ Icc 1 y,
      ‖∑ c ∈ Icc 1 (y / t), (typeI2Coeff u v t : ℂ) * vExp (((t * c : ℕ) : ℝ) * α)‖ ≤
      if t ≤ u * v then Real.log (y : ℝ) * expMin ((y : ℝ) / (t : ℝ)) ((t : ℝ) * α) else 0 := by
    intro t ht
    have hty : t ≤ y := (Finset.mem_Icc.mp ht).2
    split_ifs with htuv
    · have hrw : ∑ c ∈ Icc 1 (y / t), (typeI2Coeff u v t : ℂ) * vExp (((t * c : ℕ) : ℝ) * α) =
          (typeI2Coeff u v t : ℂ) * ∑ c ∈ Icc 1 (y / t), vExp ((c : ℝ) * ((t : ℝ) * α)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        rw [vExp_natMul]
      rw [hrw, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hg : |typeI2Coeff u v t| ≤ Real.log (y : ℝ) :=
        (abs_typeI2Coeff_le_log u v t).trans (log_le_log_nat hty)
      exact mul_le_mul hg (norm_inner_geom_le y t _) (norm_nonneg _) (log_nat_nonneg y)
    · have h0 : typeI2Coeff u v t = 0 := typeI2Coeff_eq_zero_of_lt (by omega)
      simp [h0]
  have hnn : ∀ t : ℕ, 0 ≤ Real.log (y : ℝ) * expMin ((y : ℝ) / (t : ℝ)) ((t : ℝ) * α) := fun t =>
    mul_nonneg (log_nat_nonneg y) (expMin_nonneg (by positivity) _)
  calc _ ≤ ∑ t ∈ Icc 1 y,
        ‖∑ c ∈ Icc 1 (y / t), (typeI2Coeff u v t : ℂ) * vExp (((t * c : ℕ) : ℝ) * α)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ t ∈ Icc 1 y,
          (if t ≤ u * v then Real.log (y : ℝ) * expMin ((y : ℝ) / (t : ℝ)) ((t : ℝ) * α) else 0) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ t ∈ Icc 1 (u * v), Real.log (y : ℝ) * expMin ((y : ℝ) / (t : ℝ)) ((t : ℝ) * α) :=
        sum_ite_le_sum_Icc _ hnn
    _ = Real.log (y : ℝ) * ∑ t ∈ Icc 1 (u * v), expMin ((y : ℝ) / (t : ℝ)) ((t : ℝ) * α) := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_expMin_div_le hq hcop happrox (Nat.cast_nonneg y) (u * v)) (log_nat_nonneg y)
theorem norm_head_le (u y : ℕ) (α : ℝ) :
    ‖∑ n ∈ Icc 1 y,
        ((if n ≤ u then ArithmeticFunction.vonMangoldt n else 0 : ℝ) : ℂ) * vExp ((n : ℝ) * α)‖ ≤
      (u : ℝ) * Real.log (y : ℝ) := by
  have hterm : ∀ n ∈ Icc 1 y,
      ‖((if n ≤ u then ArithmeticFunction.vonMangoldt n else 0 : ℝ) : ℂ) * vExp ((n : ℝ) * α)‖ ≤
        if n ≤ u then Real.log (y : ℝ) else 0 := by
    intro n hn
    have hny : n ≤ y := (Finset.mem_Icc.mp hn).2
    rw [norm_mul, norm_vExp, mul_one, Complex.norm_real, Real.norm_eq_abs]
    split_ifs
    · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (log_le_log_nat hny)
    · simp
  calc _ ≤ ∑ n ∈ Icc 1 y,
        ‖((if n ≤ u then ArithmeticFunction.vonMangoldt n else 0 : ℝ) : ℂ) * vExp ((n : ℝ) * α)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Icc 1 y, (if n ≤ u then Real.log (y : ℝ) else 0) := Finset.sum_le_sum hterm
    _ ≤ ∑ _n ∈ Icc 1 u, Real.log (y : ℝ) := sum_ite_le_sum_Icc _ fun _ => log_nat_nonneg y
    _ = (u : ℝ) * Real.log (y : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
end Gallagher
end
section
open Finset
open scoped BigOperators ComplexConjugate
namespace Gallagher
lemma expMin_neg (M β : ℝ) : expMin M (-β) = expMin M β := by
  unfold expMin; rw [vDist_neg]
lemma vExp_conj (t : ℝ) : conj (vExp t) = vExp (-t) := by
  unfold vExp
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast
  ring
lemma sum_comp_le_of_injOn {s t : Finset ℕ} (φ : ℕ → ℕ) (hφ : Set.InjOn φ s)
    (hmap : ∀ x ∈ s, φ x ∈ t) (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s, g (φ x) ≤ ∑ x ∈ t, g x := by
  rw [← Finset.sum_image hφ]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap) fun _ _ _ => hg _
lemma sum_k2_expMin_le {M : ℝ} (hM : 0 ≤ M) (α : ℝ) {K k1 : ℕ} (hk1 : k1 ∈ Icc 1 K) :
    ∑ k2 ∈ Icc 1 K, expMin M (((k1 : ℝ) - (k2 : ℝ)) * α) ≤
      M + 2 * ∑ h ∈ Icc 1 K, expMin M ((h : ℝ) * α) := by
  set g : ℕ → ℝ := fun h => expMin M ((h : ℝ) * α) with hgdef
  have hg : ∀ h, 0 ≤ g h := fun h => expMin_nonneg hM _
  obtain ⟨hk1a, hk1b⟩ := Finset.mem_Icc.mp hk1
  rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 K) (fun k2 => k2 < k1)]
  have hlow : ∑ k2 ∈ (Icc 1 K).filter (fun k2 => k2 < k1),
      expMin M (((k1 : ℝ) - (k2 : ℝ)) * α) ≤ ∑ h ∈ Icc 1 K, g h := by
    have heq : ∀ k2 ∈ (Icc 1 K).filter (fun k2 => k2 < k1),
        expMin M (((k1 : ℝ) - (k2 : ℝ)) * α) = g (k1 - k2) := by
      intro k2 hk2
      have hlt := (Finset.mem_filter.mp hk2).2
      simp only [hgdef]; rw [Nat.cast_sub hlt.le]
    rw [Finset.sum_congr rfl heq]
    refine sum_comp_le_of_injOn (fun k2 => k1 - k2) ?_ ?_ g hg
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      simp only at hab; omega
    · intro k2 hk2
      obtain ⟨hk2I, hlt⟩ := Finset.mem_filter.mp hk2
      have := Finset.mem_Icc.mp hk2I
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hhigh : ∑ k2 ∈ (Icc 1 K).filter (fun k2 => ¬ k2 < k1),
      expMin M (((k1 : ℝ) - (k2 : ℝ)) * α) ≤ M + ∑ h ∈ Icc 1 K, g h := by
    have hset : (Icc 1 K).filter (fun k2 => ¬ k2 < k1) =
        insert k1 ((Icc 1 K).filter (fun k2 => k1 < k2)) := by
      ext k2
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : k1 ∉ (Icc 1 K).filter (fun k2 => k1 < k2) := by simp
    rw [hset, Finset.sum_insert hnot]
    have h0 : expMin M (((k1 : ℝ) - (k1 : ℝ)) * α) ≤ M := expMin_le_left _ _
    have hrest : ∑ k2 ∈ (Icc 1 K).filter (fun k2 => k1 < k2),
        expMin M (((k1 : ℝ) - (k2 : ℝ)) * α) ≤ ∑ h ∈ Icc 1 K, g h := by
      have heq : ∀ k2 ∈ (Icc 1 K).filter (fun k2 => k1 < k2),
          expMin M (((k1 : ℝ) - (k2 : ℝ)) * α) = g (k2 - k1) := by
        intro k2 hk2
        have hlt := (Finset.mem_filter.mp hk2).2
        simp only [hgdef]
        rw [Nat.cast_sub hlt.le, ← expMin_neg]
        congr 1; ring
      rw [Finset.sum_congr rfl heq]
      refine sum_comp_le_of_injOn (fun k2 => k2 - k1) ?_ ?_ g hg
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hb' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
        simp only at hab; omega
      · intro k2 hk2
        obtain ⟨hk2I, hlt⟩ := Finset.mem_filter.mp hk2
        have := Finset.mem_Icc.mp hk2I
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    linarith only [h0, hrest]
  linarith only [hlow, hhigh]
lemma sum_pair_expMin_le {M : ℝ} (hM : 0 ≤ M) (α : ℝ) (K : ℕ) :
    ∑ k1 ∈ Icc 1 K, ∑ k2 ∈ Icc 1 K, expMin M (((k1 : ℝ) - (k2 : ℝ)) * α) ≤
      (K : ℝ) * (M + 2 * ∑ h ∈ Icc 1 K, expMin M ((h : ℝ) * α)) := by
  calc _ ≤ ∑ _k1 ∈ Icc 1 K, (M + 2 * ∑ h ∈ Icc 1 K, expMin M ((h : ℝ) * α)) :=
        Finset.sum_le_sum fun k1 hk1 => sum_k2_expMin_le hM α hk1
    _ = _ := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
noncomputable def innerII (Bc : ℕ → ℝ) (y : ℕ) (α : ℝ) (m : ℕ) : ℂ :=
  ∑ k ∈ Icc 1 (y / m), (Bc k : ℂ) * vExp (((m * k : ℕ) : ℝ) * α)
noncomputable def cII (Bc : ℕ → ℝ) (y : ℕ) (α : ℝ) (m k : ℕ) : ℂ :=
  if m * k ≤ y then (Bc k : ℂ) * vExp (((m * k : ℕ) : ℝ) * α) else 0
lemma innerII_eq_sum_cII (Bc : ℕ → ℝ) (y : ℕ) (α : ℝ) {M m : ℕ} (hM : 1 ≤ M) (hm : M ≤ m) :
    innerII Bc y α m = ∑ k ∈ Icc 1 (y / M), cII Bc y α m k := by
  unfold innerII cII
  rw [← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp only [Finset.mem_Icc, Finset.mem_filter]
  have hmpos : 0 < m := by omega
  have hMpos : 0 < M := by omega
  constructor
  · intro hk
    have hmk : k * m ≤ y := (Nat.le_div_iff_mul_le hmpos).mp hk.2
    have hkM : k * M ≤ y := le_trans (Nat.mul_le_mul_left k hm) hmk
    exact ⟨⟨hk.1, (Nat.le_div_iff_mul_le hMpos).mpr hkM⟩, by rw [Nat.mul_comm]; exact hmk⟩
  · intro hk
    exact ⟨hk.1.1, (Nat.le_div_iff_mul_le hmpos).mpr (by rw [Nat.mul_comm]; exact hk.2)⟩
lemma cII_mul_conj (Bc : ℕ → ℝ) (y : ℕ) (α : ℝ) (m k1 k2 : ℕ) :
    cII Bc y α m k1 * conj (cII Bc y α m k2) =
      if m * k1 ≤ y ∧ m * k2 ≤ y then
        ((Bc k1 * Bc k2 : ℝ) : ℂ) * vExp ((m : ℝ) * (((k1 : ℝ) - (k2 : ℝ)) * α)) else 0 := by
  unfold cII
  by_cases h1 : m * k1 ≤ y <;> by_cases h2 : m * k2 ≤ y <;> simp only [h1, h2, and_self,
    and_false, false_and, if_true, if_false, map_zero, mul_zero, zero_mul]
  rw [map_mul, Complex.conj_ofReal, vExp_conj]
  have hv : vExp (((m * k1 : ℕ) : ℝ) * α) * vExp (-(((m * k2 : ℕ) : ℝ) * α)) =
      vExp ((m : ℝ) * (((k1 : ℝ) - (k2 : ℝ)) * α)) := by
    rw [← vExp_add]; congr 1; push_cast; ring
  rw [← hv, Complex.ofReal_mul]
  ring
lemma norm_sum_m_cII_le (Bc : ℕ → ℝ) (hB : ∀ k, |Bc k| ≤ 1) (y : ℕ) (α : ℝ) {M k1 k2 : ℕ}
    (hM : 1 ≤ M) (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2) :
    ‖∑ m ∈ Ico M (2 * M), cII Bc y α m k1 * conj (cII Bc y α m k2)‖ ≤
      expMin (M : ℝ) (((k1 : ℝ) - (k2 : ℝ)) * α) := by
  set β : ℝ := ((k1 : ℝ) - (k2 : ℝ)) * α
  simp_rw [cII_mul_conj]
  rw [← Finset.sum_filter, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  set b : ℕ := min (2 * M - 1) (min (y / k1) (y / k2))
  have hset : (Ico M (2 * M)).filter (fun m => m * k1 ≤ y ∧ m * k2 ≤ y) = Icc M b := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc, b]
    rw [← Nat.le_div_iff_mul_le (by omega : 0 < k1), ← Nat.le_div_iff_mul_le (by omega : 0 < k2)]
    omega
  rw [hset]
  have hgeom := norm_sum_Icc_vExp_le M b β
  have hlen : (((b + 1 - M : ℕ) : ℝ)) ≤ (M : ℝ) := by
    have : b + 1 - M ≤ M := by simp only [b]; omega
    exact_mod_cast this
  have hBB : |Bc k1 * Bc k2| ≤ 1 := by
    rw [abs_mul]
    calc |Bc k1| * |Bc k2| ≤ 1 * 1 := mul_le_mul (hB k1) (hB k2) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc |Bc k1 * Bc k2| * ‖∑ m ∈ Icc M b, vExp ((m : ℝ) * β)‖
      ≤ 1 * ‖∑ m ∈ Icc M b, vExp ((m : ℝ) * β)‖ := mul_le_mul_of_nonneg_right hBB (norm_nonneg _)
    _ ≤ expMin (M : ℝ) β := by rw [one_mul]; exact hgeom.trans (expMin_mono hlen β)
lemma sum_normSq_innerII_le (Bc : ℕ → ℝ) (hB : ∀ k, |Bc k| ≤ 1) (y : ℕ) (α : ℝ) {M : ℕ}
    (hM : 1 ≤ M) :
    ∑ m ∈ Ico M (2 * M), ‖innerII Bc y α m‖ ^ 2 ≤
      ∑ k1 ∈ Icc 1 (y / M), ∑ k2 ∈ Icc 1 (y / M),
        expMin (M : ℝ) (((k1 : ℝ) - (k2 : ℝ)) * α) := by
  have hsq : ∀ m ∈ Ico M (2 * M), (‖innerII Bc y α m‖ ^ 2 : ℝ) =
      (∑ k1 ∈ Icc 1 (y / M), ∑ k2 ∈ Icc 1 (y / M),
        cII Bc y α m k1 * conj (cII Bc y α m k2)).re := by
    intro m hm
    have hMm : M ≤ m := (Finset.mem_Ico.mp hm).1
    rw [innerII_eq_sum_cII Bc y α hM hMm, ← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl hsq, ← Complex.re_sum]
  refine (Complex.re_le_norm _).trans ?_
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k1 hk1 => ?_)
  rw [Finset.sum_comm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k2 hk2 => ?_)
  exact norm_sum_m_cII_le Bc hB y α hM (Finset.mem_Icc.mp hk1).1 (Finset.mem_Icc.mp hk2).1
lemma norm_block_sq_le (a : ℕ → ℝ) (ha0 : ∀ m, 0 ≤ a m) {Lg : ℝ} (haL : ∀ m, a m ≤ Lg)
    (G : ℕ → ℂ) (s : Finset ℕ) :
    ‖∑ m ∈ s, (a m : ℂ) * G m‖ ^ 2 ≤ ((s.card : ℝ) * Lg ^ 2) * ∑ m ∈ s, ‖G m‖ ^ 2 := by
  have h1 : ‖∑ m ∈ s, (a m : ℂ) * G m‖ ≤ ∑ m ∈ s, a m * ‖G m‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha0 m)]
  have h2 : (∑ m ∈ s, a m * ‖G m‖) ^ 2 ≤ (∑ m ∈ s, a m ^ 2) * ∑ m ∈ s, ‖G m‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq s a (fun m => ‖G m‖)
  have h3 : ∑ m ∈ s, a m ^ 2 ≤ (s.card : ℝ) * Lg ^ 2 := by
    calc ∑ m ∈ s, a m ^ 2 ≤ ∑ _m ∈ s, Lg ^ 2 :=
          Finset.sum_le_sum fun m _ => pow_le_pow_left₀ (ha0 m) (haL m) 2
      _ = (s.card : ℝ) * Lg ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  have h0 : 0 ≤ ∑ m ∈ s, a m * ‖G m‖ := Finset.sum_nonneg fun m _ => mul_nonneg (ha0 m) (norm_nonneg _)
  calc ‖∑ m ∈ s, (a m : ℂ) * G m‖ ^ 2 ≤ (∑ m ∈ s, a m * ‖G m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ m ∈ s, a m ^ 2) * ∑ m ∈ s, ‖G m‖ ^ 2 := h2
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg fun m _ => sq_nonneg _)
lemma sum_Ico_one_two_pow (g : ℕ → ℂ) (J : ℕ) :
    ∑ m ∈ Ico 1 (2 ^ J), g m = ∑ j ∈ range J, ∑ m ∈ Ico (2 ^ j) (2 ^ (j + 1)), g m := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (Finset.sum_Ico_consecutive g (Nat.one_le_two_pow) (Nat.pow_le_pow_right (by norm_num) (by omega))).symm
lemma sum_Icc_eq_dyadic (g : ℕ → ℂ) (y : ℕ) (hg : ∀ m, y < m → g m = 0) :
    ∑ m ∈ Icc 1 y, g m = ∑ j ∈ range (Nat.log 2 y + 1), ∑ m ∈ Ico (2 ^ j) (2 ^ (j + 1)), g m := by
  rw [← sum_Ico_one_two_pow]
  have hlt : y < 2 ^ (Nat.log 2 y + 1) := Nat.lt_pow_succ_log_self (by norm_num) y
  refine Finset.sum_subset (fun m hm => ?_) (fun m hm hnot => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
  · obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hm
    have : y < m := by
      by_contra hle
      exact hnot (Finset.mem_Icc.mpr ⟨h1, by omega⟩)
    exact hg m this
end Gallagher
end
section
open Finset
open scoped BigOperators
namespace Gallagher
lemma typeII_block_algebra {y M K q u v L : ℝ} (hM : 0 < M) (hK0 : 0 ≤ K) (hKM : M * K ≤ y)
    (hq : 0 < q) (hu : 0 < u) (hv : 0 < v) (hL : 0 ≤ L) (hMv : M * v ≤ y) (hMu : u ≤ 2 * M) :
    M * (K * (M + 2 * ((K / q + 1) * (5 * M + 2 * q * L)))) ≤
      11 * y ^ 2 / v + 10 * y ^ 2 / q + 8 * y ^ 2 * L / u + 4 * y * q * L := by
  set P : ℝ := M * K with hP
  have hP0 : 0 ≤ P := mul_nonneg hM.le hK0
  have hy0 : 0 ≤ y := hP0.trans hKM
  have e1 : M * (K * (M + 2 * ((K / q + 1) * (5 * M + 2 * q * L)))) =
      11 * M * P + 10 * P ^ 2 / q + 4 * P * K * L + 4 * P * q * L := by
    simp only [hP]; field_simp; ring
  have b1 : 11 * M * P ≤ 11 * y ^ 2 / v := by
    rw [le_div_iff₀ hv]
    have : (M * v) * P ≤ y * y := mul_le_mul hMv hKM hP0 hy0
    nlinarith only [this]
  have b2 : 10 * P ^ 2 / q ≤ 10 * y ^ 2 / q := by
    have : P ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hP0 hKM 2
    exact div_le_div_of_nonneg_right (by linarith only [this]) hq.le
  have b3 : 4 * P * K * L ≤ 8 * y ^ 2 * L / u := by
    rw [le_div_iff₀ hu]
    have hKu : K * u ≤ 2 * y := by nlinarith only [hMu, hK0, hKM]
    have h1 : P * (K * u) ≤ y * (2 * y) := mul_le_mul hKM hKu (by positivity) hy0
    nlinarith only [h1, hL]
  have b4 : 4 * P * q * L ≤ 4 * y * q * L := by
    have : 0 ≤ q * L := mul_nonneg hq.le hL
    nlinarith only [hKM, this]
  rw [e1]
  linarith only [b1, b2, b3, b4]
theorem norm_typeII_le {q a : ℕ} {α : ℝ} (hq : 1 ≤ q) (hcop : Nat.Coprime a q)
    (happrox : vDist (α - (a : ℝ) / (q : ℝ)) ≤ 1 / (q : ℝ) ^ 2) {u v y : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (A Bc : ℕ → ℝ) (hA0 : ∀ m, 0 ≤ A m) (hAlog : ∀ m, A m ≤ Real.log (m : ℝ))
    (hAu : ∀ m, m ≤ u → A m = 0) (hB : ∀ k, |Bc k| ≤ 1) (hBv : ∀ k, k ≤ v → Bc k = 0) :
    ‖∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m), ((A m * Bc k : ℝ) : ℂ) * vExp (((m * k : ℕ) : ℝ) * α)‖ ≤
      ((Nat.log 2 y + 1 : ℕ) : ℝ) * (Real.log (y : ℝ) *
        Real.sqrt (11 * (y : ℝ) ^ 2 / (v : ℝ) + 10 * (y : ℝ) ^ 2 / (q : ℝ) +
          8 * (y : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) / (u : ℝ) +
          4 * (y : ℝ) * (q : ℝ) * (Real.log (q : ℝ) + 1))) := by
  set W : ℝ := 11 * (y : ℝ) ^ 2 / (v : ℝ) + 10 * (y : ℝ) ^ 2 / (q : ℝ) +
    8 * (y : ℝ) ^ 2 * (Real.log (q : ℝ) + 1) / (u : ℝ) +
    4 * (y : ℝ) * (q : ℝ) * (Real.log (q : ℝ) + 1) with hW
  set Lg : ℝ := Real.log (y : ℝ) with hLg
  have hLg0 : 0 ≤ Lg := log_nat_nonneg y
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hlogq : 0 ≤ Real.log (q : ℝ) + 1 := by linarith only [log_nat_nonneg q]
  have hW0 : 0 ≤ W := by simp only [hW]; positivity
  set A' : ℕ → ℝ := fun m => if m ≤ y then A m else 0 with hA'
  have hA'0 : ∀ m, 0 ≤ A' m := fun m => by simp only [hA']; split_ifs <;> simp [hA0]
  have hA'L : ∀ m, A' m ≤ Lg := fun m => by
    simp only [hA']
    split_ifs with hmy
    · exact (hAlog m).trans (log_le_log_nat hmy)
    · exact hLg0
  have hT : ∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m), ((A m * Bc k : ℝ) : ℂ) * vExp (((m * k : ℕ) : ℝ) * α) =
      ∑ m ∈ Icc 1 y, (A' m : ℂ) * innerII Bc y α m := by
    apply Finset.sum_congr rfl
    intro m hm
    have hmy : m ≤ y := (Finset.mem_Icc.mp hm).2
    simp only [hA', if_pos hmy, innerII, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    push_cast; ring
  have hdy := sum_Icc_eq_dyadic (fun m => (A' m : ℂ) * innerII Bc y α m) y
    (fun m hm => by simp [hA', not_le.mpr hm])
  rw [hT, hdy]
  have hblock : ∀ j ∈ range (Nat.log 2 y + 1),
      ‖∑ m ∈ Ico (2 ^ j) (2 ^ (j + 1)), (A' m : ℂ) * innerII Bc y α m‖ ≤ Lg * Real.sqrt W := by
    intro j _
    set M : ℕ := 2 ^ j with hMdef
    have hM1 : 1 ≤ M := Nat.one_le_two_pow
    have h2M : 2 ^ (j + 1) = 2 * M := by rw [pow_succ, hMdef, Nat.mul_comm]
    rw [h2M]
    have hRHS : 0 ≤ Lg * Real.sqrt W := mul_nonneg hLg0 (Real.sqrt_nonneg _)
    by_cases ha : 2 * M ≤ u + 1
    · have hz : ∑ m ∈ Ico M (2 * M), (A' m : ℂ) * innerII Bc y α m = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have hmu : m ≤ u := by have := (Finset.mem_Ico.mp hm).2; omega
        have : A' m = 0 := by simp only [hA']; split_ifs <;> simp [hAu m hmu]
        simp [this]
      rw [hz, norm_zero]; exact hRHS
    by_cases hb : y < (v + 1) * M
    · have hz : ∑ m ∈ Ico M (2 * M), (A' m : ℂ) * innerII Bc y α m = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        have hMm : M ≤ m := (Finset.mem_Ico.mp hm).1
        have hinner : innerII Bc y α m = 0 := by
          unfold innerII
          apply Finset.sum_eq_zero
          intro k hk
          have hk2 : k ≤ y / m := (Finset.mem_Icc.mp hk).2
          have hdiv : y / m ≤ y / M := Nat.div_le_div_left hMm (by omega)
          have hyM : y / M < v + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hb
          simp [hBv k (by omega)]
        simp [hinner]
      rw [hz, norm_zero]; exact hRHS
    simp only [not_le, not_lt] at ha hb
    set K : ℕ := y / M with hKdef
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM1
    have hKM : (M : ℝ) * (K : ℝ) ≤ (y : ℝ) := by
      have : M * K ≤ y := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self y M
      exact_mod_cast this
    have hMv : (M : ℝ) * (v : ℝ) ≤ (y : ℝ) := by
      have : M * v ≤ y := by nlinarith only [hb]
      exact_mod_cast this
    have hMu : (u : ℝ) ≤ 2 * (M : ℝ) := by
      have : u ≤ 2 * M := by omega
      exact_mod_cast this
    have hcard : ((Ico M (2 * M)).card : ℝ) = (M : ℝ) := by
      rw [Nat.card_Ico]; congr 1; omega
    have hsq : ‖∑ m ∈ Ico M (2 * M), (A' m : ℂ) * innerII Bc y α m‖ ^ 2 ≤ Lg ^ 2 * W := by
      have hc := sum_expMin_const_le hq hcop happrox (Nat.cast_nonneg M) K
      have hp := sum_pair_expMin_le (Nat.cast_nonneg M : (0 : ℝ) ≤ M) α K
      have hn := sum_normSq_innerII_le Bc hB y α hM1
      have hcs := norm_block_sq_le A' hA'0 hA'L (innerII Bc y α) (Ico M (2 * M))
      rw [hcard] at hcs
      have halg := typeII_block_algebra hMR (Nat.cast_nonneg K) hKM hqR huR hvR hlogq hMv hMu
      have hML : 0 ≤ (M : ℝ) * Lg ^ 2 := by positivity
      have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
      calc _ ≤ ((M : ℝ) * Lg ^ 2) * ∑ m ∈ Ico M (2 * M), ‖innerII Bc y α m‖ ^ 2 := hcs
        _ ≤ ((M : ℝ) * Lg ^ 2) * ((K : ℝ) * ((M : ℝ) + 2 * ∑ h ∈ Icc 1 K, expMin (M : ℝ) ((h : ℝ) * α))) :=
          mul_le_mul_of_nonneg_left (hn.trans hp) hML
        _ ≤ ((M : ℝ) * Lg ^ 2) * ((K : ℝ) * ((M : ℝ) + 2 * (((K : ℝ) / (q : ℝ) + 1) *
              (5 * (M : ℝ) + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1))))) := by
          apply mul_le_mul_of_nonneg_left _ hML
          apply mul_le_mul_of_nonneg_left _ hK0
          linarith only [hc]
        _ = Lg ^ 2 * ((M : ℝ) * ((K : ℝ) * ((M : ℝ) + 2 * (((K : ℝ) / (q : ℝ) + 1) *
              (5 * (M : ℝ) + 2 * (q : ℝ) * (Real.log (q : ℝ) + 1)))))) := by ring
        _ ≤ Lg ^ 2 * W := mul_le_mul_of_nonneg_left halg (sq_nonneg _)
    calc ‖∑ m ∈ Ico M (2 * M), (A' m : ℂ) * innerII Bc y α m‖
        = Real.sqrt (‖∑ m ∈ Ico M (2 * M), (A' m : ℂ) * innerII Bc y α m‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (Lg ^ 2 * W) := Real.sqrt_le_sqrt hsq
      _ = Lg * Real.sqrt W := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hLg0]
  calc _ ≤ ∑ j ∈ range (Nat.log 2 y + 1),
        ‖∑ m ∈ Ico (2 ^ j) (2 ^ (j + 1)), (A' m : ℂ) * innerII Bc y α m‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range (Nat.log 2 y + 1), Lg * Real.sqrt W := Finset.sum_le_sum hblock
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
end Gallagher
end
section
open Finset
open scoped BigOperators
namespace Gallagher
lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    have := Real.add_one_le_exp (-(1 / 2) : ℝ); linarith only [this]
  have h2 : Real.log (1 / 2) ≤ -(1 / 2) := (Real.log_le_iff_le_exp (by norm_num)).mpr h1
  have h3 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  linarith only [h2, h3]
lemma two_le_log_of_sixteen_le {X : ℝ} (hX : 16 ≤ X) : 2 ≤ Real.log X := by
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hle : Real.log 16 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  linarith only [h16, hle, log_two_ge_half]
lemma natLog_two_add_one_le {y : ℕ} {Lx : ℝ} (hy : Real.log (y : ℝ) ≤ Lx) (hL : 1 ≤ Lx) :
    (((Nat.log 2 y + 1 : ℕ) : ℝ)) ≤ 3 * Lx := by
  rcases Nat.eq_zero_or_pos y with rfl | hy0
  · simp; linarith only [hL]
  have hpow : 2 ^ Nat.log 2 y ≤ y := Nat.pow_log_le_self 2 hy0.ne'
  have hpowR : (2 : ℝ) ^ Nat.log 2 y ≤ (y : ℝ) := by exact_mod_cast hpow
  have hlog : (Nat.log 2 y : ℝ) * Real.log 2 ≤ Real.log (y : ℝ) := by
    have := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow] at this
  have h2 := log_two_ge_half
  have hk0 : (0 : ℝ) ≤ Nat.log 2 y := Nat.cast_nonneg _
  have hk : (Nat.log 2 y : ℝ) ≤ 2 * Lx := by nlinarith only [hlog, h2, hy, hk0]
  push_cast
  linarith only [hk, hL]
lemma vaughan_typeI_algebra {X Y q U s Lx Ly Lv Luv : ℝ} (hq : 1 ≤ q) (hs : 1 ≤ s) (hU0 : 0 ≤ U)
    (hUs : U ≤ s ^ 2) (hY0 : 0 ≤ Y) (hYX : Y ≤ X) (hLy0 : 0 ≤ Ly) (hLy : Ly ≤ Lx) (hLx : 1 ≤ Lx)
    (hLv : Lv ≤ 3 * Lx) (hLuv : Luv ≤ 3 * Lx) (hLv0 : 0 ≤ Lv) (hLuv0 : 0 ≤ Luv) :
    2 * Ly * ((15 * Y / q + 2 * U + 4 * q) * Lv) + Ly * ((15 * Y / q + 2 * U ^ 2 + 4 * q) * Luv) +
        U * Ly ≤ 136 * Lx ^ 2 * (X / q + q + s ^ 4) := by
  have hq0 : 0 < q := by linarith only [hq]
  have hs2 : s ^ 2 ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have hD0 : 0 ≤ X / q + q + s ^ 4 := by
    have : 0 ≤ X / q := div_nonneg (hY0.trans hYX) hq0.le
    positivity
  have hYq : Y / q ≤ X / q := div_le_div_of_nonneg_right hYX hq0.le
  have hU2 : U ^ 2 ≤ s ^ 4 := by
    calc U ^ 2 ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ hU0 hUs 2
      _ = s ^ 4 := by ring
  have hA1 : 15 * Y / q + 2 * U + 4 * q ≤ 15 * (X / q + q + s ^ 4) := by
    have : 15 * Y / q = 15 * (Y / q) := by ring
    nlinarith only [this, hYq, hUs, hs2, hq0]
  have hA2 : 15 * Y / q + 2 * U ^ 2 + 4 * q ≤ 15 * (X / q + q + s ^ 4) := by
    have : 15 * Y / q = 15 * (Y / q) := by ring
    nlinarith only [this, hYq, hU2, hq0]
  have hA1' : 0 ≤ 15 * Y / q + 2 * U + 4 * q := by positivity
  have hA2' : 0 ≤ 15 * Y / q + 2 * U ^ 2 + 4 * q := by positivity
  have hb1 : 2 * Ly * ((15 * Y / q + 2 * U + 4 * q) * Lv) ≤
      2 * Lx * ((15 * (X / q + q + s ^ 4)) * (3 * Lx)) := by
    apply mul_le_mul (by linarith only [hLy]) (mul_le_mul hA1 hLv hLv0 (by positivity))
      (by positivity) (by linarith only [hLx])
  have hb2 : Ly * ((15 * Y / q + 2 * U ^ 2 + 4 * q) * Luv) ≤
      Lx * ((15 * (X / q + q + s ^ 4)) * (3 * Lx)) :=
    mul_le_mul hLy (mul_le_mul hA2 hLuv hLuv0 (by positivity)) (by positivity) (by linarith only [hLx])
  have hb4 : U * Ly ≤ Lx ^ 2 * (X / q + q + s ^ 4) := by
    have h1 : U ≤ X / q + q + s ^ 4 := by
      have : 0 ≤ X / q := div_nonneg (hY0.trans hYX) hq0.le
      linarith only [hUs, hs2, this, hq0]
    have h2 : Ly ≤ Lx ^ 2 := by nlinarith only [hLy, hLx]
    calc U * Ly ≤ (X / q + q + s ^ 4) * Lx ^ 2 := mul_le_mul h1 h2 hLy0 hD0
      _ = Lx ^ 2 * (X / q + q + s ^ 4) := by ring
  nlinarith only [hb1, hb2, hb4, hD0, hLx]
lemma vaughan_typeII_algebra {X Y q U s Lx Ly Lq J : ℝ} (hq : 1 ≤ q) (hs : 1 ≤ s) (hs5 : s ^ 5 = X)
    (hU2 : s ^ 2 ≤ 2 * U) (hY0 : 0 ≤ Y) (hYX : Y ≤ X) (hLy0 : 0 ≤ Ly) (hLy : Ly ≤ Lx) (hLx : 1 ≤ Lx)
    (hLq0 : 0 ≤ Lq) (hLq : Lq ≤ 2 * Lx) (hJ : J ≤ 3 * Lx) :
    J * (Ly * Real.sqrt (11 * Y ^ 2 / U + 10 * Y ^ 2 / q + 8 * Y ^ 2 * Lq / U + 4 * Y * q * Lq)) ≤
      24 * Lx ^ 3 * (s ^ 4 + X / Real.sqrt q + Real.sqrt X * Real.sqrt q) := by
  have hq0 : 0 < q := by linarith only [hq]
  have hs0 : 0 < s := by linarith only [hs]
  have hU0 : 0 < U := by nlinarith only [hU2, hs0]
  have hX0 : 0 < X := by rw [← hs5]; positivity
  have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsX0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  set E : ℝ := s ^ 4 + X / Real.sqrt q + Real.sqrt X * Real.sqrt q with hE
  have hE0 : 0 ≤ E := by positivity
  have hEsq : s ^ 8 + X ^ 2 / q + X * q ≤ E ^ 2 := by
    have h1 : (X / Real.sqrt q) ^ 2 = X ^ 2 / q := by
      rw [div_pow, Real.sq_sqrt hq0.le]
    have h2 : (Real.sqrt X * Real.sqrt q) ^ 2 = X * q := by
      rw [mul_pow, Real.sq_sqrt hX0.le, Real.sq_sqrt hq0.le]
    have h3 : 0 ≤ X / Real.sqrt q := by positivity
    have h4 : 0 ≤ Real.sqrt X * Real.sqrt q := by positivity
    have h5 : 0 ≤ s ^ 4 := by positivity
    simp only [hE]
    nlinarith only [h1, h2, h3, h4, h5]
  have hX2 : X ^ 2 = s ^ 8 * s ^ 2 := by rw [← hs5]; ring
  have hinvU : Y ^ 2 / U ≤ 2 * s ^ 8 := by
    rw [div_le_iff₀ hU0]
    have hY2 : Y ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hY0 hYX 2
    have h8 : 0 ≤ s ^ 8 := by positivity
    nlinarith only [hY2, hX2, hU2, h8]
  have hYq : Y ^ 2 / q ≤ X ^ 2 / q :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hY0 hYX 2) hq0.le
  have hW : 11 * Y ^ 2 / U + 10 * Y ^ 2 / q + 8 * Y ^ 2 * Lq / U + 4 * Y * q * Lq ≤
      54 * Lx * E ^ 2 := by
    have e1 : 11 * Y ^ 2 / U = 11 * (Y ^ 2 / U) := by ring
    have e2 : 10 * Y ^ 2 / q = 10 * (Y ^ 2 / q) := by ring
    have e3 : 8 * Y ^ 2 * Lq / U = 8 * Lq * (Y ^ 2 / U) := by ring
    have hYU0 : 0 ≤ Y ^ 2 / U := by positivity
    have hX2q : 0 ≤ X ^ 2 / q := by positivity
    have hXq : 0 ≤ X * q := by positivity
    have h8 : 0 ≤ s ^ 8 := by positivity
    have t3 : 8 * Lq * (Y ^ 2 / U) ≤ 32 * Lx * s ^ 8 := by
      have := mul_le_mul hLq hinvU hYU0 (by linarith only [hLx])
      nlinarith only [this]
    have t4 : 4 * Y * q * Lq ≤ 8 * Lx * (X * q) := by
      have hYq' : Y * q ≤ X * q := mul_le_mul_of_nonneg_right hYX hq0.le
      have := mul_le_mul hYq' hLq (by positivity) hXq
      nlinarith only [this]
    rw [e1, e2, e3]
    nlinarith only [hinvU, hYq, t3, t4, hEsq, hLx, h8, hX2q, hXq]
  have hsqrtW : Real.sqrt (11 * Y ^ 2 / U + 10 * Y ^ 2 / q + 8 * Y ^ 2 * Lq / U + 4 * Y * q * Lq) ≤
      8 * Real.sqrt Lx * E := by
    calc _ ≤ Real.sqrt (54 * Lx * E ^ 2) := Real.sqrt_le_sqrt hW
      _ = Real.sqrt 54 * Real.sqrt Lx * E := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hE0]
      _ ≤ 8 * Real.sqrt Lx * E := by
        have h54 : Real.sqrt 54 ≤ 8 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have : 0 ≤ Real.sqrt Lx * E := mul_nonneg (Real.sqrt_nonneg _) hE0
        nlinarith only [h54, this]
  have hsL : Real.sqrt Lx ≤ Lx := by
    rw [Real.sqrt_le_left (by linarith only [hLx])]; nlinarith only [hLx]
  have hsW0 : 0 ≤ Real.sqrt (11 * Y ^ 2 / U + 10 * Y ^ 2 / q + 8 * Y ^ 2 * Lq / U + 4 * Y * q * Lq) :=
    Real.sqrt_nonneg _
  calc J * (Ly * Real.sqrt (11 * Y ^ 2 / U + 10 * Y ^ 2 / q + 8 * Y ^ 2 * Lq / U + 4 * Y * q * Lq))
      ≤ (3 * Lx) * (Lx * (8 * Real.sqrt Lx * E)) :=
        mul_le_mul hJ (mul_le_mul hLy hsqrtW hsW0 (by linarith only [hLx])) (by positivity)
          (by linarith only [hLx])
    _ ≤ (3 * Lx) * (Lx * (8 * Lx * E)) := by
        have : 0 ≤ Lx := by linarith only [hLx]
        gcongr
    _ = 24 * Lx ^ 3 * E := by ring
theorem vaughan_general {x q a : ℕ} {α : ℝ} (hx : 16 ≤ x) (hq : 1 ≤ q) (hqx : q ≤ x)
    (hcop : Nat.Coprime a q) (happrox : vDist (α - (a : ℝ) / (q : ℝ)) ≤ 1 / (q : ℝ) ^ 2) :
    ‖∑ n ∈ Ico 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * vExp ((n : ℝ) * α)‖ ≤
      136 * Real.log (x : ℝ) ^ 2 * ((x : ℝ) / (q : ℝ) + (q : ℝ) + ((x : ℝ) ^ ((1 : ℝ) / 5)) ^ 4) +
        24 * Real.log (x : ℝ) ^ 3 * (((x : ℝ) ^ ((1 : ℝ) / 5)) ^ 4 + (x : ℝ) / Real.sqrt (q : ℝ) +
          Real.sqrt (x : ℝ) * Real.sqrt (q : ℝ)) := by
  set X : ℝ := (x : ℝ) with hXdef
  set s : ℝ := X ^ ((1 : ℝ) / 5) with hsdef
  set Lx : ℝ := Real.log X with hLxdef
  have hX16 : (16 : ℝ) ≤ X := by rw [hXdef]; exact_mod_cast hx
  have hX0 : (0 : ℝ) < X := by linarith only [hX16]
  have hLx2 : 2 ≤ Lx := two_le_log_of_sixteen_le hX16
  have hLx1 : 1 ≤ Lx := by linarith only [hLx2]
  have hs5 : s ^ 5 = X := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hs1 : 1 ≤ s := Real.one_le_rpow (by linarith only [hX16]) (by norm_num)
  have hs0 : 0 < s := by linarith only [hs1]
  have hs22 : 2 ≤ s ^ 2 := by
    by_contra hlt
    push Not at hlt
    have hs2 : s < 2 := by nlinarith only [hlt, hs0]
    have : s ^ 5 < 8 := by
      have h1 : s ^ 5 = s * (s ^ 2) ^ 2 := by ring
      have h2 : (s ^ 2) ^ 2 < 4 := by nlinarith only [hlt, hs0]
      nlinarith only [h1, h2, hs2, hs0]
    linarith only [this, hs5, hX16]
  set u : ℕ := ⌊s ^ 2⌋₊ with hudef
  have hu1 : 1 ≤ u := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hs22])
  have huR : (u : ℝ) ≤ s ^ 2 := Nat.floor_le (by positivity)
  have huR2 : s ^ 2 ≤ 2 * (u : ℝ) := by
    have := Nat.lt_floor_add_one (s ^ 2)
    linarith only [this, hs22]
  have hs2X : s ^ 2 ≤ X := by
    rw [← hs5]; exact pow_le_pow_right₀ hs1 (by norm_num)
  have hs4X : s ^ 4 ≤ X := by
    rw [← hs5]; exact pow_le_pow_right₀ hs1 (by norm_num)
  set y : ℕ := x - 1 with hydef
  have hIco : Ico 1 x = Icc 1 y := by
    ext n; simp only [Finset.mem_Ico, Finset.mem_Icc, hydef]; omega
  have hyx : y ≤ x := Nat.sub_le x 1
  have hyX : (y : ℝ) ≤ X := by rw [hXdef]; exact_mod_cast hyx
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have hLy : Real.log (y : ℝ) ≤ Lx := by rw [hLxdef, hXdef]; exact log_le_log_nat hyx
  have hLy0 : 0 ≤ Real.log (y : ℝ) := log_nat_nonneg y
  have hqR1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqX : (q : ℝ) ≤ X := by rw [hXdef]; exact_mod_cast hqx
  rw [hIco, mangoldt_sum_vaughan_split u u y (fun n => vExp ((n : ℝ) * α))]
  have h1 := norm_typeI1_le hq hcop happrox u y (α := α)
  have h2 := norm_typeI2_le hq hcop happrox u u y (α := α)
  have h4 := norm_head_le u y α
  have h3 : ‖∑ m ∈ Icc 1 y, ∑ k ∈ Icc 1 (y / m),
      ((typeIILeftKernelCoefficient u m *
        (if k ≤ u then 0 else ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) k)) : ℝ) : ℂ) *
        vExp (((m * k : ℕ) : ℝ) * α)‖ ≤ _ :=
    norm_typeII_le hq hcop happrox hu1 hu1 (typeIILeftKernelCoefficient u)
      (fun k => if k ≤ u then 0 else ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) k))
      (typeIILeftKernelCoefficient_nonneg u) (typeIILeftKernelCoefficient_le_log u)
      (fun m hm => typeIILeftKernelCoefficient_eq_zero_of_le hm)
      (fun k => by
        split_ifs
        · simp
        · exact abs_moebius_real_le_one k)
      (fun k hk => by simp only [if_pos hk])
  have hLv : Real.log ((u : ℝ) + (q : ℝ) + 1) + 1 ≤ 3 * Lx := by
    have hpos : 0 < (u : ℝ) + (q : ℝ) + 1 := by positivity
    have hle : (u : ℝ) + (q : ℝ) + 1 ≤ 3 * X := by linarith only [huR, hs2X, hqX, hX16]
    have h3X : Real.log (3 * X) = Real.log 3 + Lx := Real.log_mul (by norm_num) hX0.ne'
    have hl3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith only [this]
    have := Real.log_le_log hpos hle
    linarith only [this, h3X, hl3, hLx2]
  have huu : ((u * u : ℕ) : ℝ) = (u : ℝ) ^ 2 := by push_cast; ring
  have hLuv : Real.log ((u : ℝ) ^ 2 + (q : ℝ) + 1) + 1 ≤ 3 * Lx := by
    have hpos : 0 < (u : ℝ) ^ 2 + (q : ℝ) + 1 := by positivity
    have hu2 : (u : ℝ) ^ 2 ≤ s ^ 4 := by
      calc (u : ℝ) ^ 2 ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg u) huR 2
        _ = s ^ 4 := by ring
    have hle : (u : ℝ) ^ 2 + (q : ℝ) + 1 ≤ 3 * X := by linarith only [hu2, hs4X, hqX, hX16]
    have h3X : Real.log (3 * X) = Real.log 3 + Lx := Real.log_mul (by norm_num) hX0.ne'
    have hl3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith only [this]
    have := Real.log_le_log hpos hle
    linarith only [this, h3X, hl3, hLx2]
  have hLq0 : 0 ≤ Real.log (q : ℝ) + 1 := by linarith only [log_nat_nonneg q]
  have hLq : Real.log (q : ℝ) + 1 ≤ 2 * Lx := by
    have := Real.log_le_log (by linarith only [hqR1]) hqX
    linarith only [this, hLx1]
  have hJ := natLog_two_add_one_le hLy hLx1
  have hI := vaughan_typeI_algebra (X := X) (Y := (y : ℝ)) hqR1 hs1 (Nat.cast_nonneg u) huR hy0 hyX
    hLy0 hLy hLx1 hLv hLuv
    (by have := Real.log_nonneg (show (1 : ℝ) ≤ (u : ℝ) + (q : ℝ) + 1 by
          linarith only [hqR1, (Nat.cast_nonneg u : (0 : ℝ) ≤ u)])
        linarith only [this])
    (by have := Real.log_nonneg (show (1 : ℝ) ≤ (u : ℝ) ^ 2 + (q : ℝ) + 1 by
          linarith only [hqR1, sq_nonneg (u : ℝ)])
        linarith only [this])
  have hII := vaughan_typeII_algebra (X := X) (Y := (y : ℝ)) (U := (u : ℝ)) (Lq := Real.log (q : ℝ) + 1)
    hqR1 hs1 hs5 huR2 hy0 hyX hLy0 hLy hLx1 hLq0 hLq hJ
  rw [huu] at h2
  have htri : ∀ a b c d : ℂ, ‖a - b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d => by
    calc ‖a - b + c + d‖ ≤ ‖a - b + c‖ + ‖d‖ := norm_add_le _ _
      _ ≤ ‖a - b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
  refine (htri _ _ _ _).trans ?_
  linarith only [h1, h2, h3, h4, hI, hII]
end Gallagher
end
section
open Finset
open scoped BigOperators
namespace Gallagher
lemma exists_minor_approx {P : ℕ} {Q : ℝ} (hQ : 1 ≤ Q) {α : ℝ} (hα : α ∉ majorArcs P Q) :
    ∃ q a : ℕ, P < q ∧ (q : ℝ) ≤ Q ∧ Nat.Coprime a q ∧
      distInt (α - (a : ℝ) / (q : ℝ)) ≤ 1 / ((q : ℝ) * Q) := by
  set n : ℕ := ⌊Q⌋₊ with hn
  have hn1 : 0 < n := Nat.floor_pos.mpr hQ
  obtain ⟨r, hr, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn1
  set q : ℕ := r.den with hqdef
  have hq0 : 0 < q := r.pos
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hemod0 : 0 ≤ r.num % (q : ℤ) := Int.emod_nonneg _ hqZ
  have hemodlt : r.num % (q : ℤ) < (q : ℤ) := Int.emod_lt_of_pos _ (by exact_mod_cast hq0)
  set a : ℕ := (r.num % (q : ℤ)).toNat with hadef
  have haZ : ((a : ℕ) : ℤ) = r.num % (q : ℤ) := Int.toNat_of_nonneg hemod0
  have halt : a < q := by omega
  have hcop : Nat.Coprime a q := by
    have h1 : IsCoprime r.num (q : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd, hqdef] using r.reduced
    have h2 : IsCoprime (r.num + (q : ℤ) * (-(r.num / (q : ℤ)))) (q : ℤ) :=
      h1.add_mul_left_left _
    have h3 : r.num + (q : ℤ) * (-(r.num / (q : ℤ))) = ((a : ℕ) : ℤ) := by
      rw [haZ, Int.emod_def]; ring
    rw [h3] at h2
    exact Nat.isCoprime_iff_coprime.mp h2
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hQn : Q < (n : ℝ) + 1 := Nat.lt_floor_add_one Q
  have hnQ : (n : ℝ) ≤ Q := Nat.floor_le (by linarith only [hQ])
  have hqQ : (q : ℝ) ≤ Q := le_trans (by exact_mod_cast hden) hnQ
  have hdist : distInt (α - (a : ℝ) / (q : ℝ)) ≤ 1 / ((q : ℝ) * Q) := by
    have hshift : α - (a : ℝ) / (q : ℝ) = (α - (r : ℝ)) + ((r.num / (q : ℤ) : ℤ) : ℝ) := by
      have hr' : (r : ℝ) = (r.num : ℝ) / (q : ℝ) := by rw [Rat.cast_def]
      have hnum : (r.num : ℝ) = (q : ℝ) * ((r.num / (q : ℤ) : ℤ) : ℝ) + (a : ℝ) := by
        have := Int.mul_ediv_add_emod r.num (q : ℤ)
        rw [← haZ] at this
        exact_mod_cast this.symm
      rw [hr', hnum]; field_simp; ring
    have h1 : distInt (α - (a : ℝ) / (q : ℝ)) = vDist (α - (r : ℝ)) := by
      rw [hshift]; exact vDist_add_int _ _
    have h2 : vDist (α - (r : ℝ)) ≤ |α - (r : ℝ)| := by
      have := vDist_le_abs_sub_int (α - (r : ℝ)) 0
      simpa using this
    have h3 : 1 / (((n : ℝ) + 1) * (q : ℝ)) ≤ 1 / ((q : ℝ) * Q) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith only [hQn, hqR]
    rw [h1]
    exact h2.trans (hr.trans (by simpa [hqdef] using h3))
  refine ⟨q, a, ?_, hqQ, hcop, hdist⟩
  by_contra hle
  push Not at hle
  apply hα
  unfold majorArcs
  simp only [Set.mem_iUnion]
  refine ⟨q, Finset.mem_Icc.mpr ⟨hq0, hle⟩, a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr halt, hcop⟩, ?_⟩
  exact hdist
lemma minor_final_algebra {X q P s Lx : ℝ} (hP : 1 ≤ P) (hPq : P ≤ q) (hqP : q * P ≤ X)
    (hs : 0 < s) (hs5 : s ^ 5 = X) (hLx : 1 ≤ Lx) :
    136 * Lx ^ 2 * (X / q + q + s ^ 4) + 24 * Lx ^ 3 * (s ^ 4 + X / Real.sqrt q + Real.sqrt X * Real.sqrt q) ≤
      320 * X * Lx ^ 4 * ((Real.sqrt P)⁻¹ + s⁻¹) := by
  have hq1 : 1 ≤ q := hP.trans hPq
  have hq0 : 0 < q := by linarith only [hq1]
  have hX0 : 0 < X := by rw [← hs5]; positivity
  set r : ℝ := Real.sqrt P with hr
  have hr1 : 1 ≤ r := by rw [hr, Real.one_le_sqrt]; exact hP
  have hr0 : 0 < r := by linarith only [hr1]
  have hr2 : r ^ 2 = P := Real.sq_sqrt (by linarith only [hP])
  have hw : r ≤ Real.sqrt q := Real.sqrt_le_sqrt hPq
  have hwq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hw0 : 0 < Real.sqrt q := lt_of_lt_of_le hr0 hw
  have p1 : X / q ≤ X / r := div_le_div_of_nonneg_left hX0.le hr0 (by nlinarith only [hr1, hr2, hPq])
  have p2 : q ≤ X / r := by
    rw [le_div_iff₀ hr0]
    have : q * r ≤ q * P := mul_le_mul_of_nonneg_left (by nlinarith only [hr1, hr2]) hq0.le
    linarith only [this, hqP]
  have p3 : s ^ 4 = X / s := by rw [← hs5]; field_simp
  have p4 : X / Real.sqrt q ≤ X / r := div_le_div_of_nonneg_left hX0.le hr0 hw
  have p5 : Real.sqrt X * Real.sqrt q ≤ X / r := by
    rw [le_div_iff₀ hr0]
    have h1 : Real.sqrt (P * q) ≤ Real.sqrt X := Real.sqrt_le_sqrt (by linarith only [hqP])
    rw [Real.sqrt_mul (by linarith only [hP])] at h1
    have hX' : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
    have hsX0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
    calc Real.sqrt X * Real.sqrt q * r = Real.sqrt X * (r * Real.sqrt q) := by ring
      _ ≤ Real.sqrt X * Real.sqrt X := mul_le_mul_of_nonneg_left (by rw [hr]; exact h1) hsX0
      _ = X := hX'
  have hXr : X / r = X * r⁻¹ := div_eq_mul_inv X r
  have hXs : X / s = X * s⁻¹ := div_eq_mul_inv X s
  have hD : X / q + q + s ^ 4 ≤ 2 * X * (r⁻¹ + s⁻¹) := by
    have : 0 ≤ X * s⁻¹ := by positivity
    rw [p3]; nlinarith only [p1, p2, hXr, hXs, this]
  have hE : s ^ 4 + X / Real.sqrt q + Real.sqrt X * Real.sqrt q ≤ 2 * X * (r⁻¹ + s⁻¹) := by
    have : 0 ≤ X * s⁻¹ := by positivity
    rw [p3]; nlinarith only [p4, p5, hXr, hXs, this]
  have hL2 : Lx ^ 2 ≤ Lx ^ 4 := pow_le_pow_right₀ hLx (by norm_num)
  have hL3 : Lx ^ 3 ≤ Lx ^ 4 := pow_le_pow_right₀ hLx (by norm_num)
  have hK0 : 0 ≤ 2 * X * (r⁻¹ + s⁻¹) := by positivity
  have hD0 : 0 ≤ X / q + q + s ^ 4 := by positivity
  have hE0 : 0 ≤ s ^ 4 + X / Real.sqrt q + Real.sqrt X * Real.sqrt q := by positivity
  have t1 : 136 * Lx ^ 2 * (X / q + q + s ^ 4) ≤ 136 * Lx ^ 4 * (2 * X * (r⁻¹ + s⁻¹)) := by
    have := mul_le_mul hL2 hD hD0 (by positivity)
    nlinarith only [this]
  have t2 : 24 * Lx ^ 3 * (s ^ 4 + X / Real.sqrt q + Real.sqrt X * Real.sqrt q) ≤
      24 * Lx ^ 4 * (2 * X * (r⁻¹ + s⁻¹)) := by
    have := mul_le_mul hL3 hE hE0 (by positivity)
    nlinarith only [this]
  nlinarith only [t1, t2]
theorem vaughan_minor_arc_bound : VaughanMinorArcStmt := by
  refine ⟨320, by norm_num, ?_⟩
  intro x P Q α hx hP1 hPx hQ hα
  have hX16 : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hX0 : (0 : ℝ) < x := by linarith only [hX16]
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hPX : (P : ℝ) ≤ x := by
    refine hPx.trans ?_
    calc (x : ℝ) ^ (1 / 4 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hX16]) (by norm_num)
      _ = x := Real.rpow_one _
  have hQ1 : 1 ≤ Q := by
    rw [hQ, le_div_iff₀ (by linarith only [hPR])]; linarith only [hPX]
  obtain ⟨q, a, hPq, hqQ, hcop, hdist⟩ := exists_minor_approx hQ1 hα
  have hq1 : 1 ≤ q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqP : (q : ℝ) * P ≤ x := by
    rw [hQ, le_div_iff₀ (by linarith only [hPR])] at hqQ; exact hqQ
  have hqx : q ≤ x := by
    have : (q : ℝ) ≤ x := by nlinarith only [hqP, hPR, hqR]
    exact_mod_cast this
  have happrox : vDist (α - (a : ℝ) / (q : ℝ)) ≤ 1 / (q : ℝ) ^ 2 := by
    refine (show vDist (α - (a : ℝ) / (q : ℝ)) = distInt (α - (a : ℝ) / (q : ℝ)) from rfl) ▸ ?_
    refine hdist.trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith only [hqQ, hqR]
  have hV := vaughan_general hx hq1 hqx hcop happrox
  have hS : vonMangoldtSum x α =
      ∑ n ∈ Ico 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * vExp ((n : ℝ) * α) := rfl
  rw [hS]
  refine hV.trans ?_
  set s : ℝ := (x : ℝ) ^ ((1 : ℝ) / 5) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hX0 _
  have hs5 : s ^ 5 = x := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hPexp : (P : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt P)⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg P), Real.sqrt_eq_rpow]
  have hxexp : (x : ℝ) ^ (-(1 / 5 : ℝ)) = s⁻¹ := by
    rw [Real.rpow_neg hX0.le, hs, one_div]
  rw [hPexp, hxexp]
  have hLx : 1 ≤ Real.log (x : ℝ) := by linarith only [two_le_log_of_sixteen_le hX16]
  have hfin := minor_final_algebra hPR (by exact_mod_cast hPq.le) hqP hs0 hs5 hLx
  linarith only [hfin]
end Gallagher
end

theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R2.H4 :=
  fun h => Gallagher.gallagher_H2_of_interfaces Gallagher.romanov_mean_square
    Gallagher.vaughan_minor_arc_bound h
