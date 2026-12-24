import OMAStatements.S_mo_490618
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_490618 Finset

variable {n : ℕ} {K : Type*} [RCLike K]

noncomputable def contract (ω : Series n K) : Series n K := fun a S =>
  if h : ∃ i, a i ≠ 0 then
    if h.choose ∈ S then 0 else sign K h.choose S / (a h.choose : K) * ω a (insert h.choose S)
  else 0

noncomputable def H : Series n K →ₗ[K] Series n K where
  toFun := contract
  map_add' ω η := by
    funext a S
    simp only [contract, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c ω := by
    funext a S
    simp only [contract, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma H_apply (ω : Series n K) : H ω = contract ω := rfl

lemma sign_erase {i j : Fin n} {T : Finset (Fin n)} (hj : j ∈ T) :
    sign K i T = (if j < i then -1 else 1) * sign K i (T.erase j) :=
  (Finset.mul_prod_erase T _ hj).symm

lemma sign_insert {i j : Fin n} {T : Finset (Fin n)} (hj : j ∉ T) :
    sign K i (insert j T) = (if j < i then -1 else 1) * sign K i T :=
  Finset.prod_insert hj

lemma sign_sq (i : Fin n) (T : Finset (Fin n)) : sign K i T * sign K i T = 1 := by
  unfold sign
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun j _ => by split_ifs <;> norm_num)

lemma norm_sign (i : Fin n) (T : Finset (Fin n)) : ‖sign K i T‖ = 1 := by
  unfold sign
  rw [norm_prod]
  exact Finset.prod_eq_one (fun j _ => by split_ifs <;> simp)

lemma dd (ω : Series n K) : d (d ω) = 0 := by
  funext a S
  simp only [d, Finset.mul_sum, Pi.zero_apply]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun ij _ => ⟨ij.2, ij.1⟩) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i, j⟩ hij
    simp only [mem_sigma, mem_erase] at hij
    obtain ⟨hi, hji, hj⟩ := hij
    dsimp
    rw [sign_erase hj (i := i), sign_erase hi (i := j), Finset.erase_right_comm]
    rcases lt_or_gt_of_ne hji with h | h <;> simp only [if_pos h, if_neg (not_lt_of_gt h)] <;> ring
  · rintro ⟨i, j⟩ hij _ e
    exact (mem_erase.mp (mem_sigma.mp hij).2).1 (congrArg Sigma.fst e)
  · rintro ⟨i, j⟩ hij
    simp only [mem_sigma, mem_erase] at *
    exact ⟨hij.2.2, Ne.symm hij.2.1, hij.1⟩

lemma homotopy (ω : Series n K) : d (H ω) + H (d ω) = ω - residue ω := by
  funext a S
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases h : ∃ i, a i ≠ 0
  · have ha : a ≠ 0 := fun h0 => by obtain ⟨i, hi⟩ := h; simp [h0] at hi
    simp only [residue, if_neg ha, sub_zero]
    let k := h.choose
    have hH (η : Series n K) (T : Finset (Fin n)) : H η a T = if k ∈ T then 0 else
        sign K k T / (a k : K) * η a (insert k T) := by
      rw [H_apply, contract, dif_pos h]
    have hk : a k ≠ 0 := h.choose_spec
    have hk' : (a k : K) ≠ 0 := by exact_mod_cast hk
    have diag : sign K k S / (a k : K) * (sign K k S * (a k : K) * ω a S) = ω a S := by
      field_simp
      linear_combination (ω a S) * sign_sq (K := K) k S
    rw [hH, d]
    by_cases hkS : k ∈ S
    · rw [if_pos hkS, add_zero, Finset.sum_eq_single_of_mem k hkS]
      · rw [hH, if_neg (by simp), Finset.insert_erase hkS]
        have e := sign_erase (K := K) (i := k) hkS
        simp only [lt_irrefl, if_false, one_mul] at e
        rw [← e, mul_left_comm, diag]
      · intro i hi hik
        rw [hH, if_pos (Finset.mem_erase.mpr ⟨Ne.symm hik, hkS⟩), mul_zero]
    · rw [if_neg hkS, d, Finset.sum_insert hkS, Finset.erase_insert hkS, sign_insert hkS (i := k)]
      simp only [lt_irrefl, if_false, one_mul]
      rw [mul_add, diag, Finset.mul_sum, add_left_comm, add_eq_left, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hjk : j ≠ k := fun e => hkS (e ▸ hj)
      rw [hH, if_neg (fun e => hkS (Finset.mem_of_mem_erase e)),
        Finset.erase_insert_of_ne (Ne.symm hjk), sign_insert hkS (i := j), sign_erase hj (i := k)]
      rcases lt_or_gt_of_ne hjk with hl | hl <;>
        simp only [if_pos hl, if_neg (not_lt_of_gt hl)] <;> ring
  · push Not at h
    have ha : a = 0 := funext h
    subst a
    simp [H_apply, contract, d, residue]

lemma res_d (ω : Series n K) : residue (d ω) = 0 := by
  funext a S
  simp [residue, d]

lemma d_res (ω : Series n K) : d (residue ω) = 0 := by
  funext a S
  by_cases ha : a = 0 <;> simp [d, residue, ha]

variable {U : Finset (Fin n)} {R r : ℝ} {p : ℕ} {ω : Series n K}

lemma cast_norm (z : ℤ) : ‖(z : K)‖ = (z.natAbs : ℝ) := by
  rw [norm_intCast_eq_abs_mul_norm_one, norm_one, mul_one, Int.abs_eq_natAbs]
  simp

lemma normal_H (hr : 1 ≤ r) (h : Normal r ω) : Normal r (H ω) := by
  have hr0 : 0 ≤ r := by linarith
  intro S
  refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_)
    (summable_sum (s := Finset.univ) (fun T _ => h T))
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [H_apply, contract]
  split_ifs with ha hS <;> try rw [norm_zero]; positivity
  · rw [norm_mul, norm_div, norm_sign, cast_norm]
    have h1 : (1 : ℝ) ≤ ((a ha.choose).natAbs : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr ha.choose_spec
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by linarith)).mpr h1)) ?_
    exact Finset.single_le_sum (f := fun T => ‖ω a T‖) (fun _ _ => norm_nonneg _) (mem_univ _)

lemma pow_bound {t : ℝ} (h0 : 0 < r) (h : r < t) :
    ∃ C : ℝ, ∀ m : ℕ, (m:ℝ) * r^m ≤ C * t^m := by
  have ht := h0.trans h
  have hq : ‖r / t‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one ht]
    exact h
  have hs := summable_pow_mul_geometric_of_norm_lt_one 1 hq
  simp only [pow_one] at hs
  refine ⟨∑' m : ℕ, (m:ℝ) * (r / t)^m, fun m => ?_⟩
  have hle := hs.le_tsum m (fun j _ => by positivity)
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)] at hle
  exact hle

lemma normal_d {t : ℝ} (h0 : 0 < r) (hlt : r < t) (h : Normal t ω) :
    Normal r (d ω) := by
  obtain ⟨C, hC⟩ := pow_bound h0 hlt
  intro S
  refine Summable.of_nonneg_of_le (fun a => by positivity) (fun a => ?_)
    (summable_sum (s := S) (fun i _ => (h (S.erase i)).mul_left C))
  refine le_trans (mul_le_mul_of_nonneg_right (norm_sum_le S
    (fun i => sign K i S * (a i : K) * ω a (S.erase i))) (by positivity)) ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [norm_mul, norm_mul, norm_sign, one_mul, cast_norm]
  have hi : (a i).natAbs ≤ weight a :=
    Finset.single_le_sum (f := fun j => (a j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  calc
    _ = ‖ω a (S.erase i)‖ * ((a i).natAbs * r ^ weight a) := by ring
    _ ≤ ‖ω a (S.erase i)‖ * (C * t ^ weight a) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)) (hC _)
    _ = _ := by ring

lemma analytic_d (h : Analytic U R p ω) : Analytic U R (p+1) (d ω) := by
  constructor
  · intro a S hne
    obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hai : a i ≠ 0 := by exact_mod_cast right_ne_zero_of_mul (left_ne_zero_of_mul hne')
    obtain ⟨hc, hv⟩ := h.1 a _ (right_ne_zero_of_mul hne')
    refine ⟨?_, fun j hj => ⟨(hv j hj).1, fun hjS => ?_⟩⟩
    · rw [← hc, Finset.card_erase_add_one hi]
    · by_cases hji : j = i
      · exact hji.symm ▸ hai
      · exact (hv j hj).2 (Finset.mem_erase.mpr ⟨hji, hjS⟩)
  · intro r hr hrR
    obtain ⟨t, ht, htR⟩ := exists_between hrR
    exact normal_d (by linarith) ht (h.2 t (by linarith) htR)

lemma analytic_H (h : Analytic U R p ω) : Analytic U R (p-1) (H ω) := by
  refine ⟨?_, fun r hr hrR => normal_H hr (h.2 r hr hrR)⟩
  intro a S hne
  rw [H_apply, contract] at hne
  split_ifs at hne with h1 h2
  · exact absurd rfl hne
  · obtain ⟨hc, hv⟩ := h.1 a _ (right_ne_zero_of_mul hne)
    refine ⟨?_, fun j hj => ⟨(hv j hj).1, fun hjS => (hv j hj).2 (Finset.mem_insert_of_mem hjS)⟩⟩
    rw [← hc, Finset.card_insert_of_notMem h2, Nat.add_sub_cancel]
  · exact absurd rfl hne

lemma dagger_res (h : Analytic U R p ω) : Dagger U R p (residue ω) := by
  refine ⟨R+1, by linarith, fun a S hne => ?_, fun r _ _ S => ?_⟩
  · by_cases ha : a = 0
    · subst a
      exact h.1 _ _ (by simpa [residue] using hne)
    · simp [residue, ha] at hne
  · apply summable_of_ne_finset_zero (s := {0})
    intro a ha
    simp at ha
    simp [residue, ha]

lemma restrict_dagger (h : Dagger U R p ω) : Analytic U R p ω := by
  obtain ⟨T, hT, hA⟩ := h
  exact ⟨hA.1, fun r hr hrR => hA.2 r hr (hrR.trans hT)⟩

lemma primitive (h : d ω = 0) : d (H ω) = ω - residue ω := by
  simpa only [h, map_zero, add_zero] using homotopy ω

end OMA_Helpers

open OMA_Helpers OMA.S_mo_490618 in
theorem OMA.solution : type_of% @OMA.S_mo_490618.main := by
  intro K _ n U
  refine ⟨fun ω η => ?_, fun c ω => ?_, fun ω => ⟨dd ω, res_d ω, d_res ω⟩,
    H, homotopy, fun _ _ hr h => normal_H hr h, ?_⟩
  · funext a S
    simp [d, Finset.sum_add_distrib, mul_add]
  · funext a S
    simp only [d, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · intro R _ p ω
    refine ⟨fun h => ⟨analytic_d h, analytic_H h, dagger_res h,
      fun h0 => ⟨H ω, analytic_H h, primitive h0⟩⟩, fun h => ?_⟩
    refine ⟨restrict_dagger h, ?_⟩
    obtain ⟨T, hT, hA⟩ := h
    have hH : Dagger U R (p-1) (H ω) := ⟨T, hT, analytic_H hA⟩
    have ex (h0 : d ω = 0) (hr : residue ω = 0) : ExactIn (Dagger U R (p-1)) ω :=
      ⟨H ω, hH, by rw [primitive h0, hr, sub_zero]⟩
    refine ⟨⟨T, hT, analytic_d hA⟩, hH, ⟨?_, ?_⟩, fun h0 => ⟨?_, ex h0⟩⟩
    · rintro ⟨η, _, hd⟩
      exact ex (hd ▸ dd η) (hd ▸ res_d η)
    · rintro ⟨η, hη, hd⟩
      exact ⟨η, restrict_dagger hη, hd⟩
    · rintro ⟨η, _, hd⟩
      exact hd ▸ res_d η
