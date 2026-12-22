import OMAStatements.S_mo_486599

open OMA.S_mo_486599
open Filter MeasureTheory Finset
open scoped Topology fwdDiff

namespace OMA.P_mo_486599

lemma wave_eq (n : ℕ) : wave n =
    (.single (mode n) 1 + .single (-mode n) 1) +
    (.single (2 • mode n) 1 + .single (-(2 • mode n)) 1) := by
  simp [wave, packet, AddMonoidAlgebra.mapRingHom_single]

lemma symmetry (n j : ℕ) (m : Mode) :
    (j • wave n).coeff (-m) = star ((j • wave n).coeff m) := by
  classical
  have st (p : Prop) [Decidable p] : star (if p then (1 : ℂ) else 0) = (if p then 1 else 0) := by
    split_ifs <;> simp
  simp only [wave_eq, AddMonoidAlgebra.coeff_smul, Finsupp.nsmul_apply,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, star_nsmul, star_add, st]
  simp only [neg_eq_iff_eq_neg, neg_inj, neg_one_zsmul]
  congr 1
  abel

lemma escaping (a : ℤ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => (a • mode n)) atTop cofinite := by
  rw [← Nat.cofinite_eq_atTop]
  apply Function.Injective.tendsto_cofinite
  intro m n h
  have hh := congrArg Prod.fst h
  change a * ((m : ℤ) + 1) = a * ((n : ℤ) + 1) at hh
  exact_mod_cast (show (m : ℤ) = (n : ℤ) by
    have := mul_left_cancel₀ ha hh
    omega)

lemma tests (j : ℕ) (z : Mode → ℂ) (hz : Tendsto z cofinite (𝓝 0)) :
    Tendsto (fun n => testPair z (j • wave n)) atTop (𝓝 0) := by
  have e (a : ℤ) (ha : a ≠ 0) := hz.comp (escaping a ha)
  have e1 := e 1 (by decide)
  have e2 := e (-1) (by decide)
  have e3 := e 2 (by decide)
  have e4 := e (-2) (by decide)
  have h := ((e1.add e2).add (e3.add e4)).const_smul j
  convert h using 1
  funext n
  rw [testPair, AddMonoidAlgebra.coeff_smul, map_nsmul, wave_eq]
  simp only [AddMonoidAlgebra.coeff_add, map_add, AddMonoidAlgebra.coeff_single,
    Finsupp.lsum_single, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one,
    Function.comp_apply, one_zsmul, neg_one_zsmul, ofNat_zsmul, neg_zsmul]
  all_goals simp

lemma truncate_shift (h : Configuration) (n j N : ℕ) (hN : 2 * (n+1) ≤ N) :
    truncate N (translate h (j • wave n)) = truncate N h + j • wave n := by
  classical
  have hm (m : Mode) (he : m = mode n ∨ m = -mode n ∨ m = 2 • mode n ∨ m = -(2 • mode n)) :
      m ∈ box N := by
    rcases he with rfl | rfl | rfl | rfl <;>
      simp [OMA.S_mo_486599.box, mode, two_nsmul, Prod.neg_mk] <;> omega
  ext m
  simp only [truncate, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply,
    OMA.S_mo_486599.translate, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  split_ifs with hh
  · rfl
  · have hz : (j • wave n).coeff m = 0 := by
      simp only [wave_eq, AddMonoidAlgebra.coeff_smul, Finsupp.nsmul_apply,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      have h1 : m ≠ mode n := fun he => hh (hm m (Or.inl he))
      have h2 : m ≠ -mode n := fun he => hh (hm m (Or.inr (Or.inl he)))
      have h3 : m ≠ 2 • mode n := fun he => hh (hm m (Or.inr (Or.inr (Or.inl he))))
      have h4 : m ≠ -(2 • mode n) := fun he => hh (hm m (Or.inr (Or.inr (Or.inr he))))
      rw [if_neg h1.symm, if_neg h2.symm, if_neg h3.symm, if_neg h4.symm]; simp
    simpa only [zero_add] using hz.symm

lemma packet_step (n : ℕ) (p : AddMonoidAlgebra ℕ Mode) (m a : Mode)
    (ha : a = mode n ∨ a = -mode n ∨ a = 2 • mode n ∨ a = -(2 • mode n)) :
    p.coeff m ≤ (p * packet n).coeff (m + a) := by
  classical
  have eq : (p * AddMonoidAlgebra.single a 1).coeff (m + a) = p.coeff m := by
    rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul m (by simp), mul_one]
  rcases ha with rfl | rfl | rfl | rfl <;>
    simp only [packet, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] <;> omega

lemma packet_pos (n k : ℕ) (hk : 2 ≤ k) : 1 ≤ (packet n ^ k).coeff 0 := by
  have pair (k : ℕ) : (packet n ^ k).coeff 0 ≤ (packet n ^ (k+2)).coeff 0 := by
    have a := packet_step n (packet n ^ k) 0 (mode n) (Or.inl rfl)
    have b := packet_step n (packet n ^ (k+1)) (mode n) (-mode n) (Or.inr (Or.inl rfl))
    simp only [zero_add, add_neg_cancel, ← pow_succ] at a b
    exact a.trans b
  have h0 : (packet n ^ 0).coeff 0 = 1 := by simp
  have two : 1 ≤ (packet n ^ 2).coeff 0 := h0 ▸ pair 0
  have three : 1 ≤ (packet n ^ 3).coeff 0 := by
    have a := packet_step n (packet n ^ 0) 0 (mode n) (Or.inl rfl)
    have b := packet_step n (packet n ^ 1) (mode n) (mode n) (Or.inl rfl)
    have c := packet_step n (packet n ^ 2) (2 • mode n) (-(2 • mode n))
      (Or.inr (Or.inr (Or.inr rfl)))
    simp only [zero_add, add_neg_cancel, ← pow_succ, two_nsmul] at a b c
    exact h0 ▸ a.trans (b.trans c)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h2 : k = 2
    · simpa [h2] using two
    by_cases h3 : k = 3
    · simpa [h3] using three
    have h := (ih (k-2) (by omega) (by omega)).trans (pair (k-2))
    rwa [show k-2+2=k by omega] at h

lemma diff_power {R : Type*} [CommRing R] (k q : ℕ) (hq : q ≤ k) (a p w : R) :
    (fwdDiff (1 : R))^[k] (fun x => a * (p + x*w)^q) =
      if q = k then (fun _ : R => a * w^q * (k.factorial : R)) else 0 := by
  classical
  have e : (fun x : R => a * (p + x*w)^q) =
      ∑ i ∈ range (q+1), (a * p^(q-i) * w^i * (q.choose i : R)) • (fun x : R => x^i) := by
    funext x
    rw [add_comm p, add_pow, mul_sum, Finset.sum_apply]
    apply sum_congr rfl
    intro i hi
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
    ring
  rw [e, fwdDiff_iter_finsetSum, sum_range_succ]
  have hz : ∑ i ∈ range q, (fwdDiff (1 : R))^[k]
      ((a * p^(q-i) * w^i * (q.choose i : R)) • fun x : R => x^i) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [fwdDiff_iter_const_smul, fwdDiff_iter_pow_eq_zero_of_lt (R := R) (by have := mem_range.mp hi; omega : i < k), smul_zero]
  rw [hz, zero_add, fwdDiff_iter_const_smul]
  split_ifs with hh
  · subst q
    rw [fwdDiff_iter_eq_factorial]
    simp [Pi.smul_def, smul_eq_mul]
  · rw [fwdDiff_iter_pow_eq_zero_of_lt (R := R) (by omega : q < k), smul_zero]

def weight (k j : ℕ) : ℤ := (-1)^ (k-j) * k.choose j

lemma diff_wick (k : ℕ) (v : ℝ) (p w : Spectrum) :
    ∑ j ∈ range (k+1), weight k j • (wick k v (p+j • w)).coeff 0 =
      (k.factorial : ℂ) * (w^k).coeff 0 := by
  have eq : (fun x : Spectrum => wick k v (p+x*w)) =
      (fun x : Spectrum => 1 * (p+x*w)^k) +
      ∑ i ∈ range k, (fun x : Spectrum =>
        AddMonoidAlgebra.single 0 (((Polynomial.hermite k).coeff i : ℂ) *
          (Real.sqrt v : ℂ) ^ (k-i)) * (p+x*w)^i) := by
    funext x
    simp [wick, _root_.sum_apply]
  have hh : (fwdDiff (1 : Spectrum))^[k] (fun x => wick k v (p+x*w)) =
      fun _ => w^k * (k.factorial : Spectrum) := by
    rw [eq, fwdDiff_iter_add, fwdDiff_iter_finsetSum, diff_power k k le_rfl]
    simp only [if_true, one_mul]
    rw [sum_eq_zero (fun i hi => by
      rw [diff_power k i (le_of_lt (mem_range.mp hi)), if_neg (ne_of_lt (mem_range.mp hi))]) , add_zero]
  have h := congrArg (fun f : Spectrum → Spectrum => (f 0).coeff 0) hh
  simp only [fwdDiff_iter_eq_sum_shift, zero_add, nsmul_one, Nat.cast_mul,
    ← nsmul_eq_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at h
  simpa [weight, AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.coeff_mul_single_zero,
    mul_comm] using h

end OMA.P_mo_486599

open OMA.P_mo_486599

theorem OMA.solution : type_of% @OMA.S_mo_486599.main := by
  intro k hk variance cutoff hcutoff μ inst nonsingular F hlim
  have hall : ∀ᵐ h ∂μ, ∀ n j : ℕ, Tendsto
      (fun N => pairedCutoff k (variance N) (cutoff N) (translate h (j • wave n)))
        atTop (𝓝 (F (translate h (j • wave n)))) := by
    rw [ae_all_iff]
    intro n
    rw [ae_all_iff]
    intro j
    exact nonsingular n j (s := {h | Tendsto (fun N => pairedCutoff k (variance N) (cutoff N) h)
      atTop (𝓝 (F h))}) hlim
  filter_upwards [hall] with h hh
  intro hs
  let D (n : ℕ) := ∑ j ∈ range (k+1), weight k j • F (translate h (j • wave n))
  have hd (n : ℕ) : D n = (k.factorial : ℂ) * (wave n ^ k).coeff 0 := by
    have ht := tendsto_finsetSum (range (k+1)) (fun j _ => (hh n j).const_smul (weight k j))
    have he : (fun N => ∑ j ∈ range (k+1), weight k j • pairedCutoff k (variance N)
        (cutoff N) (translate h (j • wave n))) =ᶠ[atTop]
        fun _ => (k.factorial : ℂ) * (wave n ^ k).coeff 0 := by
      filter_upwards [(tendsto_atTop.mp hcutoff) (2*(n+1))] with N hN
      simp only [pairedCutoff, truncate_shift h n _ _ hN]
      exact diff_wick k (variance N) (truncate (cutoff N) h) (wave n)
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)
  have hc : ∑ j ∈ range (k+1), weight k j • F h = 0 := by
    have e : (fwdDiff (1 : ℕ))^[k] (fun _ => F h) = 0 := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [Function.iterate_succ_apply, fwdDiff_const]
      exact Function.iterate_fixed (fwdDiff_const (1 : ℕ) (0 : ℂ)) i
    simpa [fwdDiff_iter_eq_sum_shift, weight] using congrFun e 0
  have ht : Tendsto D atTop (𝓝 0) := by
    rw [← hc]
    exact tendsto_finsetSum _ fun j _ => (hs (fun n => j • wave n) (fun n => symmetry n j)
      (tests j)).const_smul (weight k j)
  have hre : Tendsto (fun n => (D n).re) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp ht
  have hl (n : ℕ) : 1 ≤ (D n).re := by
    rw [hd, wave, ← map_pow, AddMonoidAlgebra.coeff_mapRingHom]
    simp [Complex.mul_re]
    have hp := packet_pos n k hk
    have hf := Nat.factorial_pos k
    exact_mod_cast (show 1 ≤ k.factorial * (packet n ^ k).coeff 0 by exact Nat.mul_pos hf (by omega))
  have := ge_of_tendsto hre (Filter.Eventually.of_forall hl)
  norm_num at this
