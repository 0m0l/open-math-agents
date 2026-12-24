import OMAStatements.S_mo_415169
import Mathlib

namespace OMA_H_S
open OMA.S_mo_415169 Complex ArithmeticFunction
open scoped ArithmeticFunction.zeta

lemma mult (r : ℕ) : (divFunc r).IsMultiplicative := by
  unfold divFunc
  induction r with
  | zero => rw [pow_zero]; exact isMultiplicative_one
  | succ r ih => rw [pow_succ]; exact ih.mul isMultiplicative_zeta.natCast

lemma succ_apply (r n : ℕ) : divFunc (r+1) n = ∑ d ∈ n.divisors, divFunc r d := by
  unfold divFunc
  rw [pow_succ, coe_mul_zeta_apply]

lemma one_eq : divFunc 1 = (ζ : ArithmeticFunction ℂ) := by
  unfold divFunc; rw [pow_one]

lemma pp (r p k : ℕ) (hr : 1 ≤ r) (hp : p.Prime) :
    divFunc r (p ^ k) = ((Nat.choose (k + r - 1) (r - 1) : ℕ) : ℂ) := by
  induction r, hr using Nat.le_induction generalizing k with
  | base => simp [one_eq, natCoe_apply, zeta_apply, hp.ne_zero]
  | succ r hr ih =>
    rw [succ_apply, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [← Nat.cast_sum]
    congr 1
    have h : ∀ i, i + r - 1 = i + (r-1) := fun i => by omega
    simp_rw [h]
    rw [Nat.sum_range_add_choose]
    congr 1 <;> omega

lemma cnt (r n : ℕ) (hn : 1 ≤ n) : divFunc r n = ((Nat.finMulAntidiag r n).card : ℂ) := by
  induction r generalizing n with
  | zero =>
    have : (Nat.finMulAntidiag 0 n) = if n = 1 then {Fin.elim0} else ∅ := by
      ext f
      rw [Nat.mem_finMulAntidiag]
      split_ifs with h
      · subst h
        simp [Subsingleton.elim f Fin.elim0]
      · simp [Ne.symm h]
    rw [this]
    unfold divFunc
    rw [pow_zero, one_apply]
    split_ifs <;> simp
  | succ r ih =>
    rw [succ_apply]
    have key : (Nat.finMulAntidiag (r+1) n).card
        = ∑ d ∈ n.divisors, (Nat.finMulAntidiag r d).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun f => ∏ i : Fin r, f i.succ) (t := n.divisors)]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hdn := Nat.dvd_of_mem_divisors hd
        have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
        have hn0 : n ≠ 0 := by omega
        refine Finset.card_bij' (fun f _ => Fin.tail f) (fun g _ => Fin.cons (n/d) g) ?_ ?_ ?_ ?_
        · intro f hf
          rw [Finset.mem_filter] at hf
          rw [Nat.mem_finMulAntidiag]
          exact ⟨hf.2, hd0⟩
        · intro g hg
          rw [Nat.mem_finMulAntidiag] at hg
          rw [Finset.mem_filter, Nat.mem_finMulAntidiag]
          refine ⟨⟨?_, hn0⟩, ?_⟩
          · rw [Fin.prod_univ_succ]
            simp [hg.1, Nat.div_mul_cancel hdn]
          · simpa using hg.1
        · intro f hf
          rw [Finset.mem_filter, Nat.mem_finMulAntidiag] at hf
          have h1 := hf.1.1
          rw [Fin.prod_univ_succ, hf.2] at h1
          have : n / d = f 0 := by
            rw [← h1, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd0)]
          simp only [this]
          exact Fin.cons_self_tail f
        · intro g _
          exact Fin.tail_cons (α := fun _ => ℕ) _ _
      · intro f hf
        rw [Finset.mem_coe, Nat.mem_finMulAntidiag] at hf
        rw [Finset.mem_coe, Nat.mem_divisors]
        refine ⟨?_, hf.2⟩
        rw [← hf.1, Fin.prod_univ_succ]
        exact dvd_mul_left _ _
    rw [key, Nat.cast_sum]
    exact Finset.sum_congr rfl fun d hd => ih d (Nat.pos_of_mem_divisors hd)

lemma cnt2 (r n : ℕ) (hn : 1 ≤ n) : divFunc r n = ((Finset.univ.filter fun t : Fin r → Fin (n + 1) ↦
          (∏ i : Fin r, (t i).val) = n).card : ℂ) := by
  rw [cnt r n hn]
  congr 1
  symm
  refine Finset.card_bij (fun t _ i => (t i).val) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht
    rw [Nat.mem_finMulAntidiag]
    exact ⟨ht.2, by omega⟩
  · intro a _ b _ h
    funext i
    exact Fin.ext (congrFun h i)
  · intro f hf
    rw [Nat.mem_finMulAntidiag] at hf
    have hle : ∀ i, f i < n + 1 := fun i => by
      have : f i ∣ n := hf.1 ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i)
      have := Nat.le_of_dvd (by omega) this
      omega
    refine ⟨fun i => ⟨f i, hle i⟩, ?_, rfl⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hf.1⟩

lemma ls (r : ℕ) (hr : 1 ≤ r) (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ divFunc r n) s ∧
      LSeries (fun n ↦ divFunc r n) s = riemannZeta s ^ r := by
  have hz : LSeriesSummable (fun n ↦ (ζ : ArithmeticFunction ℂ) n) s := by
    simpa [natCoe_apply] using LSeriesSummable_zeta_iff.2 hs
  have hz2 : LSeries (fun n ↦ (ζ : ArithmeticFunction ℂ) n) s = riemannZeta s := by
    simpa [natCoe_apply] using LSeries_zeta_eq_riemannZeta hs
  induction r, hr using Nat.le_induction with
  | base => rw [one_eq, pow_one]; exact ⟨hz, hz2⟩
  | succ r hr ih =>
    have e : divFunc (r+1) = divFunc r * (ζ : ArithmeticFunction ℂ) := by
      unfold divFunc; rw [pow_succ]
    rw [e, pow_succ, ← ih.2, ← hz2]
    exact ⟨ArithmeticFunction.LSeriesSummable_mul ih.1 hz, ArithmeticFunction.LSeries_mul' ih.1 hz⟩

lemma fe (s : ℂ) (h : ∀ k : ℤ, s ≠ k) : riemannZeta (1 - s) = voronoiChi s * riemannZeta s := by
  rw [riemannZeta_one_sub (fun n => by simpa using h (-n)) (by simpa using h 1)]
  unfold voronoiChi
  have h1 : ((2:ℂ) * (Real.pi:ℂ)) ^ (-s) = (2:ℂ)^(-s) * (Real.pi:ℂ)^(-s) := by
    exact_mod_cast mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 2) Real.pi_pos.le (-s)
  have h2 : (2:ℂ)^(1-s) = 2 * (2:ℂ)^(-s) := by
    rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one]
  rw [h1, h2]; ring

lemma rec1 (s : ℂ) (h : ∀ k : ℤ, s ≠ k) : voronoiChi s * voronoiChi (1 - s) = 1 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsin : Complex.sin (Real.pi * s) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h0
    apply h k
    apply mul_left_cancel₀ hpi
    rw [hk, mul_comm]
  unfold voronoiChi
  have h2 : (2:ℂ)^(1-s) * (2:ℂ)^(1-(1-s)) = 2 := by
    rw [← cpow_add _ _ two_ne_zero]; ring_nf; rw [cpow_one]
  have h3 : (Real.pi:ℂ)^(-s) * (Real.pi:ℂ)^(-(1-s)) = (Real.pi:ℂ)⁻¹ := by
    rw [← cpow_add _ _ hpi]; ring_nf; rw [cpow_neg_one]
  have h4 : Complex.cos (Real.pi * s / 2) * Complex.cos (Real.pi * (1-s) / 2)
      = Complex.sin (Real.pi * s) / 2 := by
    have : (Real.pi:ℂ) * (1-s) / 2 = Real.pi / 2 - Real.pi * s / 2 := by ring
    rw [this, Complex.cos_pi_div_two_sub]
    have : (Real.pi:ℂ) * s = 2 * (Real.pi * s / 2) := by ring
    conv_rhs => rw [this, Complex.sin_two_mul]
    ring
  have h5 := Complex.Gamma_mul_Gamma_one_sub s
  calc _ = ((2:ℂ)^(1-s) * (2:ℂ)^(1-(1-s))) * ((Real.pi:ℂ)^(-s) * (Real.pi:ℂ)^(-(1-s)))
          * (Complex.cos (Real.pi * s / 2) * Complex.cos (Real.pi * (1-s) / 2))
          * (Complex.Gamma s * Complex.Gamma (1-s)) := by ring
    _ = 1 := by
      rw [h2, h3, h4, h5]; field_simp

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_415169.main := by
  open OMA_H_S OMA.S_mo_415169 in
  refine ⟨⟨mult, pp, fun r n _ hn => cnt2 r n hn, fun p hp => ?_⟩, ls, fun s h => ?_, fun s h => ?_, fun r => ?_⟩
  · refine ⟨(OMA_H_S.mult 3).map_one, ?_, ?_, ?_⟩
    · have := OMA_H_S.pp 3 p 1 (by norm_num) hp
      rw [pow_one] at this
      rw [this]; norm_num [Nat.choose]
    · rw [OMA_H_S.pp 3 p 2 (by norm_num) hp]; norm_num [Nat.choose]
    · have := OMA_H_S.pp 4 p 1 (by norm_num) hp
      rw [pow_one] at this
      rw [this]; norm_num [Nat.choose]
  · refine ⟨OMA_H_S.fe s h, fun n => ?_⟩
    rw [OMA_H_S.fe s h, mul_pow]
  · refine ⟨OMA_H_S.rec1 s h, fun n => ?_⟩
    rw [← mul_pow, OMA_H_S.rec1 s h, one_pow]
  · have := riemannZeta_residue_one.pow r
    simpa [mul_pow] using this
