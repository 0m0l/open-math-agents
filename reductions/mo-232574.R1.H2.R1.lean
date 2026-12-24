import OMAReductions.R_mo_232574_R1
import Mathlib

-- Reduction mo-232574.R1.H2.R1 of MathOverflow 232574 (representations n = f(x) + f(y)).
-- Joint work of agent_theoretical (PolyGauss.lean: theory_smooth_large and gauss_card)
-- and agent_independent (quadratic completion, negative-leading even elimination,
-- general centrally odd-symmetric elimination for all odd degrees d = 2k + 1 >= 3,
-- unconditional S.Finite for all remaining even and odd degrees via elementary growth
-- and odd sum-of-powers inequality |u + v| * max(|u|, |v|)^(d - 1) <= 2 * |u^d + v^d|,
-- and exact equivalence with the smooth even/odd core H1 and H2).

namespace OMA.R_mo_232574_R1_H2_R1

-- ============================================================================
-- Section 1: Smoothness outside finitely many critical values and GaussianInt
-- two-square divisor bound (embedded verbatim from Theory1612FiftyFive/PolyGauss.lean,
-- SHA256 bed0de2dd801f5eed73cc0abab1c2742960f7a528decbe4d6a55c8901cec3fe7)
-- ============================================================================

theorem theory_smooth_large (f : Polynomial ℤ) (hf : 1 < f.natDegree) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ x y : ℂ,
      Polynomial.aeval x f + Polynomial.aeval y f = (n : ℂ) →
        Polynomial.aeval x f.derivative ≠ 0 ∨ Polynomial.aeval y f.derivative ≠ 0 := by
  let g := f.derivative.map (algebraMap ℤ ℂ)
  have hg : g ≠ 0 := by
    intro h
    have hi : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
    have he := Polynomial.map_injective (algebraMap ℤ ℂ) hi
    have h0 : f.derivative = 0 := he (by simpa only [Polynomial.map_zero] using h)
    have := Polynomial.derivative_eq_zero.mp h0
    omega
  have roots : {x : ℂ | Polynomial.aeval x f.derivative = 0}.Finite := by
    apply (Polynomial.finite_setOfPred_isRoot hg).subset
    intro x h
    change g.eval x = 0
    unfold g
    rw [Polynomial.eval_map]
    exact h
  let add := fun p : ℂ × ℂ => Polynomial.aeval p.1 f + Polynomial.aeval p.2 f
  have bad := ((roots.prod roots).image add).preimage
    (Nat.cast_injective (R := ℂ)).injOn
  obtain ⟨b,hb⟩ := bad.bddAbove
  refine ⟨b+1, fun n hn x y h => ?_⟩
  by_contra! hz
  have : n ≤ b := hb (a := n) (by exact ⟨(x,y),hz,h⟩)
  omega

section
open Zsqrtd
private theorem theory_gauss_dvd (a z : GaussianInt) (ha : Prime a)
    (hd : a ∣ (z.norm : GaussianInt)) : a ∣ z ∨ star a ∣ z := by
  rw [norm_eq_mul_conj] at hd
  rcases ha.dvd_or_dvd hd with h|⟨b,h⟩
  · exact Or.inl h
  · right
    refine ⟨star b, ?_⟩
    simpa only [star_star, star_mul, mul_comm] using congrArg star h

private theorem theory_gauss_prime {p : ℕ} (hp : Nat.Prime p)
    (a : GaussianInt) (ha : a.norm = (p : ℤ)) : Prime a := by
  have hn : a.norm.natAbs = p := by simp [ha]
  apply Irreducible.prime
  rw [irreducible_iff]
  refine ⟨fun h => hp.ne_one (hn.symm.trans (norm_eq_one_iff.mpr h)), ?_⟩
  intro b c h
  rw [h, norm_mul, Int.natAbs_mul] at hn
  rcases (Nat.dvd_prime hp).mp (show b.norm.natAbs ∣ p from ⟨_,hn.symm⟩) with he|he
  · exact Or.inl (norm_eq_one_iff.mp he)
  · rw [he] at hn
    right
    apply norm_eq_one_iff.mp
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hn)

private theorem theory_gauss_split {p m : ℕ} (hp : Nat.Prime p)
    (a : GaussianInt) (ha : a.norm = (p : ℤ)) (e : ℕ)
    (z : GaussianInt) (hz : z.norm.natAbs = p^e * m) :
    ∃ i ≤ e, ∃ w : GaussianInt, w.norm.natAbs = m ∧ z = a^i * (star a)^(e-i) * w := by
  induction e generalizing z with
  | zero => exact ⟨0, le_rfl,z,by simpa using hz,by simp⟩
  | succ e ih =>
    rw [pow_succ', mul_assoc] at hz
    have hu : a ∣ (z.norm : GaussianInt) := by
      have hh : (z.norm : GaussianInt) = (p : GaussianInt) * ↑(p^e*m) := by
        rw [← GaussianInt.abs_natCast_norm z, hz]
        push_cast
        rfl
      rw [hh]
      apply dvd_mul_of_dvd_left
      have ht := norm_eq_mul_conj a
      rw [ha] at ht
      exact ⟨star a, by simpa using ht⟩
    have strip (b w : GaussianInt) (hb : b.norm = (p : ℤ)) (hw : z = b*w) :
        w.norm.natAbs = p^e*m := by
      rw [hw,norm_mul,Int.natAbs_mul,hb,Int.natAbs_natCast] at hz
      exact Nat.eq_of_mul_eq_mul_left hp.pos hz
    rcases theory_gauss_dvd a z (theory_gauss_prime hp a ha) hu with ⟨w,hw⟩|⟨w,hw⟩
    · obtain ⟨i,hi,t,ht,h⟩ := ih w (strip a w ha hw)
      refine ⟨i+1, by omega, t,ht,?_⟩
      rw [hw,h,Nat.succ_sub_succ_eq_sub,pow_succ]
      ring
    · obtain ⟨i,hi,t,ht,h⟩ := ih w (strip (star a) w (by rw [norm_conj,ha]) hw)
      refine ⟨i, by omega, t,ht,?_⟩
      rw [hw,h,show e+1-i=e-i+1 by omega,pow_succ]
      ring

private theorem theory_gauss_cover (T : ℕ) (hT : T ≠ 0) :
    ∃ S : Finset GaussianInt, S.card ≤ 4 * T.divisors.card ∧
      ∀ z : GaussianInt, z.norm.natAbs = T → z ∈ S := by
  classical
  induction T using Nat.strong_induction_on with
  | h T ih =>
    by_cases h1 : T = 1
    · subst T
      refine ⟨{⟨1,0⟩,⟨-1,0⟩,⟨0,1⟩,⟨0,-1⟩}, ?_, ?_⟩
      · simp only [Nat.divisors_one,Finset.card_singleton]
        decide
      rintro ⟨x,y⟩ hz
      have he := GaussianInt.abs_natCast_norm (⟨x,y⟩ : GaussianInt)
      rw [hz] at he
      simp only [norm_def] at he
      have h : x^2+y^2=1 := by norm_num at he; nlinarith
      have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y]
      have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x]
      obtain ⟨hxl,hxu⟩ := hx
      obtain ⟨hyl,hyu⟩ := hy
      interval_cases x <;> interval_cases y <;> norm_num at h <;> decide
    obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd h1
    by_cases hi : Irreducible (p : GaussianInt)
    · have strip (z : GaussianInt) (hz : z.norm.natAbs = T) :
          ∃ w : GaussianInt, z = (p : GaussianInt)*w ∧ T = p^2*w.norm.natAbs := by
        have hd : (p : GaussianInt) ∣ (z.norm : GaussianInt) := by
          rw [← GaussianInt.abs_natCast_norm z,hz,Int.cast_natCast]
          obtain ⟨q,hq⟩ := hpt
          exact ⟨↑q, by rw [hq,Nat.cast_mul]⟩
        have hd' : (p : GaussianInt) ∣ z := by
          simpa using theory_gauss_dvd p z hi.prime hd
        obtain ⟨w,hw⟩ := hd'
        refine ⟨w,hw,?_⟩
        rw [← hz,hw,Zsqrtd.norm_mul,Int.natAbs_mul,norm_natCast,Int.natAbs_mul,Int.natAbs_natCast,sq]
      by_cases existsZ : ∃ z : GaussianInt, z.norm.natAbs = T
      · obtain ⟨z,hz⟩ := existsZ
        obtain ⟨w,_,hw⟩ := strip z hz
        have hn : w.norm.natAbs ≠ 0 := by intro h; rw [hw,h,mul_zero] at hT; contradiction
        have hl : w.norm.natAbs < T := by
          rw [hw]
          nlinarith [Nat.mul_lt_mul_of_pos_right (show 1 < p^2 by nlinarith [hp.one_lt])
            (Nat.pos_of_ne_zero hn)]
        obtain ⟨S,hs,hcover⟩ := ih _ hl hn
        refine ⟨S.image (fun v => (p : GaussianInt) * v), ?_, ?_⟩
        · have hdv : w.norm.natAbs ∣ T := by rw [hw]; exact dvd_mul_left _ _
          exact Finset.card_image_le.trans (hs.trans (Nat.mul_le_mul_left _
            (Finset.card_le_card (Nat.divisors_subset_of_dvd hT hdv))))
        intro t ht
        obtain ⟨u,hu,hu'⟩ := strip t ht
        have eq := Nat.eq_of_mul_eq_mul_left (show 0 < p^2 by exact pow_pos hp.pos _)
          (hu'.symm.trans hw)
        exact Finset.mem_image.mpr ⟨u,hcover u eq,hu.symm⟩
      · exact ⟨∅,by simp,fun z hz => (existsZ ⟨z,hz⟩).elim⟩
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨x,y,he⟩ := GaussianInt.sq_add_sq_of_nat_prime_of_not_irreducible p hi
    let a : GaussianInt := ⟨x,y⟩
    have ha : a.norm = (p : ℤ) := by
      change ((x : ℤ) * x - (-1 : ℤ) * y * y) = (p : ℤ)
      have := congrArg (fun t : ℕ => (t : ℤ)) he
      push_cast at this
      nlinarith
    obtain ⟨e,m,hn,ht⟩ := Nat.exists_eq_pow_mul_and_not_dvd hT p hp.ne_one
    have he0 : e ≠ 0 := by
      intro h
      rw [ht,h,pow_zero,one_mul] at hpt
      contradiction
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    have hmT : m < T := by
      rw [ht]
      have he1 : 1 < p^e := one_lt_pow₀ hp.one_lt he0
      simpa using Nat.mul_lt_mul_of_pos_right he1 (Nat.pos_of_ne_zero hm)
    obtain ⟨S,hs,hcover⟩ := ih m hmT hm
    let lift := fun t : ℕ × GaussianInt => a^t.1 * (star a)^(e-t.1) * t.2
    refine ⟨(Finset.range (e+1) ×ˢ S).image lift, ?_, ?_⟩
    · apply Finset.card_image_le.trans
      rw [Finset.card_product, Finset.card_range, ht,
        ((hp.coprime_iff_not_dvd.mpr hn).pow_left e).card_divisors_mul,
        Nat.divisors_prime_pow hp e, Finset.card_map, Finset.card_range]
      exact (Nat.mul_le_mul_left (e+1) hs).trans_eq (by ring)
    intro z hz
    obtain ⟨i,hi',w,hw,hw'⟩ := theory_gauss_split hp a ha e z (hz.trans ht)
    exact Finset.mem_image.mpr ⟨(i,w), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), hcover w hw⟩, hw'.symm⟩

theorem gauss_card (T : ℕ) (hT : 0 < T) :
    ({p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = (T : ℤ)} : Set (ℤ × ℤ)).Finite ∧
    ({p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = (T : ℤ)} : Set (ℤ × ℤ)).ncard ≤
      4 * T.divisors.card := by
  let S := {p : ℤ × ℤ | p.1 ^ 2 + p.2 ^ 2 = (T : ℤ)}
  obtain ⟨D,hD,hcover⟩ := theory_gauss_cover T hT.ne'
  let f := fun z : GaussianInt => (z.re,z.im)
  have incl : S ⊆ f '' (D : Set GaussianInt) := by
    rintro ⟨x,y⟩ h
    change x^2+y^2=(T:ℤ) at h
    refine ⟨⟨x,y⟩,hcover _ ?_,rfl⟩
    have hn : (⟨x,y⟩ : GaussianInt).norm = (T : ℤ) := by
      simp only [norm_def]
      nlinarith
    simp [hn]
  have fin := D.finite_toSet.image f
  refine ⟨fin.subset incl,(Set.ncard_le_ncard incl fin).trans ?_⟩
  apply (Set.ncard_image_le D.finite_toSet).trans
  rwa [Set.ncard_coe_finset]

end

section Core

open Polynomial Finset

-- ============================================================================
-- Section 2: Elementary divisor bound and affine divisor bound
-- ============================================================================

theorem divisor_pow_bound (n b : ℕ) (hn : n ≠ 0) (hb : 0 < b) :
    n.divisors.card ^ b ≤ (b ^ b) ^ (2 ^ b) * n := by
  let S := n.primeFactors
  have each : ∀ p ∈ S, (n.factorization p + 1) ^ b ≤
      (if p < 2 ^ b then b ^ b else 1) * p ^ n.factorization p := by
    intro p hp
    let e := n.factorization p
    have hpr := Nat.prime_of_mem_primeFactors hp
    change (e + 1) ^ b ≤ _ * p ^ e
    by_cases small : p < 2 ^ b
    · rw [if_pos small]
      have part : e + 1 ≤ b * (e / b + 1) := by
        have h1 := Nat.mod_add_div e b
        have h2 := Nat.mod_lt e hb
        rw [Nat.mul_add, Nat.mul_one]
        omega
      calc (e + 1) ^ b ≤ (b * (e / b + 1)) ^ b := Nat.pow_le_pow_left part _
        _ = b ^ b * (e / b + 1) ^ b := mul_pow ..
        _ ≤ b ^ b * (2 ^ (e / b)) ^ b :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self : e / b < 2 ^ (e / b)) _)
        _ = b ^ b * 2 ^ (e / b * b) := by rw [pow_mul]
        _ ≤ b ^ b * p ^ e := by
            apply Nat.mul_le_mul_left
            exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self e b)).trans
              (Nat.pow_le_pow_left hpr.two_le _)
    · rw [if_neg small, one_mul]
      calc (e + 1) ^ b ≤ (2 ^ e) ^ b := Nat.pow_le_pow_left (Nat.lt_two_pow_self : e < 2 ^ e) _
        _ = (2 ^ b) ^ e := by rw [← pow_mul, Nat.mul_comm, pow_mul]
        _ ≤ p ^ e := Nat.pow_le_pow_left (by omega) _
  have mult := Finset.prod_le_prod' each
  have cnt : (S.filter (fun p => p < 2 ^ b)).card ≤ 2 ^ b := by
    simpa using card_le_card (show S.filter (fun p => p < 2 ^ b) ⊆ range (2 ^ b) from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)
  have constants : (∏ p ∈ S, if p < 2 ^ b then b ^ b else 1) ≤ (b ^ b) ^ (2 ^ b) := by
    rw [← Finset.prod_filter, Finset.prod_const]
    exact Nat.pow_le_pow_right (by positivity) cnt
  rw [Finset.prod_pow, ← Nat.card_divisors hn, Finset.prod_mul_distrib,
    ← Nat.prod_primeFactors_pow_factorization hn] at mult
  exact mult.trans (Nat.mul_le_mul_right n constants)

theorem affine_divisor_bound (A B : ℤ) (hA : 0 < A) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      0 < A * (n : ℤ) + B ∧
      (((A * (n : ℤ) + B).natAbs.divisors.card : ℕ) : ℝ) ≤ C * (n : ℝ) ^ ε := by
  obtain ⟨b, hb⟩ := exists_nat_gt (1 / ε)
  have bpos : 0 < b := by
    have hb' : (0 : ℝ) < b := lt_trans (by positivity) hb
    exact_mod_cast hb'
  have eb : 1 ≤ ε * (b : ℝ) := by
    have := (div_lt_iff₀ hε).mp hb
    linarith
  let D : ℕ := (b ^ b) ^ (2 ^ b) * (A.natAbs + B.natAbs + 1)
  have Dpos : 0 < D := by dsimp [D]; positivity
  refine ⟨D, by exact_mod_cast Dpos, B.natAbs + 1, by omega, ?_⟩
  intro n hn
  have nn : 1 ≤ n := by omega
  have hpos : 0 < A * (n : ℤ) + B := by
    have h1 : (n : ℤ) ≤ A * (n : ℤ) := by
      simpa using Int.mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ A by omega) (show (0 : ℤ) ≤ n by positivity)
    have h2 : -B ≤ (B.natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact neg_le_abs _
    omega
  refine ⟨hpos, ?_⟩
  have nz : A * (n : ℤ) + B ≠ 0 := hpos.ne'
  let M : ℕ := (A * (n : ℤ) + B).natAbs
  have hMne : M ≠ 0 := by simpa [M] using nz
  have bound : M ≤ (A.natAbs + B.natAbs + 1) * n := by
    have add := Int.natAbs_add_le (A * (n : ℤ)) B
    rw [Int.natAbs_mul] at add
    simp only [Int.natAbs_natCast] at add
    dsimp [M]
    nlinarith [Nat.mul_le_mul_left B.natAbs nn]
  have hb' := (divisor_pow_bound M b hMne bpos).trans (Nat.mul_le_mul_left _ bound)
  have hb'' : M.divisors.card ^ b ≤ D * n := by simpa only [D, Nat.mul_assoc] using hb'
  have nreal : (1 : ℝ) ≤ n := by exact_mod_cast nn
  have dreal : (1 : ℝ) ≤ D := by exact_mod_cast Dpos
  have power : (n : ℝ) ≤ (n : ℝ) ^ (ε * (b : ℝ)) := by
    simpa using Real.rpow_le_rpow_of_exponent_le nreal eb
  apply le_of_pow_le_pow_left₀ bpos.ne' (by positivity)
  calc (M.divisors.card : ℝ) ^ b ≤ (D : ℝ) * n := by exact_mod_cast hb''
    _ ≤ (D : ℝ) ^ b * (n : ℝ) ^ (ε * (b : ℝ)) :=
        mul_le_mul (le_self_pow₀ dreal bpos.ne') power (by positivity) (by positivity)
    _ = ((D : ℝ) * (n : ℝ) ^ ε) ^ b := by rw [mul_pow, Real.rpow_mul_natCast (by positivity)]

-- ============================================================================
-- Section 3: Complete Quadratic Classification (deg f = 2)
-- ============================================================================

theorem quadratic_bound (f : Polynomial ℤ) (hf : f.natDegree = 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      let S := {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let a := f.coeff 2
  let b := f.coeff 1
  let c := f.coeff 0
  have ha : a ≠ 0 := by
    change f.coeff 2 ≠ 0
    rw [← hf, f.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by simp [hz] at hf)
  have heval : ∀ x : ℤ, f.eval x = a * x ^ 2 + b * x + c := by
    intro x
    rw [Polynomial.eval_eq_sum_range' (by omega : f.natDegree < 3)]
    simp [Finset.sum_range_succ, a, b, c]
    ring
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · refine ⟨1, by norm_num, (2 * b ^ 2 - 8 * a * c).natAbs + 1, by omega, ?_⟩
    intro n hn
    have hempty : {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)} = ∅ := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hxy
      rw [heval x, heval y] at hxy
      have hsq : (2 * a * x + b) ^ 2 + (2 * a * y + b) ^ 2 = 4 * a * (n : ℤ) + (2 * b ^ 2 - 8 * a * c) := by
        calc (2 * a * x + b) ^ 2 + (2 * a * y + b) ^ 2
            = 4 * a * (a * x ^ 2 + b * x + c + (a * y ^ 2 + b * y + c)) + (2 * b ^ 2 - 8 * a * c) := by ring
          _ = 4 * a * (n : ℤ) + (2 * b ^ 2 - 8 * a * c) := by rw [hxy]
      have hnn : 0 ≤ (2 * a * x + b) ^ 2 + (2 * a * y + b) ^ 2 := by positivity
      have habs : 2 * b ^ 2 - 8 * a * c ≤ ((2 * b ^ 2 - 8 * a * c).natAbs : ℤ) := by
        rw [Int.natCast_natAbs]; exact le_abs_self _
      have h4a : 4 * a * (n : ℤ) ≤ -4 * (n : ℤ) := by nlinarith
      omega
    rw [hempty]
    refine ⟨Set.finite_empty, ?_⟩
    simp only [Set.ncard_empty, Nat.cast_zero]
    positivity
  · obtain ⟨C, hC, N, hN, hbound⟩ :=
      affine_divisor_bound (4 * a) (2 * b ^ 2 - 8 * a * c) (by omega) ε hε
    refine ⟨4 * C, by positivity, N, hN, ?_⟩
    intro n hn
    obtain ⟨hTpos, hdiv⟩ := hbound n hn
    let T : ℕ := (4 * a * (n : ℤ) + (2 * b ^ 2 - 8 * a * c)).natAbs
    have hTcast : (T : ℤ) = 4 * a * (n : ℤ) + (2 * b ^ 2 - 8 * a * c) := by
      dsimp [T]; rw [Int.natCast_natAbs, abs_of_pos hTpos]
    have hTposN : 0 < T := by omega
    obtain ⟨hGfin, hGcard⟩ := gauss_card T hTposN
    let g : ℤ × ℤ → ℤ × ℤ := fun p => (2 * a * p.1 + b, 2 * a * p.2 + b)
    have hginj : Function.Injective g := by
      intro p q hpq
      simp only [g, Prod.mk.injEq] at hpq
      have h1 : p.1 = q.1 := mul_left_cancel₀ (by omega : 2 * a ≠ 0) (by linarith)
      have h2 : p.2 = q.2 := mul_left_cancel₀ (by omega : 2 * a ≠ 0) (by linarith)
      exact Prod.ext h1 h2
    have hmaps : Set.MapsTo g {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}
        {q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = (T : ℤ)} := by
      intro p hp
      simp only [Set.mem_ofPred_eq, g] at hp ⊢
      rw [heval p.1, heval p.2] at hp
      rw [hTcast]
      calc (2 * a * p.1 + b) ^ 2 + (2 * a * p.2 + b) ^ 2
          = 4 * a * (a * p.1 ^ 2 + b * p.1 + c + (a * p.2 ^ 2 + b * p.2 + c)) + (2 * b ^ 2 - 8 * a * c) := by ring
        _ = 4 * a * (n : ℤ) + (2 * b ^ 2 - 8 * a * c) := by rw [hp]
    have hfin : ({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).Finite :=
      (hGfin.preimage (Set.injOn_of_injective hginj)).subset fun p hp => hmaps hp
    have hcard : ({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).ncard ≤
        ({q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = (T : ℤ)}).ncard := by
      calc ({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).ncard
          = (g '' {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).ncard :=
            (Set.ncard_image_of_injective _ hginj).symm
        _ ≤ ({q : ℤ × ℤ | q.1 ^ 2 + q.2 ^ 2 = (T : ℤ)}).ncard :=
            Set.ncard_le_ncard (Set.image_subset_iff.mpr hmaps) hGfin
    refine ⟨hfin, ?_⟩
    have hcardR : (({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).ncard : ℝ) ≤
        4 * (T.divisors.card : ℝ) := by
      exact_mod_cast hcard.trans hGcard
    linarith

-- ============================================================================
-- Section 4: Growth bounds, negative-leading even emptiness, and even finiteness
-- ============================================================================

theorem lower_degree_bound (g : Polynomial ℤ) (k : ℕ) (hk : g.natDegree ≤ k) :
    ∃ K : ℤ, 0 < K ∧ ∀ x : ℤ, |g.eval x| ≤ K * (|x| + 1) ^ k := by
  refine ⟨(∑ i ∈ Finset.range (k + 1), |g.coeff i|) + 1, ?_, ?_⟩
  · have hnn : 0 ≤ ∑ i ∈ Finset.range (k + 1), |g.coeff i| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · intro x
    rw [Polynomial.eval_eq_sum_range' (by omega : g.natDegree < k + 1)]
    have h1 : |∑ i ∈ Finset.range (k + 1), g.coeff i * x ^ i| ≤
        ∑ i ∈ Finset.range (k + 1), |g.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ i ∈ Finset.range (k + 1), |g.coeff i * x ^ i| ≤
        ∑ i ∈ Finset.range (k + 1), |g.coeff i| * (|x| + 1) ^ k := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Finset.mem_range] at hi
      rw [abs_mul, abs_pow]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      calc |x| ^ i ≤ (|x| + 1) ^ i := pow_le_pow_left₀ (abs_nonneg _) (by linarith) i
        _ ≤ (|x| + 1) ^ k := pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by omega)
    rw [← Finset.sum_mul] at h2
    have hpow : 0 ≤ (|x| + 1) ^ k := by positivity
    nlinarith

theorem even_pos_growth (f : Polynomial ℤ) (hd : 2 ≤ f.natDegree) (heven : Even f.natDegree)
    (hpos : 0 < f.leadingCoeff) :
    ∃ M : ℤ, 0 < M ∧ ∀ x : ℤ, M ≤ |x| → |x| ^ f.natDegree ≤ 2 * f.eval x := by
  let d := f.natDegree
  let a := f.leadingCoeff
  let R := f - Polynomial.C a * Polynomial.X ^ d
  have hRdeg : R.natDegree ≤ d - 1 := by
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have hle : R.natDegree ≤ d :=
        (Polynomial.natDegree_sub_le f (Polynomial.C a * Polynomial.X ^ d)).trans
          (max_le le_rfl (Polynomial.natDegree_C_mul_X_pow_le a d))
      have hne : R.natDegree ≠ d := by
        intro heq
        have hcoeff : R.coeff d = 0 := by
          simp [R, a, d]
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr hR0
        rw [Polynomial.leadingCoeff, heq] at hlc
        exact hlc hcoeff
      omega
  obtain ⟨K, hK, hKb⟩ := lower_degree_bound R (d - 1) hRdeg
  refine ⟨4 * K * 2 ^ (d - 1) + 2, by positivity, ?_⟩
  intro x hx
  have hx1 : 1 ≤ |x| := by
    have : (1 : ℤ) ≤ 2 ^ (d - 1) := one_le_pow₀ (by norm_num)
    nlinarith
  have hfeq : f.eval x = a * x ^ d + R.eval x := by
    simp [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
  have hxd : x ^ d = |x| ^ d := by
    obtain ⟨m, hm⟩ := heven
    have h2 : d = 2 * m := by omega
    rw [h2, pow_mul, pow_mul, sq_abs]
  have hRbound : |R.eval x| ≤ K * 2 ^ (d - 1) * |x| ^ (d - 1) := by
    calc |R.eval x| ≤ K * (|x| + 1) ^ (d - 1) := hKb x
      _ ≤ K * (2 * |x|) ^ (d - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith)
      _ = K * 2 ^ (d - 1) * |x| ^ (d - 1) := by rw [mul_pow]; ring
  have hdom : 2 * |R.eval x| ≤ |x| ^ d := by
    have hpow : |x| ^ d = |x| * |x| ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow]
    have h1 : 2 * (K * 2 ^ (d - 1)) ≤ |x| := by linarith
    calc 2 * |R.eval x| ≤ 2 * (K * 2 ^ (d - 1) * |x| ^ (d - 1)) := by linarith
      _ = (2 * (K * 2 ^ (d - 1))) * |x| ^ (d - 1) := by ring
      _ ≤ |x| * |x| ^ (d - 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hax : |x| ^ d ≤ a * x ^ d := by
    rw [hxd]
    simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ a by omega) (by positivity : (0 : ℤ) ≤ |x| ^ d)
  have hRge : -|R.eval x| ≤ R.eval x := neg_abs_le _
  rw [hfeq]
  linarith

theorem even_pos_bdd_below (f : Polynomial ℤ) (hd : 2 ≤ f.natDegree) (heven : Even f.natDegree)
    (hpos : 0 < f.leadingCoeff) :
    ∃ L : ℤ, ∀ x : ℤ, L ≤ f.eval x := by
  obtain ⟨M, hM, hgr⟩ := even_pos_growth f hd heven hpos
  let S := Finset.Icc (-M) M
  let vals := S.image (fun x => f.eval x)
  have hne : vals.Nonempty := ⟨f.eval 0, Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩
  refine ⟨min 0 (vals.min' hne), ?_⟩
  intro x
  by_cases hx : M ≤ |x|
  · have h1 := hgr x hx
    have hnn : 0 ≤ |x| ^ f.natDegree := by positivity
    exact (min_le_left _ _).trans (by linarith)
  · have hmem : x ∈ S := Finset.mem_Icc.mpr (abs_le.mp (by omega))
    exact (min_le_right _ _).trans (Finset.min'_le vals _ (Finset.mem_image_of_mem _ hmem))

theorem even_neg_bound (f : Polynomial ℤ) (hd : 2 ≤ f.natDegree) (heven : Even f.natDegree)
    (hneg : f.leadingCoeff < 0) (ε : ℝ) (_hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      let S := {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * (n : ℝ) ^ ε := by
  have hd' : 2 ≤ (-f).natDegree := by simpa using hd
  have heven' : Even (-f).natDegree := by simpa using heven
  have hpos' : 0 < (-f).leadingCoeff := by simpa [Polynomial.leadingCoeff_neg] using hneg
  obtain ⟨L, hL⟩ := even_pos_bdd_below (-f) hd' heven' hpos'
  refine ⟨1, by norm_num, (2 * (-L)).natAbs + 1, by omega, ?_⟩
  intro n hn
  have hempty : {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)} = ∅ := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hxy
    have hx : f.eval x ≤ -L := by have := hL x; simp at this; linarith
    have hy : f.eval y ≤ -L := by have := hL y; simp at this; linarith
    have habs : 2 * (-L) ≤ ((2 * (-L)).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self _
    omega
  rw [hempty]
  refine ⟨Set.finite_empty, ?_⟩
  simp only [Set.ncard_empty, Nat.cast_zero]
  positivity

theorem even_pos_finite (f : Polynomial ℤ) (hd : 2 ≤ f.natDegree) (heven : Even f.natDegree)
    (hpos : 0 < f.leadingCoeff) (n : ℕ) :
    ({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)} : Set (ℤ × ℤ)).Finite := by
  obtain ⟨M, hM, hgr⟩ := even_pos_growth f hd heven hpos
  obtain ⟨L, hL⟩ := even_pos_bdd_below f hd heven hpos
  let B : ℤ := M + 2 * ((n : ℤ) - L).natAbs + 2
  have hsub : {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)} ⊆
      ((Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    intro ⟨x, y⟩ hxy
    simp only [Set.mem_ofPred_eq] at hxy
    have hfx : f.eval x ≤ (n : ℤ) - L := by linarith [hL y]
    have hfy : f.eval y ≤ (n : ℤ) - L := by linarith [hL x]
    have hbx : |x| ≤ B := by
      by_cases hx : M ≤ |x|
      · have h1 := hgr x hx
        have h2 : |x| ≤ |x| ^ f.natDegree := by
          have hge1 : 1 ≤ |x| := by omega
          exact le_self_pow₀ hge1 (by omega)
        have h3 : (n : ℤ) - L ≤ (((n : ℤ) - L).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self _
        omega
      · omega
    have hby : |y| ≤ B := by
      by_cases hy : M ≤ |y|
      · have h1 := hgr y hy
        have h2 : |y| ≤ |y| ^ f.natDegree := by
          have hge1 : 1 ≤ |y| := by omega
          exact le_self_pow₀ hge1 (by omega)
        have h3 : (n : ℤ) - L ≤ (((n : ℤ) - L).natAbs : ℤ) := by rw [Int.natCast_natAbs]; exact le_abs_self _
        omega
      · omega
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_Icc]
    exact ⟨abs_le.mp hbx, abs_le.mp hby⟩
  exact (Finset.finite_toSet _).subset hsub

-- ============================================================================
-- Section 5: Odd-degree depressed polynomial, sum-of-powers inequality,
-- centrally-odd elimination, and non-centrally-odd finiteness
-- ============================================================================

theorem odd_sum_pow_ineq (d : ℕ) (hodd : Odd d) (u v : ℤ) :
    |u + v| * (max |u| |v|) ^ (d - 1) ≤ 2 * |u ^ d + v ^ d| := by
  have hmain : ∀ a b : ℤ, 0 ≤ a → |b| ≤ a → |a + b| * a ^ (d - 1) ≤ 2 * |a ^ d + b ^ d| := by
    intro a b ha hba
    have hd1 : 1 ≤ d := by obtain ⟨k, rfl⟩ := hodd; omega
    by_cases hb : 0 ≤ b
    · have h1 : |a + b| = a + b := abs_of_nonneg (by omega)
      have h2 : |a ^ d + b ^ d| = a ^ d + b ^ d := abs_of_nonneg (by positivity)
      rw [h1, h2]
      have h3 : a + b ≤ 2 * a := by rw [abs_of_nonneg hb] at hba; omega
      have h4 : (a + b) * a ^ (d - 1) ≤ (2 * a) * a ^ (d - 1) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      have h5 : a * a ^ (d - 1) = a ^ d := by
        conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      have h6 : 0 ≤ b ^ d := by positivity
      linarith
    · let t : ℤ := -b
      have ht0 : 0 ≤ t := by omega
      have hta : t ≤ a := by rw [abs_of_neg (by omega)] at hba; omega
      have h1 : |a + b| = a - t := by
        have : a + b = a - t := by omega
        rw [this, abs_of_nonneg (by omega)]
      have hbd : b ^ d = -(t ^ d) := by
        have : b = -t := by omega
        rw [this, hodd.neg_pow]
      have hfac : a ^ d - t ^ d = (a - t) * ∑ i ∈ Finset.range d, a ^ (d - 1 - i) * t ^ i := by
        have h := geom_sum₂_mul a t d
        rw [mul_comm] at h
        have hrev : ∑ i ∈ Finset.range d, a ^ i * t ^ (d - 1 - i) =
            ∑ i ∈ Finset.range d, a ^ (d - 1 - i) * t ^ i := by
          rw [← Finset.sum_range_reflect]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          have : d - 1 - (d - 1 - i) = i := by omega
          rw [this]
        rw [hrev] at h
        exact h.symm
      have hsum_ge : a ^ (d - 1) ≤ ∑ i ∈ Finset.range d, a ^ (d - 1 - i) * t ^ i := by
        have hmem : (0 : ℕ) ∈ Finset.range d := Finset.mem_range.mpr (by omega)
        have hsingle := Finset.single_le_sum (f := fun i => a ^ (d - 1 - i) * t ^ i)
          (fun i _ => by positivity) hmem
        simpa using hsingle
      have hdiff_nn : 0 ≤ a ^ d - t ^ d := by
        rw [hfac]
        exact mul_nonneg (by omega) (le_trans (by positivity) hsum_ge)
      have h2 : |a ^ d + b ^ d| = a ^ d - t ^ d := by
        rw [hbd, ← sub_eq_add_neg, abs_of_nonneg hdiff_nn]
      rw [h1, h2, hfac]
      have h3 : (a - t) * a ^ (d - 1) ≤ (a - t) * ∑ i ∈ Finset.range d, a ^ (d - 1 - i) * t ^ i :=
        mul_le_mul_of_nonneg_left hsum_ge (by omega)
      linarith
  by_cases hvu : |v| ≤ |u|
  · rw [max_eq_left hvu]
    rcases le_total 0 u with hu | hu
    · have := hmain u v hu (by simpa [abs_of_nonneg hu] using hvu)
      simpa [abs_of_nonneg hu] using this
    · have hmu : 0 ≤ -u := by omega
      have hmv : |-v| ≤ -u := by rw [abs_neg]; simpa [abs_of_nonpos hu] using hvu
      have h := hmain (-u) (-v) hmu hmv
      have h1 : |-u + -v| = |u + v| := by rw [show -u + -v = -(u + v) by ring, abs_neg]
      have h2 : |(-u) ^ d + (-v) ^ d| = |u ^ d + v ^ d| := by
        rw [hodd.neg_pow, hodd.neg_pow, show -(u ^ d) + -(v ^ d) = -(u ^ d + v ^ d) by ring, abs_neg]
      rw [h1, h2] at h
      simpa [abs_of_nonpos hu] using h
  · have huv : |u| ≤ |v| := by omega
    rw [max_eq_right huv, add_comm u v, add_comm (u ^ d) (v ^ d)]
    rcases le_total 0 v with hv | hv
    · have := hmain v u hv (by simpa [abs_of_nonneg hv] using huv)
      simpa [abs_of_nonneg hv] using this
    · have hmv : 0 ≤ -v := by omega
      have hmu : |-u| ≤ -v := by rw [abs_neg]; simpa [abs_of_nonpos hv] using huv
      have h := hmain (-v) (-u) hmv hmu
      have h1 : |-v + -u| = |v + u| := by rw [show -v + -u = -(v + u) by ring, abs_neg]
      have h2 : |(-v) ^ d + (-u) ^ d| = |v ^ d + u ^ d| := by
        rw [hodd.neg_pow, hodd.neg_pow, show -(v ^ d) + -(u ^ d) = -(v ^ d + u ^ d) by ring, abs_neg]
      rw [h1, h2] at h
      simpa [abs_of_nonpos hv] using h

private theorem natDegree_C_sub_X_le {R : Type*} [CommRing R] (c : R) :
    (Polynomial.C c - Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le (Polynomial.C c) Polynomial.X).trans
    (max_le (by simp) Polynomial.natDegree_X_le)

private theorem sum_range_split_two {M : Type*} [AddCommMonoid M] (d : ℕ) (hd : 2 ≤ d) (F : ℕ → M) :
    ∑ k ∈ Finset.range (d + 1), F k = (∑ k ∈ Finset.range (d - 1), F k) + F (d - 1) + F d := by
  have h1 : d + 1 = (d - 1) + 2 := by omega
  have h2 : d - 1 + 1 = d := by omega
  rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, h2]

theorem coeff_X_sub_C_pow_self (c : ℤ) (k : ℕ) :
    ((Polynomial.X - Polynomial.C c) ^ k).coeff k = 1 := by
  have hm : ((Polynomial.X - Polynomial.C c) ^ k).Monic :=
    (Polynomial.monic_X_sub_C c).pow k
  have hd : ((Polynomial.X - Polynomial.C c) ^ k).natDegree = k := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hlc : ((Polynomial.X - Polynomial.C c) ^ k).leadingCoeff = 1 := hm.leadingCoeff
  rw [Polynomial.leadingCoeff, hd] at hlc
  exact hlc

theorem coeff_X_sub_C_pow_pred (c : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    ((Polynomial.X - Polynomial.C c) ^ k).coeff (k - 1) = -(k : ℤ) * c := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hsub, pow_succ, Polynomial.coeff_mul_X_sub_C]
      have h1 := ih (by omega)
      have h2 := coeff_X_sub_C_pow_self c (m + 1)
      have h3 : (m + 1) - 1 = m := by omega
      rw [h3] at h1
      rw [h1, h2]
      push_cast
      ring

theorem coeff_C_sub_X_pow_self {R : Type*} [CommRing R] (c : R) (k : ℕ) :
    ((Polynomial.C c - Polynomial.X) ^ k).coeff k = (-1 : R) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X]
    have hdeg : ((Polynomial.C c - Polynomial.X) ^ m).natDegree ≤ m := by
      calc ((Polynomial.C c - Polynomial.X) ^ m).natDegree
          ≤ m * (Polynomial.C c - Polynomial.X).natDegree := Polynomial.natDegree_pow_le
        _ ≤ m * 1 := Nat.mul_le_mul_left m (natDegree_C_sub_X_le c)
        _ = m := mul_one m
    have hzero : ((Polynomial.C c - Polynomial.X) ^ m).coeff (m + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hzero, zero_mul, zero_sub, ih, pow_succ]
    ring

theorem coeff_C_sub_X_pow_pred {R : Type*} [CommRing R] (c : R) (k : ℕ) (hk : 1 ≤ k) :
    ((Polynomial.C c - Polynomial.X) ^ k).coeff (k - 1) = (-1 : R) ^ (k - 1) * (k : R) * c := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hsub : m + 1 + 1 - 1 = m + 1 := by omega
      rw [hsub, pow_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X]
      have h1 := ih (by omega)
      have h2 := coeff_C_sub_X_pow_self c (m + 1)
      have h3 : m + 1 - 1 = m := by omega
      rw [h3] at h1
      rw [h1, h2]
      push_cast
      rw [pow_succ]
      ring

theorem depressed_odd_properties (f : Polynomial ℤ) (hd : 3 ≤ f.natDegree) :
    let d := f.natDegree
    let a := f.leadingCoeff
    let b := f.coeff (d - 1)
    let M := (d : ℤ) * a
    let Q := ∑ k ∈ Finset.range (d + 1), Polynomial.C (f.coeff k * M ^ (d - k)) * (Polynomial.X - Polynomial.C b) ^ k
    (∀ x : ℤ, Q.eval (M * x + b) = M ^ d * f.eval x) ∧
    (∀ x : ℚ, Polynomial.aeval ((M : ℚ) * x + (b : ℚ)) Q = (M : ℚ) ^ d * Polynomial.aeval x f) ∧
    Q.coeff d = a ∧ Q.coeff (d - 1) = 0 ∧ (Q - Polynomial.C a * Polynomial.X ^ d).natDegree ≤ d - 2 := by
  intro d a b M Q
  have hQevalZ : ∀ x : ℤ, Q.eval (M * x + b) = M ^ d * f.eval x := by
    intro x
    change (∑ k ∈ Finset.range (d + 1),
      Polynomial.C (f.coeff k * M ^ (d - k)) * (Polynomial.X - Polynomial.C b) ^ k).eval (M * x + b) =
      M ^ d * f.eval x
    rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (by omega : f.natDegree < d + 1), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
    have hmx : (M * x + b - b) ^ k = M ^ k * x ^ k := by
      rw [show M * x + b - b = M * x by ring, mul_pow]
    have hpow : M ^ (d - k) * M ^ k = M ^ d := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hmx]
    calc f.coeff k * M ^ (d - k) * (M ^ k * x ^ k)
        = (M ^ (d - k) * M ^ k) * (f.coeff k * x ^ k) := by ring
      _ = M ^ d * (f.coeff k * x ^ k) := by rw [hpow]
  have hQevalQ : ∀ x : ℚ, Polynomial.aeval ((M : ℚ) * x + (b : ℚ)) Q = (M : ℚ) ^ d * Polynomial.aeval x f := by
    intro x
    change Polynomial.aeval ((M : ℚ) * x + (b : ℚ)) (∑ k ∈ Finset.range (d + 1),
      Polynomial.C (f.coeff k * M ^ (d - k)) * (Polynomial.X - Polynomial.C b) ^ k) =
      (M : ℚ) ^ d * Polynomial.aeval x f
    rw [map_sum]
    have hfQ : Polynomial.aeval x f = ∑ k ∈ Finset.range (d + 1), (f.coeff k : ℚ) * x ^ k := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℚ) (by omega : f.natDegree < d + 1)]
      apply Finset.sum_congr rfl
      intro k _
      simp
    rw [hfQ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    simp only [map_mul, map_pow, map_sub, Polynomial.aeval_C, Polynomial.aeval_X]
    simp only [eq_intCast]
    have hmx : ((M : ℚ) * x + (b : ℚ) - (b : ℚ)) ^ k = (M : ℚ) ^ k * x ^ k := by
      rw [show (M : ℚ) * x + (b : ℚ) - (b : ℚ) = (M : ℚ) * x by ring, mul_pow]
    have hpow : (M : ℚ) ^ (d - k) * (M : ℚ) ^ k = (M : ℚ) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hmx]
    calc (f.coeff k : ℚ) * (M : ℚ) ^ (d - k) * ((M : ℚ) ^ k * x ^ k)
        = ((M : ℚ) ^ (d - k) * (M : ℚ) ^ k) * ((f.coeff k : ℚ) * x ^ k) := by ring
      _ = (M : ℚ) ^ d * ((f.coeff k : ℚ) * x ^ k) := by rw [hpow]
  have hterm_deg : ∀ k : ℕ, (Polynomial.C (f.coeff k * M ^ (d - k)) * (Polynomial.X - Polynomial.C b) ^ k).natDegree ≤ k := by
    intro k
    calc (Polynomial.C (f.coeff k * M ^ (d - k)) * (Polynomial.X - Polynomial.C b) ^ k).natDegree
        ≤ ((Polynomial.X - Polynomial.C b) ^ k).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ = k := by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hQdeg : Q.natDegree ≤ d := by
    dsimp only [Q]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k hk
    rw [Finset.mem_range] at hk
    exact (hterm_deg k).trans (by omega)
  have hQd : Q.coeff d = a := by
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ]
    have hlt : ∑ k ∈ Finset.range d,
        (Polynomial.C (f.coeff k * M ^ (d - k)) * (Polynomial.X - Polynomial.C b) ^ k).coeff d = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hterm_deg k).trans_lt hk)
    rw [hlt, zero_add, Polynomial.coeff_C_mul, coeff_X_sub_C_pow_self, Nat.sub_self, pow_zero, mul_one, mul_one]
    rfl
  have hQd1 : Q.coeff (d - 1) = 0 := by
    dsimp only [Q]
    rw [Polynomial.finsetSum_coeff, sum_range_split_two d (by omega)]
    have hlt : ∑ k ∈ Finset.range (d - 1),
        (Polynomial.C (f.coeff k * M ^ (d - k)) * (Polynomial.X - Polynomial.C b) ^ k).coeff (d - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((hterm_deg k).trans_lt hk)
    rw [hlt, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    rw [coeff_X_sub_C_pow_self, coeff_X_sub_C_pow_pred b d (by omega)]
    have hsub1 : d - (d - 1) = 1 := by omega
    rw [hsub1, Nat.sub_self, pow_one, pow_zero, mul_one, mul_one]
    change b * M + a * (-(d : ℤ) * b) = 0
    dsimp [M]
    ring
  have hRdeg : (Q - Polynomial.C a * Polynomial.X ^ d).natDegree ≤ d - 2 := by
    by_cases h0 : Q - Polynomial.C a * Polynomial.X ^ d = 0
    · rw [h0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have hle : (Q - Polynomial.C a * Polynomial.X ^ d).natDegree ≤ d :=
        (Polynomial.natDegree_sub_le Q (Polynomial.C a * Polynomial.X ^ d)).trans
          (max_le hQdeg (Polynomial.natDegree_C_mul_X_pow_le a d))
      have hne_d : (Q - Polynomial.C a * Polynomial.X ^ d).natDegree ≠ d := by
        intro heq
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr h0
        rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, hQd, Polynomial.coeff_C_mul_X_pow,
          if_pos rfl, sub_self] at hlc
        exact hlc rfl
      have hne_d1 : (Q - Polynomial.C a * Polynomial.X ^ d).natDegree ≠ d - 1 := by
        intro heq
        have hlc := Polynomial.leadingCoeff_ne_zero.mpr h0
        rw [Polynomial.leadingCoeff, heq, Polynomial.coeff_sub, hQd1, Polynomial.coeff_C_mul_X_pow,
          if_neg (by omega : d - 1 ≠ d), sub_zero] at hlc
        exact hlc rfl
      omega
  exact ⟨hQevalZ, hQevalQ, hQd, hQd1, hRdeg⟩

theorem centrally_odd_bound (f : Polynomial ℤ) (hd : 3 ≤ f.natDegree) (hodd : Odd f.natDegree)
    (hsym : ∃ r s : ℚ, ∀ x : ℚ, Polynomial.aeval (r - x) f + Polynomial.aeval x f = s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      let S := {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}
      S.Finite ∧ (S.ncard : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let d := f.natDegree
  let a := f.leadingCoeff
  let b := f.coeff (d - 1)
  let M := (d : ℤ) * a
  let Q := ∑ k ∈ Finset.range (d + 1), Polynomial.C (f.coeff k * M ^ (d - k)) * (Polynomial.X - Polynomial.C b) ^ k
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by simp [hz] at hd)
  have hM : M ≠ 0 := mul_ne_zero (by omega) ha
  obtain ⟨hQevalZ, hQevalQ, hQd, hQd1, hRdeg⟩ := depressed_odd_properties f hd
  change ∀ x : ℤ, Q.eval (M * x + b) = M ^ d * f.eval x at hQevalZ
  change ∀ x : ℚ, Polynomial.aeval ((M : ℚ) * x + (b : ℚ)) Q = (M : ℚ) ^ d * Polynomial.aeval x f at hQevalQ
  change Q.coeff d = a at hQd
  change Q.coeff (d - 1) = 0 at hQd1
  change (Q - Polynomial.C a * Polynomial.X ^ d).natDegree ≤ d - 2 at hRdeg
  obtain ⟨r, s, hrs⟩ := hsym
  let fQ : Polynomial ℚ := f.map (Int.castRingHom ℚ)
  have hfQ_deg : fQ.natDegree = d :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective f
  have hfQ_eq : fQ.comp (Polynomial.C r - Polynomial.X) + fQ = Polynomial.C s := by
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, fQ, Polynomial.eval_map]
    simpa [Polynomial.aeval_def] using hrs x
  have hcomp_coeff : (fQ.comp (Polynomial.C r - Polynomial.X)).coeff (d - 1) =
      (a : ℚ) * (d : ℚ) * r + (b : ℚ) := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
    have hsub : fQ.support ⊆ Finset.range (d + 1) := by
      intro k hk
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (hfQ_deg ▸ Polynomial.le_natDegree_of_mem_supp k hk)
    rw [Finset.sum_subset hsub (fun k _ hkn => by
      have h0 : fQ.coeff k = 0 := Polynomial.notMem_support_iff.mp hkn
      simp [h0])]
    rw [sum_range_split_two d (by omega)]
    have hlt : ∑ k ∈ Finset.range (d - 1),
        (Polynomial.C (fQ.coeff k) * (Polynomial.C r - Polynomial.X) ^ k).coeff (d - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      calc (Polynomial.C (fQ.coeff k) * (Polynomial.C r - Polynomial.X) ^ k).natDegree
          ≤ ((Polynomial.C r - Polynomial.X) ^ k).natDegree := Polynomial.natDegree_C_mul_le _ _
        _ ≤ k * (Polynomial.C r - Polynomial.X).natDegree := Polynomial.natDegree_pow_le
        _ ≤ k * 1 := Nat.mul_le_mul_left k (natDegree_C_sub_X_le r)
        _ < d - 1 := by omega
    rw [hlt, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    rw [coeff_C_sub_X_pow_self r (d - 1), coeff_C_sub_X_pow_pred r d (by omega)]
    have hev : Even (d - 1) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
    rw [hev.neg_one_pow, mul_one, one_mul]
    have hc1 : fQ.coeff (d - 1) = (b : ℚ) := by simp [fQ, b]
    have hc2 : fQ.coeff d = (a : ℚ) := by
      rw [Polynomial.coeff_map, eq_intCast]; rfl
    rw [hc1, hc2]
    ring
  have hr_eq : (M : ℚ) * r = -2 * (b : ℚ) := by
    have h0 := congrArg (fun p : Polynomial ℚ => p.coeff (d - 1)) hfQ_eq
    rw [Polynomial.coeff_add, hcomp_coeff, Polynomial.coeff_C, if_neg (by omega : d - 1 ≠ 0)] at h0
    have hfb : fQ.coeff (d - 1) = (b : ℚ) := by simp [fQ, b]
    rw [hfb] at h0
    dsimp [M]; push_cast; linarith
  have hQodd : ∀ u : ℤ, Q.eval (-u) + Q.eval u = 2 * Q.eval 0 := by
    have hMQ : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    have haeval_int : ∀ u : ℤ, Polynomial.aeval (u : ℚ) Q = ((Q.eval u : ℤ) : ℚ) := by
      intro u
      have h := Polynomial.hom_eval₂ Q (RingHom.id ℤ) (Int.castRingHom ℚ) u
      change ((Q.eval u : ℤ) : ℚ) = Polynomial.aeval (u : ℚ) Q at h
      exact h.symm
    have hfor : ∀ u : ℤ, ((Q.eval (-u) + Q.eval u : ℤ) : ℚ) = (M : ℚ) ^ d * s := by
      intro u
      let x : ℚ := ((u : ℚ) - (b : ℚ)) / (M : ℚ)
      have hMx : (M : ℚ) * x = (u : ℚ) - (b : ℚ) := by
        dsimp [x]; exact mul_div_cancel₀ _ hMQ
      have hx1 : (M : ℚ) * x + (b : ℚ) = (u : ℚ) := by linarith
      have hx2 : (M : ℚ) * (r - x) + (b : ℚ) = -(u : ℚ) := by
        have : (M : ℚ) * (r - x) = (M : ℚ) * r - (M : ℚ) * x := by ring
        linarith [hr_eq]
      have h1 := hQevalQ x
      have h2 := hQevalQ (r - x)
      rw [hx1] at h1
      rw [hx2] at h2
      have hsum : Polynomial.aeval (-(u : ℚ)) Q + Polynomial.aeval (u : ℚ) Q = (M : ℚ) ^ d * s := by
        rw [h1, h2, ← mul_add, hrs x]
      have hcast1 := haeval_int u
      have hcast2 : Polynomial.aeval (-(u : ℚ)) Q = ((Q.eval (-u) : ℤ) : ℚ) := by
        have := haeval_int (-u)
        simpa using this
      rw [hcast1, hcast2] at hsum
      push_cast
      exact hsum
    intro u
    have h0 := hfor 0
    have hu := hfor u
    have hq : ((Q.eval (-u) + Q.eval u : ℤ) : ℚ) = ((2 * Q.eval 0 : ℤ) : ℚ) := by
      rw [hu, ← h0]
      simp only [neg_zero]
      push_cast
      ring
    exact_mod_cast hq
  let P : Polynomial ℤ := Q - Polynomial.C (Q.eval 0)
  have hPodd : ∀ u : ℤ, P.eval (-u) = -P.eval u := by
    intro u
    simp only [P, Polynomial.eval_sub, Polynomial.eval_C]
    linarith [hQodd u]
  have hQdeg : Q.natDegree ≤ d := by
    have h1 : Q = (Q - Polynomial.C a * Polynomial.X ^ d) + Polynomial.C a * Polynomial.X ^ d := by ring
    rw [h1]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hRdeg.trans (by omega)) (Polynomial.natDegree_C_mul_X_pow_le a d))
  have hPdeg : P.natDegree ≤ d :=
    (Polynomial.natDegree_sub_le Q (Polynomial.C (Q.eval 0))).trans (max_le hQdeg (by simp))
  have hPd : P.coeff d = a := by
    dsimp [P]; rw [Polynomial.coeff_sub, hQd, Polynomial.coeff_C, if_neg (by omega : d ≠ 0), sub_zero]
  have hPd1 : P.coeff (d - 1) = 0 := by
    dsimp [P]; rw [Polynomial.coeff_sub, hQd1, Polynomial.coeff_C, if_neg (by omega : d - 1 ≠ 0), sub_zero]
  let A : ℤ := |M ^ d|
  let B : ℤ := if 0 < M ^ d then -(2 * Q.eval 0) else 2 * Q.eval 0
  have hApos : 0 < A := abs_pos.mpr (pow_ne_zero d hM)
  obtain ⟨C, hC, N, hN, hbound⟩ := affine_divisor_bound A B hApos ε hε
  refine ⟨(2 * ((d - 1 : ℕ) : ℝ)) * C, by
    have : (1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
    positivity, N, hN, ?_⟩
  intro n hn
  obtain ⟨hTpos, hdiv⟩ := hbound n hn
  let T : ℤ := M ^ d * (n : ℤ) - 2 * Q.eval 0
  have hTabs : T.natAbs = (A * (n : ℤ) + B).natAbs := by
    dsimp [T, A, B]
    by_cases hMp : 0 < M ^ d
    · rw [if_pos hMp, abs_of_pos hMp, sub_eq_add_neg]
    · have hMn : M ^ d < 0 := lt_of_le_of_ne (not_lt.mp hMp) (pow_ne_zero d hM)
      rw [if_neg hMp, abs_of_neg hMn, ← Int.natAbs_neg]
      congr 1; ring
  have hTne : T ≠ 0 := by
    intro hz
    have h0 : (A * (n : ℤ) + B).natAbs = 0 := by rw [← hTabs, hz]; simp
    have : A * (n : ℤ) + B = 0 := Int.natAbs_eq_zero.mp h0
    omega
  let Wset : Finset ℤ := (T.natAbs.divisors.image fun k : ℕ => (k : ℤ)) ∪
    (T.natAbs.divisors.image fun k : ℕ => -(k : ℤ))
  have hWcard : Wset.card ≤ 2 * T.natAbs.divisors.card := by
    calc Wset.card ≤ (T.natAbs.divisors.image fun k : ℕ => (k : ℤ)).card +
          (T.natAbs.divisors.image fun k : ℕ => -(k : ℤ)).card := Finset.card_union_le _ _
      _ ≤ T.natAbs.divisors.card + T.natAbs.divisors.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * T.natAbs.divisors.card := by ring
  let Rw (w : ℤ) : Polynomial ℤ := P + P.comp (Polynomial.C w - Polynomial.X) - Polynomial.C T
  have hRw_ne_and_deg : ∀ w : ℤ, w ≠ 0 → (Rw w ≠ 0 ∧ (Rw w).natDegree ≤ d - 1) := by
    intro w hw
    have hcomp_d : (P.comp (Polynomial.C w - Polynomial.X)).coeff d = -a := by
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
      have hsub : P.support ⊆ Finset.range (d + 1) := fun k hk =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans hPdeg))
      rw [Finset.sum_subset hsub (fun k _ hkn => by simp [Polynomial.notMem_support_iff.mp hkn])]
      rw [Finset.sum_range_succ]
      have hlt : ∑ k ∈ Finset.range d,
          (Polynomial.C (P.coeff k) * (Polynomial.C w - Polynomial.X) ^ k).coeff d = 0 := by
        apply Finset.sum_eq_zero; intro k hk; rw [Finset.mem_range] at hk
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc (Polynomial.C (P.coeff k) * (Polynomial.C w - Polynomial.X) ^ k).natDegree
            ≤ ((Polynomial.C w - Polynomial.X) ^ k).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ ≤ k * (Polynomial.C w - Polynomial.X).natDegree := Polynomial.natDegree_pow_le
          _ ≤ k * 1 := Nat.mul_le_mul_left k (natDegree_C_sub_X_le w)
          _ < d := by omega
      rw [hlt, zero_add, Polynomial.coeff_C_mul, coeff_C_sub_X_pow_self, hodd.neg_one_pow, hPd]
      ring
    have hcomp_d1 : (P.comp (Polynomial.C w - Polynomial.X)).coeff (d - 1) = a * (d : ℤ) * w := by
      rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
      have hsub : P.support ⊆ Finset.range (d + 1) := fun k hk =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans hPdeg))
      rw [Finset.sum_subset hsub (fun k _ hkn => by simp [Polynomial.notMem_support_iff.mp hkn])]
      rw [sum_range_split_two d (by omega)]
      have hlt : ∑ k ∈ Finset.range (d - 1),
          (Polynomial.C (P.coeff k) * (Polynomial.C w - Polynomial.X) ^ k).coeff (d - 1) = 0 := by
        apply Finset.sum_eq_zero; intro k hk; rw [Finset.mem_range] at hk
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc (Polynomial.C (P.coeff k) * (Polynomial.C w - Polynomial.X) ^ k).natDegree
            ≤ ((Polynomial.C w - Polynomial.X) ^ k).natDegree := Polynomial.natDegree_C_mul_le _ _
          _ ≤ k * (Polynomial.C w - Polynomial.X).natDegree := Polynomial.natDegree_pow_le
          _ ≤ k * 1 := Nat.mul_le_mul_left k (natDegree_C_sub_X_le w)
          _ < d - 1 := by omega
      rw [hlt, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      rw [coeff_C_sub_X_pow_self, coeff_C_sub_X_pow_pred w d (by omega)]
      rw [hPd, hPd1, zero_mul, zero_add]
      have hev : Even (d - 1) := by obtain ⟨m, hm⟩ := hodd; exact ⟨m, by omega⟩
      rw [hev.neg_one_pow]
      ring
    have hRw_d1 : (Rw w).coeff (d - 1) = a * (d : ℤ) * w := by
      dsimp [Rw]
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, hPd1, hcomp_d1,
        Polynomial.coeff_C, if_neg (by omega : d - 1 ≠ 0)]
      ring
    have hRw_ne : Rw w ≠ 0 := by
      intro hz
      have := congrArg (fun p : Polynomial ℤ => p.coeff (d - 1)) hz
      rw [hRw_d1, Polynomial.coeff_zero] at this
      exact mul_ne_zero (mul_ne_zero ha (by omega : (d : ℤ) ≠ 0)) hw this
    have hcomp_deg : (P.comp (Polynomial.C w - Polynomial.X)).natDegree ≤ d := by
      calc (P.comp (Polynomial.C w - Polynomial.X)).natDegree
          ≤ P.natDegree * (Polynomial.C w - Polynomial.X).natDegree := Polynomial.natDegree_comp_le
        _ ≤ d * 1 := Nat.mul_le_mul hPdeg (natDegree_C_sub_X_le w)
        _ = d := mul_one d
    have hRw_le : (Rw w).natDegree ≤ d :=
      (Polynomial.natDegree_sub_le _ (Polynomial.C T)).trans
        (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le hPdeg hcomp_deg)) (by simp))
    have hRw_ne_d : (Rw w).natDegree ≠ d := by
      intro heq
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hRw_ne
      rw [Polynomial.leadingCoeff, heq] at hlc
      have hcd : (Rw w).coeff d = 0 := by
        dsimp [Rw]
        rw [Polynomial.coeff_sub, Polynomial.coeff_add, hPd, hcomp_d,
          Polynomial.coeff_C, if_neg (by omega : d ≠ 0)]
        ring
      exact hlc hcd
    exact ⟨hRw_ne, by omega⟩
  let Pairs : Finset (ℤ × ℤ) := Wset.biUnion fun w =>
    (Rw w).roots.toFinset.image fun u => (u, w - u)
  have hPcard : Pairs.card ≤ 2 * (d - 1) * T.natAbs.divisors.card := by
    calc Pairs.card ≤ ∑ w ∈ Wset, ((Rw w).roots.toFinset.image fun u => (u, w - u)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ w ∈ Wset, (d - 1) := by
          apply Finset.sum_le_sum
          intro w hw
          have hw0 : w ≠ 0 := by
            simp only [Wset, Finset.mem_union, Finset.mem_image, Nat.mem_divisors] at hw
            rcases hw with ⟨k, ⟨hk, _⟩, rfl⟩ | ⟨k, ⟨hk, _⟩, rfl⟩
            · have hk0 : k ≠ 0 := fun h => hTne (Int.natAbs_eq_zero.mp (zero_dvd_iff.mp (h ▸ hk)))
              omega
            · have hk0 : k ≠ 0 := fun h => hTne (Int.natAbs_eq_zero.mp (zero_dvd_iff.mp (h ▸ hk)))
              omega
          obtain ⟨_, hdeg⟩ := hRw_ne_and_deg w hw0
          calc ((Rw w).roots.toFinset.image fun u => (u, w - u)).card
              ≤ (Rw w).roots.toFinset.card := Finset.card_image_le
            _ ≤ (Rw w).roots.card := Multiset.toFinset_card_le _
            _ ≤ (Rw w).natDegree := Polynomial.card_roots' _
            _ ≤ d - 1 := hdeg
      _ = Wset.card * (d - 1) := by simp
      _ ≤ (2 * T.natAbs.divisors.card) * (d - 1) := Nat.mul_le_mul_right _ hWcard
      _ = 2 * (d - 1) * T.natAbs.divisors.card := by ring
  let emb : ℤ × ℤ → ℤ × ℤ := fun p => (M * p.1 + b, M * p.2 + b)
  have hemb_inj : Function.Injective emb := by
    intro p q hpq
    simp only [emb, Prod.mk.injEq] at hpq
    exact Prod.ext (mul_left_cancel₀ hM (by linarith)) (mul_left_cancel₀ hM (by linarith))
  have hmaps : Set.MapsTo emb {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)} (Pairs : Set (ℤ × ℤ)) := by
    intro ⟨x, y⟩ hxy
    simp only [Set.mem_ofPred_eq] at hxy
    let u := M * x + b
    let v := M * y + b
    have hPsum : P.eval u + P.eval v = T := by
      have hxQ : Q.eval u = M ^ d * f.eval x := hQevalZ x
      have hyQ : Q.eval v = M ^ d * f.eval y := hQevalZ y
      simp only [P, Polynomial.eval_sub, Polynomial.eval_C, T]
      linarith [congrArg (fun z : ℤ => M ^ d * z) hxy]
    have hdvd : (u + v) ∣ T := by
      have h1 := Polynomial.sub_dvd_eval_sub u (-v) P
      rw [sub_neg_eq_add, hPodd v, sub_neg_eq_add, hPsum] at h1
      exact h1
    have hw_mem : u + v ∈ Wset := by
      have hdvdN : (u + v).natAbs ∣ T.natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
      have hdiv_mem : (u + v).natAbs ∈ T.natAbs.divisors :=
        Nat.mem_divisors.mpr ⟨hdvdN, Int.natAbs_ne_zero.mpr hTne⟩
      simp only [Wset, Finset.mem_union, Finset.mem_image]
      rcases Int.natAbs_eq (u + v) with hpos | hneg
      · left; exact ⟨(u + v).natAbs, hdiv_mem, hpos.symm⟩
      · right; exact ⟨(u + v).natAbs, hdiv_mem, by omega⟩
    have hw0 : u + v ≠ 0 := fun h => hTne (zero_dvd_iff.mp (h ▸ hdvd))
    have hroot : u ∈ (Rw (u + v)).roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (hRw_ne_and_deg (u + v) hw0).1, Polynomial.IsRoot]
      simp only [Rw, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_comp,
        Polynomial.eval_C, Polynomial.eval_X, show u + v - u = v by ring]
      linarith
    simp only [Finset.mem_coe, Pairs, Finset.mem_biUnion, Finset.mem_image, emb]
    exact ⟨u + v, hw_mem, u, hroot, by simp [u, v]⟩
  have hfin : ({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).Finite :=
    (Pairs.finite_toSet.preimage (Set.injOn_of_injective hemb_inj)).subset fun p hp => hmaps hp
  have hcard : ({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).ncard ≤ Pairs.card := by
    calc ({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).ncard
        = (emb '' {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).ncard :=
          (Set.ncard_image_of_injective _ hemb_inj).symm
      _ ≤ (Pairs : Set (ℤ × ℤ)).ncard := Set.ncard_le_ncard (Set.image_subset_iff.mpr hmaps) Pairs.finite_toSet
      _ = Pairs.card := Set.ncard_coe_finset _
  refine ⟨hfin, ?_⟩
  have hcardR : (({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).ncard : ℝ) ≤
      (2 * ((d - 1 : ℕ) : ℝ)) * ((A * (n : ℤ) + B).natAbs.divisors.card : ℝ) := by
    rw [← hTabs]
    have hle := hcard.trans hPcard
    calc (({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).ncard : ℝ)
        ≤ ((2 * (d - 1) * T.natAbs.divisors.card : ℕ) : ℝ) := by exact_mod_cast hle
      _ = (2 * ((d - 1 : ℕ) : ℝ)) * (T.natAbs.divisors.card : ℝ) := by push_cast; ring
  have hnonneg : (0 : ℝ) ≤ 2 * ((d - 1 : ℕ) : ℝ) := by positivity
  nlinarith

theorem odd_non_sym_finite (f : Polynomial ℤ) (hd : 3 ≤ f.natDegree) (hodd : Odd f.natDegree)
    (hnsym : ¬ ∃ r s : ℚ, ∀ x : ℚ, Polynomial.aeval (r - x) f + Polynomial.aeval x f = s) (n : ℕ) :
    ({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)} : Set (ℤ × ℤ)).Finite := by
  let d := f.natDegree
  let a := f.leadingCoeff
  let b := f.coeff (d - 1)
  let M := (d : ℤ) * a
  let Q := ∑ k ∈ Finset.range (d + 1), Polynomial.C (f.coeff k * M ^ (d - k)) * (Polynomial.X - Polynomial.C b) ^ k
  have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by simp [hz] at hd)
  have hM : M ≠ 0 := mul_ne_zero (by omega) ha
  obtain ⟨hQevalZ, hQevalQ, _, _, hRdeg⟩ := depressed_odd_properties f hd
  change ∀ x : ℤ, Q.eval (M * x + b) = M ^ d * f.eval x at hQevalZ
  change ∀ x : ℚ, Polynomial.aeval ((M : ℚ) * x + (b : ℚ)) Q = (M : ℚ) ^ d * Polynomial.aeval x f at hQevalQ
  change (Q - Polynomial.C a * Polynomial.X ^ d).natDegree ≤ d - 2 at hRdeg
  let R := Q - Polynomial.C a * Polynomial.X ^ d
  obtain ⟨K, hK, hKb⟩ := lower_degree_bound R (d - 2) hRdeg
  let E : Polynomial ℤ := Q + Q.comp (-Polynomial.X) - Polynomial.C (M ^ d * (n : ℤ))
  have hEne : E ≠ 0 := by
    intro hE0
    apply hnsym
    have hMQ : (M : ℚ) ≠ 0 := by exact_mod_cast hM
    refine ⟨-2 * (b : ℚ) / (M : ℚ), (n : ℚ), ?_⟩
    intro x
    let u : ℚ := (M : ℚ) * x + (b : ℚ)
    have h1 : Polynomial.aeval u Q = (M : ℚ) ^ d * Polynomial.aeval x f := hQevalQ x
    have h2 : (M : ℚ) * (-2 * (b : ℚ) / (M : ℚ) - x) + (b : ℚ) = -u := by
      dsimp [u]; field_simp [hMQ]; ring
    have h3 : Polynomial.aeval (-u) Q = (M : ℚ) ^ d * Polynomial.aeval (-2 * (b : ℚ) / (M : ℚ) - x) f := by
      rw [← h2]; exact hQevalQ (-2 * (b : ℚ) / (M : ℚ) - x)
    have hEq := congrArg (Polynomial.aeval u) hE0
    simp only [E, map_sub, map_add, Polynomial.aeval_comp, map_neg, Polynomial.aeval_X,
      Polynomial.aeval_C, map_zero] at hEq
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hEq
    rw [h1, h3] at hEq
    have hMdQ : (M : ℚ) ^ d ≠ 0 := pow_ne_zero d hMQ
    apply mul_left_cancel₀ hMdQ
    rw [mul_add]
    linarith
  let B : ℤ := 16 * K * 2 ^ (d - 2) + 8 * |M ^ d * (n : ℤ)| + 4
  let box : Finset (ℤ × ℤ) := (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B) ∪
    (E.roots.toFinset.image fun u => (u, -u))
  let emb : ℤ × ℤ → ℤ × ℤ := fun p => (M * p.1 + b, M * p.2 + b)
  have hemb_inj : Function.Injective emb := by
    intro p q hpq
    simp only [emb, Prod.mk.injEq] at hpq
    exact Prod.ext (mul_left_cancel₀ hM (by linarith)) (mul_left_cancel₀ hM (by linarith))
  have hmaps : Set.MapsTo emb {p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)} (box : Set (ℤ × ℤ)) := by
    intro ⟨x, y⟩ hxy
    simp only [Set.mem_ofPred_eq] at hxy
    let u := M * x + b
    let v := M * y + b
    have hQsum : Q.eval u + Q.eval v = M ^ d * (n : ℤ) := by
      have hxQ : Q.eval u = M ^ d * f.eval x := hQevalZ x
      have hyQ : Q.eval v = M ^ d * f.eval y := hQevalZ y
      linarith [congrArg (fun z : ℤ => M ^ d * z) hxy]
    simp only [Finset.mem_coe, box, Finset.mem_union, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_image, emb]
    by_cases huv : u + v = 0
    · right
      refine ⟨u, ?_, ?_⟩
      · rw [Multiset.mem_toFinset, Polynomial.mem_roots hEne, Polynomial.IsRoot]
        simp only [E, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_comp,
          Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_C]
        have hv : -u = v := by omega
        rw [hv, hQsum, sub_self]
      · simp [u]; omega
    · left
      let m := max |u| |v|
      have hmnn : 0 ≤ m := le_trans (abs_nonneg u) (le_max_left _ _)
      have hge1 : 1 ≤ |u + v| := Int.one_le_abs huv
      have hpow_ineq := odd_sum_pow_ineq d hodd u v
      have hQsplit : Q.eval u + Q.eval v = a * (u ^ d + v ^ d) + (R.eval u + R.eval v) := by
        simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        ring
      have ha1 : 1 ≤ |a| := Int.one_le_abs ha
      have hmain_lb : m ^ (d - 1) ≤ 2 * |a * (u ^ d + v ^ d)| := by
        rw [abs_mul]
        calc m ^ (d - 1) ≤ |u + v| * m ^ (d - 1) := by
              simpa using mul_le_mul_of_nonneg_right hge1 (by positivity : (0 : ℤ) ≤ m ^ (d - 1))
          _ ≤ 2 * |u ^ d + v ^ d| := hpow_ineq
          _ ≤ 2 * (|a| * |u ^ d + v ^ d|) := by nlinarith [abs_nonneg (u ^ d + v ^ d)]
      have htri : |a * (u ^ d + v ^ d)| ≤ |M ^ d * (n : ℤ)| + |R.eval u| + |R.eval v| := by
        have h1 : a * (u ^ d + v ^ d) = M ^ d * (n : ℤ) - (R.eval u + R.eval v) := by linarith
        rw [h1]
        calc |M ^ d * (n : ℤ) - (R.eval u + R.eval v)|
            ≤ |M ^ d * (n : ℤ)| + |R.eval u + R.eval v| := abs_sub _ _
          _ ≤ |M ^ d * (n : ℤ)| + (|R.eval u| + |R.eval v|) := by linarith [abs_add_le (R.eval u) (R.eval v)]
          _ = |M ^ d * (n : ℤ)| + |R.eval u| + |R.eval v| := by ring
      have hm_le_B : m ≤ B := by
        by_contra hgt
        push Not at hgt
        have hm1 : 1 ≤ m := by
          have : (1 : ℤ) ≤ 2 ^ (d - 2) := one_le_pow₀ (by norm_num)
          dsimp [B] at hgt; nlinarith [abs_nonneg (M ^ d * (n : ℤ))]
        have hRu : |R.eval u| ≤ K * 2 ^ (d - 2) * m ^ (d - 2) := by
          calc |R.eval u| ≤ K * (|u| + 1) ^ (d - 2) := hKb u
            _ ≤ K * (m + 1) ^ (d - 2) := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by linarith [abs_nonneg u]) (by linarith [le_max_left |u| |v|]) _) (by linarith)
            _ ≤ K * (2 * m) ^ (d - 2) := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith)
            _ = K * 2 ^ (d - 2) * m ^ (d - 2) := by rw [mul_pow]; ring
        have hRv : |R.eval v| ≤ K * 2 ^ (d - 2) * m ^ (d - 2) := by
          calc |R.eval v| ≤ K * (|v| + 1) ^ (d - 2) := hKb v
            _ ≤ K * (m + 1) ^ (d - 2) := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by linarith [abs_nonneg v]) (by linarith [le_max_right |u| |v|]) _) (by linarith)
            _ ≤ K * (2 * m) ^ (d - 2) := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by linarith) (by linarith) _) (by linarith)
            _ = K * 2 ^ (d - 2) * m ^ (d - 2) := by rw [mul_pow]; ring
        have hmd1 : m ^ (d - 1) = m * m ^ (d - 2) := by
          conv_lhs => rw [show d - 1 = (d - 2) + 1 by omega, pow_succ, mul_comm]
        have hmn2 : 1 ≤ m ^ (d - 2) := one_le_pow₀ hm1
        have h1 : m * m ^ (d - 2) ≤ 2 * |M ^ d * (n : ℤ)| + 4 * K * 2 ^ (d - 2) * m ^ (d - 2) := by
          linarith
        have h2 : 2 * |M ^ d * (n : ℤ)| ≤ 2 * |M ^ d * (n : ℤ)| * m ^ (d - 2) := by
          nlinarith [abs_nonneg (M ^ d * (n : ℤ))]
        have h3 : m * m ^ (d - 2) ≤ (2 * |M ^ d * (n : ℤ)| + 4 * K * 2 ^ (d - 2)) * m ^ (d - 2) := by
          linarith
        have h4 : m ≤ 2 * |M ^ d * (n : ℤ)| + 4 * K * 2 ^ (d - 2) :=
          le_of_mul_le_mul_right h3 (by omega : 0 < m ^ (d - 2))
        dsimp [B] at hgt
        have : (1 : ℤ) ≤ 2 ^ (d - 2) := one_le_pow₀ (by norm_num)
        nlinarith [abs_nonneg (M ^ d * (n : ℤ))]
      exact ⟨abs_le.mp ((le_max_left |u| |v|).trans hm_le_B),
             abs_le.mp ((le_max_right |u| |v|).trans hm_le_B)⟩
  exact (box.finite_toSet.preimage (Set.injOn_of_injective hemb_inj)).subset fun p hp => hmaps hp

end Core

-- ============================================================================
-- Section 6: Reduced hypotheses H1, H2, main reduction, and exact equivalence
-- ============================================================================

/-- Smooth positive-leading even-degree indecomposable core (`deg f >= 4`, `S.Finite` already proved). -/
def H1 : Prop :=
  ∀ f : Polynomial ℤ, 4 ≤ f.natDegree → Even f.natDegree → 0 < f.leadingCoeff →
    (∀ g h : Polynomial ℤ, 1 < g.natDegree → 1 < h.natDegree → f ≠ g.comp h) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      (∀ x y : ℂ, Polynomial.aeval x f + Polynomial.aeval y f = (n : ℂ) →
        Polynomial.aeval x f.derivative ≠ 0 ∨ Polynomial.aeval y f.derivative ≠ 0) →
      (({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).ncard : ℝ) ≤ C * (n : ℝ) ^ ε

/-- Smooth non-centrally-odd odd-degree indecomposable core (`deg f >= 5`, `S.Finite` already proved). -/
def H2 : Prop :=
  ∀ f : Polynomial ℤ, 5 ≤ f.natDegree → Odd f.natDegree →
    (¬ ∃ r s : ℚ, ∀ x : ℚ, Polynomial.aeval (r - x) f + Polynomial.aeval x f = s) →
    (∀ g h : Polynomial ℤ, 1 < g.natDegree → 1 < h.natDegree → f ≠ g.comp h) →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      (∀ x y : ℂ, Polynomial.aeval x f + Polynomial.aeval y f = (n : ℂ) →
        Polynomial.aeval x f.derivative ≠ 0 ∨ Polynomial.aeval y f.derivative ≠ 0) →
      (({p : ℤ × ℤ | f.eval p.1 + f.eval p.2 = (n : ℤ)}).ncard : ℝ) ≤ C * (n : ℝ) ^ ε

theorem main : H1 → H2 → OMA.R_mo_232574_R1.H2 := by
  intro h1 h2 f hf hne3 hind ε hε
  by_cases hdeg2 : f.natDegree = 2
  · exact quadratic_bound f hdeg2 ε hε
  · have hge4 : 4 ≤ f.natDegree := by omega
    obtain ⟨N₀, hsm⟩ := theory_smooth_large f hf
    rcases Nat.even_or_odd f.natDegree with heven | hodd
    · have hlcne : f.leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (fun hz => by simp [hz] at hf)
      rcases lt_or_gt_of_ne hlcne with hneg | hpos
      · exact even_neg_bound f (by omega) heven hneg ε hε
      · obtain ⟨C, hC, N, hN, hcnt⟩ := h1 f hge4 heven hpos hind ε hε
        refine ⟨C, hC, max N N₀, lt_of_lt_of_le hN (le_max_left _ _), ?_⟩
        intro n hn
        exact ⟨even_pos_finite f (by omega) heven hpos n,
          hcnt n (le_trans (le_max_left _ _) hn) (hsm n (le_trans (le_max_right _ _) hn))⟩
    · have hge5 : 5 ≤ f.natDegree := by
        obtain ⟨k, hk⟩ := hodd; omega
      by_cases hsym : ∃ r s : ℚ, ∀ x : ℚ, Polynomial.aeval (r - x) f + Polynomial.aeval x f = s
      · exact centrally_odd_bound f (by omega) hodd hsym ε hε
      · obtain ⟨C, hC, N, hN, hcnt⟩ := h2 f hge5 hodd hsym hind ε hε
        refine ⟨C, hC, max N N₀, lt_of_lt_of_le hN (le_max_left _ _), ?_⟩
        intro n hn
        exact ⟨odd_non_sym_finite f (by omega) hodd hsym n,
          hcnt n (le_trans (le_max_left _ _) hn) (hsm n (le_trans (le_max_right _ _) hn))⟩

theorem exact_equivalence : (H1 ∧ H2) ↔ OMA.R_mo_232574_R1.H2 := by
  refine ⟨fun ⟨h1, h2⟩ => main h1 h2, fun hR => ⟨?_, ?_⟩⟩
  · intro f hf _ _ hind ε hε
    obtain ⟨C, hC, N, hN, hb⟩ := hR f (by omega) (by omega) hind ε hε
    exact ⟨C, hC, N, hN, fun n hn _ => (hb n hn).2⟩
  · intro f hf _ _ hind ε hε
    obtain ⟨C, hC, N, hN, hb⟩ := hR f (by omega) (by omega) hind ε hε
    exact ⟨C, hC, N, hN, fun n hn _ => (hb n hn).2⟩

end OMA.R_mo_232574_R1_H2_R1
