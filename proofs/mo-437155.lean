import OMAStatements.S_mo_437155

open OMA.S_mo_437155
open Polynomial

namespace OMA.P_mo_437155

lemma rational_first (a b : ℝ) (s : ℚ) (A B d e : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hd : d ≠ 0) (he : e ≠ 0)
    (hA : a ^ d = A) (hB : b ^ e = B)
    (hs : a + b = (s : ℝ)) : ∃ q : ℚ, (q : ℝ) = a := by
  classical
  let z : ℂ := a
  let f : ℚ[X] := minpoly ℚ z
  have hA' : z ^ d = (A : ℂ) := by
    dsimp [z]
    exact_mod_cast hA
  have hb' : (s : ℂ) - z = (b : ℂ) := by
    dsimp [z]
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_sub]
    congr 1
    linarith
  have hB' : ((s : ℂ) - z) ^ e = (B : ℂ) := by
    rw [hb']
    exact_mod_cast hB
  have h₁ : aeval z (X ^ d - C (A : ℚ)) = 0 := by
    simp [hA']
  have h₂ : aeval z ((C s - X) ^ e - C (B : ℚ)) = 0 := by
    simp [hB']
  have hi : IsIntegral ℚ z := ⟨_, monic_X_pow_sub_C _ hd, h₁⟩
  have hf₁ : f ∣ X ^ d - C (A : ℚ) := minpoly.dvd ℚ z h₁
  have hf₂ : f ∣ (C s - X) ^ e - C (B : ℚ) := minpoly.dvd ℚ z h₂
  have uniq : ∀ w : ℂ, aeval w f = 0 → w = z := by
    intro w hw
    have h₃ := aeval_eq_zero_of_dvd_aeval_eq_zero hf₁ hw
    have h₄ := aeval_eq_zero_of_dvd_aeval_eq_zero hf₂ hw
    have hwA : w ^ d = (A : ℂ) := by simpa [sub_eq_zero] using h₃
    have hwB : ((s : ℂ) - w) ^ e = (B : ℂ) := by simpa [sub_eq_zero] using h₄
    have hna : ‖w‖ = a := by
      apply (pow_left_inj₀ (norm_nonneg w) ha.le hd).mp
      rw [← norm_pow, hwA, ← hA', norm_pow]
      simp [z, abs_of_nonneg ha.le]
    have hnb : ‖(s : ℂ) - w‖ = b := by
      apply (pow_left_inj₀ (norm_nonneg _) hb.le he).mp
      have hh : ((b : ℝ) : ℂ) ^ e = (B : ℂ) := by exact_mod_cast hB
      rw [← norm_pow, hwB, ← hh, norm_pow, Complex.norm_of_nonneg hb.le]
    have hr₁ := Complex.re_le_norm w
    have hr₂ := Complex.re_le_norm ((s : ℂ) - w)
    rw [hna] at hr₁
    rw [hnb] at hr₂
    rw [Complex.sub_re, ← Complex.ofReal_ratCast, Complex.ofReal_re] at hr₂
    have hr : w.re = a := by linarith
    have hsq := Complex.normSq_eq_norm_sq w
    rw [hna, Complex.normSq_apply, hr] at hsq
    have him : w.im = 0 := by nlinarith
    apply Complex.ext
    · simpa [z] using hr
    · simpa [z] using him
  have hsep : f.Separable := (minpoly.irreducible hi).separable
  have hcard : Fintype.card (f.rootSet ℂ) = f.natDegree :=
    card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have hle : Fintype.card (f.rootSet ℂ) ≤ 1 := by
    apply Fintype.card_le_one_iff.mpr
    intro x y
    apply Subtype.ext
    exact (uniq x (aeval_eq_zero_of_mem_rootSet x.property)).trans
      (uniq y (aeval_eq_zero_of_mem_rootSet y.property)).symm
  have hpos : 0 < f.natDegree := minpoly.natDegree_pos hi
  have heq : f.natDegree = 1 := by omega
  obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.mp (show (minpoly ℚ z).natDegree = 1 from heq)
  refine ⟨q, ?_⟩
  simpa [z] using congrArg Complex.re hq

lemma rpow_den (m : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    ((m : ℝ) ^ (x : ℝ)) ^ x.den = (m : ℝ) ^ x.num.toNat := by
  have hn : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hden : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have h : (x : ℝ) * (x.den : ℝ) = (x.num.toNat : ℝ) := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hden]
    exact_mod_cast (Int.toNat_of_nonneg hn).symm
  rw [h, Real.rpow_natCast]

lemma lattice_coord (m p : ℕ) (hp : 0 < m.factorization p)
    (x : ℚ) (hx : 0 ≤ x) (q : ℚ) (hq : (q : ℝ) = (m : ℝ) ^ (x : ℝ)) :
    ∃ i : ℤ, x = (i : ℚ) / (m.factorization p : ℚ) := by
  have hn : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hpow : q ^ x.den = (m : ℚ) ^ x.num.toNat := by
    exact_mod_cast (by rw [hq]; exact rpow_den m x hx :
      (q : ℝ) ^ x.den = (m : ℝ) ^ x.num.toNat)
  have hnum := congrArg (fun r : ℚ => r.num.natAbs) hpow
  simp only [Rat.num_pow, Int.natAbs_pow, Rat.num_natCast, Int.natAbs_natCast] at hnum
  have hval := congrArg (fun n : ℕ => n.factorization p) hnum
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
  refine ⟨(q.num.natAbs.factorization p : ℤ), ?_⟩
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hfac : (m.factorization p : ℚ) ≠ 0 := by positivity
  have hv : (x.den : ℚ) * (q.num.natAbs.factorization p : ℚ) =
      (x.num : ℚ) * (m.factorization p : ℚ) := by
    exact_mod_cast (show (x.den : ℤ) * (q.num.natAbs.factorization p : ℤ) =
      x.num * (m.factorization p : ℤ) by
        rw [← Int.toNat_of_nonneg hn]
        exact_mod_cast hval)
  rw [← Rat.num_div_den x]
  push_cast
  apply (div_eq_div_iff hden hfac).mpr
  linarith

end OMA.P_mo_437155

open OMA.P_mo_437155

theorem OMA.solution : type_of% @OMA.S_mo_437155.main := by
  intro m n hm hn
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨r, hr, hrn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have hmp := hp.factorization_pos_of_dvd (show m ≠ 0 by omega) hpm
  have hnr := hr.factorization_pos_of_dvd (show n ≠ 0 by omega) hrn
  let c : ℚˣ := Units.mk0 ((m.factorization p : ℚ)⁻¹) (by positivity)
  let d : ℚˣ := Units.mk0 ((n.factorization r : ℚ)⁻¹) (by positivity)
  refine ⟨0, (Module.Basis.finTwoProd ℚ).unitsSMul ![c,d], ?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy,k,hk⟩
  let a : ℝ := (m : ℝ) ^ (x : ℝ)
  let b : ℝ := (n : ℝ) ^ (y : ℝ)
  let s : ℚ := (m * n + 1 : ℕ) * (k : ℚ)
  have ha : 0 < a := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < m by omega)) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  have hs : a + b = (s : ℝ) := by simpa [a,b,s] using hk
  have hA : a ^ x.den = (m ^ x.num.toNat : ℕ) := by simpa [a] using rpow_den m x hx
  have hB : b ^ y.den = (n ^ y.num.toNat : ℕ) := by simpa [b] using rpow_den n y hy
  obtain ⟨q,hq⟩ := rational_first a b s _ _ _ _ ha hb x.den_ne_zero y.den_ne_zero hA hB hs
  obtain ⟨t,ht⟩ := rational_first b a s _ _ _ _ hb ha y.den_ne_zero x.den_ne_zero hB hA (by linarith)
  obtain ⟨i,hi⟩ := lattice_coord m p hmp x hx q hq
  obtain ⟨j,hj⟩ := lattice_coord n r hnr y hy t ht
  refine ⟨i,j,?_⟩
  rw [hi,hj]
  simp [Module.Basis.unitsSMul_apply, Units.smul_def, c,d, div_eq_mul_inv, mul_comm]
