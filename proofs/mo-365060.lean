import OMAStatements.S_mo_365060
import Mathlib

namespace OMA.W23P365060
open OMA.S_mo_365060
open Finset

lemma w23_dvd_iff (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (p : ℕ) (s s' : ℤ)
    (h : (s : ZMod p) = (s' : ZMod p)) :
    (p : ℤ) ∣ evalUniPoly C m a s ↔ (p : ℤ) ∣ evalUniPoly C m a s' := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  unfold evalUniPoly
  push_cast
  rw [h]

lemma w23_card_roots {R : Type} [CommRing R] [IsDomain R] (C : R) (hC : C ≠ 0) (m : ℕ)
    (a : Fin m → R) (Z : Finset R) (hZ : ∀ z ∈ Z, C * z ^ m + ∑ i, a i * z ^ (i : ℕ) = 0) :
    #Z ≤ m := by
  classical
  set f : Polynomial R := Polynomial.C C * Polynomial.X ^ m +
    ∑ i : Fin m, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ) with hf
  have hcoeff : f.coeff m = C := by
    rw [hf, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    simp only [if_true]
    rw [Finset.sum_eq_zero, add_zero]
    intro i _
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  have hf0 : f ≠ 0 := by
    intro h; rw [h, Polynomial.coeff_zero] at hcoeff; exact hC hcoeff.symm
  have hdeg : f.natDegree ≤ m := by
    rw [hf]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_C_mul_X_pow_le _ _
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans i.2.le
  refine le_trans (Polynomial.card_le_degree_of_subset_roots ?_) hdeg
  intro z hz
  rw [Polynomial.mem_roots hf0, Polynomial.IsRoot, hf]
  simp only [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact hZ z hz

lemma w23_rho_one (C : ℤ) (m : ℕ) (a : Fin m → ℤ) : #(uniModRoots C m a 1) ≤ 1 :=
  (Finset.card_le_univ _).trans (by simp)

lemma w23_rho_prime (C : ℤ) (hC : C ≠ 0) (m : ℕ) (hm : 1 ≤ m) (a : Fin m → ℤ) (p : ℕ)
    (hp : p.Prime) :
    #(uniModRoots C m a p) ≤ Nat.gcd C.natAbs p * m := by
  classical
  by_cases hpC : (p : ℤ) ∣ C
  · have : Nat.gcd C.natAbs p = p := Nat.gcd_eq_right (Int.natCast_dvd.mp hpC)
    rw [this]
    calc #(uniModRoots C m a p) ≤ Fintype.card (Fin p) := Finset.card_le_univ _
      _ = p := Fintype.card_fin p
      _ ≤ p * m := Nat.le_mul_of_pos_right p hm
  · have hcop : Nat.gcd C.natAbs p = 1 := by
      have := (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => hpC (Int.natCast_dvd.mpr h))
      exact Nat.Coprime.symm this
    rw [hcop, one_mul]
    haveI : Fact p.Prime := ⟨hp⟩
    have hC' : (C : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hpC
    have h1 : #((uniModRoots C m a p).image (fun t : Fin p => ((t : ℕ) : ZMod p))) ≤ m := by
      apply w23_card_roots (C : ZMod p) hC' m (fun i => (a i : ZMod p))
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      simp only [uniModRoots, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have := ht p hp dvd_rfl
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at this
      unfold evalUniPoly at this
      push_cast at this
      exact this
    rwa [Finset.card_image_of_injective] at h1
    intro t t' h
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    rw [Nat.mod_eq_of_lt t.2, Nat.mod_eq_of_lt t'.2] at this
    exact Fin.ext this

lemma w23_rho_mul (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (huv : Nat.Coprime u v) :
    #(uniModRoots C m a (u * v)) ≤ #(uniModRoots C m a u) * #(uniModRoots C m a v) := by
  classical
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun t => ((⟨t.val % u, Nat.mod_lt _ hu⟩ : Fin u),
    (⟨t.val % v, Nat.mod_lt _ hv⟩ : Fin v))) (fun t ht => ?_) (fun t _ t' _ h => ?_)
  · simp only [uniModRoots, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.coe_filter, Set.mem_setOf_eq] at ht
    simp only [Finset.mem_coe, Finset.mem_product, uniModRoots, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro p hp hpu
      have h := ht p hp (Dvd.dvd.mul_right hpu v)
      rw [w23_dvd_iff C m a p _ (t.val : ℤ)]
      · exact h
      · rw [ZMod.intCast_eq_intCast_iff]
        push_cast
        exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hpu) (Int.mod_modEq _ _)
    · intro p hp hpv
      have h := ht p hp (Dvd.dvd.mul_left hpv u)
      rw [w23_dvd_iff C m a p _ (t.val : ℤ)]
      · exact h
      · rw [ZMod.intCast_eq_intCast_iff]
        push_cast
        exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hpv) (Int.mod_modEq _ _)
  · simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    have h1 : t.val ≡ t'.val [MOD u * v] :=
      (Nat.modEq_and_modEq_iff_modEq_mul huv).mp ⟨h.1, h.2⟩
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h1 t.2 t'.2)

theorem w23_part1 : ∀ (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (q : ℕ),
      C ≠ 0 → 1 ≤ m → IsSquarefreeNat q →
      (uniModRoots C m a q).card ≤ Nat.gcd C.natAbs q * m ^ q.primeFactors.card := by
  intro C m a q hC hm hq
  induction q using Nat.recOnPrimeCoprime with
  | zero => exact absurd hq.1 (lt_irrefl 0)
  | prime_pow p n hp =>
    have hn : n ≤ 1 := by
      by_contra h
      exact hq.2 p hp (pow_dvd_pow p (by omega))
    interval_cases n
    · simp only [pow_zero, Nat.gcd_one_right, Nat.primeFactors_one, Finset.card_empty, one_mul]
      exact w23_rho_one C m a
    · rw [pow_one, Nat.Prime.primeFactors hp, Finset.card_singleton, pow_one]
      exact w23_rho_prime C hC m hm a p hp
  | coprime u v hu hv huv ihu ihv =>
    have hsu : IsSquarefreeNat u := ⟨by omega, fun p hp h => hq.2 p hp (h.mul_right v)⟩
    have hsv : IsSquarefreeNat v := ⟨by omega, fun p hp h => hq.2 p hp (h.mul_left u)⟩
    calc #(uniModRoots C m a (u * v)) ≤ #(uniModRoots C m a u) * #(uniModRoots C m a v) :=
          w23_rho_mul C m a u v (by omega) (by omega) huv
      _ ≤ (Nat.gcd C.natAbs u * m ^ u.primeFactors.card) *
            (Nat.gcd C.natAbs v * m ^ v.primeFactors.card) :=
          Nat.mul_le_mul (ihu hsu) (ihv hsv)
      _ = Nat.gcd C.natAbs (u * v) * m ^ (u * v).primeFactors.card := by
          rw [Nat.Coprime.gcd_mul _ huv, Nat.Coprime.primeFactors_mul huv,
            Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors huv), pow_add]
          ring

lemma w23_clear (d : ℕ) (Q : MvPolynomial (Fin d) ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ P : MvPolynomial (Fin d) ℤ,
      MvPolynomial.map (Int.castRingHom ℚ) P = (D : MvPolynomial (Fin d) ℚ) * Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.den, c.den_pos, MvPolynomial.C c.num, ?_⟩
    rw [MvPolynomial.map_C, ← map_natCast (MvPolynomial.C (σ := Fin d) (R := ℚ)), ← map_mul]
    congr 1
    rw [mul_comm]
    exact_mod_cast c.mul_den_eq_num.symm
  | add p q hp hq =>
    obtain ⟨D1, hD1, P1, h1⟩ := hp
    obtain ⟨D2, hD2, P2, h2⟩ := hq
    refine ⟨D1 * D2, Nat.mul_pos hD1 hD2,
      (D2 : MvPolynomial (Fin d) ℤ) * P1 + (D1 : MvPolynomial (Fin d) ℤ) * P2, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, h1, h2]
    push_cast; ring
  | mul_X p i hp =>
    obtain ⟨D, hD, P, h⟩ := hp
    refine ⟨D, hD, P * MvPolynomial.X i, ?_⟩
    rw [map_mul, MvPolynomial.map_X, h]; ring

theorem w23_part3 : ∀ (d k : ℕ) (m : Fin k → ℕ)
      (Q : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℚ),
      ∃ (C : ℤ) (P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ),
        0 < C ∧
        ∀ (j : Fin k) (x : Fin d → ℤ) (t : ℤ),
          (evalTriangular C (m j) (P j) x t : ℚ) =
            (C : ℚ) * ((t : ℚ) ^ m j +
              ∑ s : Fin (m j),
                MvPolynomial.eval (fun i => (x i : ℚ)) (Q j s) * (t : ℚ) ^ s.val) := by
  intro d k m Q
  choose D hD P' hP' using fun j s => w23_clear d (Q j s)
  set Cn : ℕ := ∏ j, ∏ s, D j s with hCn_def
  have hCn : 0 < Cn := Finset.prod_pos fun j _ => Finset.prod_pos fun s _ => hD j s
  have hdvd : ∀ j s, D j s ∣ Cn := fun j s =>
    (Finset.dvd_prod_of_mem (D j) (Finset.mem_univ s)).trans
      (Finset.dvd_prod_of_mem (fun j => ∏ s, D j s) (Finset.mem_univ j))
  have key : ∀ (x : Fin d → ℤ) (P : MvPolynomial (Fin d) ℤ),
      ((MvPolynomial.eval x P : ℤ) : ℚ) =
        MvPolynomial.eval (fun i => (x i : ℚ)) (MvPolynomial.map (Int.castRingHom ℚ) P) := by
    intro x P
    rw [MvPolynomial.eval_map]
    exact MvPolynomial.eval₂_comp (Int.castRingHom ℚ) x P
  refine ⟨Cn, fun j s => ((Cn / D j s : ℕ) : MvPolynomial (Fin d) ℤ) * P' j s,
    by exact_mod_cast hCn, ?_⟩
  intro j x t
  have hterm : ∀ s, ((MvPolynomial.eval x (((Cn / D j s : ℕ) : MvPolynomial (Fin d) ℤ) *
      P' j s) : ℤ) : ℚ) = (Cn : ℚ) * MvPolynomial.eval (fun i => (x i : ℚ)) (Q j s) := by
    intro s
    rw [key, map_mul, map_natCast, hP' j s, map_mul, map_mul, map_natCast, map_natCast,
      ← mul_assoc]
    congr 1
    exact_mod_cast Nat.div_mul_cancel (hdvd j s)
  unfold evalTriangular
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sum, Int.cast_pow, hterm, Int.cast_natCast]
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => by ring

lemma w23_omega_bound (c : ℝ) (hc : 1 ≤ c) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 0 < n → c ^ n.primeFactors.card ≤ A * (n : ℝ) ^ δ := by
  classical
  set T : ℕ := ⌈c ^ δ⁻¹⌉₊ with hT
  refine ⟨c ^ T, by positivity, fun n hn => ?_⟩
  have hc0 : 0 ≤ c := by linarith
  have h1 : ∀ p ∈ n.primeFactors, c ≤ (if p < T then c else 1) * (p : ℝ) ^ δ := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    split_ifs with h
    · have := Real.one_le_rpow hp1 hδ.le
      nlinarith
    · rw [one_mul]
      have hTp : c ^ δ⁻¹ ≤ (p : ℝ) := by
        have : (T : ℝ) ≤ p := by exact_mod_cast (not_lt.mp h)
        exact (Nat.le_ceil _).trans this
      calc c = (c ^ δ⁻¹) ^ δ := (Real.rpow_inv_rpow hc0 hδ.ne').symm
        _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hTp hδ.le
  calc c ^ n.primeFactors.card = ∏ p ∈ n.primeFactors, c := (Finset.prod_const c).symm
    _ ≤ ∏ p ∈ n.primeFactors, ((if p < T then c else 1) * (p : ℝ) ^ δ) :=
        Finset.prod_le_prod (fun _ _ => hc0) h1
    _ = (∏ p ∈ n.primeFactors, (if p < T then c else 1)) *
          ∏ p ∈ n.primeFactors, (p : ℝ) ^ δ := Finset.prod_mul_distrib
    _ ≤ c ^ T * (n : ℝ) ^ δ := by
        apply mul_le_mul
        · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
          apply pow_le_pow_right₀ hc
          calc #({p ∈ n.primeFactors | p < T}) ≤ #(Finset.range T) :=
                Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
            _ = T := Finset.card_range T
        · rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
          apply Real.rpow_le_rpow (by positivity) _ hδ.le
          rw [← Nat.cast_prod]
          exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
        · exact Finset.prod_nonneg fun p _ => by positivity
        · positivity

lemma w23_sqf (q : ℕ) (h : IsSquarefreeNat q) : Squarefree q :=
  Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp => h.2 p hp (by rw [sq]; exact hpp)

lemma w23_card_sqfree_div (n : ℕ) (hn : n ≠ 0) (s : Finset ℕ) (hs : s ⊆ n.divisors)
    (hsq : ∀ q ∈ s, IsSquarefreeNat q) : #s ≤ 2 ^ n.primeFactors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_le_card_of_injOn (fun q => q.primeFactors) (fun q hq => ?_)
    (fun q hq q' hq' h => ?_)
  · simp only [Finset.mem_coe, Finset.mem_powerset]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (hs hq)) hn
  · simp only at h
    rw [← Nat.prod_primeFactors_of_squarefree (w23_sqf q (hsq q hq)),
      ← Nat.prod_primeFactors_of_squarefree (w23_sqf q' (hsq q' hq')), h]

lemma w23_poly_growth {d : ℕ} (P : MvPolynomial (Fin d) ℤ) :
    ∃ H D : ℕ, ∀ y : ℝ, 1 ≤ y → ∀ x : Fin d → ℤ, (∀ i, |(x i : ℝ)| ≤ y) →
      |((MvPolynomial.eval x P : ℤ) : ℝ)| ≤ H * y ^ D := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs, 0, fun y hy x hx => ?_⟩
    simp [Nat.cast_natAbs]
  | add p q hp hq =>
    obtain ⟨H1, D1, h1⟩ := hp
    obtain ⟨H2, D2, h2⟩ := hq
    refine ⟨H1 + H2, D1 + D2, fun y hy x hx => ?_⟩
    have e1 := h1 y hy x hx
    have e2 := h2 y hy x hx
    have p1 : y ^ D1 ≤ y ^ (D1 + D2) := pow_le_pow_right₀ hy (by omega)
    have p2 : y ^ D2 ≤ y ^ (D1 + D2) := pow_le_pow_right₀ hy (by omega)
    rw [map_add, Int.cast_add]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ (H1 : ℝ) * y ^ D1 + H2 * y ^ D2 := add_le_add e1 e2
      _ ≤ (H1 : ℝ) * y ^ (D1 + D2) + H2 * y ^ (D1 + D2) := by gcongr
      _ = ((H1 + H2 : ℕ) : ℝ) * y ^ (D1 + D2) := by push_cast; ring
  | mul_X p i hp =>
    obtain ⟨H, D, h⟩ := hp
    refine ⟨H, D + 1, fun y hy x hx => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, Int.cast_mul, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (h y hy x hx) (hx i) (abs_nonneg _) (by positivity)

lemma w23_tri_growth {d k : ℕ} (C : ℤ) (m : Fin k → ℕ)
    (P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ) :
    ∃ H D : ℕ, ∀ j : Fin k, ∀ y : ℝ, 1 ≤ y → ∀ x : Fin d → ℤ, (∀ i, |(x i : ℝ)| ≤ y) →
      ∀ t : ℤ, |(t : ℝ)| ≤ y →
      |((evalTriangular C (m j) (P j) x t : ℤ) : ℝ)| ≤ H * y ^ D := by
  choose Hs Ds hs using fun j (s : Fin (m j)) => w23_poly_growth (P j s)
  refine ⟨C.natAbs + ∑ j, ∑ s, Hs j s, ∑ j, (m j + ∑ s, Ds j s), fun j y hy x hx t ht => ?_⟩
  set D := ∑ j, (m j + ∑ s, Ds j s) with hD
  have hjD : m j + ∑ s, Ds j s ≤ D :=
    Finset.single_le_sum (f := fun j => m j + ∑ s, Ds j s) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have hmD : m j ≤ D := le_trans (Nat.le_add_right _ _) hjD
  have hDs : ∀ s : Fin (m j), Ds j s + s ≤ D := by
    intro s
    have : Ds j s ≤ ∑ s, Ds j s :=
      Finset.single_le_sum (f := Ds j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    have := s.2
    omega
  have hy0 : 0 ≤ y := by linarith
  have hHj : ∑ s, Hs j s ≤ ∑ j, ∑ s, Hs j s :=
    Finset.single_le_sum (f := fun j => ∑ s, Hs j s) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have hterm : ∀ s : Fin (m j), |((MvPolynomial.eval x (P j s) : ℤ) : ℝ) * (t : ℝ) ^ (s : ℕ)|
      ≤ Hs j s * y ^ D := by
    intro s
    rw [abs_mul, abs_pow]
    calc |((MvPolynomial.eval x (P j s) : ℤ) : ℝ)| * |(t:ℝ)| ^ (s : ℕ)
        ≤ (Hs j s * y ^ Ds j s) * y ^ (s : ℕ) :=
          mul_le_mul (hs j s y hy x hx) (pow_le_pow_left₀ (abs_nonneg _) ht _) (by positivity)
            (by positivity)
      _ = Hs j s * y ^ (Ds j s + s) := by rw [pow_add]; ring
      _ ≤ Hs j s * y ^ D := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_right₀ hy (hDs s)
  have hC : |(C : ℝ) * (t : ℝ) ^ m j| ≤ (C.natAbs : ℝ) * y ^ D := by
    rw [abs_mul, abs_pow, Nat.cast_natAbs, Int.cast_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc |(t:ℝ)| ^ m j ≤ y ^ m j := pow_le_pow_left₀ (abs_nonneg _) ht _
      _ ≤ y ^ D := pow_le_pow_right₀ hy hmD
  unfold evalTriangular
  rw [Int.cast_add, Int.cast_sum]
  simp only [Int.cast_mul, Int.cast_pow]
  calc _ ≤ |(C : ℝ) * (t : ℝ) ^ m j| +
        ∑ s, |((MvPolynomial.eval x (P j s) : ℤ) : ℝ) * (t : ℝ) ^ (s : ℕ)| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ (C.natAbs : ℝ) * y ^ D + ∑ s, (Hs j s : ℝ) * y ^ D :=
        add_le_add hC (Finset.sum_le_sum fun s _ => hterm s)
    _ = ((C.natAbs + ∑ s, Hs j s : ℕ) : ℝ) * y ^ D := by
        push_cast; rw [add_mul, Finset.sum_mul]
    _ ≤ ((C.natAbs + ∑ j, ∑ s, Hs j s : ℕ) : ℝ) * y ^ D := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.add_le_add_left hHj _

open Classical in
noncomputable def w23T (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (q N : ℕ) : Finset ℤ :=
  (Finset.Icc (-(N : ℤ)) N).filter
    (fun t => ∀ p : ℕ, p.Prime → p ∣ q → (p : ℤ) ∣ evalUniPoly C m a t)

lemma w23_mem_T {C : ℤ} {m : ℕ} {a : Fin m → ℤ} {q N : ℕ} {t : ℤ} :
    t ∈ w23T C m a q N ↔ (-(N : ℤ) ≤ t ∧ t ≤ N) ∧
      ∀ p : ℕ, p.Prime → p ∣ q → (p : ℤ) ∣ evalUniPoly C m a t := by
  classical
  simp only [w23T, Finset.mem_filter, Finset.mem_Icc]

lemma w23_count (C : ℤ) (m : ℕ) (a : Fin m → ℤ) (q N : ℕ) (hq : 0 < q) :
    #(w23T C m a q N) ≤ ((2 * N + 1) / q + 1) * #(uniModRoots C m a q) := by
  classical
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hlt : ∀ t : ℤ, (t % q).toNat < q := by
    intro t
    have h1 := Int.emod_lt_of_pos t hq'
    have h2 := Int.emod_nonneg t hq'.ne'
    omega
  set f : ℤ → Fin q := fun t => ⟨(t % q).toNat, hlt t⟩ with hf
  have himg : (w23T C m a q N).image f ⊆ uniModRoots C m a q := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    rw [w23_mem_T] at ht
    simp only [uniModRoots, Finset.mem_filter, Finset.mem_univ, true_and]
    intro p hp hpq
    rw [w23_dvd_iff C m a p _ t]
    · exact ht.2 p hp hpq
    · rw [hf]
      simp only
      rw [Int.toNat_of_nonneg (Int.emod_nonneg t hq'.ne'), ZMod.intCast_eq_intCast_iff]
      exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hpq) (Int.mod_modEq _ _)
  calc #(w23T C m a q N) ≤ ((2 * N + 1) / q + 1) * #((w23T C m a q N).image f) := by
        apply Finset.card_le_mul_card_image
        intro b _
        set g : ℤ → ℕ := fun t => ((t + N) / q).toNat with hg
        calc #({t ∈ w23T C m a q N | f t = b}) ≤ #(Finset.range ((2 * N + 1) / q + 1)) := by
              apply Finset.card_le_card_of_injOn g
              · intro t ht
                rw [Finset.mem_coe, Finset.mem_filter, w23_mem_T] at ht
                rw [Finset.mem_coe, Finset.mem_range, hg]
                simp only
                have h3 : (t + N) / q ≤ (((2 * N + 1) / q : ℕ) : ℤ) := by
                  rw [Int.natCast_div]
                  push_cast
                  exact Int.ediv_le_ediv hq' (by omega)
                have := Int.toNat_le.mpr h3
                omega
              · intro t ht t' ht' h
                rw [Finset.mem_coe, Finset.mem_filter, w23_mem_T] at ht ht'
                have e1 : t % q = t' % q := by
                  have := ht.2.trans ht'.2.symm
                  rw [hf, Fin.mk.injEq] at this
                  have a1 := Int.emod_nonneg t hq'.ne'
                  have a2 := Int.emod_nonneg t' hq'.ne'
                  omega
                have e2 : (t + N) / q = (t' + N) / q := by
                  simp only [hg] at h
                  have a1 : 0 ≤ (t + N) / q := Int.ediv_nonneg (by omega) hq'.le
                  have a2 : 0 ≤ (t' + N) / q := Int.ediv_nonneg (by omega) hq'.le
                  omega
                have e3 : (t + N) % q = (t' + N) % q := by
                  rw [Int.add_emod, e1, ← Int.add_emod]
                have k1 := Int.mul_ediv_add_emod (t + N) q
                have k2 := Int.mul_ediv_add_emod (t' + N) q
                rw [e2, e3] at k1
                linarith
          _ = (2 * N + 1) / q + 1 := Finset.card_range _
    _ ≤ ((2 * N + 1) / q + 1) * #(uniModRoots C m a q) :=
        Nat.mul_le_mul_left _ (Finset.card_le_card himg)

noncomputable def w23box (n N : ℕ) : Finset (Fin n → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(N:ℤ)) N)

lemma w23_card_box (n N : ℕ) : #(w23box n N) = (2 * N + 1) ^ n := by
  rw [w23box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  omega

noncomputable def w23Ssum {d k : ℕ} (N : ℕ) (U : (Fin d → ℤ) → Finset (Fin k → ℤ)) :
    Finset (Fin (d + k) → ℤ) :=
  (w23box d N).biUnion (fun x => (U x).image (fun t => Fin.append x t))

lemma w23_card_Ssum {d k : ℕ} (N : ℕ) (U : (Fin d → ℤ) → Finset (Fin k → ℤ)) (β : ℕ)
    (hU : ∀ x, #(U x) ≤ β) : #(w23Ssum N U) ≤ (2 * N + 1) ^ d * β := by
  unfold w23Ssum
  calc _ ≤ ∑ x ∈ w23box d N, #((U x).image (fun t => Fin.append x t)) := Finset.card_biUnion_le
    _ ≤ ∑ x ∈ w23box d N, β := Finset.sum_le_sum fun x _ => Finset.card_image_le.trans (hU x)
    _ = _ := by rw [Finset.sum_const, w23_card_box, smul_eq_mul]

lemma w23_mem_Ssum {d k : ℕ} (N : ℕ) (U : (Fin d → ℤ) → Finset (Fin k → ℤ))
    (a : Fin (d + k) → ℤ) (hx : (fun i => a (Fin.castAdd k i)) ∈ w23box d N)
    (ht : (fun j => a (Fin.natAdd d j)) ∈ U (fun i => a (Fin.castAdd k i))) :
    a ∈ w23Ssum N U :=
  Finset.mem_biUnion.mpr ⟨_, hx, Finset.mem_image.mpr ⟨_, ht, Fin.append_castAdd_natAdd⟩⟩

lemma w23_card_Ssum_real {d k : ℕ} (N : ℕ) (U : (Fin d → ℤ) → Finset (Fin k → ℤ)) (β : ℝ)
    (hU : ∀ x ∈ w23box d N, (#(U x) : ℝ) ≤ β) :
    (#(w23Ssum N U) : ℝ) ≤ (2 * N + 1 : ℝ) ^ d * β := by
  unfold w23Ssum
  calc (#((w23box d N).biUnion (fun x => (U x).image (fun t => Fin.append x t))) : ℝ)
      ≤ ∑ x ∈ w23box d N, (#((U x).image (fun t => Fin.append x t)) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ x ∈ w23box d N, β := Finset.sum_le_sum fun x hx =>
        (by exact_mod_cast Finset.card_image_le :
          (#((U x).image (fun t => Fin.append x t)) : ℝ) ≤ #(U x)).trans (hU x hx)
    _ = _ := by rw [Finset.sum_const, w23_card_box, nsmul_eq_mul]; push_cast; ring

lemma w23_dvd_of_primes (q : ℕ) (hq : IsSquarefreeNat q) (z : ℤ)
    (h : ∀ p : ℕ, p.Prime → p ∣ q → (p : ℤ) ∣ z) : q ∣ z.natAbs := by
  rw [← Nat.prod_primeFactors_of_squarefree (w23_sqf q hq)]
  apply Finset.prod_primes_dvd
  · intro p hp; exact (Nat.prime_of_mem_primeFactors hp).prime
  · intro p hp
    exact Int.natCast_dvd.mp
      (h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))

lemma w23_sum_q (k : ℕ) (hk : 2 ≤ k) (M : ℝ) (hM : 1 ≤ M) (Qs : Finset ℕ) (L : ℕ)
    (hQ : ∀ q ∈ Qs, M < q ∧ q < L) :
    ∑ q ∈ Qs, ((q : ℝ) ^ k)⁻¹ ≤ 2 / M ^ (k - 1) := by
  have hM0 : 0 < M := by linarith
  have hsub : Qs ⊆ Finset.Ioo ⌊M⌋₊ L := fun q hq =>
    Finset.mem_Ioo.mpr ⟨(Nat.floor_lt hM0.le).mpr (hQ q hq).1, (hQ q hq).2⟩
  have hterm : ∀ q ∈ Finset.Ioo ⌊M⌋₊ L,
      ((q : ℝ) ^ k)⁻¹ ≤ ((q : ℝ) ^ 2)⁻¹ * (M ^ (k - 2))⁻¹ := by
    intro q hq
    have hq1 : M < q := by
      have := (Finset.mem_Ioo.mp hq).1
      have h2 := Nat.lt_floor_add_one M
      have : ((⌊M⌋₊ + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast this
      push_cast at this
      linarith
    have hqpos : (0 : ℝ) < q := by linarith
    rw [← mul_inv]
    apply inv_anti₀ (by positivity)
    calc (q : ℝ) ^ 2 * M ^ (k - 2) ≤ (q : ℝ) ^ 2 * (q : ℝ) ^ (k - 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0.le hq1.le _) (by positivity)
      _ = (q : ℝ) ^ k := by rw [← pow_add]; congr 1; omega
  calc ∑ q ∈ Qs, ((q : ℝ) ^ k)⁻¹ ≤ ∑ q ∈ Finset.Ioo ⌊M⌋₊ L, ((q : ℝ) ^ k)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ q ∈ Finset.Ioo ⌊M⌋₊ L, ((q : ℝ) ^ 2)⁻¹ * (M ^ (k - 2))⁻¹ := Finset.sum_le_sum hterm
    _ = (∑ q ∈ Finset.Ioo ⌊M⌋₊ L, ((q : ℝ) ^ 2)⁻¹) * (M ^ (k - 2))⁻¹ := by rw [Finset.sum_mul]
    _ ≤ (2 / (⌊M⌋₊ + 1)) * (M ^ (k - 2))⁻¹ := by
        apply mul_le_mul_of_nonneg_right (sum_Ioo_inv_sq_le _ _) (by positivity)
    _ ≤ (2 / M) * (M ^ (k - 2))⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_left (by norm_num) hM0 (Nat.lt_floor_add_one M).le
    _ = 2 / M ^ (k - 1) := by
        rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
        field_simp

lemma w23_small_slice {k : ℕ} (C : ℤ) (hC : C ≠ 0) (m : Fin k → ℕ) (hm : ∀ j, 1 ≤ m j)
    (a : ∀ j, Fin (m j) → ℤ) (q N : ℕ) (hq : IsSquarefreeNat q) (hqN : q ≤ 2 * N + 1) :
    (#(Fintype.piFinset (fun j => w23T C (m j) (a j) q N)) : ℝ) ≤
      (2 * C.natAbs * (2 * N + 1 : ℝ) / q) ^ k * ((∏ j, m j : ℕ) : ℝ) ^ q.primeFactors.card := by
  rw [Fintype.card_piFinset, Nat.cast_prod]
  rw [show (2 * C.natAbs * (2 * N + 1 : ℝ) / q) ^ k * ((∏ j, m j : ℕ) : ℝ) ^ q.primeFactors.card
      = ∏ j, ((2 * C.natAbs * (2 * N + 1 : ℝ) / q) * (m j : ℝ) ^ q.primeFactors.card) by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_prod, Finset.prod_pow]]
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro j _
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.1
  have h1 := w23_count C (m j) (a j) q N hq.1
  have h2 := w23_part1 C (m j) (a j) q hC (hm j) hq
  have h3 : (((2 * N + 1) / q + 1 : ℕ) : ℝ) ≤ 2 * (2 * N + 1 : ℝ) / q := by
    push_cast
    have e1 : (((2 * N + 1) / q : ℕ) : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) / q := Nat.cast_div_le
    have e2 : (1 : ℝ) ≤ (2 * N + 1 : ℝ) / q := by
      rw [le_div_iff₀ hq0]; have : (q : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast hqN
      push_cast at this; linarith
    push_cast at e1
    rw [mul_div_assoc]
    linarith
  have h4 : ((#(uniModRoots C (m j) (a j) q) : ℕ) : ℝ) ≤
      C.natAbs * (m j : ℝ) ^ q.primeFactors.card := by
    have : #(uniModRoots C (m j) (a j) q) ≤ C.natAbs * m j ^ q.primeFactors.card :=
      h2.trans (Nat.mul_le_mul_right _ (Nat.gcd_le_left _ (Int.natAbs_pos.mpr hC)))
    exact_mod_cast this
  calc (#(w23T C (m j) (a j) q N) : ℝ)
      ≤ (((2 * N + 1) / q + 1 : ℕ) : ℝ) * #(uniModRoots C (m j) (a j) q) := by exact_mod_cast h1
    _ ≤ (2 * (2 * N + 1 : ℝ) / q) * (C.natAbs * (m j : ℝ) ^ q.primeFactors.card) :=
        mul_le_mul h3 h4 (by positivity) (by positivity)
    _ = _ := by ring

lemma w23_large_piece {k : ℕ} (C : ℤ) (hC : C ≠ 0) (m : Fin k → ℕ) (hm : ∀ j, 1 ≤ m j)
    (a : ∀ j, Fin (m j) → ℤ) (q N n : ℕ) (hq : IsSquarefreeNat q) (hqN : 2 * N + 1 < q)
    (hqn : q ∣ n) (hn : n ≠ 0) (j₀ : Fin k) (t₀ : ℤ) :
    #(Fintype.piFinset (fun j => if j = j₀ then {t₀} else w23T C (m j) (a j) q N)) ≤
      C.natAbs ^ k * (∏ j, m j) ^ n.primeFactors.card := by
  rw [Fintype.card_piFinset]
  rw [show C.natAbs ^ k * (∏ j, m j) ^ n.primeFactors.card =
      ∏ j, (C.natAbs * m j ^ n.primeFactors.card) by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow]]
  apply Finset.prod_le_prod'
  intro j _
  have hω : q.primeFactors.card ≤ n.primeFactors.card :=
    Finset.card_le_card (Nat.primeFactors_mono hqn hn)
  have hC1 : 0 < C.natAbs := Int.natAbs_pos.mpr hC
  have hmj : m j ^ q.primeFactors.card ≤ m j ^ n.primeFactors.card := Nat.pow_le_pow_right (hm j) hω
  split_ifs with h
  · rw [Finset.card_singleton]
    exact Nat.mul_pos hC1 (Nat.pow_pos (hm j))
  · have h1 := w23_count C (m j) (a j) q N hq.1
    rw [Nat.div_eq_of_lt hqN, zero_add, one_mul] at h1
    have h2 := w23_part1 C (m j) (a j) q hC (hm j) hq
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ C.natAbs * m j ^ q.primeFactors.card := Nat.mul_le_mul_right _ (Nat.gcd_le_left _ hC1)
      _ ≤ _ := Nat.mul_le_mul_left _ hmj

lemma w23_box_of_mem {d k : ℕ} {C : ℤ} {m : Fin k → ℕ}
    {P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ} {B : Set (Fin (d + k) → ℝ)}
    {r M R₀ : ℝ} (hr : 1 ≤ r) (hB : ∀ b ∈ B, ∀ i, |b i| ≤ R₀) (a : Fin (d + k) → ℤ)
    (ha : a ∈ ekedahlSieveSet d k C m P B r M) :
    ∀ i, -(⌊r * R₀⌋₊ : ℤ) ≤ a i ∧ a i ≤ ⌊r * R₀⌋₊ := by
  obtain ⟨⟨b, hb, hab⟩, _⟩ := ha
  intro i
  have h1 : ((a i).natAbs : ℝ) ≤ r * R₀ := by
    rw [Nat.cast_natAbs, Int.cast_abs, hab i, abs_mul, abs_of_pos (by linarith : (0:ℝ) < r)]
    exact mul_le_mul_of_nonneg_left (hB b hb i) (by linarith)
  have h2 := Nat.le_floor h1
  omega

open Classical in
noncomputable def w23divsq (N n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun q => IsSquarefreeNat q ∧ 2 * N + 1 < q)

noncomputable def w23Ul {d k : ℕ} (C : ℤ) (m : Fin k → ℕ)
    (P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ) (N : ℕ) (j₀ : Fin k)
    (x : Fin d → ℤ) : Finset (Fin k → ℤ) :=
  (Finset.Icc (-(N:ℤ)) N).biUnion (fun t₀ =>
    (w23divsq N (evalTriangular C (m j₀) (P j₀) x t₀).natAbs).biUnion (fun q =>
      Fintype.piFinset (fun j => if j = j₀ then {t₀} else
        w23T C (m j) (fun s => MvPolynomial.eval x (P j s)) q N)))

open Classical in
noncomputable def w23Uz {d k : ℕ} (C : ℤ) (m : Fin k → ℕ)
    (P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ) (N : ℕ) (x : Fin d → ℤ) :
    Finset (Fin k → ℤ) :=
  Fintype.piFinset (fun j => (Finset.Icc (-(N:ℤ)) N).filter
    (fun t => evalTriangular C (m j) (P j) x t = 0))

noncomputable def w23Us {d k : ℕ} (C : ℤ) (m : Fin k → ℕ)
    (P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ) (N q : ℕ) (x : Fin d → ℤ) :
    Finset (Fin k → ℤ) :=
  Fintype.piFinset (fun j => w23T C (m j) (fun s => MvPolynomial.eval x (P j s)) q N)

open Classical in
noncomputable def w23Qset (N : ℕ) (M : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (2 * N + 1)).filter (fun q => IsSquarefreeNat q ∧ M < q)

lemma w23_large_slice {d k : ℕ} (C : ℤ) (hC : C ≠ 0) (m : Fin k → ℕ) (hm : ∀ j, 1 ≤ m j)
    (P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ) (N : ℕ) (j₀ : Fin k) (x : Fin d → ℤ)
    (A₂ δ₂ Hb : ℝ) (hA₂ : 0 < A₂) (hδ₂ : 0 < δ₂) (hHb : 0 ≤ Hb)
    (hA₂b : ∀ n : ℕ, 0 < n →
      (2 * ((∏ j, m j : ℕ) : ℝ)) ^ n.primeFactors.card ≤ A₂ * (n : ℝ) ^ δ₂)
    (hgrowth : ∀ t₀ : ℤ, -(N:ℤ) ≤ t₀ ∧ t₀ ≤ N →
      (((evalTriangular C (m j₀) (P j₀) x t₀).natAbs : ℕ) : ℝ) ≤ Hb) :
    (#(w23Ul C m P N j₀ x) : ℝ) ≤ (2 * N + 1 : ℝ) * ((C.natAbs : ℝ) ^ k * (A₂ * Hb ^ δ₂)) := by
  classical
  unfold w23Ul
  calc (#((Finset.Icc (-(N:ℤ)) N).biUnion (fun t₀ =>
      (w23divsq N (evalTriangular C (m j₀) (P j₀) x t₀).natAbs).biUnion (fun q =>
        Fintype.piFinset (fun j => if j = j₀ then {t₀} else
          w23T C (m j) (fun s => MvPolynomial.eval x (P j s)) q N)))) : ℝ)
      ≤ ∑ t₀ ∈ Finset.Icc (-(N:ℤ)) N,
        (#((w23divsq N (evalTriangular C (m j₀) (P j₀) x t₀).natAbs).biUnion (fun q =>
          Fintype.piFinset (fun j => if j = j₀ then {t₀} else
            w23T C (m j) (fun s => MvPolynomial.eval x (P j s)) q N))) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ t₀ ∈ Finset.Icc (-(N:ℤ)) N, ((C.natAbs : ℝ) ^ k * (A₂ * Hb ^ δ₂)) := by
        apply Finset.sum_le_sum
        intro t₀ ht₀
        set n := (evalTriangular C (m j₀) (P j₀) x t₀).natAbs with hn_def
        by_cases hn : n = 0
        · rw [hn]
          simp only [w23divsq, Nat.divisors_zero, Finset.filter_empty, Finset.biUnion_empty,
            Finset.card_empty, Nat.cast_zero]
          positivity
        · have hsq : ∀ q ∈ w23divsq N n, IsSquarefreeNat q ∧ 2 * N + 1 < q ∧ q ∣ n := by
            intro q hq
            simp only [w23divsq, Finset.mem_filter, Nat.mem_divisors] at hq
            exact ⟨hq.2.1, hq.2.2, hq.1.1⟩
          have hcard : #(w23divsq N n) ≤ 2 ^ n.primeFactors.card :=
            w23_card_sqfree_div n hn _
              (fun q hq => by
                simp only [w23divsq, Finset.mem_filter] at hq; exact hq.1)
              (fun q hq => (hsq q hq).1)
          have hpiece : ∀ q ∈ w23divsq N n,
              #(Fintype.piFinset (fun j => if j = j₀ then {t₀} else
                w23T C (m j) (fun s => MvPolynomial.eval x (P j s)) q N)) ≤
                C.natAbs ^ k * (∏ j, m j) ^ n.primeFactors.card :=
            fun q hq => w23_large_piece C hC m hm _ q N n (hsq q hq).1 (hsq q hq).2.1
              (hsq q hq).2.2 hn j₀ t₀
          have hnat : #((w23divsq N n).biUnion (fun q =>
              Fintype.piFinset (fun j => if j = j₀ then {t₀} else
                w23T C (m j) (fun s => MvPolynomial.eval x (P j s)) q N))) ≤
              2 ^ n.primeFactors.card * (C.natAbs ^ k * (∏ j, m j) ^ n.primeFactors.card) := by
            calc _ ≤ ∑ q ∈ w23divsq N n, #(Fintype.piFinset (fun j => if j = j₀ then {t₀} else
                  w23T C (m j) (fun s => MvPolynomial.eval x (P j s)) q N)) :=
                  Finset.card_biUnion_le
              _ ≤ ∑ q ∈ w23divsq N n, (C.natAbs ^ k * (∏ j, m j) ^ n.primeFactors.card) :=
                  Finset.sum_le_sum hpiece
              _ = #(w23divsq N n) * (C.natAbs ^ k * (∏ j, m j) ^ n.primeFactors.card) := by
                  rw [Finset.sum_const, smul_eq_mul]
              _ ≤ _ := Nat.mul_le_mul_right _ hcard
          have hnpos : 0 < n := Nat.pos_of_ne_zero hn
          calc _ ≤ ((2 ^ n.primeFactors.card * (C.natAbs ^ k * (∏ j, m j) ^ n.primeFactors.card)
                : ℕ) : ℝ) := by exact_mod_cast hnat
            _ = (C.natAbs : ℝ) ^ k * (2 * ((∏ j, m j : ℕ) : ℝ)) ^ n.primeFactors.card := by
                push_cast; rw [mul_pow]; ring
            _ ≤ (C.natAbs : ℝ) ^ k * (A₂ * (n : ℝ) ^ δ₂) := by
                gcongr; exact hA₂b n hnpos
            _ ≤ (C.natAbs : ℝ) ^ k * (A₂ * Hb ^ δ₂) := by
                gcongr
                exact hgrowth t₀ (Finset.mem_Icc.mp ht₀)
    _ = (2 * N + 1 : ℝ) * ((C.natAbs : ℝ) ^ k * (A₂ * Hb ^ δ₂)) := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        congr 1
        have : (N : ℤ) + 1 - -(N : ℤ) = ((2 * N + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]; push_cast; ring

lemma w23_MC (d k : ℕ) (C : ℤ) (m : Fin k → ℕ)
    (P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ) (ε : ℝ) (hk : 1 ≤ k) (hC : C ≠ 0)
    (hm : ∀ j, 1 ≤ m j) (hε : 0 < ε) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ (N : ℕ) (M : ℝ), 1 ≤ M →
      ∃ S : Finset (Fin (d + k) → ℤ),
        (∀ a : Fin (d + k) → ℤ, (∀ i, -(N : ℤ) ≤ a i ∧ a i ≤ N) →
          (∃ q : ℕ, IsSquarefreeNat q ∧ M < (q : ℝ) ∧
            ∀ j : Fin k, ∀ p : ℕ, p.Prime → p ∣ q →
              (p : ℤ) ∣ evalTriangular C (m j) (P j) (fun i : Fin d => a (Fin.castAdd k i))
                (a (Fin.natAdd d j))) → a ∈ S) ∧
        (#S : ℝ) ≤ c₁ * (2 * N + 1 : ℝ) ^ ((d + k : ℝ) + ε) / M ^ (k - 1 : ℕ) +
          c₂ * (2 * N + 1 : ℝ) ^ ((d + 1 : ℝ) + ε) := by
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · have hk1 : k = 1 := by omega
    refine ⟨0, 1, le_refl _, zero_le_one, fun N M hM => ⟨w23box (d + k) N, fun a ha _ => ?_, ?_⟩⟩
    · simp only [w23box, Fintype.mem_piFinset, Finset.mem_Icc]; exact ha
    · rw [w23_card_box, zero_mul, zero_div, zero_add, one_mul]
      have hY1 : (1:ℝ) ≤ 2 * N + 1 := by have : (0:ℝ) ≤ N := Nat.cast_nonneg _; linarith
      push_cast
      rw [hk1, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hY1
      push_cast; linarith
  set Mp : ℕ := ∏ j, m j with hMp_def
  have hMp : 1 ≤ Mp := Finset.one_le_prod' (fun j _ => hm j)
  have hMpR : (1:ℝ) ≤ Mp := by exact_mod_cast hMp
  obtain ⟨H, D, hHD⟩ := w23_tri_growth C m P
  set δ₂ : ℝ := ε / (D + 1) with hδ₂_def
  have hδ₂ : 0 < δ₂ := by positivity
  obtain ⟨A₁, hA₁, hA₁b⟩ := w23_omega_bound (Mp : ℝ) hMpR ε hε
  obtain ⟨A₂, hA₂, hA₂b⟩ := w23_omega_bound (2 * (Mp : ℝ)) (by linarith) δ₂ hδ₂
  refine ⟨2 * (2 * C.natAbs) ^ k * A₁, Mp + k * (C.natAbs : ℝ) ^ k * (A₂ * ((H : ℝ) + 1) ^ δ₂),
    by positivity, by positivity, fun N M hM => ?_⟩
  set Y : ℝ := 2 * N + 1 with hY_def
  have hY1 : (1:ℝ) ≤ Y := by have : (0:ℝ) ≤ N := Nat.cast_nonneg _; linarith
  have hY0 : (0:ℝ) < Y := by linarith
  refine ⟨w23Ssum N (w23Uz C m P N) ∪ (w23Qset N M).biUnion (fun q => w23Ssum N (w23Us C m P N q))
    ∪ Finset.univ.biUnion (fun j₀ => w23Ssum N (w23Ul C m P N j₀)), ?_, ?_⟩
  · intro a ha ⟨q, hq, hMq, hdiv⟩
    set x : Fin d → ℤ := fun i => a (Fin.castAdd k i) with hx_def
    have hx : x ∈ w23box d N := by
      simp only [w23box, Fintype.mem_piFinset, Finset.mem_Icc]; intro i; exact ha _
    have ht : ∀ j, -(N:ℤ) ≤ a (Fin.natAdd d j) ∧ a (Fin.natAdd d j) ≤ N := fun j => ha _
    have hT : ∀ j, a (Fin.natAdd d j) ∈
        w23T C (m j) (fun s => MvPolynomial.eval x (P j s)) q N :=
      fun j => w23_mem_T.mpr ⟨ht j, hdiv j⟩
    by_cases hqN : q ≤ 2 * N + 1
    · apply Finset.mem_union_left; apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨q, ?_, w23_mem_Ssum N _ a hx ?_⟩
      · classical
        simp only [w23Qset, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hq.1, hqN⟩, hq, hMq⟩
      · simp only [w23Us, Fintype.mem_piFinset]; exact hT
    · push_neg at hqN
      by_cases hz : ∀ j, evalTriangular C (m j) (P j) x (a (Fin.natAdd d j)) = 0
      · apply Finset.mem_union_left; apply Finset.mem_union_left
        refine w23_mem_Ssum N _ a hx ?_
        classical
        simp only [w23Uz, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Icc]
        exact fun j => ⟨ht j, hz j⟩
      · push_neg at hz
        obtain ⟨j₀, hj₀⟩ := hz
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_univ _, w23_mem_Ssum N _ a hx ?_⟩
        unfold w23Ul
        refine Finset.mem_biUnion.mpr ⟨a (Fin.natAdd d j₀), Finset.mem_Icc.mpr (ht j₀), ?_⟩
        refine Finset.mem_biUnion.mpr ⟨q, ?_, ?_⟩
        · classical
          simp only [w23divsq, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨w23_dvd_of_primes q hq _ (hdiv j₀), Int.natAbs_ne_zero.mpr hj₀⟩, hq, hqN⟩
        · simp only [Fintype.mem_piFinset]
          intro j
          split_ifs with h
          · subst h; exact Finset.mem_singleton_self _
          · exact hT j
  · have hzero : (#(w23Ssum N (w23Uz C m P N)) : ℝ) ≤ Y ^ d * Mp := by
      apply w23_card_Ssum_real N _ _ (fun x _ => ?_)
      classical
      have : #(w23Uz C m P N x) ≤ Mp := by
        simp only [w23Uz, Fintype.card_piFinset]
        apply Finset.prod_le_prod'
        intro j _
        apply w23_card_roots (R := ℤ) C hC (m j) (fun s => MvPolynomial.eval x (P j s))
        intro z hz
        exact (Finset.mem_filter.mp hz).2
      exact_mod_cast this
    have hsmall : (#((w23Qset N M).biUnion (fun q => w23Ssum N (w23Us C m P N q))) : ℝ) ≤
        2 * (2 * C.natAbs) ^ k * A₁ * Y ^ ((d + k : ℝ) + ε) / M ^ (k - 1) := by
      calc (#((w23Qset N M).biUnion (fun q => w23Ssum N (w23Us C m P N q))) : ℝ)
          ≤ ∑ q ∈ w23Qset N M, (#(w23Ssum N (w23Us C m P N q)) : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ q ∈ w23Qset N M, Y ^ d * ((2 * C.natAbs * Y / q) ^ k * (A₁ * Y ^ ε)) := by
            apply Finset.sum_le_sum
            intro q hq
            have hq' : (1 ≤ q ∧ q ≤ 2 * N + 1) ∧ IsSquarefreeNat q ∧ M < q := by
              classical
              simpa only [w23Qset, Finset.mem_filter, Finset.mem_Icc] using hq
            apply w23_card_Ssum_real N _ _ (fun x _ => ?_)
            calc (#(w23Us C m P N q x) : ℝ)
                ≤ (2 * C.natAbs * Y / q) ^ k * ((Mp : ℕ) : ℝ) ^ q.primeFactors.card :=
                  w23_small_slice C hC m hm _ q N hq'.2.1 hq'.1.2
              _ ≤ (2 * C.natAbs * Y / q) ^ k * (A₁ * Y ^ ε) := by
                  gcongr
                  calc ((Mp : ℕ) : ℝ) ^ q.primeFactors.card ≤ A₁ * (q : ℝ) ^ ε := hA₁b q hq'.1.1
                    _ ≤ A₁ * Y ^ ε := by
                        gcongr
                        have : (q : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast hq'.1.2
                        push_cast at this; exact this
        _ = Y ^ d * (2 * C.natAbs * Y) ^ k * (A₁ * Y ^ ε) *
              ∑ q ∈ w23Qset N M, ((q : ℝ) ^ k)⁻¹ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro q _
            rw [div_pow]; ring
        _ ≤ Y ^ d * (2 * C.natAbs * Y) ^ k * (A₁ * Y ^ ε) * (2 / M ^ (k - 1)) := by
            gcongr
            apply w23_sum_q k hk2 M hM _ (2 * N + 2)
            intro q hq
            have hq' : (1 ≤ q ∧ q ≤ 2 * N + 1) ∧ IsSquarefreeNat q ∧ M < q := by
              classical
              simpa only [w23Qset, Finset.mem_filter, Finset.mem_Icc] using hq
            exact ⟨hq'.2.2, by omega⟩
        _ = 2 * (2 * C.natAbs) ^ k * A₁ * Y ^ ((d + k : ℝ) + ε) / M ^ (k - 1) := by
            rw [show ((d : ℝ) + k) = ((d + k : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hY0,
              Real.rpow_natCast, pow_add, mul_pow]
            ring
    have hlarge : (#(Finset.univ.biUnion (fun j₀ => w23Ssum N (w23Ul C m P N j₀))) : ℝ) ≤
        k * (C.natAbs : ℝ) ^ k * (A₂ * ((H : ℝ) + 1) ^ δ₂) * Y ^ ((d + 1 : ℝ) + ε) := by
      have hHb : ∀ x ∈ w23box d N, ∀ j₀ : Fin k, ∀ t₀ : ℤ, -(N:ℤ) ≤ t₀ ∧ t₀ ≤ N →
          (((evalTriangular C (m j₀) (P j₀) x t₀).natAbs : ℕ) : ℝ) ≤ ((H : ℝ) + 1) * Y ^ D := by
        intro x hx j₀ t₀ ht₀
        have hx' : ∀ i, |(x i : ℝ)| ≤ Y := by
          intro i
          have h := (Fintype.mem_piFinset.mp hx) i
          rw [Finset.mem_Icc] at h
          have h1 : ((-(N:ℤ) : ℤ) : ℝ) ≤ ((x i : ℤ) : ℝ) := by exact_mod_cast h.1
          have h2 : ((x i : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by exact_mod_cast h.2
          push_cast at h1 h2
          rw [abs_le]; constructor <;> linarith
        have ht' : |(t₀ : ℝ)| ≤ Y := by
          have h1 : ((-(N:ℤ) : ℤ) : ℝ) ≤ ((t₀ : ℤ) : ℝ) := by exact_mod_cast ht₀.1
          have h2 : ((t₀ : ℤ) : ℝ) ≤ ((N : ℤ) : ℝ) := by exact_mod_cast ht₀.2
          push_cast at h1 h2
          rw [abs_le]; constructor <;> linarith
        have := hHD j₀ Y hY1 x hx' t₀ ht'
        rw [Nat.cast_natAbs, Int.cast_abs]
        calc _ ≤ (H : ℝ) * Y ^ D := this
          _ ≤ ((H : ℝ) + 1) * Y ^ D := by gcongr; linarith
      calc (#(Finset.univ.biUnion (fun j₀ => w23Ssum N (w23Ul C m P N j₀))) : ℝ)
          ≤ ∑ j₀, (#(w23Ssum N (w23Ul C m P N j₀)) : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ j₀ : Fin k, Y ^ d * (Y * ((C.natAbs : ℝ) ^ k *
              (A₂ * (((H : ℝ) + 1) ^ δ₂ * Y ^ ε)))) := by
            apply Finset.sum_le_sum
            intro j₀ _
            apply w23_card_Ssum_real N _ _ (fun x hx => ?_)
            calc (#(w23Ul C m P N j₀ x) : ℝ)
                ≤ Y * ((C.natAbs : ℝ) ^ k * (A₂ * (((H : ℝ) + 1) * Y ^ D) ^ δ₂)) :=
                  w23_large_slice C hC m hm P N j₀ x A₂ δ₂ _ hA₂ hδ₂ (by positivity)
                    hA₂b (hHb x hx j₀)
              _ ≤ Y * ((C.natAbs : ℝ) ^ k * (A₂ * (((H : ℝ) + 1) ^ δ₂ * Y ^ ε))) := by
                  gcongr
                  rw [Real.mul_rpow (by positivity) (by positivity)]
                  gcongr
                  rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
                  apply Real.rpow_le_rpow_of_exponent_le hY1
                  rw [hδ₂_def, mul_div_assoc', div_le_iff₀ (by positivity)]
                  nlinarith
        _ = k * (C.natAbs : ℝ) ^ k * (A₂ * ((H : ℝ) + 1) ^ δ₂) * Y ^ ((d + 1 : ℝ) + ε) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_add hY0,
              Real.rpow_natCast, pow_succ]
            ring
    have hYd : Y ^ d * (Mp : ℝ) ≤ (Mp : ℝ) * Y ^ ((d + 1 : ℝ) + ε) := by
      rw [mul_comm]
      gcongr
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hY1
      linarith
    have hU := (Finset.card_union_le (w23Ssum N (w23Uz C m P N) ∪
      (w23Qset N M).biUnion (fun q => w23Ssum N (w23Us C m P N q)))
      (Finset.univ.biUnion (fun j₀ => w23Ssum N (w23Ul C m P N j₀)))).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    calc (#(w23Ssum N (w23Uz C m P N) ∪ (w23Qset N M).biUnion (fun q => w23Ssum N (w23Us C m P N q))
          ∪ Finset.univ.biUnion (fun j₀ => w23Ssum N (w23Ul C m P N j₀))) : ℝ)
        ≤ (#(w23Ssum N (w23Uz C m P N)) : ℝ) +
          #((w23Qset N M).biUnion (fun q => w23Ssum N (w23Us C m P N q))) +
          #(Finset.univ.biUnion (fun j₀ => w23Ssum N (w23Ul C m P N j₀))) := by
          exact_mod_cast hU
      _ ≤ Y ^ d * Mp + 2 * (2 * C.natAbs) ^ k * A₁ * Y ^ ((d + k : ℝ) + ε) / M ^ (k - 1) +
          k * (C.natAbs : ℝ) ^ k * (A₂ * ((H : ℝ) + 1) ^ δ₂) * Y ^ ((d + 1 : ℝ) + ε) :=
          add_le_add (add_le_add hzero hsmall) hlarge
      _ ≤ (Mp : ℝ) * Y ^ ((d + 1 : ℝ) + ε) +
          2 * (2 * C.natAbs) ^ k * A₁ * Y ^ ((d + k : ℝ) + ε) / M ^ (k - 1) +
          k * (C.natAbs : ℝ) ^ k * (A₂ * ((H : ℝ) + 1) ^ δ₂) * Y ^ ((d + 1 : ℝ) + ε) := by
          linarith
      _ = _ := by ring

theorem w23_part2 : ∀ (d k : ℕ) (C : ℤ) (m : Fin k → ℕ)
      (P : ∀ j : Fin k, Fin (m j) → MvPolynomial (Fin d) ℤ)
      (B : Set (Fin (d + k) → ℝ)) (ε : ℝ),
      1 ≤ k → C ≠ 0 → (∀ j, 1 ≤ m j) →
      (∃ R : ℝ, 0 < R ∧ ∀ b ∈ B, ∀ i, |b i| ≤ R) →
      0 < ε →
      ∃ K : ℝ, 0 < K ∧ ∀ r M : ℝ, 1 ≤ r → 1 ≤ M →
        ∃ S : Finset (Fin (d + k) → ℤ),
          (∀ a, a ∈ ekedahlSieveSet d k C m P B r M → a ∈ S) ∧
          (S.card : ℝ) ≤
            K * (r ^ ((d + k : ℝ) + ε) / M ^ (k - 1 : ℕ) + r ^ ((d + 1 : ℝ) + ε)) := by
  intro d k C m P B ε hk hC hm ⟨R₀, hR₀, hB⟩ hε
  obtain ⟨c₁, c₂, hc₁, hc₂, hMC⟩ := w23_MC d k C m P ε hk hC hm hε
  set c₀ : ℝ := 2 * R₀ + 1 with hc₀
  have hc₀1 : 1 ≤ c₀ := by linarith
  refine ⟨c₁ * c₀ ^ ((d + k : ℝ) + ε) + c₂ * c₀ ^ ((d + 1 : ℝ) + ε) + 1, by positivity,
    fun r M hr hM => ?_⟩
  obtain ⟨S, hS, hcard⟩ := hMC ⌊r * R₀⌋₊ M hM
  refine ⟨S, fun a ha => hS a (w23_box_of_mem hr hB a ha) ha.2, ?_⟩
  set N := ⌊r * R₀⌋₊ with hN
  have hYr : (2 * N + 1 : ℝ) ≤ c₀ * r := by
    have : (N : ℝ) ≤ r * R₀ := Nat.floor_le (by positivity)
    nlinarith
  have hY0 : (0:ℝ) ≤ 2 * N + 1 := by positivity
  have hdk : (0:ℝ) ≤ (d + k : ℝ) + ε := by positivity
  have hd1 : (0:ℝ) ≤ (d + 1 : ℝ) + ε := by positivity
  have e1 : (2 * N + 1 : ℝ) ^ ((d + k : ℝ) + ε) ≤ c₀ ^ ((d + k : ℝ) + ε) * r ^ ((d + k : ℝ) + ε) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow hY0 hYr hdk
  have e2 : (2 * N + 1 : ℝ) ^ ((d + 1 : ℝ) + ε) ≤ c₀ ^ ((d + 1 : ℝ) + ε) * r ^ ((d + 1 : ℝ) + ε) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow hY0 hYr hd1
  have hMk : 0 < M ^ (k - 1) := by positivity
  set X := r ^ ((d + k : ℝ) + ε) / M ^ (k - 1 : ℕ) with hX
  set Z := r ^ ((d + 1 : ℝ) + ε) with hZ
  have hX0 : 0 ≤ X := by positivity
  have hZ0 : 0 ≤ Z := by positivity
  have ha1 : 0 ≤ c₀ ^ ((d + k : ℝ) + ε) := by positivity
  have ha2 : 0 ≤ c₀ ^ ((d + 1 : ℝ) + ε) := by positivity
  calc (S.card : ℝ) ≤ c₁ * (2 * N + 1 : ℝ) ^ ((d + k : ℝ) + ε) / M ^ (k - 1 : ℕ) +
        c₂ * (2 * N + 1 : ℝ) ^ ((d + 1 : ℝ) + ε) := hcard
    _ ≤ c₁ * (c₀ ^ ((d + k : ℝ) + ε) * r ^ ((d + k : ℝ) + ε)) / M ^ (k - 1 : ℕ) +
        c₂ * (c₀ ^ ((d + 1 : ℝ) + ε) * r ^ ((d + 1 : ℝ) + ε)) := by gcongr
    _ = (c₁ * c₀ ^ ((d + k : ℝ) + ε)) * X + (c₂ * c₀ ^ ((d + 1 : ℝ) + ε)) * Z := by
        rw [hX, hZ]; ring
    _ ≤ (c₁ * c₀ ^ ((d + k : ℝ) + ε) + c₂ * c₀ ^ ((d + 1 : ℝ) + ε) + 1) * (X + Z) := by
        have h1 : 0 ≤ c₁ * c₀ ^ ((d + k : ℝ) + ε) := mul_nonneg hc₁ ha1
        have h2 : 0 ≤ c₂ * c₀ ^ ((d + 1 : ℝ) + ε) := mul_nonneg hc₂ ha2
        nlinarith [mul_nonneg h1 hZ0, mul_nonneg h2 hX0]

end OMA.W23P365060

theorem OMA.solution : type_of% @OMA.S_mo_365060.main :=
  ⟨OMA.W23P365060.w23_part1, OMA.W23P365060.w23_part2, OMA.W23P365060.w23_part3⟩
