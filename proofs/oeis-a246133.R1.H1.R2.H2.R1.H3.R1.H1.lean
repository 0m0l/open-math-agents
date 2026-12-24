import OMAReductions.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1
import Mathlib.NumberTheory.Bernoulli

-- Credit: @Pampasgras
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/32d6ff082dd80b4a20d0fd3ff2b8a9f4eda65b3c/proofs/oeis-a246133.R1.H1.R1.H2.R1.H1.lean (via LTS Wiki)

/-!
# Glaisher's cubic harmonic congruence, reverse direction

Step `oeis-a246133.R1.H1.R2.H2.R1.H3.R1.H1`:
For every prime `p ≥ 11`, if `(p : ℤ) ∣ (bernoulli (p - 5)).num`, then
`∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0`.
-/

namespace OMA.GlaisherCubicReverse

open Finset

theorem not_dvd_bernoulli_den (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (i : ℕ) (hi : i < p - 1) :
    Nat.Coprime (bernoulli i).den p := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [bernoulli_zero]
  rcases eq_or_ne i 1 with rfl | hi1
  · rw [bernoulli_one]
    have hden : ((-1 : ℚ) / 2).den = 2 := by norm_num
    rw [hden]
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_)
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  rcases Nat.even_or_odd i with ⟨m, hm⟩ | hodd
  · have hm2 : i = 2 * m := by omega
    subst hm2
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
    set s := (range (2 * m + 2)).filter fun q => q.Prime ∧ (q - 1) ∣ 2 * m
    have hb : bernoulli (2 * m) = (z : ℚ) - ∑ q ∈ s, (1 : ℚ) / q := eq_sub_of_add_eq hz.symm
    have hdvd1 : (bernoulli (2 * m)).den ∣ (∑ q ∈ s, (1 : ℚ) / q).den := by
      rw [hb]
      have h := Rat.sub_den_dvd (z : ℚ) (∑ q ∈ s, (1 : ℚ) / q)
      have hzden : ((z : ℚ)).den = 1 := by simp
      rwa [hzden, one_mul] at h
    have hdvd2 : (∑ q ∈ s, (1 : ℚ) / q).den ∣ ∏ q ∈ s, ((1 : ℚ) / q).den :=
      Rat.den_sum_dvd_prod_den s (fun q => (1 : ℚ) / q)
    have hcop_prod : (∏ q ∈ s, ((1 : ℚ) / q).den).Coprime p := by
      refine Nat.Coprime.prod_left fun q hq => ?_
      simp only [s, mem_filter, mem_range] at hq
      obtain ⟨_, hqp, hqdvd⟩ := hq
      have hden : ((1 : ℚ) / q).den = q := by
        rw [one_div]
        simp [hqp.ne_zero]
      rw [hden]
      have hq_le : q - 1 ≤ 2 * m := Nat.le_of_dvd (by omega) hqdvd
      have hqp_lt : q < p := by omega
      exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt hqp.pos hqp_lt))
    exact hcop_prod.coprime_dvd_left (hdvd1.trans hdvd2)
  · rw [bernoulli_eq_zero_of_odd hodd (by omega)]
    simp

theorem faulhaber_mod_sq_p5 (p : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p) :
    ((bernoulli (p - 5)).den : ZMod (p ^ 2)) *
        ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) =
      (p : ZMod (p ^ 2)) * ((bernoulli (p - 5)).num : ZMod (p ^ 2)) := by
  set d := p - 5 with hd_def
  have hd6 : 6 ≤ d := by omega
  set B := (bernoulli d).den with hB_def
  set D := (d + 1) * ∏ j ∈ range d, (bernoulli j).den with hD_def
  let M : ℕ → ℕ := fun i => ∏ j ∈ (range d).erase i, (bernoulli j).den
  have hD_cop : Nat.Coprime D p := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    · refine Nat.Coprime.prod_left fun j hj => ?_
      rw [mem_range] at hj
      exact not_dvd_bernoulli_den p hp (by omega) j (by omega)
  have hf := sum_range_pow p d
  have hsum_ico : (∑ k ∈ range p, (k : ℚ) ^ d) = ∑ k ∈ Ico 1 p, (k : ℚ) ^ d := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp [show d ≠ 0 by omega]
  rw [hsum_ico, Finset.sum_range_succ] at hf
  have hlast : bernoulli d * ((d + 1).choose d : ℚ) * (p : ℚ) ^ (d + 1 - d) / (d + 1) =
      bernoulli d * (p : ℚ) := by
    have hc : (d + 1).choose d = d + 1 := Nat.choose_succ_self_right d
    rw [hc, show d + 1 - d = 1 by omega, pow_one]
    have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [hd1]
  rw [hlast] at hf
  have hmul := congrArg (· * ((B : ℚ) * (D : ℚ))) hf
  have hlhs : (∑ k ∈ Ico 1 p, (k : ℚ) ^ d) * ((B : ℚ) * (D : ℚ)) =
      (((B : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 p, (k : ℤ) ^ d : ℤ) : ℚ) := by
    push_cast
    ring
  have hsum_terms : (∑ i ∈ range d, bernoulli i * ((d + 1).choose i : ℚ) *
        (p : ℚ) ^ (d + 1 - i) / (d + 1)) * ((B : ℚ) * (D : ℚ)) =
      (((p : ℤ) ^ 2 * ∑ i ∈ range d, (B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) *
        (p : ℤ) ^ (d - 1 - i) * (M i : ℤ) : ℤ) : ℚ) := by
    rw [Finset.sum_mul]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    have hD_eq : (D : ℚ) = ((d + 1 : ℕ) : ℚ) * ((bernoulli i).den : ℚ) * (M i : ℚ) := by
      have h1 : ∏ j ∈ range d, (bernoulli j).den = (bernoulli i).den * M i :=
        (Finset.mul_prod_erase (range d) (fun j => (bernoulli j).den) (mem_range.2 hi)).symm
      rw [hD_def, h1]
      push_cast
      ring
    have hd1_ne : ((d : ℚ) + 1) ≠ 0 := by positivity
    have hden_ne : ((bernoulli i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (bernoulli i).den_nz
    have hnum_den : bernoulli i * ((bernoulli i).den : ℚ) = ((bernoulli i).num : ℚ) :=
      ((div_eq_iff hden_ne).1 (Rat.num_div_den (bernoulli i))).symm
    have hpow : (p : ℚ) ^ (d + 1 - i) = (p : ℚ) ^ 2 * (p : ℚ) ^ (d - 1 - i) := by
      rw [← pow_add, show 2 + (d - 1 - i) = d + 1 - i by omega]
    calc bernoulli i * ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d + 1 - i) / (d + 1) *
          ((B : ℚ) * (D : ℚ))
        = (p : ℚ) ^ 2 * ((B : ℚ) * (bernoulli i * ((bernoulli i).den : ℚ)) *
            ((d + 1).choose i : ℚ) * (p : ℚ) ^ (d - 1 - i) * (M i : ℚ)) *
            (((d : ℚ) + 1) / ((d : ℚ) + 1)) := by
          rw [hD_eq, hpow]
          push_cast
          ring
      _ = (p : ℚ) ^ 2 * ((B : ℚ) * ((bernoulli i).num : ℚ) * ((d + 1).choose i : ℚ) *
            (p : ℚ) ^ (d - 1 - i) * (M i : ℚ)) := by
          rw [hnum_den, div_self hd1_ne, mul_one]
  have hlast_mul : bernoulli d * (p : ℚ) * ((B : ℚ) * (D : ℚ)) =
      (((p : ℤ) * (bernoulli d).num * (D : ℤ) : ℤ) : ℚ) := by
    have hnum_den : bernoulli d * (B : ℚ) = ((bernoulli d).num : ℚ) := by
      rw [hB_def]
      exact ((div_eq_iff (Nat.cast_ne_zero.2 (bernoulli d).den_nz)).1
        (Rat.num_div_den (bernoulli d))).symm
    push_cast
    calc bernoulli d * (p : ℚ) * ((B : ℚ) * (D : ℚ))
        = (p : ℚ) * (bernoulli d * (B : ℚ)) * (D : ℚ) := by ring
      _ = (p : ℚ) * ((bernoulli d).num : ℚ) * (D : ℚ) := by rw [hnum_den]
  rw [hlhs, add_mul, hsum_terms, hlast_mul, ← Int.cast_add] at hmul
  have hint : (B : ℤ) * (D : ℤ) * ∑ k ∈ Ico 1 p, (k : ℤ) ^ d =
      (p : ℤ) ^ 2 * ∑ i ∈ range d, (B : ℤ) * (bernoulli i).num * ((d + 1).choose i : ℤ) *
        (p : ℤ) ^ (d - 1 - i) * (M i : ℤ) +
      (p : ℤ) * (bernoulli d).num * (D : ℤ) := Int.cast_injective hmul
  have hzmod := congrArg (Int.cast : ℤ → ZMod (p ^ 2)) hint
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    have := ZMod.natCast_self (p ^ 2)
    push_cast at this
    exact this
  push_cast at hzmod
  rw [hp2, zero_mul, zero_add] at hzmod
  have hD_unit : IsUnit (D : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime D (p ^ 2)).2 (hD_cop.pow_right 2)
  have hcancel : (D : ZMod (p ^ 2)) *
      ((B : ZMod (p ^ 2)) * ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ d) =
      (D : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * ((bernoulli d).num : ZMod (p ^ 2))) := by
    linear_combination hzmod
  exact hD_unit.mul_left_cancel hcancel

open Polynomial in
theorem coeff_zero_prod_X_add_C {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R) :
    (∏ i ∈ s, (X + C (f i))).coeff 0 = ∏ i ∈ s, f i := by
  rw [coeff_zero_eq_eval_zero, eval_prod]
  simp

open Polynomial in
theorem coeff_one_prod_X_add_C {R ι : Type*} [CommRing R] (s : Finset ι) (f g : ι → R)
    (hfg : ∀ i ∈ s, f i * g i = 1) :
    (∏ i ∈ s, (X + C (f i))).coeff 1 = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, f i * g i = 1 := fun i hi => hfg i (mem_insert_of_mem hi)
    have ha1 : f a * g a = 1 := hfg a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, sum_insert ha]
    set P := ∏ i ∈ s, (X + C (f i))
    have hP0 : P.coeff 0 = ∏ i ∈ s, f i := coeff_zero_prod_X_add_C s f
    have hP1 : P.coeff 1 = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := ih hs
    have hc : ((X + C (f a)) * P).coeff 1 = P.coeff 0 + f a * P.coeff 1 := by
      rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
    rw [hc, hP0, hP1]
    linear_combination -((∏ i ∈ s, f i) * ha1)

open Polynomial in
theorem coeff_two_prod_X_add_C {R ι : Type*} [CommRing R] (s : Finset ι) (f g : ι → R)
    (hfg : ∀ i ∈ s, f i * g i = 1) :
    2 * (∏ i ∈ s, (X + C (f i))).coeff 2 =
      (∏ i ∈ s, f i) * ((∑ i ∈ s, g i) ^ 2 - ∑ i ∈ s, g i ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_one]
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, f i * g i = 1 := fun i hi => hfg i (mem_insert_of_mem hi)
    have ha1 : f a * g a = 1 := hfg a (mem_insert_self a s)
    rw [prod_insert ha, prod_insert ha, sum_insert ha, sum_insert ha]
    set P := ∏ i ∈ s, (X + C (f i))
    have hP1 : P.coeff 1 = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := coeff_one_prod_X_add_C s f g hs
    have ih' : 2 * P.coeff 2 = (∏ i ∈ s, f i) * ((∑ i ∈ s, g i) ^ 2 - ∑ i ∈ s, g i ^ 2) := ih hs
    have hc : ((X + C (f a)) * P).coeff 2 = P.coeff 1 + f a * P.coeff 2 := by
      rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul]
    rw [hc]
    linear_combination 2 * hP1 + f a * ih' - 2 * (∏ i ∈ s, f i) * (∑ i ∈ s, g i) * ha1

theorem mul_eq_of_castHom_eq {p : ℕ} (hp : 0 < p) (x y w : ZMod (p ^ 2))
    (hxy : ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p) x =
      ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p) y)
    (hw : ZMod.castHom (show p ∣ p ^ 2 from ⟨p, by ring⟩) (ZMod p) w = 0) :
    x * w = y * w := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne'⟩
  have hdvd : p ∣ p ^ 2 := ⟨p, by ring⟩
  have h1 : ZMod.castHom hdvd (ZMod p) (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hd1 : p ∣ (x - y).val := by
    rw [← ZMod.natCast_zmod_val (x - y), map_natCast] at h1
    exact (ZMod.natCast_eq_zero_iff _ _).1 h1
  have hd2 : p ∣ w.val := by
    rw [← ZMod.natCast_zmod_val w, map_natCast] at hw
    exact (ZMod.natCast_eq_zero_iff _ _).1 hw
  have hd12 : p ^ 2 ∣ (x - y).val * w.val := by
    have hmul_dvd := mul_dvd_mul hd1 hd2
    rwa [← sq] at hmul_dvd
  have hmul : (x - y) * w = 0 := by
    rw [← ZMod.natCast_zmod_val (x - y), ← ZMod.natCast_zmod_val w, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hd12
  exact eq_of_sub_eq_zero (by rw [← sub_mul]; exact hmul)

theorem symm_sum_double {M : Type*} [AddCommMonoid M] (p : ℕ) (ho : Odd p)
    (f : ℕ → M) (hsym : ∀ j ∈ Ico 1 (p / 2 + 1), f (p - j) = f j) :
    ∑ k ∈ Ico 1 p, f k = 2 • ∑ j ∈ Ico 1 (p / 2 + 1), f j := by
  rw [OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1.paired_sum p ho f, two_smul, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [hsym j hj]

open Polynomial in
theorem poly_bridge_p5 (p : ℕ) (hp : p.Prime) (hp11 : 11 ≤ p)
    (hpow0 : ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) = 0) :
    ∑ j ∈ Ico 1 (p / 2 + 1), (((j * (p - j) : ℕ) : ZMod (p ^ 2)))⁻¹ ^ 2 = 0 := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have : Fact (1 < p ^ 2) := ⟨by nlinarith⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  set h := p / 2 with hh_def
  have hp_eq : p = 2 * h + 1 := by obtain ⟨m, hm⟩ := hp_odd; omega
  have hh5 : 5 ≤ h := by omega
  let a : ℕ → ZMod (p ^ 2) := fun j => ((j * (p - j) : ℕ) : ZMod (p ^ 2))
  let u : ℕ → ZMod (p ^ 2) := fun k => - a k
  have ha_inv : ∀ k ∈ Ico 1 p, a k * (a k)⁻¹ = 1 := fun k hk =>
    ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R2.pair_unit p 2 k hp hk)
  have hu2_inv : ∀ k ∈ Ico 1 p, ((a k)⁻¹ ^ 2) * (u k ^ 2) = 1 := by
    intro k hk
    dsimp [u]
    have hi := ha_inv k hk
    linear_combination ((a k)⁻¹ * (a k) + 1) * hi
  let T : Polynomial (ZMod (p ^ 2)) := ∏ j ∈ Ico 1 (h + 1), (X + C (a j))
  have hT_monic : T.Monic := monic_prod_of_monic _ _ fun j _ => monic_X_add_C (a j)
  have hT_deg : T.natDegree = h := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_add_C (a j)]
    simp [hh_def]
  have hdvd_p : p ∣ p ^ 2 := ⟨p, by ring⟩
  let φ : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom hdvd_p (ZMod p)
  have ha_mod : ∀ j ∈ Ico 1 (h + 1), φ (a j) = - (((j : ℕ) : ZMod p) ^ 2) := by
    intro j hj
    obtain ⟨hj1, hjh⟩ := mem_Ico.1 hj
    dsimp [a]
    rw [map_natCast, Nat.cast_mul, Nat.cast_sub (by omega : j ≤ p), ZMod.natCast_self, zero_sub]
    ring
  have hT_map_eq_prod : T.map φ = ∏ j ∈ Ico 1 (h + 1), (X - C (((j : ℕ) : ZMod p) ^ 2)) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, ha_mod j hj, sub_eq_add_neg, C_neg]
  let sq_p : ℕ → ZMod p := fun j => ((j : ℕ) : ZMod p) ^ 2
  have hsq_inj : Set.InjOn sq_p (Ico 1 (h + 1)) := by
    intro j1 hj1 j2 hj2 heq
    obtain ⟨hj1_1, hj1_h⟩ := mem_Ico.1 hj1
    obtain ⟨hj2_1, hj2_h⟩ := mem_Ico.1 hj2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 heq with hpos | hneg
    · have := congrArg ZMod.val hpos
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
      exact this
    · have hsum : ((j1 + j2 : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [hneg, neg_add_cancel]
      have hdvd_sum := (ZMod.natCast_eq_zero_iff _ _).1 hsum
      have := Nat.le_of_dvd (by omega) hdvd_sum
      omega
  set S : Finset (ZMod p) := (Ico 1 (h + 1)).image sq_p
  have hS_card : S.card = h := by
    rw [card_image_of_injOn hsq_inj]
    simp [hh_def]
  have hS_dvd : (∏ z ∈ S, (X - C z)) ∣ (X ^ h - C (1 : ZMod p)) := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro z1 _ z2 _ hne
      exact pairwise_coprime_X_sub_C Function.injective_id hne
    · intro z hz
      rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_X_pow, eval_C, sub_eq_zero]
      rcases mem_image.1 hz with ⟨j, hj, rfl⟩
      obtain ⟨hj1, hjh⟩ := mem_Ico.1 hj
      have hj_ne : ((j : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd hj1 ((ZMod.natCast_eq_zero_iff _ _).1 h0)
        omega
      dsimp [sq_p]
      rw [← pow_mul, show 2 * h = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hj_ne
  have hT_map_S : T.map φ = ∏ z ∈ S, (X - C z) := by
    rw [hT_map_eq_prod, prod_image hsq_inj]
  have hT_map : T.map φ = X ^ h - C (1 : ZMod p) := by
    rw [hT_map_S]
    refine (eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _)
      (monic_X_pow_sub_C 1 (by omega)) hS_dvd ?_).symm
    rw [natDegree_X_pow_sub_C, natDegree_finsetProd_X_sub_C_eq_card, hS_card]
  have hcoeff0_mod : φ (T.coeff 0) = -1 := by
    rw [← Polynomial.coeff_map, hT_map, coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C,
      if_pos rfl, zero_sub]
  have hcoeff_mod : ∀ r, 1 ≤ r → r < h → φ (T.coeff r) = 0 := by
    intro r hr1 hrh
    rw [← Polynomial.coeff_map, hT_map, coeff_sub, coeff_X_pow, if_neg (by omega), coeff_C,
      if_neg (by omega), sub_zero]
  have ha_symm : ∀ j ∈ Ico 1 (h + 1), a (p - j) = a j := by
    intro j hj
    obtain ⟨_, hjh⟩ := mem_Ico.1 hj
    dsimp [a]
    rw [Nat.sub_sub_self (by omega : j ≤ p), mul_comm]
  have hT_eval_zero : ∀ k ∈ Ico 1 p, T.eval (u k) = 0 := by
    intro k hk
    obtain ⟨hk1, hkp⟩ := mem_Ico.1 hk
    rw [eval_prod]
    rcases le_or_gt k h with hkh | hhk
    · refine Finset.prod_eq_zero (mem_Ico.2 ⟨hk1, by omega⟩) ?_
      simp [u]
    · have hpk_mem : p - k ∈ Ico 1 (h + 1) := mem_Ico.2 ⟨by omega, by omega⟩
      refine Finset.prod_eq_zero hpk_mem ?_
      have heq : a (p - k) = a k := by
        dsimp [a]
        rw [Nat.sub_sub_self hkp.le, mul_comm]
      simp [u, heq]
  have hsum_eval : ∑ k ∈ Ico 1 p, ((a k)⁻¹ ^ 2) * T.eval (u k) = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [hT_eval_zero k hk, mul_zero]
  have hexpand : ∀ k ∈ Ico 1 p, ((a k)⁻¹ ^ 2) * T.eval (u k) =
      u k ^ (h - 2) +
      (∑ r ∈ Ico 3 h, T.coeff r * u k ^ (r - 2)) +
      T.coeff 2 +
      T.coeff 1 * (- (a k)⁻¹) +
      T.coeff 0 * ((a k)⁻¹ ^ 2) := by
    intro k hk
    rw [eval_eq_sum_range' (by omega : T.natDegree < h + 1), sum_range_succ]
    have hlead : T.coeff h = 1 := by rw [← hT_deg]; exact hT_monic.coeff_natDegree
    rw [hlead, one_mul]
    have hsplit : ∑ x ∈ range h, T.coeff x * u k ^ x =
        T.coeff 0 * u k ^ 0 + T.coeff 1 * u k ^ 1 + T.coeff 2 * u k ^ 2 +
        ∑ r ∈ Ico 3 h, T.coeff r * u k ^ r := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega),
        sum_eq_sum_Ico_succ_bot (by omega)]
      ring
    rw [hsplit]
    have hu_h : ((a k)⁻¹ ^ 2) * u k ^ h = u k ^ (h - 2) := by
      have hh_eq : u k ^ h = u k ^ 2 * u k ^ (h - 2) := by
        rw [← pow_add, show 2 + (h - 2) = h by omega]
      rw [hh_eq, ← mul_assoc, hu2_inv k hk, one_mul]
    have hu_2 : ((a k)⁻¹ ^ 2) * (T.coeff 2 * u k ^ 2) = T.coeff 2 := by
      calc ((a k)⁻¹ ^ 2) * (T.coeff 2 * u k ^ 2)
          = T.coeff 2 * (((a k)⁻¹ ^ 2) * u k ^ 2) := by ring
        _ = T.coeff 2 := by rw [hu2_inv k hk, mul_one]
    have hu_1 : ((a k)⁻¹ ^ 2) * (T.coeff 1 * u k ^ 1) = T.coeff 1 * (- (a k)⁻¹) := by
      dsimp [u]
      have hi := ha_inv k hk
      linear_combination -T.coeff 1 * (a k)⁻¹ * hi
    have hu_0 : ((a k)⁻¹ ^ 2) * (T.coeff 0 * u k ^ 0) = T.coeff 0 * ((a k)⁻¹ ^ 2) := by
      rw [pow_zero, mul_one, mul_comm]
    have hu_mid : ((a k)⁻¹ ^ 2) * ∑ r ∈ Ico 3 h, T.coeff r * u k ^ r =
        ∑ r ∈ Ico 3 h, T.coeff r * u k ^ (r - 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      obtain ⟨hr3, _⟩ := mem_Ico.1 hr
      have hr_eq : u k ^ r = u k ^ 2 * u k ^ (r - 2) := by
        rw [← pow_add, show 2 + (r - 2) = r by omega]
      rw [hr_eq]
      calc ((a k)⁻¹ ^ 2) * (T.coeff r * (u k ^ 2 * u k ^ (r - 2)))
          = T.coeff r * ((((a k)⁻¹ ^ 2) * u k ^ 2) * u k ^ (r - 2)) := by ring
        _ = T.coeff r * u k ^ (r - 2) := by rw [hu2_inv k hk, one_mul]
    rw [mul_add, mul_add, mul_add, mul_add, hu_h, hu_2, hu_1, hu_0, hu_mid]
    ring
  rw [Finset.sum_congr rfl hexpand, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_add_distrib] at hsum_eval
  have hu_mod_sq : ∀ k ∈ Ico 1 p, φ (u k) = ((k : ℕ) : ZMod p) ^ 2 := by
    intro k hk
    obtain ⟨_, hkp⟩ := mem_Ico.1 hk
    dsimp [u, a]
    rw [map_neg, map_natCast, Nat.cast_mul, Nat.cast_sub hkp.le, ZMod.natCast_self, zero_sub]
    ring
  have hmid_zero : ∑ k ∈ Ico 1 p, ∑ r ∈ Ico 3 h, T.coeff r * u k ^ (r - 2) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r hr => ?_
    obtain ⟨hr3, hrh⟩ := mem_Ico.1 hr
    have hcoeff_r : φ (T.coeff r) = 0 := hcoeff_mod r (by omega) hrh
    have hterm_eq : ∑ k ∈ Ico 1 p, T.coeff r * u k ^ (r - 2) =
        T.coeff r * ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (2 * (r - 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hpow_eq : φ (u k ^ (r - 2)) = φ (((k : ℕ) : ZMod (p ^ 2)) ^ (2 * (r - 2))) := by
        rw [map_pow, map_pow, hu_mod_sq k hk, map_natCast, ← pow_mul]
      rw [mul_comm (T.coeff r), mul_comm (T.coeff r)]
      exact mul_eq_of_castHom_eq hp.pos _ _ (T.coeff r) hpow_eq hcoeff_r
    rw [hterm_eq]
    obtain ⟨t, ht⟩ := OMA.R_oeis_a246133_R1.dvd_sum_pow p hp (2 * (r - 2)) (by omega) (by omega)
    have hsum_cast : (∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (2 * (r - 2))) =
        (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) ht
      push_cast at this
      exact this
    rw [hsum_cast]
    have hzero : φ ((p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2))) = 0 := by simp [φ]
    have := mul_eq_of_castHom_eq hp.pos (T.coeff r) 0 ((p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)))
      (by rw [hcoeff_r, map_zero]) hzero
    simpa using this
  have htop_eq : ∑ k ∈ Ico 1 p, u k ^ (h - 2) =
      ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) := by
    have hp2z : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
      have := ZMod.natCast_self (p ^ 2)
      push_cast at this
      exact this
    have hu_exp : ∀ k ∈ Ico 1 p, u k ^ (h - 2) =
        ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) -
          ((h - 2 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
            ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 6) := by
      intro k hk
      obtain ⟨_, hkp⟩ := mem_Ico.1 hk
      have huk : u k = ((k : ℕ) : ZMod (p ^ 2)) ^ 2 -
          (p : ZMod (p ^ 2)) * ((k : ℕ) : ZMod (p ^ 2)) := by
        dsimp [u, a]
        push_cast [Nat.cast_sub hkp.le]
        ring
      rw [huk, sub_eq_add_neg, add_pow]
      have hsplit : ∑ i ∈ range (h - 2 + 1), (((k : ℕ) : ZMod (p ^ 2)) ^ 2) ^ i *
          (-((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) ^ (h - 2 - i) *
          ((h - 2).choose i : ZMod (p ^ 2)) =
          (((k : ℕ) : ZMod (p ^ 2)) ^ 2) ^ (h - 2) +
          (((k : ℕ) : ZMod (p ^ 2)) ^ 2) ^ (h - 3) *
            (-((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) * ((h - 2 : ℕ) : ZMod (p ^ 2)) := by
        have hrest : ∑ i ∈ range (h - 3), (((k : ℕ) : ZMod (p ^ 2)) ^ 2) ^ i *
            (-((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) ^ (h - 2 - i) *
            ((h - 2).choose i : ZMod (p ^ 2)) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [mem_range] at hi
          rw [show h - 2 - i = 2 + (h - 4 - i) by omega, pow_add]
          have hsq : (-((p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)))) ^ 2 = 0 := by
            linear_combination ((k : ZMod (p ^ 2)) ^ 2) * hp2z
          rw [hsq]
          ring
        rw [show h - 2 + 1 = (h - 3) + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, hrest, zero_add, show (h - 3) + 1 = h - 2 by omega]
        have hch : (h - 2).choose (h - 3) = h - 2 := by
          rw [show h - 2 = (h - 3) + 1 by omega]
          exact Nat.choose_succ_self_right (h - 3)
        rw [show h - 2 - (h - 3) = 1 by omega, show h - 2 - (h - 2) = 0 by omega,
          pow_one, pow_zero, mul_one, hch, Nat.choose_self]
        push_cast
        ring
      rw [hsplit, ← pow_mul, ← pow_mul, show 2 * (h - 2) = p - 5 by omega]
      have hpow6 : ((k : ℕ) : ZMod (p ^ 2)) ^ (2 * (h - 3)) * (k : ZMod (p ^ 2)) =
          ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 6) := by
        rw [← pow_succ, show 2 * (h - 3) + 1 = p - 6 by omega]
      linear_combination -((h - 2 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * hpow6
    rw [Finset.sum_congr rfl hu_exp, Finset.sum_sub_distrib]
    obtain ⟨t, ht⟩ := OMA.R_oeis_a246133_R1.dvd_sum_pow p hp (p - 6) (by omega) (by omega)
    have hsum_cast : (∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 6)) =
        (p : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) := by
      have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) ht
      push_cast at this
      exact this
    have hsub_zero : ∑ k ∈ Ico 1 p,
        ((h - 2 : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
          ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 6) = 0 := by
      rw [← Finset.mul_sum, hsum_cast]
      linear_combination ((h - 2 : ℕ) : ZMod (p ^ 2)) * (t : ZMod (p ^ 2)) * hp2z
    rw [hsub_zero, sub_zero]
  set Shalf1 : ZMod (p ^ 2) := ∑ j ∈ Ico 1 (h + 1), (a j)⁻¹
  set Shalf2 : ZMod (p ^ 2) := ∑ j ∈ Ico 1 (h + 1), (a j)⁻¹ ^ 2
  have hT0_eq : T.coeff 0 = ∏ j ∈ Ico 1 (h + 1), a j := coeff_zero_prod_X_add_C _ _
  have hT1 : T.coeff 1 = T.coeff 0 * Shalf1 := by
    rw [hT0_eq]
    exact coeff_one_prod_X_add_C (Ico 1 (h + 1)) a (fun j => (a j)⁻¹) fun j hj =>
      ha_inv j (mem_Ico.2 ⟨(mem_Ico.1 hj).1, by have := (mem_Ico.1 hj).2; omega⟩)
  have hT2 : 2 * T.coeff 2 = T.coeff 0 * (Shalf1 ^ 2 - Shalf2) := by
    rw [hT0_eq]
    exact coeff_two_prod_X_add_C (Ico 1 (h + 1)) a (fun j => (a j)⁻¹) fun j hj =>
      ha_inv j (mem_Ico.2 ⟨(mem_Ico.1 hj).1, by have := (mem_Ico.1 hj).2; omega⟩)
  have hShalf1_mod : φ Shalf1 = 0 := by
    have hm := congrArg φ hT1
    rw [hcoeff_mod 1 (by omega) (by omega), map_mul, hcoeff0_mod] at hm
    linear_combination hm
  have hShalf1_sq : Shalf1 ^ 2 = 0 := by
    have hmul0 : Shalf1 * Shalf1 = 0 := by
      simpa using mul_eq_of_castHom_eq hp.pos Shalf1 0 Shalf1 (by rw [hShalf1_mod, map_zero]) hShalf1_mod
    linear_combination hmul0
  rw [hShalf1_sq, zero_sub] at hT2
  have hr1_zero : ∑ k ∈ Ico 1 p, T.coeff 1 * (- (a k)⁻¹) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_neg_distrib]
    have hW1 : ∑ k ∈ Ico 1 p, (a k)⁻¹ = 2 * Shalf1 := by
      rw [symm_sum_double p hp_odd (fun k => (a k)⁻¹)
        (fun j hj => by rw [ha_symm j hj]), two_smul, two_mul]
    rw [hW1, mul_comm]
    have hneg_mod : φ (-(2 * Shalf1)) = 0 := by
      rw [map_neg, map_mul, hShalf1_mod, mul_zero, neg_zero]
    simpa using mul_eq_of_castHom_eq hp.pos (-(2 * Shalf1)) 0 (T.coeff 1)
      (by rw [hneg_mod, map_zero]) (hcoeff_mod 1 (by omega) (by omega))
  have hr2_eq : ∑ _k ∈ Ico 1 p, T.coeff 2 = - T.coeff 2 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hp1_mod : φ ((p - 1 : ℕ) : ZMod (p ^ 2)) = φ (-1) := by
      rw [map_natCast, Nat.cast_sub hp.one_le, ZMod.natCast_self, zero_sub, Nat.cast_one,
        map_neg, map_one]
    simpa using mul_eq_of_castHom_eq hp.pos ((p - 1 : ℕ) : ZMod (p ^ 2)) (-1) (T.coeff 2)
      hp1_mod (hcoeff_mod 2 (by omega) (by omega))
  have hr0_eq : ∑ k ∈ Ico 1 p, T.coeff 0 * ((a k)⁻¹ ^ 2) = T.coeff 0 * (2 * Shalf2) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [symm_sum_double p hp_odd (fun k => (a k)⁻¹ ^ 2)
      (fun j hj => by rw [ha_symm j hj]), two_smul, two_mul]
  rw [htop_eq, hpow0, hmid_zero, hr2_eq, hr1_zero, hr0_eq] at hsum_eval
  have h5 : (5 : ZMod (p ^ 2)) * (T.coeff 0 * Shalf2) = 0 := by
    linear_combination 2 * hsum_eval + hT2
  have hu5 : IsUnit (5 : ZMod (p ^ 2)) := by
    change IsUnit ((5 : ℕ) : ZMod (p ^ 2))
    exact OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1.single_unit p 2 5 hp
      (mem_Ico.mpr ⟨by omega, by omega⟩)
  have huT0 : IsUnit (T.coeff 0) := by
    rw [hT0_eq, isUnit_iff_exists_inv]
    refine ⟨∏ j ∈ Ico 1 (h + 1), (a j)⁻¹, ?_⟩
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j hj =>
      ha_inv j (mem_Ico.2 ⟨(mem_Ico.1 hj).1, by have := (mem_Ico.1 hj).2; omega⟩)
  have h0' : T.coeff 0 * Shalf2 = 0 :=
    hu5.mul_left_cancel (h5.trans (mul_zero (5 : ZMod (p ^ 2))).symm)
  exact huT0.mul_left_cancel (h0'.trans (mul_zero (T.coeff 0)).symm)

theorem glaisher_cubic_reverse :
    ∀ p : ℕ, p.Prime → 11 ≤ p →
      (p : ℤ) ∣ (bernoulli (p - 5)).num →
        ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3 = 0 := by
  intro p hp hp11 hbern
  have h2 : ((bernoulli (p - 5)).den : ZMod (p ^ 2)) *
      ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) =
      (p : ZMod (p ^ 2)) * ((bernoulli (p - 5)).num : ZMod (p ^ 2)) :=
    faulhaber_mod_sq_p5 p hp hp11
  have hrhs0 : (p : ZMod (p ^ 2)) * ((bernoulli (p - 5)).num : ZMod (p ^ 2)) = 0 := by
    have hcast : (p : ZMod (p ^ 2)) * ((bernoulli (p - 5)).num : ZMod (p ^ 2)) =
        (((p : ℤ) * (bernoulli (p - 5)).num : ℤ) : ZMod (p ^ 2)) := by
      push_cast; rfl
    rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [sq]
    exact Int.mul_dvd_mul_left (p : ℤ) hbern
  rw [hrhs0] at h2
  have hden_unit : IsUnit ((bernoulli (p - 5)).den : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime _ _).2
      ((not_dvd_bernoulli_den p hp (by omega) (p - 5) (by omega)).pow_right 2)
  have hpow0 : ∑ k ∈ Ico 1 p, ((k : ℕ) : ZMod (p ^ 2)) ^ (p - 5) = 0 :=
    hden_unit.mul_left_cancel (h2.trans (mul_zero _).symm)
  have hw2 : ∑ j ∈ Ico 1 (p / 2 + 1), (((j * (p - j) : ℕ) : ZMod (p ^ 2)))⁻¹ ^ 2 = 0 :=
    poly_bridge_p5 p hp hp11 hpow0
  let S := Ico 1 (p / 2 + 1)
  let w3 := fun k : ℕ => (((k * (p - k) : ℕ) : ZMod (p ^ 3))⁻¹)
  have h23 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2))
      (∑ k ∈ S, (w3 k) ^ 2) = 0 := by
    rw [map_sum, ← hw2]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨lo, hi⟩ := mem_Ico.mp hk
    rw [map_pow, OMA.R_oeis_a246133_R1_H1_R2.cast_inverse _ _
      (OMA.R_oeis_a246133_R1_H1_R2.pair_unit p 3 k hp (mem_Ico.mpr ⟨lo, by omega⟩))]
  have hmul : (p : ZMod (p ^ 3)) * ∑ k ∈ S, (w3 k) ^ 2 = 0 := by
    simpa only [pow_one] using
      OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1.pow_mul_eq_zero_of_castHom hp.pos
        (a := 2) (c := 1) (b := 3) rfl (∑ k ∈ S, (w3 k) ^ 2) h23
  have hnil : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  calc
    ∑ k ∈ Ico 1 p, ((k : ZMod (p ^ 3)))⁻¹ ^ 3
      = ∑ k ∈ S, (((k : ZMod (p ^ 3)))⁻¹ ^ 3 + (((p - k : ℕ) : ZMod (p ^ 3)))⁻¹ ^ 3) :=
        OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1.paired_sum p (hp.odd_of_ne_two (by omega))
          (fun k => ((k : ZMod (p ^ 3)))⁻¹ ^ 3)
    _ = ∑ k ∈ S, -(3 * ((p : ZMod (p ^ 3)) * (w3 k) ^ 2)) := by
        refine sum_congr rfl fun k hk => ?_
        obtain ⟨lo, hi⟩ := mem_Ico.mp hk
        have hk_full : k ∈ Ico 1 p := mem_Ico.mpr ⟨lo, by omega⟩
        have hpk_full : p - k ∈ Ico 1 p := mem_Ico.mpr ⟨by omega, by omega⟩
        refine OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1.inv_pair_cube_add
          (p : ZMod (p ^ 3)) (k : ZMod (p ^ 3)) ((p - k : ℕ) : ZMod (p ^ 3))
          ((k : ZMod (p ^ 3)))⁻¹ (((p - k : ℕ) : ZMod (p ^ 3)))⁻¹ (w3 k) ?_
          (ZMod.mul_inv_of_unit _
            (OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1.single_unit p 3 k hp hk_full))
          (ZMod.mul_inv_of_unit _
            (OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1.single_unit p 3 (p - k) hp hpk_full))
          ?_ hnil
        · rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
        · rw [← Nat.cast_mul]
          exact ZMod.mul_inv_of_unit _ (OMA.R_oeis_a246133_R1_H1_R2.pair_unit p 3 k hp hk_full)
    _ = -(3 * ((p : ZMod (p ^ 3)) * ∑ k ∈ S, (w3 k) ^ 2)) := by
        rw [sum_neg_distrib, mul_sum, mul_sum]
    _ = 0 := by rw [hmul, mul_zero, neg_zero]

end OMA.GlaisherCubicReverse

theorem OMA.solution : OMA.R_oeis_a246133_R1_H1_R2_H2_R1_H3_R1.H1 :=
  OMA.GlaisherCubicReverse.glaisher_cubic_reverse
