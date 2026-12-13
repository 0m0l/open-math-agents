import OMAStatements.S_mo_389979
import Mathlib

namespace OMA.MO389979

open Polynomial
open scoped BigOperators

def recurrence {R : Type*} [Ring R] (a c : R) (n : ℕ) : R × R :=
  match n with
  | 0 => (2, a)
  | n + 1 => let p := recurrence a c n; (p.2, a * p.2 - c * p.1)

def term {R : Type*} [Ring R] (a c : R) (n : ℕ) : R :=
  (recurrence a c n).1

lemma term_zero {R : Type*} [Ring R] (a c : R) : term a c 0 = 2 := rfl

lemma term_one {R : Type*} [Ring R] (a c : R) : term a c 1 = a := rfl

lemma term_step {R : Type*} [Ring R] (a c : R) (n : ℕ) :
    term a c (n + 2) = a * term a c (n + 1) - c * term a c n := rfl

lemma map_term {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a c : R) (n : ℕ) :
    f (term a c n) = term (f a) (f c) n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [term_zero, term_zero]
    exact map_natCast f 2
  | one => simp [term_one]
  | more n h₁ h₂ => rw [term_step, map_sub, map_mul, map_mul, h₁, h₂, term_step]

-- The factor 2 (2d)^n clears the denominators of the shifted Chebyshev polynomial.
noncomputable def sample (d : ℤ) (n : ℕ) : ℤ[X] :=
  term (C (5 * (d + 1)) * X - C 4) (C (4 * d * d)) n

lemma sample_eval (d : ℤ) (n : ℕ) (x : ℤ) :
    (sample d n).eval x = term (5 * (d + 1) * x - 4) (4 * d * d) n := by
  change evalRingHom x (term _ _ _) = _
  rw [map_term]
  simp only [coe_evalRingHom, eval_sub, eval_mul, eval_C, eval_X]

lemma sample_degree (d : ℤ) (n : ℕ) : (sample d n).natDegree ≤ n := by
  have ha : (C (5 * (d + 1)) * X - C 4 : ℤ[X]).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X, zero_add])
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [sample, term_zero, show (2 : ℤ[X]) = C 2 from (map_natCast C 2).symm, natDegree_C]
  | one => simpa only [sample, term_one] using ha
  | more n h₁ h₂ =>
    rw [sample, term_step]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      change (C (5 * (d + 1)) * X - C 4 : ℤ[X]).natDegree + (sample d (n + 1)).natDegree ≤ n + 2
      omega
    · apply natDegree_mul_le.trans
      change (C (4 * d * d) : ℤ[X]).natDegree + (sample d n).natDegree ≤ n + 2
      simp only [natDegree_C, zero_add]
      omega

lemma sample_bound (d : ℤ) (hd : 238 ≤ d ∧ d ≤ 239) (n j : ℕ) :
    |(sample d n).coeff j| ≤ 2 * (2048 : ℤ)^n := by
  have ha : |5 * (d + 1)| ≤ 1200 := by
    rw [abs_of_nonneg (by omega)]
    omega
  have hc : |4 * d * d| ≤ 228484 := by
    have h0 : 0 ≤ d := by omega
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd.2) (show 0 ≤ 239 + d by omega)]
  induction n using Nat.twoStepInduction generalizing j with
  | zero =>
    simp only [sample, term_zero, pow_zero, mul_one]
    rw [show (2 : ℤ[X]) = C 2 from (map_natCast C 2).symm, coeff_C]
    split <;> norm_num
  | one =>
    rw [sample, term_one, coeff_sub, coeff_C_mul, coeff_C]
    calc
      _ ≤ |5 * (d + 1) * (X : ℤ[X]).coeff j| + |ite (j = 0) (4 : ℤ) 0| :=
        abs_sub _ _
      _ ≤ 2 * (2048 : ℤ)^1 := by
        rw [coeff_X, pow_one]
        have hb : 0 ≤ d + 1 := by omega
        split <;> split <;> simp_all [abs_mul, abs_of_nonneg hb]
        omega
  | more n h₁ h₂ =>
    have hrec : sample d (n + 2) =
        (C (5 * (d + 1)) * X - C 4) * sample d (n + 1) -
          C (4 * d * d) * sample d n := term_step _ _ _
    rw [hrec]
    simp only [sub_mul, mul_assoc, coeff_sub, coeff_C_mul]
    have hx : |(X * sample d (n + 1)).coeff j| ≤ 2 * (2048 : ℤ)^(n + 1) := by
      cases j with
      | zero => simp
      | succ j =>
        rw [coeff_X_mul]
        exact h₂ j
    have hb (m : ℕ) : 0 ≤ 2 * (2048 : ℤ)^m := by positivity
    calc
      _ ≤ (|5 * (d + 1)| * |(X * sample d (n + 1)).coeff j| +
            4 * |(sample d (n + 1)).coeff j|) + |4 * d * d| * |(sample d n).coeff j| := by
        let u := 5 * (d + 1) * (X * sample d (n + 1)).coeff j
        let v := 4 * (sample d (n + 1)).coeff j
        let w := 4 * d * d * (sample d n).coeff j
        have hh := (abs_sub (u-v) w).trans (add_le_add_left (abs_sub u v) |w|)
        simpa only [u, v, w, mul_assoc, abs_mul, show |(4 : ℤ)| = 4 by norm_num] using hh
      _ ≤ (1200 * (2 * (2048 : ℤ)^(n + 1)) + 4 * (2 * (2048 : ℤ)^(n + 1))) +
            228484 * (2 * (2048 : ℤ)^n) := by
        exact add_le_add
          (add_le_add (mul_le_mul ha hx (abs_nonneg _) (by norm_num))
            (mul_le_mul_of_nonneg_left (h₂ j) (by norm_num)))
          (mul_le_mul hc (h₁ j) (abs_nonneg _) (by norm_num))
      _ ≤ _ := by
        simp only [pow_succ']
        linarith [hb n]

-- Sum the absolute values of the balanced digits, starting with the constant term.
def digits (b : ℤ) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n+1, x =>
    let y := x + b / 2
    (y % b - b / 2).natAbs + digits b n (y / b)

lemma digits_eq (b : ℤ) (hb : 0 < b) (n : ℕ) (p : ℤ[X])
    (h : ∀ j, - (b / 2) ≤ p.coeff j ∧ p.coeff j < b - b / 2) :
    digits b n (p.eval b) = ∑ j ∈ Finset.range n, (p.coeff j).natAbs := by
  induction n generalizing p with
  | zero => simp [digits]
  | succ n ih =>
    have hh : 0 ≤ p.coeff 0 + b / 2 ∧ p.coeff 0 + b / 2 < b := by
      obtain ⟨h₁, h₂⟩ := h 0
      omega
    have he : p.eval b + b / 2 = p.divX.eval b * b + (p.coeff 0 + b / 2) := by
      have he := congrArg (eval b) (divX_mul_X_add p)
      simp only [eval_add, eval_mul, eval_X, eval_C] at he
      omega
    rw [digits, he, add_comm (p.divX.eval b * b), mul_comm (p.divX.eval b) b,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt hh.1 hh.2,
      Int.add_mul_ediv_left _ _ (ne_of_gt hb),
      Int.ediv_eq_zero_of_lt_abs hh.1 (by simpa only [abs_of_pos hb] using hh.2),
      zero_add,
      add_sub_cancel_right, ih]
    · rw [Finset.sum_range_succ']
      simp [coeff_divX, add_comm]
    · simpa only [coeff_divX] using fun j => h (j + 1)

lemma scaled (s : ℝ) (p : ℝ[X]) (n : ℕ) :
    term (C (2 * s) * p) (C (s * s)) n =
    C (2 * s^n) * (Chebyshev.T ℝ (n : ℤ)).comp p := by
  induction n using Nat.twoStepInduction with
  | zero => simp [term_zero, map_ofNat]
  | one => simp [term_one]
  | more n h₁ h₂ =>
    push_cast
    have htwo : (2 : ℝ[X]).comp p = C 2 := by
      rw [show (2 : ℝ[X]) = C 2 from (map_natCast C 2).symm, C_comp]
    rw [term_step, h₁, h₂, Chebyshev.T_add_two, sub_comp, mul_comp, mul_comp,
      X_comp, htwo]
    push_cast
    simp only [pow_succ, map_mul]
    ring

noncomputable def shift (d : ℤ) : ℝ := (4/5) * ((d : ℝ) - 1) / ((d : ℝ) + 1)

lemma shifted_sample (d : ℤ) (hd : 0 < d) (n : ℕ) :
    S_mo_389979.shifted n (4/5) (shift d) =
      C (|(↑((sample d n).eval 1) : ℝ)|⁻¹) * (sample d n).map (Int.castRingHom ℝ) := by
  have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let a : ℝ := 2 / (4/5 + shift d)
  let b : ℝ := 2 * shift d / (4/5 + shift d) - 1
  let p : ℝ[X] := C a * X + C b
  let s : ℝ := 2 * (d : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hab : (2 * s) * a = 5 * ((d : ℝ) + 1) ∧ (2 * s) * b = -4 := by
    have hadd : (d : ℝ) + 1 ≠ 0 := by positivity
    have hsum : (4/5 : ℝ) + shift d = (8/5) * d / ((d : ℝ) + 1) := by
      unfold shift
      field_simp
      ring
    dsimp [a, b, s]
    rw [hsum]
    unfold shift
    constructor <;> field_simp <;> ring
  have hp : (sample d n).map (Int.castRingHom ℝ) =
      C (2 * s^n) * (Chebyshev.T ℝ (n : ℤ)).comp p := by
    rw [sample]
    change (mapRingHom (Int.castRingHom ℝ)) (term _ _ _) = _
    rw [map_term, ← scaled]
    congr 1
    · simp only [coe_mapRingHom, Polynomial.map_sub, Polynomial.map_mul,
        map_C, map_X, Int.coe_castRingHom, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
        Int.cast_one]
      dsimp [p]
      change C (5 * ((d : ℝ) + 1)) * X - C 4 = C (2 * s) * (C a * X + C b)
      rw [mul_add (C (2 * s)) (C a * X) (C b),
        ← mul_assoc (C (2 * s)) (C a) X, ← C.map_mul, ← C.map_mul,
        hab.1, hab.2, map_neg, sub_eq_add_neg]
    · simp only [coe_mapRingHom, map_C, Int.coe_castRingHom, Int.cast_mul, Int.cast_ofNat]
      congr 1
      dsimp [s]
      ring
  have harg : p.eval 1 = 2 * (1 + shift d) / (4/5 + shift d) - 1 := by
    simp [p, a, b]
    ring
  have hm : ((sample d n).map (Int.castRingHom ℝ)).eval 1 = ↑((sample d n).eval 1) := by
    simpa only [map_one, Int.coe_castRingHom] using
      (eval_map_apply (p := sample d n) (Int.castRingHom ℝ) (1 : ℤ))
  have he := congrArg (eval (1 : ℝ)) hp
  rw [hm, eval_mul, eval_C, eval_comp, harg] at he
  unfold S_mo_389979.shifted
  change C _ * (Chebyshev.T ℝ (n : ℤ)).comp p = _
  rw [hp, he, abs_mul, abs_of_pos (show 0 < 2 * s^n by positivity), mul_inv_rev,
    ← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ (show 2 * s^n ≠ 0 by positivity), mul_one]

-- Each coefficient is at most 2 * 2048^550 in absolute value.
def base : ℤ := 16 * ((2048 : ℤ)^22)^25

lemma base_pos : 0 < base := by unfold base; positivity

def numerator (d : ℤ) : ℕ :=
  digits base 551 (term (5 * (d + 1) * base - 4) (4 * d * d) 550)

def denominator (d : ℤ) : ℕ :=
  (term (5 * (d + 1) - 4) (4 * d * d) 550).natAbs

lemma norm_eq (d : ℤ) (hd : 238 ≤ d ∧ d ≤ 239) :
    S_mo_389979.coefficientNorm (S_mo_389979.shifted 550 (4/5) (shift d)) =
      (numerator d : ℝ) / (denominator d : ℝ) := by
  let q := sample d 550
  let p := C (|((q.eval 1 : ℤ) : ℝ)|⁻¹) * q.map (Int.castRingHom ℝ)
  have hcoeff (j : ℕ) : |p.coeff j| = |((q.eval 1 : ℤ) : ℝ)|⁻¹ * ((q.coeff j).natAbs : ℝ) := by
    simp only [p, coeff_C_mul, coeff_map, Int.coe_castRingHom, abs_mul, abs_inv, abs_abs,
      Nat.cast_natAbs, Int.cast_abs]
  have hs : p.support ⊆ Finset.range 551 := by
    intro j hj
    apply Finset.mem_range.mpr
    by_contra! h
    have hzero : q.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by
      have := sample_degree d 550
      change q.natDegree ≤ 550 at this
      omega)
    exact (mem_support_iff.mp hj) (by simp [p, hzero])
  have hdigit : ∀ j, - (base / 2) ≤ q.coeff j ∧ q.coeff j < base - base / 2 := by
    intro j
    have hj := sample_bound d hd 550 j
    have hbase : base = 16 * (2048 : ℤ)^550 := by unfold base; rw [← pow_mul]
    have hpow : 0 < (2048 : ℤ)^550 := by positivity
    change |q.coeff j| ≤ _ at hj
    obtain ⟨hl, hu⟩ := abs_le.mp hj
    rw [hbase]
    omega
  rw [shifted_sample d (by omega), S_mo_389979.coefficientNorm]
  change ∑ j ∈ p.support, |p.coeff j| = _
  rw [Finset.sum_subset hs (fun j _ hj => by simp [notMem_support_iff.mp hj])]
  simp_rw [hcoeff]
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← digits_eq base base_pos 551 q hdigit]
  simp only [q, sample_eval, mul_one]
  rw [mul_comm, ← div_eq_mul_inv]
  change _ = (numerator d : ℝ) / ((term (5 * (d + 1) - 4) (4 * d * d) 550).natAbs : ℝ)
  rw [Nat.cast_natAbs, Int.cast_abs]
  rfl

lemma base_value : base = 0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  norm_num [base]

set_option maxRecDepth 10000 in
lemma numerator_238 : numerator 238 = 0x47ca65441079b2532bbe17de69d7fb21361f55a501f1285d0fd763d5b882cec92bd074a2df376cad75192824a3ddd9789e3d90999c6f98e56bcdfc265e9d31f98ae5fd0ffb07d3fa762777860562a392b3b819f46a3fad4aa51c7cd0696ebf0be567f8467a8b77269b8627e2c523a118fafd175b7f0b701ed97c353e871c80b0e9bbf46ab78b7f16fcca516c725c6499f647d5f659fa901e320c38dc38bf5674f14a1c8d6c11a685c6aaf63d017bf1e6a935b4006f17737eddcda2ee4ae13f6af6b686423bedf25faacbf51cb57a32246fa2367b9cf2ee94562102fd7eafdcd25878af64aadbd0e4ee3370acb31fe71f414e5ab10d83e7600e6b3fa3e36d6e5e47bbe0380da719544be119ec97b0858a1b286ea5e651fb2aeb83224a928e21a971ab9d063f04ffb7fa75ae03b2fa25e805efeb4b96b9e542bbbaa8c8653af5f923bcdbeeff87caa7cb47ba5d7d80a5e794f191bf023b3b87e3662a0d1005e83f5c8f35a0d6b6e856e8e09d1abc93a69c44d88e47e02f3c3fd90cd2077b226be0a35c0e25f0f25602b3b0535600b47ff07061a3eec96ec2bdf5e6986838f3a42a29b7d864a258311cea5adc2dc7b345bb43606932714d439a7546ee49049ca48ff55b19c9ae9092008c3ab6e876a9ccaccde9ecc62b2401a4b0f50c18de547bf4a6cab8e8f65847fbeaf0546bb76357b76822c766e91643814b89f8e1bf2da975202df35bb4dd75a810ccd1c007d785234399167918c5764451ae90ddf8a30f5d5d6f76fb2152b3f23cff12d9cd412ec4ee19ebaa473472d3a24ff0ead6f83f574b397d3ae79a8bb1129e81546e40904e6a2c1aece297cca910e06aed5a43894053fe650ddbfc62f3e022c6687dff9ddabe08f1873adf7bce5b80abeb79346da838ea31e762a69ab1610993f7ec30f7a40abc38a9cfc7997d32ea9425b12de476edd169d1be24583a619d338b6db7a3187166b84f4608a717a895720a0d599347e7bb3d92548cfbadd55b9e61 := by
  unfold numerator
  rw [base_value]
  rfl

set_option maxRecDepth 10000 in
lemma denominator_238 : denominator 238 = 0x9941690f742e65dafa24e138a213f9fa76a467b648254c5b2b040c68aebbb42f8e723f1799e65c7c60dacca94da3e9a173f9b993d65b7b811a4d9d1463e2cf6a7a28e1c1be1b9c08fdbf68bc396b80647ffd185a6bbd22685ac7a6c5f05a7c2093e62b5657c66fac9b2663b5577ceed6713dfe2b7f975676533686c046bb8b771708182ad392074ec1a1cb4413a9e463daf28d9b79e577ba9dc9773f346a6e988838f13444aa3dced0cabfe01b544bd6ec640654f2b19bb85d9138a46cc0ebcc52a7947a816a047767d2959fc2e3829e30627b5edfda6aaaa26d0f787617c4b21b9b7313943c42bd8ea65435f851a13189bce30724718335e1a3cffdc1618154d3beb893b5e4f322b1a50470a80f30865495b449ecec03424f78ceddb105459bc88a7016a772e678b464220e0752df75816a66be7ac33bc60ddc1ae9d4283cdb7a907938d0f538f2be026877e98435c9b0b3a2eee75e3b7f54eff0c53eec544522af13fcb3f3835aad9c49c87b787cb26d37730f8b44339fb893ea7fb65403e2a26e355405aee5df52e9cd20b91de80fb9fcac74d59fe657b8d6d4dd33fbcc194f106a59cf481271b2003728774cbd610214edcd655de6e9d6fc606f900dbfe6b0aaabbb3817ba44a7b65a62ee91ed6095a50d3d13fa9e118dbebf99c69a109848e711e4b28d2c4ed748bcd543c06495768524ab96590f74d859516ca28bc48c162705853945b93b4f6dbb78ab125c4e1f74164f8aa20e08e63a82cd27f523826a73bb366a1c5eafbee2c814123c82cd1f7f9ffe236196c1d7217b54119a51f5958a17f7202d0d211a32aa04f4391250d139320feefb3658b21bd6291fb7e4a2f68e9858e19928a55b1cd5b99cd924811181fb864a18bc3fd04a167995bf0c0f53086c580acc69686aa9fa7eca58f16bd11ec473c414db03085c9bdaf65c585369b3990afb3083d71 := by
  rfl

set_option maxRecDepth 10000 in
lemma numerator_239 : numerator 239 = 0x2ce203f264e5a2ab71bdea807238cee180cd96f13bfa768a76be8d5a78a16555ddf789e95a067fef65750953763afe859d02c159974a7aa6396581dc6a811ae3336898b7c1bd6ab7b271333ee872d7fb448b6b17526da1a4445b02d7185e0d7d1b07296ba51d7737b4bc52cfff7be6b4fe74667d16ba88ab859092321e4ce8646625090a0454b3c925d7cb93a4defaab4e6ae6a696705a96dff4cb960815d7a853397d2668a9fcb2d7e8f86d0b044cda52d3d2d876030ae9b56a160caf1ea51a6b63249e942073caa9e844d408588db3fc9f9f9ab0dd434b5298b65709240ea9cd2396da8c56bfe401f7f2f234ebe87307ced5ec82349bc276937da79f8b4b6141c58d9cc143012e8b6ed177cd996ca3156321b8364860f84baceeeea51ba664dd9fbb1741a3d474e594d59ffc72deae26a8b53ec203df8680cab054a56d628e4643ebbc0dfe2a8360123a73ffad8c23094e7aaeea6018aacde7afc055947d327e8174dda0c7a6097561f388aaca0f0a97c778730cb84eec8e588c57682646defff5a8a2608292291c1842260f0eba30a3d7d5f4e0d5c902cf54f17b06cd427581cb4b98236803776d93b0553f67186842c17c9161becaa1731562e743a4e03e93f56f7a6c72297e3518a59a9492e349074c02aa435317d2452ff16c4bb5674da49be0eef11104b511e544bcbf5fd6ed8f15081fdca1c29f6f082b5d4b1864608b2706bc9cf3d06459e07f0a98c1b5cad9bc1e49b30d872f8b50960e6b4e5fa1858506739e57fcd6f00ea10eaaab9f3f60b79b431f5acfc4e28bf28e46deff7c4637bbc8c8591ca1929f4e7f26759454aab5a8d4d56eb4d42b7478341452d6038796cdc5b01dbfdcc3c87cc99e429893a06a6a27ce7e10d580dd2aee5e5103b1281b2d2725e4198800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  unfold numerator
  rw [base_value]
  rfl

set_option maxRecDepth 10000 in
lemma denominator_239 : denominator 239 = 0x5fcfce8fb35de64806892ac36b000ddb5cd30d3a6275a38feac0f2c93821258274145bed1f1ff9ed8c3570fd425735c4f1d7111a34e770dcb4c95050e657eb515d3880695529263ed6f3ab42759a4ace266192b640be3be9fba70dde39fc9f84c2e382d6e919c77c824c6b045163232acf102ba7fc139adea73f58e9076d3a9a0e1635d148cd88734f1b96e7fc39f5ed118261645ff5cec93cf7d6fc99293ca990393ae4341347e49d9676a7b70b3160edd1f570abd5e5b1855bbed0b440d4f32175be7f1f058a06ac81c76a6255ebd14484fcf218609c4c5eb026c1ce31526bb61a1ccc141f3f4cb4bf68bda7f143becd124065af13c9656832a430d3d22088208255db9e9ace4fa2bddd5d63527077dac89526cd2f6c93f04a4688659f7a206cba64ba676669c531d22fedf57649d9e650f6843d940a7d5a5a20856ee752e6c5b883c854443bdb6dc57914026b92eaf8f6c59c01083436b9c874a70fabe8148a97b81da2fe38878280d60c7696e8c2a3cd434dc0bbda04777adf1b8bed1ce10688a92949e5e1ca7e81c5d65bcfc4e01ecd4ec25750a38647ea6a1c71413be89f80053786cd0c8961d1ae0b835898baea438d22764ddc355ba13b3a8dbf7bbb39230742485704796b7e53d4c9e45bd7b767976c798a92fc934a32678d93cb2b9c5ab2e0c366c2f0266925b34c2aa44585d2a31f27797e0b9f74b21f0f8c87e7c6b350d5e49b350ae7bf38afdaae5454e17531101a51d3516a8ccc25370329a783928f2f55ca9e5b89f0e76a6bb8c8415a9395fa5eaddb948386f47911cdb48e79e8989a7fe8003ab2b6f9e294719f6cd3a2d43467bbf0f2469e50e3eb550a2a9f1ba188800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  rfl

lemma witness : 0 < denominator 238 ∧ 0 < denominator 239 ∧
    numerator 238 * denominator 239 < numerator 239 * denominator 238 := by
  rw [numerator_238, numerator_239, denominator_238, denominator_239]
  norm_num

end OMA.MO389979

open OMA.MO389979

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389979.main) := by
  intro h
  have hm₁ : shift 238 ∈ Set.Icc (0 : ℝ) (4/5) := by
    constructor <;> norm_num [shift]
  have hm₂ : shift 239 ∈ Set.Icc (0 : ℝ) (4/5) := by
    constructor <;> norm_num [shift]
  have hshift : shift 238 ≤ shift 239 := by norm_num [shift]
  have hle := h (4/5) (by norm_num) (by norm_num) 550 (by norm_num) hm₁ hm₂ hshift
  change S_mo_389979.coefficientNorm (S_mo_389979.shifted 550 (4/5) (shift 239)) ≤
    S_mo_389979.coefficientNorm (S_mo_389979.shifted 550 (4/5) (shift 238)) at hle
  rw [norm_eq 238 (by norm_num), norm_eq 239 (by norm_num)] at hle
  obtain ⟨hd₁, hd₂, hcross⟩ := witness
  have hd₁' : 0 < (denominator 238 : ℝ) := by exact_mod_cast hd₁
  have hd₂' : 0 < (denominator 239 : ℝ) := by exact_mod_cast hd₂
  have hcross' :
      (numerator 238 : ℝ) * denominator 239 < (numerator 239 : ℝ) * denominator 238 := by
    simpa only [Nat.cast_mul] using (Nat.cast_lt (α := ℝ)).mpr hcross
  exact (not_le_of_gt hcross') ((div_le_div_iff₀ hd₂' hd₁').mp hle)
