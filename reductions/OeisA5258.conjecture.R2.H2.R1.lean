import OMAReductions.R_OeisA5258_conjecture_R2
import Mathlib

/-! Binary Newton edges, finite-field degree obstructions, and integer evaluation tests
for factors of the Apéry polynomial. -/

namespace OMA.R_OeisA5258_conjecture_R2_H2_R1

open Polynomial OeisA5258

/-- If the lower binary edges each rise by one, their widths are distinct powers of
two. Transfer this coefficient information to the degrees of rational factors. -/
def H1 : Prop :=
  ∀ (n : ℕ) (a : ℕ → ℕ), (∀ k ≤ n, 0 < a k) →
    (∀ e h m : ℕ, n = 2 ^ (e + 1) * h + m → 2 ^ e ≤ m → m < 2 * 2 ^ e →
      let A := 2 ^ (e + 1) * h
      let B := 2 ^ e
      let s := (Nat.digits 2 h).sum
      (a A).factorization 2 = s ∧ (a (A+B)).factorization 2 = s+1 ∧
        ∀ t : ℕ, 0 < t → t < B → B * s + t < B * (a (A+t)).factorization 2) →
    ∀ g : ℚ[X], g ∣ (∑ k ∈ Finset.range (n+1), C (a k : ℚ) * X^k) →
      (g.natDegree &&& n) = g.natDegree

/-- After the binary and mod-p tests, exclude the surviving degrees by integer
evaluations. For each fixed degree, finitely many polynomials survive the
first d+1 evaluations, as their values there determine them uniquely. A single
additional integer can therefore eliminate every remaining false candidate. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let F : ℤ[X] := ∑ i ∈ Finset.range (n+1),
      C ((n.choose i ^ 2 * (n+i).choose i : ℕ) : ℤ) * X^i
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n ∧
      ∀ d : ℕ, 0 < d → d ≤ p-n-1 → (d &&& n) = d →
        (p-n-1 < n-d → ∃ u : (ZMod p)[X],
          u ∣ F.map (Int.castRingHom (ZMod p)) ∧ u.natDegree = d) →
        ∃ j : ℤ, ∀ h : ℤ[X], h.natDegree = d → h.coeff 0 = 1 →
          (∀ i : Fin (d+1), h.eval (i.val : ℤ) ∣ F.eval (i.val : ℤ)) →
          ¬ h.eval j ∣ F.eval j

namespace BinaryDigits

private theorem weight_step (x y : ℕ) (hx : x < 2) :
    (Nat.digits 2 (x + 2 * y)).sum = x + (Nat.digits 2 y).sum := by
  by_cases hn : x ≠ 0 ∨ y ≠ 0
  · simp [Nat.digits_add 2 (by decide) x y hx hn]
  · push Not at hn
    simp [hn.1, hn.2]

private theorem weight_block (e h m : ℕ) (hm : m < 2 ^ e) :
    (Nat.digits 2 (2 ^ e * h + m)).sum = (Nat.digits 2 h).sum + (Nat.digits 2 m).sum := by
  induction e generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    simp [this]
  | succ e ih =>
    have hd : m / 2 < 2 ^ e := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]
      simpa only [pow_succ] using hm
    have hr : m % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm' : m % 2 + 2 * (m / 2) = m := Nat.mod_add_div ..
    calc
      (Nat.digits 2 (2 ^ (e + 1) * h + m)).sum =
          (Nat.digits 2 (m % 2 + 2 * (2 ^ e * h + m / 2))).sum := by
        apply congrArg (fun n : ℕ => (Nat.digits 2 n).sum)
        rw [pow_succ, mul_assoc, Nat.mul_comm 2 h, ← mul_assoc, Nat.mul_comm (2 ^ e * h) 2]
        omega
      _ = (Nat.digits 2 h).sum + (Nat.digits 2 m).sum := by
        have hw : (Nat.digits 2 m).sum = m % 2 + (Nat.digits 2 (m / 2)).sum :=
          (congrArg (fun n : ℕ => (Nat.digits 2 n).sum) hm').symm.trans (weight_step _ _ hr)
        rw [weight_step _ _ hr, ih _ hd, hw]
        omega

private theorem weight_double_block (e h r : ℕ) (hr : r < 2 ^ e * 2) :
    (Nat.digits 2 (2 ^ e * (2 * h) + r)).sum = (Nat.digits 2 h).sum + (Nat.digits 2 r).sum := by
  have hd : r / 2 ^ e < 2 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    simpa [Nat.mul_comm] using hr
  have hm : r % 2 ^ e < 2 ^ e := Nat.mod_lt _ (by positivity)
  have hsplit : 2 ^ e * (r / 2 ^ e) + r % 2 ^ e = r := by
    rw [Nat.add_comm, Nat.mod_add_div]
  have hleft : 2 ^ e * (2 * h) + r =
      2 ^ e * (r / 2 ^ e + 2 * h) + r % 2 ^ e := by
    rw [Nat.mul_add]
    omega
  have hw : (Nat.digits 2 r).sum =
       (Nat.digits 2 (r / 2 ^ e)).sum + (Nat.digits 2 (r % 2 ^ e)).sum :=
    (congrArg (fun n : ℕ => (Nat.digits 2 n).sum) hsplit).symm.trans (weight_block _ _ _ hm)
  rw [hleft, weight_block _ _ _ hm, weight_step _ _ hd, hw]
  have hz : (Nat.digits 2 (r / 2 ^ e)).sum = r / 2 ^ e := by
    simpa using weight_step (r / 2 ^ e) 0 hd
  omega

private theorem factorial_weight (n : ℕ) :
    n.factorial.factorization 2 + (Nat.digits 2 n).sum = n := by
  have hs : (Nat.digits 2 n).sum ≤ n := by
    calc
      (Nat.digits 2 n).sum ≤ Nat.ofDigits 2 (Nat.digits 2 n) := Nat.sum_le_ofDigits _ (by decide)
      _ = n := Nat.ofDigits_digits 2 n
  have hv : n.factorial.factorization 2 = n - (Nat.digits 2 n).sum := by
    simpa using Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two
  omega

private theorem choose_weight {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k).factorization 2 + (Nat.digits 2 n).sum =
      (Nat.digits 2 k).sum + (Nat.digits 2 (n - k)).sum := by
  have hf := Nat.choose_mul_factorial_mul_factorial hkn
  have hv := congrArg (fun z : ℕ => z.factorization 2) hf
  simp only [Nat.factorization_mul
    (Nat.mul_ne_zero (Nat.choose_ne_zero hkn) (Nat.factorial_ne_zero k))
    (Nat.factorial_ne_zero (n - k)),
    Nat.factorization_mul (Nat.choose_ne_zero hkn) (Nat.factorial_ne_zero k),
    Finsupp.add_apply] at hv
  have hn := factorial_weight n
  have hk := factorial_weight k
  have hd := factorial_weight (n - k)
  omega

private theorem coefficient_val {n k : ℕ} (hkn : k ≤ n) :
    (n.choose k ^ 2 * (n + k).choose k).factorization 2 =
      2 * (n.choose k).factorization 2 + ((n + k).choose k).factorization 2 := by
  simp [Nat.factorization_mul (pow_ne_zero 2 (Nat.choose_ne_zero hkn))
    (Nat.choose_ne_zero (Nat.le_add_left k n)), Nat.factorization_pow]

theorem coefficient_val_block (e h m t : ℕ) (ht : t ≤ m) (hm : m < 2 ^ e) :
    ((2 ^ e * h + m).choose (2 ^ e * h + t) ^ 2 *
      (2 ^ e * h + m + (2 ^ e * h + t)).choose (2 ^ e * h + t)).factorization 2 =
      (Nat.digits 2 h).sum + (m.choose t ^ 2 * (m + t).choose t).factorization 2 := by
  have ht' : t < 2 ^ e := by omega
  have hs : m + t < 2 ^ e * 2 := by omega
  have hlarge : 2 ^ e * h + t ≤ 2 ^ e * h + m := by omega
  have ha := choose_weight hlarge
  have hb := choose_weight ht
  have hc := choose_weight (Nat.le_add_left (2 ^ e * h + t) (2 ^ e * h + m))
  have hd := choose_weight (Nat.le_add_left t m)
  have hr : 2 ^ e * h + m + (2 ^ e * h + t) = 2 ^ e * (2 * h) + (m + t) := by ring
  have hsub : 2 ^ e * h + m - (2 ^ e * h + t) = m - t := by omega
  rw [hsub, weight_block _ _ _ hm, weight_block _ _ _ ht'] at ha
  rw [Nat.add_sub_cancel, weight_block _ _ _ ht', weight_block _ _ _ hm,
    hr, weight_double_block _ _ _ hs] at hc
  rw [← hr] at hc
  rw [Nat.add_sub_cancel] at hd
  rw [coefficient_val hlarge, coefficient_val ht]
  omega

end BinaryDigits

namespace BinaryVertices

theorem coefficient_even {m t : ℕ} (ht : 0 < t) (htm : t ≤ m) :
    2 ∣ m.choose t ^ 2 * (m + t).choose t := by
  let i := Nat.log 2 t + 1
  let B := 2 ^ i
  have htB : t < B := Nat.lt_pow_succ_log_self (by decide) t
  have hBt : B ≤ t + t := by
    have h := Nat.pow_log_le_self 2 (by omega : t ≠ 0)
    dsimp [B, i]
    rw [pow_succ]
    omega
  let b := i + Nat.log 2 (m + t) + 1
  have hib : i ∈ Finset.Ico 1 b := Finset.mem_Ico.mpr ⟨by dsimp [i]; omega, by dsimp [b]; omega⟩
  have hdvd {n : ℕ} (hn : n ≠ 0) (h : 0 < n.factorization 2) : 2 ∣ n := by
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn).2 h
  by_cases h : B ≤ t + m % B
  · have hf : 0 < ((m + t).choose t).factorization 2 := by
      rw [Nat.factorization_choose' Nat.prime_two (b := b) (by dsimp [b]; omega)]
      apply Finset.card_pos.mpr
      refine ⟨i, Finset.mem_filter.mpr ⟨hib, ?_⟩⟩
      simpa [← show B = 2^i from rfl, Nat.mod_eq_of_lt htB] using h
    exact dvd_mul_of_dvd_right (hdvd (Nat.ne_of_gt (Nat.choose_pos (by omega))) hf) _
  · have h' : B ≤ t + (m - t) % B := by
      by_contra! hc
      have hm := Nat.add_mod t (m - t) B
      rw [Nat.add_sub_of_le htm, Nat.mod_eq_of_lt htB, Nat.mod_eq_of_lt hc] at hm
      omega
    have hf : 0 < (m.choose t).factorization 2 := by
      rw [Nat.factorization_choose Nat.prime_two htm (b := b)
        (lt_of_le_of_lt (Nat.log_mono_right (by omega : m ≤ m+t)) (by dsimp [b]; omega))]
      apply Finset.card_pos.mpr
      refine ⟨i, Finset.mem_filter.mpr ⟨hib, ?_⟩⟩
      simpa [← show B = 2^i from rfl, Nat.mod_eq_of_lt htB] using h'
    have hd : 2 ∣ m.choose t := hdvd (Nat.choose_ne_zero htm) hf
    exact dvd_mul_of_dvd_left (dvd_pow hd (by decide)) _

theorem coefficient_factorization {m e : ℕ} (hlo : 2^e ≤ m) (hhi : m < 2 * 2^e) :
    (m.choose (2 ^ e) ^ 2 * (m + 2 ^ e).choose (2 ^ e)).factorization 2 = 1 := by
  have hB : 0 < 2^e := by positivity
  have hpow {i : ℕ} (hi : i ≤ e) : 2^e % 2^i = 0 :=
    Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hi)
  have hnc : (m.choose (2^e)).factorization 2 = 0 := by
    rw [Nat.factorization_choose Nat.prime_two hlo (b := e+1)
      (Nat.log_lt_of_lt_pow' (by omega) (by rw [pow_succ]; omega))]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hi
    have hie := (Finset.mem_Ico.mp hi).2
    rw [hpow (by omega), zero_add] at hc
    exact (Nat.not_le_of_gt (Nat.mod_lt _ (by positivity))) hc
  have hc : ((m + 2^e).choose (2^e)).factorization 2 = 1 := by
    rw [Nat.factorization_choose' Nat.prime_two (b := e+2)
      (Nat.log_lt_of_lt_pow' (by omega) (by
        rw [show e + 2 = e + 1 + 1 by omega, pow_succ, pow_succ]
        omega))]
    have heq : (Finset.Ico 1 (e+2)).filter
        (fun i : ℕ => 2^i ≤ 2^e % 2^i + m % 2^i) = {e+1} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨-, hi⟩, h⟩
        by_contra! hne
        rw [hpow (by omega), zero_add] at h
        exact (Nat.not_le_of_gt (Nat.mod_lt _ (by positivity))) h
      · rintro rfl
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [pow_succ, Nat.mod_eq_of_lt (by omega : 2^e < 2^e*2),
          Nat.mod_eq_of_lt (by omega : m < 2^e*2)]
        omega
    rw [heq, Finset.card_singleton]
  have hn : m.choose (2^e) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos hlo)
  have hn' : (m + 2^e).choose (2^e) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  simp [Nat.factorization_mul (pow_ne_zero _ hn) hn', Nat.factorization_pow, hnc, hc]

end BinaryVertices

open BinaryDigits in
/-- The two endpoint ordinates and the strict interior chord inequality for a
binary block. -/
theorem binary_edge (e h m : ℕ) (hlo : 2 ^ e ≤ m) (hhi : m < 2 * 2 ^ e) :
    let c (n k : ℕ) := n.choose k ^ 2 * (n + k).choose k
    let A := 2 ^ (e + 1) * h
    let B := 2 ^ e
    let n := A + m
    (c n A).factorization 2 = (Nat.digits 2 h).sum ∧
    (c n (A + B)).factorization 2 = (Nat.digits 2 h).sum + 1 ∧
    ∀ t : ℕ, 0 < t → t < B →
      B * (Nat.digits 2 h).sum + t < B * (c n (A + t)).factorization 2 := by
  dsimp only
  have hm : m < 2 ^ (e + 1) := by
    rw [pow_succ, Nat.mul_comm]
    exact hhi
  refine ⟨?_, ?_, ?_⟩
  · simpa using coefficient_val_block (e + 1) h m 0 (Nat.zero_le m) hm
  · have hbase : (m.choose (2 ^ e) ^ 2 * (m + 2 ^ e).choose (2 ^ e)).factorization 2 = 1 :=
      BinaryVertices.coefficient_factorization hlo hhi
    rw [coefficient_val_block (e + 1) h m (2 ^ e) hlo hm, hbase]
  · intro t ht htB
    have htm : t ≤ m := htB.le.trans hlo
    have hdvd : 2 ∣ m.choose t ^ 2 * (m + t).choose t :=
      BinaryVertices.coefficient_even ht htm
    have hnz : m.choose t ^ 2 * (m + t).choose t ≠ 0 :=
      Nat.mul_ne_zero (pow_ne_zero _ (Nat.choose_ne_zero htm))
        (Nat.choose_ne_zero (Nat.le_add_left t m))
    have hf : 1 ≤ (m.choose t ^ 2 * (m + t).choose t).factorization 2 :=
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hnz).mp hdvd
    rw [coefficient_val_block (e + 1) h m t htm hm, Nat.mul_add]
    exact Nat.add_lt_add_left (htB.trans_le (by simpa using Nat.mul_le_mul_left (2 ^ e) hf)) _

open Polynomial

/-- The Apéry polynomial in degree n has a nonzero reduction of degree p - n - 1
at every prime p in (n, 2n]. The coefficient hypothesis is supplied by
`coeff_apery_int` from the parent reduction. -/
theorem apery_mod_degree {n p : ℕ} {F : ℤ[X]} (hp : p.Prime) (hnp : n < p)
    (hpn : p ≤ 2 * n)
    (hcoeff : ∀ k, F.coeff k =
      if k ≤ n then ((n.choose k ^ 2 * (n + k).choose k : ℕ) : ℤ) else 0) :
    F.natDegree = n ∧
      (F.map (Int.castRingHom (ZMod p))).natDegree = p - n - 1 ∧
      F.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  let Fp := F.map (Int.castRingHom (ZMod p))
  let m := p - n - 1
  have hm : m ≤ n := by dsimp [m]; omega
  have hnm : n + m < p := by dsimp [m]; omega
  have hdeg : F.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr
        (fun k hk => by rw [hcoeff, if_neg (Nat.not_le.mpr hk)])
    · rw [hcoeff, if_pos le_rfl]
      simp [Nat.choose_ne_zero (by omega : n ≤ n + n)]
  have hmod_le : Fp.natDegree ≤ m := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    change (F.map _).coeff k = 0
    rw [coeff_map, hcoeff]
    split_ifs with hkn
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      have hdiv : p ∣ (n + k).choose k := hp.dvd_choose (hkn.trans_lt hnp)
        (by omega) (by dsimp [m] at hk; omega)
      exact_mod_cast dvd_mul_of_dvd_right hdiv (n.choose k ^ 2)
    · exact map_zero _
  have hmod_coeff : Fp.coeff m ≠ 0 := by
    change (F.map _).coeff m ≠ 0
    rw [coeff_map, hcoeff, if_pos hm]
    intro hz
    have hd : p ∣ n.choose m ^ 2 * (n + m).choose m := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hnchoose := hp.coprime_iff_not_dvd.mp (hp.coprime_choose_of_lt hnp hm)
    have hnmchoose := hp.coprime_iff_not_dvd.mp
      (hp.coprime_choose_of_lt hnm (by omega : m ≤ n + m))
    rw [hp.dvd_mul, pow_two, hp.dvd_mul] at hd
    exact hd.elim (fun h => h.elim hnchoose hnchoose) hnmchoose
  exact ⟨hdeg, natDegree_eq_of_le_of_coeff_ne_zero hmod_le hmod_coeff,
    fun h => hmod_coeff (by change Fp = 0 at h; rw [h, coeff_zero])⟩

open Polynomial

theorem exists_int_poly_dvd_of_rat_poly_dvd
    (F : ℤ[X]) (hF : F.coeff 0 = 1) (g : ℚ[X])
    (hd : g ∣ F.map (Int.castRingHom ℚ)) :
    ∃ h : ℤ[X], h ∣ F ∧ h.natDegree = g.natDegree ∧ h.coeff 0 = 1 ∧
      ∀ j : ℤ, h.eval j ∣ F.eval j := by
  let p := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g
  obtain ⟨c, hc, hp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  change p.map (algebraMap ℤ ℚ) = c • g at hp
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hp
  have hc' : algebraMap ℤ ℚ c ≠ 0 :=
    fun he => (mem_nonZeroDivisors_iff_ne_zero.mp hc) ((IsFractionRing.injective ℤ ℚ) (by simpa using he))
  have hdeg : p.primPart.natDegree = g.natDegree := by
    rw [natDegree_primPart, ← natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ), hp,
      natDegree_C_mul hc']
  have hpdiv : p.primPart ∣ F := by
    apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (isPrimitive_primPart p)).mpr
    apply (Polynomial.map_dvd _ (primPart_dvd p)).trans
    change p.map (algebraMap ℤ ℚ) ∣ F.map (Int.castRingHom ℚ)
    rw [hp]
    simpa only [one_mul] using
      mul_dvd_mul ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc')).dvd : C (algebraMap ℤ ℚ c) ∣ (1 : ℚ[X])) hd
  obtain ⟨q, hq⟩ := hpdiv
  have he : p.primPart.coeff 0 * q.coeff 0 = 1 := by
    simpa [← constantCoeff_apply, hq] using hF
  have hm : p.primPart.coeff 0 = 1 ∨ p.primPart.coeff 0 = -1 :=
    Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨q.coeff 0, he.symm⟩)
  have hex (h : ℤ[X]) (hdiv : h ∣ F) (hdg : h.natDegree = g.natDegree) (h0 : h.coeff 0 = 1) :
      ∃ h : ℤ[X], h ∣ F ∧ h.natDegree = g.natDegree ∧ h.coeff 0 = 1 ∧
        ∀ j : ℤ, h.eval j ∣ F.eval j := by
    refine ⟨h, hdiv, hdg, h0, fun j => ?_⟩
    obtain ⟨r, hr⟩ := hdiv
    exact ⟨r.eval j, by rw [hr, eval_mul]⟩
  rcases hm with hm | hm
  · exact hex p.primPart ⟨q, hq⟩ hdeg hm
  · exact hex (-p.primPart) ⟨-q, by simpa using hq⟩ (by simpa using hdeg) (by simp [hm])

open Polynomial

/-- If reduction modulo a prime drops the degree below that of the second factor, and the
leading coefficient is not divisible by the square of the prime, the first factor retains its
degree. -/
theorem natDegree_map_factor_eq_of_drop {p m : ℕ} [Fact p.Prime] {f a b : ℤ[X]}
    (hf : f = a * b)
    (hne : f.map (Int.castRingHom (ZMod p)) ≠ 0)
    (hle : (f.map (Int.castRingHom (ZMod p))).natDegree ≤ m)
    (hlarge : m < b.natDegree)
    (hsq : ¬ (p : ℤ) ^ 2 ∣ f.leadingCoeff) :
    (a.map (Int.castRingHom (ZMod p))).natDegree = a.natDegree := by
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hfac : f.map φ = a.map φ * b.map φ := by rw [hf, Polynomial.map_mul]
  have ha : a.map φ ≠ 0 := by
    intro haz
    apply hne
    rw [hfac, haz, zero_mul]
  have hb : b.map φ ≠ 0 := by
    intro hbz
    apply hne
    rw [hfac, hbz, mul_zero]
  have hb_le : (b.map φ).natDegree ≤ m := by
    calc
      (b.map φ).natDegree ≤ (a.map φ).natDegree + (b.map φ).natDegree := Nat.le_add_left _ _
      _ = (f.map φ).natDegree := by rw [hfac, natDegree_mul ha hb]
      _ ≤ m := hle
  have hb_lc : (p : ℤ) ∣ b.leadingCoeff := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    by_contra h
    have hdeg : (b.map φ).natDegree = b.natDegree := natDegree_map_eq_iff.mpr (Or.inl h)
    omega
  have ha_lc : φ a.leadingCoeff ≠ 0 := by
    intro haz
    have had := (ZMod.intCast_zmod_eq_zero_iff_dvd a.leadingCoeff p).mp haz
    apply hsq
    rw [hf, leadingCoeff_mul, pow_two]
    exact mul_dvd_mul had hb_lc
  exact natDegree_map_eq_iff.mpr (Or.inl ha_lc)

open Polynomial

theorem finite_int_poly_eval_dvd (F : ℤ[X]) (d : ℕ)
    (hF : ∀ i : Fin (d + 1), F.eval (i.val : ℤ) ≠ 0) :
    {h : ℤ[X] | h.natDegree ≤ d ∧
      ∀ i : Fin (d + 1), h.eval (i.val : ℤ) ∣ F.eval (i.val : ℤ)}.Finite := by
  classical
  let S : Set ℤ[X] := {h | h.natDegree ≤ d ∧
    ∀ i : Fin (d + 1), h.eval (i.val : ℤ) ∣ F.eval (i.val : ℤ)}
  let B (i : Fin (d + 1)) : ℤ := (F.eval (i.val : ℤ)).natAbs
  let (i : Fin (d + 1)) : Fintype (Set.Icc (-B i) (B i)) :=
    (Set.finite_Icc _ _).fintype
  let points (h : S) (i : Fin (d + 1)) : Set.Icc (-B i) (B i) := by
    refine ⟨h.val.eval (i.val : ℤ), ?_⟩
    have hb := Int.natAbs_le_of_dvd_ne_zero (h.property.2 i) (hF i)
    change -B i ≤ h.val.eval (i.val : ℤ) ∧ h.val.eval (i.val : ℤ) ≤ B i
    dsimp [B]
    omega
  have hinj : Function.Injective points := by
    intro h k he
    apply Subtype.ext
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq h.val k.val
      (f := fun i : Fin (d + 1) => (i.val : ℤ))
    · intro i j hij
      apply Fin.ext
      exact Int.ofNat.inj hij
    · intro i
      exact congrArg Subtype.val (congrFun he i)
    · simpa using Nat.lt_succ_of_le (max_le h.property.1 k.property.1)
  let : Finite S := Finite.of_injective points hinj
  exact Set.toFinite S

open Polynomial

theorem rat_poly_map_dvd_of_infinite_int_eval_dvd
    (P Q : ℤ[X]) (hQ : Q ≠ 0)
    (h : {a : ℤ | Q.eval a ∣ P.eval a}.Infinite) :
    Q.map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ) := by
  let f := algebraMap ℤ ℚ
  have hf : Function.Injective f := IsFractionRing.injective ℤ ℚ
  change Q.map f ∣ P.map f
  have hQ' : Q.map f ≠ 0 := fun e => hQ (Polynomial.map_injective f hf (e.trans (Polynomial.map_zero f).symm))
  let q := P.map f / Q.map f
  let r := P.map f % Q.map f
  have hqr : r + Q.map f * q = P.map f := EuclideanDomain.mod_add_div _ _
  let qZ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) q
  obtain ⟨c, hc, hqZ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) q
  change qZ.map f = c • q at hqZ
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at hqZ
  have hc' : f c ≠ 0 := fun he => (mem_nonZeroDivisors_iff_ne_zero.mp hc) (hf (he.trans (map_zero f).symm))
  let R := C c * P - Q * qZ
  have hRmap : R.map f = C (f c) * r := by
    unfold R
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, map_C, hqZ, ← hqr]
    ring
  have hRdeg : R.degree < Q.degree := by
    rw [← degree_map_eq_of_injective hf R, hRmap, ← degree_map_eq_of_injective hf Q,
      degree_C_mul hc']
    exact degree_mod_lt _ hQ'
  have hR0 : R = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (h.sdiff (finite_abs_eval_le_of_degree_lt hRdeg)).mono ?_
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_le] at hx
    have hdiv : Q.eval x ∣ R.eval x := by
      simp only [R, eval_sub, eval_mul, eval_C]
      exact dvd_sub (dvd_mul_of_dvd_right hx.1 _) (dvd_mul_right _ _)
    rw [← abs_dvd] at hdiv
    exact Int.eq_zero_of_abs_lt_dvd hdiv hx.2
  have hr0 : r = 0 := by
    have hz : C (f c) * r = 0 := by rw [← hRmap, hR0, Polynomial.map_zero]
    exact (mul_eq_zero.mp hz).resolve_left (C_ne_zero.mpr hc')
  exact ⟨q, by simpa [hr0] using hqr.symm⟩

open Polynomial

theorem exists_int_eval_point_excluding_candidates
    (F : ℤ[X]) (d : ℕ) (hF : ∀ i : Fin (d + 1), F.eval (i.val : ℤ) ≠ 0)
    (hnodiv : ∀ h : ℤ[X], h.natDegree = d → h.coeff 0 = 1 →
      ¬ h.map (Int.castRingHom ℚ) ∣ F.map (Int.castRingHom ℚ)) :
    ∃ j : ℤ, ∀ h : ℤ[X], h.natDegree = d → h.coeff 0 = 1 →
      (∀ i : Fin (d + 1), h.eval (i.val : ℤ) ∣ F.eval (i.val : ℤ)) →
      ¬ h.eval j ∣ F.eval j := by
  classical
  let S : Set ℤ[X] := {h | h.natDegree = d ∧ h.coeff 0 = 1 ∧
    ∀ i : Fin (d + 1), h.eval (i.val : ℤ) ∣ F.eval (i.val : ℤ)}
  have hS : S.Finite := (finite_int_poly_eval_dvd F d hF).subset
    (fun _ hh => ⟨hh.1.le, hh.2.2⟩)
  let A (h : ℤ[X]) : Set ℤ := {j | h.eval j ∣ F.eval j}
  have hA (h : ℤ[X]) (hh : h ∈ S) : (A h).Finite := by
    by_contra hi
    have hh0 : h ≠ 0 := by
      intro hz
      simpa [hz] using hh.2.1
    exact hnodiv h hh.1 hh.2.1 (rat_poly_map_dvd_of_infinite_int_eval_dvd F h hh0 hi)
  have hU : (⋃ h ∈ S, A h).Finite := hS.biUnion hA
  obtain ⟨j, hj⟩ := hU.exists_notMem
  refine ⟨j, fun h hd hc he hv => hj ?_⟩
  exact Set.mem_iUnion.mpr ⟨h, Set.mem_iUnion.mpr ⟨show h ∈ S from ⟨hd, hc, he⟩, hv⟩⟩

open Polynomial in
/-- The submask and reduction-modulo-17 conditions exclude degrees 1 through 3
for the thirteenth Apéry polynomial. -/
theorem small_sieve_thirteen (d : ℕ) (hd : 0 < d) (hle : d ≤ 3)
    (hmask : d &&& 13 = d) :
    let n : ℕ := 13
    let F : ℤ[X] := ∑ i ∈ Finset.range (n+1),
      C ((n.choose i ^ 2 * (n+i).choose i : ℕ) : ℤ) * X^i
    ¬ ∃ u : (ZMod 17)[X], u ∣ F.map (Int.castRingHom (ZMod 17)) ∧ u.natDegree = d := by
  dsimp only
  let cubic : (ZMod 17)[X] := 1 + C 3 * X + C 11 * X ^ 2 + C 8 * X ^ 3
  have hc (k : ℕ) (hk : k < 14) :
      (↑(Nat.choose 13 k ^ 2 * Nat.choose (13 + k) k) : ZMod 17) =
        (if k = 0 then 1 else if k = 1 then 3 else if k = 2 then 11 else if k = 3 then 8 else 0) := by
    interval_cases k <;> decide
  have hr :
      (∑ i ∈ Finset.range (13 + 1),
        C ((Nat.choose 13 i ^ 2 * Nat.choose (13 + i) i : ℕ) : ℤ) * X ^ i).map
          (Int.castRingHom (ZMod 17)) = cubic := by
    have hpoly :
        (∑ i ∈ Finset.range (13 + 1),
          C ((Nat.choose 13 i ^ 2 * Nat.choose (13 + i) i : ℕ) : ℤ) * X ^ i) =
        ∑ i ∈ Finset.range (13 + 1),
          monomial i ((Nat.choose 13 i ^ 2 * Nat.choose (13 + i) i : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun _ _ => C_mul_X_pow_eq_monomial
    rw [hpoly]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      Polynomial.map_add, Polynomial.map_zero, Polynomial.map_monomial, map_natCast]
    simp (disch := decide) only [hc, if_pos, if_neg, cubic, ← C_mul_X_pow_eq_monomial,
      C_0, C_1, zero_mul, add_zero, one_mul, pow_zero, pow_one, zero_add]
  have hroot : ∀ x : ZMod 17, 1 + 3 * x + 11 * x ^ 2 + 8 * x ^ 3 ≠ 0 := by decide
  have hd1 : d = 1 := by
    interval_cases d
    · rfl
    · exact ((by decide : ¬ ((2 : ℕ) &&& 13 = 2)) hmask).elim
    · exact ((by decide : ¬ ((3 : ℕ) &&& 13 = 3)) hmask).elim
  subst d
  rintro ⟨u, huv, hdeg⟩
  rw [hr] at huv
  have hne : u ≠ 0 := by rintro rfl; simp at hdeg
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hu : u.degree = 1 := by rw [degree_eq_natDegree hne, hdeg]; rfl
  obtain ⟨a, ha⟩ := exists_root_of_degree_eq_one hu
  have hca : cubic.IsRoot a := dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ha).trans huv)
  exact hroot a (by
    simpa only [cubic, IsRoot.def, eval_add, eval_one, eval_mul, eval_C, eval_X, eval_pow] using hca)

open Polynomial

theorem aperyThree_linear_eval_two (h : ℤ[X])
    (hd : h.natDegree = 1) (h0 : h.coeff 0 = 1)
    (h1 : h.eval 1 ∣ (147 : ℤ)) : ¬ h.eval 2 ∣ (593 : ℤ) := by
  let a := h.coeff 1
  have hp : h = C a * X + 1 := by
    simpa [h0, a] using eq_X_add_C_of_natDegree_le_one hd.le
  have ha : a ≠ 0 := by
    intro hz
    have he : h = 1 := by simpa [hz] using hp
    simp [he] at hd
  simp only [hp, eval_add, eval_mul, eval_C, eval_X, eval_one, mul_one] at h1
  intro h2
  simp only [hp, eval_add, eval_mul, eval_C, eval_X, eval_one] at h2
  have habs : (a * 2 + 1).natAbs ∣ 593 := by
    exact Int.natAbs_dvd_natAbs.mpr h2
  have hprime : Nat.Prime 593 := by norm_num
  have hv : a = -1 ∨ a = 296 ∨ a = -297 := by
    rcases (Nat.dvd_prime hprime).mp habs with hv | hv <;> omega
  rcases hv with hv | hv | hv <;> norm_num [hv] at h1

theorem aperyThree_linear_single_point (h : ℤ[X])
    (hd : h.natDegree = 1) (h0 : h.coeff 0 = 1)
    (h1 : h.eval 1 ∣ (1 + C 36 * X + C 90 * X ^ 2 + C 20 * X ^ 3 : ℤ[X]).eval 1) :
    ¬ h.eval 2 ∣ (1 + C 36 * X + C 90 * X ^ 2 + C 20 * X ^ 3 : ℤ[X]).eval 2 := by
  norm_num at h1 ⊢
  exact aperyThree_linear_eval_two h hd h0 h1

theorem main : H1 → H2 → OMA.R_OeisA5258_conjecture_R2.H2 := by
  intro hbinary htest n hn
  let a (k : ℕ) := n.choose k ^ 2 * (n+k).choose k
  let F : ℤ[X] := ∑ i ∈ Finset.range (n+1), C (a i : ℤ) * X^i
  have hc := OMA.R_OeisA5258_conjecture_R2.coeff_apery_int n
  have hzero : F.coeff 0 = 1 := by rw [show F.coeff 0 = _ from hc 0]; simp
  have hmap : F.map (Int.castRingHom ℚ) = aperyPoly n := by
    simp [F, a, aperyPoly, Polynomial.map_sum]
  have hF : F ≠ 0 := by intro hz; simp [hz] at hzero
  obtain ⟨p, hp, hnp, hpn, hsieve⟩ := htest n hn
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hdeg,hmod,hmod0⟩ := apery_mod_degree (F := F) hp hnp hpn hc
  have hsq : ¬ (p : ℤ)^2 ∣ F.leadingCoeff := by
    rw [leadingCoeff, hdeg, show F.coeff n = _ from hc n]
    simpa using (show ¬ (p : ℤ)^2 ∣ ((n+n).choose n : ℤ) by
      exact_mod_cast (OMA.R_OeisA5258_conjecture_R2.central_choose_divisibility hp hnp hpn).2)
  refine ⟨p, hp, hnp, hpn, ?_⟩
  intro g hg hpos
  by_contra! hsmall
  have hmask : (g.natDegree &&& n) = g.natDegree := by
    apply hbinary n a _ _ g hg
    · intro k hk
      exact Nat.mul_pos (pow_pos (Nat.choose_pos hk) _) (Nat.choose_pos (by omega))
    · rintro e h m rfl hlo hhi
      exact binary_edge e h m hlo hhi
  obtain ⟨h,hdvd,hd,hc0,heval⟩ := exists_int_poly_dvd_of_rat_poly_dvd F hzero g (hmap ▸ hg)
  have hlocal : p-n-1 < n-g.natDegree →
      ∃ u : (ZMod p)[X], u ∣ F.map (Int.castRingHom (ZMod p)) ∧ u.natDegree = g.natDegree := by
    intro hcut
    obtain ⟨b, hb⟩ := hdvd
    have hh : h ≠ 0 := by intro hz; simp [hz] at hc0
    have hb0 : b ≠ 0 := fun hz => hF (by rw [hb,hz,mul_zero])
    have hbdeg := hdeg
    rw [hb, natDegree_mul hh hb0, hd] at hbdeg
    refine ⟨h.map _, Polynomial.map_dvd _ ⟨b,hb⟩, ?_⟩
    exact (natDegree_map_factor_eq_of_drop hb hmod0 hmod.le (by omega) hsq).trans hd
  obtain ⟨j, hj⟩ := hsieve g.natDegree hpos hsmall hmask hlocal
  exact hj h hd hc0 (fun i => heval _) (heval j)

end OMA.R_OeisA5258_conjecture_R2_H2_R1
