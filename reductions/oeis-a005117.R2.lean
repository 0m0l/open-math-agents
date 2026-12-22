import OMAStatements.S_oeis_a005117

/-!
# Prime values of the squarefree digit polynomials

For a polynomial of length at least three, every complex root has modulus
strictly between one half and one. The upper estimate uses increasing digits.
For the lower estimate, Bertrand's postulate bounds each successive digit by
twice its predecessor, with strict inequality after the first pair.

A factor of degree k therefore has leading magnitude strictly between 1 and
2^k. A coefficient bound from the Mahler measure leaves a finite search for
possible factors at each length. A single prime evaluation gives irreducibility.

The bounded witnesses through length six and the length-two infinitude argument
follow Haruzame0's R1. The bases at lengths seven through twelve follow
hafidh561's note. The prime-evaluation criterion also appears in drdedge's
earlier work on this problem. Binary modular powering for the Lucas certificates
is adapted from Arxiv.2607.05739.tan_arctan_sum_not_integer.R1.
-/

-- uses note #565298
-- uses note #521069

namespace OMA.R_oeis_a005117_R2

open OMA.S_oeis_a005117
open Polynomial hiding coeff

private theorem infinitelyManyDigits :
    (Set.ofPred (fun m : ℕ => 0 < m ∧ Squarefree m)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (k+1)
  exact ⟨p, ⟨hprime.pos, hprime.squarefree⟩, by omega⟩

private theorem increasingDigits : StrictMono coeff :=
  Nat.nth_strictMono infinitelyManyDigits

private theorem digitPos (i : ℕ) : 0 < coeff i :=
  (Nat.nth_mem_of_infinite infinitelyManyDigits i).1

private theorem digitAt (m i : ℕ) (hm : 0 < m ∧ Squarefree m)
    (hi : Nat.count (fun k : ℕ => 0 < k ∧ Squarefree k) m = i) :
    coeff i = m := by
  subst i
  exact Nat.nth_count hm

private theorem firstDigit : coeff 0 = 1 :=
  digitAt 1 0 ⟨by decide, squarefree_one⟩ (by decide)

private theorem secondDigit : coeff 1 = 2 :=
  digitAt 2 1 ⟨by decide, Nat.prime_two.squarefree⟩ (by
    simp [Nat.count_succ, Nat.count_zero])

private theorem digitGrowth (i : ℕ) (hi : 1 ≤ i) :
    coeff (i+1) < 2 * coeff i := by
  have hc := increasingDigits.monotone hi
  rw [secondDigit] at hc
  obtain ⟨p, hp, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul _ (digitPos i).ne'
  have hstrict : p < 2 * coeff i := by
    apply lt_of_le_of_ne hle
    intro he
    exact (Nat.not_prime_mul (by decide) (by omega)) (he ▸ hp)
  apply lt_of_le_of_lt _ hstrict
  by_contra! h
  exact hlt.not_ge (Nat.le_nth_of_lt_nth_succ
    (p := fun m : ℕ => 0 < m ∧ Squarefree m) h ⟨hp.pos, hp.squarefree⟩)

private theorem digitPoly_coeff (m j : ℕ) :
    (∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ)).coeff j =
      if j ≤ m then (coeff j : ℤ) else 0 := by
  simp [finsetSum_coeff, coeff_monomial]

private theorem digitPoly_degree (m : ℕ) :
    (∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ)).natDegree = m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [digitPoly_coeff, if_neg hj.not_ge]
  · rw [digitPoly_coeff, if_pos le_rfl]
    exact_mod_cast (digitPos m).ne'

private theorem digitPoly_eval (K : Type*) [Field K] [CharZero K] (m : ℕ) (x : K) :
    ((∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ)).map
        (Int.castRingHom K)).eval x =
      ∑ i ∈ Finset.range (m+1), (coeff i : K) * x^i := by
  simp [Polynomial.map_sum, eval_finsetSum, eval_monomial]


lemma digitPoly_tel {K : Type*} [CommRing K] (a : ℕ → K) (A z : K) (m : ℕ) :
    ((A + 1) * z - A) * (∑ i ∈ Finset.range (m+1), a i * z^i) =
    (A+1) * a m * z^(m+1) -
      (A * a 0 + ∑ i ∈ Finset.range m, (A * a (i+1) - (A+1)*a i) * z^(i+1)) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [Finset.sum_range_succ (n := m+1), mul_add, ih, Finset.sum_range_succ (n := m),
      pow_succ z (m+1)]
    ring

lemma digitPoly_root_lt_one (a : ℕ → ℕ) (hinc : StrictMono a) (ha : 0 < a 0)
    (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : (∑ i ∈ Finset.range n, (a i : ℂ) * z ^ i) = 0) :
    ‖z‖ < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  by_contra! hr
  let A : ℝ := a m
  let c : ℕ → ℝ := fun i => a i
  let d : ℕ → ℝ := fun i => A * c (i+1) - (A+1)*c i
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : ∀ i, 0 ≤ c i := by intro i; dsimp [c]; positivity
  have hd (i : ℕ) (hi : i ∈ Finset.range m) : 0 ≤ d i := by
    have hstep : c i + 1 ≤ c (i+1) := by
      dsimp [c]
      exact_mod_cast (hinc (Nat.lt_succ_self i))
    have htop : c i ≤ A := by
      dsimp [c, A]
      exact_mod_cast hinc.monotone (Finset.mem_range.mp hi).le
    dsimp [d]
    nlinarith [mul_nonneg hA (sub_nonneg.mpr hstep)]
  have tel := digitPoly_tel (fun i => ((c i : ℝ) : ℂ)) (A : ℂ) z m
  have hz' : (∑ i ∈ Finset.range (m+1), ((c i : ℝ) : ℂ) * z ^ i) = 0 := by
    simpa [c] using hz
  rw [hz', mul_zero] at tel
  have e : ((A + 1) * c m : ℝ) * z^(m+1) =
      (A * c 0 : ℝ) + ∑ i ∈ Finset.range m, (d i : ℂ) * z^(i+1) := by
    push_cast
    simpa [d, mul_assoc] using (sub_eq_zero.mp tel.symm)
  have hs : 0 < ∑ i ∈ Finset.range (m+1), c i := by
    have hle := Finset.single_le_sum (f := c) (fun i _ => hc i)
      (Finset.mem_range.mpr (Nat.zero_lt_succ m))
    exact lt_of_lt_of_le (by dsimp [c]; exact_mod_cast ha : 0 < c 0) hle
  have sumlt : A * c 0 + ∑ i ∈ Finset.range m, d i < (A+1)* c m := by
    have t := digitPoly_tel c A (1 : ℝ) m
    simp only [one_pow, mul_one, add_sub_cancel_left] at t
    dsimp [d]
    linarith
  have hpow : 1 ≤ ‖z‖^(m+1) := one_le_pow₀ hr
  have hsum : (∑ i ∈ Finset.range m, ‖(d i : ℂ) * z^(i+1)‖) ≤
      (∑ i ∈ Finset.range m, d i) * ‖z‖^(m+1) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd i hi)]
    apply mul_le_mul_of_nonneg_left _ (hd i hi)
    exact pow_le_pow_right₀ hr (by have := Finset.mem_range.mp hi; omega)
  have H : ((A+1)*c m) * ‖z‖^(m+1) ≤
      (A*c 0 + ∑ i ∈ Finset.range m, d i) * ‖z‖^(m+1) := calc
    _ = ‖((A + 1) * c m : ℝ) * z^(m+1)‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      exact mul_nonneg (by linarith) (hc m)
    _ = _ := congrArg norm e
    _ ≤ ‖((A*c 0 : ℝ) : ℂ)‖ + ‖∑ i ∈ Finset.range m, (d i : ℂ) * z^(i+1)‖ := norm_add_le _ _
    _ ≤ (A*c 0) + ∑ i ∈ Finset.range m, ‖(d i : ℂ) * z^(i+1)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA (hc 0))]
      exact add_le_add_right (norm_sum_le _ _) _
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (le_mul_of_one_le_right (mul_nonneg hA (hc 0)) hpow) hsum
  exact (not_lt_of_ge H) (mul_lt_mul_of_pos_right sumlt (by linarith))

lemma digitPoly_diff_tel {K : Type*} [CommRing K] (b : ℕ → K) (w : K) (n : ℕ) :
    (1-w) * (∑ i ∈ Finset.range n, b i * w^i) =
    b 0 - b n * w^n - ∑ i ∈ Finset.range n, (b i - b (i+1)) * w^(i+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, pow_succ]
    ring

lemma digitPoly_root_gt_half (a : ℕ → ℕ) (ha0 : a 0 = 1) (ha1 : a 1 = 2)
    (hpos : ∀ i, 0 < a i) (hdbl : ∀ i, 1 ≤ i → a (i+1) < 2 * a i)
    (n : ℕ) (hn : 3 ≤ n) (z : ℂ) (hz : (∑ i ∈ Finset.range n, (a i : ℂ) * z ^ i) = 0) :
    (1:ℝ)/2 < ‖z‖ := by
  by_contra! hs
  let w : ℂ := 2*z
  let b : ℕ → ℝ := fun i => if i<n then a i / (2:ℝ)^i else 0
  have bw (i : ℕ) (hi : i ∈ Finset.range n) :
      (b i : ℂ) * w^i = (a i : ℂ) * z^i := by
    simp [b, Finset.mem_range.mp hi, w, mul_pow]
    field_simp
  have s : (∑ i ∈ Finset.range n, (b i : ℂ) * w^i) = 0 := by
    simpa only [Finset.sum_congr rfl bw] using hz
  have bn : b n = 0 := by simp [b]
  have b0 : b 0 = 1 := by simp [b, show 0<n by omega, ha0]
  have bpos (i : ℕ) (hi : i<n) : 0 < b i := by
    simp only [b, if_pos hi]
    exact div_pos (by exact_mod_cast hpos i) (by positivity)
  have bd (i : ℕ) (hi : i<n) (hposi : 1 ≤ i) : b (i+1) < b i := by
    by_cases hh : i+1<n
    · simp only [b, if_pos hi, if_pos hh, pow_succ]
      have h : (a (i+1) : ℝ) < 2*a i := by exact_mod_cast hdbl i hposi
      field_simp
      nlinarith [mul_pos (by positivity : (0:ℝ)<2^i) (sub_pos.mpr h)]
    · simpa [b, hh] using bpos i hi
  have bnon (i : ℕ) (hi : i<n) : 0 ≤ b i - b (i+1) := by
    cases i with
    | zero => simp [b, ha0, ha1, show 0<n by omega, show 1<n by omega]
    | succ j => exact sub_nonneg.mpr (bd _ hi (by omega)).le
  have mass : ∑ i ∈ Finset.range n, (b i - b (i+1)) = 1 := by
    have h := digitPoly_diff_tel b 1 n
    simp only [sub_self, zero_mul, one_pow, mul_one, bn, sub_zero, b0] at h
    linarith
  have moments : ∑ i ∈ Finset.range n, (b i - b (i+1))*(w^(i+1)).re = 1 := by
    have h := digitPoly_diff_tel (fun i => (b i : ℂ)) w n
    rw [s, mul_zero, bn, Complex.ofReal_zero, zero_mul, sub_zero, b0, Complex.ofReal_one] at h
    have ht := congrArg Complex.re (sub_eq_zero.mp h.symm)
    simpa [Complex.re_sum, Complex.sub_re, Complex.mul_re] using ht.symm
  have normw : ‖w‖ ≤ 1 := by
    dsimp [w]
    rw [norm_mul]
    norm_num
    linarith
  have rle (i : ℕ) : (w^i).re ≤ 1 := calc
    _ ≤ ‖w^i‖ := Complex.re_le_norm _
    _ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) normw
  have deficit : ∑ i ∈ Finset.range n, (b i - b (i+1)) * (1 - (w^(i+1)).re) = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, mass, moments, sub_self]
  have power_eq (i : ℕ) (hi : i<n) (hp : 1 ≤ i) : w^(i+1) = 1 := by
    have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj =>
      mul_nonneg (bnon j (Finset.mem_range.mp hj)) (sub_nonneg.mpr (rle (j+1))))).mp
      deficit i (Finset.mem_range.mpr hi)
    have hr : (w^(i+1)).re = 1 := by
      rcases mul_eq_zero.mp hz' with h | h
      · linarith [bd i hi hp]
      · linarith
    have hnorm : ‖w^(i+1)‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) normw
    have sq := Complex.sq_norm (w^(i+1))
    rw [Complex.normSq_apply, hr] at sq
    apply Complex.ext
    · simpa using hr
    · simp only [Complex.one_im]
      nlinarith [sq_nonneg (w^(i+1)).im, sq_nonneg (‖w^(i+1)‖), norm_nonneg (w^(i+1))]
  have h2 := power_eq 1 (by omega) (by omega)
  have h3 := power_eq 2 (by omega) (by omega)
  have hw : w=1 := by simpa only [pow_succ w 2, h2, one_mul] using h3
  rw [hw] at s
  have sb : ∑ i ∈ Finset.range n, b i = 0 := by
    exact_mod_cast (by simpa using s : (∑ i ∈ Finset.range n, (b i : ℂ)) = 0)
  have hsum := Finset.single_le_sum (f := b)
    (fun i (hi : i ∈ Finset.range n) => (bpos i (Finset.mem_range.mp hi)).le)
    (Finset.mem_range.mpr (show 0<n by omega))
  linarith

lemma rootProduct_norm_in_annulus (s : Multiset ℂ) (hne : s ≠ 0)
    (h : ∀ z ∈ s, 1 / 2 < ‖z‖ ∧ ‖z‖ < 1) :
    1 < (2 : ℝ) ^ s.card * ‖s.prod‖ ∧ ‖s.prod‖ < 1 := by
  induction s using Multiset.induction_on with
  | empty => exact (hne rfl).elim
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hla : 1 < 2 * ‖a‖ := by linarith [ha.1]
    by_cases hs : s = 0
    · simpa [hs] using And.intro hla ha.2
    · obtain ⟨hl, hu⟩ := ih hs (fun z hz => h z (Multiset.mem_cons_of_mem hz))
      rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
      constructor
      · calc 1 < (2 * ‖a‖) * (2 ^ s.card * ‖s.prod‖) := one_lt_mul_of_lt_of_le hla hl.le
             _ = _ := by ring
      · exact (mul_le_mul_of_nonneg_left hu.le (norm_nonneg a)).trans_lt (by simpa using ha.2)

theorem divisor_leadingCoeff_in_annulus {p g : ℤ[X]} (hp : p ≠ 0) (h0 : p.coeff 0 = 1)
    (hr : ∀ z ∈ (p.map (Int.castRingHom ℂ)).roots, 1 / 2 < ‖z‖ ∧ ‖z‖ < 1)
    (hd : g ∣ p) (hdeg : 0 < g.natDegree) :
    1 < g.leadingCoeff.natAbs ∧ g.leadingCoeff.natAbs < 2 ^ g.natDegree := by
  have hg0 : IsUnit (g.coeff 0) := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, mul_coeff_zero] at h0
    exact (IsUnit.mul_iff.mp (h0 ▸ isUnit_one)).1
  let G := g.map (Int.castRingHom ℂ)
  have hcard : G.roots.card = g.natDegree :=
    IsAlgClosed.card_roots_eq_natDegree.trans (natDegree_map_eq_of_injective Int.cast_injective _)
  have hne : G.roots ≠ 0 := by
    intro he
    simp [he] at hcard
    omega
  have hrG : ∀ z ∈ G.roots, 1 / 2 < ‖z‖ ∧ ‖z‖ < 1 := by
    intro z hz
    apply hr
    apply (mem_roots ((Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hp)).2
    exact (isRoot_of_mem_roots hz).dvd (Polynomial.map_dvd _ hd)
  obtain ⟨hlarge, hsmall⟩ := rootProduct_norm_in_annulus _ hne hrG
  rw [hcard] at hlarge
  have hcG : ‖G.coeff 0‖ = 1 := by
    simp only [G, coeff_map, Int.coe_castRingHom]
    rcases Int.isUnit_iff.mp hg0 with hc | hc <;> simp [hc]
  have hlG : ‖G.leadingCoeff‖ = (g.leadingCoeff.natAbs : ℝ) := by
    rw [show G.leadingCoeff = (g.leadingCoeff : ℂ) from
      leadingCoeff_map_of_injective (Int.cast_injective (α := ℂ)) _, Complex.norm_intCast]
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    simp
  rw [(IsAlgClosed.splits G).coeff_zero_eq_leadingCoeff_mul_prod_roots] at hcG
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, hlG, one_mul] at hcG
  constructor
  · suffices (1 : ℝ) < g.leadingCoeff.natAbs by exact_mod_cast this
    by_contra! hh
    have hh' := mul_le_mul_of_nonneg_right hh (norm_nonneg G.roots.prod)
    rw [hcG, one_mul] at hh'
    exact hsmall.not_ge hh'
  · suffices (g.leadingCoeff.natAbs : ℝ) < 2 ^ g.natDegree by exact_mod_cast this
    by_contra! hh
    exact hlarge.not_ge ((mul_le_mul_of_nonneg_right hh (norm_nonneg G.roots.prod)).trans hcG.le)

lemma factor_coeff_bound_of_small_roots {p g : ℤ[X]} (hp : p ≠ 0) (hd : g ∣ p)
    (hr : ∀ z ∈ (p.map (Int.castRingHom ℂ)).roots, ‖z‖ < 1) (j : ℕ) :
    (g.coeff j).natAbs ≤ g.natDegree.choose j * g.leadingCoeff.natAbs := by
  let G := g.map (Int.castRingHom ℂ)
  have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hv : (G.roots.map (fun z ↦ max 1 ‖z‖)).prod = 1 := by
    apply Multiset.prod_eq_one
    intro v hv
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hv
    apply max_eq_left
    apply le_of_lt
    apply hr
    apply (mem_roots ((Polynomial.map_ne_zero_iff hi).mpr hp)).2
    exact (isRoot_of_mem_roots hz).dvd (Polynomial.map_dvd _ hd)
  have h := G.norm_coeff_le_choose_mul_mahlerMeasure j
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hv, mul_one] at h
  simp only [G, coeff_map, leadingCoeff_map_of_injective hi, natDegree_map_eq_of_injective hi,
    Int.coe_castRingHom, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs] at h
  exact_mod_cast h

lemma isUnit_of_constant_factor {p f : ℤ[X]} (h0 : p.coeff 0 = 1)
    (hf : f ∣ p) (hdeg : f.natDegree = 0) : IsUnit f := by
  obtain ⟨g, hg⟩ := hf
  rw [hg, mul_coeff_zero] at h0
  have hunit : IsUnit (f.coeff 0 * g.coeff 0) := h0 ▸ isUnit_one
  rw [eq_C_of_natDegree_eq_zero hdeg]
  exact isUnit_C.mpr (IsUnit.mul_iff.mp hunit).1



lemma one_lt_norm_of_root_differences (s : Multiset ℂ) (hs : s ≠ 0) {b : ℕ} (hb : 2 ≤ b)
    (hr : ∀ z ∈ s, ‖z‖ < 1) : 1 < ‖(s.map ((b : ℂ) - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons a s ih =>
    have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have ha := hr a (Multiset.mem_cons_self a s)
    have hab : 1 < ‖(b : ℂ) - a‖ := by
      have hh := norm_sub_norm_le (b : ℂ) a
      rw [Complex.norm_natCast] at hh
      linarith
    by_cases he : s = 0
    · simpa [he] using hab
    · have ht := ih he (fun z hz => hr z (Multiset.mem_cons_of_mem hz))
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact one_lt_mul_of_lt_of_le hab ht.le

lemma unit_factor_of_unit_evaluation {p g : ℤ[X]} (hp : p ≠ 0) (h0 : p.coeff 0 = 1)
    (hr : ∀ z ∈ (p.map (Int.castRingHom ℂ)).roots, ‖z‖ < 1)
    {b : ℕ} (hb : 2 ≤ b) (hd : g ∣ p) (hev : IsUnit (g.eval (b : ℤ))) : IsUnit g := by
  by_cases hdeg : g.natDegree = 0
  · obtain ⟨k, hk⟩ := hd
    rw [hk, mul_coeff_zero] at h0
    have hunit : IsUnit (g.coeff 0 * k.coeff 0) := h0 ▸ isUnit_one
    rw [eq_C_of_natDegree_eq_zero hdeg]
    exact isUnit_C.mpr (IsUnit.mul_iff.mp hunit).1
  have hg : g ≠ 0 := by
    intro hh
    simp [hh] at hdeg
  let G := g.map (Int.castRingHom ℂ)
  have hdegree : G.natDegree = g.natDegree :=
    natDegree_map_eq_of_injective Int.cast_injective _
  have hrs : G.roots ≠ 0 := by
    intro he
    apply hdeg
    rw [← hdegree, ← IsAlgClosed.card_roots_eq_natDegree, he, Multiset.card_zero]
  have hrG : ∀ z ∈ G.roots, ‖z‖ < 1 := by
    intro z hz
    apply hr
    apply (mem_roots ((Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hp)).2
    exact (isRoot_of_mem_roots hz).dvd (Polynomial.map_dvd _ hd)
  have hprod := one_lt_norm_of_root_differences _ hrs hb hrG
  have hlG : 1 ≤ ‖G.leadingCoeff‖ := by
    rw [show G.leadingCoeff = (g.leadingCoeff : ℂ) from
      leadingCoeff_map_of_injective (Int.cast_injective (α := ℂ)) _, Complex.norm_intCast,
      ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast Int.natAbs_pos.mpr (leadingCoeff_ne_zero.mpr hg)
  have hv : G.eval (b : ℂ) = (Int.castRingHom ℂ) (g.eval (b : ℤ)) := by
    simp [G, eval_map]
  have hunit : ‖G.eval (b : ℂ)‖ = 1 := by
    rw [hv]
    rcases Int.isUnit_iff.mp hev with h | h <;> simp [h]
  rw [(IsAlgClosed.splits G).eval_eq_prod_roots, norm_mul] at hunit
  exact ((one_lt_mul_of_le_of_lt hlG hprod).ne' hunit).elim

theorem irreducible_of_prime_evaluation {p : ℤ[X]} (hp : p ≠ 0)
    (hd : 0 < p.natDegree) (h0 : p.coeff 0 = 1)
    (hr : ∀ z ∈ (p.map (Int.castRingHom ℂ)).roots, ‖z‖ < 1)
    {b : ℕ} (hb : 2 ≤ b) (he : (p.eval (b : ℤ)).natAbs.Prime) : Irreducible p := by
  refine ⟨not_isUnit_of_natDegree_pos p hd, ?_⟩
  intro f g hfg
  have heq : p.eval (b : ℤ) = f.eval (b : ℤ) * g.eval (b : ℤ) := by rw [hfg, eval_mul]
  rcases (Int.prime_iff_natAbs_prime.mpr he).irreducible.isUnit_or_isUnit heq with hf | hg
  · exact Or.inl (unit_factor_of_unit_evaluation hp h0 hr hb ⟨g, hfg⟩ hf)
  · exact Or.inr (unit_factor_of_unit_evaluation hp h0 hr hb ⟨f, by rw [hfg, mul_comm]⟩ hg)

/-- All roots of a digit polynomial of degree at least two lie in the open annulus. -/
theorem digitPoly_annulus (m : ℕ) (hm : 2 ≤ m) (z : ℂ)
    (hz : z ∈ ((∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ)).map
      (Int.castRingHom ℂ)).roots) : 1 / 2 < ‖z‖ ∧ ‖z‖ < 1 := by
  have he := isRoot_of_mem_roots hz
  change ((∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ)).map
    (Int.castRingHom ℂ)).eval z = 0 at he
  rw [digitPoly_eval] at he
  exact ⟨digitPoly_root_gt_half coeff firstDigit secondDigit digitPos digitGrowth _ (by omega) z he,
    digitPoly_root_lt_one coeff increasingDigits (digitPos 0) _ (by omega) z he⟩

/-- A reducible digit polynomial has a factor of at most half its degree.
Both root bounds restrict the leading coefficient of that factor. -/
theorem factor_of_reducible_digits (m : ℕ) (hm : 2 ≤ m)
    (hred : ¬ Irreducible (∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ))) :
    4 ≤ m ∧ ¬ (coeff m).Prime ∧ ∃ f : ℤ[X],
      2 ≤ f.natDegree ∧ 2 * f.natDegree ≤ m ∧
      1 < f.leadingCoeff.natAbs ∧ f.leadingCoeff.natAbs < coeff m ∧
      f.leadingCoeff.natAbs ∣ coeff m ∧ f.leadingCoeff.natAbs < 2 ^ f.natDegree ∧
      (∀ j, (f.coeff j).natAbs ≤ f.natDegree.choose j * f.leadingCoeff.natAbs) ∧
      f ∣ ∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ) := by
  let P : ℤ[X] := ∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ)
  have hdegree : P.natDegree = m := digitPoly_degree m
  have hP : P ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hdegree
    omega
  have h0 : P.coeff 0 = 1 := by
    change (∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ)).coeff 0 = 1
    rw [digitPoly_coeff, if_pos (Nat.zero_le m), firstDigit]
    rfl
  have hlead : P.leadingCoeff = (coeff m : ℤ) := by
    rw [leadingCoeff, hdegree, show P.coeff m = _ from digitPoly_coeff m m, if_pos le_rfl]
  have hroot := digitPoly_annulus m hm
  have hnunit : ¬ IsUnit P := not_isUnit_of_natDegree_pos P (by omega)
  change ¬ Irreducible P at hred
  rw [irreducible_iff] at hred
  push Not at hred
  obtain ⟨f, g, hfg, hf, hg⟩ := hred hnunit
  have ordered (f g : ℤ[X]) (he : P = f*g) (hf : ¬ IsUnit f) (hg : ¬ IsUnit g)
      (horder : f.natDegree ≤ g.natDegree) :
      4 ≤ m ∧ ¬ (coeff m).Prime ∧ ∃ d : ℤ[X],
        2 ≤ d.natDegree ∧ 2 * d.natDegree ≤ m ∧
        1 < d.leadingCoeff.natAbs ∧ d.leadingCoeff.natAbs < coeff m ∧
        d.leadingCoeff.natAbs ∣ coeff m ∧ d.leadingCoeff.natAbs < 2 ^ d.natDegree ∧
        (∀ j, (d.coeff j).natAbs ≤ d.natDegree.choose j * d.leadingCoeff.natAbs) ∧ d ∣ P := by
    have hfd : f ∣ P := ⟨g, he⟩
    have hgd : g ∣ P := ⟨f, by rw [he, mul_comm]⟩
    have hfp : 0 < f.natDegree := Nat.pos_of_ne_zero (fun h => hf (isUnit_of_constant_factor h0 hfd h))
    have hgp : 0 < g.natDegree := Nat.pos_of_ne_zero (fun h => hg (isUnit_of_constant_factor h0 hgd h))
    obtain ⟨hfl, hfu⟩ := divisor_leadingCoeff_in_annulus hP h0 hroot hfd hfp
    obtain ⟨hgl, -⟩ := divisor_leadingCoeff_in_annulus hP h0 hroot hgd hgp
    have hf2 : 2 ≤ f.natDegree := by
      by_contra! hh
      have heq : f.natDegree = 1 := by omega
      rw [heq, pow_one] at hfu
      omega
    have hsum : f.natDegree + g.natDegree = m := by
      rw [← hdegree, he, natDegree_mul (left_ne_zero_of_mul (he ▸ hP))
        (right_ne_zero_of_mul (he ▸ hP))]
    have hprod : f.leadingCoeff.natAbs * g.leadingCoeff.natAbs = coeff m := by
      have ht := congrArg Int.natAbs hlead
      rw [he, leadingCoeff_mul, Int.natAbs_mul, Int.natAbs_natCast] at ht
      exact ht
    have hproper : f.leadingCoeff.natAbs < coeff m := by
      rw [← hprod]
      exact lt_mul_of_one_lt_right (by omega) hgl
    have hdvd : f.leadingCoeff.natAbs ∣ coeff m := ⟨_, hprod.symm⟩
    exact ⟨by omega, Nat.not_prime_of_dvd_of_lt hdvd hfl hproper,
      f, hf2, by omega, hfl, hproper, hdvd, hfu,
      factor_coeff_bound_of_small_roots hP hfd (fun z hz => (hroot z hz).2), hfd⟩
  rcases le_total f.natDegree g.natDegree with h | h
  · exact ordered f g hfg hf hg h
  · exact ordered g f (by rw [hfg, mul_comm]) hg hf h

/-- Prime last digits give irreducible polynomials at arbitrarily large degrees. -/
theorem infinitely_many_irreducible_digits :
    {m : ℕ | (coeff m).Prime ∧
      Irreducible (∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ))}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  obtain ⟨p, hgt, hp⟩ := Nat.exists_infinite_primes (coeff (k+2) + 1)
  let m := Nat.count (fun j : ℕ => 0 < j ∧ Squarefree j) p
  have he : coeff m = p := Nat.nth_count ⟨hp.pos, hp.squarefree⟩
  have hm : k + 2 < m := increasingDigits.lt_iff_lt.mp (by omega)
  refine ⟨m, ⟨he ▸ hp, ?_⟩, by omega⟩
  by_contra hred
  exact (factor_of_reducible_digits m (by omega) hred).2.1 (he ▸ hp)


private lemma smallDigit (i : ℕ) (hi : i < 13) :
    coeff i = ([1,2,3,5,6,7,10,11,13,14,15,17,19] : List ℕ)[i]! := by
  interval_cases i <;> apply digitAt <;> decide +kernel

-- Haruzame0's length-two argument in R1.
private lemma infiniteTwo : (primeBases 2).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (2*m+7)
  have hodd := Nat.odd_iff.mp (hprime.odd_of_ne_two (by omega))
  refine ⟨p/2, ?_, by omega⟩
  change coeff 1 < p/2 ∧ (∑ i ∈ Finset.range 2, coeff i * (p/2)^i).Prime
  simp [Finset.sum_range_succ, firstDigit, secondDigit, show 1 + 2 * (p / 2) = p by omega, hprime]
  omega

/-- Binary modular powering, reducing after each square and multiply. -/
private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v*v*a else v*v)%p) 1 : ℕ) : ZMod p) = (a : ZMod p)^n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb,List.foldr_cons,ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val,Nat.cast_mul,ih,two_mul,pow_add]

-- The Lucas certificate uses the prime factors of p-1, counted with multiplicity.
private lemma primeOfFactors (p a : ℕ) (factors : List ℕ) (hf : factors.prod = p-1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t*t*a else t*t)%p) 1
      v (p-1)=1 ∧ factors.all (fun q => decide ((v ((p-1)/q) : ZMod p) ≠ 1))=true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t*t*a else t*t)%p) 1
  change v (p-1)=1 ∧ factors.all (fun q => decide ((v ((p-1)/q) : ZMod p) ≠ 1))=true at hc
  have hpow (n : ℕ) : (v n : ZMod p)=(a : ZMod p)^n := pow_bits p a n
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow,hc.1,Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rwa [hpow] at hv

private lemma valuePrime7 : Nat.Prime 1188400689841 := by
  apply primeOfFactors 1188400689841 22 [2, 2, 2, 2, 3, 5, 7, 13, 1451, 37501] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private lemma valuePrime8 : Nat.Prime 14743401241 := by
  apply primeOfFactors 14743401241 11 [2, 2, 2, 3, 5, 193, 257, 2477] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private lemma valuePrime9 : Nat.Prime 2877733638418913 := by
  apply primeOfFactors 2877733638418913 3 [2, 2, 2, 2, 2, 7, 13, 31, 941, 2713, 12487] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private lemma valuePrime10 : Nat.Prime 2947572487215160729 := by
  apply primeOfFactors 2947572487215160729 13 [2, 2, 2, 3, 7, 11, 29, 1154911, 47622919] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private lemma valuePrime11 : Nat.Prime 56484386381593 := by
  apply primeOfFactors 56484386381593 5 [2, 2, 2, 3, 3, 13, 307, 1823, 107827] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private lemma valuePrime12 : Nat.Prime 11179789561561036406017 := by
  apply primeOfFactors 11179789561561036406017 5 [2, 2, 2, 2, 2, 2, 2, 2, 3, 13, 103, 149, 5608901, 13008517] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

private lemma valuePrime13 : Nat.Prime 30683559814526490207990161 := by
  apply primeOfFactors 30683559814526490207990161 3 [2, 2, 2, 2, 5, 13, 43, 409, 5449, 9284827, 33158129] (by decide)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

lemma smallBound (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ 13) :
    ∃ b ∈ primeBases n, b ≤ (n+3)*(n+4) := by
  let b := ([0,0,3,12,6,15,8,70,20,62,84,18,78,104] : List ℕ)[n]!
  refine ⟨b, ?_, ?_⟩
  · change coeff (n-1) < b ∧ (∑ i ∈ Finset.range n, coeff i * b^i).Prime
    rw [smallDigit (n-1) (by omega)]
    have hsum : (∑ i ∈ Finset.range n, coeff i * b^i) =
        ∑ i ∈ Finset.range n, ([1,2,3,5,6,7,10,11,13,14,15,17,19] : List ℕ)[i]! * b^i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [smallDigit i (lt_of_lt_of_le (Finset.mem_range.mp hi) (by omega))]
    rw [hsum]
    constructor
    · dsimp only [b]
      interval_cases n <;> decide
    · dsimp only [b]
      interval_cases n
      · change Nat.Prime 7
        norm_num
      · change Nat.Prime 457
        norm_num
      · change Nat.Prime 1201
        norm_num
      · change Nat.Prime 321331
        norm_num
      · change Nat.Prime 256721
        norm_num
      · exact valuePrime7
      · exact valuePrime8
      · exact valuePrime9
      · exact valuePrime10
      · exact valuePrime11
      · exact valuePrime12
      · exact valuePrime13
  · dsimp only [b]
    interval_cases n <;> decide

/-- A certified prime base implies irreducibility, since nonconstant factors
have evaluation of absolute value greater than one at every integer base at least two. -/
theorem irreducible_of_prime_base (m : ℕ) (hm : 2 ≤ m) (b : ℕ) (hb : b ∈ primeBases (m+1)) :
    Irreducible (∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ)) := by
  let P : ℤ[X] := ∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ)
  have hd : 0 < P.natDegree := by rw [show P.natDegree = m from digitPoly_degree m]; omega
  have h0 : P.coeff 0 = 1 := by
    rw [show P.coeff 0 = _ from digitPoly_coeff m 0, if_pos (Nat.zero_le m), firstDigit]
    rfl
  have hp : P ≠ 0 := by intro he; simp [he] at hd
  obtain ⟨hlt, hprime⟩ := hb
  change coeff m < b at hlt
  apply irreducible_of_prime_evaluation hp hd h0 (fun z hz => (digitPoly_annulus m hm z hz).2)
      (b := b) (by have := digitPos m; omega)
  have he : P.eval (b : ℤ) = ((∑ i ∈ Finset.range (m+1), coeff i * b^i : ℕ) : ℤ) := by
    simp [P, eval_finsetSum, eval_monomial]
  rw [he, Int.natAbs_natCast]
  exact hprime

/-- Only proper leading divisors of a composite last digit can occur.
The smaller factor has degree at least two and leading magnitude below two to that degree. -/
def H1 : Prop := ∀ m : ℕ, 13 ≤ m → ¬ (coeff m).Prime → ∀ f : ℤ[X],
    2 ≤ f.natDegree → 2 * f.natDegree ≤ m →
    1 < f.leadingCoeff.natAbs → f.leadingCoeff.natAbs < coeff m →
    f.leadingCoeff.natAbs ∣ coeff m → f.leadingCoeff.natAbs < 2 ^ f.natDegree →
    (∀ j, (f.coeff j).natAbs ≤ f.natDegree.choose j * f.leadingCoeff.natAbs) →
    ¬ f ∣ ∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ)

/-- The prime-values question restricted to the irreducible, admissible digit polynomials. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m →
    Irreducible (∑ i ∈ Finset.range (m+1), monomial i (coeff i : ℤ)) →
    (∀ p : ℕ, p.Prime → ∃ b : ℕ, ¬ p ∣ ∑ i ∈ Finset.range (m+1), coeff i * b^i) →
    {b : ℕ | (∑ i ∈ Finset.range (m+1), coeff i * b^i).Prime}.Infinite

/-- Bound the least eligible base once infinitude is available. -/
def H3 : Prop := ∀ n : ℕ, 14 ≤ n → (primeBases n).Infinite →
    ∃ b ∈ primeBases n, b ≤ (n+3)*(n+4)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a005117.main := by
  intro hfac hprime hbound n hn
  have hi : (primeBases n).Infinite := by
    by_cases ht : n = 2
    · simpa [ht] using infiniteTwo
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm : 2 ≤ m := by omega
    have hvalues : {b : ℕ | (∑ i ∈ Finset.range (m+1), coeff i * b^i).Prime}.Infinite := by
      apply hprime m hm
      · by_cases hm13 : 13 ≤ m
        · by_contra hred
          obtain ⟨_hm4, hc, f, hd, hhalf, hlo, hlt, hdvd, hhi, hcoeff, hf⟩ :=
            factor_of_reducible_digits m hm hred
          exact hfac m hm13 hc f hd hhalf hlo hlt hdvd hhi hcoeff hf
        · obtain ⟨b, hb, _⟩ := smallBound (m+1) (by omega) (by omega)
          exact irreducible_of_prime_base m hm b hb
      · intro p hp
        refine ⟨0, ?_⟩
        rw [Finset.sum_eq_single 0]
        · simpa [firstDigit] using hp.not_dvd_one
        · intro i _ hi
          simp [zero_pow hi]
        · simp
    apply Set.infinite_of_forall_exists_gt
    intro k
    obtain ⟨b, hb, hbig⟩ := hvalues.exists_gt (max k (coeff m))
    refine ⟨b, ⟨?_, hb⟩, lt_of_le_of_lt (le_max_left _ _) hbig⟩
    simpa using lt_of_le_of_lt (le_max_right k _) hbig
  refine ⟨hi, ?_⟩
  by_cases h : 14 ≤ n
  · exact hbound n h hi
  · exact smallBound n hn (by omega)

end OMA.R_oeis_a005117_R2
