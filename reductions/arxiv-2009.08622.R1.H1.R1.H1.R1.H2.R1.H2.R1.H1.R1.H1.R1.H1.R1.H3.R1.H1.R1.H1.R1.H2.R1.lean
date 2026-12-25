import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
Credit: @bigdegenenergy

Cubic constant field case (`L = k(T)`, `k` a cubic number field, `O` = integral closure of `ℤ`
in `L`) of the ramification step.  We take `N₂ = 1`.
H1: `O` is a Dedekind domain (it is the ring of integers of `k`).
H2: Gauss valuation: each prime of `O` over `p` extends to a valuation of `L` that is at most
one on elements integral over `ℤ[T]`, one on integer polynomials nonzero mod `p`, and equal to
the adic valuation on `O`.
Proof here: `c = e v²` with `e` a Gauss `p`-unit gives `w(e) = 1`, so `z = y² c` has an even
count at every prime over `p`; the Dedekind factorization then gives `a` (half of the
`p`-part) and an integer `d` prime to `p` in the prime-to-`p` part.
-/

namespace OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

open Polynomial UniqueFactorizationMonoid
open OMA.S_arxiv_2009_08622

/-- Dedekind: in the cubic constant field case the integral closure of `ℤ` in `L` (the ring of
integers of the constant field `k`) is a Dedekind domain. -/
def H1 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots = 0 →
    ¬ (∀ c : AdjoinRoot g, IsIntegral ℚ c → ∃ q : ℚ, c = algebraMap ℚ (AdjoinRoot g) q) →
    IsDedekindDomain (integralClosure ℤ (AdjoinRoot g))

/-- Gauss valuation: each prime `𝔭` of `O` over `p` extends to a valuation `w` of `L = k(T)`
that is at most one on elements integral over `ℤ[T]`, equal to one on integer polynomials
that are nonzero mod `p`, and equal to the `𝔭`-adic valuation on `O`. -/
def H2 : Prop :=
  ∀ P : Model, (genericCurve P).Δ ≠ 0 →
    let g : (RatFunc ℚ)[X] :=
      X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆
    g.roots = 0 →
    ¬ (∀ c : AdjoinRoot g, IsIntegral ℚ c → ∃ q : ℚ, c = algebraMap ℚ (AdjoinRoot g) q) →
    let φ : ℤ[X] →+* AdjoinRoot g := (AdjoinRoot.of g).comp
      ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)))
    ∀ [IsDedekindDomain (integralClosure ℤ (AdjoinRoot g))] (p : ℕ), p.Prime →
      ∀ v : IsDedekindDomain.HeightOneSpectrum (integralClosure ℤ (AdjoinRoot g)),
        ((p : integralClosure ℤ (AdjoinRoot g)) ∈ v.asIdeal) →
        ∃ w : Valuation (AdjoinRoot g) (WithZero (Multiplicative ℤ)),
          (∀ x : AdjoinRoot g, φ.IsIntegralElem x → w x ≤ 1) ∧
          (∀ b : ℤ[X], b.map (Int.castRingHom (ZMod p)) ≠ 0 → w (φ b) = 1) ∧
          ∀ x : integralClosure ℤ (AdjoinRoot g), w (x : AdjoinRoot g) = v.intValuation x



lemma halve {α : Type*} [DecidableEq α] (s : Multiset α) (h : ∀ x ∈ s, Even (s.count x)) :
    ∃ H : Multiset α, s = H + H := by
  refine ⟨∑ x ∈ s.toFinset, (s.count x / 2) • ({x} : Multiset α), ?_⟩
  ext y
  rw [Multiset.count_add, Multiset.count_sum']
  simp only [Multiset.count_nsmul, Multiset.count_singleton]
  by_cases hy : y ∈ s
  · rw [Finset.sum_eq_single y]
    · simp only [if_true, mul_one]
      have := Nat.two_mul_div_two_of_even (h y hy); omega
    · intro b _ hb; simp [Ne.symm hb]
    · intro hy'; exact absurd (Multiset.mem_toFinset.mpr hy) hy'
  · rw [Multiset.count_eq_zero.mpr hy]
    have h0 : ∑ x ∈ s.toFinset, Multiset.count x s / 2 * (if y = x then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      have : b ≠ y := fun e => hy (e ▸ Multiset.mem_toFinset.mp hb)
      simp [Ne.symm this]
    rw [h0]

lemma assembly {O : Type*} [CommRing O] [IsDedekindDomain O] {_ : Algebra ℤ O}
    (p : ℕ) (hp1 : p ≠ 1) (z : O) (hz : z ≠ 0) (hzi : IsIntegral ℤ z)
    (hev : ∀ P ∈ normalizedFactors (Ideal.span {z}), (p : O) ∈ P →
      Even ((normalizedFactors (Ideal.span {z})).count P)) :
    ∃ (a : Ideal O) (d : ℕ), ¬ p ∣ d ∧
      Ideal.span {(d : O)} * Ideal.span {z} ≤ a ^ 2 ∧
      Ideal.span {(d : O)} * a ^ 2 ≤ Ideal.span {z} := by
  classical
  set I : Ideal O := Ideal.span {z} with hI
  have hI0 : I ≠ ⊥ := by rw [hI, Ne, Ideal.span_singleton_eq_bot]; exact hz
  set F := normalizedFactors I with hF
  set Fp := F.filter (fun P => (p : O) ∈ P) with hFp
  set Fq := F.filter (fun P => (p : O) ∉ P) with hFq
  obtain ⟨H, hH⟩ := halve Fp (by
    intro x hx
    rw [Multiset.mem_filter] at hx
    rw [hFp, Multiset.count_filter_of_pos (p := fun P => (p : O) ∈ P) hx.2]
    exact hev x hx.1 hx.2)
  have hprod : I = H.prod ^ 2 * Fq.prod := by
    rw [sq, ← Multiset.prod_add, ← hH, ← Multiset.prod_add, hFp, hFq, Multiset.filter_add_not,
      hF, Ideal.prod_normalizedFactors_eq_self hI0]
  have hcop : Fq.prod ⊔ Ideal.span {(p : O)} = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    have h1 : Fq.prod ≤ m := le_trans le_sup_left hle
    have h2 : (p : O) ∈ m := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    obtain ⟨Q, hQ, hQm⟩ := (Ideal.IsPrime.multiset_prod_le hm.isPrime).mp h1
    rw [hFq, Multiset.mem_filter] at hQ
    have hQp : Prime Q := prime_of_normalized_factor Q hQ.1
    have hQ0 : Q ≠ ⊥ := hQp.ne_zero
    have : Q.IsPrime := Ideal.isPrime_of_prime hQp
    have hQmax : Q.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hQ0
    have : Q = m := hQmax.eq_of_le hm.ne_top hQm
    exact hQ.2 (this ▸ h2)
  have hcomap : I.comap (algebraMap ℤ O) ≠ ⊥ :=
    Ideal.comap_ne_bot_of_integral_mem hz (Ideal.mem_span_singleton_self z)
      hzi
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hcomap
  rw [Ideal.mem_comap, eq_intCast] at hn
  have hna : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn0
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hna p hp1
  have hnq : (n : O) ∈ Fq.prod := by
    have h' : (n : O) ∈ H.prod ^ 2 * Fq.prod := hprod ▸ hn
    exact le_trans Ideal.mul_le_inf inf_le_right h'
  have hpm : ((p ^ k * m : ℕ) : O) ∈ Fq.prod := by
    rw [← hkm]
    obtain ⟨r, hr⟩ : (n : ℤ) ∣ (n.natAbs : ℤ) := Int.dvd_natAbs.mpr dvd_rfl
    have : ((n.natAbs : ℕ) : O) = (n : O) * (r : O) := by
      have := congrArg (Int.cast : ℤ → O) hr
      rw [Int.cast_mul, Int.cast_natCast] at this
      exact this
    rw [this]
    exact Ideal.mul_mem_right _ _ hnq
  have hcop' : IsCoprime Fq.prod (Ideal.span {(p : O)} ^ k) :=
    IsCoprime.pow_right ((Ideal.isCoprime_iff_sup_eq).mpr hcop)
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.span_singleton_pow] at hcop'
  have h1 : (1 : O) ∈ Fq.prod ⊔ Ideal.span {(p : O) ^ k} := by
    rw [hcop']; exact Submodule.mem_top
  obtain ⟨j, hj, t, ht, hjt⟩ := Submodule.mem_sup.mp h1
  obtain ⟨o, rfl⟩ := Ideal.mem_span_singleton'.mp ht
  have hmem : (m : O) ∈ Fq.prod := by
    have e : (m : O) = m * j + o * ((p ^ k * m : ℕ) : O) := by
      push_cast
      linear_combination (-(m : O)) * hjt
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hj) (Ideal.mul_mem_left _ _ hpm)
  refine ⟨H.prod, m, hm, ?_, ?_⟩
  · calc Ideal.span {(m : O)} * I ≤ I := le_trans Ideal.mul_le_inf inf_le_right
      _ ≤ H.prod ^ 2 := by rw [hprod]; exact le_trans Ideal.mul_le_inf inf_le_left
  · rw [hprod, mul_comm]
    exact Ideal.mul_mono_right ((Ideal.span_singleton_le_iff_mem _).mpr hmem)


lemma val_one {L : Type*} [CommRing L] (w : Valuation L (WithZero (Multiplicative ℤ)))
    (e e' t : L) (hee : e * e' = 1) (ht : w t = 1) (h1 : w (t * e) ≤ 1) (h2 : w (t * e') ≤ 1) :
    w e = 1 := by
  rw [map_mul, ht, one_mul] at h1 h2
  have h3 : w e * w e' = 1 := by rw [← map_mul, hee, map_one]
  by_contra hne
  have hlt : w e < 1 := lt_of_le_of_ne h1 hne
  have : w e * w e' ≤ w e := mul_le_of_le_one_right' h2
  rw [h3] at this
  exact absurd (lt_of_le_of_lt this hlt) (lt_irrefl _)

lemma even_of_exp (n : ℕ) (s : WithZero (Multiplicative ℤ))
    (h : WithZero.exp (-(n : ℤ)) = s ^ 2) : Even n := by
  have hs : s ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at h
    exact WithZero.coe_ne_zero h
  rw [← WithZero.exp_log hs, ← WithZero.exp_nsmul] at h
  have := WithZero.exp_injective h
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at this
  refine ⟨(-(WithZero.log s)).toNat, ?_⟩
  omega

theorem main : H1 → H2 → OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 P hP g h0 hk φ
  have hD : IsDedekindDomain (integralClosure ℤ (AdjoinRoot g)) := h1 P hP h0 hk
  refine ⟨1, one_pos, ?_⟩
  intro c hc hcu p hp _ e e' v b hee hb hi hi' hcv
  have hdeg : g.degree = 3 := by
    show (X ^ 3 + C (genericCurve P).a₄ * X + C (genericCurve P).a₆ : (RatFunc ℚ)[X]).degree = 3
    compute_degree!
  have : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by rw [hdeg]; norm_num)
  have : @IsScalarTower ℤ ℚ (AdjoinRoot g) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun x => by
      rw [eq_intCast (algebraMap ℤ ℚ), map_intCast, eq_intCast])
  obtain ⟨⟨y, hy⟩, hyc⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (nonZeroDivisors ℤ) c hc
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyc' : IsIntegral ℤ ((y : AdjoinRoot g) * c) := by
    have : IsIntegral ℤ (algebraMap ℤ (AdjoinRoot g) y * c) := by
      convert hyc using 1
      exact (Algebra.smul_def _ _).symm
    rwa [eq_intCast] at this
  have hyL : (y : AdjoinRoot g) = algebraMap ℚ (AdjoinRoot g) (y : ℚ) := (map_intCast _ _).symm
  have hzI : IsIntegral ℤ ((y : AdjoinRoot g) * ((y : AdjoinRoot g) * c)) := by
    refine IsIntegral.mul ?_ hyc'
    simpa using (isIntegral_algebraMap (R := ℤ) (A := AdjoinRoot g) (x := y))
  have hz : (y : AdjoinRoot g) * ((y : AdjoinRoot g) * c) ∈ integralClosure ℤ (AdjoinRoot g) := hzI
  have hcz : c = (y : AdjoinRoot g) * ((y : AdjoinRoot g) * c) * algebraMap ℚ (AdjoinRoot g) (1 / (y : ℚ)) ^ 2 := by
    have hyq : (y : ℚ) ≠ 0 := by exact_mod_cast hy0
    rw [hyL]
    calc c = algebraMap ℚ (AdjoinRoot g) ((y : ℚ) * y * (1 / y) ^ 2) * c := by
          rw [show (y : ℚ) * y * (1 / y) ^ 2 = 1 by field_simp, map_one, one_mul]
      _ = _ := by simp only [map_mul, map_pow]; ring
  set z := (y : AdjoinRoot g) * ((y : AdjoinRoot g) * c) with hzdef
  have hz0 : z ≠ 0 := by
    intro h0'
    rw [h0', zero_mul] at hcz
    rw [hcz] at hcu
    exact not_isUnit_zero hcu
  have hzO : (⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g)) ≠ 0 := by
    intro h'
    exact hz0 (congrArg Subtype.val h')
  have hspan : Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hzO
  obtain ⟨a, d, hd, hd1, hd2⟩ := assembly p hp.ne_one _ hzO (integralClosure.isIntegral _) (by
    intro Q hQ hpQ
    have hQp : Prime Q := prime_of_normalized_factor Q hQ
    let vv : IsDedekindDomain.HeightOneSpectrum (integralClosure ℤ (AdjoinRoot g)) :=
      ⟨Q, Ideal.isPrime_of_prime hQp, hQp.ne_zero⟩
    obtain ⟨w, hw1, hw2, hw3⟩ := h2 P hP h0 hk p hp vv hpQ
    have he : w e = 1 := val_one w e e' (φ b) hee (hw2 b hb) (hw1 _ hi) (hw1 _ hi')
    have hwz : w z = (w (y : AdjoinRoot g) * w v) ^ 2 := by
      rw [hzdef, hcv]
      simp only [map_mul, map_pow, he, one_mul]
      rw [mul_pow, ← mul_assoc, ← sq]
    have hval := hw3 ⟨z, hz⟩
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg vv hzO,
      Ideal.count_associates_factors_eq hspan (Ideal.isPrime_of_prime hQp) hQp.ne_zero] at hval
    have hval' : WithZero.exp (-((normalizedFactors
        (Ideal.span {(⟨z, hz⟩ : integralClosure ℤ (AdjoinRoot g))})).count Q : ℤ)) =
        (w (y : AdjoinRoot g) * w v) ^ 2 := by
      rw [← hwz, ← hval]
    exact even_of_exp _ _ hval')
  exact ⟨z, algebraMap ℚ (AdjoinRoot g) (1 / (y : ℚ)), hcz, hz, a, d, hd, hd1, hd2⟩
end OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
