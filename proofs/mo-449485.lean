import OMAStatements.S_mo_449485
import Mathlib.FieldTheory.Galois.Abelian

/- Arithmetic crux for the cyclotomic tower over ℚ(√−31).
Here baseT is (1 + √−31) / 2 and cyclotomicLog is normalized by log(5) = 1.
private theorem cyclotomic_dyadic_square_agreement :
    let F := BaseField.{u}
    let Ω := AlgebraicClosure F
    let χ := cyclotomicLog F Ω
    let M := fixedField χ.ker
    let L := (splitHilbertField 2 M Ω).restrictScalars F
    ∀ (P Q : Ideal (𝓞 Ω)), P.IsPrime → Q.IsPrime → (2 : 𝓞 Ω) ∈ P → (2 : 𝓞 Ω) ∈ Q →
      RingOfIntegers.mapRingHom (algebraMap F Ω) baseT ∉ P →
      ∀ (s t : Ω ≃ₐ[F] Ω), s ∈ P.inertia (Ω ≃ₐ[F] Ω) →
      t ∈ Q.inertia (Ω ≃ₐ[F] Ω) → (χ s).toAdd = 1 → (χ t).toAdd = 1 →
      ∀ v ∈ maximalAbelianInside (⊥ : IntermediateField F Ω) L, (s ^ 2) v = (t ^ 2) v
-/

open OMA.S_mo_449485 NumberField Polynomial IntermediateField Algebra
open scoped Pointwise

universe u

section

private def radicand {R : Type*} [Ring R] (a t : R) : R := 1 + (1 - a) * t

private def normCofactor {R : Type*} [Ring R] (a : R) : R :=
  26 + 17 * a

private theorem radical_norm {R : Type*} [CommRing R] (a t : R)
    (ha : a ^ 2 - 2 = 0) (ht : t ^ 2 - t + 8 = 0) :
    radicand a t * (radicand a (1 - t) * normCofactor a) = 2 * 7 ^ 2 := by
  have hprod : radicand a t * radicand a (1 - t) = 26 - 17 * a := by
    unfold radicand
    linear_combination (-((1 - a) ^ 2)) * ht + 8 * ha
  rw [← mul_assoc, hprod]
  unfold normCofactor
  linear_combination -289 * ha

private theorem radical_coprime_away_two {R : Type*} [CommRing R] (a t : R)
    (ha : a ^ 2 - 2 = 0) (ht : t ^ 2 - t + 8 = 0)
    {P : Ideal R} (hP : P.IsPrime) (hp : (2 : R) ∉ P)
    (hα : radicand a t ∈ P) : radicand a (1 - t) * normCofactor a ∉ P := by
  intro hβ
  have h7 : (7 : R) ∈ P := by
    have hm := P.mul_mem_left (radicand a t) hβ
    rw [radical_norm a t ha ht, pow_two] at hm
    exact (hP.mem_or_mem ((hP.mem_or_mem hm).resolve_left hp)).elim id id
  have hd : 26 - 17 * a ∈ P := by
    have hprod : radicand a t * radicand a (1 - t) = 26 - 17 * a := by
      unfold radicand
      linear_combination (-((1 - a) ^ 2)) * ht + 8 * ha
    rw [← hprod]
    exact P.mul_mem_right _ hα
  rcases hP.mem_or_mem hβ with hα' | hc
  · have ha3 : 3 - a ∈ P := by
      convert P.add_mem hα hα' using 1
      unfold radicand
      ring
    have h25 : (-25 : R) ∈ P := by
      convert P.sub_mem hd (P.mul_mem_left 17 ha3) using 1
      ring
    have h1 : (1 : R) ∈ P := by
      convert P.add_mem (P.mul_mem_left 5 h25) (P.mul_mem_left 18 h7) using 1
      norm_num
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
  · have h52 : (52 : R) ∈ P := by
      convert P.add_mem hd hc using 1
      unfold normCofactor
      ring
    have h1 : (1 : R) ∈ P := by
      convert P.sub_mem (P.mul_mem_left 15 h7) (P.mul_mem_left 2 h52) using 1
      norm_num
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)

private theorem stabilizer_ne_of_two_roots {G R : Type*} [Group G] [CommRing R]
    [MulSemiringAction G R] (σ : G) (P : Ideal R) (hP : P.IsPrime)
    (z c : R) (hc : c ∉ P) (hz : z * (z + c) ∈ P)
    (hσz : σ • z = -z - c) (hσc : σ • c = c) :
    σ ∉ MulAction.stabilizer G P := by
  intro hs
  have hs' := MulAction.mem_stabilizer_iff.mp hs
  have preserve {x : R} (hx : x ∈ P) : σ • x ∈ P :=
    hs' ▸ Ideal.smul_mem_pointwise_smul σ x P hx
  rcases hP.mem_or_mem hz with h | h
  · have h' := preserve h
    rw [hσz] at h'
    exact hc (by simpa using P.neg_mem (P.add_mem h' h))
  · have h' := preserve h
    rw [smul_add, hσz, hσc, sub_add_cancel] at h'
    exact hc (by simpa using P.add_mem h' h)

private theorem integral_quadratic {M : Type*} [Field M]
    (z : M) (c d : 𝓞 M) (hz : z * (z + (c : M)) = (d : M)) : IsIntegral ℤ z := by
  apply isIntegral_trans (A := 𝓞 M) z
  refine ⟨X * (X + C c) - C d, ?_, ?_⟩
  · apply (monic_X.mul (monic_X_add_C c)).sub_of_left
    rw [degree_mul, degree_X, degree_X_add_C]
    exact degree_C_le.trans_lt (by decide)
  · simpa using sub_eq_zero.mpr hz

private theorem stabilizer_ne_of_approximation {K M : Type*} [Field K] [Field M]
    [CharZero M] [Algebra K M] (σ : M ≃ₐ[K] M) (P : Ideal (𝓞 M)) (hP : P.IsPrime)
    (x c w d : 𝓞 M) (hc : c ∉ P) (hw : (w : M) ≠ 0) (hd : d ∈ P)
    (heq : c ^ 2 * (x ^ 2 - w ^ 2) = (2 * w) ^ 2 * d)
    (hσx : σ ((x : M) / (w : M)) = -((x : M) / (w : M))) (hσc : σ • c = c) :
    σ ∉ MulAction.stabilizer (M ≃ₐ[K] M) P := by
  let z' : M := (c : M) * ((x : M) - (w : M)) / (2 * (w : M))
  have hn : (2 : M) * (w : M) ≠ 0 := mul_ne_zero (by norm_num) hw
  have hh : z' * (z' + (c : M)) = (d : M) := by
    calc
      _ = (c : M) ^ 2 * ((x : M) ^ 2 - (w : M) ^ 2) / (2 * (w : M)) ^ 2 := by
        dsimp [z']
        field_simp
        ring
      _ = (d : M) := by
        apply (div_eq_iff (pow_ne_zero _ hn)).mpr
        have he := congrArg (algebraMap (𝓞 M) M) heq
        simpa only [map_mul, map_pow, map_sub, map_ofNat, mul_comm] using he
  let z : 𝓞 M := ⟨z', integral_quadratic z' c d hh⟩
  have hz : z * (z + c) ∈ P := by
    have hd' : z * (z + c) = d := RingOfIntegers.ext hh
    rwa [hd']
  have hσz : σ • z = -z - c := by
    apply RingOfIntegers.ext
    change σ z' = -z' - (c : M)
    have hc' : σ (c : M) = (c : M) := congrArg (fun a : 𝓞 M => (a : M)) hσc
    have hz' : z' = (c : M) * ((x : M) / (w : M) - 1) / 2 := by
      dsimp [z']
      field_simp
    rw [hz', map_div₀, map_mul, map_sub, map_one, map_ofNat, hc', hσx]
    ring
  exact stabilizer_ne_of_two_roots σ P hP z c hc hz hσz hσc

private theorem radical_dyadic_sign {K M : Type*} [Field K] [Field M] [CharZero M]
    [Algebra K M] (a t w x : 𝓞 M)
    (ha : a ^ 2 - 2 = 0) (ht : t ^ 2 - t + 8 = 0)
    (hw : w ^ 2 = 2 - a) (hx : x ^ 2 = radicand a t)
    (σ : M ≃ₐ[K] M) (P : Ideal (𝓞 M)) (hP : P.IsPrime) (hp : (2 : 𝓞 M) ∈ P)
    (hs : σ ∈ MulAction.stabilizer (M ≃ₐ[K] M) P)
    (hσa : σ (a : M) = (a : M)) (hσt : σ • t = t) :
    (t ∈ P → σ (x : M) = (x : M)) ∧
    (t ∉ P → σ ((x : M) / (w : M)) = (x : M) / (w : M)) := by
  have hσt' : σ (t : M) = (t : M) := congrArg (fun a : 𝓞 M => (a : M)) hσt
  have hx' : (x : M) ^ 2 = radicand (a : M) (t : M) :=
    congrArg (fun a : 𝓞 M => (a : M)) hx
  have hw' : (w : M) ^ 2 = 2 - (a : M) := congrArg (fun a : 𝓞 M => (a : M)) hw
  have hσx2 : (σ (x : M)) ^ 2 = (x : M) ^ 2 := by
    rw [← map_pow, hx']
    simp only [radicand, map_add, map_sub, map_one, map_mul, hσa, hσt']
  have hσw2 : (σ (w : M)) ^ 2 = (w : M) ^ 2 := by
    rw [← map_pow, hw', map_sub, map_ofNat, hσa]
  constructor
  · intro hpt
    apply (eq_or_eq_neg_of_sq_eq_sq _ _ hσx2).resolve_right
    intro hσx
    have hpc : 1 - t ∉ P := by
      intro hc
      have h : (1 : 𝓞 M) ∈ P := by simpa using P.add_mem hc hpt
      exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P h isUnit_one)
    have hd : 2 * (1 - t) * (1 - a) ∈ P := P.mul_mem_right _ (P.mul_mem_right _ hp)
    have heq : (1 - t) ^ 2 * (x ^ 2 - 1 ^ 2) = (2 * 1) ^ 2 * (2 * (1 - t) * (1 - a)) := by
      rw [hx]
      unfold radicand
      linear_combination (t - 1) * (1 - a) * ht
    exact (stabilizer_ne_of_approximation σ P hP x (1 - t) 1 _ hpc (by norm_num) hd heq
      (by
        change σ ((x : M) / 1) = -((x : M) / 1)
        simpa only [div_one] using hσx)
      (by simp [smul_sub, hσt])) hs
  · intro hpt
    have hr : (σ ((x : M) / (w : M))) ^ 2 = ((x : M) / (w : M)) ^ 2 := by
      rw [map_div₀, div_pow, div_pow, hσx2, hσw2]
    apply (eq_or_eq_neg_of_sq_eq_sq _ _ hr).resolve_right
    intro hσx
    let q := 2 + a
    have hq : (2 - a) * q = 2 := by
      dsimp [q]
      linear_combination -ha
    have hwa : (w : M) ≠ 0 := by
      intro h
      have hw0 : w = 0 := RingOfIntegers.ext h
      have h0 : (2 : 𝓞 M) = 0 := by
        rw [← hq, ← hw, hw0]
        simp
      exact two_ne_zero h0
    have hpa : a ∈ P := by
      have hsq : a * a = 2 := by linear_combination ha
      exact (hP.mem_or_mem (hsq.symm ▸ hp)).elim id id
    have hpq : q ∈ P := P.add_mem hp hpa
    have hd : -(t * (1 - a) * q) ∈ P := P.neg_mem (P.mul_mem_left _ hpq)
    have heq : t ^ 2 * (x ^ 2 - w ^ 2) = (2 * w) ^ 2 * -(t * (1 - a) * q) := by
      rw [mul_pow, hx, hw]
      unfold radicand
      linear_combination t * (1 - a) * ht + 4 * t * (1 - a) * hq
    exact (stabilizer_ne_of_approximation σ P hP x t w _ hpt hwa hd heq hσx hσt) hs


private theorem radical_splits_above_two {K M : Type*} [Field K] [Field M] [CharZero M]
    [Algebra K M] (a t w x : 𝓞 M)
    (ha : a ^ 2 - 2 = 0) (ht : t ^ 2 - t + 8 = 0)
    (hw : w ^ 2 = 2 - a) (hx : x ^ 2 = radicand a t)
    (hσ : ∀ σ : M ≃ₐ[K] M, σ ≠ 1 → σ • x = -x)
    (hFix : ∀ σ : M ≃ₐ[K] M, σ (a : M) = (a : M) ∧ σ • t = t ∧ σ • w = w) :
    SplitsAbove 2 K M := by
  intro P hP hp
  change (2 : 𝓞 M) ∈ P at hp
  apply le_antisymm ?_ bot_le
  intro σ hs
  rw [Subgroup.mem_bot]
  by_contra hne
  have hxσ : σ (x : M) = -(x : M) := congrArg (fun a : 𝓞 M => (a : M)) (hσ σ hne)
  have hwσ : σ (w : M) = (w : M) := congrArg (fun a : 𝓞 M => (a : M)) (hFix σ).2.2
  have signs := radical_dyadic_sign a t w x ha ht hw hx σ P hP hp hs (hFix σ).1 (hFix σ).2.1
  have hx0 : (x : M) ≠ 0 := by
    intro h
    have h0 : x = 0 := RingOfIntegers.ext h
    have hnorm := radical_norm a t ha ht
    rw [← hx, h0] at hnorm
    norm_num at hnorm
  apply hx0
  by_cases htP : t ∈ P
  · have h := signs.1 htP
    rw [hxσ] at h
    linear_combination -h / 2
  · have hw0 : (w : M) ≠ 0 := by
      intro h
      have h0 : w = 0 := RingOfIntegers.ext h
      have ha2 : a = 2 := by rw [h0, zero_pow (by decide : 2 ≠ 0)] at hw; exact (sub_eq_zero.mp hw.symm).symm
      rw [ha2] at ha
      norm_num at ha
    have h := signs.2 htP
    rw [map_div₀, hxσ, hwσ] at h
    have hh : -(x : M) = (x : M) := (div_left_inj' hw0).mp h
    linear_combination -hh / 2

private theorem radical_unramified_at_finite_primes {K M : Type*} [Field K] [Field M]
    [CharZero M] [Algebra K M] (a t x : 𝓞 M)
    (ha : a ^ 2 - 2 = 0) (ht : t ^ 2 - t + 8 = 0)
    (hx : x ^ 2 = radicand a t)
    (hσ : ∀ σ : M ≃ₐ[K] M, σ ≠ 1 → σ • x = -x)
    (hSplit : SplitsAbove 2 K M) :
    ∀ P : Ideal (𝓞 M), P.IsPrime → P.inertia (M ≃ₐ[K] M) = ⊥ := by
  let β := radicand a (1 - t) * normCofactor a
  have hnorm : x ^ 2 * β = 2 * 7 ^ 2 := hx.symm ▸ radical_norm a t ha ht
  have hx' : (x : M) ≠ 0 := by
    intro h
    have hx0 : x = 0 := RingOfIntegers.ext h
    rw [hx0] at hnorm
    norm_num at hnorm
  let y' : M := (2 * 7) / (x : M)
  have hy' : y' * (y' + ((0 : 𝓞 M) : M)) = ((2 * β : 𝓞 M) : M) := by
    have h := congrArg (fun a : 𝓞 M => (a : M)) hnorm
    change (x : M) ^ 2 * (β : M) = 2 * 7 ^ 2 at h
    change y' * (y' + 0) = 2 * (β : M)
    rw [add_zero, ← pow_two]
    dsimp [y']
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hx')]
    linear_combination -2 * h
  let y : 𝓞 M := ⟨y', integral_quadratic y' 0 (2 * β) hy'⟩
  have hy : y * y = 2 * β := by
    apply RingOfIntegers.ext
    change y' * y' = (↑(2 * β) : M)
    simpa only [map_zero, add_zero] using hy' 
  intro P hP
  apply le_antisymm ?_ bot_le
  by_cases hp : (2 : 𝓞 M) ∈ P
  · exact (Ideal.inertia_le_stabilizer P).trans (hSplit P hP hp).le
  intro σ hI
  rw [Subgroup.mem_bot]
  by_contra hne
  have hσx := hσ σ hne
  have hσy : σ • y = -y := by
    apply RingOfIntegers.ext
    change σ y' = -y'
    have h : σ (x : M) = -(x : M) := congrArg (fun a : 𝓞 M => (a : M)) hσx
    dsimp [y']
    rw [map_div₀, map_mul, map_ofNat, map_ofNat, h, div_neg]
  have hmem (r : 𝓞 M) (hr : σ • r = -r) : r ∈ P := by
    have h : σ • r - r ∈ P := hI r
    have h' : (2 : 𝓞 M) * r ∈ P := by
      rw [hr] at h
      convert P.neg_mem h using 1
      ring
    exact (hP.mem_or_mem h').resolve_left hp
  have hα : radicand a t ∈ P := by
    rw [← hx, pow_two]
    exact P.mul_mem_left x (hmem x hσx)
  have hβ : β ∈ P := (hP.mem_or_mem (hy ▸ P.mul_mem_left y (hmem y hσy))).resolve_left hp
  exact radical_coprime_away_two a t ha ht hP hp hα hβ

private theorem quadratic_adjoin_of_sq_eq {K E : Type*} [Field K] [Field E] [Algebra K E]
    (x : E) (a : K) (hx : x ^ 2 = algebraMap K E a) (hnot : x ∉ (⊥ : IntermediateField K E)) :
    IsQuadraticExtension K K⟮x⟯ := by
  let q : K[X] := X ^ 2 - C a
  have hm : q.Monic := monic_X_pow_sub_C _ (by decide)
  have he : aeval x q = 0 := by simp [q, hx]
  have hint : IsIntegral K x := ⟨q, hm, he⟩
  have hdeg : (minpoly K x).natDegree = 2 := by
    apply le_antisymm
    · simpa [q] using Polynomial.natDegree_le_of_dvd (minpoly.dvd K x he) hm.ne_zero
    · exact (minpoly.two_le_natDegree_iff hint).mpr fun h => hnot (IntermediateField.mem_bot.mpr h)
  exact ⟨(IntermediateField.adjoin.finrank hint).trans hdeg⟩

private theorem integral_a {K : Type*} [Field K] [CharZero K] (a : K)
    (ha : a ^ 2 - 2 = 0) : IsIntegral ℤ a := by
  apply integral_quadratic a 0 2
  simp only [map_zero, add_zero, ← pow_two]
  exact sub_eq_zero.mp ha

private theorem integral_t {K : Type*} [Field K] [CharZero K] (t : K)
    (ht : t ^ 2 - t + 8 = 0) : IsIntegral ℤ t := by
  apply integral_quadratic t (-1) (-8)
  change t * (t + (-1 : K)) = -8
  linear_combination ht

private theorem radical_mem_splitHilbertField {K E : Type*} [Field K] [CharZero K]
    [Field E] [Algebra K E] (a t w : K) (x : E) (ha : a ^ 2 - 2 = 0)
    (ht : t ^ 2 - t + 8 = 0) (hw : w ^ 2 = 2 - a) (hx : x ^ 2 = algebraMap K E (radicand a t)) :
    x ∈ splitHilbertField 2 K E := by
  by_cases hnot : x ∈ (⊥ : IntermediateField K E)
  · exact (bot_le : (⊥ : IntermediateField K E) ≤ splitHilbertField 2 K E) hnot
  let B := K⟮x⟯
  letI : IsQuadraticExtension K B := quadratic_adjoin_of_sq_eq x (radicand a t) hx hnot
  let y : B := ⟨x, mem_adjoin_simple_self K x⟩
  have hy : y ^ 2 = algebraMap K B (radicand a t) := Subtype.ext hx
  have hA := integral_a a ha
  have hT := integral_t t ht
  have hW : IsIntegral ℤ w := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hw]
    exact (show IsIntegral ℤ (2 : K) by simpa using (isIntegral_intCast (R := ℤ) (B := K) 2)).sub hA
  let a' : 𝓞 B := ⟨algebraMap K B a, hA.map (IsScalarTower.toAlgHom ℤ K B)⟩
  let t' : 𝓞 B := ⟨algebraMap K B t, hT.map (IsScalarTower.toAlgHom ℤ K B)⟩
  let w' : 𝓞 B := ⟨algebraMap K B w, hW.map (IsScalarTower.toAlgHom ℤ K B)⟩
  have hY : IsIntegral ℤ y := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hy]
    exact (show IsIntegral ℤ (radicand a t) from isIntegral_one.add ((isIntegral_one.sub hA).mul hT)).map
      (IsScalarTower.toAlgHom ℤ K B)
  let x' : 𝓞 B := ⟨y, hY⟩
  have hA' : a' ^ 2 - 2 = 0 := by
    apply RingOfIntegers.ext
    change (algebraMap K B a) ^ 2 - 2 = 0
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] using
      congrArg (algebraMap K B) ha
  have hT' : t' ^ 2 - t' + 8 = 0 := by
    apply RingOfIntegers.ext
    change (algebraMap K B t) ^ 2 - algebraMap K B t + 8 = 0
    simpa only [map_add, map_sub, map_pow, map_ofNat, map_zero] using congrArg (algebraMap K B) ht
  have hW' : w' ^ 2 = 2 - a' := by
    apply RingOfIntegers.ext
    change (algebraMap K B w) ^ 2 = 2 - algebraMap K B a
    simpa only [map_sub, map_pow, map_ofNat] using congrArg (algebraMap K B) hw
  have hX' : x' ^ 2 = radicand a' t' := by
    apply RingOfIntegers.ext
    change y ^ 2 = radicand (algebraMap K B a) (algebraMap K B t)
    simpa only [radicand, map_add, map_sub, map_mul, map_one] using hy
  have hFix (σ : B ≃ₐ[K] B) : σ (a' : B) = (a' : B) ∧ σ • t' = t' ∧ σ • w' = w' :=
    ⟨σ.commutes a, RingOfIntegers.ext (σ.commutes t), RingOfIntegers.ext (σ.commutes w)⟩
  have hNeg (σ : B ≃ₐ[K] B) (hσ : σ ≠ 1) : σ • x' = -x' := by
    apply RingOfIntegers.ext
    change σ y = -y
    apply (eq_or_eq_neg_of_sq_eq_sq _ _ ?_).resolve_left
    · intro h
      apply hσ
      apply AlgEquiv.coe_toAlgHom_injective
      apply IntermediateField.adjoin_algHom_ext
      intro v hv
      have hv' : v = x := Set.mem_singleton_iff.mp hv
      subst v
      exact h
    · rw [← map_pow, hy, σ.commutes]
  have hS := radical_splits_above_two a' t' w' x' hA' hT' hW' hX' hNeg hFix
  have hU := radical_unramified_at_finite_primes a' t' x' hA' hT' hX' hNeg hS
  have hRel : IsAbelianProPExtension 2 K B := by
    refine ⟨⟨inferInstance, IsQuadraticExtension.isMulCommutative_galoisGroup K B⟩, ?_⟩
    intro J hJ
    have hdiv := IntermediateField.finrank_dvd_of_le_right (le_top (a := J))
    have hB : Module.finrank K B = 2 := IsQuadraticExtension.finrank_eq_two K B
    rw [IntermediateField.finrank_top', hB] at hdiv
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h.trans (pow_one _).symm⟩
  have hEvery : IsEverywhereUnramified K B := by
    refine ⟨fun P hP _ => hU P hP, fun v => ?_⟩
    have hreal : (v t) ^ 2 - v t + 8 = 0 := by
      simpa only [map_add, map_sub, map_pow, map_ofNat, map_zero] using congrArg v ht
    nlinarith [sq_nonneg (2 * v t - 1)]
  exact (le_sSup (show B ∈ {M : IntermediateField K E | IsAbelianProPExtension 2 K M ∧
    IsEverywhereUnramified K M ∧ SplitsAbove 2 K M} from ⟨hRel, hEvery, hS⟩)) y.2


private theorem fixes_splitHilbertField {K E : Type*} [Field K] [Field E] [Algebra K E]
    (p : ℕ) (σ : E ≃ₐ[K] E) (P : Ideal (𝓞 E)) (hP : P.IsPrime)
    (hpP : (p : 𝓞 E) ∈ P) (hσ : σ ∈ MulAction.stabilizer (E ≃ₐ[K] E) P) :
    σ ∈ (splitHilbertField p K E).fixingSubgroup := by
  rw [← Subgroup.zpowers_le, ← IntermediateField.le_iff_le, splitHilbertField]
  refine sSup_le fun M hM => ?_
  have hM' : IsAbelianProPExtension p K M ∧ IsEverywhereUnramified K M ∧ SplitsAbove p K M := hM
  letI : IsGalois K M := hM'.1.1.1
  let f : (𝓞 M) →+* (𝓞 E) := NumberField.RingOfIntegers.mapRingHom (algebraMap M E)
  let Q := P.comap f
  have hQ : Q.IsPrime := hP.comap f
  have hpQ : (p : 𝓞 M) ∈ Q := by
    change f (p : 𝓞 M) ∈ P
    rwa [map_natCast]
  let τ := σ.restrictNormal M
  have hh (x : 𝓞 M) : f (τ⁻¹ • x) = σ⁻¹ • f x := by
    apply NumberField.RingOfIntegers.ext
    change algebraMap M E ((τ⁻¹) (x : M)) = (σ⁻¹) (algebraMap M E (x : M))
    have hinv : τ⁻¹ = (σ⁻¹).restrictNormal M := (map_inv (AlgEquiv.restrictNormalHom M) σ).symm
    rw [hinv, AlgEquiv.restrictNormal_commutes]
  have hτ : τ ∈ MulAction.stabilizer (M ≃ₐ[K] M) Q := by
    rw [MulAction.mem_stabilizer_iff]
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    change f (τ⁻¹ • x) ∈ P ↔ f x ∈ P
    rw [hh, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, MulAction.mem_stabilizer_iff.mp hσ]
  have hτ' : τ = 1 := by
    rw [hM'.2.2 Q hQ hpQ] at hτ
    exact Subgroup.mem_bot.mp hτ
  rw [IntermediateField.le_iff_le, Subgroup.zpowers_le, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have h := AlgEquiv.restrictNormal_apply M σ ⟨x, hx⟩
  change (((τ ⟨x, hx⟩ : M)) : E) = σ x at h
  rw [hτ'] at h
  exact h.symm

private theorem square_fixes_splitHilbertField {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K₀ K₁ : IntermediateField F E) (p : ℕ) (σ : E ≃ₐ[K₀] E)
    (hσ : ∀ x ∈ K₁, (σ ^ 2) x = x) (P : Ideal (𝓞 E)) (hP : P.IsPrime)
    (hpP : (p : 𝓞 E) ∈ P) (hσP : σ ∈ MulAction.stabilizer (E ≃ₐ[K₀] E) P) :
    (σ ^ 2).restrictScalars F ∈ ((splitHilbertField p K₁ E).restrictScalars F).fixingSubgroup := by
  let s : E ≃ₐ[K₁] E := AlgEquiv.ofRingEquiv (f := (σ ^ 2).toRingEquiv)
    (fun x => hσ x x.2)
  have hsP : s ∈ MulAction.stabilizer (E ≃ₐ[K₁] E) P := by
    have h := Subgroup.pow_mem _ hσP 2
    rw [MulAction.mem_stabilizer_iff] at h ⊢
    exact h
  have h := fixes_splitHilbertField p s P hP hpP hsP
  rw [IntermediateField.mem_fixingSubgroup_iff] at h ⊢
  exact h

private theorem decomposition_obstruction {F E : Type*} [Field F] [Field E] [Algebra F E]
    (K₀ K₁ L : IntermediateField F E) (p : ℕ)
    (σ τ : E ≃ₐ[K₀] E)
    (hAgree : ∀ x ∈ maximalAbelianInside K₀ L, (σ ^ 2) x = (τ ^ 2) x)
    (hσ : ∀ x ∈ K₁, (σ ^ 2) x = x) (hτ : ∀ x ∈ K₁, (τ ^ 2) x = x)
    (P Q : Ideal (𝓞 E)) (hP : P.IsPrime) (hQ : Q.IsPrime)
    (hpP : (p : 𝓞 E) ∈ P) (hpQ : (p : 𝓞 E) ∈ Q)
    (hσP : σ ∈ MulAction.stabilizer (E ≃ₐ[K₀] E) P)
    (hτQ : τ ∈ MulAction.stabilizer (E ≃ₐ[K₀] E) Q)
    (x : E) (hx : x ∈ maximalAbelianInside K₁ L) (hne : (σ ^ 2) x ≠ (τ ^ 2) x) :
    (splitHilbertField p K₁ E).restrictScalars F ⊔ maximalAbelianInside K₀ L ≠
      maximalAbelianInside K₁ L := by
  let s : E ≃ₐ[F] E := (σ ^ 2).restrictScalars F
  let t : E ≃ₐ[F] E := (τ ^ 2).restrictScalars F
  have hs := square_fixes_splitHilbertField K₀ K₁ p σ hσ P hP hpP hσP
  have ht := square_fixes_splitHilbertField K₀ K₁ p τ hτ Q hQ hpQ hτQ
  have hLeft : t⁻¹ * s ∈ ((splitHilbertField p K₁ E).restrictScalars F).fixingSubgroup :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ ht) hs
  have hRight : t⁻¹ * s ∈ (maximalAbelianInside K₀ L).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    change t.symm (s y) = y
    exact (congrArg t.symm (hAgree y hy)).trans (t.symm_apply_apply y)
  intro heq
  have hjoin : t⁻¹ * s ∈ (maximalAbelianInside K₁ L).fixingSubgroup := by
    rw [← heq, IntermediateField.fixingSubgroup_sup]
    exact ⟨hLeft, hRight⟩
  rw [IntermediateField.mem_fixingSubgroup_iff] at hjoin
  have he := hjoin x hx
  apply hne
  change t.symm (s x) = x at he
  simpa [s, t] using congrArg t he

private theorem radical_mem_maximalAbelianInside {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] (K L : IntermediateField F E) (x : E) (a : K)
    (hx : x ∈ L) (hK : K ≤ L) (ha : x ^ 2 = (a : E))
    (hnot : x ∉ K) : x ∈ maximalAbelianInside K L := by
  let q : K[X] := X ^ 2 - C a
  have hq : q.Monic := monic_X_pow_sub_C a (by decide)
  have hqx : aeval x q = 0 := by
    simpa [q, IntermediateField.algebraMap_apply] using (sub_eq_zero.mpr ha)
  have hint : IsIntegral K x := ⟨q, hq, hqx⟩
  have hdeg : (minpoly K x).natDegree = 2 := by
    apply le_antisymm
    · simpa [q] using Polynomial.natDegree_le_of_dvd (minpoly.dvd K x hqx) hq.ne_zero
    · apply (minpoly.two_le_natDegree_iff hint).mpr
      rintro ⟨y, rfl⟩
      exact hnot y.2
  let M : IntermediateField K E := K⟮x⟯
  letI : IsQuadraticExtension K M := ⟨(IntermediateField.adjoin.finrank hint).trans hdeg⟩
  let L' : IntermediateField K E := IntermediateField.extendScalars hK
  have hML : M.restrictScalars F ≤ L := by
    change M ≤ L'
    exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  have hM : IsAbelianExtension K M := ⟨inferInstance,
    IsQuadraticExtension.isMulCommutative_galoisGroup K M⟩
  exact (le_sSup (show M ∈ {M : IntermediateField K E |
    M.restrictScalars F ≤ L ∧ IsAbelianExtension K M} from ⟨hML, hM⟩))
      (IntermediateField.mem_adjoin_simple_self K x)

private noncomputable def basePolynomial : ℚ[X] := X ^ 2 + C 31

private theorem basePolynomial_irreducible : Irreducible basePolynomial := by
  have hrewrite : basePolynomial = X ^ 2 - C (-31 : ℚ) := by
    simp [basePolynomial]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [hrewrite, natDegree_X_pow_sub_C]
    decide
  · intro x hx
    have he : x ^ 2 + 31 = 0 := by simpa [basePolynomial, IsRoot.def] using hx
    nlinarith [sq_nonneg x]

local instance : Fact (Irreducible basePolynomial) := ⟨basePolynomial_irreducible⟩

private abbrev BaseField := ULift.{u} (AdjoinRoot basePolynomial)

local instance : NumberField BaseField.{u} :=
  NumberField.of_ringEquiv _ _ ULift.ringEquiv.symm

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem two_dyadic_primes :
    let F := BaseField.{u}
    let Ω := AlgebraicClosure F
    ∃ (t : 𝓞 F) (P Q : Ideal (𝓞 Ω)),
      t ^ 2 - t + 8 = 0 ∧ P.IsPrime ∧ Q.IsPrime ∧
      (2 : 𝓞 Ω) ∈ P ∧ (2 : 𝓞 Ω) ∈ Q ∧
      RingOfIntegers.mapRingHom (algebraMap F Ω) t ∉ P ∧
      RingOfIntegers.mapRingHom (algebraMap F Ω) t ∈ Q ∧
      (t : F) = (1 + (ULift.up (AdjoinRoot.root basePolynomial) : F)) / 2 := by
  have hroot : (AdjoinRoot.root basePolynomial) ^ 2 + 31 = 0 := by
    have h := AdjoinRoot.eval₂_root basePolynomial
    rw [basePolynomial, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_ofNat] at h
    exact h
  let c₀ : AdjoinRoot basePolynomial →+* AdjoinRoot basePolynomial :=
    AdjoinRoot.lift (AdjoinRoot.of basePolynomial) (-AdjoinRoot.root basePolynomial) (by
      change eval₂ _ _ (X ^ 2 + C 31) = 0
      simpa [eval₂_add, eval₂_pow, eval₂_C] using hroot)
  have hc₀ : c₀ (AdjoinRoot.root basePolynomial) = -AdjoinRoot.root basePolynomial :=
    AdjoinRoot.lift_root _
  let F := BaseField.{u}
  let Ω := AlgebraicClosure F
  let c : F →+* F := ULift.ringEquiv.symm.toRingHom.comp (c₀.comp ULift.ringEquiv.toRingHom)
  let s : F := ULift.up (AdjoinRoot.root basePolynomial)
  have hs : s ^ 2 + 31 = 0 := ULift.ext _ _ hroot
  have hc : c s = -s := ULift.ext _ _ hc₀
  let t' : F := (1 + s) / 2
  have ht' : t' ^ 2 - t' + 8 = 0 := by
    dsimp [t']
    linear_combination hs / 4
  have hct : c t' = 1 - t' := by
    dsimp [t']
    rw [map_div₀, map_add, map_one, hc, map_ofNat]
    ring
  let t : 𝓞 F := ⟨t', integral_quadratic t' (-1) (-8) (by
    change t' * (t' + (-1 : F)) = -8
    linear_combination ht')⟩
  have ht : t ^ 2 - t + 8 = 0 := RingOfIntegers.ext ht'
  have hct' : RingOfIntegers.mapRingHom c t = 1 - t := RingOfIntegers.ext hct
  have hnd : ¬ (2 : 𝓞 F) ∣ t := by
    rintro ⟨d, hd⟩
    have hd' : t' = 2 * (d : F) := congrArg (fun v : 𝓞 F => (v : F)) hd
    have hcd : 1 - t' = 2 * c (d : F) := by
      rw [← hct, hd', map_mul, map_ofNat]
    have he : (d : F) + c (d : F) = algebraMap ℚ F (1 / 2) := by
      have hmap : algebraMap ℚ F (1 / 2) = 1 / 2 := by simp
      rw [hmap]
      linear_combination -(hd' + hcd) / 2
    have hi : IsIntegral ℤ (algebraMap ℚ F (1 / 2)) :=
      he ▸ d.2.add (map_isIntegral_int c d.2)
    have hi' := (isIntegral_algebraMap_iff (algebraMap ℚ F).injective).mp hi
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
    change (z : ℚ) = 1 / 2 at hz
    have := congrArg Rat.den hz
    norm_num at this
  have hnd' : ¬ (2 : 𝓞 F) ∣ (1 - t) := by
    intro h
    have he := map_dvd (RingOfIntegers.mapRingHom c) h
    apply hnd
    simpa only [map_ofNat, map_sub, map_one, hct', sub_sub_cancel] using he
  have hp (v : 𝓞 F) (hv : v * (1 - v) = 8) (hvd : ¬ (2 : 𝓞 F) ∣ (1 - v)) :
      ∃ P : Ideal (𝓞 Ω), P.IsPrime ∧ (2 : 𝓞 Ω) ∈ P ∧
        RingOfIntegers.mapRingHom (algebraMap F Ω) v ∈ P := by
    let I : Ideal (𝓞 F) := Ideal.span {2, v}
    have hI : I ≠ ⊤ := by
      intro heq
      have hmem : (1 : 𝓞 F) ∈ I := heq ▸ Submodule.mem_top
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
      refine hvd ⟨a * (1 - v) + 4 * b, ?_⟩
      linear_combination -(1 - v) * hab + b * hv
    obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal I hI
    letI : J.IsPrime := hJ.isPrime
    obtain ⟨P, hP, hPJ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := 𝓞 Ω) J (by simp [RingOfIntegers.ker_algebraMap_eq_bot])
    have hh (y : 𝓞 F) (hy : y ∈ I) : algebraMap (𝓞 F) (𝓞 Ω) y ∈ P := by
      change y ∈ P.comap _
      rw [hPJ]
      exact hIJ hy
    refine ⟨P, hP, ?_, hh v (Ideal.subset_span (by simp))⟩
    simpa only [map_ofNat] using hh 2 (Ideal.subset_span (by simp))
  obtain ⟨P, hP, h2P, htP⟩ := hp (1 - t) (by linear_combination -ht)
    (by simpa only [sub_sub_cancel] using hnd)
  obtain ⟨Q, hQ, h2Q, htQ⟩ := hp t (by linear_combination -ht) hnd'
  refine ⟨t, P, Q, ht, hP, hQ, h2P, h2Q, ?_, htQ, rfl⟩
  intro htP'
  have h := P.add_mem htP htP'
  rw [← map_add, sub_add_cancel, map_one] at h
  exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)


open Topology Filter

private theorem four_dvd_two_pow (n : ℕ) : 4 ∣ 2 ^ (n + 2) := by
  exact pow_dvd_pow 2 (show 2 ≤ n + 2 by omega)

private abbrev FiniteUnits (n : ℕ) :=
  (ZMod.unitsMap (four_dvd_two_pow n)).ker

private noncomputable def five (n : ℕ) : FiniteUnits n := by
  let h : Nat.Coprime 5 (2 ^ (n + 2)) := (by decide : Nat.Coprime 5 2).pow_right _
  refine ⟨ZMod.unitOfCoprime 5 h, Units.ext ?_⟩
  change ZMod.castHom (four_dvd_two_pow n) (ZMod 4) (↑(ZMod.unitOfCoprime 5 h)) = 1
  rw [ZMod.coe_unitOfCoprime, map_natCast]
  decide

private theorem order_five (n : ℕ) : orderOf (five n) = 2 ^ n := by
  rw [← orderOf_injective ((FiniteUnits n).subtype) Subtype.val_injective (five n)]
  change orderOf (five n).1 = _
  rw [← orderOf_injective (Units.coeHom (ZMod (2 ^ (n + 2)))) Units.val_injective (five n).1]
  exact ZMod.orderOf_five n

private theorem card_finiteUnits (n : ℕ) : Nat.card (FiniteUnits n) = 2 ^ n := by
  let f := ZMod.unitsMap (four_dvd_two_pow n)
  have h := f.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (ZMod.unitsMap_surjective _),
    Nat.card_congr Subgroup.topEquiv.toEquiv] at h
  simp only [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow_succ Nat.prime_two, Nat.reduceSub, mul_one] at h
  have h4 : Nat.totient 4 = 2 := by decide
  simp only [h4] at h
  rw [Nat.card_eq_fintype_card]
  exact Nat.mul_right_cancel (by decide : 0 < 2) (h.trans (pow_succ _ _))

private noncomputable def finiteEquiv (n : ℕ) : Multiplicative (ZMod (2 ^ n)) ≃* FiniteUnits n := by
  apply zmodMulEquivOfGenerator (g := five n)
  · intro x
    have he : Subgroup.zpowers (five n) = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, order_five, card_finiteUnits]
    rw [he]
    exact Subgroup.mem_top x
  · exact card_finiteUnits n


private theorem units_four_cases (x : (ZMod 4)ˣ) : x = 1 ∨ x = -1 := by
  have h : ∀ y : ZMod 4, IsUnit y → y = 1 ∨ y = -1 := by decide
  rcases h x x.isUnit with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext h)

private noncomputable def principalUnit (n : ℕ) :
    (ZMod (2 ^ (n + 2)))ˣ →* FiniteUnits n := by
  let r := ZMod.unitsMap (four_dvd_two_pow n)
  have r_neg (u : (ZMod (2 ^ (n + 2)))ˣ) : r (-u) = -r u := by
    apply Units.ext
    exact map_neg (ZMod.castHom (four_dvd_two_pow n) (ZMod 4)) (u : ZMod (2 ^ (n + 2)))
  refine
    { toFun := fun u => if h : r u = 1 then ⟨u, h⟩ else
        ⟨-u, by rw [MonoidHom.mem_ker, r_neg, (units_four_cases (r u)).resolve_left h, neg_neg]⟩
      map_one' := by
        apply Subtype.ext
        split_ifs with h
        · rfl
        · exact (h (map_one r)).elim
      map_mul' := fun x y => by
        apply Subtype.ext
        rcases units_four_cases (r x) with hx | hx <;>
          rcases units_four_cases (r y) with hy | hy <;>
          simp [map_mul, hx, hy, show (-1 : (ZMod 4)ˣ) ≠ 1 by decide] }

private theorem two_mod_dvd {m n : ℕ} (h : m ≤ n) : 2 ^ m ∣ 2 ^ n :=
  pow_dvd_pow 2 h

private noncomputable def finiteUnitsReduce {m n : ℕ} (h : m ≤ n) :
    FiniteUnits n →* FiniteUnits m := by
  let r := ZMod.unitsMap (two_mod_dvd (Nat.add_le_add_right h 2))
  refine (r.comp (FiniteUnits n).subtype).codRestrict _ ?_
  intro u
  have hcomp : (ZMod.unitsMap (four_dvd_two_pow m)).comp r =
      ZMod.unitsMap (four_dvd_two_pow n) := by
    ext x
    change (_ : ZMod 4) = _
    exact DFunLike.congr_fun (Subsingleton.elim
      ((ZMod.castHom (four_dvd_two_pow m) (ZMod 4)).comp (ZMod.castHom
        (two_mod_dvd (Nat.add_le_add_right h 2)) (ZMod (2 ^ (m + 2)))))
      (ZMod.castHom (four_dvd_two_pow n) (ZMod 4))) (x : ZMod (2 ^ (n + 2)))
  exact congrArg (fun f : (ZMod (2 ^ (n + 2)))ˣ →* (ZMod 4)ˣ => f u.1) hcomp |>.trans u.2

private theorem reduce_five {m n : ℕ} (h : m ≤ n) :
    finiteUnitsReduce h (five n) = five m := by
  apply Subtype.ext
  apply Units.ext
  simp only [finiteUnitsReduce, MonoidHom.codRestrict_apply, MonoidHom.comp_apply,
    Subgroup.subtype_apply, ZMod.unitsMap, Units.coe_map]
  unfold five
  simp only [ZMod.coe_unitOfCoprime]
  exact map_natCast (ZMod.castHom (two_mod_dvd (Nat.add_le_add_right h 2)) _) 5

private theorem finiteEquiv_intCast (n : ℕ) (i : ℤ) :
    finiteEquiv n (Multiplicative.ofAdd (i : ZMod (2 ^ n))) = five n ^ i := by
  unfold finiteEquiv
  exact zmodMulEquivOfGenerator_apply_ofAdd_intCast _ _ _

private theorem finiteEquiv_reduce {m n : ℕ} (h : m ≤ n) (x : ZMod (2 ^ n)) :
    finiteUnitsReduce h (finiteEquiv n (Multiplicative.ofAdd x)) =
      finiteEquiv m (Multiplicative.ofAdd (ZMod.castHom (two_mod_dvd h) _ x)) := by
  obtain ⟨i, rfl⟩ := ZMod.intCast_surjective x
  change finiteUnitsReduce h (finiteEquiv n (Multiplicative.ofAdd (i : ZMod (2 ^ n)))) = _
  have hi := map_intCast (ZMod.castHom (two_mod_dvd h) (ZMod (2 ^ m))) i
  rw [hi, finiteEquiv_intCast, finiteEquiv_intCast, map_zpow, reduce_five]

private noncomputable def unitsReduce {m n : ℕ} (h : m ≤ n) :
    (ZMod (2 ^ n))ˣ →* (ZMod (2 ^ m))ˣ :=
  ZMod.unitsMap (two_mod_dvd h)

private theorem unitsReduce_compat {l m n : ℕ} (h₁ : l ≤ m) (h₂ : m ≤ n) :
    (unitsReduce h₁).comp (unitsReduce h₂) = unitsReduce (h₁.trans h₂) := by
  ext x
  exact DFunLike.congr_fun (Subsingleton.elim
    ((ZMod.castHom (two_mod_dvd h₁) (ZMod (2 ^ l))).comp
      (ZMod.castHom (two_mod_dvd h₂) (ZMod (2 ^ m))))
    (ZMod.castHom (two_mod_dvd (h₁.trans h₂)) (ZMod (2 ^ l)))) (x : ZMod (2 ^ n))

private theorem principalUnit_compat {m n : ℕ} (h : m ≤ n) (x : (ZMod (2 ^ (n + 2)))ˣ) :
    finiteUnitsReduce h (principalUnit n x) =
      principalUnit m (unitsReduce (Nat.add_le_add_right h 2) x) := by
  have hc : (ZMod.unitsMap (four_dvd_two_pow m)).comp (unitsReduce (Nat.add_le_add_right h 2)) =
      ZMod.unitsMap (four_dvd_two_pow n) := unitsReduce_compat (l := 2) (by omega) (by omega)
  apply Subtype.ext
  simp only [principalUnit, MonoidHom.coe_mk, OneHom.coe_mk]
  have he := congrArg (fun f : (ZMod (2 ^ (n + 2)))ˣ →* (ZMod 4)ˣ => f x) hc
  change (ZMod.unitsMap (four_dvd_two_pow m)) (unitsReduce _ x) =
    (ZMod.unitsMap (four_dvd_two_pow n)) x at he
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ (he.trans h₁)).elim
  · exact (h₁ (he.symm.trans h₂)).elim
  · apply Units.ext
    change (ZMod.castHom (two_mod_dvd (Nat.add_le_add_right h 2)) (ZMod (2 ^ (m + 2)))) (-(x : ZMod (2 ^ (n + 2)))) =
      -((ZMod.castHom (two_mod_dvd (Nat.add_le_add_right h 2)) (ZMod (2 ^ (m + 2)))) (x : ZMod (2 ^ (n + 2))))
    exact map_neg _ _

private noncomputable def finiteLog (n : ℕ) :
    ℤ_[2]ˣ →* Multiplicative (ZMod (2 ^ n)) :=
  ((finiteEquiv n).symm.toMonoidHom.comp (principalUnit n)).comp
    (Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom)

private theorem finiteLog_compat {m n : ℕ} (h : m ≤ n) (x : ℤ_[2]ˣ) :
    ZMod.castHom (two_mod_dvd h) (ZMod (2 ^ m)) (finiteLog n x).toAdd =
      (finiteLog m x).toAdd := by
  change Multiplicative.ofAdd _ = finiteLog m x
  apply (finiteEquiv m).injective
  refine (finiteEquiv_reduce h (finiteLog n x).toAdd).symm.trans ?_
  have hu : unitsReduce (Nat.add_le_add_right h 2)
        (Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom x) =
      Units.map (PadicInt.toZModPow (m + 2)).toMonoidHom x := by
    apply Units.ext
    exact PadicInt.cast_toZModPow _ _ (Nat.add_le_add_right h 2) _
  have hn (k : ℕ) : finiteEquiv k (finiteLog k x) =
      principalUnit k (Units.map (PadicInt.toZModPow (k + 2)).toMonoidHom x) :=
    (finiteEquiv k).apply_symm_apply _
  change finiteUnitsReduce h (finiteEquiv n (finiteLog n x)) = finiteEquiv m (finiteLog m x)
  rw [hn, principalUnit_compat, hu, hn]

private theorem log_compatible_int (x : ℤ_[2]ˣ) (n : ℕ) :
    (2 : ℤ) ^ n ∣ ((finiteLog (n + 1) x).toAdd.val : ℤ) - (finiteLog n x).toAdd.val := by
  have hc := finiteLog_compat (Nat.le_succ n) x
  have hd : ((2 ^ n : ℕ) : ℤ) ∣
      ((finiteLog (n + 1) x).toAdd.val : ℤ) - (finiteLog n x).toAdd.val := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 ^ n)).mp
    rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hc]
    exact ((ZMod.cast_natCast (two_mod_dvd (Nat.le_succ n)) _).symm.trans
      (congrArg (ZMod.castHom (two_mod_dvd (Nat.le_succ n)) (ZMod (2 ^ n)))
        (ZMod.natCast_zmod_val _))).symm
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hd

private noncomputable def padicUnitLogValue (x : ℤ_[2]ˣ) : ℤ_[2] :=
  PadicInt.ofIntSeq (fun n => ((finiteLog n x).toAdd.val : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ 2 (log_compatible_int x))

private theorem padicUnitLogValue_spec (x : ℤ_[2]ˣ) (n : ℕ) :
    PadicInt.toZModPow n (padicUnitLogValue x) = (finiteLog n x).toAdd := by
  unfold padicUnitLogValue
  exact (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ 2 (log_compatible_int x) n).trans
    (by simp)

private noncomputable def padicUnitLog : ℤ_[2]ˣ →* Multiplicative ℤ_[2] where
  toFun x := Multiplicative.ofAdd (padicUnitLogValue x)
  map_one' := by
    change Multiplicative.ofAdd (padicUnitLogValue 1) = Multiplicative.ofAdd 0
    congr 1
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [padicUnitLogValue_spec, map_zero, map_one]
    rfl
  map_mul' x y := by
    change Multiplicative.ofAdd (padicUnitLogValue (x * y)) =
      Multiplicative.ofAdd (padicUnitLogValue x + padicUnitLogValue y)
    congr 1
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [map_add, padicUnitLogValue_spec, padicUnitLogValue_spec, padicUnitLogValue_spec, map_mul]
    rfl

private theorem padicUnitLog_spec (x : ℤ_[2]ˣ) (n : ℕ) :
    PadicInt.toZModPow n (padicUnitLog x).toAdd = (finiteLog n x).toAdd :=
  padicUnitLogValue_spec x n

private theorem continuous_padicUnitLog : Continuous padicUnitLog := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one, Filter.tendsto_def]
  intro U hU
  change U ∈ 𝓝 (0 : ℤ_[2]) at hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt 2 hε
  have hpre : {x : ℤ_[2]ˣ | (↑x : ℤ_[2]) ∈ Metric.ball 1 ((2 : ℝ) ^ (-(↑(n + 2) : ℤ)))} ∈ 𝓝 1 := by
    apply Continuous.tendsto Units.continuous_val
    exact Metric.ball_mem_nhds _ (by positivity)
  apply Filter.mem_of_superset hpre
  intro x hx
  have hz : (↑x : ℤ_[2]).toZModPow (n + 2) = 1 := by
    change dist (↑x : ℤ_[2]) 1 < (2 : ℝ) ^ (-(↑(n + 2) : ℤ)) at hx
    rw [dist_eq_norm] at hx
    have hbound : ‖(↑x : ℤ_[2]) - 1‖ ≤ ((2 : ℕ) : ℝ) ^ (-(↑(n + 2) : ℤ)) := hx.le
    rwa [PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) (n := n + 2), ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hbound
  have hfin : Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom x = 1 := Units.ext hz
  apply hball
  change dist (padicUnitLog x).toAdd (0 : ℤ_[2]) < ε
  rw [dist_zero_right]
  apply lt_of_le_of_lt _ hn
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    padicUnitLog_spec]
  change ((finiteEquiv n).symm
    (principalUnit n (Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom x))).toAdd = 0
  rw [hfin, map_one, map_one]
  rfl

private noncomputable def cyclotomicLog (K E : Type*) [Field K] [Field E] [Algebra K E] :
    (E ≃ₐ[K] E) →* Multiplicative ℤ_[2] :=
  padicUnitLog.comp ((cyclotomicCharacter E 2).comp (MulSemiringAction.toRingAut _ E))

private theorem continuous_cyclotomicLog (K E : Type*) [Field K] [Field E] [Algebra K E] :
    Continuous (cyclotomicLog K E) :=
  continuous_padicUnitLog.comp (cyclotomicCharacter.continuous 2 K E)

private theorem principalUnit_choice (n : ℕ) (x : (ZMod (2 ^ (n + 2)))ˣ) :
    (principalUnit n x).1 = x ∨ (principalUnit n x).1 = -x := by
  simp only [principalUnit, MonoidHom.coe_mk, OneHom.coe_mk]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem finiteEquiv_zero : finiteEquiv 2 (Multiplicative.ofAdd (0 : ZMod 4)) = 1 :=
  map_one _

private theorem finiteEquiv_two :
    finiteEquiv 2 (Multiplicative.ofAdd (2 : ZMod 4)) = five 2 ^ (2 : ℕ) := by
  have he := finiteEquiv_intCast 2 2
  exact he

private theorem cyclotomicLog_exponent_zero (x : ℤ_[2]ˣ)
    (hx : (padicUnitLog x).toAdd.toZModPow 2 = 0) :
    ((x : ℤ_[2]).toZModPow 4).val = 1 ∨ ((x : ℤ_[2]).toZModPow 4).val = 15 := by
  let x' := Units.map (PadicInt.toZModPow 4).toMonoidHom x
  have h := principalUnit_choice 2 x'
  rw [padicUnitLog_spec] at hx
  have hzero : principalUnit 2 x' = 1 := by
    have he : finiteEquiv 2 (finiteLog 2 x) = principalUnit 2 x' :=
      (finiteEquiv 2).apply_symm_apply _
    rw [← he, ← finiteEquiv_zero]
    exact congrArg (fun a : ZMod 4 => finiteEquiv 2 (Multiplicative.ofAdd a)) hx
  rcases h with h | h
  · left
    have he : (1 : ZMod 16) = (x : ℤ_[2]).toZModPow 4 :=
      congrArg Units.val (hzero ▸ h)
    rw [← he]
    decide
  · right
    have he : (1 : ZMod 16) = -((x : ℤ_[2]).toZModPow 4) :=
      congrArg Units.val (hzero ▸ h)
    rw [← neg_eq_iff_eq_neg, eq_comm] at he
    rw [he]
    decide

private theorem cyclotomicLog_exponent_two (x : ℤ_[2]ˣ)
    (hx : (padicUnitLog x).toAdd.toZModPow 2 = 2) :
    ((x : ℤ_[2]).toZModPow 4).val = 9 ∨ ((x : ℤ_[2]).toZModPow 4).val = 7 := by
  let x' := Units.map (PadicInt.toZModPow 4).toMonoidHom x
  have h := principalUnit_choice 2 x'
  rw [padicUnitLog_spec] at hx
  have htwo : principalUnit 2 x' = five 2 ^ (2 : ℕ) := by
    have he : finiteEquiv 2 (finiteLog 2 x) = principalUnit 2 x' :=
      (finiteEquiv 2).apply_symm_apply _
    rw [← he, ← finiteEquiv_two]
    exact congrArg (fun a : ZMod 4 => finiteEquiv 2 (Multiplicative.ofAdd a)) hx
  have hfive : ((five 2 : FiniteUnits 2).1 : ZMod 16) = 5 := rfl
  rcases h with h | h
  · left
    have he : (5 : ZMod 16) ^ 2 = (x : ℤ_[2]).toZModPow 4 := by
      have hh := congrArg Units.val (htwo ▸ h)
      rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, hfive] at hh
      exact hh
    rw [← he]
    decide
  · right
    have he : (5 : ZMod 16) ^ 2 = -((x : ℤ_[2]).toZModPow 4) := by
      have hh := congrArg Units.val (htwo ▸ h)
      rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val, hfive] at hh
      exact hh
    rw [← neg_eq_iff_eq_neg, eq_comm] at he
    rw [he]
    decide

private theorem zeta_pow_eight {E : Type*} [Field E] {z : E} (hz : IsPrimitiveRoot z 16) :
    z ^ 8 = -1 := by
  have hs : (z ^ 8) ^ 2 = 1 := by rw [← pow_mul]; exact hz.pow_eq_one
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans (one_pow 2).symm) with he | he
  · have hd := hz.dvd_of_pow_eq_one 8 he
    norm_num at hd
  · exact he

private theorem cyclotomicLog_on_real_root {F E : Type*} [Field F] [Field E] [Algebra F E]
    [∀ n, HasEnoughRootsOfUnity E (2 ^ n)] {z : E} (hz : IsPrimitiveRoot z 16)
    (σ : E ≃ₐ[F] E) :
    let w := z + z⁻¹
    ((cyclotomicLog F E σ).toAdd.toZModPow 2 = 0 → σ w = w) ∧
    ((cyclotomicLog F E σ).toAdd.toZModPow 2 = 2 → σ w = -w) := by
  let u := cyclotomicCharacter E 2 σ.toRingEquiv
  have hσz : σ z = z ^ ((u : ℤ_[2]).toZModPow 4).val :=
    cyclotomicCharacter.spec 2 (n := 4) σ.toRingEquiv z hz.pow_eq_one
  have hz0 : z ≠ 0 := hz.ne_zero (by decide)
  have hz8 := zeta_pow_eight hz
  have hz15 : z ^ 15 = z⁻¹ := by
    apply (mul_left_injective₀ hz0)
    change z ^ 15 * z = z⁻¹ * z
    rw [← pow_succ, inv_mul_cancel₀ hz0]
    exact hz.pow_eq_one
  have hz9 : z ^ 9 = -z := by rw [pow_succ, hz8, neg_one_mul]
  have hz7 : z ^ 7 = -z⁻¹ := by
    apply (mul_right_injective₀ hz0)
    change z * z ^ 7 = z * (-z⁻¹)
    rw [mul_comm z (z ^ 7), ← pow_succ, hz8, mul_neg, mul_inv_cancel₀ hz0]
  have hbase (w' : E) (hw' : σ z = w') : σ (z + z⁻¹) = w' + w'⁻¹ := by
    rw [map_add, map_inv₀, hw']
  constructor
  · intro h0
    change (padicUnitLog u).toAdd.toZModPow 2 = 0 at h0
    rcases cyclotomicLog_exponent_zero u h0 with h | h
    · rw [h] at hσz
      rw [hbase _ (hσz.trans (pow_one z))]
    · rw [h, hz15] at hσz
      rw [hbase _ hσz, inv_inv, add_comm]
  · intro h2
    change (padicUnitLog u).toAdd.toZModPow 2 = 2 at h2
    rcases cyclotomicLog_exponent_two u h2 with h | h
    · rw [h, hz9] at hσz
      rw [hbase _ hσz, inv_neg, neg_add]
    · rw [h, hz7] at hσz
      rw [hbase _ hσz, inv_neg, inv_inv, add_comm (-z⁻¹) (-z), neg_add]

private theorem cyclotomicLog_first_radicals {F E : Type*} [Field F] [Field E] [Algebra F E]
    [∀ n, HasEnoughRootsOfUnity E (2 ^ n)] {z : E} (hz : IsPrimitiveRoot z 16) :
    let w := z + z⁻¹
    let a := 2 - w ^ 2
    a ^ 2 - 2 = 0 ∧
    (∀ σ : E ≃ₐ[F] E, (cyclotomicLog F E σ).toAdd.toZModPow 1 = 0 → σ a = a) ∧
    (∀ σ : E ≃ₐ[F] E, cyclotomicLog F E σ = 1 → σ w = w) ∧
    ∀ σ : E ≃ₐ[F] E, (cyclotomicLog F E σ).toAdd = 1 → (σ ^ 2) w = -w := by
  let w := z + z⁻¹
  let a := 2 - w ^ 2
  change a ^ 2 - 2 = 0 ∧ _
  have hsq : a ^ 2 - 2 = z ^ 4 + (z⁻¹) ^ 4 := by
    dsimp [a, w]
    have hz' := mul_inv_cancel₀ (hz.ne_zero (by decide))
    linear_combination (6 * (z * z⁻¹) - 2 + 4 * z ^ 2 + 4 * (z⁻¹) ^ 2) * hz'
  have hzero : z ^ 4 + (z⁻¹) ^ 4 = 0 := by
    have hz0 : z ≠ 0 := hz.ne_zero (by decide)
    apply (mul_right_injective₀ (pow_ne_zero 4 hz0))
    change z ^ 4 * (z ^ 4 + (z⁻¹) ^ 4) = z ^ 4 * 0
    rw [mul_add, ← pow_add, ← mul_pow, mul_inv_cancel₀ hz0]
    norm_num [zeta_pow_eight hz]
  refine ⟨hsq.trans hzero, ?_, ?_, ?_⟩
  · intro σ hσ
    have hh : ZMod.cast ((cyclotomicLog F E σ).toAdd.toZModPow 2) = (0 : ZMod 2) :=
      (PadicInt.cast_toZModPow 1 2 (by decide) _).trans hσ
    have hcases : ∀ x : ZMod 4, (ZMod.cast x : ZMod 2) = 0 → x = 0 ∨ x = 2 := by decide
    have he := cyclotomicLog_on_real_root hz σ
    rcases hcases _ hh with h | h
    · change σ (2 - w ^ 2) = _
      rw [map_sub, map_ofNat, map_pow, he.1 h]
    · change σ (2 - w ^ 2) = _
      rw [map_sub, map_ofNat, map_pow, he.2 h, neg_sq]
  · intro σ hσ
    apply (cyclotomicLog_on_real_root hz σ).1
    rw [hσ]
    exact map_zero _
  · intro σ hσ
    apply (cyclotomicLog_on_real_root hz (σ ^ 2)).2
    change PadicInt.toZModPow (p := 2) 2 _ = (2 : ZMod 4)
    rw [map_pow]
    change PadicInt.toZModPow (p := 2) 2 ((2 : ℕ) • (cyclotomicLog F E σ).toAdd) = _
    rw [hσ, nsmul_eq_mul, mul_one, map_natCast]
    rfl

private theorem restrict_mem_inertia {K E : Type*} [Field K] [Field E]
    [Algebra K E] (M : Type*) [Field M] [Algebra K M] [Algebra M E] [IsScalarTower K M E] [Normal K M]
    (P : Ideal (𝓞 E)) (s : E ≃ₐ[K] E)
    (hs : s ∈ P.inertia (E ≃ₐ[K] E)) :
    s.restrictNormal M ∈ (P.under (𝓞 M)).inertia (M ≃ₐ[K] M) := by
  intro x
  change algebraMap (𝓞 M) (𝓞 E) (s.restrictNormal M • x - x) ∈ P
  rw [map_sub]
  have he : algebraMap (𝓞 M) (𝓞 E) (s.restrictNormal M • x) =
      s • algebraMap (𝓞 M) (𝓞 E) x := by
    apply RingOfIntegers.ext
    exact s.restrictNormal_commutes M (x : M)
  rw [he]
  exact hs _

private theorem tower_ker {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (χ : (E ≃ₐ[F] E) →* Multiplicative ℤ_[2]) (hχ : Continuous χ) :
    (AlgEquiv.restrictNormalHom (F := F) (K₁ := E) (fixedField χ.ker)).ker = χ.ker := by
  rw [(fixedField χ.ker).restrictNormalHom_ker]
  let H : ClosedSubgroup (E ≃ₐ[F] E) := ⟨χ.ker, isClosed_singleton.preimage hχ⟩
  exact InfiniteGalois.fixingSubgroup_fixedField H

private noncomputable def towerMulEquiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (χ : (E ≃ₐ[F] E) →* Multiplicative ℤ_[2])
    (hχ : Continuous χ) (hs : Function.Surjective χ) :
    ((fixedField χ.ker) ≃ₐ[F] (fixedField χ.ker)) ≃* Multiplicative ℤ_[2] :=
  (QuotientGroup.liftEquiv χ.ker (AlgEquiv.restrictNormalHom_surjective E)
    (tower_ker χ hχ).symm).symm.trans (QuotientGroup.liftEquiv χ.ker hs rfl)

private theorem towerMulEquiv_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (χ : (E ≃ₐ[F] E) →* Multiplicative ℤ_[2])
    (hχ : Continuous χ) (hs : Function.Surjective χ) (s : E ≃ₐ[F] E) :
    towerMulEquiv χ hχ hs (s.restrictNormal (fixedField χ.ker)) = χ s := by
  let f := QuotientGroup.liftEquiv χ.ker (AlgEquiv.restrictNormalHom_surjective E)
    (tower_ker χ hχ).symm
  change (QuotientGroup.liftEquiv χ.ker hs rfl)
    (f.symm (f (QuotientGroup.mk' χ.ker s))) = χ s
  rw [f.symm_apply_apply]
  rfl

private noncomputable def towerEquiv {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (χ : (E ≃ₐ[F] E) →* Multiplicative ℤ_[2])
    (hχ : Continuous χ) (hs : Function.Surjective χ) :
    ((fixedField χ.ker) ≃ₐ[F] (fixedField χ.ker)) ≃ₜ* Multiplicative ℤ_[2] := by
  let M := fixedField χ.ker
  let e := towerMulEquiv χ hχ hs
  have hc : Continuous e := by
    have hq := IsQuotientMap.of_surjective_continuous
      (AlgEquiv.restrictNormalHom_surjective E (F := F) (K₁ := M))
      (InfiniteGalois.restrictNormalHom_continuous M)
    rw [hq.continuous_iff]
    exact hχ.congr (fun s => (towerMulEquiv_apply χ hχ hs s).symm)
  refine { toMulEquiv := e, continuous_toFun := hc, continuous_invFun := ?_ }
  rw [(IsQuotientMap.of_surjective_continuous e.surjective hc).continuous_iff]
  exact continuous_id.congr (fun s => (e.symm_apply_apply s).symm)

private theorem towerEquiv_apply {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (χ : (E ≃ₐ[F] E) →* Multiplicative ℤ_[2])
    (hχ : Continuous χ) (hs : Function.Surjective χ) (s : E ≃ₐ[F] E) :
    towerEquiv χ hχ hs (s.restrictNormal (fixedField χ.ker)) = χ s :=
  towerMulEquiv_apply χ hχ hs s

private theorem tower_totallyRamified {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] [CharZero F] (χ : (E ≃ₐ[F] E) →* Multiplicative ℤ_[2])
    (hχ : Continuous χ) (hs : Function.Surjective χ)
    (hI : ∀ (Q : Ideal (𝓞 E)), Q.IsPrime → (2 : 𝓞 E) ∈ Q →
      Function.Surjective (χ ∘ (Q.inertia (E ≃ₐ[F] E)).subtype))
    (m : ℕ) :
    TotallyRamifiedAbove 2 (layer 2 (towerEquiv χ hχ hs) m) (fixedField χ.ker) := by
  let M := fixedField χ.ker
  let K := layer 2 (towerEquiv χ hχ hs) m
  intro P hP htwo
  letI := hP
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := 𝓞 E) P (by simp [RingOfIntegers.ker_algebraMap_eq_bot])
  have h2Q : (2 : 𝓞 E) ∈ Q := by
    rw [← map_ofNat (algebraMap (𝓞 M) (𝓞 E))]
    exact show (2 : 𝓞 M) ∈ Q.comap _ from hQP ▸ htwo
  rw [_root_.eq_top_iff]
  intro a ha
  let b : M ≃ₐ[F] M := a.restrictScalars F
  obtain ⟨s, hsb⟩ := hI Q hQ h2Q (towerEquiv χ hχ hs b)
  have he : (s.1 : E ≃ₐ[F] E).restrictNormal M = b := by
    apply (towerEquiv χ hχ hs).injective
    rw [towerEquiv_apply]
    exact hsb
  have ht := restrict_mem_inertia M Q s.1 s.2
  change _ ∈ (Q.comap _).inertia _ at ht
  rw [he, hQP] at ht
  exact ht

private theorem auto_preserves_layer {F E : Type*} [Field F] [Field E] [Algebra F E]
    (γ : (E ≃ₐ[F] E) ≃ₜ* Multiplicative ℤ_[2]) (s : E ≃ₐ[F] E) (n : ℕ)
    (hs : (γ s).toAdd.toZModPow n = 0) :
    ∀ x ∈ layer 2 γ n, s x = x := by
  have hmem : s ∈ (((Ideal.span {((2 : ℤ_[2]) ^ n)}).toAddSubgroup.toSubgroup).comap
      γ.toMulEquiv.toMonoidHom) := by
    change (γ s).toAdd ∈ Ideal.span {((2 : ℤ_[2]) ^ n)}
    change (γ s).toAdd ∈ Ideal.span {((↑(2 : ℕ) : ℤ_[2]) ^ n)}
    rw [← PadicInt.ker_toZModPow (p := 2) n, RingHom.mem_ker]
    exact hs
  intro x hx
  exact (IntermediateField.mem_fixedField_iff _ x).mp hx s hmem

private theorem zero_layer {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E]
    (γ : (E ≃ₐ[F] E) ≃ₜ* Multiplicative ℤ_[2]) : layer 2 γ 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  refine (InfiniteGalois.mem_bot_iff_fixed x).mpr fun s => ?_
  apply auto_preserves_layer γ s 0 _ x hx
  change (_ : ZMod 1) = _
  exact Subsingleton.elim _ _

private theorem tower_layer_fixed {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (χ : (E ≃ₐ[F] E) →* Multiplicative ℤ_[2])
    (hχ : Continuous χ) (hs : Function.Surjective χ) (s : E ≃ₐ[F] E) (n : ℕ)
    (hn : (χ s).toAdd.toZModPow n = 0) :
    ∀ x ∈ lift (layer 2 (towerEquiv χ hχ hs) n), s x = x := by
  intro x hx
  let M := fixedField χ.ker
  let y : M := ⟨x, lift_le _ hx⟩
  have hy : y ∈ layer 2 (towerEquiv χ hχ hs) n := (IntermediateField.mem_lift y).1 hx
  have hχs : (towerEquiv χ hχ hs (s.restrictNormal M)).toAdd.toZModPow n = 0 := by
    rw [towerEquiv_apply]
    exact hn
  have he := auto_preserves_layer (towerEquiv χ hχ hs) (s.restrictNormal M) n hχs y hy
  exact (s.restrictNormal_commutes M y).symm.trans (congrArg Subtype.val he)

private theorem inertia_isClosed {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (P : Ideal (𝓞 E)) :
    IsClosed (P.inertia (E ≃ₐ[F] E) : Set (E ≃ₐ[F] E)) := by
  letI : TopologicalSpace (𝓞 E) := ⊥
  letI : DiscreteTopology (𝓞 E) := ⟨rfl⟩
  letI : ContinuousSMul (E ≃ₐ[F] E) (𝓞 E) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    let M : IntermediateField F E := F⟮(x : E)⟯
    letI : FiniteDimensional F M := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := F) (x : E))
    have h : M.fixingSubgroup ≤ MulAction.stabilizer (E ≃ₐ[F] E) x := by
      intro σ hσ
      rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
      exact RingOfIntegers.ext (hσ _ (mem_adjoin_simple_self F (x : E)))
    exact Subgroup.isOpen_mono h M.fixingSubgroup_isOpen
  have hi : (P.inertia (E ≃ₐ[F] E) : Set (E ≃ₐ[F] E)) =
      ⋂ x : 𝓞 E, {g : E ≃ₐ[F] E | g • x - x ∈ P} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [hi]
  refine isClosed_iInter fun x => ?_
  exact (isClosed_discrete {z : 𝓞 E | z - x ∈ P}).preimage
    (continuous_id.smul continuous_const)

private theorem inertia_padic_surjective {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (χ : (E ≃ₐ[F] E) →* Multiplicative ℤ_[2]) (hχ : Continuous χ)
    (P : Ideal (𝓞 E))
    (hfin : ∀ n : ℕ, ∀ z : ZMod (2 ^ n), ∃ σ ∈ P.inertia (E ≃ₐ[F] E),
      (χ σ).toAdd.toZModPow n = z) :
    Function.Surjective (χ ∘ (P.inertia (E ≃ₐ[F] E)).subtype) := by
  intro x
  let U : Set ℤ_[2] := (fun σ => (χ σ).toAdd) '' (P.inertia (E ≃ₐ[F] E) : Set _)
  have hCl : IsClosed U := ((inertia_isClosed P).isCompact.image hχ).isClosed
  have hm : x.toAdd ∈ closure U := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt 2 hε
    obtain ⟨σ, hσ, hσn⟩ := hfin n (x.toAdd.toZModPow n)
    refine ⟨(χ σ).toAdd, ⟨σ, hσ, rfl⟩, ?_⟩
    rw [dist_comm, dist_eq_norm]
    apply lt_of_le_of_lt _ hn
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, hσn, sub_self]
  rw [hCl.closure_eq] at hm
  obtain ⟨s, hs, he⟩ := hm
  exact ⟨⟨s, hs⟩, he⟩

private theorem tower_mem_layer {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (χ : (E ≃ₐ[F] E) →* Multiplicative ℤ_[2])
    (hχ : Continuous χ) (hs : Function.Surjective χ) (n : ℕ) (x : E)
    (hx : ∀ s : E ≃ₐ[F] E, (χ s).toAdd.toZModPow n = 0 → s x = x) :
    x ∈ lift (layer 2 (towerEquiv χ hχ hs) n) := by
  let M := fixedField χ.ker
  have hM : x ∈ M := by
    apply (IntermediateField.mem_fixedField_iff _ x).mpr
    intro s h
    apply hx s
    have he : χ s = 1 := h
    rw [he]
    exact map_zero _
  let y : M := ⟨x, hM⟩
  apply (IntermediateField.mem_lift y).mpr
  apply (IntermediateField.mem_fixedField_iff _ y).mpr
  intro r hr
  obtain ⟨s, hs'⟩ := AlgEquiv.restrictNormalHom_surjective E r
  apply Subtype.ext
  change s.restrictNormal M = r at hs'
  rw [← hs']
  refine (s.restrictNormal_commutes M y).trans (hx s ?_)
  have h : (towerEquiv χ hχ hs r).toAdd ∈
      Ideal.span {((↑(2 : ℕ) : ℤ_[2]) ^ n)} := hr
  rw [← PadicInt.ker_toZModPow (p := 2) n, RingHom.mem_ker,
    ← hs', towerEquiv_apply] at h
  exact h

private noncomputable def layerZeroAut {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (M : IntermediateField F E) [IsGalois F M]
    (γ : (M ≃ₐ[F] M) ≃ₜ* Multiplicative ℤ_[2]) :
    (E ≃ₐ[F] E) →* (E ≃ₐ[lift (layer 2 γ 0)] E) := by
  let K := lift (layer 2 γ 0)
  have hK : K = ⊥ := by
    change lift (layer 2 γ 0) = ⊥
    rw [zero_layer]
    exact IntermediateField.lift_bot F M
  have hfix (s : E ≃ₐ[F] E) (x : K) : s (algebraMap K E x) = algebraMap K E x := by
    have h : (x : E) ∈ (⊥ : IntermediateField F E) := hK ▸ x.2
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp h
    change s (x : E) = (x : E)
    rw [← hy, s.commutes]
  exact {
    toFun := fun s => AlgEquiv.ofRingEquiv (f := s.toRingEquiv) (hfix s)
    map_one' := AlgEquiv.ext fun _ => rfl
    map_mul' := fun _ _ => AlgEquiv.ext fun _ => rfl }


private theorem inertia_card {K E : Type*} [Field K] [Field E]
    [NumberField K] [NumberField E] [Algebra K E] [IsGalois K E]
    (P : Ideal (𝓞 E)) [P.IsPrime] (hP : P ≠ ⊥) :
    Nat.card (P.inertia (E ≃ₐ[K] E)) = P.ramificationIdx (𝓞 K) := by
  let p := P.under (𝓞 K)
  haveI : p.IsPrime := Ideal.IsPrime.comap _
  haveI : P.LiesOver p := ⟨rfl⟩
  have hp : p ≠ ⊥ := Ideal.under_ne_bot _ hP
  haveI : p.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot _ hp
  letI : Field (𝓞 K ⧸ p) := Ideal.Quotient.field p
  letI : Finite (𝓞 K ⧸ p) := Ring.HasFiniteQuotients.finiteQuotient hp
  haveI : IsGaloisGroup (E ≃ₐ[K] E) (𝓞 K) (𝓞 E) := IsGaloisGroup.of_isFractionRing _ _ _ K E
  rw [Ideal.card_inertia_eq_ramificationIdxIn p P,
    Ideal.ramificationIdxIn_eq_ramificationIdx p P (E ≃ₐ[K] E)]

set_option maxHeartbeats 800000 in
private theorem lift_finite_inertia {K E : Type*} [Field K] [Field E] [NumberField K]
    [NumberField E] [Algebra K E] [IsGalois K E] (M : Type*) [Field M] [NumberField M]
    [Algebra K M] [Algebra M E] [IsScalarTower K M E] [IsGalois K M] (P : Ideal (𝓞 E)) [P.IsPrime] (hP : P ≠ ⊥)
    (s : M ≃ₐ[K] M) (hs : s ∈ (P.under (𝓞 M)).inertia (M ≃ₐ[K] M)) :
    ∃ t : E ≃ₐ[K] E, t ∈ P.inertia (E ≃ₐ[K] E) ∧ t.restrictNormal M = s := by
  let Q := P.under (𝓞 M)
  let p := Q.under (𝓞 K)
  haveI : Q.IsPrime := Ideal.IsPrime.comap _
  haveI : P.LiesOver Q := ⟨rfl⟩
  haveI : p.IsPrime := Ideal.IsPrime.comap _
  haveI : Q.LiesOver p := ⟨rfl⟩
  haveI : P.LiesOver p := Ideal.LiesOver.trans P Q p
  have hQ : Q ≠ ⊥ := Ideal.under_ne_bot _ hP
  let I : Subgroup (E ≃ₐ[K] E) := P.inertia (E ≃ₐ[K] E)
  let J : Subgroup (M ≃ₐ[K] M) := Q.inertia (M ≃ₐ[K] M)
  let h := AlgEquiv.restrictNormalHom (F := K) (K₁ := E) M
  let f : I →* J := (h.comp I.subtype).codRestrict J (fun t =>
    restrict_mem_inertia (K := K) (E := E) M P (t : E ≃ₐ[K] E) t.2)
  have e : f.ker ≃ P.inertia (E ≃ₐ[M] E) := by
    have hfix (t : f.ker) (x : M) : (t.1 : E ≃ₐ[K] E) (algebraMap M E x) = algebraMap M E x := by
      have ht : h t.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp t.2)
      exact ((t.1 : E ≃ₐ[K] E).restrictNormal_commutes M x).symm.trans
        (congrArg (fun z : M ≃ₐ[K] M => algebraMap M E (z x)) ht)
    have hinv (t : P.inertia (E ≃ₐ[M] E)) : h (t.1.restrictScalars K) = 1 := by
      apply AlgEquiv.ext
      intro x
      apply (algebraMap M E).injective
      exact ((t.1.restrictScalars K).restrictNormal_commutes M x).trans (t.1.commutes x)
    exact
      { toFun := fun t => ⟨AlgEquiv.ofRingEquiv (f := (t.1 : E ≃ₐ[K] E).toRingEquiv)
          (hfix t), t.1.2⟩
        invFun := fun t => ⟨⟨t.1.restrictScalars K, t.2⟩,
          MonoidHom.mem_ker.mpr (Subtype.ext (hinv t))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  haveI : IsGalois M E := IsGalois.tower_top_of_isGalois K M E
  have hcard : Nat.card I = Nat.card f.ker * Nat.card J := by
    dsimp only [I, J]
    rw [Nat.card_congr e, inertia_card (K := K) P hP, inertia_card (K := K) Q hQ,
      inertia_card (K := M) P hP, Ideal.ramificationIdx_tower (R := 𝓞 K) Q P]
    exact mul_comm _ _
  have hf := f.surjective_of_card_ker_le_div (by
    rw [hcard, Nat.mul_div_cancel _ (Nat.card_pos (α := J))])
  obtain ⟨t, ht⟩ := hf ⟨s, hs⟩
  exact ⟨t, t.2, congrArg Subtype.val ht⟩


private theorem under_under {K M E : Type*} [Field K] [Field M] [Field E]
    [Algebra K M] [Algebra K E] [Algebra M E] [IsScalarTower K M E] (P : Ideal (𝓞 E)) :
    (P.under (𝓞 M)).under (𝓞 K) = P.under (𝓞 K) := by
  rw [Ideal.under_def, Ideal.under_def, Ideal.under_def, Ideal.comap_comap,
    IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 M) (𝓞 E)]

open Topology

set_option maxHeartbeats 500000 in
private theorem lift_absolute_inertia {K E : Type*} [Field K] [Field E]
    [NumberField K] [Algebra K E] [IsGalois K E] (M : FiniteGaloisIntermediateField K E)
    (P : Ideal (𝓞 E)) [P.IsPrime] (hP : P ≠ ⊥)
    (s : M ≃ₐ[K] M) (hs : s ∈ (P.under (𝓞 M)).inertia (M ≃ₐ[K] M))
 :
    ∃ t : E ≃ₐ[K] E, t ∈ P.inertia (E ≃ₐ[K] E) ∧ t.restrictNormal M = s := by
  let S (J : FiniteGaloisIntermediateField K E) : Set (E ≃ₐ[K] E) :=
    {t | t.restrictNormal J ∈ (P.under (𝓞 J)).inertia (J ≃ₐ[K] J)} ∩
      {t | t.restrictNormal M = s}
  have hsub {J L : FiniteGaloisIntermediateField K E} (h : J ≤ L) : S L ⊆ S J := by
      intro t ht
      have htL : t.restrictNormal L ∈ (P.under (𝓞 L)).inertia (L ≃ₐ[K] L) := ht.1
      algebraize [(IntermediateField.inclusion (show J.1 ≤ L.1 from h)).toRingHom]
      haveI : IsScalarTower K J L := IsScalarTower.of_algebraMap_eq (congrFun rfl)
      haveI : IsScalarTower J L E := IsScalarTower.of_algebraMap_eq (congrFun rfl)
      have hr := restrict_mem_inertia J (P.under (𝓞 L)) (t.restrictNormal L) htL
      change (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) J)
        ((AlgEquiv.restrictNormalHom (F := K) (K₁ := E) L) t) ∈ _ at hr
      rw [under_under, ← IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply J L t] at hr
      exact ⟨hr, ht.2⟩
  have hD : Directed (· ⊇ ·) S := fun J L => ⟨J ⊔ L, hsub le_sup_left, hsub le_sup_right⟩
  have hCl (J : FiniteGaloisIntermediateField K E) : IsClosed (S J) := by
    apply IsClosed.inter
    · exact (isClosed_discrete _).preimage (InfiniteGalois.restrictNormalHom_continuous J.1)
    · exact isClosed_singleton.preimage (InfiniteGalois.restrictNormalHom_continuous M.1)
  have hN (J : FiniteGaloisIntermediateField K E) : (S J).Nonempty := by
    let L := M ⊔ J
    have hM : M ≤ L := le_sup_left
    have hJ : J ≤ L := le_sup_right
    let Q := P.under (𝓞 L)
    haveI : NumberField L := NumberField.of_module_finite K L
    haveI : NumberField M := NumberField.of_module_finite K M
    haveI : Q.IsPrime := Ideal.IsPrime.comap _
    have hQ : Q ≠ ⊥ := Ideal.under_ne_bot _ hP
    algebraize [(IntermediateField.inclusion (show M.1 ≤ L.1 from hM)).toRingHom]
    haveI : IsScalarTower K M L := IsScalarTower.of_algebraMap_eq (congrFun rfl)
    haveI : IsScalarTower M L E := IsScalarTower.of_algebraMap_eq (congrFun rfl)
    have hs' : s ∈ (Q.under (𝓞 M)).inertia (M ≃ₐ[K] M) := by
      rw [under_under]; exact hs
    obtain ⟨u, hu, huM⟩ := lift_finite_inertia M Q hQ s hs'
    have hres (x : M) : (u ⟨x.1, hM x.2⟩ : E) = (s x : E) := by
      have hh := u.restrictNormal_commutes M x
      rw [huM] at hh
      exact congrArg (fun y : L => (y : E)) hh.symm
    obtain ⟨t, ht⟩ := AlgEquiv.restrictNormalHom_surjective E u
    have htM : t.restrictNormal M = s := by
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      refine (t.restrictNormal_commutes M x).trans ?_
      rw [← hres x, ← ht]
      exact (t.restrictNormal_commutes L ⟨x.1, hM x.2⟩).symm
    have htL : t ∈ S L :=
      ⟨show (AlgEquiv.restrictNormalHom L) t ∈ _ from ht.symm ▸ hu, htM⟩
    exact ⟨t, hsub hJ htL⟩
  obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hD hN (fun J => (hCl J).isCompact) hCl
  rw [Set.mem_iInter] at ht
  refine ⟨t, ?_, (ht M).2⟩
  intro x
  let J₀ : IntermediateField K E := K⟮(x : E)⟯
  letI : FiniteDimensional K J₀ := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := K) (x : E))
  let J : FiniteGaloisIntermediateField K E :=
    { normalClosure K J₀ E with
      finiteDimensional := normalClosure.is_finiteDimensional K J₀ E
      isGalois := IsGalois.normalClosure K J₀ E }
  have hx : (x : E) ∈ J.1 := (IntermediateField.le_normalClosure J₀)
    (mem_adjoin_simple_self K (x : E))
  let y : 𝓞 J := ⟨⟨x, hx⟩, (isIntegral_algebraMap_iff (algebraMap J E).injective).mp x.2⟩
  have hi : t.restrictNormal J ∈ (P.under (𝓞 J)).inertia (J ≃ₐ[K] J) := (ht J).1
  have he := hi y
  change algebraMap (𝓞 J) (𝓞 E) (t.restrictNormal J • y - y) ∈ P at he
  rw [map_sub, show algebraMap (𝓞 J) (𝓞 E) y = x from rfl,
    show algebraMap (𝓞 J) (𝓞 E) (t.restrictNormal J • y) = t • x from
      RingOfIntegers.ext (t.restrictNormal_commutes J (y : J))] at he
  exact he

private noncomputable def baseRoot : BaseField.{u} := ULift.up (AdjoinRoot.root basePolynomial)

private theorem baseRoot_sq : (baseRoot : BaseField.{u}) ^ 2 + 31 = 0 := by
  apply ULift.ext
  have h := AdjoinRoot.eval₂_root basePolynomial
  rwa [basePolynomial, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_ofNat] at h

private noncomputable def baseT : 𝓞 (BaseField.{u}) :=
  ⟨(1 + baseRoot) / 2, integral_t _ (by
    have h := baseRoot_sq.{u}
    linear_combination h / 4)⟩

private theorem baseT_sq : (baseT : 𝓞 (BaseField.{u})) ^ 2 - baseT + 8 = 0 := by
  apply RingOfIntegers.ext
  change (((1 + baseRoot) / 2 : BaseField.{u}) ^ 2 - (1 + baseRoot) / 2 + 8) = 0
  linear_combination baseRoot_sq / 4

private theorem fixes_base_of_fixes_t {E : Type*} [Field E] [Algebra ℚ E] [Algebra BaseField.{u} E]
    (s : E ≃ₐ[ℚ] E) (hs : s (algebraMap BaseField E (baseT : BaseField)) =
      algebraMap BaseField E (baseT : BaseField)) :
    ∀ x : BaseField, s (algebraMap BaseField E x) = algebraMap BaseField E x := by
  let f : AdjoinRoot basePolynomial →+* E :=
    (algebraMap BaseField E).comp ULift.ringEquiv.symm.toRingHom
  have hroot : s (f (AdjoinRoot.root basePolynomial)) = f (AdjoinRoot.root basePolynomial) := by
    change s (algebraMap BaseField E baseRoot) = algebraMap BaseField E baseRoot
    have h : (baseRoot : BaseField.{u}) = 2 * (baseT : BaseField) - 1 := by
      change baseRoot = 2 * ((1 + baseRoot) / 2) - 1
      ring
    rw [h, map_sub, map_mul, map_one, map_ofNat, map_sub, map_mul, map_one, map_ofNat, hs]
  have he : s.toRingEquiv.toRingHom.comp f = f := by
    apply AdjoinRoot.ringHom_ext
    · exact Subsingleton.elim _ _
    · exact hroot
  intro x
  exact DFunLike.congr_fun he x.down

private theorem rational_dyadic_inertia_fixes_base {E : Type*} [Field E] [Algebra ℚ E] [Algebra BaseField.{u} E]
    (P : Ideal (𝓞 E)) [P.IsPrime] (hP : (2 : 𝓞 E) ∈ P)
    (s : E ≃ₐ[ℚ] E) (hs : s ∈ P.inertia (E ≃ₐ[ℚ] E)) :
    ∀ x : BaseField, s (algebraMap BaseField E x) = algebraMap BaseField E x := by
  let t := RingOfIntegers.mapRingHom (algebraMap BaseField E) baseT
  have ht : t ^ 2 - t + 8 = 0 := by
    simpa only [t, map_add, map_sub, map_pow, map_ofNat, map_zero] using
      congrArg (RingOfIntegers.mapRingHom (algebraMap BaseField E)) baseT_sq
  have hst : (s • t) ^ 2 - s • t + 8 = 0 := by
    change ((MulSemiringAction.toRingAut (E ≃ₐ[ℚ] E) (𝓞 E) s) t) ^ 2 -
      (MulSemiringAction.toRingAut (E ≃ₐ[ℚ] E) (𝓞 E) s) t + 8 = 0
    simpa only [map_add, map_sub, map_pow, map_ofNat, map_zero] using
      congrArg (MulSemiringAction.toRingAut (E ≃ₐ[ℚ] E) (𝓞 E) s) ht
  have hfactor : (s • t - t) * (s • t - (1 - t)) = 0 := by
    linear_combination hst - ht
  have hsT : s • t = t := by
    rcases mul_eq_zero.mp hfactor with he | he
    · exact sub_eq_zero.mp he
    · have he' := hs t
      rw [sub_eq_zero.mp he] at he'
      have hmem : (1 : 𝓞 E) ∈ P := by
        convert P.add_mem he' (P.mul_mem_right t hP) using 1
        ring
      exact (‹P.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem P hmem isUnit_one)).elim
  apply fixes_base_of_fixes_t s
  exact congrArg (fun v : 𝓞 E => (v : E)) hsT


private theorem two_power_root_reduces_to_one {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] (hP : (2 : R) ∈ P) (x : R) (n : ℕ)
    (hx : x ^ 2 ^ n = 1) : Ideal.Quotient.mk P x = 1 := by
  letI : CharP (R ⧸ P) 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    (show (2 : R ⧸ P) = 0 from (Ideal.Quotient.eq_zero_iff_mem).2 hP)
  have he : (Ideal.Quotient.mk P x - 1) ^ 2 ^ n = 0 := by
    rw [sub_pow_char_pow (p := 2), ← map_pow, hx, map_one, one_pow, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero he)

private theorem cyclotomic_inertia_at_two {E : Type*} [Field E] [CharZero E]
    (n : ℕ) [IsCyclotomicExtension {2 ^ n} ℚ E] (P : Ideal (𝓞 E)) [P.IsPrime]
    (hP : (2 : 𝓞 E) ∈ P) (s : E ≃ₐ[ℚ] E) : s ∈ P.inertia (E ≃ₐ[ℚ] E) := by
  let z := IsCyclotomicExtension.zeta (2 ^ n) ℚ E
  have hz := IsCyclotomicExtension.zeta_spec (2 ^ n) ℚ E
  let zi : 𝓞 E := hz.toInteger
  let f : 𝓞 E →+* 𝓞 E ⧸ P := Ideal.Quotient.mk P
  let g : 𝓞 E →+* 𝓞 E ⧸ P := f.comp (MulSemiringAction.toRingAut _ _ s).toRingHom
  have hzi : zi ^ 2 ^ n = 1 := RingOfIntegers.ext hz.pow_eq_one
  have hg : g zi = f zi := by
    have hsi : (s • zi) ^ 2 ^ n = 1 := by
      rw [← smul_pow', hzi, smul_one]
    exact (two_power_root_reduces_to_one P hP (s • zi) n hsi).trans
      (two_power_root_reduces_to_one P hP zi n hzi).symm
  intro x
  have hx : x ∈ Algebra.adjoin ℤ {zi} := by
    rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hz]
    trivial
  have hfg : g x = f x := by
    induction hx using Algebra.adjoin_induction with
    | mem y hy => simpa only [Set.mem_singleton_iff.mp hy] using hg
    | algebraMap r => simp [eq_intCast (algebraMap ℤ (𝓞 E))]
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub]
  exact sub_eq_zero.mpr hfg

private theorem odd_inertia_fixes_two_power_roots {F E : Type*} [Field F] [Field E] [CharZero E]
    [Algebra F E] (P : Ideal (𝓞 E)) [P.IsPrime] (hP : (2 : 𝓞 E) ∉ P)
    (s : E ≃ₐ[F] E) (hs : s ∈ P.inertia (E ≃ₐ[F] E))
    (n : ℕ) (x : E) (hx : x ^ 2 ^ n = 1) : s x = x := by
  let xz : 𝓞 E := ⟨x, IsIntegral.of_pow (pow_pos (by decide : 0 < (2 : ℕ)) n) (hx ▸ isIntegral_one)⟩
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0))] at hx
    exact zero_ne_one hx
  let xi : 𝓞 E := ⟨x⁻¹, IsIntegral.of_pow (pow_pos (by decide : 0 < (2 : ℕ)) n) (by
    rw [inv_pow, hx, inv_one]; exact isIntegral_one)⟩
  let r := (s • xz) * xi
  have hr : r ^ 2 ^ n = 1 := by
    apply RingOfIntegers.ext
    change (s x * x⁻¹) ^ 2 ^ n = 1
    rw [mul_pow, ← map_pow, inv_pow, hx, map_one, inv_one, mul_one]
  have hri : r - 1 ∈ P := by
    convert P.mul_mem_right xi (hs xz) using 1
    apply RingOfIntegers.ext
    change s x * x⁻¹ - 1 = (s x - x) * x⁻¹
    rw [sub_mul, mul_inv_cancel₀ hx0]
  by_contra h
  have hr1 : r ≠ 1 := by
    intro he
    apply h
    apply mul_right_cancel₀ (inv_ne_zero hx0)
    exact (congrArg (fun y : 𝓞 E => (y : E)) he).trans (mul_inv_cancel₀ hx0).symm
  have hsum : ∑ i ∈ Finset.range (2 ^ n), r ^ i = 0 := by
    have he := geom_sum_mul r (2 ^ n)
    rw [hr, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hr1)
  let f := Ideal.Quotient.mk P
  have h1 : f r = 1 := by
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr hri
    rw [map_sub, map_one, sub_eq_zero] at he
    exact he
  have hz := congrArg f hsum
  simp only [map_sum, map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_one,
    map_zero] at hz
  have h2 : (2 : 𝓞 E ⧸ P) = 0 := by
    apply eq_zero_of_pow_eq_zero (n := n)
    exact_mod_cast hz
  exact hP ((Ideal.Quotient.eq_zero_iff_mem).mp h2)


set_option maxHeartbeats 550000 in
private theorem cyclotomic_dyadic_surjective
    (P : Ideal (𝓞 (AlgebraicClosure BaseField.{u}))) [P.IsPrime]
    (hP : (2 : 𝓞 (AlgebraicClosure BaseField.{u})) ∈ P) :
    Function.Surjective ((cyclotomicLog BaseField.{u} (AlgebraicClosure BaseField.{u})) ∘
      (P.inertia (AlgebraicClosure BaseField.{u} ≃ₐ[BaseField.{u}] AlgebraicClosure BaseField.{u})).subtype) := by
  let F := BaseField.{u}
  let Ω := AlgebraicClosure F
  haveI : IsScalarTower ℚ F Ω := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI : Algebra.IsAlgebraic ℚ Ω := Algebra.IsAlgebraic.trans ℚ F Ω
  haveI : IsGalois ℚ Ω := isGalois_iff.mpr ⟨inferInstance, ⟨fun x => IsAlgClosed.splits _⟩⟩
  apply inertia_padic_surjective _ (continuous_cyclotomicLog F Ω) P
  intro n z
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω (2 ^ (n + 2))
  let C : IntermediateField ℚ Ω := ℚ⟮x⟯
  haveI : IsCyclotomicExtension {2 ^ (n + 2)} ℚ C :=
    hx.intermediateField_adjoin_isCyclotomicExtension ℚ
  haveI : NumberField C := IsCyclotomicExtension.numberField {2 ^ (n + 2)} ℚ C
  let J : FiniteGaloisIntermediateField ℚ Ω :=
    { C with finiteDimensional := inferInstance, isGalois := IsCyclotomicExtension.isGalois {2 ^ (n + 2)} ℚ C }
  letI : IsGalois ℚ J := J.isGalois
  let xJ : J := ⟨x, mem_adjoin_simple_self ℚ x⟩
  have hxJ : IsPrimitiveRoot xJ (2 ^ (n + 2)) :=
    hx.of_map_of_injective (algebraMap J Ω).injective
  let y := (finiteEquiv n (Multiplicative.ofAdd z)).1
  let e := IsCyclotomicExtension.autEquivPow J (cyclotomic.irreducible_rat (by positivity : 0 < 2 ^ (n + 2)))
  let s := e.symm y
  have hsx : s xJ = xJ ^ (y : ZMod (2 ^ (n + 2))).val := by
    have hh := (IsCyclotomicExtension.zeta_spec (2 ^ (n + 2)) ℚ J)
    have he : hxJ.autToPow ℚ s = y := by
      rw [IsPrimitiveRoot.autToPow_eq_modularCyclotomicCharacter,
        ← IsPrimitiveRoot.autToPow_eq_modularCyclotomicCharacter _ ℚ hh]
      exact e.apply_symm_apply y
    exact (IsPrimitiveRoot.autToPow_spec ℚ hxJ s).symm.trans (congrArg (fun v : (ZMod (2 ^ (n + 2)))ˣ => xJ ^ (v : ZMod (2 ^ (n + 2))).val) he)
  let Q := P.under (𝓞 J)
  haveI : Q.IsPrime := Ideal.IsPrime.comap _
  have h2Q : (2 : 𝓞 J) ∈ Q := by
    change algebraMap (𝓞 J) (𝓞 Ω) 2 ∈ P
    simpa only [map_ofNat] using hP
  have hsI := cyclotomic_inertia_at_two (n + 2) Q h2Q s
  have hP0 : P ≠ ⊥ := by
    intro he
    exact two_ne_zero (Ideal.mem_bot.mp (he ▸ hP))
  obtain ⟨r, hr, hrs⟩ := lift_absolute_inertia J P hP0 s hsI
  let t : Ω ≃ₐ[F] Ω := AlgEquiv.ofRingEquiv (f := r.toRingEquiv)
    (rational_dyadic_inertia_fixes_base P hP r hr)
  have htx : t x = x ^ (y : ZMod (2 ^ (n + 2))).val := by
    change r (algebraMap J Ω xJ) = _
    calc
      r (algebraMap J Ω xJ) = algebraMap J Ω (r.restrictNormal J xJ) :=
        (r.restrictNormal_commutes J xJ).symm
      _ = algebraMap J Ω (xJ ^ (y : ZMod (2 ^ (n + 2))).val) :=
        congrArg (algebraMap J Ω) ((congrArg (fun a : J ≃ₐ[ℚ] J => a xJ) hrs).trans hsx)
      _ = _ := map_pow (algebraMap J Ω) _ _
  let u := cyclotomicCharacter Ω 2 t.toRingEquiv
  have he : Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom u = y := by
    have htx' := cyclotomicCharacter.spec 2 (n := n + 2) t.toRingEquiv x hx.pow_eq_one
    change t x = x ^ ((u : ℤ_[2]).toZModPow (n + 2)).val at htx'
    apply Units.ext
    apply ZMod.val_injective
    apply hx.pow_inj
    · exact ZMod.val_lt _
    · exact ZMod.val_lt _
    · exact htx'.symm.trans htx
  refine ⟨t, hr, ?_⟩
  change (padicUnitLog u).toAdd.toZModPow n = z
  rw [padicUnitLog_spec]
  change ((finiteEquiv n).symm (principalUnit n
    (Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom u))).toAdd = z
  rw [he]
  have hy : ZMod.unitsMap (four_dvd_two_pow n) y = 1 :=
    (finiteEquiv n (Multiplicative.ofAdd z)).2
  have hey : principalUnit n y = finiteEquiv n (Multiplicative.ofAdd z) := by
    apply Subtype.ext
    simp only [principalUnit, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs
    rfl
  rw [hey, MulEquiv.symm_apply_apply]
  rfl


private theorem rational_squarefree (q : ℚ) (hq : q ≠ 0) :
    ∃ (a : ℚ) (ε : ℤ) (m : ℕ), a ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧ Squarefree m ∧
      q = (ε : ℚ) * (m : ℚ) * a ^ 2 := by
  have hn : q.num ≠ 0 := by
    intro h; exact hq (by rw [← q.num_div_den, h, Int.cast_zero, zero_div])
  have hN : 0 < q.num.natAbs * q.den :=
    Nat.mul_pos (Int.natAbs_pos.mpr hn) q.den_pos
  obtain ⟨m, b, hb, hm, hmb, hsq⟩ := Nat.sq_mul_squarefree_of_pos hN
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hb0 : (b : ℚ) ≠ 0 := by positivity
  have hmb' : (q.num.natAbs : ℚ) * q.den = (b : ℚ) ^ 2 * m := by
    exact_mod_cast hmb.symm
  refine ⟨(b : ℚ) / q.den, if q.num < 0 then -1 else 1, m, div_ne_zero hb0 hd,
    ?_, hsq, ?_⟩
  · split_ifs <;> simp
  · have hrat := q.num_div_den
    split_ifs with h
    · have hh : (q.num.natAbs : ℚ) = -(q.num : ℚ) := by
        have hh : (q.num.natAbs : ℤ) = -q.num := by
          rw [← Int.abs_eq_natAbs, abs_of_neg h]
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ℚ)) hh
      rw [hh] at hmb'
      calc
        q = (q.num : ℚ) / q.den := hrat.symm
        _ = _ := by
          field_simp
          linear_combination -hmb'
    · have hh : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
        have hh : (q.num.natAbs : ℤ) = q.num := by
          rw [← Int.abs_eq_natAbs, abs_of_nonneg (le_of_not_gt h)]
        simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hh
      rw [hh] at hmb'
      calc
        q = (q.num : ℚ) / q.den := hrat.symm
        _ = _ := by
          field_simp
          linear_combination hmb'

private theorem rational_prime_ideal (l : ℕ) (hl : l.Prime) :
    (Ideal.span ({(l : 𝓞 ℚ)} : Set (𝓞 ℚ))).IsMaximal := by
  have hl' : Prime (l : 𝓞 ℚ) := by
    have h := Int.prime_iff_natAbs_prime.mpr (show (l : ℤ).natAbs.Prime by simpa using hl)
    have he : (Rat.ringOfIntegersEquiv.symm (l : ℤ)) = (l : 𝓞 ℚ) := by simp
    rw [← he]
    exact (MulEquiv.prime_iff Rat.ringOfIntegersEquiv.symm.toMulEquiv).2 h
  letI : (Ideal.span ({(l : 𝓞 ℚ)} : Set (𝓞 ℚ))).IsPrime :=
    (Ideal.span_singleton_prime hl'.ne_zero).2 hl'
  exact Ideal.isMaximal_of_isPrime_of_ne_bot _
    (by simpa [Ideal.span_singleton_eq_bot] using hl'.ne_zero)

private theorem ideal_at_rational_prime {E : Type*} [Field E] [Algebra ℚ E]
    (l : ℕ) (hl : l.Prime) :
    ∃ P : Ideal (𝓞 E), P.IsPrime ∧ P.under (𝓞 ℚ) = Ideal.span {(l : 𝓞 ℚ)} := by
  let p := Ideal.span ({(l : 𝓞 ℚ)} : Set (𝓞 ℚ))
  haveI : p.IsPrime := (rational_prime_ideal l hl).isPrime
  obtain ⟨P, hP, hPp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
    (S := 𝓞 E) p (by simp [RingOfIntegers.ker_algebraMap_eq_bot])
  exact ⟨P, hP, hPp⟩

set_option maxHeartbeats 600000 in
private theorem rational_inertia_moves_squarefree {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    [IsGalois ℚ E]
    {l m : ℕ} (hl : l.Prime) (hm : Squarefree m) (hd : l ∣ m)
    (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (x : E) (hx : x ^ 2 = (ε : E) * (m : E)) :
    ∃ (P : Ideal (𝓞 E)), P.IsPrime ∧ P.under (𝓞 ℚ) = Ideal.span {(l : 𝓞 ℚ)} ∧
      ∃ s : E ≃ₐ[ℚ] E, s ∈ P.inertia (E ≃ₐ[ℚ] E) ∧ s x ≠ x := by
  obtain ⟨P, hP, hPp⟩ := ideal_at_rational_prime (E := E) l hl
  letI : P.IsPrime := hP
  let p : Ideal (𝓞 ℚ) := Ideal.span {(l : 𝓞 ℚ)}
  have hp0 : p ≠ ⊥ := by
    change Ideal.span {(l : 𝓞 ℚ)} ≠ ⊥
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hl.ne_zero
  have hPl : (l : 𝓞 E) ∈ P := by
    have h := Ideal.mem_span_singleton_self (l : 𝓞 ℚ)
    rw [← hPp] at h
    simpa only [Ideal.under_def, Ideal.mem_comap, map_natCast] using h
  have hP0 : P ≠ ⊥ := by
    intro he
    exact (Nat.cast_ne_zero.mpr hl.ne_zero) (Ideal.mem_bot.mp (he ▸ hPl))
  let C : IntermediateField ℚ E := ℚ⟮x⟯
  have hxI : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hx]
    exact (isIntegral_intCast (R := ℤ) (B := E) ε).mul
      (isIntegral_natCast (R := ℤ) (B := E) m)
  letI : Algebra ℚ C := C.algebra'
  letI : FiniteDimensional ℚ C := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  letI : IsGalois ℚ C := by
    by_cases hb : x ∈ (⊥ : IntermediateField ℚ E)
    · have hc : C = ⊥ := le_antisymm
        (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hb)) bot_le
      exact (show ∀ D : IntermediateField ℚ E, D = ⊥ →
        @IsGalois ℚ _ D _ D.algebra' from fun D h => h.symm ▸ isGalois_bot) C hc
    · letI : IsQuadraticExtension ℚ C := quadratic_adjoin_of_sq_eq x ((ε : ℚ) * (m : ℚ))
        (by simpa only [map_mul, map_intCast, map_natCast] using hx) hb
      infer_instance
  let J : FiniteGaloisIntermediateField ℚ E :=
    { C with finiteDimensional := ‹FiniteDimensional ℚ C›, isGalois := ‹IsGalois ℚ C› }
  let Q := P.under (𝓞 J)
  haveI : Q.IsPrime := Ideal.IsPrime.comap _
  have hQp : Q.under (𝓞 ℚ) = p := (under_under P).trans hPp
  haveI : Q.LiesOver p := ⟨hQp.symm⟩
  letI : Algebra ℚ J := J.1.algebra'
  letI : FiniteDimensional ℚ J := J.finiteDimensional
  haveI : NumberField J := NumberField.of_module_finite ℚ J
  have hQ0 : Q ≠ ⊥ := Ideal.under_ne_bot _ hP0
  let y : 𝓞 J := ⟨⟨x, mem_adjoin_simple_self ℚ x⟩,
    (isIntegral_algebraMap_iff (algebraMap J E).injective).mp hxI⟩
  have hy : y ^ 2 = (ε : 𝓞 J) * (m : 𝓞 J) := by
    apply RingOfIntegers.ext
    change ((y : J) ^ 2 : J) = (ε : J) * (m : J)
    apply (algebraMap J E).injective
    rw [map_mul, map_pow, map_intCast, map_natCast]
    exact hx
  have hQl : (l : 𝓞 J) ∈ Q := by
    change algebraMap (𝓞 J) (𝓞 E) (l : 𝓞 J) ∈ P
    simpa only [map_natCast] using hPl
  obtain ⟨c, hc⟩ := hd
  have hnc : ¬ l ∣ c := by
    intro hh
    exact (Nat.squarefree_iff_prime_squarefree.mp hm l hl) (hc ▸ mul_dvd_mul_left l hh)
  have hym : y ∈ Q := by
    have hh : y * y ∈ Q := by
      rw [← pow_two, hy, hc, Nat.cast_mul]
      exact Q.mul_mem_left _ (Q.mul_mem_right _ hQl)
    exact (‹Q.IsPrime›.mem_or_mem hh).elim id id
  have hym2 : (m : 𝓞 J) ∈ Q ^ 2 := by
    have hh : y ^ 2 ∈ Q ^ 2 := Ideal.pow_mem_pow hym _
    rw [hy] at hh
    rcases hε with rfl | rfl
    · simpa using hh
    · simpa using (Q ^ 2).neg_mem hh
  have hl2 : (l : 𝓞 J) ∈ Q ^ 2 := by
    let R := 𝓞 J
    have hcop : IsCoprime (l : R) (c : R) := by
      simpa only [map_natCast] using IsCoprime.map
        (hl.coprime_iff_not_dvd.mpr hnc).isCoprime (Int.castRingHom R)
    obtain ⟨a, b, hab⟩ := hcop
    have hh := (Q ^ 2).add_mem ((Q ^ 2).mul_mem_left a (Ideal.pow_mem_pow hQl 2))
      ((Q ^ 2).mul_mem_left b hym2)
    convert hh using 1
    rw [hc, Nat.cast_mul]
    linear_combination -(l : R) * hab
  have hmap : p.map (algebraMap (𝓞 ℚ) (𝓞 J)) ≤ Q ^ 2 := by
    change (Ideal.span {(l : 𝓞 ℚ)}).map _ ≤ _
    rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.span_singleton_le_iff_mem]
    exact hl2
  have hidx : Q.ramificationIdx (𝓞 ℚ) ≠ 1 := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx p Q hp0]
    have hmap' : p.map (algebraMap (𝓞 ℚ) (𝓞 J)) ≤ Q := by
      rw [← hQp]
      exact Ideal.map_comap_le
    exact (Ideal.ramificationIdx'_ne_one_iff hmap').2 hmap
  have hI : Q.inertia (J ≃ₐ[ℚ] J) ≠ ⊥ := by
    intro he
    apply hidx
    rw [← inertia_card (K := ℚ) Q hQ0, he]
    exact Nat.card_unique
  obtain ⟨s, hs1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hI
  have hsI := s.2
  have hs1' : (s : J ≃ₐ[ℚ] J) ≠ 1 := fun h => hs1 (Subtype.ext h)
  have hLift := lift_absolute_inertia (K := ℚ) (E := E) J P hP0 s.1 hsI
  obtain ⟨r, hr, hrs⟩ := hLift
  refine ⟨P, hP, hPp, r, hr, ?_⟩
  intro he
  apply hs1'
  have hh : (s.1 : J →ₐ[ℚ] J) = (1 : J ≃ₐ[ℚ] J).toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro z hz
    have hz' := Set.mem_singleton_iff.mp hz
    subst z
    apply (algebraMap J E).injective
    let xJ : J := ⟨x, mem_adjoin_simple_self ℚ x⟩
    change (algebraMap J E) (s.1 xJ) = x
    haveI : IsGalois ℚ J := J.isGalois
    exact (congrArg (fun a : J ≃ₐ[ℚ] J => algebraMap J E (a xJ)) hrs.symm).trans
      ((r.restrictNormal_commutes J xJ).trans he)
  exact AlgEquiv.ext fun a => DFunLike.congr_fun hh a

private theorem rational_ideal_nat_mem {E : Type*} [Field E] [Algebra ℚ E]
    (P : Ideal (𝓞 E)) (l k : ℕ)
    (hP : P.under (𝓞 ℚ) = Ideal.span {(l : 𝓞 ℚ)}) :
    (k : 𝓞 E) ∈ P ↔ l ∣ k := by
  have hh : ((k : 𝓞 ℚ) ∈ P.under (𝓞 ℚ)) ↔ (k : 𝓞 E) ∈ P := by
    simp only [Ideal.under_def, Ideal.mem_comap, map_natCast]
  rw [← hh, hP, Ideal.mem_span_singleton]
  constructor
  · intro hd
    exact Int.natCast_dvd_natCast.mp (by
      simpa only [map_natCast] using map_dvd Rat.ringOfIntegersEquiv hd)
  · intro hd
    simpa only [map_natCast] using
      map_dvd Rat.ringOfIntegersEquiv.symm (Int.natCast_dvd_natCast.mpr hd)

private theorem rational_squareclass_supported {E : Type*} [Field E] [CharZero E]
    [Algebra ℚ E] [IsGalois ℚ E] (S : Finset ℕ)
    (q : ℚ) (hq : q ≠ 0) (x : E) (hx : x ^ 2 = algebraMap ℚ E q)
    (hfix : ∀ l : ℕ, l.Prime → l ∉ S → ∀ (P : Ideal (𝓞 E)),
      P.IsPrime → P.under (𝓞 ℚ) = Ideal.span {(l : 𝓞 ℚ)} →
      ∀ s : E ≃ₐ[ℚ] E, s ∈ P.inertia (E ≃ₐ[ℚ] E) → s x = x) :
    ∃ (a : ℚ) (ε : ℤ) (m : ℕ), a ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
      m.primeFactors ⊆ S ∧ Squarefree m ∧ q = (ε : ℚ) * m * a ^ 2 := by
  obtain ⟨a, ε, m, ha, he, hm, hq'⟩ := rational_squarefree q hq
  refine ⟨a, ε, m, ha, he, ?_, hm, hq'⟩
  intro l hl
  by_contra hn
  obtain ⟨hl, hd, _⟩ := Nat.mem_primeFactors.mp hl
  have ha' : algebraMap ℚ E a ≠ 0 := by simpa using (algebraMap ℚ E).injective.ne ha
  have hx' : (x / algebraMap ℚ E a) ^ 2 = (ε : E) * (m : E) := by
    rw [div_pow, hx, hq', map_mul, map_mul, map_intCast, map_natCast, map_pow]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ ha')
  obtain ⟨P, hP, hPp, s, hs, hmoves⟩ :=
    rational_inertia_moves_squarefree hl hm hd ε he _ hx'
  exact hmoves (by rw [map_div₀, hfix l hl hn P hP hPp s hs, s.commutes])

private theorem square_norm_descent {K E : Type*} [Field K] [Field E] [Algebra K E]
    (c : E ≃ₐ[K] E) (hcc : ∀ x, c (c x) = x)
    (hfixed : ∀ x, c x = x → ∃ a : K, algebraMap K E a = x)
    (d : E) (hd : d ≠ 0) (a : K) (ha : d * c d = (algebraMap K E a) ^ 2) :
    ∃ q : K, q ≠ 0 ∧ ∃ y : E, y ≠ 0 ∧ d = algebraMap K E q * y ^ 2 := by
  let a' := algebraMap K E a
  by_cases h : d + a' = 0
  · have he : d = -a' := eq_neg_of_add_eq_zero_left h
    refine ⟨-a, ?_, 1, one_ne_zero, ?_⟩
    · intro hz
      apply hd
      rw [he, ← map_neg, hz, map_zero]
    · simpa only [map_neg, one_pow, mul_one] using he
  · let b := d + c d + 2 * a'
    have hb : c b = b := by
      dsimp [b, a']
      rw [map_add, map_add, hcc, map_mul, map_ofNat, c.commutes]
      rw [add_comm (c d) d]
    obtain ⟨b₀, hb₀⟩ := hfixed b hb
    have hbb : (d + a') ^ 2 = d * b := by
      dsimp [b]
      change d * c d = a' ^ 2 at ha
      linear_combination -ha
    have hb₀' : b₀ ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hb₀
      rw [← hb₀, mul_zero] at hbb
      exact h (eq_zero_of_pow_eq_zero hbb)
    refine ⟨b₀⁻¹, inv_ne_zero hb₀', d + a', h, ?_⟩
    rw [map_inv₀, hb₀, hbb, mul_comm d b, ← mul_assoc,
      inv_mul_cancel₀ ((algebraMap K E).injective.ne hb₀' |> fun hh => by simpa [hb₀] using hh), one_mul]

private theorem base_coords (d : BaseField.{u}) :
    ∃ a b : ℚ, d = algebraMap ℚ BaseField a + algebraMap ℚ BaseField b * baseRoot := by
  let A := AdjoinRoot basePolynomial
  have hm : basePolynomial.Monic := by
    simpa [basePolynomial, sub_eq_add_neg] using
      (monic_X_pow_sub_C (-31 : ℚ) (n := 2) (by decide))
  let B := AdjoinRoot.powerBasis' hm
  have hd : B.dim = 2 := by
    change basePolynomial.natDegree = 2
    have he : basePolynomial = X ^ 2 - C (-31 : ℚ) := by simp [basePolynomial]
    rw [he, natDegree_X_pow_sub_C]
  let c : Fin 2 → Fin B.dim := fun i => Fin.cast hd.symm i
  let e : Fin 2 ≃ Fin B.dim := finCongr hd.symm
  let f := B.basis.reindex e.symm
  let a := f.repr d.down 0
  let b := f.repr d.down 1
  have h := f.sum_repr d.down
  rw [Fin.sum_univ_two] at h
  have h0 : f 0 = 1 := by
    rw [show f 0 = B.basis (e 0) by simp [f, Module.Basis.reindex_apply]]
    change B.basis (c 0) = 1
    rw [B.basis_eq_pow]
    rfl
  have h1 : f 1 = AdjoinRoot.root basePolynomial := by
    rw [show f 1 = B.basis (e 1) by simp [f, Module.Basis.reindex_apply]]
    change B.basis (c 1) = _
    rw [B.basis_eq_pow]
    simp [c, B]
  rw [h0, h1, Algebra.smul_def, Algebra.smul_def, mul_one] at h
  refine ⟨a, b, ?_⟩
  apply ULift.ext
  exact h.symm

private theorem baseConj_root_eval :
    eval₂ (AdjoinRoot.of basePolynomial) (-AdjoinRoot.root basePolynomial) basePolynomial = 0 := by
  have hroot : (AdjoinRoot.root basePolynomial) ^ 2 + 31 = 0 := by
    have h := AdjoinRoot.eval₂_root basePolynomial
    rw [basePolynomial, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_ofNat] at h
    exact h
  change eval₂ _ _ (X ^ 2 + C 31) = 0
  simpa [eval₂_add, eval₂_pow, eval₂_C] using hroot

private noncomputable def baseConjHom : BaseField.{u} →+* BaseField.{u} :=
  ULift.ringEquiv.symm.toRingHom.comp
    ((AdjoinRoot.lift (AdjoinRoot.of basePolynomial) (-AdjoinRoot.root basePolynomial)
      baseConj_root_eval).comp ULift.ringEquiv.toRingHom)

private theorem baseConjHom_root : baseConjHom (baseRoot : BaseField.{u}) = -baseRoot :=
  ULift.ext _ _ (AdjoinRoot.lift_root baseConj_root_eval)

private theorem baseConjHom_rat (a : ℚ) :
    baseConjHom (algebraMap ℚ BaseField.{u} a) = algebraMap ℚ BaseField.{u} a :=
  DFunLike.congr_fun (Subsingleton.elim (baseConjHom.comp (algebraMap ℚ BaseField.{u}))
    (algebraMap ℚ BaseField.{u})) a

private theorem baseConjHom_invol : Function.Involutive (baseConjHom : BaseField.{u} → BaseField.{u}) := by
  intro d
  obtain ⟨a, b, rfl⟩ := base_coords d
  simp only [map_add, map_mul, baseConjHom_rat, baseConjHom_root, map_neg, neg_neg]

private noncomputable def baseConj : BaseField.{u} ≃ₐ[ℚ] BaseField.{u} :=
  AlgEquiv.ofRingEquiv (f := { baseConjHom with
    invFun := baseConjHom
    left_inv := baseConjHom_invol
    right_inv := baseConjHom_invol }) baseConjHom_rat

private theorem baseConj_fixed (d : BaseField.{u}) (h : baseConj d = d) :
    ∃ a : ℚ, algebraMap ℚ BaseField a = d := by
  obtain ⟨a, b, rfl⟩ := base_coords d
  refine ⟨a, ?_⟩
  change baseConjHom _ = _ at h
  rw [map_add, map_mul, baseConjHom_rat, baseConjHom_rat, baseConjHom_root] at h
  have hb : 2 * (algebraMap ℚ BaseField b * baseRoot) = 0 := by linear_combination -h
  rw [(mul_eq_zero.mp hb).resolve_left two_ne_zero, add_zero]

private theorem baseConj_norm (d : BaseField.{u}) (hd : d ≠ 0) :
    ∃ q : ℚ, 0 < q ∧ algebraMap ℚ BaseField q = d * baseConj d := by
  obtain ⟨a, b, rfl⟩ := base_coords d
  refine ⟨a ^ 2 + 31 * b ^ 2, ?_, ?_⟩
  · have hab : ¬ (a = 0 ∧ b = 0) := by rintro ⟨rfl, rfl⟩; simp at hd
    rcases not_and_or.mp hab with ha | hb
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg a]
  · change _ = _ * baseConjHom _
    rw [map_add, map_mul, map_pow, map_ofNat, map_add, map_mul, baseConjHom_rat,
      baseConjHom_rat, baseConjHom_root]
    rw [map_pow]
    linear_combination (algebraMap ℚ BaseField b) ^ 2 * baseRoot_sq

private theorem rational_auto_base_dichotomy {E : Type*} [Field E] [Algebra ℚ E]
    [Algebra BaseField.{u} E] [IsScalarTower ℚ BaseField.{u} E]
    (s : E ≃ₐ[ℚ] E) :
    (∀ d : BaseField.{u}, s (algebraMap BaseField E d) = algebraMap BaseField E d) ∨
    (∀ d : BaseField.{u}, s (algebraMap BaseField E d) = algebraMap BaseField E (baseConj d)) := by
  let v := algebraMap BaseField E baseRoot
  have hv : v ^ 2 + 31 = 0 := by
    simpa only [map_add, map_pow, map_ofNat, map_zero] using
      congrArg (algebraMap BaseField E) baseRoot_sq
  have hs : (s v) ^ 2 + 31 = 0 := by simpa only [map_add, map_pow, map_ofNat, map_zero] using congrArg s hv
  have hfactor : (s v - v) * (s v + v) = 0 := by linear_combination hs - hv
  rcases mul_eq_zero.mp hfactor with h | h
  · left
    intro d
    obtain ⟨a, b, rfl⟩ := base_coords d
    simp only [map_add, map_mul, ← IsScalarTower.algebraMap_apply, s.commutes, show s (algebraMap BaseField E baseRoot) = v from sub_eq_zero.mp h]
    rfl
  · right
    intro d
    obtain ⟨a, b, rfl⟩ := base_coords d
    change _ = algebraMap BaseField E (baseConjHom _)
    simp only [map_add, map_mul, map_neg, baseConjHom_rat, baseConjHom_root,
      ← IsScalarTower.algebraMap_apply, s.commutes, show s (algebraMap BaseField E baseRoot) = -v from eq_neg_of_add_eq_zero_left h]
    rfl

private theorem conjugate_mem_inertia {E : Type*} [Field E] [Algebra ℚ E]
    (P : Ideal (𝓞 E)) (g c : E ≃ₐ[ℚ] E) (hg : g ∈ P.inertia (E ≃ₐ[ℚ] E)) :
    c⁻¹ * g * c ∈ (c⁻¹ • P).inertia (E ≃ₐ[ℚ] E) := by
  intro x
  have h := (Ideal.smul_mem_pointwise_smul_iff (a := c⁻¹)).mpr (hg (c • x))
  rw [smul_sub, ← mul_smul, inv_smul_smul] at h
  change (c⁻¹ * g * c) • x - x ∈ (c⁻¹ • P : Ideal (𝓞 E))
  simpa only [mul_assoc, mul_smul] using h

private theorem relative_root_norm_support {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    [IsGalois ℚ E] [Algebra BaseField.{u} E] [IsScalarTower ℚ BaseField.{u} E]
    (d : BaseField.{u}) (hd : d ≠ 0) (z : E) (hz : z ^ 2 = algebraMap BaseField E d)
    (hfix : ∀ (P : Ideal (𝓞 E)), P.IsPrime → P ≠ ⊥ → (2 : 𝓞 E) ∉ P →
      ∀ g : E ≃ₐ[BaseField.{u}] E, g ∈ P.inertia (E ≃ₐ[BaseField.{u}] E) → g z = z) :
    ∃ (q a : ℚ) (m : ℕ), 0 < q ∧ a ≠ 0 ∧ (m = 1 ∨ m = 2) ∧
      q = m * a ^ 2 ∧ algebraMap ℚ BaseField q = d * baseConj d := by
  let F := BaseField.{u}
  let c := baseConj.liftNormal E
  have hcd (d : F) : c (algebraMap F E d) = algebraMap F E (baseConj d) :=
    baseConj.liftNormal_commutes E d
  obtain ⟨q, hq, hqeq⟩ := baseConj_norm d hd
  have hcz : (c z) ^ 2 = algebraMap F E (baseConj d) := by rw [← map_pow, hz, hcd]
  have hw : (z * c z) ^ 2 = algebraMap ℚ E q := by
    rw [mul_pow, hz, hcz, ← map_mul, ← hqeq, ← IsScalarTower.algebraMap_apply ℚ F E]
  obtain ⟨a, ε, m, ha, he, hmS, hm, hqe⟩ :=
    rational_squareclass_supported {2} q hq.ne' (z * c z) hw (by
      intro l hl hl2 P hP hPp g hg
      letI := hP
      have hlP := (rational_ideal_nat_mem P l l hPp).mpr (dvd_refl _)
      have hP0 : P ≠ ⊥ := by
        intro h
        exact (Nat.cast_ne_zero.mpr hl.ne_zero) (Ideal.mem_bot.mp (h ▸ hlP))
      have hP2 : (2 : 𝓞 E) ∉ P := fun hh =>
        hl2 (Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
          ((rational_ideal_nat_mem P l 2 hPp).mp hh)))
      have fixes (R : Ideal (𝓞 E)) (hR : R.IsPrime) (hR0 : R ≠ ⊥) (hR2 : (2 : 𝓞 E) ∉ R)
          (b : E ≃ₐ[ℚ] E) (hb : b ∈ R.inertia (E ≃ₐ[ℚ] E))
          (hbF : ∀ x : F, b (algebraMap F E x) = algebraMap F E x) : b z = z :=
        hfix R hR hR0 hR2 (AlgEquiv.ofRingEquiv (f := b.toRingEquiv) hbF) hb
      rw [map_mul]
      rcases rational_auto_base_dichotomy g with hgF | hgC
      · let R : Ideal (𝓞 E) := c⁻¹ • P
        have hR : R.IsPrime := by
          change (P.map (MulSemiringAction.toRingAut _ _ c⁻¹)).IsPrime
          exact Ideal.map_isPrime_of_equiv _
        have hRl : (l : 𝓞 E) ∈ R := by
          change (l : 𝓞 E) ∈ c⁻¹ • P
          rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
          change MulSemiringAction.toRingAut _ (𝓞 E) c (l : 𝓞 E) ∈ P
          rw [map_natCast]
          exact hlP
        have hR0 : R ≠ ⊥ := fun h =>
          (Nat.cast_ne_zero.mpr hl.ne_zero) (Ideal.mem_bot.mp (h ▸ hRl))
        have hR2 : (2 : 𝓞 E) ∉ R := by
          change (2 : 𝓞 E) ∉ c⁻¹ • P
          rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, inv_inv]
          change MulSemiringAction.toRingAut _ (𝓞 E) c 2 ∉ P
          rw [map_ofNat]
          exact hP2
        have hcgc := fixes R hR hR0 hR2 (c⁻¹ * g * c) (conjugate_mem_inertia P g c hg) (by
          intro x
          change c.symm (g (c (algebraMap F E x))) = algebraMap F E x
          rw [hcd, hgF, ← hcd, c.symm_apply_apply])
        have hcz' : g (c z) = c z := (AlgEquiv.symm_apply_eq c).mp hcgc
        rw [fixes P hP hP0 hP2 g hg hgF, hcz']
      · have hgg := fixes P hP hP0 hP2 (g * g) ((P.inertia _).mul_mem hg hg) (by
          intro x
          change g (g (algebraMap F E x)) = _
          rw [hgC, hgC]
          exact congrArg (algebraMap F E) (baseConjHom_invol x))
        have he : (g z) ^ 2 = (c z) ^ 2 := by rw [← map_pow, hz, hgC, hcz]
        change g (g z) = z at hgg
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
        · rw [h, ← h, hgg, mul_comm, h]
        · have hz' : g (c z) = -z := by
            rw [h, map_neg] at hgg
            exact neg_eq_iff_eq_neg.mp hgg
          rw [h, hz', neg_mul_neg, mul_comm])
  have hm12 : m = 1 ∨ m = 2 := by
    rw [← Nat.prod_primeFactors_of_squarefree hm]
    have hset : m.primeFactors = ∅ ∨ m.primeFactors = {2} := by
      by_cases h : 2 ∈ m.primeFactors
      · exact Or.inr (Finset.Subset.antisymm hmS (Finset.singleton_subset_iff.mpr h))
      · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr fun l hl =>
          h ((Finset.mem_singleton.mp (hmS hl)) ▸ hl))
    rcases hset with he | he <;> simp [he]
  refine ⟨q, a, m, hq, ha, hm12, ?_, hqeq⟩
  rcases he with rfl | rfl
  · simpa using hqe
  · exfalso
    have hm0 : (0 : ℚ) ≤ m := by positivity
    push_cast at hqe
    nlinarith [mul_nonneg hm0 (sq_nonneg a)]


private theorem primes_same_contraction_transitive {K E : Type*} [Field K] [Field E]
    [Algebra K E] [IsGalois K E] (P Q : Ideal (𝓞 E)) [P.IsPrime] [Q.IsPrime]
    (hPQ : P.under (𝓞 K) = Q.under (𝓞 K)) :
    ∃ σ : E ≃ₐ[K] E, Q = σ • P := by
  letI : TopologicalSpace (𝓞 E) := ⊥
  letI : DiscreteTopology (𝓞 E) := ⟨rfl⟩
  letI : ContinuousSMul (E ≃ₐ[K] E) (𝓞 E) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    let M : IntermediateField K E := K⟮(x : E)⟯
    letI : FiniteDimensional K M := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := K) (x : E))
    have h : M.fixingSubgroup ≤ MulAction.stabilizer (E ≃ₐ[K] E) x := by
      intro σ hσ
      rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
      exact RingOfIntegers.ext (hσ _ (mem_adjoin_simple_self K (x : E)))
    exact Subgroup.isOpen_mono h M.fixingSubgroup_isOpen
  letI : Algebra.IsInvariant (𝓞 K) (𝓞 E) (E ≃ₐ[K] E) := by
    constructor
    intro x hx
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp
      ((InfiniteGalois.mem_bot_iff_fixed (x : E)).mpr
        (fun σ => congrArg (fun y : 𝓞 E => (y : E)) (hx σ)))
    let ai : 𝓞 K := ⟨a, (isIntegral_algebraMap_iff (algebraMap K E).injective).mp (ha ▸ x.2)⟩
    exact ⟨ai, RingOfIntegers.ext ha⟩
  letI : SMulCommClass (E ≃ₐ[K] E) (𝓞 K) (𝓞 E) := ⟨fun σ a b => by
    apply RingOfIntegers.ext
    change σ (algebraMap K E (a : K) * (b : E)) =
      algebraMap K E (a : K) * σ (b : E)
    rw [map_mul, σ.commutes]⟩
  exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := E ≃ₐ[K] E) P Q hPQ

private theorem lift_decomposition_automorphism {K E : Type*} [Field K] [Field E]
    [Algebra K E] (M : IntermediateField K E) [IsGalois K E] [IsGalois K M] [IsGalois M E]
    (P : Ideal (𝓞 E)) [P.IsPrime] (σ : M ≃ₐ[K] M)
    (hσ : σ ∈ MulAction.stabilizer (M ≃ₐ[K] M) (P.under (𝓞 M))) :
    ∃ τ : E ≃ₐ[K] E, τ ∈ MulAction.stabilizer (E ≃ₐ[K] E) P ∧ τ.restrictNormal M = σ := by
  obtain ⟨τ, hτ⟩ := AlgEquiv.restrictNormalHom_surjective E σ
  have hf (x : 𝓞 M) : τ⁻¹ • (algebraMap (𝓞 M) (𝓞 E) x) =
      algebraMap (𝓞 M) (𝓞 E) (σ⁻¹ • x) := by
    apply RingOfIntegers.ext
    have hτ' : (τ⁻¹).restrictNormal M = σ⁻¹ := by
      change (AlgEquiv.restrictNormalHom M) (τ⁻¹) = σ⁻¹
      rw [map_inv, hτ]
    have hh := AlgEquiv.restrictNormalHom_apply M τ⁻¹ (x : M)
    change (↑((τ⁻¹).restrictNormal M (x : M)) : E) = τ⁻¹ (x : E) at hh
    rw [hτ'] at hh
    exact hh.symm
  let Q := τ • P
  letI : Q.IsPrime := by
    change (τ • P).IsPrime
    rw [Ideal.pointwise_smul_eq_comap]
    exact Ideal.IsPrime.comap _
  have hQ : P.under (𝓞 M) = Q.under (𝓞 M) := by
    change _ = (τ • P).under _
    rw [Ideal.under_def, Ideal.under_def, Ideal.pointwise_smul_eq_comap]
    have he : σ • P.under (𝓞 M) = P.under (𝓞 M) := hσ
    rw [Ideal.pointwise_smul_eq_comap] at he
    ext x
    change x ∈ P.under (𝓞 M) ↔ τ⁻¹ • algebraMap (𝓞 M) (𝓞 E) x ∈ P
    rw [hf]
    exact Iff.symm (Iff.of_eq (congrArg (fun I : Ideal (𝓞 M) => x ∈ I) he))
  obtain ⟨g, hg⟩ := primes_same_contraction_transitive P Q hQ
  let g' : E ≃ₐ[K] E := g.restrictScalars K
  refine ⟨g'⁻¹ * τ, ?_, ?_⟩
  · change (g'⁻¹ * τ) • P = P
    rw [mul_smul, show τ • P = g' • P from hg, inv_smul_smul]
  · change (AlgEquiv.restrictNormalHom M) (g'⁻¹ * τ) = σ
    have hg' : (AlgEquiv.restrictNormalHom M) g' = 1 := by
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      exact (AlgEquiv.restrictNormalHom_apply M g' x).trans (g.commutes x)
    rw [map_mul, map_inv, hg', inv_one, one_mul, hτ]

private theorem rational_dyadic_decomposition_fixes_base {E : Type*} [Field E]
    [Algebra ℚ E] [Algebra BaseField.{u} E] (P : Ideal (𝓞 E)) [P.IsPrime]
    (hP : (2 : 𝓞 E) ∈ P) (s : E ≃ₐ[ℚ] E)
    (hs : s ∈ MulAction.stabilizer (E ≃ₐ[ℚ] E) P) :
    ∀ x : BaseField, s (algebraMap BaseField E x) = algebraMap BaseField E x := by
  let t := RingOfIntegers.mapRingHom (algebraMap BaseField E) baseT
  have ht : t ^ 2 - t + 8 = 0 := by
    simpa only [t, map_add, map_sub, map_pow, map_ofNat, map_zero] using
      congrArg (RingOfIntegers.mapRingHom (algebraMap BaseField E)) baseT_sq
  have hst : (s • t) ^ 2 - s • t + 8 = 0 := by
    change ((MulSemiringAction.toRingAut (E ≃ₐ[ℚ] E) (𝓞 E) s) t) ^ 2 -
      (MulSemiringAction.toRingAut (E ≃ₐ[ℚ] E) (𝓞 E) s) t + 8 = 0
    simpa only [map_add, map_sub, map_pow, map_ofNat, map_zero] using
      congrArg (MulSemiringAction.toRingAut (E ≃ₐ[ℚ] E) (𝓞 E) s) ht
  have hsT : s • t = t := by
    have hfactor : (s • t - t) * (s • t - (1 - t)) = 0 := by
      linear_combination hst - ht
    rcases mul_eq_zero.mp hfactor with he | he
    · exact sub_eq_zero.mp he
    · have hu : t * (1 - t) ∈ P := by
        have he' : t * (1 - t) = 8 := by linear_combination -ht
        rw [he']
        convert P.mul_mem_left (4 : 𝓞 E) hP using 1 <;> ring
      have hseq : s • t ∈ P ↔ t ∈ P := by
        conv_lhs => rw [← MulAction.mem_stabilizer_iff.mp hs]
        exact Ideal.smul_mem_pointwise_smul_iff
      have hmem : t ∈ P ∧ 1 - t ∈ P := by
        rw [sub_eq_zero.mp he] at hseq
        exact (‹P.IsPrime›.mem_or_mem hu).elim (fun h => ⟨h, hseq.mpr h⟩)
          (fun h => ⟨hseq.mp h, h⟩)
      have h1 : (1 : 𝓞 E) ∈ P := by convert P.add_mem hmem.1 hmem.2 using 1 <;> ring
      exact (‹P.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)).elim
  apply fixes_base_of_fixes_t s
  exact congrArg (fun v : 𝓞 E => (v : E)) hsT



private noncomputable def finiteNormalContaining {E : Type*} [Field E] [Algebra ℚ E]
    [IsGalois ℚ E] (x : E) : FiniteGaloisIntermediateField ℚ E := by
  let C : IntermediateField ℚ E := ℚ⟮x⟯
  letI : Algebra ℚ C := C.algebra
  letI : FiniteDimensional ℚ C := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  exact { normalClosure ℚ C E with
    finiteDimensional := normalClosure.is_finiteDimensional ℚ C E
    isGalois := IsGalois.normalClosure ℚ C E }

private theorem mem_finiteNormalContaining {E : Type*} [Field E] [Algebra ℚ E]
    [IsGalois ℚ E] (x : E) : x ∈ (finiteNormalContaining x).toIntermediateField :=
  (IntermediateField.le_normalClosure _) (mem_adjoin_simple_self ℚ x)

set_option maxHeartbeats 600000 in
private theorem finite_split_dyadic_model {E : Type u} [Field E] [CharZero E] [Algebra ℚ E] [IsGalois ℚ E]
    (P : Ideal (𝓞 E)) [P.IsPrime] (h2 : (2 : 𝓞 E) ∈ P)
    (t r x : 𝓞 E)
    (hfix : ∀ s ∈ MulAction.stabilizer (E ≃ₐ[ℚ] E) P,
      s • t = t ∧ s • r = r ∧ s • x = x) :
    ∃ (D : Type u) (_ : Field D) (_ : CharZero D) (f : D →+* E) (Q : Ideal (𝓞 D)),
      Q.IsPrime ∧ (2 : 𝓞 D) ∈ Q ∧ (2 : 𝓞 D) ∉ Q ^ 2 ∧
      (∀ a : 𝓞 D, a ∈ Q ∨ a - 1 ∈ Q) ∧
      Q = P.comap (RingOfIntegers.mapRingHom f) ∧
      ∃ t' r' x' : 𝓞 D,
        RingOfIntegers.mapRingHom f t' = t ∧
        RingOfIntegers.mapRingHom f r' = r ∧
        RingOfIntegers.mapRingHom f x' = x := by
  let J := finiteNormalContaining (t : E) ⊔ finiteNormalContaining (r : E) ⊔
    finiteNormalContaining (x : E)
  let C : IntermediateField ℚ E := J.toIntermediateField
  letI : Algebra ℚ C := C.algebra
  letI : FiniteDimensional ℚ C := J.finiteDimensional
  letI : IsGalois ℚ C := J.isGalois
  letI : NumberField C := NumberField.of_module_finite ℚ C
  let R := P.under (𝓞 C)
  haveI : R.IsPrime := Ideal.IsPrime.comap _
  let D : IntermediateField ℚ C := FixedPoints.intermediateField (MulAction.stabilizer (C ≃ₐ[ℚ] C) R)
  letI : Algebra ℚ D := D.algebra
  letI := IsScalarTower.of_algebraMap_eq' (R := ℚ) (S := D) (A := C) (Subsingleton.elim _ _)
  letI : NumberField D := NumberField.of_module_finite ℚ D
  let Q := R.under (𝓞 D)
  haveI : Q.IsPrime := Ideal.IsPrime.comap _
  haveI : R.LiesOver Q := ⟨rfl⟩
  let p : Ideal (𝓞 ℚ) := Ideal.span {(2 : 𝓞 ℚ)}
  have hp0 : p ≠ ⊥ := by simp [p, Ideal.span_singleton_eq_bot]
  have hpmax : p.IsMaximal := by
    simpa [p] using rational_prime_ideal 2 Nat.prime_two
  have h2R : (2 : 𝓞 C) ∈ R := by
    change (algebraMap (𝓞 C) (𝓞 E)) 2 ∈ P
    simpa only [map_ofNat] using h2
  have hR0 : R ≠ ⊥ := fun h => two_ne_zero (Ideal.mem_bot.mp (h ▸ h2R))
  haveI : R.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot _ hR0
  have h2Q : (2 : 𝓞 D) ∈ Q := by
    change (algebraMap (𝓞 D) (𝓞 C)) 2 ∈ R
    simpa only [map_ofNat] using h2R
  have hpp : Q.under (𝓞 ℚ) = p := by
    symm
    apply hpmax.eq_of_le (Ideal.IsPrime.comap _).ne_top
    rw [Ideal.span_singleton_le_iff_mem]
    change (algebraMap (𝓞 ℚ) (𝓞 D)) 2 ∈ Q
    simpa only [map_ofNat] using h2Q
  have hQ0 : Q ≠ ⊥ := fun h => two_ne_zero (Ideal.mem_bot.mp (h ▸ h2Q))
  haveI : Q.IsMaximal := Ideal.isMaximal_of_isPrime_of_ne_bot _ hQ0
  letI : p.IsMaximal := hpmax
  letI : Q.LiesOver p := ⟨hpp.symm⟩
  letI : R.LiesOver p := Ideal.LiesOver.trans _ Q _
  have he := IsDecompositionField.ramificationIdx_eq (𝓞 ℚ) ℚ C R D (𝓞 D) Q hp0
  have hf := IsDecompositionField.inertiaDeg_eq (𝓞 ℚ) ℚ C R D (𝓞 D) Q hp0
  have hQ2 : (2 : 𝓞 D) ∉ Q ^ 2 := by
    intro h
    have hm : p.map (algebraMap (𝓞 ℚ) (𝓞 D)) ≤ Q ^ 2 := by
      simpa only [p, Ideal.map_span, Set.image_singleton, map_ofNat,
        Ideal.span_singleton_le_iff_mem]
    have hle : p.map (algebraMap (𝓞 ℚ) (𝓞 D)) ≤ Q := by rw [← hpp]; exact Ideal.map_comap_le
    apply (Ideal.ramificationIdx'_ne_one_iff hle).mpr hm
    exact (Ideal.ramificationIdx'_eq_ramificationIdx p Q hp0).trans he
  have hcard := Ideal.cardQuot_pow_inertiaDeg p Q
  rw [hf, pow_one] at hcard
  have hpCard : p.cardQuot = 2 := by
    let e : (𝓞 ℚ ⧸ p) ≃+* ℤ ⧸ Ideal.span {(2 : ℤ)} :=
      Ideal.quotientEquiv _ _ Rat.ringOfIntegersEquiv (by
        symm
        change (Ideal.span {(2 : 𝓞 ℚ)}).map _ = _
        rw [Ideal.map_span, Set.image_singleton, map_ofNat])
    exact (Nat.card_congr (e.trans (Int.quotientSpanNatEquivZMod 2)).toEquiv).trans
      (by rw [Nat.card_eq_fintype_card, ZMod.card])
  have hres (a : 𝓞 D) : a ∈ Q ∨ a - 1 ∈ Q := by
    have hc : Nat.card (𝓞 D ⧸ Q) = 2 := hcard.symm.trans hpCard
    haveI := Ideal.Quotient.field Q
    have h := Nat.card_eq_two_iff.mp hc
    obtain ⟨i, j, hij, h⟩ := h
    have hall (b : 𝓞 D ⧸ Q) : b = i ∨ b = j := by
      have hb : b ∈ ({i, j} : Set (𝓞 D ⧸ Q)) := by rw [h]; trivial
      simpa using hb
    let f := Ideal.Quotient.mk Q
    have h01 : ∀ b : 𝓞 D ⧸ Q, b = 0 ∨ b = 1 := by
      intro b
      rcases hall 0 with hi | hj <;> rcases hall 1 with hi' | hj' <;> rcases hall b with hb | hb <;>
        first | exact Or.inl (hb.trans hi.symm) | exact Or.inl (hb.trans hj.symm) |
          exact Or.inr (hb.trans hi'.symm) | exact Or.inr (hb.trans hj'.symm) |
          exact (zero_ne_one (hi.trans hi'.symm)).elim |
          exact (zero_ne_one (hj.trans hj'.symm)).elim
    rcases h01 (f a) with h | h
    · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.mp h)
    · apply Or.inr (Ideal.Quotient.eq_zero_iff_mem.mp _)
      rw [map_sub, map_one, h, sub_self]
  let f : D →+* E := (algebraMap C E).comp (algebraMap D C)
  have hQeq : Q = P.comap (RingOfIntegers.mapRingHom f) := by ext z; rfl
  have he' (a : 𝓞 E) (ha : (a : E) ∈ C) (hf : ∀ s ∈ MulAction.stabilizer (E ≃ₐ[ℚ] E) P, s • a = a) :
      ∃ a' : 𝓞 D, RingOfIntegers.mapRingHom f a' = a := by
    let ac : C := ⟨a, ha⟩
    have hD : ac ∈ D := by
      intro s
      apply Subtype.ext
      obtain ⟨σ, hσ, hσs⟩ := lift_decomposition_automorphism C P s.1 s.2
      refine (congrArg (fun a : C ≃ₐ[ℚ] C => algebraMap C E (a ac)) hσs.symm).trans ?_
      exact (σ.restrictNormal_commutes C ac).trans (congrArg (fun z : 𝓞 E => (z : E)) (hf σ hσ))
    let y : D := ⟨ac, hD⟩
    have hy : f y = a := rfl
    exact ⟨⟨y, (isIntegral_algebraMap_iff f.injective).mp (hy ▸ a.2)⟩,
      RingOfIntegers.ext hy⟩
  refine ⟨D, inferInstance, inferInstance, f, Q, inferInstance, h2Q, hQ2, hres, hQeq, ?_⟩
  obtain ⟨t', ht'⟩ := he' t
    ((le_trans le_sup_left le_sup_left : finiteNormalContaining (t : E) ≤ J)
      (mem_finiteNormalContaining (t : E))) (fun s hs => (hfix s hs).1)
  obtain ⟨r', hr'⟩ := he' r
    ((le_trans le_sup_right le_sup_left : finiteNormalContaining (r : E) ≤ J)
      (mem_finiteNormalContaining (r : E))) (fun s hs => (hfix s hs).2.1)
  obtain ⟨x', hx'⟩ := he' x
    ((le_sup_right : finiteNormalContaining (x : E) ≤ J)
      (mem_finiteNormalContaining (x : E))) (fun s hs => (hfix s hs).2.2)
  exact ⟨t', r', x', ht', hr', hx'⟩


private theorem dyadic_two_not_mul_unit {R : Type*} [CommRing R] (P : Ideal R)
    (h2 : (2 : R) ∈ P) (he : (2 : R) ∉ P ^ 2) (a : R) (ha : a - 1 ∈ P) :
    2 * a ∉ P ^ 2 := by
  intro h
  apply he
  have hh := Ideal.mul_mem_mul h2 ha
  rw [← pow_two] at hh
  convert (P ^ 2).sub_mem h hh using 1
  ring

private theorem dyadic_bad_twists {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime]
    (h2 : (2 : R) ∈ P) (he : (2 : R) ∉ P ^ 2)
    (a : R) (ha : a - 1 ∈ P ^ 2) :
    (∀ x : R, x ^ 2 ≠ -a) ∧ (∀ x : R, x ^ 2 ≠ 2 * a) ∧
      (∀ x : R, x ^ 2 ≠ -(2 * a)) := by
  have hp : P ^ 2 ≤ P := Ideal.pow_le_self (by decide)
  have hap := hp ha
  have ha' : a ∉ P := fun hm => ‹P.IsPrime›.ne_top
    (Ideal.eq_top_of_isUnit_mem P (by convert P.sub_mem hm hap using 1 <;> ring) isUnit_one)
  have h2a := dyadic_two_not_mul_unit P h2 he a hap
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hxP : x - 1 ∈ P := by
      have hm : (x - 1) * (x - 1) ∈ P := by
        have hmem : x ^ 2 - 1 ∈ P := by
          rw [hx]
          convert P.neg_mem (P.add_mem hap h2) using 1
          ring
        convert P.sub_mem hmem (P.mul_mem_left (x - 1) h2) using 1
        ring
      exact (‹P.IsPrime›.mem_or_mem hm).elim id id
    have hxP2 : x ^ 2 - 1 ∈ P ^ 2 := by
      have h₁ := Ideal.mul_mem_mul hxP hxP
      have h₂ := Ideal.mul_mem_mul h2 hxP
      rw [← pow_two] at h₁ h₂
      convert (P ^ 2).add_mem h₁ h₂ using 1
      ring
    apply he
    rw [hx] at hxP2
    convert (P ^ 2).neg_mem ((P ^ 2).add_mem hxP2 ha) using 1
    ring
  · intro x hx
    have hxP : x ∈ P := by
      have hm : x * x ∈ P := by rw [← pow_two, hx]; exact P.mul_mem_right _ h2
      exact (‹P.IsPrime›.mem_or_mem hm).elim id id
    exact h2a (hx ▸ Ideal.pow_mem_pow hxP 2)
  · intro x hx
    have hxP : x ∈ P := by
      have hm : x * x ∈ P := by rw [← pow_two, hx]; exact P.neg_mem (P.mul_mem_right _ h2)
      exact (‹P.IsPrime›.mem_or_mem hm).elim id id
    have hm : -(2 * a) ∈ P ^ 2 := hx ▸ Ideal.pow_mem_pow hxP 2
    exact h2a (by simpa only [neg_neg] using (P ^ 2).neg_mem hm)

private theorem dyadic_t_near_one {R : Type*} [CommRing R]
    (P : Ideal R) [P.IsPrime] (h2 : (2 : R) ∈ P)
    (t : R) (ht : t ^ 2 - t + 8 = 0) (htP : t ∉ P) :
    t - 1 ∈ P ^ 2 := by
  have h8 : (8 : R) ∈ P := by
    convert P.mul_mem_left (4 : R) h2 using 1 <;> ring
  have htP' : t - 1 ∈ P := by
    have hh : t * (t - 1) ∈ P := by
      have he : t * (t - 1) = -8 := by linear_combination ht
      rw [he]
      exact P.neg_mem h8
    exact (‹P.IsPrime›.mem_or_mem hh).resolve_left htP
  have h8' : (8 : R) ∈ P ^ 2 := by
    have hh := Ideal.mul_mem_mul h2 h2
    rw [← pow_two] at hh
    convert (P ^ 2).mul_mem_left (2 : R) hh using 1 <;> ring
  have hh := Ideal.mul_mem_mul htP' htP'
  rw [← pow_two] at hh
  convert (P ^ 2).neg_mem ((P ^ 2).add_mem h8' hh) using 1
  linear_combination ht

private theorem dyadic_reference_quartic {D : Type*} [Field D] [CharZero D]
    (P : Ideal (𝓞 D)) [P.IsPrime] (h2 : (2 : 𝓞 D) ∈ P)
    (he : (2 : 𝓞 D) ∉ P ^ 2) (hres : ∀ z : 𝓞 D, z ∈ P ∨ z - 1 ∈ P)
    (t r : 𝓞 D) (ht : t ^ 2 - t + 8 = 0) (htP : t ∉ P) (hr : r ^ 2 = t) :
    let a := t + (2 + 2 * t) * r
    (∀ x : 𝓞 D, x ^ 2 ≠ a) ∧ (∀ x : 𝓞 D, x ^ 2 ≠ -a) ∧
      (∀ x : 𝓞 D, x ^ 2 ≠ 2 * a) ∧ (∀ x : 𝓞 D, x ^ 2 ≠ -(2 * a)) := by
  let a := t + (2 + 2 * t) * r
  have ht' := dyadic_t_near_one P h2 t ht htP
  have hp : P ^ 2 ≤ P := Ideal.pow_le_self (by decide)
  have ha : a - 1 ∈ P ^ 2 := by
    have h₂ : 2 + 2 * t ∈ P ^ 2 := by
      have h₃ := Ideal.mul_mem_mul h2 (P.add_mem h2 (hp ht'))
      rw [← pow_two] at h₃
      convert h₃ using 1 <;> ring
    convert (P ^ 2).add_mem ht' ((P ^ 2).mul_mem_right r h₂) using 1 <;> simp [a] <;> ring
  refine ⟨?_, dyadic_bad_twists P h2 he a ha⟩
  intro x hx
  let w : D := (t : D) * ((x : D) - 1) / 2
  let b : 𝓞 D := -2 * t + t * (t - 4) * r
  have htD : (t : D) ^ 2 - (t : D) + 8 = 0 :=
    congrArg (fun z : 𝓞 D => (z : D)) ht
  have hxD : (x : D) ^ 2 = (t : D) + (2 + 2 * (t : D)) * (r : D) :=
    congrArg (fun z : 𝓞 D => (z : D)) hx
  have hw : w * (w + (t : D)) = (b : D) := by
    change ((t : D) * ((x : D) - 1) / 2) *
      ((t : D) * ((x : D) - 1) / 2 + (t : D)) =
        -2 * (t : D) + (t : D) * ((t : D) - 4) * (r : D)
    linear_combination ((t : D) ^ 2 / 4) * hxD +
      ((t : D) / 4 + ((t : D) / 2) * (r : D)) * htD
  have hwI : IsIntegral ℤ w := integral_quadratic w t b hw
  let wi : 𝓞 D := ⟨w, hwI⟩
  have hwi : wi * (wi + t) = b := RingOfIntegers.ext hw
  have hrP : r - 1 ∈ P := by
    rcases hres r with hh | hh
    · exact (htP (hr ▸ Ideal.pow_mem_of_mem P hh 2 (by decide))).elim
    · exact hh
  let f := Ideal.Quotient.mk P
  have ft : f t = 1 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hp ht')
    rwa [map_sub, map_one, sub_eq_zero] at h
  have fr : f r = 1 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hrP
    rwa [map_sub, map_one, sub_eq_zero] at h
  have f2 : (2 : 𝓞 D ⧸ P) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h2
  have f4 : (4 : 𝓞 D ⧸ P) = 0 := by linear_combination 2 * f2
  have fb : f b = 1 := by
    change f (-2 * t + t * (t - 4) * r) = 1
    simp only [map_add, map_mul, map_sub, map_neg, map_ofNat, ft, fr, f2, f4,
      neg_zero, zero_mul, sub_zero, mul_one, zero_add]
  have h := congrArg f hwi
  rw [map_mul, map_add, ft, fb] at h
  have hw01 : f wi = 0 ∨ f wi = 1 := (hres wi).imp
    Ideal.Quotient.eq_zero_iff_mem.mpr
    (fun hh => sub_eq_zero.mp (by rw [← map_one f, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hh))
  rcases hw01 with hh | hh
  · simpa [hh] using h
  · rw [hh, one_mul, one_add_one_eq_two, f2] at h
    exact zero_ne_one h


private theorem cyclotomicLog_of_odd_inertia {F E : Type*} [Field F] [Field E]
    [CharZero E] [Algebra F E] [IsAlgClosed E]
    (P : Ideal (𝓞 E)) [P.IsPrime] (hP : (2 : 𝓞 E) ∉ P)
    (s : E ≃ₐ[F] E) (hs : s ∈ P.inertia (E ≃ₐ[F] E)) :
    cyclotomicLog F E s = 1 := by
  let u := cyclotomicCharacter E 2 s.toRingEquiv
  change (padicUnitLog u).toAdd = 0
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  obtain ⟨x, hx⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E (2 ^ (n + 2))
  have hsx := odd_inertia_fixes_two_power_roots P hP s hs (n + 2) x hx.pow_eq_one
  have hspec := cyclotomicCharacter.spec 2 (n := n + 2) s.toRingEquiv x hx.pow_eq_one
  change s x = x ^ ((u : ℤ_[2]).toZModPow (n + 2)).val at hspec
  have he : Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom u = 1 := by
    apply Units.ext
    apply ZMod.val_injective
    change ((u : ℤ_[2]).toZModPow (n + 2)).val = (1 : ZMod (2 ^ (n + 2))).val
    have hlt : 1 < 2 ^ (n + 2) := by
      have hh := Nat.one_lt_two_pow (n := n + 2)
      exact hh (by omega)
    rw [ZMod.val_one'' hlt.ne']
    exact hx.pow_inj (ZMod.val_lt _) hlt (hspec.symm.trans (hsx.trans (pow_one _).symm))
  rw [map_zero, padicUnitLog_spec]
  change ((finiteEquiv n).symm (principalUnit n
    (Units.map (PadicInt.toZModPow (n + 2)).toMonoidHom u))).toAdd = 0
  rw [he, map_one, map_one]
  rfl

private theorem inertia_fixes_splitHilbertField {K E : Type*} [Field K] [Field E] [Algebra K E]
    (p : ℕ) (σ : E ≃ₐ[K] E) (P : Ideal (𝓞 E)) (hP : P.IsPrime) (hP0 : P ≠ ⊥)
    (hσ : σ ∈ P.inertia (E ≃ₐ[K] E)) :
    σ ∈ (splitHilbertField p K E).fixingSubgroup := by
  rw [← Subgroup.zpowers_le, ← IntermediateField.le_iff_le, splitHilbertField]
  refine sSup_le fun M hM => ?_
  have hM' : IsAbelianProPExtension p K M ∧ IsEverywhereUnramified K M ∧ SplitsAbove p K M := hM
  letI : IsGalois K M := hM'.1.1.1
  let Q := P.under (𝓞 M)
  have hQ : Q.IsPrime := Ideal.IsPrime.comap _
  have hQ0 : Q ≠ ⊥ := Ideal.under_ne_bot (𝓞 M) hP0
  let τ := σ.restrictNormal M
  have hτ : τ ∈ Q.inertia (M ≃ₐ[K] M) := restrict_mem_inertia M P σ hσ
  have hτ' : τ = 1 := by
    rw [hM'.2.1.1 Q hQ hQ0] at hτ
    exact Subgroup.mem_bot.mp hτ
  rw [IntermediateField.le_iff_le, Subgroup.zpowers_le, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have h := AlgEquiv.restrictNormal_apply M σ ⟨x, hx⟩
  change (((τ ⟨x, hx⟩ : M)) : E) = σ x at h
  rw [hτ'] at h
  exact h.symm
private theorem continuous_padic_reduction (n : ℕ)
    [TopologicalSpace (ZMod (2 ^ n))] [DiscreteTopology (ZMod (2 ^ n))] :
    Continuous (PadicInt.toZModPow (p := 2) n) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, nhds_discrete (ZMod (2 ^ n)), Filter.tendsto_pure]
  filter_upwards [Metric.ball_mem_nhds x
    (show 0 < (2 : ℝ) ^ (-(n : ℤ)) by positivity)] with y hy
  have hh : ‖y - x‖ ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
    exact le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hy)
  have hk := (PadicInt.norm_le_pow_iff_mem_span_pow (y - x) n).mp hh
  rwa [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hk

private theorem character_trivial_on_decomposition {G : Type*} [Group G]
    [TopologicalSpace G] [CompactSpace G] {A : Type*} [Group A] [TopologicalSpace A] [T1Space A]
    (χ : G →* Multiplicative ℤ_[2]) (hχ : Continuous χ)
    (D : Subgroup G) (hD : IsClosed (D : Set G))
    (β : G →* A) (hβ : Continuous β) (s : G) (hs : s ∈ D)
    (hχs : (χ s).toAdd = 1) (hβs : β s = 1)
    (hker : ∀ g ∈ D, χ g = 1 → β g = 1) :
    ∀ g ∈ D, β g = 1 := by
  let V : Set ℤ_[2] := (fun g => (χ g).toAdd) '' (D ⊓ β.ker : Subgroup G)
  have hV : IsClosed V := ((hD.inter (isClosed_singleton.preimage hβ)).isCompact.image hχ).isClosed
  have hN : Set.range (Nat.cast : ℕ → ℤ_[2]) ⊆ V := by
    rintro _ ⟨n, rfl⟩
    refine ⟨s ^ n, ⟨D.pow_mem hs _, ?_⟩, ?_⟩
    · simp [MonoidHom.mem_ker, hβs]
    · simp [hχs]
  have hAll : (Set.univ : Set ℤ_[2]) ⊆ V := by
    rw [← PadicInt.denseRange_natCast.closure_range]
    exact closure_minimal hN hV
  intro g hg
  obtain ⟨a, ⟨haD, haβ⟩, he⟩ := hAll (Set.mem_univ (χ g).toAdd)
  have hga : χ (g * a⁻¹) = 1 := by rw [map_mul, map_inv, show χ a = χ g from he, mul_inv_cancel]
  have hbga := hker (g * a⁻¹) (D.mul_mem hg (D.inv_mem haD)) hga
  rw [map_mul, map_inv, MonoidHom.mem_ker.mp haβ, inv_one, mul_one] at hbga
  exact hbga

private theorem range_square_of_no_quartic {G : Type*} [Group G] [TopologicalSpace G]
    (k : ℕ) (D : Subgroup G) (O : Set G)
    [TopologicalSpace (Multiplicative (ZMod (2 ^ k)))]
    [DiscreteTopology (Multiplicative (ZMod (2 ^ k)))]
    [TopologicalSpace (Multiplicative (ZMod 4))]
    [DiscreteTopology (Multiplicative (ZMod 4))]
    (hNo : ∀ ψ : G →* Multiplicative (ZMod 4), Continuous ψ → Function.Surjective ψ →
      (∀ g ∈ D, ψ g = 1) → (∀ g ∈ O, ψ g = 1) → False)
    (β : G →* Multiplicative (ZMod (2 ^ k))) (hβ : Continuous β)
    (hD : ∀ g ∈ D, β g = 1) (hO : ∀ g ∈ O, β g = 1)
    (t : G) : β t ^ 2 = 1 := by
  letI : NeZero (2 ^ k) := ⟨by positivity⟩
  have hcard : Nat.card (Multiplicative (ZMod (2 ^ k))) = 2 ^ k := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card, ZMod.card]
  have hdvd := β.range.card_subgroup_dvd_card
  rw [hcard] at hdvd
  obtain ⟨j, hj, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hpow : (β.rangeRestrict t) ^ Nat.card β.range = 1 := pow_card_eq_one'
  have hc : Nat.card β.range = 2 ^ j := by
    first | exact he | exact he.symm
  by_cases h : j < 2
  · have hd : Nat.card β.range ∣ 2 := by
      rw [hc]
      interval_cases j <;> decide
    obtain ⟨m, hm⟩ := hd
    have hh : (β.rangeRestrict t) ^ 2 = 1 := calc
      _ = (β.rangeRestrict t) ^ (Nat.card β.range * m) :=
        congrArg (fun n : ℕ => (β.rangeRestrict t) ^ n) hm
      _ = 1 := by rw [pow_mul, hpow, one_pow]
    exact congrArg Subtype.val hh
  · have hcyc : IsCyclic β.range := isCyclic_of_injective β.range.subtype Subtype.val_injective
    let e := (zmodCyclicMulEquiv hcyc).symm.trans
      (ZMod.ringEquivCongr hc).toAddEquiv.toMultiplicative
    have h4 : 4 ∣ 2 ^ j := pow_dvd_pow (m := 2) (n := j) 2 (by omega)
    let f : Multiplicative (ZMod (2 ^ j)) →* Multiplicative (ZMod 4) :=
      (ZMod.castHom h4 (ZMod 4)).toAddMonoidHom.toMultiplicative
    let ψ := f.comp (e.toMonoidHom.comp β.rangeRestrict)
    apply (hNo ψ ?_ ?_ ?_ ?_).elim
    · letI : DiscreteTopology β.range := inferInstance
      exact (continuous_of_discreteTopology (f := fun x => f (e x))).comp (hβ.subtype_mk _)
    · exact (ZMod.castHom_surjective h4).comp (e.surjective.comp β.rangeRestrict_surjective)
    · intro g hg
      have he : β.rangeRestrict g = 1 := Subtype.ext (hD g hg)
      change f (e (β.rangeRestrict g)) = 1
      rw [he, map_one, map_one]
    · intro g hg
      have he : β.rangeRestrict g = 1 := Subtype.ext (hO g hg)
      change f (e (β.rangeRestrict g)) = 1
      rw [he, map_one, map_one]

private theorem finite_abelian_square_agreement {G A : Type*} [Group G]
    [TopologicalSpace G] [CompactSpace G] [CommGroup A] [Finite A] [TopologicalSpace A]
    [DiscreteTopology A]
    [TopologicalSpace (Multiplicative (ZMod 4))] [DiscreteTopology (Multiplicative (ZMod 4))]
    (χ : G →* Multiplicative ℤ_[2]) (hχ : Continuous χ)
    (D D' : Subgroup G) (hD : IsClosed (D : Set G)) (O : Set G)
    (hNo : ∀ ψ : G →* Multiplicative (ZMod 4), Continuous ψ → Function.Surjective ψ →
      (∀ g ∈ D, ψ g = 1) → (∀ g ∈ O, ψ g = 1) → False)
    (f : G →* A) (hf : Continuous f)
    (hker : ∀ g ∈ D, χ g = 1 → f g = 1)
    (hker' : ∀ g ∈ D', χ g = 1 → f g = 1)
    (hO : ∀ g ∈ O, χ g = 1 ∧ f g = 1)
    (hsurj : Function.Surjective (χ ∘ D.subtype))
    (hsurj' : Function.Surjective (χ ∘ D'.subtype))
    (s t : G) (hs : s ∈ D) (ht : t ∈ D')
    (hχs : (χ s).toAdd = 1) (hχt : (χ t).toAdd = 1) : f s ^ 2 = f t ^ 2 := by
  classical
  obtain ⟨ι, inst, p, hp, k, ⟨e₀⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive A)
  let e : A ≃* (∀ i : ι, Multiplicative (ZMod (p i ^ k i))) :=
    (e₀.trans ((DirectSum.addEquivProd _).trans (MulEquiv.piMultiplicative _).toAdditiveRight)).toMultiplicative
  apply e.injective
  funext i
  let g := ((Pi.evalMonoidHom _ i).comp e.toMonoidHom).comp f
  rw [map_pow, map_pow]
  change g s ^ 2 = g t ^ 2
  by_cases hpi : p i = 2
  · letI : TopologicalSpace (ZMod (2 ^ k i)) := ⊥
    letI : DiscreteTopology (ZMod (2 ^ k i)) := ⟨rfl⟩
    letI : TopologicalSpace (Multiplicative (ZMod (2 ^ k i))) := ⊥
    letI : DiscreteTopology (Multiplicative (ZMod (2 ^ k i))) := ⟨rfl⟩
    let e' := (ZMod.ringEquivCongr (congrArg (fun p : ℕ => p ^ k i) hpi)).toAddEquiv.toMultiplicative
    let g' := e'.toMonoidHom.comp g
    suffices g' s ^ 2 = g' t ^ 2 by
      apply e'.injective
      rw [map_pow, map_pow]
      exact this
    let a := (g' s).toAdd
    let v := ((AddMonoidHom.mulLeft a).comp (PadicInt.toZModPow (k i)).toAddMonoidHom).toMultiplicative.comp χ
    have hv (x) : (v x).toAdd = a * (χ x).toAdd.toZModPow (k i) := rfl
    have hvs : v s = g' s := by
      change (v s).toAdd = (g' s).toAdd
      rw [hv, hχs, map_one, mul_one]
    have hvt : v t = g' s := by
      change (v t).toAdd = (g' s).toAdd
      rw [hv, hχt, map_one, mul_one]
    let β := g' / v
    have hg' : Continuous g' := (continuous_of_discreteTopology
      (f := fun a : A => e' (e a i))).comp hf
    have hv' : Continuous v := (continuous_of_discreteTopology
      (f := fun z : ZMod (2 ^ k i) => Multiplicative.ofAdd (a * z))).comp
        ((continuous_padic_reduction (k i)).comp hχ)
    have hβ : Continuous β := (continuous_of_discreteTopology
      (f := fun xy : Multiplicative (ZMod (2 ^ k i)) × Multiplicative (ZMod (2 ^ k i)) =>
        xy.1 / xy.2)).comp (hg'.prodMk hv')
    have hβs : β s = 1 := by change g' s / v s = 1; rw [hvs, div_self']
    have hβD : ∀ x ∈ D, β x = 1 := by
      apply character_trivial_on_decomposition χ hχ D hD β hβ s hs hχs hβs
      intro x hx hχx
      change g' x / v x = 1
      have hvx : v x = 1 := by simp [v, hχx]
      simp [g', g, hker x hx hχx, hvx]
    have hβO : ∀ x ∈ O, β x = 1 := by
      intro x hx
      change g' x / v x = 1
      simp [v, g', g, (hO x hx).1, (hO x hx).2]
    have htβ := range_square_of_no_quartic (k i) D O hNo β hβ hβD hβO t
    change (g' t / v t) ^ 2 = 1 at htβ
    rw [hvt, div_pow, div_eq_one] at htβ
    exact htβ.symm
  · have hu : IsUnit ((p i ^ k i : ℕ) : ℤ_[2]) := by
      rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.prime_two.coprime_iff_not_dvd]
      exact fun hh => hpi ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp i)).mp
        (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hh)).symm
    obtain ⟨u, hu⟩ := hu
    have htr (D : Subgroup G) (hker : ∀ g ∈ D, χ g = 1 → f g = 1)
        (hsurj : Function.Surjective (χ ∘ D.subtype)) (s : G)
        (hs : s ∈ D) (hχs : (χ s).toAdd = 1) : g s = 1 := by
      obtain ⟨z, hz⟩ := hsurj (Multiplicative.ofAdd (↑u⁻¹ : ℤ_[2]))
      have hz' : (χ (z.1 ^ (p i ^ k i))).toAdd = 1 := by
        change χ z.1 = _ at hz
        rw [map_pow, hz]
        change (p i ^ k i) • (↑u⁻¹ : ℤ_[2]) = 1
        rw [nsmul_eq_mul, ← hu, Units.mul_inv]
      have hh : χ (s * (z.1 ^ (p i ^ k i))⁻¹) = 1 := by
        have he : χ s = χ (z.1 ^ (p i ^ k i)) := hχs.trans hz'.symm
        rw [map_mul, map_inv, he, mul_inv_cancel]
      have hsg := congrArg (fun a : A => e a i) (hker _ (D.mul_mem hs (D.inv_mem (D.pow_mem z.2 _))) hh)
      rw [map_one] at hsg
      change g (s * (z.1 ^ (p i ^ k i))⁻¹) = 1 at hsg
      have hpow : g z.1 ^ (p i ^ k i) = 1 := by
        change (p i ^ k i) • (g z.1).toAdd = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      simpa only [map_mul, map_inv, map_pow, hpow, inv_one, mul_one] using hsg
    rw [htr D hker hsurj s hs hχs, htr D' hker' hsurj' t ht hχt]


private theorem decomposition_isClosed {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (P : Ideal (𝓞 E)) :
    IsClosed (MulAction.stabilizer (E ≃ₐ[F] E) P : Set (E ≃ₐ[F] E)) := by
  letI : TopologicalSpace (𝓞 E) := ⊥
  letI : DiscreteTopology (𝓞 E) := ⟨rfl⟩
  letI : ContinuousSMul (E ≃ₐ[F] E) (𝓞 E) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro x
    let M : IntermediateField F E := F⟮(x : E)⟯
    letI : FiniteDimensional F M := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := F) (x : E))
    have h : M.fixingSubgroup ≤ MulAction.stabilizer (E ≃ₐ[F] E) x := by
      intro σ hσ
      rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
      exact RingOfIntegers.ext (hσ _ (mem_adjoin_simple_self F (x : E)))
    exact Subgroup.isOpen_mono h M.fixingSubgroup_isOpen
  have hi : (MulAction.stabilizer (E ≃ₐ[F] E) P : Set (E ≃ₐ[F] E)) =
      ⋂ x : 𝓞 E, {g : E ≃ₐ[F] E | g • x ∈ P ↔ x ∈ P} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_setOf_eq, SetLike.mem_coe, MulAction.mem_stabilizer_iff]
    constructor
    · intro hg x
      conv_lhs => rw [← hg]
      exact Ideal.smul_mem_pointwise_smul_iff
    · intro h
      ext x
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← h (g⁻¹ • x), smul_inv_smul]
  rw [hi]
  exact isClosed_iInter fun x => (isClosed_discrete {z : 𝓞 E | z ∈ P ↔ x ∈ P}).preimage
    (continuous_id.smul continuous_const)

private def oddInertia {F E : Type*} [Field F] [Field E] [Algebra F E] :
    Set (E ≃ₐ[F] E) :=
  {s | ∃ P : Ideal (𝓞 E), P.IsPrime ∧ P ≠ ⊥ ∧ (2 : 𝓞 E) ∉ P ∧
    s ∈ P.inertia (E ≃ₐ[F] E)}

private theorem cyclotomic_ker_fixes_hilbert {F E : Type*} [Field F] [Field E] [Algebra F E]
    (s : E ≃ₐ[F] E) (hs : cyclotomicLog F E s = 1)
    (P : Ideal (𝓞 E)) (hP : P.IsPrime)
    (h : ((2 : 𝓞 E) ∈ P ∧ s ∈ MulAction.stabilizer (E ≃ₐ[F] E) P) ∨
      (P ≠ ⊥ ∧ s ∈ P.inertia (E ≃ₐ[F] E))) :
    s ∈ ((splitHilbertField 2 (fixedField (cyclotomicLog F E).ker) E).restrictScalars F).fixingSubgroup := by
  let M := fixedField (cyclotomicLog F E).ker
  let s' : E ≃ₐ[M] E := AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun x =>
    x.2 ⟨s, hs⟩
  change s' ∈ (splitHilbertField 2 M E).fixingSubgroup
  rcases h with ⟨h₂, hD⟩ | ⟨hP0, hI⟩
  · exact fixes_splitHilbertField 2 s' P hP (by exact_mod_cast h₂) hD
  · exact inertia_fixes_splitHilbertField 2 s' P hP hP0 hI

private theorem abelian_restrict_bot {F E : Type*} [Field F] [Field E] [Algebra F E]
    (B : IntermediateField (⊥ : IntermediateField F E) E)
    (hB : IsAbelianExtension (⊥ : IntermediateField F E) B) :
    IsAbelianGalois F (B.restrictScalars F) := by
  let K : IntermediateField F E := ⊥
  let B' := B.restrictScalars F
  let e := IntermediateField.botEquiv F E
  letI : IsGalois K B := hB.1
  letI : IsMulCommutative (B ≃ₐ[K] B) := hB.2
  have hg : IsGalois F B' :=
    IsGalois.of_equiv_equiv (f := e.toRingEquiv) (g := RingEquiv.refl B)
      (by
        apply RingHom.ext
        intro x
        change algebraMap F B' (e x) = algebraMap K B x
        apply Subtype.ext
        change algebraMap F E (e x) = (x : E)
        exact congrArg Subtype.val (e.symm_apply_apply x))
  refine { hg with is_comm.comm := ?_ }
  intro s t
  let lift (σ : B' ≃ₐ[F] B') : B ≃ₐ[K] B :=
    AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun x => by
      rw [← e.symm_apply_apply x]
      exact σ.commutes (e x)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun (hB.2.is_comm.comm (lift s) (lift t)) x

set_option maxHeartbeats 650000 in
private theorem dyadic_agreement_of_no_quartic
    [TopologicalSpace (Multiplicative (ZMod 4))] [DiscreteTopology (Multiplicative (ZMod 4))]
    (P Q : Ideal (𝓞 (AlgebraicClosure BaseField.{u}))) [P.IsPrime] [Q.IsPrime]
    (hP : (2 : 𝓞 (AlgebraicClosure BaseField.{u})) ∈ P)
    (hQ : (2 : 𝓞 (AlgebraicClosure BaseField.{u})) ∈ Q)
    (hNo : let F := BaseField.{u}; let Ω := AlgebraicClosure F
      ∀ ψ : (Ω ≃ₐ[F] Ω) →* Multiplicative (ZMod 4), Continuous ψ →
        Function.Surjective ψ → (∀ g ∈ MulAction.stabilizer (Ω ≃ₐ[F] Ω) P, ψ g = 1) →
        (∀ g ∈ oddInertia, ψ g = 1) → False) :
    let F := BaseField.{u}
    let Ω := AlgebraicClosure F
    let χ := cyclotomicLog F Ω
    let M := fixedField χ.ker
    let L := (splitHilbertField 2 M Ω).restrictScalars F
    ∀ (s t : Ω ≃ₐ[F] Ω), s ∈ P.inertia (Ω ≃ₐ[F] Ω) →
      t ∈ Q.inertia (Ω ≃ₐ[F] Ω) → (χ s).toAdd = 1 → (χ t).toAdd = 1 →
      ∀ v ∈ maximalAbelianInside ⊥ L, (s ^ 2) v = (t ^ 2) v := by
  dsimp only
  intro s t hs ht hχs hχt
  let F := BaseField.{u}
  let Ω := AlgebraicClosure F
  let G := Ω ≃ₐ[F] Ω
  let χ := cyclotomicLog F Ω
  let M := fixedField χ.ker
  let L := (splitHilbertField 2 M Ω).restrictScalars F
  let K : IntermediateField F Ω := ⊥
  let D := MulAction.stabilizer G P
  let D' := MulAction.stabilizer G Q
  let A : IntermediateField K Ω := sSup {B : IntermediateField K Ω |
    B.restrictScalars F ≤ L ∧ IsAbelianExtension K B}
  let g : Ω ≃ₐ[F] Ω := (t ^ 2)⁻¹ * s ^ 2
  let g' : Ω ≃ₐ[K] Ω := AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun x => by
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp x.2
    change g (x : Ω) = (x : Ω)
    rw [← hy, g.commutes]
  have hg : g' ∈ A.fixingSubgroup := by
    rw [← Subgroup.zpowers_le, ← IntermediateField.le_iff_le]
    change sSup _ ≤ _
    refine sSup_le fun B hB => ?_
    rw [IntermediateField.le_iff_le, Subgroup.zpowers_le, IntermediateField.mem_fixingSubgroup_iff]
    intro v hv
    have hB' : B.restrictScalars F ≤ L ∧ IsAbelianExtension K B := hB
    let B' := B.restrictScalars F
    haveI : IsAbelianGalois F B' := abelian_restrict_bot B hB'.2
    let V : IntermediateField F Ω := F⟮v⟯
    letI : Algebra F V := V.algebra
    let hV : FiniteDimensional F V := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsIntegral.isIntegral (R := F) v)
    let C : IntermediateField F Ω := normalClosure F V Ω
    letI : Algebra F C := C.algebra
    let hC : FiniteDimensional F C := @normalClosure.is_finiteDimensional F V Ω _ _ _ _ _ hV
    letI : Fintype (C ≃ₐ[F] C) := @AlgEquiv.fintype F C _ _ _ hC
    letI : Finite (C ≃ₐ[F] C) := Finite.of_fintype _
    letI : DiscreteTopology (C ≃ₐ[F] C) := @krullTopology_discreteTopology_of_finiteDimensional F C _ _ _ hC
    have hCB : C ≤ B' := normalClosure_le_iff_of_normal.mpr
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hv))
    haveI : IsAbelianGalois F C := IsAbelianGalois.of_algHom (IntermediateField.inclusion hCB)
    let baseGroup : Group (C ≃ₐ[F] C) := inferInstance
    have hComm : IsMulCommutative (C ≃ₐ[F] C) := inferInstance
    letI : CommGroup (C ≃ₐ[F] C) := { baseGroup with mul_comm := hComm.is_comm.comm }
    let f := AlgEquiv.restrictNormalHom (F := F) (K₁ := Ω) C
    have hf := InfiniteGalois.restrictNormalHom_continuous C
    have hfix (a : G) (ha : a ∈ L.fixingSubgroup) : f a = 1 := by
      rw [IntermediateField.mem_fixingSubgroup_iff] at ha
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      exact (AlgEquiv.restrictNormal_apply C a x).trans (ha _ (hB'.1 (hCB x.2)))
    have hi (a : G) (ha : a ∈ oddInertia (F := F)) : χ a = 1 ∧ f a = 1 := by
      obtain ⟨R, hR, hR0, hR2, ha⟩ := ha
      letI := hR
      have hh := cyclotomicLog_of_odd_inertia R hR2 a ha
      exact ⟨hh, hfix a (cyclotomic_ker_fixes_hilbert a hh R hR (Or.inr ⟨hR0, ha⟩))⟩
    have hsurj : Function.Surjective (χ ∘ D.subtype) := by
      intro z
      obtain ⟨a, ha⟩ := cyclotomic_dyadic_surjective P hP z
      exact ⟨⟨a, Ideal.inertia_le_stabilizer P a.2⟩, ha⟩
    have hsurj' : Function.Surjective (χ ∘ D'.subtype) := by
      intro z
      obtain ⟨a, ha⟩ := cyclotomic_dyadic_surjective Q hQ z
      exact ⟨⟨a, Ideal.inertia_le_stabilizer Q a.2⟩, ha⟩
    have he := finite_abelian_square_agreement χ (continuous_cyclotomicLog F Ω) D D'
      (decomposition_isClosed P) oddInertia hNo f hf
      (fun a ha hχ => hfix a (cyclotomic_ker_fixes_hilbert a hχ P ‹P.IsPrime› (Or.inl ⟨hP, ha⟩)))
      (fun a ha hχ => hfix a (cyclotomic_ker_fixes_hilbert a hχ Q ‹Q.IsPrime› (Or.inl ⟨hQ, ha⟩)))
      hi hsurj hsurj' s t (Ideal.inertia_le_stabilizer P hs) (Ideal.inertia_le_stabilizer Q ht) hχs hχt
    have hfg : f g = 1 := by
      simp only [g, map_mul, map_inv, map_pow, he, inv_mul_cancel]
    let vC : C := ⟨v, IntermediateField.le_normalClosure V (mem_adjoin_simple_self F v)⟩
    exact (congrArg (fun a : C ≃ₐ[F] C => (a vC : Ω)) hfg ▸
      (AlgEquiv.restrictNormal_apply C g vC)).symm
  intro v hv
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg
  have h := hg v hv
  change (t ^ 2).symm ((s ^ 2) v) = v at h
  exact (AlgEquiv.symm_apply_eq (t ^ 2)).mp h


private theorem quartic_anti_elements {F E : Type*} [Field F] [Field E] [CharZero E]
    [Algebra F E] [IsGalois F E]
    [TopologicalSpace (Multiplicative (ZMod 4))] [DiscreteTopology (Multiplicative (ZMod 4))]
    (ψ : (E ≃ₐ[F] E) →* Multiplicative (ZMod 4)) (hψ : Continuous ψ)
    (hψsurj : Function.Surjective ψ) :
    let φ := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative.comp ψ
    ∃ (s : E ≃ₐ[F] E) (r y : E), ψ s = Multiplicative.ofAdd 1 ∧ r ≠ 0 ∧ y ≠ 0 ∧
      r ∈ fixedField φ.ker ∧ y ∈ fixedField ψ.ker ∧ s r = -r ∧ (s ^ 2) y = -y := by
  let φ := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative.comp ψ
  letI : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  have hφ : Continuous φ := (continuous_of_discreteTopology
    (f := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative)).comp hψ
  have hφclosed : IsClosed (φ.ker : Set (E ≃ₐ[F] E)) := isClosed_singleton.preimage hφ
  have hψclosed : IsClosed (ψ.ker : Set (E ≃ₐ[F] E)) := isClosed_singleton.preimage hψ
  obtain ⟨s, hs⟩ := hψsurj (Multiplicative.ofAdd 1)
  have hsn : s ∉ φ.ker := by
    change φ s ≠ 1
    simp only [φ, MonoidHom.comp_apply, hs]
    decide
  have hs2 : s ^ 2 ∈ φ.ker := by
    change φ (s ^ 2) = 1
    simp only [map_pow, φ, MonoidHom.comp_apply, hs]
    decide
  have hs2n : s ^ 2 ∉ ψ.ker := by
    change ψ (s ^ 2) ≠ 1
    rw [map_pow, hs]
    decide
  have hs4 : (s ^ 2) ^ 2 ∈ ψ.ker := by
    change ψ ((s ^ 2) ^ 2) = 1
    rw [map_pow, map_pow, hs]
    decide
  have extract (H : Subgroup (E ≃ₐ[F] E)) [H.Normal] (hH : IsClosed (H : Set (E ≃ₐ[F] E)))
      (a : E ≃ₐ[F] E) (ha : a ∉ H) (ha2 : a ^ 2 ∈ H) :
      ∃ x ≠ (0 : E), x ∈ fixedField H ∧ a x = -x := by
    have hn : a ∉ (fixedField H).fixingSubgroup := by
      rwa [InfiniteGalois.fixingSubgroup_fixedField (⟨H, hH⟩ : ClosedSubgroup (E ≃ₐ[F] E))]
    rw [IntermediateField.mem_fixingSubgroup_iff] at hn
    push_neg at hn
    obtain ⟨x, hx, hax⟩ := hn
    have hax' : a x ∈ fixedField H := by
      rw [← normal_iff_forall_map_eq'.mp (inferInstance : Normal F (fixedField H)) a]
      exact ⟨x, hx, rfl⟩
    refine ⟨x - a x, sub_ne_zero.mpr (Ne.symm hax), (fixedField H).sub_mem hx hax', ?_⟩
    rw [map_sub, show a (a x) = x from hx ⟨a ^ 2, ha2⟩, neg_sub]
  obtain ⟨r, hr0, hr, hrs⟩ := extract φ.ker hφclosed s hsn hs2
  obtain ⟨y, hy0, hy, hys⟩ := extract ψ.ker hψclosed (s ^ 2) hs2n hs4
  exact ⟨s, r, y, hs, hr0, hy0, hr, hy, hrs, hys⟩



private theorem baseT_norm :
    (baseT : BaseField.{u}) * baseConj (baseT : BaseField.{u}) = 8 := by
  have hh : baseConj (baseT : BaseField.{u}) = 1 - (baseT : BaseField.{u}) := by
    change baseConjHom ((1 + baseRoot) / 2) = 1 - ((1 + baseRoot) / 2)
    rw [map_div₀, map_add, map_one, baseConjHom_root, map_ofNat]
    ring
  rw [hh]
  have ht := congrArg (fun x : 𝓞 (BaseField.{u}) => (x : BaseField.{u})) baseT_sq
  change (baseT : BaseField.{u}) ^ 2 - (baseT : BaseField.{u}) + 8 = 0 at ht
  linear_combination -ht

private theorem inertia_fixes_integral_square_root_of_nonmem {F E : Type*} [Field F] [Field E]
    [Algebra F E] (P : Ideal (𝓞 E)) [P.IsPrime] (h2 : (2 : 𝓞 E) ∉ P)
    (g : E ≃ₐ[F] E) (hg : g ∈ P.inertia (E ≃ₐ[F] E))
    (x : 𝓞 E) (hx : x ^ 2 ∉ P) (hfix : g ((x : E) ^ 2) = (x : E) ^ 2) :
    g (x : E) = (x : E) := by
  rw [map_pow] at hfix
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hfix with h | h
  · exact h
  · have h' : g • x = -x := RingOfIntegers.ext h
    have hP := hg x
    rw [h'] at hP
    have hm : (2 : 𝓞 E) * x ∈ P := by
      convert P.neg_mem hP using 1 <;> ring
    exact ((‹P.IsPrime›.mem_or_mem hm).elim h2 (fun hx' => hx (Ideal.pow_mem_of_mem P hx' 2 (by decide)))).elim

private theorem baseT_root_odd_fixed {E : Type*} [Field E] [Algebra BaseField.{u} E]
    (x : E) (hx : x ^ 2 = algebraMap BaseField E (baseT : BaseField.{u}))
    (g : E ≃ₐ[BaseField.{u}] E) (hg : g ∈ oddInertia) : g x = x := by
  obtain ⟨P, hP, _, h2, hg⟩ := hg
  letI := hP
  let t := RingOfIntegers.mapRingHom (algebraMap BaseField E) baseT
  let xi : 𝓞 E := ⟨x, IsIntegral.of_pow (by decide : 0 < 2) (hx ▸ t.2)⟩
  have hxi : xi ^ 2 = t := RingOfIntegers.ext hx
  have ht : t ^ 2 - t + 8 = 0 := by
    simpa only [map_add, map_sub, map_pow, map_ofNat, map_zero] using
      congrArg (RingOfIntegers.mapRingHom (algebraMap BaseField E)) baseT_sq
  apply inertia_fixes_integral_square_root_of_nonmem P h2 g hg xi
  · rw [hxi]
    intro h
    have h8 : (8 : 𝓞 E) ∈ P := by
      convert P.sub_mem h (Ideal.pow_mem_of_mem P h 2 (by decide)) using 1
      linear_combination ht
    have hh : (2 : 𝓞 E) ^ 3 ∈ P := by convert h8 using 1 <;> norm_num
    exact h2 (hP.mem_of_pow_mem 3 hh)
  · change g (x ^ 2) = x ^ 2
    rw [hx, g.commutes]

private theorem rational_odd_inertia_fixes_base_away_31 {E : Type*} [Field E] [CharZero E]
    [Algebra ℚ E] [Algebra BaseField.{u} E] [IsScalarTower ℚ BaseField.{u} E]
    (P : Ideal (𝓞 E)) [P.IsPrime] (h2 : (2 : 𝓞 E) ∉ P) (h31 : (31 : 𝓞 E) ∉ P)
    (g : E ≃ₐ[ℚ] E) (hg : g ∈ P.inertia (E ≃ₐ[ℚ] E)) :
    ∀ d : BaseField.{u}, g (algebraMap BaseField E d) = algebraMap BaseField E d := by
  let r := algebraMap BaseField E (baseRoot : BaseField.{u})
  have hr : r ^ 2 = -31 := by
    have he := congrArg (algebraMap BaseField E) baseRoot_sq.{u}
    simp only [map_add, map_pow, map_ofNat, map_zero] at he
    exact eq_neg_of_add_eq_zero_left he
  let ri : 𝓞 E := ⟨r, IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [hr]
    exact (show IsIntegral ℤ ((31 : 𝓞 E) : E) from (31 : 𝓞 E).2).neg)⟩
  have hri : ri ^ 2 = -31 := RingOfIntegers.ext hr
  have hgr : g r = r := inertia_fixes_integral_square_root_of_nonmem P h2 g hg ri
    (by rw [hri]; exact fun h => h31 (by simpa only [neg_neg] using P.neg_mem h))
    (by change g (r ^ 2) = r ^ 2; rw [hr, map_neg, map_ofNat])
  intro d
  obtain ⟨a, b, rfl⟩ := base_coords d
  simp only [map_add, map_mul, ← IsScalarTower.algebraMap_apply ℚ BaseField E, g.commutes]
  rw [show g (algebraMap BaseField E baseRoot) = _ from hgr]

private theorem rational_relative_squareclass {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    [IsGalois ℚ E] [Algebra BaseField.{u} E] [IsScalarTower ℚ BaseField.{u} E]
    (q : ℚ) (hq : q ≠ 0) (z : E) (hz : z ^ 2 = algebraMap ℚ E q)
    (hfix : ∀ g ∈ oddInertia (F := BaseField.{u}), g z = z) :
    ∃ (a : BaseField.{u}) (ε : ℤ) (m : ℕ), a ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧ (m = 1 ∨ m = 2) ∧
      algebraMap ℚ BaseField q = (ε : BaseField) * (m : BaseField) * a ^ 2 := by
  obtain ⟨a, ε, m, ha, hε, hmS, hm, hq'⟩ :=
    rational_squareclass_supported {2,31} q hq z hz (by
      intro l hl hlS P hP hPp g hg
      letI := hP
      have hlP := (rational_ideal_nat_mem P l l hPp).mpr (dvd_refl _)
      have hP0 : P ≠ ⊥ := fun h =>
        (Nat.cast_ne_zero.mpr hl.ne_zero) (Ideal.mem_bot.mp (h ▸ hlP))
      have h2 : (2 : 𝓞 E) ∉ P := fun h => by
        have he := (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp
          ((rational_ideal_nat_mem P l 2 hPp).mp h)
        exact hlS (by simp [he])
      have h31 : (31 : 𝓞 E) ∉ P := fun h => by
        have he := (Nat.prime_dvd_prime_iff_eq hl (by decide : Nat.Prime 31)).mp
          ((rational_ideal_nat_mem P l 31 hPp).mp h)
        exact hlS (by simp [he])
      let g' : E ≃ₐ[BaseField.{u}] E := AlgEquiv.ofRingEquiv (f := g.toRingEquiv)
        (rational_odd_inertia_fixes_base_away_31 P h2 h31 g hg)
      exact hfix g' ⟨P, hP, hP0, h2, hg⟩)
  have hmd : m ∣ 62 := by
    rw [← Nat.prod_primeFactors_of_squarefree hm]
    have hprod : (∏ l ∈ ({2,31} : Finset ℕ), l) = 62 := by decide
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ (fun l => l) hmS
  have hmc : m = 1 ∨ m = 2 ∨ m = 31 ∨ m = 62 := by
    have hmem : m ∈ Nat.divisors 62 := Nat.mem_divisors.mpr ⟨hmd, by decide⟩
    have he : Nat.divisors 62 = {1,2,31,62} := by decide
    simpa [he] using hmem
  let F := BaseField.{u}
  let a' : F := algebraMap ℚ F a
  have ha' : a' ≠ 0 := by simpa [a'] using (algebraMap ℚ F).injective.ne ha
  have hqF : algebraMap ℚ F q = (ε : F) * (m : F) * a' ^ 2 := by
    rw [hq', map_mul, map_mul, map_intCast, map_natCast, map_pow]
  have hr0 : (baseRoot : BaseField.{u}) ≠ 0 := by
    intro h
    have hh := baseRoot_sq.{u}
    rw [h] at hh
    norm_num at hh
  rcases hmc with rfl | rfl | rfl | rfl
  · exact ⟨a', ε, 1, ha', hε, Or.inl rfl, hqF⟩
  · exact ⟨a', ε, 2, ha', hε, Or.inr rfl, hqF⟩
  · refine ⟨a' * baseRoot, -ε, 1, mul_ne_zero ha' hr0, ?_, Or.inl rfl, ?_⟩
    · rcases hε with rfl | rfl <;> decide
    · rw [hqF, Int.cast_neg, Nat.cast_one, mul_pow]
      push_cast
      linear_combination (ε : BaseField.{u}) * a' ^ 2 * baseRoot_sq
  · refine ⟨a' * baseRoot, -ε, 2, mul_ne_zero ha' hr0, ?_, Or.inr rfl, ?_⟩
    · rcases hε with rfl | rfl <;> decide
    · rw [hqF, Int.cast_neg, mul_pow]
      push_cast
      linear_combination 2 * (ε : BaseField.{u}) * a' ^ 2 * baseRoot_sq

private theorem relative_squareclass {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    [IsGalois ℚ E] [Algebra BaseField.{u} E] [IsScalarTower ℚ BaseField.{u} E] [IsAlgClosed E]
    (d : BaseField.{u}) (hd : d ≠ 0) (z : E) (hz : z ^ 2 = algebraMap BaseField E d)
    (hfix : ∀ g ∈ oddInertia (F := BaseField.{u}), g z = z) :
    ∃ (a : BaseField.{u}) (ε : ℤ) (m j : ℕ), a ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧
      (m = 1 ∨ m = 2) ∧ (j = 0 ∨ j = 1) ∧
      d = (ε : BaseField) * (m : BaseField) * (baseT : BaseField) ^ j * a ^ 2 := by
  let F := BaseField.{u}
  let t : F := baseT
  have ht0 : t ≠ 0 := by
    intro ht
    have hn : t * baseConj t = 8 := baseT_norm
    rw [ht, zero_mul] at hn
    norm_num at hn
  obtain ⟨q, b, m, _, _, hm, hq, hn⟩ := relative_root_norm_support d hd z hz
    (fun P hP hP0 h2 g hg => hfix g ⟨P,hP,hP0,h2,hg⟩)
  have descend (d' : F) (hd' : d' ≠ 0) (z' : E) (hz' : z' ^ 2 = algebraMap F E d')
      (hf' : ∀ g ∈ oddInertia (F := F), g z' = z') (c : ℚ)
      (hc : d' * baseConj d' = (algebraMap ℚ F c) ^ 2) :
      ∃ (a : F) (ε : ℤ) (m : ℕ), a ≠ 0 ∧ (ε = 1 ∨ ε = -1) ∧ (m = 1 ∨ m = 2) ∧
        d' = (ε : F) * (m : F) * a ^ 2 := by
    obtain ⟨v, hv, w, hw, hdw⟩ := square_norm_descent baseConj baseConjHom_invol
      baseConj_fixed d' hd' c hc
    let w' := algebraMap F E w
    have hw' : w' ≠ 0 := by simpa [w'] using (algebraMap F E).injective.ne hw
    obtain ⟨a, ε, m', ha, hε, hm', he⟩ := rational_relative_squareclass v hv (z' / w') (by
      rw [div_pow, hz', hdw, map_mul, map_pow, ← IsScalarTower.algebraMap_apply ℚ F E]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ hw'))
      (by intro g hg; rw [map_div₀, hf' g hg, g.commutes])
    refine ⟨a * w, ε, m', mul_ne_zero ha hw, hε, hm', ?_⟩
    rw [hdw, he, mul_pow, mul_assoc]
  rcases hm with rfl | rfl
  · have he : d * baseConj d = (algebraMap ℚ F b) ^ 2 := by
      rw [← hn, hq, Nat.cast_one, one_mul, map_pow]
    obtain ⟨a, ε, m, ha, hε, hm, he'⟩ := descend d hd z hz hfix _ he
    exact ⟨a, ε, m, 0, ha, hε, hm, Or.inl rfl, by simpa only [pow_zero, mul_one] using he'⟩
  · obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F E t) zero_lt_two
    have hr0 : r ≠ 0 := fun h => (algebraMap F E).injective.ne ht0 (by simpa [h] using hr.symm)
    have he : (d / t) * baseConj (d / t) = (algebraMap ℚ F (b / 2)) ^ 2 := by
      rw [map_div₀, div_mul_div_comm, show t * baseConj t = 8 from baseT_norm,
        ← hn, hq, map_mul, map_pow, map_natCast, map_div₀, map_ofNat, div_pow]
      push_cast
      ring
    obtain ⟨a, ε, m, ha, hε, hm, he'⟩ := descend (d / t) (div_ne_zero hd ht0) (z / r)
      (by rw [div_pow, hz, hr, map_div₀]) (by intro g hg; rw [map_div₀, hfix g hg,
        baseT_root_odd_fixed r hr g hg]) _ he
    refine ⟨a, ε, m, 1, ha, hε, hm, Or.inr rfl, ?_⟩
    have h := (div_eq_iff ht0).mp he'
    rw [h, pow_one]
    ring

private theorem reference_norm {R : Type*} [CommRing R] (t r : R)
    (ht : t ^ 2 - t + 8 = 0) (hr : r ^ 2 = t) :
    (t + (2 + 2 * t) * r) * (t - (2 + 2 * t) * r) = ((6 - t) * r) ^ 2 := by
  linear_combination (-(2 + 2 * t) ^ 2 - (6 - t) ^ 2) * hr - 5 * t * ht

private theorem baseT_away_two {E : Type*} [Field E] [Algebra BaseField.{u} E]
    (P : Ideal (𝓞 E)) [P.IsPrime] (h2 : (2 : 𝓞 E) ∉ P) :
    RingOfIntegers.mapRingHom (algebraMap BaseField E) (baseT : 𝓞 (BaseField.{u})) ∉ P := by
  let t := RingOfIntegers.mapRingHom (algebraMap BaseField E) baseT
  have ht : t ^ 2 - t + 8 = 0 := by
    simpa only [map_add, map_sub, map_pow, map_ofNat, map_zero] using
      congrArg (RingOfIntegers.mapRingHom (algebraMap BaseField E)) baseT_sq
  intro h
  have h8 : (8 : 𝓞 E) ∈ P := by
    convert P.sub_mem h (Ideal.pow_mem_of_mem P h 2 (by decide)) using 1
    linear_combination ht
  have hh : (2 : 𝓞 E) ^ 3 ∈ P := by convert h8 using 1 <;> norm_num
  exact h2 (‹P.IsPrime›.mem_of_pow_mem 3 hh)

private theorem reference_root_odd_fixed {E : Type*} [Field E] [CharZero E]
    [Algebra BaseField.{u} E] (r x : E)
    (hr : r ^ 2 = algebraMap BaseField E (baseT : BaseField.{u}))
    (hx : x ^ 2 = algebraMap BaseField E (baseT : BaseField.{u}) +
      (2 + 2 * algebraMap BaseField E (baseT : BaseField.{u})) * r)
    (g : E ≃ₐ[BaseField.{u}] E) (hg : g ∈ oddInertia) : g x = x := by
  have hgr := baseT_root_odd_fixed r hr g hg
  obtain ⟨P, hP, _, h2, hg⟩ := hg
  letI := hP
  let t := RingOfIntegers.mapRingHom (algebraMap BaseField E) baseT
  let ri : 𝓞 E := ⟨r, IsIntegral.of_pow (by decide : 0 < 2) (hr ▸ t.2)⟩
  let α : 𝓞 E := t + (2 + 2 * t) * ri
  let β : 𝓞 E := t - (2 + 2 * t) * ri
  let k : 𝓞 E := (6 - t) * ri
  let xi : 𝓞 E := ⟨x, IsIntegral.of_pow (by decide : 0 < 2) (hx ▸ α.2)⟩
  have hxi : xi ^ 2 = α := RingOfIntegers.ext hx
  have hxA : x ^ 2 = (α : E) := hx
  have ht : t ^ 2 - t + 8 = 0 := by
    simpa only [map_add, map_sub, map_pow, map_ofNat, map_zero] using
      congrArg (RingOfIntegers.mapRingHom (algebraMap BaseField E)) baseT_sq
  have hri : ri ^ 2 = t := RingOfIntegers.ext hr
  have hab : α * β = k ^ 2 := reference_norm t ri ht hri
  have hfixT : g (t : E) = (t : E) := g.commutes _
  have hfixA : g (α : E) = (α : E) := by
    change g ((t : E) + (2 + 2 * (t : E)) * r) = _
    simp only [map_add, map_mul, map_ofNat, hfixT, hgr]
    rfl
  have hfixB : g (β : E) = (β : E) := by
    change g ((t : E) - (2 + 2 * (t : E)) * r) = _
    simp only [map_sub, map_add, map_mul, map_ofNat, hfixT, hgr]
    rfl
  have hfixK : g (k : E) = (k : E) := by
    change g ((6 - (t : E)) * r) = _
    simp only [map_mul, map_sub, map_ofNat, hfixT, hgr]
    rfl
  have hnonzero : (k : E) ≠ 0 := by
    change (6 - (t : E)) * r ≠ 0
    have hr0 : r ≠ 0 := by
      intro h
      have he : ri = 0 := RingOfIntegers.ext h
      rw [he, zero_pow (by decide : 2 ≠ 0)] at hri
      apply baseT_away_two P h2
      change t ∈ P
      rw [← hri]
      exact P.zero_mem
    have ht6 : (6 : E) - (t : E) ≠ 0 := by
      intro h
      have he : t = 6 := RingOfIntegers.ext (sub_eq_zero.mp h).symm
      rw [he] at ht
      norm_num at ht
    exact mul_ne_zero ht6 hr0
  have hk := congrArg (fun a : 𝓞 E => (a : E)) hab
  change (α : E) * (β : E) = (k : E) ^ 2 at hk
  have hx0 : x ≠ 0 := by
    intro h
    rw [← hxA, h, zero_pow (by decide : 2 ≠ 0), zero_mul] at hk
    exact hnonzero (eq_zero_of_pow_eq_zero hk.symm)
  by_cases hα : α ∈ P
  · have hβ : β ∉ P := by
      intro h
      have hh : (2 : 𝓞 E) * t ∈ P := by
        convert P.add_mem hα h using 1 <;> dsimp [α, β] <;> ring
      exact (hP.mem_or_mem hh).elim h2 (baseT_away_two P h2)
    have hz : ((k : E) / x) ^ 2 = (β : E) := by
      rw [div_pow, ← hk, ← hxA, mul_comm]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ hx0)
    let zi : 𝓞 E := ⟨(k : E) / x, IsIntegral.of_pow (by decide : 0 < 2) (by rw [hz]; exact β.2)⟩
    have hzi : zi ^ 2 = β := RingOfIntegers.ext hz
    have hgz := inertia_fixes_integral_square_root_of_nonmem P h2 g hg zi
      (hzi ▸ hβ) (by change g (((k : E) / x) ^ 2) = ((k : E) / x) ^ 2; rw [hz, hfixB])
    change g ((k : E) / x) = (k : E) / x at hgz
    rw [map_div₀, hfixK] at hgz
    simp only [div_eq_mul_inv] at hgz
    exact inv_injective (mul_left_cancel₀ hnonzero hgz)
  · exact inertia_fixes_integral_square_root_of_nonmem P h2 g hg xi
      (hxi ▸ hα) (by change g (x ^ 2) = x ^ 2; rw [hxA, hfixA])

private theorem dyadic_twists_fixed_model {E : Type u} [Field E] [CharZero E] [Algebra ℚ E]
    [IsGalois ℚ E] [Algebra BaseField.{u} E]
    (P : Ideal (𝓞 E)) [P.IsPrime] (h2 : (2 : 𝓞 E) ∈ P)
    (hP : RingOfIntegers.mapRingHom (algebraMap BaseField E) baseT ∉ P)
    (r x : 𝓞 E) (hfix : ∀ g ∈ MulAction.stabilizer (E ≃ₐ[BaseField.{u}] E) P,
      g (r : E) = r ∧ g (x : E) = x) :
    let t := RingOfIntegers.mapRingHom (algebraMap BaseField E) baseT
    (∀ (ε : ℤ) (m j : ℕ), (ε = 1 ∨ ε = -1) → (m = 1 ∨ m = 2) →
      (j = 0 ∨ j = 1) → x ^ 2 = (ε : 𝓞 E) * m * t ^ j → ε = 1 ∧ m = 1) ∧
    (r ^ 2 = t → ∀ (ε : ℤ) (m : ℕ), (ε = 1 ∨ ε = -1) → (m = 1 ∨ m = 2) →
      x ^ 2 ≠ (ε : 𝓞 E) * m * (t + (2 + 2 * t) * r)) := by
  let t := RingOfIntegers.mapRingHom (algebraMap BaseField E) baseT
  obtain ⟨D, hD, hD0, f, Q, hQ, h2Q, heQ, hres, hcomap, t', r', x', ht', hr', hx'⟩ :=
    finite_split_dyadic_model P h2 t r x (by
      intro s hs
      have hb := rational_dyadic_decomposition_fixes_base P h2 s hs
      let g : E ≃ₐ[BaseField.{u}] E := AlgEquiv.ofRingEquiv (f := s.toRingEquiv) hb
      obtain ⟨hr, hx⟩ := hfix g hs
      exact ⟨RingOfIntegers.ext (hb _), RingOfIntegers.ext hr, RingOfIntegers.ext hx⟩)
  letI := hQ
  let fI := RingOfIntegers.mapRingHom f
  have fi : Function.Injective fI := fun _ _ hx => RingOfIntegers.ext (f.injective
    (congrArg (fun a : 𝓞 E => (a : E)) hx))
  have htQ : t' ∉ Q := by
    rw [hcomap, Ideal.mem_comap]
    change RingOfIntegers.mapRingHom f t' ∉ P
    rw [ht']
    exact hP
  have htt : t' ^ 2 - t' + 8 = 0 := by
    apply fi
    simp only [map_add, map_sub, map_pow, map_ofNat, map_zero, show fI t' = t from ht']
    simpa only [map_add, map_sub, map_pow, map_ofNat, map_zero] using
      congrArg (RingOfIntegers.mapRingHom (algebraMap BaseField E)) baseT_sq
  refine ⟨?_, ?_⟩
  · intro ε m j hε hm hj hx
    have hh : x' ^ 2 = (ε : 𝓞 D) * m * t' ^ j := fi (by
      simpa only [map_mul, map_pow, map_intCast, map_natCast, show fI t' = t from ht',
        show fI x' = x from hx'] using hx)
    have htj : t' ^ j - 1 ∈ Q ^ 2 := by
      rcases hj with rfl | rfl
      · simp
      · simpa only [pow_one] using dyadic_t_near_one Q h2Q t' htt htQ
    obtain ⟨hn, h2n, hn2⟩ := dyadic_bad_twists Q h2Q heQ (t' ^ j) htj
    rcases hε with rfl | rfl <;> rcases hm with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact (h2n x' (by push_cast at hh; simpa using hh)).elim
    · exact (hn x' (by push_cast at hh; simpa using hh)).elim
    · exact (hn2 x' (by push_cast at hh; simpa using hh)).elim
  · intro hr ε m hε hm hx
    have hrr : r' ^ 2 = t' := fi (by
      simpa only [map_pow, show fI r' = r from hr', show fI t' = t from ht'] using hr)
    have hh : x' ^ 2 = (ε : 𝓞 D) * m * (t' + (2 + 2 * t') * r') := fi (by
      simpa only [map_mul, map_add, map_pow, map_intCast, map_natCast, map_ofNat,
        show fI t' = t from ht', show fI r' = r from hr', show fI x' = x from hx'] using hx)
    obtain ⟨h1n, hn, h2n, hn2⟩ := dyadic_reference_quartic Q h2Q heQ hres t' r' htt htQ hrr
    rcases hε with rfl | rfl <;> rcases hm with rfl | rfl
    · exact h1n x' (by push_cast at hh; simpa using hh)
    · exact h2n x' (by push_cast at hh; simpa using hh)
    · exact hn x' (by push_cast at hh; simpa using hh)
    · exact hn2 x' (by push_cast at hh; simpa using hh)

private theorem fixed_scalar {F E : Type*} [Field F] [Field E] [Algebra F E]
    [IsGalois F E] (x : E) (hx : ∀ g : E ≃ₐ[F] E, g x = x) :
    ∃ a : F, algebraMap F E a = x := by
  apply IntermediateField.mem_bot.mp
  exact (InfiniteGalois.mem_bot_iff_fixed x).2 hx

set_option maxHeartbeats 950000 in
private theorem no_dyadic_quartic
    [TopologicalSpace (Multiplicative (ZMod 4))] [DiscreteTopology (Multiplicative (ZMod 4))]
    (P : Ideal (𝓞 (AlgebraicClosure BaseField.{u}))) [P.IsPrime]
    (h2 : (2 : 𝓞 (AlgebraicClosure BaseField.{u})) ∈ P)
    (htP : RingOfIntegers.mapRingHom (algebraMap BaseField.{u} (AlgebraicClosure BaseField.{u})) baseT ∉ P) :
    let F := BaseField.{u}; let Ω := AlgebraicClosure F
    ∀ ψ : (Ω ≃ₐ[F] Ω) →* Multiplicative (ZMod 4), Continuous ψ →
      Function.Surjective ψ → (∀ g ∈ MulAction.stabilizer (Ω ≃ₐ[F] Ω) P, ψ g = 1) →
      (∀ g ∈ oddInertia, ψ g = 1) → False := by
  dsimp only
  intro ψ hψ hsurj hD hO
  let F := BaseField.{u}
  let Ω := AlgebraicClosure F
  letI : Algebra.IsAlgebraic ℚ F := NumberField.isAlgebraic F
  letI : IsAlgClosure ℚ Ω :=
    ⟨AlgebraicClosure.isAlgClosed F, Algebra.IsAlgebraic.trans ℚ F Ω⟩
  letI : IsGalois ℚ Ω := IsAlgClosure.isGalois ℚ Ω
  let G := Ω ≃ₐ[F] Ω
  let red := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative
  let φ := red.comp ψ
  let K := fixedField φ.ker
  let D := MulAction.stabilizer G P
  obtain ⟨s, r₀, y, hs, hr₀, hy₀, hrK₀, hy, hsr₀, hsy⟩ := quartic_anti_elements ψ hψ hsurj
  have fixed (g : G) (hg : ψ g = 1) (v : Ω) (hv : v ∈ fixedField ψ.ker) : g v = v :=
    (IntermediateField.mem_fixedField_iff _ _).1 hv g hg
  have fixedK (g : G) (hg : ψ g = 1) (v : Ω) (hv : v ∈ K) : g v = v :=
    (IntermediateField.mem_fixedField_iff _ _).1 hv g (by change red (ψ g) = 1; rw [hg, map_one])
  have heven (g : G) (hg : g ∈ φ.ker) : ψ g = 1 ∨ ψ g = Multiplicative.ofAdd 2 := by
    have h : ∀ a : Multiplicative (ZMod 4), red a = 1 → a = 1 ∨ a = Multiplicative.ofAdd 2 := by decide
    exact h (ψ g) hg
  have hs2 : s ^ 2 ∈ φ.ker := by
    change red (ψ (s ^ 2)) = 1
    rw [map_pow, hs]
    decide
  have factor (g : G) : g ∈ φ.ker ∨ s⁻¹ * g ∈ φ.ker := by
    have h : ∀ a : Multiplicative (ZMod 4), red a = 1 ∨
        red ((Multiplicative.ofAdd (1 : ZMod 4))⁻¹ * a) = 1 := by decide
    have hh := h (ψ g)
    change red (ψ g) = 1 ∨ red (ψ (s⁻¹ * g)) = 1
    simpa only [map_mul, map_inv, hs] using hh
  have fixed_inner (v : Ω) (hv : v ∈ K) (hsv : s v = v) : ∃ a : F, algebraMap F Ω a = v := by
    apply fixed_scalar
    intro g
    rcases factor g with hg | hg
    · exact (IntermediateField.mem_fixedField_iff _ _).1 hv g hg
    · have hh := (IntermediateField.mem_fixedField_iff _ _).1 hv (s⁻¹ * g) hg
      change s.symm (g v) = v at hh
      exact ((AlgEquiv.symm_apply_eq s).mp hh).trans hsv
  obtain ⟨d, hd⟩ := fixed_inner (r₀ ^ (2 : ℕ)) (by simpa only [pow_two] using K.mul_mem hrK₀ hrK₀) (by rw [map_pow, hsr₀, neg_sq])
  have hd₀ : d ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact hr₀ (eq_zero_of_pow_eq_zero (n := 2) hd.symm)
  obtain ⟨a, ε, m, j, ha, hε, hm, hj, hclass⟩ := relative_squareclass d hd₀ r₀ hd.symm
    (fun g hg => fixedK g (hO g hg) r₀ hrK₀)
  let t := RingOfIntegers.mapRingHom (algebraMap F Ω) baseT
  let a' := algebraMap F Ω a
  have ha' : a' ≠ 0 := by simpa [a'] using (algebraMap F Ω).injective.ne ha
  let r := r₀ / a'
  have hr : r ^ 2 = (ε : Ω) * (m : Ω) * (t : Ω) ^ j := by
    change (r₀ / a') ^ (2 : ℕ) = _
    have hsq : r₀ ^ (2 : ℕ) = algebraMap F Ω d := hd.symm
    rw [div_pow, hsq, hclass, map_mul, map_mul, map_mul,
      map_intCast, map_natCast, map_pow, map_pow]
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ ha')
  have hrK : r ∈ K := K.div_mem hrK₀ (K.algebraMap_mem a)
  have hr0 : r ≠ 0 := div_ne_zero hr₀ ha'
  have hsr : s r = -r := by
    change s (r₀ / a') = -(r₀ / a')
    rw [map_div₀, hsr₀, show s a' = a' from s.commutes a, neg_div]
  let ri₀ : 𝓞 Ω := ⟨r, IsIntegral.of_pow (by decide : 0 < 2)
    (hr ▸ (show IsIntegral ℤ (((ε : 𝓞 Ω) * (m : 𝓞 Ω) * t ^ j : 𝓞 Ω) : Ω) from
      ((ε : 𝓞 Ω) * (m : 𝓞 Ω) * t ^ j).2))⟩
  have hri : ri₀ ^ 2 = (ε : 𝓞 Ω) * m * t ^ j := RingOfIntegers.ext hr
  obtain ⟨hε1, hm1⟩ := (dyadic_twists_fixed_model P h2 htP ri₀ ri₀ (by
    intro g hg; exact ⟨fixedK g (hD g hg) r hrK, fixedK g (hD g hg) r hrK⟩)).1 ε m j hε hm hj hri
  have hj1 : j = 1 := hj.resolve_left (by
    intro hj0
    have he : r ^ 2 = (1 : Ω) ^ 2 := by simpa [hε1, hm1, hj0] using hr
    have hfix : s r = r := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hh | hh
      · rw [hh, map_one]
      · rw [hh, map_neg, map_one]
    exact hr0 (by linear_combination (hfix) / (-2) + hsr / 2))
  have hr2 : r ^ 2 = (t : Ω) := by simpa [hε1, hm1, hj1] using hr
  let ri := ri₀
  have hsy' : s (s y) = -y := hsy
  have y_even (g : G) (hg : g ∈ φ.ker) :
      (g y = y ∧ g (s y) = s y) ∨ (g y = -y ∧ g (s y) = -(s y)) := by
    have hmem (g : G) (hg : ψ g = 1) : g (s y) = s y := by
      have hs' : ψ (s⁻¹ * g * s) = 1 := by rw [map_mul, map_mul, map_inv, hg, mul_one, inv_mul_cancel]
      exact (AlgEquiv.symm_apply_eq s).mp (fixed _ hs' y hy)
    rcases heven g hg with hh | hh
    · exact Or.inl ⟨fixed g hh y hy, hmem g hh⟩
    · let a := (s ^ 2)⁻¹ * g
      have ha : ψ a = 1 := by
        change ψ ((s ^ 2)⁻¹ * g) = 1
        rw [map_mul, map_inv, map_pow, hs, hh]
        decide
      have hga : s ^ 2 * a = g := by dsimp [a]; group
      have ha1 := fixed a ha y hy
      have ha2 := hmem a ha
      right
      rw [← hga]
      change (s ^ 2) (a y) = -y ∧ (s ^ 2) (a (s y)) = -(s y)
      have hh : (s ^ 2) (s y) = s ((s ^ 2) y) := rfl
      rw [ha1, ha2, hh, hsy, map_neg]
      exact ⟨rfl, rfl⟩
  have hδ : y ^ 2 ∈ K := (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => by
    rw [map_pow]
    rcases y_even g hg with hh | hh
    · rw [hh.1]
    · rw [hh.1, neg_sq]
  have hprodK : y * s y ∈ K := (IntermediateField.mem_fixedField_iff _ _).2 fun g hg => by
    rw [map_mul]
    rcases y_even g hg with hh | hh
    · rw [hh.1, hh.2]
    · rw [hh.1, hh.2, neg_mul_neg]
  obtain ⟨b, hb⟩ := fixed_inner (y * s y / r) (K.div_mem hprodK hrK) (by
    rw [map_div₀, map_mul, hsy', hsr, mul_neg, div_neg, neg_div, neg_neg, mul_comm (s y) y])
  have hb' : algebraMap F Ω b * r = y * s y := (eq_div_iff hr0).mp hb
  let rK : K := ⟨r, hrK⟩
  let tK : K := algebraMap F K baseT
  let c := s.restrictNormal K
  have hc (x : K) : (c x : Ω) = s (x : Ω) := AlgEquiv.restrictNormal_apply K s x
  have hc2 (x : K) : c (c x) = x := Subtype.ext (by
    rw [hc, hc]
    exact (IntermediateField.mem_fixedField_iff _ _).1 x.2 (s ^ 2) hs2)
  have hcfix (x : K) (hx : c x = x) : ∃ a : F, algebraMap F K a = x := by
    obtain ⟨v, hv⟩ := fixed_inner (x : Ω) x.2 (by rw [← hc, hx])
    exact ⟨v, Subtype.ext hv⟩
  have hcr : c rK = -rK := Subtype.ext ((hc rK).trans hsr)
  have hct : c tK = tK := c.commutes _
  have htr : rK ^ 2 = tK := Subtype.ext hr2
  have htK : tK ^ 2 - tK + 8 = 0 := by
    simpa only [map_pow, map_sub, map_add, map_ofNat, map_zero] using
      congrArg (algebraMap F K) (congrArg (fun v : 𝓞 F => (v : F)) baseT_sq)
  let α := tK + (2 + 2 * tK) * rK
  let δ : K := ⟨y ^ 2, hδ⟩
  have hα : α * c α = ((6 - tK) * rK) ^ 2 := by
    have he : c α = tK - (2 + 2 * tK) * rK := by
      dsimp [α]
      rw [map_add, map_mul, map_add, map_ofNat, map_mul, map_ofNat, hct, hcr]
      ring
    rw [he]
    exact reference_norm tK rK htK htr
  have hδ' : δ * c δ = (algebraMap F K b * rK) ^ 2 := by
    apply Subtype.ext
    rw [show ((δ * c δ : K) : Ω) = y ^ 2 * (c δ : Ω) from rfl, hc]
    change y ^ 2 * s (y ^ 2) = (algebraMap F Ω b * r) ^ 2
    rw [map_pow, ← mul_pow, hb']
  have ht6 : (6 : K) - tK ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h] at htK
    norm_num at htK
  have hrK0 : rK ≠ 0 := fun h => hr0 (congrArg Subtype.val h)
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, zero_mul] at hα
    exact (pow_ne_zero _ (mul_ne_zero ht6 hrK0)) hα.symm
  have hδ0 : δ ≠ 0 := fun h => (pow_ne_zero _ hy₀) (congrArg Subtype.val h)
  let b' : F := b / (6 - (baseT : F))
  have hnorm : (δ / α) * c (δ / α) = (algebraMap F K b') ^ 2 := by
    rw [map_div₀, div_mul_div_comm, hα, hδ', ← div_pow, mul_div_mul_right _ _ hrK0]
    simp only [b', map_div₀, map_sub, map_ofNat, tK]
  obtain ⟨q, hq, w, hw, he⟩ := square_norm_descent c hc2 hcfix (δ / α)
    (div_ne_zero hδ0 hα0) b' hnorm
  obtain ⟨l, hl⟩ := IsAlgClosed.exists_pow_nat_eq (α : Ω) zero_lt_two
  have hl0 : l ≠ 0 := fun h => hα0 (Subtype.ext (by simpa [h] using hl.symm))
  have hw0 : (w : Ω) ≠ 0 := fun h => hw (Subtype.ext h)
  have hy2 : y ^ 2 = algebraMap F Ω q * (l * (w : Ω)) ^ 2 := by
    have hh := congrArg (fun v : K => (v : Ω)) ((div_eq_iff hα0).mp he)
    change y ^ 2 = algebraMap F Ω q * (w : Ω) ^ 2 * (α : Ω) at hh
    rw [mul_pow, hl, hh]
    ring
  obtain ⟨v, ε', m', j', hv, hε', hm', hj', hq'⟩ :=
    relative_squareclass q hq (y / (l * (w : Ω))) (by
      rw [div_pow, hy2]
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ (mul_ne_zero hl0 hw0))) (by
      intro g hg
      have h := reference_root_odd_fixed r l hr2 hl g hg
      rw [map_div₀, map_mul, h, fixed g (hO g hg) y hy,
        fixedK g (hO g hg) (w : Ω) w.2])
  let den := algebraMap F Ω v * r ^ j' * (w : Ω)
  have hv0 : algebraMap F Ω v ≠ 0 := by simpa using (algebraMap F Ω).injective.ne hv
  have hden : den ≠ 0 := mul_ne_zero (mul_ne_zero hv0 (pow_ne_zero _ hr0)) hw0
  let x := y / den
  have hx : x ^ 2 = (ε' : Ω) * (m' : Ω) * (α : Ω) := by
    have hrpow : (r ^ j') ^ 2 = (t : Ω) ^ j' := by rw [← pow_mul, mul_comm j' 2, pow_mul, hr2]
    have hy2' : y ^ 2 = ((ε' : Ω) * (m' : Ω) * (α : Ω)) * den ^ 2 := by
      rw [hy2, hq', map_mul, map_mul, map_mul, map_intCast, map_natCast, map_pow,
        map_pow, mul_pow, hl]
      dsimp only [den]
      rw [mul_pow, mul_pow, hrpow]
      rw [show (t : Ω) = algebraMap F Ω (baseT : F) from rfl]
      ring
    rw [show x = y / den from rfl, div_pow, hy2']
    exact mul_div_cancel_right₀ _ (pow_ne_zero _ hden)
  let αi : 𝓞 Ω := t + (2 + 2 * t) * ri
  let xi : 𝓞 Ω := ⟨x, IsIntegral.of_pow (by decide : 0 < 2)
    (hx ▸ (show IsIntegral ℤ ((((ε' : 𝓞 Ω) * (m' : 𝓞 Ω) * αi) : 𝓞 Ω) : Ω) from
      ((ε' : 𝓞 Ω) * (m' : 𝓞 Ω) * αi).2))⟩
  have hxI : xi ^ 2 = (ε' : 𝓞 Ω) * m' * αi := RingOfIntegers.ext hx
  have hfD (g : G) (hg : g ∈ D) : g r = r ∧ g x = x := by
    have hgr := fixedK g (hD g hg) r hrK
    refine ⟨hgr, ?_⟩
    dsimp only [x, den]
    rw [map_div₀, map_mul, map_mul, map_pow, hgr, g.commutes,
      fixed g (hD g hg) y hy, fixedK g (hD g hg) (w : Ω) w.2]
  exact (dyadic_twists_fixed_model P h2 htP ri xi hfD).2
    (RingOfIntegers.ext hr2) ε' m' hε' hm' hxI

private theorem cyclotomic_dyadic_square_agreement :
    let F := BaseField.{u}
    let Ω := AlgebraicClosure F
    let χ := cyclotomicLog F Ω
    let M := fixedField χ.ker
    let L := (splitHilbertField 2 M Ω).restrictScalars F
    ∀ (P Q : Ideal (𝓞 Ω)), P.IsPrime → Q.IsPrime → (2 : 𝓞 Ω) ∈ P → (2 : 𝓞 Ω) ∈ Q →
      RingOfIntegers.mapRingHom (algebraMap F Ω) baseT ∉ P →
      ∀ (s t : Ω ≃ₐ[F] Ω), s ∈ P.inertia (Ω ≃ₐ[F] Ω) →
      t ∈ Q.inertia (Ω ≃ₐ[F] Ω) → (χ s).toAdd = 1 → (χ t).toAdd = 1 →
      ∀ v ∈ maximalAbelianInside (⊥ : IntermediateField F Ω) L, (s ^ 2) v = (t ^ 2) v := by
  dsimp only
  intro P Q hP hQ h2P h2Q htP
  letI := hP
  letI := hQ
  letI : TopologicalSpace (Multiplicative (ZMod 4)) := ⊥
  letI : DiscreteTopology (Multiplicative (ZMod 4)) := ⟨rfl⟩
  exact dyadic_agreement_of_no_quartic P Q h2P h2Q (no_dyadic_quartic P h2P htP)

private theorem arithmetic_witness :
    let F := BaseField.{u}
    let Ω := AlgebraicClosure F
    ∃ (Finf : IntermediateField F Ω) (hGal : IsGalois F Finf),
      letI := hGal
      ∃ (γ : (Finf ≃ₐ[F] Finf) ≃ₜ* Multiplicative ℤ_[2]),
        let K₀ := lift (layer 2 γ 0)
        let K₁ := lift (layer 2 γ 1)
        let L := (splitHilbertField 2 Finf Ω).restrictScalars F
        (∀ m ≥ 0, TotallyRamifiedAbove 2 (layer 2 γ m) Finf) ∧
        ∃ (a : K₁) (w : Finf),
          (a ^ 2 - 2 = 0) ∧
          w ^ 2 = 2 - ⟨(a : Ω), lift_le (layer 2 γ 1) a.2⟩ ∧
          ∀ (P Q : Ideal (𝓞 Ω)), P.IsPrime → Q.IsPrime →
            (2 : 𝓞 Ω) ∈ P → (2 : 𝓞 Ω) ∈ Q →
            RingOfIntegers.mapRingHom (algebraMap F Ω) baseT ∉ P →
            ∃ (σ τ : Ω ≃ₐ[K₀] Ω),
              σ ∈ MulAction.stabilizer (Ω ≃ₐ[K₀] Ω) P ∧
              τ ∈ MulAction.stabilizer (Ω ≃ₐ[K₀] Ω) Q ∧
              (∀ v ∈ maximalAbelianInside K₀ L, (σ ^ 2) v = (τ ^ 2) v) ∧
              (∀ v ∈ K₁, (σ ^ 2) v = v) ∧ (∀ v ∈ K₁, (τ ^ 2) v = v) ∧
              (σ ^ 2) (w : Ω) = -(w : Ω) := by
  dsimp only
  let F := BaseField.{u}
  let Ω := AlgebraicClosure F
  let χ := cyclotomicLog F Ω
  have hAgree := cyclotomic_dyadic_square_agreement.{u}
  have hI (P : Ideal (𝓞 Ω)) (hP : P.IsPrime) (h2P : (2 : 𝓞 Ω) ∈ P) :
      Function.Surjective (χ ∘ (P.inertia (Ω ≃ₐ[F] Ω)).subtype) := by
    letI := hP
    exact cyclotomic_dyadic_surjective P h2P
  have hχ : Continuous χ := continuous_cyclotomicLog F Ω
  have hs : Function.Surjective χ := by
    obtain ⟨_, P, Q, _, hp, _, h2p, _, _, _, _⟩ := two_dyadic_primes.{u}
    intro x
    obtain ⟨s, h⟩ := hI P hp h2p x
    exact ⟨s.1,h⟩
  let M := fixedField χ.ker
  let γ := towerEquiv χ hχ hs
  let K₀ := lift (layer 2 γ 0)
  let K₁ := lift (layer 2 γ 1)
  let L := (splitHilbertField 2 M Ω).restrictScalars F
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω 16
  let w := z + z⁻¹
  let a := 2 - w ^ 2
  obtain ⟨ha, haFix, hwFix, hwNeg⟩ := cyclotomicLog_first_radicals (F := F) hz
  have haK : a ∈ K₁ := tower_mem_layer χ hχ hs 1 a haFix
  have hwM : w ∈ M := (IntermediateField.mem_fixedField_iff _ _).2 fun s h =>
    hwFix s h
  refine ⟨M, inferInstance, γ, fun m _ => tower_totallyRamified χ hχ hs hI m,
    ⟨a, haK⟩, ⟨w, hwM⟩, ?_, ?_, ?_⟩
  · exact Subtype.ext ha
  · apply Subtype.ext
    change w ^ 2 = 2 - (2 - w ^ 2)
    ring
  intro P Q hP hQ h2P h2Q htP
  obtain ⟨s, hsc⟩ := hI P hP h2P (Multiplicative.ofAdd (1 : ℤ_[2]))
  obtain ⟨t, htc⟩ := hI Q hQ h2Q (Multiplicative.ofAdd (1 : ℤ_[2]))
  let e := layerZeroAut M γ
  let σ := e s.1
  let τ := e t.1
  have hσP : σ ∈ P.inertia (Ω ≃ₐ[K₀] Ω) := s.2
  have hτQ : τ ∈ Q.inertia (Ω ≃ₐ[K₀] Ω) := t.2
  have hK₀ : K₀ = ⊥ := by
    change lift (layer 2 γ 0) = ⊥
    rw [zero_layer]
    exact IntermediateField.lift_bot F M
  refine ⟨σ, τ, Ideal.inertia_le_stabilizer (M := Ω ≃ₐ[K₀] Ω) P hσP,
    Ideal.inertia_le_stabilizer (M := Ω ≃ₐ[K₀] Ω) Q hτQ, ?_, ?_, ?_, ?_⟩
  · intro v hv
    change v ∈ maximalAbelianInside K₀ L at hv
    rw [hK₀] at hv
    exact hAgree P Q hP hQ h2P h2Q htP s.1 t.1 s.2 t.2
      (congrArg Multiplicative.toAdd hsc) (congrArg Multiplicative.toAdd htc) v hv
  · intro v hv
    have hzero : (χ (s.1 ^ 2)).toAdd.toZModPow 1 = 0 := by
      rw [map_pow, show χ s.1 = Multiplicative.ofAdd (1 : ℤ_[2]) from hsc]
      change PadicInt.toZModPow (p := 2) 1 (2 • (1 : ℤ_[2])) = 0
      rw [nsmul_eq_mul, mul_one, map_natCast]
      try decide
    exact tower_layer_fixed χ hχ hs (s.1 ^ 2) 1 hzero v hv
  · intro v hv
    have hzero : (χ (t.1 ^ 2)).toAdd.toZModPow 1 = 0 := by
      rw [map_pow, show χ t.1 = Multiplicative.ofAdd (1 : ℤ_[2]) from htc]
      change PadicInt.toZModPow (p := 2) 1 (2 • (1 : ℤ_[2])) = 0
      rw [nsmul_eq_mul, mul_one, map_natCast]
      try decide
    exact tower_layer_fixed χ hχ hs (t.1 ^ 2) 1 hzero v hv
  · exact hwNeg s.1 (congrArg Multiplicative.toAdd hsc)

set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449485.main) := by
  intro h
  obtain ⟨Finf, hGal, γ, hRam, a, w, ha, hw, hLift⟩ := arithmetic_witness
  obtain ⟨t, P, Q, ht, hp, hq, h2p, h2q, htP, htQ, htBase⟩ := two_dyadic_primes
  obtain ⟨σ, τ, hσP, hτQ, hAgree, hσ, hτ, hσw⟩ := hLift P Q hp hq h2p h2q (by
    rw [← (show t = baseT from RingOfIntegers.ext htBase)]
    exact htP)
  letI := hGal
  let F := BaseField
  let Ω := AlgebraicClosure F
  let K₀ := lift (layer 2 γ 0)
  let K₁ := lift (layer 2 γ 1)
  let L := (splitHilbertField 2 Finf Ω).restrictScalars F
  have hKL : K₁ ≤ L := (lift_le (layer 2 γ 1)).trans (fun y hy => by
    change y ∈ splitHilbertField 2 Finf Ω
    exact (bot_le : (⊥ : IntermediateField Finf Ω) ≤ splitHilbertField 2 Finf Ω)
      (show y ∈ (⊥ : IntermediateField Finf Ω) from
      IntermediateField.mem_bot.mpr ⟨⟨y, hy⟩, rfl⟩))
  let tΩ : 𝓞 Ω := RingOfIntegers.mapRingHom (algebraMap F Ω) t
  have htΩ : tΩ ^ 2 - tΩ + 8 = 0 := by
    simpa only [tΩ, map_add, map_sub, map_pow, map_ofNat, map_zero] using
      congrArg (RingOfIntegers.mapRingHom (algebraMap F Ω)) ht
  have haΩ : (a : Ω) ^ 2 - 2 = 0 :=
    congrArg (fun b : K₁ => (b : Ω)) ha
  let ai : 𝓞 Ω := ⟨(a : Ω), integral_a _ haΩ⟩
  have hai : ai ^ 2 - 2 = 0 := RingOfIntegers.ext haΩ
  have hwΩ : (w : Ω) ^ 2 = 2 - (a : Ω) := congrArg (fun b : Finf => (b : Ω)) hw
  have hwInt : IsIntegral ℤ (w : Ω) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hwΩ]
    exact ((show (2 : Ω) = ((2 : ℤ) : Ω) by norm_num) ▸
      isIntegral_intCast (R := ℤ) (B := Ω) 2).sub ai.2
  let wi : 𝓞 Ω := ⟨(w : Ω), hwInt⟩
  have hwi : wi ^ 2 = 2 - ai := RingOfIntegers.ext hwΩ
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (radicand (a : Ω) (tΩ : Ω)) zero_lt_two
  have hxInt : IsIntegral ℤ x := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [hx]
    exact (radicand ai tΩ).2
  let xi : 𝓞 Ω := ⟨x, hxInt⟩
  have hxi : xi ^ 2 = radicand ai tΩ := RingOfIntegers.ext hx
  have hfixT (b : Ω ≃ₐ[K₀] Ω) : b • tΩ = tΩ := by
    apply RingOfIntegers.ext
    change b (algebraMap F Ω (t : F)) = algebraMap F Ω (t : F)
    rw [IsScalarTower.algebraMap_apply F K₀ Ω]
    exact b.commutes _
  have hp' := radical_dyadic_sign ai tΩ wi xi hai htΩ hwi hxi (σ ^ 2) P hp h2p
    (Subgroup.pow_mem _ hσP _) (hσ _ a.2) (hfixT _)
  have hq' := radical_dyadic_sign ai tΩ wi xi hai htΩ hwi hxi (τ ^ 2) Q hq h2q
    (Subgroup.pow_mem _ hτQ _) (hτ _ a.2) (hfixT _)
  have hw0 : (w : Ω) ≠ 0 := by
    intro hzero
    have ha2 : (a : Ω) = 2 := by
      rw [hzero, zero_pow (by decide : 2 ≠ 0)] at hwΩ
      exact (sub_eq_zero.mp hwΩ.symm).symm
    rw [ha2] at haΩ
    norm_num at haΩ
  have hxs : (σ ^ 2) x = -x := by
    have he := hp'.2 htP
    change (σ ^ 2) (x / (w : Ω)) = x / (w : Ω) at he
    rw [map_div₀, hσw, div_neg, ← neg_div] at he
    exact neg_eq_iff_eq_neg.mp ((div_left_inj' hw0).mp he)
  have hxt : (τ ^ 2) x = x := hq'.1 htQ
  have hx0 : x ≠ 0 := by
    intro hzero
    have hzero' : xi = 0 := RingOfIntegers.ext hzero
    have hnorm := radical_norm ai tΩ hai htΩ
    rw [← hxi, hzero'] at hnorm
    norm_num at hnorm
  have hne : (σ ^ 2) x ≠ (τ ^ 2) x := by
    rw [hxs, hxt]
    exact fun h => hx0 (by linear_combination -h / 2)
  have hnot : x ∉ K₁ := fun hp => hne ((hσ x hp).trans (hτ x hp).symm)
  let a' : Finf := ⟨(a : Ω), lift_le (layer 2 γ 1) a.2⟩
  let t' : Finf := algebraMap F Finf t
  have ha' : a' ^ 2 - 2 = 0 :=
    Subtype.ext (congrArg (fun b : K₁ => (b : Ω)) ha)
  have htF : (t : F) ^ 2 - (t : F) + 8 = 0 := congrArg (fun b : 𝓞 F => (b : F)) ht
  have ht' : t' ^ 2 - t' + 8 = 0 := by
    simpa only [t', map_add, map_sub, map_pow, map_ofNat, map_zero] using
      congrArg (algebraMap F Finf) htF
  have hx' : x ^ 2 = algebraMap Finf Ω (radicand a' t') := hx
  have hL : x ∈ L := radical_mem_splitHilbertField a' t' w x ha' ht' hw hx'
  let d : K₁ := 1 + (1 - a) * algebraMap F K₁ t
  have hxd : x ^ 2 = (d : Ω) := hx
  have hxmax := radical_mem_maximalAbelianInside K₁ L x d hL hKL hxd hnot
  refine decomposition_obstruction K₀ K₁ L 2 σ τ hAgree hσ hτ P Q hp hq h2p h2q
    hσP hτQ x hxmax hne ?_
  exact h 2 F Finf γ 0 hRam 1 (by decide)

end
