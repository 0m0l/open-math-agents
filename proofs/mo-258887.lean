import OMAStatements.S_mo_258887

/-!
# Counterexample to minimal degree product in purely inseparable extensions (MO 258887)

Let `L = 𝔽₂(x, α, β)` (`FractionRing (Polynomial (MvPolynomial (Fin 2) (ZMod 2)))`),
with `t = x²`, `s = α² x`, `u = α² / x = s / t`, `v = β² + x`, and `K = 𝔽₂(t, s, v) ≤ L`.
Then `[L : K] = 8` with `K`-basis `{1, x, α, β, xα, xβ, αβ, xαβ}`, `z⁴ ∈ K` for all
`z ∈ L` (hence `L/K` is finite and purely inseparable), and every `γ ∈ L` with `γ² ∈ K`
lies in the quadratic intermediate field `M = K(x)`. Consequently, any generating set
`s` of `L/K` must contain at least two elements outside `M`, each of degree `> 2`
over `K`, so the degree product exceeds `[L : K] = 8`.
-/

namespace OMA.P_mo_258887

private abbrev R2 := MvPolynomial (Fin 2) (ZMod 2)
private abbrev P3 := Polynomial R2
private abbrev L := FractionRing P3

private noncomputable def ι : P3 →+* L := algebraMap P3 L

private lemma ι_injective : Function.Injective ι := IsFractionRing.injective P3 L
private noncomputable def x₀ : R2 := MvPolynomial.X 0
private noncomputable def α₀ : R2 := MvPolynomial.X 1
private noncomputable def xP : P3 := Polynomial.C x₀
private noncomputable def αP : P3 := Polynomial.C α₀
private noncomputable def βP : P3 := Polynomial.X
private noncomputable def t₀ : P3 := Polynomial.C (x₀ ^ 2)
private noncomputable def s₀ : P3 := Polynomial.C (α₀ ^ 2 * x₀)
private noncomputable def v₀ : P3 := Polynomial.X ^ 2 + Polynomial.C x₀

private noncomputable def xL : L := ι xP
private noncomputable def αL : L := ι αP
private noncomputable def βL : L := ι βP
private noncomputable def tL : L := ι t₀
private noncomputable def sL : L := ι s₀
private noncomputable def vL : L := ι v₀

private lemma two_eq_zero_R2 : (2 : R2) = 0 := by
  rw [← map_ofNat MvPolynomial.C 2]
  have h2 : (2 : ZMod 2) = 0 := by decide
  simp [h2]

private lemma two_eq_zero_P3 : (2 : P3) = 0 := by
  rw [← map_ofNat Polynomial.C 2, two_eq_zero_R2, map_zero]

private lemma two_eq_zero_L : (2 : L) = 0 := by
  rw [← map_ofNat ι 2, two_eq_zero_P3, map_zero]

private lemma add_sq_char2 {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a b : R) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  calc (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]

private lemma add_pow4_char2 {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a b : R) :
    (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
  have hsq : (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
  rw [hsq, add_sq_char2 h2, add_sq_char2 h2]
  ring

private lemma neg_eq_self_char2 {R : Type*} [CommRing R] (h2 : (2 : R) = 0) (a : R) :
    -a = a := by
  have ha : a + a = 0 := by
    calc a + a = 2 * a := by ring
      _ = 0 := by rw [h2, zero_mul]
  exact neg_eq_iff_add_eq_zero.mpr ha

private noncomputable def φ2fn : Fin 2 → R2
  | 0 => x₀ ^ 2
  | 1 => α₀ ^ 2 * x₀

private noncomputable def φ2 : R2 →+* R2 :=
  MvPolynomial.eval₂Hom MvPolynomial.C φ2fn

private noncomputable def mapIdx (m : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (2 * m 0 + m 1) + Finsupp.single 1 (2 * m 1)

private lemma mapIdx_apply_zero (m : Fin 2 →₀ ℕ) : mapIdx m 0 = 2 * m 0 + m 1 := by
  simp [mapIdx]

private lemma mapIdx_apply_one (m : Fin 2 →₀ ℕ) : mapIdx m 1 = 2 * m 1 := by
  simp [mapIdx]

private lemma mapIdx_inj : Function.Injective mapIdx := by
  intro m₁ m₂ h
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  rw [mapIdx_apply_zero, mapIdx_apply_zero] at h0
  rw [mapIdx_apply_one, mapIdx_apply_one] at h1
  ext i
  fin_cases i <;> dsimp <;> omega

private lemma φ2_monomial (m : Fin 2 →₀ ℕ) (c : ZMod 2) :
    φ2 (MvPolynomial.monomial m c) = MvPolynomial.monomial (mapIdx m) c := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [φ2, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  have h0 : φ2fn 0 = MvPolynomial.X 0 ^ 2 := rfl
  have h1 : φ2fn 1 = MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0 := rfl
  rw [h0, h1, mapIdx_apply_zero, mapIdx_apply_one]
  ring

private lemma φ2_sum (f : R2) :
    φ2 f = ∑ m ∈ f.support, MvPolynomial.monomial (mapIdx m) (f.coeff m) := by
  conv_lhs => rw [f.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => φ2_monomial m (f.coeff m)

private lemma φ2_coeff (f : R2) (m : Fin 2 →₀ ℕ) :
    (φ2 f).coeff (mapIdx m) = f.coeff m := by
  rw [φ2_sum, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hne
      simp [mapIdx_inj.ne hne]
    · intro habs; exact absurd hm habs
  · have hzero : f.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    rw [hzero]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    have hne : m' ≠ m := fun h => hm (h ▸ hm')
    simp [mapIdx_inj.ne hne]

private lemma φ2_injective : Function.Injective φ2 := by
  intro f g h
  ext m
  rw [← φ2_coeff f m, ← φ2_coeff g m, h]

private lemma φ2_coeff_odd (f : R2) (n : Fin 2 →₀ ℕ)
    (hodd : n 1 % 2 = 1 ∨ (n 0 + n 1 / 2) % 2 = 1) :
    (φ2 f).coeff n = 0 := by
  rw [φ2_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [MvPolynomial.coeff_monomial]
  split_ifs with h
  · exfalso
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    rw [mapIdx_apply_zero] at h0
    rw [mapIdx_apply_one] at h1
    omega
  · rfl

private lemma coeff_x0_mul (g : R2) (m : Fin 2 →₀ ℕ) :
    (x₀ * g).coeff (m + Finsupp.single 0 1) = g.coeff m := by
  have hx : x₀ = MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
    simp [x₀, MvPolynomial.monomial_eq]
  conv_lhs => rw [hx, g.as_sum, Finset.mul_sum]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.monomial_mul, one_mul, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ g.support
  · rw [Finset.sum_eq_single m]
    · simp [add_comm]
    · intro m' _ hne
      have hne' : Finsupp.single (0 : Fin 2) 1 + m' ≠ m + Finsupp.single 0 1 := by
        intro h
        apply hne
        have h' : Finsupp.single (0 : Fin 2) 1 + m' = Finsupp.single 0 1 + m := by
          simpa [add_comm] using h
        exact add_left_cancel h'
      simp [hne']
    · intro habs; exact absurd hm habs
  · have hzero : g.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    rw [hzero]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    have hne : m' ≠ m := fun h => hm (h ▸ hm')
    have hne' : Finsupp.single (0 : Fin 2) 1 + m' ≠ m + Finsupp.single 0 1 := by
      intro h
      apply hne
      have h' : Finsupp.single (0 : Fin 2) 1 + m' = Finsupp.single 0 1 + m := by
        simpa [add_comm] using h
      exact add_left_cancel h'
    simp [hne']

private lemma φ2_ne_x0_mul (p q : R2) (h : φ2 p = x₀ * φ2 q) : p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq0
    have hsup : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq0
    obtain ⟨m, hm⟩ := hsup
    let n : Fin 2 →₀ ℕ := mapIdx m + Finsupp.single 0 1
    have h1 : (x₀ * φ2 q).coeff n = q.coeff m := by
      rw [coeff_x0_mul, φ2_coeff]
    have h2 : (φ2 p).coeff n = 0 := by
      refine φ2_coeff_odd p n (Or.inr ?_)
      have hn0 : n 0 = 2 * m 0 + m 1 + 1 := by simp [n, mapIdx_apply_zero]
      have hn1 : n 1 = 2 * m 1 := by simp [n, mapIdx_apply_one]
      omega
    have hqm : q.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
    rw [← h, h2] at h1
    exact hqm h1.symm
  subst hq
  simp only [map_zero, mul_zero] at h
  exact ⟨φ2_injective (by simpa using h), rfl⟩

private noncomputable def substTSV : P3 →+* P3 :=
  Polynomial.eval₂RingHom (Polynomial.C.comp φ2) v₀

private lemma substTSV_eq_comp (P : P3) : substTSV P = (P.map φ2).comp v₀ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, Polynomial.add_comp, hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    simp [substTSV]

private lemma v₀_natDegree : v₀.natDegree = 2 := by
  dsimp [v₀]
  have hlt : (Polynomial.C x₀).natDegree < (Polynomial.X ^ 2 : P3).natDegree := by
    simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]
  simp

private lemma v₀_monic : v₀.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, v₀_natDegree]
  dsimp [v₀]
  simp

private lemma substTSV_add_xP_mul_eq_zero (P Q : P3)
    (h : substTSV P + xP * substTSV Q = 0) : P = 0 ∧ Q = 0 := by
  have heq : substTSV P = xP * substTSV Q := by
    have hneg : substTSV P = -(xP * substTSV Q) := eq_neg_of_add_eq_zero_left h
    rwa [neg_eq_self_char2 two_eq_zero_P3] at hneg
  have hx0 : x₀ ≠ 0 := MvPolynomial.X_ne_zero 0
  have hxP : xP ≠ 0 := Polynomial.C_ne_zero.mpr hx0
  have hv0_ne : v₀ ≠ 0 := v₀_monic.ne_zero
  have hvdeg : v₀.natDegree ≠ 0 := by rw [v₀_natDegree]; decide
  by_cases hP : P = 0
  · subst hP
    simp only [map_zero] at heq
    have hQ : substTSV Q = 0 := (mul_eq_zero.mp heq.symm).resolve_left hxP
    have hQ0 : Q = 0 := by
      by_contra hQn
      have hm : (Q.map φ2) ≠ 0 := Polynomial.map_ne_zero_iff φ2_injective |>.mpr hQn
      have hcomp := substTSV_eq_comp Q
      rw [hQ] at hcomp
      have hlc := Polynomial.leadingCoeff_comp (p := Q.map φ2) (q := v₀)
      rw [← hcomp, Polynomial.leadingCoeff_zero] at hlc
      rw [Polynomial.leadingCoeff_map_of_injective φ2_injective, v₀_monic.leadingCoeff,
        one_pow, mul_one] at hlc
      have hlc0 : Q.leadingCoeff = 0 := φ2_injective (by simpa using (hlc hvdeg).symm)
      exact hQn (Polynomial.leadingCoeff_eq_zero.mp hlc0)
    exact ⟨rfl, hQ0⟩
  · by_cases hQ : Q = 0
    · subst hQ
      simp only [map_zero, mul_zero] at heq
      exfalso
      have hlc := Polynomial.leadingCoeff_comp (p := P.map φ2) (q := v₀)
      rw [← substTSV_eq_comp, heq, Polynomial.leadingCoeff_zero,
        Polynomial.leadingCoeff_map_of_injective φ2_injective, v₀_monic.leadingCoeff,
        one_pow, mul_one] at hlc
      have hlc0 : P.leadingCoeff = 0 := φ2_injective (by simpa using (hlc hvdeg).symm)
      exact hP (Polynomial.leadingCoeff_eq_zero.mp hlc0)
    · have hPmap : P.map φ2 ≠ 0 := (Polynomial.map_ne_zero_iff φ2_injective).mpr hP
      have hQmap : Q.map φ2 ≠ 0 := (Polynomial.map_ne_zero_iff φ2_injective).mpr hQ
      have hdegL : (substTSV P).natDegree = 2 * P.natDegree := by
        rw [substTSV_eq_comp, Polynomial.natDegree_comp,
          Polynomial.natDegree_map_eq_of_injective φ2_injective, v₀_natDegree, mul_comm]
      have hdegR : (xP * substTSV Q).natDegree = 2 * Q.natDegree := by
        dsimp [xP]
        have hsubQ : substTSV Q ≠ 0 := by
          intro hz
          have hlc := Polynomial.leadingCoeff_comp (p := Q.map φ2) (q := v₀)
          rw [← substTSV_eq_comp, hz, Polynomial.leadingCoeff_zero,
            Polynomial.leadingCoeff_map_of_injective φ2_injective, v₀_monic.leadingCoeff,
            one_pow, mul_one] at hlc
          exact hQ (Polynomial.leadingCoeff_eq_zero.mp (φ2_injective (by simpa using (hlc hvdeg).symm)))
        rw [Polynomial.natDegree_C_mul hx0, substTSV_eq_comp, Polynomial.natDegree_comp,
          Polynomial.natDegree_map_eq_of_injective φ2_injective, v₀_natDegree, mul_comm]
      have hdeg_eq : P.natDegree = Q.natDegree := by
        have := congrArg Polynomial.natDegree heq
        rw [hdegL, hdegR] at this
        omega
      have hlcL : (substTSV P).leadingCoeff = φ2 P.leadingCoeff := by
        rw [substTSV_eq_comp, Polynomial.leadingCoeff_comp,
          Polynomial.leadingCoeff_map_of_injective φ2_injective, v₀_monic.leadingCoeff,
          one_pow, mul_one]
        exact hvdeg
      have hlcR : (xP * substTSV Q).leadingCoeff = x₀ * φ2 Q.leadingCoeff := by
        dsimp [xP]
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, substTSV_eq_comp,
          Polynomial.leadingCoeff_comp, Polynomial.leadingCoeff_map_of_injective φ2_injective,
          v₀_monic.leadingCoeff, one_pow, mul_one]
        exact hvdeg
      have hlc_eq : φ2 P.leadingCoeff = x₀ * φ2 Q.leadingCoeff := by
        rw [← hlcL, ← hlcR, heq]
      have hzero := (φ2_ne_x0_mul _ _ hlc_eq).1
      exact absurd (Polynomial.leadingCoeff_eq_zero.mp hzero) hP

private lemma substTSV_injective : Function.Injective substTSV := by
  intro P₁ P₂ h
  have hdiff : substTSV (P₁ - P₂) + xP * substTSV 0 = 0 := by
    rw [map_sub, map_zero, mul_zero, add_zero, h, sub_self]
  exact sub_eq_zero.mp (substTSV_add_xP_mul_eq_zero (P₁ - P₂) 0 hdiff).1

private def evenX (f : P3) : Prop := ∀ k : ℕ, k % 2 = 1 → f.coeff k = 0

private lemma evenX_zero : evenX 0 := fun _ _ => Polynomial.coeff_zero _

private lemma evenX_C (a : R2) : evenX (Polynomial.C a) := by
  intro k hk
  rw [Polynomial.coeff_C]
  split_ifs with hk0
  · subst hk0; omega
  · rfl

private lemma evenX_add {f g : P3} (hf : evenX f) (hg : evenX g) : evenX (f + g) := by
  intro k hk
  rw [Polynomial.coeff_add, hf k hk, hg k hk, add_zero]

private lemma evenX_mul {f g : P3} (hf : evenX f) (hg : evenX g) : evenX (f * g) := by
  intro k hk
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h1 : p.1 % 2 = 1
  · rw [hf p.1 h1, zero_mul]
  · have h2 : p.2 % 2 = 1 := by omega
    rw [hg p.2 h2, mul_zero]

private lemma evenX_v₀ : evenX v₀ := by
  dsimp [v₀]
  refine evenX_add ?_ (evenX_C x₀)
  intro k hk
  rw [Polynomial.coeff_X_pow]
  split_ifs with hk2
  · subst hk2; omega
  · rfl

private lemma evenX_substTSV (P : P3) : evenX (substTSV P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact evenX_add hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hC : substTSV (Polynomial.C a) = Polynomial.C (φ2 a) := by simp [substTSV]
    have hX : substTSV Polynomial.X = v₀ := by simp [substTSV]
    rw [hC, hX]
    refine evenX_mul (evenX_C _) ?_
    clear hC hX
    induction n with
    | zero => simpa using evenX_C 1
    | succ n ih => rw [pow_succ]; exact evenX_mul ih evenX_v₀

private lemma split_evenX {A B : P3} (hA : evenX A) (hB : evenX B)
    (h : A + B * βP = 0) : A = 0 ∧ B = 0 := by
  have hA0 : A = 0 := by
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    by_cases hk : k % 2 = 1
    · exact hA k hk
    · have hsum := congrArg (fun p : P3 => p.coeff k) h
      rw [Polynomial.coeff_add, Polynomial.coeff_zero] at hsum
      have hBk : (B * βP).coeff k = 0 := by
        dsimp [βP]
        rcases k with _ | k
        · simp
        · rw [Polynomial.coeff_mul_X]
          exact hB k (by omega)
      rwa [hBk, add_zero] at hsum
  have hB0 : B = 0 := by
    rw [hA0, zero_add] at h
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    by_cases hk : k % 2 = 1
    · exact hB k hk
    · have hsum := congrArg (fun p : P3 => p.coeff (k + 1)) h
      dsimp [βP] at hsum
      rw [Polynomial.coeff_mul_X] at hsum
      exact hsum
  exact ⟨hA0, hB0⟩

private def evenAlpha (f : P3) : Prop :=
  ∀ k : ℕ, ∀ m : Fin 2 →₀ ℕ, m 1 % 2 = 1 → (f.coeff k).coeff m = 0

private lemma evenAlpha_add {f g : P3} (hf : evenAlpha f) (hg : evenAlpha g) :
    evenAlpha (f + g) := by
  intro k m hm
  rw [Polynomial.coeff_add, MvPolynomial.coeff_add, hf k m hm, hg k m hm, add_zero]

private lemma R2_evenAlpha_mul {a b : R2}
    (ha : ∀ m, m 1 % 2 = 1 → a.coeff m = 0)
    (hb : ∀ m, m 1 % 2 = 1 → b.coeff m = 0) :
    ∀ m, m 1 % 2 = 1 → (a * b).coeff m = 0 := by
  intro m hm
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hsum : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1sum : (p.1 + p.2) 1 = p.1 1 + p.2 1 := rfl
  rw [hsum] at h1sum
  by_cases h1 : p.1 1 % 2 = 1
  · rw [ha p.1 h1, zero_mul]
  · have h2 : p.2 1 % 2 = 1 := by omega
    rw [hb p.2 h2, mul_zero]

private lemma evenAlpha_mul {f g : P3} (hf : evenAlpha f) (hg : evenAlpha g) :
    evenAlpha (f * g) := by
  intro k m hm
  rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  exact R2_evenAlpha_mul (hf p.1) (hg p.2) m hm

private lemma evenAlpha_C_φ2 (a : R2) : evenAlpha (Polynomial.C (φ2 a)) := by
  intro k m hm
  rw [Polynomial.coeff_C]
  split_ifs
  · exact φ2_coeff_odd a m (Or.inl hm)
  · simp

private lemma evenAlpha_v₀ : evenAlpha v₀ := by
  intro k m hm
  dsimp [v₀]
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  have hx0 : x₀.coeff m = 0 := by
    dsimp [x₀]
    rw [MvPolynomial.coeff_X]
    split_ifs with h
    · exfalso
      have h1 := DFunLike.congr_fun h 1
      simp at h1
      omega
    · rfl
  have h1m : (1 : R2).coeff m = 0 := by
    rw [MvPolynomial.coeff_one]
    split_ifs with hm0
    · subst hm0; simp at hm
    · rfl
  split_ifs <;> simp [h1m, hx0]

private lemma evenAlpha_substTSV (P : P3) : evenAlpha (substTSV P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact evenAlpha_add hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    have hC : substTSV (Polynomial.C a) = Polynomial.C (φ2 a) := by simp [substTSV]
    have hX : substTSV Polynomial.X = v₀ := by simp [substTSV]
    rw [hC, hX]
    refine evenAlpha_mul (evenAlpha_C_φ2 a) ?_
    clear hC hX
    induction n with
    | zero =>
      intro k m hm
      rw [pow_zero, Polynomial.coeff_one]
      have h1m : (1 : R2).coeff m = 0 := by
        rw [MvPolynomial.coeff_one]
        split_ifs with hm0
        · subst hm0; simp at hm
        · rfl
      split_ifs <;> simp [h1m]
    | succ n ih => rw [pow_succ]; exact evenAlpha_mul ih evenAlpha_v₀

private lemma coeff_α0_mul (g : R2) (m : Fin 2 →₀ ℕ) :
    (g * α₀).coeff (m + Finsupp.single 1 1) = g.coeff m := by
  have hα : α₀ = MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
    simp [α₀, MvPolynomial.monomial_eq]
  conv_lhs => rw [hα, g.as_sum, Finset.sum_mul]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.monomial_mul, mul_one, MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ g.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hne
      have hne' : m' + Finsupp.single (1 : Fin 2) 1 ≠ m + Finsupp.single 1 1 :=
        fun h => hne (add_right_cancel h)
      simp [hne']
    · intro habs; exact absurd hm habs
  · have hzero : g.coeff m = 0 := Finsupp.notMem_support_iff.mp hm
    rw [hzero]
    refine Finset.sum_eq_zero fun m' hm' => ?_
    have hne : m' ≠ m := fun h => hm (h ▸ hm')
    have hne' : m' + Finsupp.single (1 : Fin 2) 1 ≠ m + Finsupp.single 1 1 :=
      fun h => hne (add_right_cancel h)
    simp [hne']

private lemma split_evenAlpha {A B : P3} (hA : evenAlpha A) (hB : evenAlpha B)
    (h : A + B * αP = 0) : A = 0 ∧ B = 0 := by
  have hA0 : A = 0 := by
    ext k m
    simp only [Polynomial.coeff_zero, MvPolynomial.coeff_zero]
    by_cases hm : m 1 % 2 = 1
    · exact hA k m hm
    · have hsum := congrArg (fun p : P3 => (p.coeff k).coeff m) h
      rw [Polynomial.coeff_add, MvPolynomial.coeff_add, Polynomial.coeff_zero,
        MvPolynomial.coeff_zero] at hsum
      have hBm : ((B * αP).coeff k).coeff m = 0 := by
        dsimp [αP]
        rw [Polynomial.coeff_mul_C]
        by_cases hm0 : m 1 = 0
        · have hα : α₀ = MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
            simp [α₀, MvPolynomial.monomial_eq]
          rw [hα, (B.coeff k).as_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun n _ => ?_
          rw [MvPolynomial.monomial_mul, mul_one, MvPolynomial.coeff_monomial]
          split_ifs with heq
          · exfalso
            have h1 := DFunLike.congr_fun heq 1
            simp at h1
            omega
          · rfl
        · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          have hm_sub : m = (m - Finsupp.single 1 1) + Finsupp.single 1 1 := by
            ext i
            fin_cases i <;> simp [hr]
          rw [hm_sub, coeff_α0_mul]
          exact hB k (m - Finsupp.single 1 1) (by simp [hr] at hm ⊢; omega)
      rwa [hBm, add_zero] at hsum
  have hB0 : B = 0 := by
    rw [hA0, zero_add] at h
    ext k m
    simp only [Polynomial.coeff_zero, MvPolynomial.coeff_zero]
    by_cases hm : m 1 % 2 = 1
    · exact hB k m hm
    · have hsum := congrArg (fun p : P3 => (p.coeff k).coeff (m + Finsupp.single 1 1)) h
      dsimp [αP] at hsum
      rw [Polynomial.coeff_mul_C, coeff_α0_mul] at hsum
      exact hsum
  exact ⟨hA0, hB0⟩

private lemma lin_indep_P3 (N : Fin 8 → P3)
    (h : substTSV (N 0) + substTSV (N 1) * xP +
      (substTSV (N 2) + substTSV (N 4) * xP) * αP +
      (substTSV (N 3) + substTSV (N 5) * xP +
        (substTSV (N 6) + substTSV (N 7) * xP) * αP) * βP = 0) :
    ∀ i, N i = 0 := by
  have hev_add : ∀ i, evenX (substTSV (N i)) := fun i => evenX_substTSV (N i)
  have hev_xP : evenX xP := evenX_C x₀
  have hev_αP : evenX αP := evenX_C α₀
  have hL : evenX (substTSV (N 0) + substTSV (N 1) * xP +
      (substTSV (N 2) + substTSV (N 4) * xP) * αP) :=
    evenX_add (evenX_add (hev_add 0) (evenX_mul (hev_add 1) hev_xP))
      (evenX_mul (evenX_add (hev_add 2) (evenX_mul (hev_add 4) hev_xP)) hev_αP)
  have hR : evenX (substTSV (N 3) + substTSV (N 5) * xP +
      (substTSV (N 6) + substTSV (N 7) * xP) * αP) :=
    evenX_add (evenX_add (hev_add 3) (evenX_mul (hev_add 5) hev_xP))
      (evenX_mul (evenX_add (hev_add 6) (evenX_mul (hev_add 7) hev_xP)) hev_αP)
  obtain ⟨h0124, h3567⟩ := split_evenX hL hR h
  have ha_add : ∀ i, evenAlpha (substTSV (N i)) := fun i => evenAlpha_substTSV (N i)
  have ha_xP : evenAlpha xP := by
    intro k m hm
    dsimp [xP]
    rw [Polynomial.coeff_C]
    split_ifs
    · dsimp [x₀]
      rw [MvPolynomial.coeff_X]
      split_ifs with heq
      · exfalso; have h1 := DFunLike.congr_fun heq 1; simp at h1; omega
      · rfl
    · simp
  obtain ⟨h01, h24⟩ := split_evenAlpha (evenAlpha_add (ha_add 0) (evenAlpha_mul (ha_add 1) ha_xP))
    (evenAlpha_add (ha_add 2) (evenAlpha_mul (ha_add 4) ha_xP)) h0124
  obtain ⟨h35, h67⟩ := split_evenAlpha (evenAlpha_add (ha_add 3) (evenAlpha_mul (ha_add 5) ha_xP))
    (evenAlpha_add (ha_add 6) (evenAlpha_mul (ha_add 7) ha_xP)) h3567
  rw [mul_comm (substTSV (N 1)) xP] at h01
  rw [mul_comm (substTSV (N 4)) xP] at h24
  rw [mul_comm (substTSV (N 5)) xP] at h35
  rw [mul_comm (substTSV (N 7)) xP] at h67
  obtain ⟨h0, h1⟩ := substTSV_add_xP_mul_eq_zero _ _ h01
  obtain ⟨h2, h4⟩ := substTSV_add_xP_mul_eq_zero _ _ h24
  obtain ⟨h3, h5⟩ := substTSV_add_xP_mul_eq_zero _ _ h35
  obtain ⟨h6, h7⟩ := substTSV_add_xP_mul_eq_zero _ _ h67
  intro i
  fin_cases i <;> assumption

private noncomputable def K_sub : Subfield L :=
  Subfield.closure {tL, sL, vL}

private lemma K_algebraMap_eq (c : ↥K_sub) : algebraMap (↥K_sub) L c = (c : L) := rfl

private noncomputable def K_carrier : Subfield L where
  carrier := { z | ∃ P Q : P3, Q ≠ 0 ∧ z = ι (substTSV P) / ι (substTSV Q) }
  add_mem' := by
    rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
    refine ⟨P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
    have hne₁ : ι (substTSV Q₁) ≠ 0 := by
      simpa only [map_zero] using ι_injective.ne (fun h => hQ₁ (substTSV_injective h))
    have hne₂ : ι (substTSV Q₂) ≠ 0 := by
      simpa only [map_zero] using ι_injective.ne (fun h => hQ₂ (substTSV_injective h))
    simp only [map_add, map_mul]
    field_simp [hne₁, hne₂]
  zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    exact ⟨-P, Q, hQ, by simp [map_neg, neg_div]⟩
  mul_mem' := by
    rintro _ _ ⟨P₁, Q₁, hQ₁, rfl⟩ ⟨P₂, Q₂, hQ₂, rfl⟩
    refine ⟨P₁ * P₂, Q₁ * Q₂, mul_ne_zero hQ₁ hQ₂, ?_⟩
    simp only [map_mul]
    ring
  one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
  inv_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    by_cases hP : P = 0
    · subst hP; simp; exact ⟨0, 1, one_ne_zero, by simp⟩
    · refine ⟨Q, P, hP, ?_⟩
      simp [inv_div]

private lemma tL_mem_K_carrier : tL ∈ K_carrier :=
  ⟨Polynomial.C x₀, 1, one_ne_zero, by simp [tL, t₀, substTSV, φ2, x₀, φ2fn]⟩

private lemma sL_mem_K_carrier : sL ∈ K_carrier :=
  ⟨Polynomial.C α₀, 1, one_ne_zero, by simp [sL, s₀, substTSV, φ2, α₀, x₀, φ2fn]⟩

private lemma vL_mem_K_carrier : vL ∈ K_carrier :=
  ⟨Polynomial.X, 1, one_ne_zero, by simp [vL, v₀, substTSV]⟩

private lemma K_sub_le_K_carrier : K_sub ≤ K_carrier := by
  refine Subfield.closure_le.mpr ?_
  intro z hz
  rcases hz with rfl | rfl | rfl
  · exact tL_mem_K_carrier
  · exact sL_mem_K_carrier
  · exact vL_mem_K_carrier

private lemma mem_K_sub_repr {z : L} (hz : z ∈ K_sub) :
    ∃ P Q : P3, Q ≠ 0 ∧ z = ι (substTSV P) / ι (substTSV Q) :=
  K_sub_le_K_carrier hz

private lemma tL_mem_K : tL ∈ K_sub := Subfield.subset_closure (by simp)
private lemma sL_mem_K : sL ∈ K_sub := Subfield.subset_closure (by simp)
private lemma vL_mem_K : vL ∈ K_sub := Subfield.subset_closure (by simp)
private lemma uL_mem_K : sL / tL ∈ K_sub := K_sub.div_mem sL_mem_K tL_mem_K

private lemma xL_ne_zero : xL ≠ 0 := by
  change ι xP ≠ 0
  dsimp [xP, x₀]
  simpa only [map_zero] using ι_injective.ne (Polynomial.C_ne_zero.mpr (MvPolynomial.X_ne_zero 0))

private lemma tL_ne_zero : tL ≠ 0 := by
  have ht : tL = xL ^ 2 := by simp [tL, xL, t₀, xP, map_pow]
  rw [ht]
  exact pow_ne_zero 2 xL_ne_zero

private lemma substTSV_mem_K (P : P3) : ι (substTSV P) ∈ K_sub := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact K_sub.add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    have hvX : ι (substTSV Polynomial.X) = vL := by simp [substTSV, vL]
    rw [hvX]
    refine K_sub.mul_mem ?_ (K_sub.pow_mem vL_mem_K n)
    have hC : substTSV (Polynomial.C a) = Polynomial.C (φ2 a) := by simp [substTSV]
    rw [hC]
    clear hC n
    induction a using MvPolynomial.induction_on with
    | C c =>
      have hc : c = 0 ∨ c = 1 := by fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
      rcases hc with rfl | rfl
      · simp only [map_zero]; exact K_sub.zero_mem
      · simp only [map_one]; exact K_sub.one_mem
    | add p q hp hq =>
      rw [map_add, Polynomial.C_add, map_add]
      exact K_sub.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, Polynomial.C_mul, map_mul]
      refine K_sub.mul_mem hp ?_
      fin_cases i <;> dsimp
      · rw [show ι (Polynomial.C (φ2 (MvPolynomial.X 0))) = tL by simp [φ2, φ2fn, t₀, tL]]
        exact tL_mem_K
      · rw [show ι (Polynomial.C (φ2 (MvPolynomial.X 1))) = sL by simp [φ2, φ2fn, s₀, sL]]
        exact sL_mem_K

private lemma ι_pow4_mem_K (p : P3) : (ι p) ^ 4 ∈ K_sub := by
  induction p using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, add_pow4_char2 two_eq_zero_L]
    exact K_sub.add_mem ha hb
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, mul_pow, pow_right_comm]
    refine K_sub.mul_mem ?_ (K_sub.pow_mem ?_ n)
    · induction a using MvPolynomial.induction_on with
      | C c =>
        have hc : c = 0 ∨ c = 1 := by fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hc with rfl | rfl
        · simp only [map_zero, zero_pow (by decide : 4 ≠ 0)]
          exact K_sub.zero_mem
        · simp only [map_one, one_pow]
          exact K_sub.one_mem
      | add p q hp hq =>
        rw [Polynomial.C_add, map_add, add_pow4_char2 two_eq_zero_L]
        exact K_sub.add_mem hp hq
      | mul_X p i hp =>
        rw [Polynomial.C_mul, map_mul, mul_pow]
        refine K_sub.mul_mem hp ?_
        fin_cases i <;> dsimp
        · have hx4 : (ι (Polynomial.C (MvPolynomial.X 0))) ^ 4 = tL ^ 2 := by
            simp [tL, t₀, x₀, map_pow]; ring
          rw [hx4]
          exact K_sub.pow_mem tL_mem_K 2
        · have hα4 : (ι (Polynomial.C (MvPolynomial.X 1))) ^ 4 = sL ^ 2 / tL := by
            have hx2 : (ι (Polynomial.C (MvPolynomial.X 0))) ^ 2 = tL := by
              simp [tL, t₀, x₀, map_pow]
            have hs2 : (ι (Polynomial.C (MvPolynomial.X 1))) ^ 4 * tL = sL ^ 2 := by
              simp only [tL, sL, t₀, s₀, x₀, α₀, ← map_pow, ← map_mul]
              congr 1; ring
            exact eq_div_of_mul_eq tL_ne_zero hs2
          rw [hα4]
          exact K_sub.div_mem (K_sub.pow_mem sL_mem_K 2) tL_mem_K
    · have hβ4 : (ι Polynomial.X) ^ 4 = vL ^ 2 + tL := by
        have h1 : ι Polynomial.X ^ 2 = vL + xL := by
          simp only [vL, xL, v₀, xP, ← map_pow, ← map_add]
          congr 1
          rw [add_assoc, add_eq_left.mpr ?_]
          -- x₀ + x₀ = 0
          calc Polynomial.C x₀ + Polynomial.C x₀ = 2 * Polynomial.C x₀ := by ring
            _ = 0 := by rw [two_eq_zero_P3, zero_mul]
        calc (ι Polynomial.X) ^ 4 = (ι Polynomial.X ^ 2) ^ 2 := by ring
          _ = (vL + xL) ^ 2 := by rw [h1]
          _ = vL ^ 2 + xL ^ 2 := add_sq_char2 two_eq_zero_L vL xL
          _ = vL ^ 2 + tL := by simp [tL, xL, t₀, xP, map_pow]
      rw [hβ4]
      exact K_sub.add_mem (K_sub.pow_mem vL_mem_K 2) tL_mem_K

private lemma mem_K_pow4 (z : L) : z ^ 4 ∈ K_sub := by
  induction z using Localization.induction_on with
  | H pq =>
    rcases pq with ⟨p, q⟩
    rw [FractionRing.mk_eq_div, div_pow]
    exact K_sub.div_mem (ι_pow4_mem_K p) (ι_pow4_mem_K q)

private lemma xL_sq : xL ^ 2 = tL := by simp [xL, tL, xP, t₀, map_pow]

private lemma αL_sq : αL ^ 2 = (sL / tL) * xL := by
  have hx2 : xL ^ 2 = tL := xL_sq
  have hs : αL ^ 2 * xL = sL := by
    simp only [αL, xL, sL, αP, xP, s₀, x₀, ← map_pow, ← map_mul]
  calc αL ^ 2 = αL ^ 2 * xL ^ 2 / tL := by rw [hx2, mul_div_cancel_right₀ _ tL_ne_zero]
    _ = (αL ^ 2 * xL) * xL / tL := by ring
    _ = (sL / tL) * xL := by rw [hs]; ring

private lemma βL_sq : βL ^ 2 = vL + xL := by
  simp only [βL, vL, xL, βP, v₀, xP, ← map_pow, ← map_add]
  congr 1
  calc Polynomial.X ^ 2 = Polynomial.X ^ 2 + (Polynomial.C x₀ + Polynomial.C x₀) := by
        have h : Polynomial.C x₀ + Polynomial.C x₀ = 0 := by
          calc Polynomial.C x₀ + Polynomial.C x₀ = 2 * Polynomial.C x₀ := by ring
            _ = 0 := by rw [two_eq_zero_P3, zero_mul]
        rw [h, add_zero]
    _ = (Polynomial.X ^ 2 + Polynomial.C x₀) + Polynomial.C x₀ := by ring

private noncomputable def basisVecs : Fin 8 → L :=
  ![1, xL, αL, βL, xL * αL, xL * βL, αL * βL, xL * αL * βL]

private lemma span_basisVecs_mul_closed :
    let M8 := Submodule.span (↥K_sub) (Set.range basisVecs)
    (∀ w ∈ M8, xL * w ∈ M8) ∧ (∀ w ∈ M8, αL * w ∈ M8) ∧ (∀ w ∈ M8, βL * w ∈ M8) := by
  intro M8
  have mem_b : ∀ i : Fin 8, basisVecs i ∈ M8 := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hk_smul : ∀ (k : L) (hk : k ∈ K_sub) (w : L), w ∈ M8 → k * w ∈ M8 := by
    intro k hk w hw
    have : k * w = (⟨k, hk⟩ : ↥K_sub) • w := rfl
    rw [this]
    exact M8.smul_mem ⟨k, hk⟩ hw
  have hmul_gen : ∀ (z : L), (∀ i : Fin 8, z * basisVecs i ∈ M8) → ∀ w ∈ M8, z * w ∈ M8 := by
    intro z hz w hw
    induction hw using Submodule.span_induction with
    | mem _ hmem => rcases hmem with ⟨i, rfl⟩; exact hz i
    | zero => rw [mul_zero]; exact M8.zero_mem
    | add x y _ _ hx hy => rw [mul_add]; exact M8.add_mem hx hy
    | smul c x _ hx =>
      have heq : z * (c • x) = c • (z * x) := by
        change z * ((c : L) * x) = (c : L) * (z * x)
        ring
      rw [heq]
      exact M8.smul_mem c hx
  refine ⟨hmul_gen xL ?_, hmul_gen αL ?_, hmul_gen βL ?_⟩
  · intro i
    fin_cases i <;> dsimp
    · simpa [basisVecs] using mem_b 1
    · rw [show xL * basisVecs 1 = tL * basisVecs 0 by simp [basisVecs]; rw [← sq, xL_sq]]
      exact hk_smul tL tL_mem_K _ (mem_b 0)
    · simpa [basisVecs] using mem_b 4
    · simpa [basisVecs] using mem_b 5
    · rw [show xL * basisVecs 4 = tL * basisVecs 2 by
        simp [basisVecs]; linear_combination αL * xL_sq]
      exact hk_smul tL tL_mem_K _ (mem_b 2)
    · rw [show xL * basisVecs 5 = tL * basisVecs 3 by
        simp [basisVecs]; linear_combination βL * xL_sq]
      exact hk_smul tL tL_mem_K _ (mem_b 3)
    · simpa [basisVecs, mul_assoc] using mem_b 7
    · rw [show xL * basisVecs 7 = tL * basisVecs 6 by
        simp [basisVecs]; linear_combination (αL * βL) * xL_sq]
      exact hk_smul tL tL_mem_K _ (mem_b 6)
  · intro i
    fin_cases i <;> dsimp
    · simpa [basisVecs] using mem_b 2
    · simpa [basisVecs, mul_comm] using mem_b 4
    · rw [show αL * basisVecs 2 = (sL / tL) * basisVecs 1 by
        simp [basisVecs, ← sq, αL_sq]]
      exact hk_smul _ uL_mem_K _ (mem_b 1)
    · simpa [basisVecs] using mem_b 6
    · rw [show αL * basisVecs 4 = sL * basisVecs 0 by
        simp [basisVecs]
        have : αL * (xL * αL) = αL ^ 2 * xL := by ring
        rw [this, αL_sq]
        calc (sL / tL) * xL * xL = (sL / tL) * xL ^ 2 := by ring
          _ = (sL / tL) * tL := by rw [xL_sq]
          _ = sL := div_mul_cancel₀ sL tL_ne_zero]
      exact hk_smul sL sL_mem_K _ (mem_b 0)
    · simpa [basisVecs, mul_comm, mul_left_comm, mul_assoc] using mem_b 7
    · rw [show αL * basisVecs 6 = (sL / tL) * basisVecs 5 by
        simp [basisVecs]; linear_combination βL * αL_sq]
      exact hk_smul _ uL_mem_K _ (mem_b 5)
    · rw [show αL * basisVecs 7 = sL * basisVecs 3 by
        simp [basisVecs]
        have : αL * (xL * αL * βL) = (αL ^ 2 * xL) * βL := by ring
        rw [this, αL_sq]
        calc ((sL / tL) * xL * xL) * βL = (sL / tL) * xL ^ 2 * βL := by ring
          _ = (sL / tL) * tL * βL := by rw [xL_sq]
          _ = sL * βL := by rw [div_mul_cancel₀ sL tL_ne_zero]]
      exact hk_smul sL sL_mem_K _ (mem_b 3)
  · intro i
    fin_cases i <;> dsimp
    · simpa [basisVecs] using mem_b 3
    · simpa [basisVecs, mul_comm] using mem_b 5
    · simpa [basisVecs, mul_comm] using mem_b 6
    · rw [show βL * basisVecs 3 = vL * basisVecs 0 + basisVecs 1 by
        simp [basisVecs, ← sq, βL_sq]]
      exact M8.add_mem (hk_smul vL vL_mem_K _ (mem_b 0)) (mem_b 1)
    · simpa [basisVecs, mul_comm, mul_left_comm, mul_assoc] using mem_b 7
    · rw [show βL * basisVecs 5 = vL * basisVecs 1 + tL * basisVecs 0 by
        simp [basisVecs]
        have h : βL * (xL * βL) = βL ^ 2 * xL := by ring
        rw [h, βL_sq, add_mul, ← sq, xL_sq]]
      exact M8.add_mem (hk_smul vL vL_mem_K _ (mem_b 1)) (hk_smul tL tL_mem_K _ (mem_b 0))
    · rw [show βL * basisVecs 6 = vL * basisVecs 2 + basisVecs 4 by
        simp [basisVecs]
        have h : βL * (αL * βL) = βL ^ 2 * αL := by ring
        rw [h, βL_sq]
        ring]
      exact M8.add_mem (hk_smul vL vL_mem_K _ (mem_b 2)) (mem_b 4)
    · rw [show βL * basisVecs 7 = vL * basisVecs 4 + tL * basisVecs 2 by
        simp [basisVecs]
        have h : βL * (xL * αL * βL) = βL ^ 2 * (xL * αL) := by ring
        rw [h, βL_sq, add_mul]
        linear_combination αL * xL_sq]
      exact M8.add_mem (hk_smul vL vL_mem_K _ (mem_b 4)) (hk_smul tL tL_mem_K _ (mem_b 2))

private lemma span_basisVecs_eq_top : Submodule.span (↥K_sub) (Set.range basisVecs) = ⊤ := by
  let M8 := Submodule.span (↥K_sub) (Set.range basisVecs)
  obtain ⟨hxM, hαM, hβM⟩ := span_basisVecs_mul_closed
  have h1M : (1 : L) ∈ M8 := Submodule.subset_span ⟨0, by simp [basisVecs]⟩
  have hP3 : ∀ p : P3, ι p ∈ M8 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact M8.add_mem ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      suffices h : ∀ w ∈ M8, ι (Polynomial.C a) * w ∈ M8 by
        have hx : ∀ k : ℕ, ∀ w ∈ M8, βL ^ k * w ∈ M8 := by
          intro k
          induction k with
          | zero => intro w hw; simpa using hw
          | succ k ih => intro w hw; rw [pow_succ, mul_assoc]; exact ih _ (hβM w hw)
        have hXβ : ι (Polynomial.X : P3) = βL := rfl
        rw [hXβ]
        simpa using h _ (hx n 1 h1M)
      induction a using MvPolynomial.induction_on with
      | C c =>
        intro w hw
        have hc : c = 0 ∨ c = 1 := by fin_cases c <;> [exact Or.inl rfl; exact Or.inr rfl]
        rcases hc with rfl | rfl
        · simp only [map_zero, zero_mul]
          exact M8.zero_mem
        · simp only [map_one, one_mul]
          exact hw
      | add p q hp hq =>
        intro w hw
        rw [Polynomial.C_add, map_add, add_mul]
        exact M8.add_mem (hp w hw) (hq w hw)
      | mul_X p i hp =>
        intro w hw
        rw [Polynomial.C_mul, map_mul, mul_assoc]
        refine hp _ ?_
        fin_cases i
        · exact hxM w hw
        · exact hαM w hw
  rw [eq_top_iff]
  intro z _
  induction z using Localization.induction_on with
  | H pq =>
    rcases pq with ⟨p, q⟩
    rw [FractionRing.mk_eq_div]
    have hq0 : (q : P3) ≠ 0 := nonZeroDivisors.ne_zero q.2
    have hq_ne : ι (q : P3) ≠ 0 := by
      simpa only [map_zero] using ι_injective.ne hq0
    have hq4_inv : ((ι (q : P3)) ^ 4)⁻¹ ∈ K_sub :=
      K_sub.inv_mem (ι_pow4_mem_K (q : P3))
    have hzeq : ι p / ι (q : P3) = (⟨((ι (q : P3)) ^ 4)⁻¹, hq4_inv⟩ : ↥K_sub) • ι (p * (q : P3) ^ 3) := by
      change ι p / ι (q : P3) = ((ι (q : P3)) ^ 4)⁻¹ * ι (p * (q : P3) ^ 3)
      rw [map_mul, map_pow]
      field_simp [hq_ne]
    change ι p / ι (q : P3) ∈ M8
    rw [hzeq]
    exact M8.smul_mem _ (hP3 (p * (q : P3) ^ 3))

private lemma linearIndependent_basisVecs : LinearIndependent (↥K_sub) basisVecs := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hrep : ∀ i : Fin 8, ∃ P Q : P3, Q ≠ 0 ∧ (c i : L) = ι (substTSV P) / ι (substTSV Q) :=
    fun i => mem_K_sub_repr (c i).2
  choose P Q hQ hc_eq using hrep
  let Qprod : P3 := ∏ i : Fin 8, Q i
  have hQprod_ne : Qprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hQ i
  let N : Fin 8 → P3 := fun i => P i * ∏ j ∈ Finset.univ.erase i, Q j
  have hclear : ∀ i : Fin 8, ι (substTSV Qprod) * (c i : L) = ι (substTSV (N i)) := by
    intro i
    rw [hc_eq i]
    have hQi : Qprod = Q i * ∏ j ∈ Finset.univ.erase i, Q j :=
      (Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ i)).symm
    have hQi_ne : ι (substTSV (Q i)) ≠ 0 := by
      simpa only [map_zero] using ι_injective.ne (fun h => hQ i (substTSV_injective h))
    calc ι (substTSV Qprod) * (ι (substTSV (P i)) / ι (substTSV (Q i)))
        = ι (substTSV (Q i)) * ι (substTSV (∏ j ∈ Finset.univ.erase i, Q j)) *
            (ι (substTSV (P i)) / ι (substTSV (Q i))) := by
              rw [hQi, map_mul, map_mul]
      _ = ι (substTSV (P i)) * ι (substTSV (∏ j ∈ Finset.univ.erase i, Q j)) := by
              field_simp [hQi_ne]
      _ = ι (substTSV (N i)) := by simp [N, map_mul]
  have hzeroL : ι (substTSV Qprod) * (∑ i : Fin 8, (c i : L) * basisVecs i) = 0 := by
    have hc' : (∑ i : Fin 8, (c i : L) * basisVecs i) = 0 := hc
    rw [hc', mul_zero]
  rw [Finset.mul_sum] at hzeroL
  have hzeroL' :
      ι (substTSV (N 0)) + ι (substTSV (N 1)) * xL +
      (ι (substTSV (N 2)) + ι (substTSV (N 4)) * xL) * αL +
      (ι (substTSV (N 3)) + ι (substTSV (N 5)) * xL +
        (ι (substTSV (N 6)) + ι (substTSV (N 7)) * xL) * αL) * βL = 0 := by
    rw [← hzeroL]
    simp_rw [← mul_assoc, hclear]
    rw [Fin.sum_univ_eight]
    simp [basisVecs]
    ring
  have hzeroP3 :
      substTSV (N 0) + substTSV (N 1) * xP +
      (substTSV (N 2) + substTSV (N 4) * xP) * αP +
      (substTSV (N 3) + substTSV (N 5) * xP +
        (substTSV (N 6) + substTSV (N 7) * xP) * αP) * βP = 0 := by
    apply IsFractionRing.injective P3 L
    simpa [ι, xL, αL, βL, map_add, map_mul, map_zero] using hzeroL'
  have hN := lin_indep_P3 N hzeroP3
  intro i
  have hPi : P i = 0 := by
    have hNi := hN i
    dsimp [N] at hNi
    have hprod_ne : (∏ j ∈ Finset.univ.erase i, Q j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hQ j
    exact (mul_eq_zero.mp hNi).resolve_right hprod_ne
  apply Subtype.ext
  rw [hc_eq i, hPi, map_zero, map_zero, zero_div]
  rfl

private noncomputable def b8 : Module.Basis (Fin 8) (↥K_sub) L :=
  Module.Basis.mk linearIndependent_basisVecs (le_of_eq span_basisVecs_eq_top.symm)

private instance instFinDimL : FiniteDimensional (↥K_sub) L := Module.Finite.of_basis b8

private def intermediateFieldEquivSubmodule (E : IntermediateField (↥K_sub) L) :
    E ≃ₗ[↥K_sub] E.toSubalgebra.toSubmodule where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma intermediateField_finrank_eq (E : IntermediateField (↥K_sub) L) :
    Module.finrank (↥K_sub) E = Module.finrank (↥K_sub) E.toSubalgebra.toSubmodule :=
  (intermediateFieldEquivSubmodule E).finrank_eq

private lemma intermediateField_toSubmodule_mono {E₁ E₂ : IntermediateField (↥K_sub) L}
    (h : E₁ ≤ E₂) : E₁.toSubalgebra.toSubmodule ≤ E₂.toSubalgebra.toSubmodule :=
  fun _ hx => h hx

private lemma charP_K : CharP (↥K_sub) 2 := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro hn
    have hnL : (n : L) = 0 := congrArg Subtype.val hn
    by_contra hdvd
    have hmod : n % 2 = 1 := by omega
    have h1L : (1 : L) = 0 := by
      have hdiv := Nat.div_add_mod n 2
      have hcast : (n : L) = (n / 2 : ℕ) * (2 : L) + (n % 2 : ℕ) := by
        calc (n : L) = ((2 * (n / 2) + n % 2 : ℕ) : L) := by rw [hdiv]
          _ = (n / 2 : ℕ) * (2 : L) + (n % 2 : ℕ) := by push_cast; ring
      rw [two_eq_zero_L, mul_zero, zero_add, hmod, Nat.cast_one] at hcast
      rw [← hcast, hnL]
    exact one_ne_zero h1L
  · rintro ⟨m, rfl⟩
    apply Subtype.ext
    change ((2 * m : ℕ) : L) = 0
    push_cast
    rw [two_eq_zero_L, zero_mul]

private lemma coeff_sq_R2_odd (a : R2) (m : Fin 2 →₀ ℕ)
    (hm : m 0 % 2 = 1 ∨ m 1 % 2 = 1) : (a ^ 2).coeff m = 0 := by
  induction a using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_sq_char2 two_eq_zero_R2, MvPolynomial.coeff_add, hp, hq, add_zero]
  | monomial n c =>
    rw [sq, MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial]
    split_ifs with h
    · exfalso
      have h0 := DFunLike.congr_fun h 0
      have h1 := DFunLike.congr_fun h 1
      simp at h0 h1
      omega
    · rfl

private lemma coeff_sq_P3_odd (F : P3) (k : ℕ) (m : Fin 2 →₀ ℕ)
    (hodd : k % 2 = 1 ∨ m 0 % 2 = 1 ∨ m 1 % 2 = 1) :
    ((F ^ 2).coeff k).coeff m = 0 := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_sq_char2 two_eq_zero_P3, Polynomial.coeff_add, MvPolynomial.coeff_add, hp, hq, add_zero]
  | monomial n a =>
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
    split_ifs with hk
    · rcases hodd with hk1 | hm
      · omega
      · exact coeff_sq_R2_odd a m hm
    · simp

private noncomputable def T_P3 : P3 := Polynomial.C (MvPolynomial.X 0)
private noncomputable def S_P3 : P3 := Polynomial.C (MvPolynomial.X 1)
private noncomputable def V_P3 : P3 := Polynomial.X

private lemma substTSV_T : substTSV T_P3 = t₀ := by
  simp [substTSV, T_P3, t₀, φ2, φ2fn]

private lemma substTSV_S : substTSV S_P3 = s₀ := by
  simp [substTSV, S_P3, s₀, φ2, φ2fn]

private lemma substTSV_V : substTSV V_P3 = v₀ := by
  simp [substTSV, V_P3, v₀]

private lemma coeff_mul_T_P3 (G : P3) (k : ℕ) (m : Fin 2 →₀ ℕ) :
    ((G * T_P3).coeff k).coeff m =
      if 0 < m 0 then ((G.coeff k).coeff (m - Finsupp.single 0 1)) else 0 := by
  dsimp [T_P3]
  rw [Polynomial.coeff_mul_C]
  by_cases hm0 : 0 < m 0
  · rw [if_pos hm0]
    have hsub : m = (m - Finsupp.single 0 1) + Finsupp.single 0 1 := by
      ext i
      fin_cases i
      · simp; omega
      · simp
    conv_lhs => rw [hsub]
    change MvPolynomial.coeff ((m - Finsupp.single 0 1) + Finsupp.single 0 1) (G.coeff k * x₀) = _
    rw [mul_comm]
    exact coeff_x0_mul (G.coeff k) (m - Finsupp.single 0 1)
  · rw [if_neg hm0]
    have hx : MvPolynomial.X (R := ZMod 2) (0 : Fin 2) = MvPolynomial.monomial (Finsupp.single 0 1) 1 := by
      simp [MvPolynomial.monomial_eq]
    rw [hx, (G.coeff k).as_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [MvPolynomial.monomial_mul, mul_one, MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso; have h0 := DFunLike.congr_fun heq 0; simp at h0; omega
    · rfl

private lemma coeff_mul_S_P3 (G : P3) (k : ℕ) (m : Fin 2 →₀ ℕ) :
    ((G * S_P3).coeff k).coeff m =
      if 0 < m 1 then ((G.coeff k).coeff (m - Finsupp.single 1 1)) else 0 := by
  dsimp [S_P3]
  rw [Polynomial.coeff_mul_C]
  by_cases hm1 : 0 < m 1
  · rw [if_pos hm1]
    have hsub : m = (m - Finsupp.single 1 1) + Finsupp.single 1 1 := by
      ext i
      fin_cases i
      · simp
      · simp; omega
    conv_lhs => rw [hsub]
    exact coeff_α0_mul (G.coeff k) (m - Finsupp.single 1 1)
  · rw [if_neg hm1]
    have hα : MvPolynomial.X (R := ZMod 2) (1 : Fin 2) = MvPolynomial.monomial (Finsupp.single 1 1) 1 := by
      simp [MvPolynomial.monomial_eq]
    rw [hα, (G.coeff k).as_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [MvPolynomial.monomial_mul, mul_one, MvPolynomial.coeff_monomial]
    split_ifs with heq
    · exfalso; have h1 := DFunLike.congr_fun heq 1; simp at h1; omega
    · rfl

private lemma coeff_mul_V_P3 (G : P3) (k : ℕ) :
    (G * V_P3).coeff (k + 1) = G.coeff k := by
  dsimp [V_P3]
  exact Polynomial.coeff_mul_X G k

private lemma sq_six_terms_zero (B₀ B₁ C₀ C₁ D₀ D₁ : P3)
    (h : (B₀ ^ 2 + T_P3 * B₁ ^ 2) * S_P3 + (C₀ ^ 2 + T_P3 * C₁ ^ 2) * T_P3 +
      (D₀ ^ 2 + T_P3 * D₁ ^ 2) * S_P3 * V_P3 = 0) :
    B₀ = 0 ∧ B₁ = 0 ∧ C₀ = 0 ∧ C₁ = 0 ∧ D₀ = 0 ∧ D₁ = 0 := by
  have hT_ne : T_P3 ≠ 0 := Polynomial.C_ne_zero.mpr (MvPolynomial.X_ne_zero 0)
  have hS_ne : S_P3 ≠ 0 := Polynomial.C_ne_zero.mpr (MvPolynomial.X_ne_zero 1)
  have hV_ne : V_P3 ≠ 0 := Polynomial.X_ne_zero
  have hrew : (B₀ ^ 2 * S_P3) + ((B₁ ^ 2 * T_P3) * S_P3) +
      ((C₀ ^ 2 * T_P3) + (C₁ ^ 2 * T_P3) * T_P3) +
      ((D₀ ^ 2 * S_P3) * V_P3 + ((D₁ ^ 2 * T_P3) * S_P3) * V_P3) = 0 := by
    rw [← h]; ring
  have hB₀ : B₀ = 0 := by
    suffices hs : B₀ ^ 2 = 0 by exact (pow_eq_zero_iff two_ne_zero).mp hs
    ext k m
    rw [Polynomial.coeff_zero, MvPolynomial.coeff_zero]
    by_cases hodd : k % 2 = 1 ∨ m 0 % 2 = 1 ∨ m 1 % 2 = 1
    · exact coeff_sq_P3_odd B₀ k m hodd
    · push Not at hodd
      have hm0 : m 0 % 2 = 0 := by omega
      have hm1 : m 1 % 2 = 0 := by omega
      have hk0 : k % 2 = 0 := by omega
      let n : Fin 2 →₀ ℕ := m + Finsupp.single 1 1
      have hpt := congrArg (fun p : P3 => (p.coeff k).coeff n) hrew
      have hn0 : n 0 = m 0 := by simp [n]
      have hn1 : n 1 = m 1 + 1 := by simp [n]
      have h1 : ((B₀ ^ 2 * S_P3).coeff k).coeff n = ((B₀ ^ 2).coeff k).coeff m := by
        rw [coeff_mul_S_P3]
        simp [n, hn1]
      have h2 : (((B₁ ^ 2 * T_P3) * S_P3).coeff k).coeff n = 0 := by
        rw [coeff_mul_S_P3, if_pos (by omega)]
        have hsub : n - Finsupp.single 1 1 = m := by ext i; fin_cases i <;> simp [n]
        rw [hsub, coeff_mul_T_P3]
        split_ifs with hgt
        · refine coeff_sq_P3_odd B₁ k _ (Or.inr (Or.inl ?_))
          simp; omega
        · rfl
      have h3 : ((C₀ ^ 2 * T_P3).coeff k).coeff n = 0 := by
        rw [coeff_mul_T_P3]
        split_ifs with hgt
        · refine coeff_sq_P3_odd C₀ k _ (Or.inr (Or.inr ?_))
          simp [hn1]; omega
        · rfl
      have h4 : (((C₁ ^ 2 * T_P3) * T_P3).coeff k).coeff n = 0 := by
        rw [coeff_mul_T_P3]
        split_ifs with hgt
        · rw [coeff_mul_T_P3]
          split_ifs with hgt2
          · refine coeff_sq_P3_odd C₁ k _ (Or.inr (Or.inr ?_))
            simp [hn1]; omega
          · rfl
        · rfl
      have h5 : (((D₀ ^ 2 * S_P3) * V_P3).coeff k).coeff n = 0 := by
        rcases k with _ | k'
        · simp [V_P3]
        · rw [coeff_mul_V_P3, coeff_mul_S_P3, if_pos (by omega)]
          exact coeff_sq_P3_odd D₀ k' _ (Or.inl (by omega))
      have h6 : ((((D₁ ^ 2 * T_P3) * S_P3) * V_P3).coeff k).coeff n = 0 := by
        rcases k with _ | k'
        · simp [V_P3]
        · rw [coeff_mul_V_P3, coeff_mul_S_P3, if_pos (by omega)]
          have hsub : n - Finsupp.single 1 1 = m := by ext i; fin_cases i <;> simp [n]
          rw [hsub, coeff_mul_T_P3]
          split_ifs with hgt
          · exact coeff_sq_P3_odd D₁ k' _ (Or.inl (by omega))
          · rfl
      simp only [Polynomial.coeff_add, MvPolynomial.coeff_add, Polynomial.coeff_zero,
        MvPolynomial.coeff_zero] at hpt
      rw [h1, h2, h3, h4, h5, h6] at hpt
      simpa using hpt
  have hB₁ : B₁ = 0 := by
    suffices hs : B₁ ^ 2 = 0 by exact (pow_eq_zero_iff two_ne_zero).mp hs
    ext k m
    rw [Polynomial.coeff_zero, MvPolynomial.coeff_zero]
    by_cases hodd : k % 2 = 1 ∨ m 0 % 2 = 1 ∨ m 1 % 2 = 1
    · exact coeff_sq_P3_odd B₁ k m hodd
    · push Not at hodd
      have hm0 : m 0 % 2 = 0 := by omega
      have hm1 : m 1 % 2 = 0 := by omega
      have hk0 : k % 2 = 0 := by omega
      let n : Fin 2 →₀ ℕ := m + Finsupp.single 0 1 + Finsupp.single 1 1
      have hpt := congrArg (fun p : P3 => (p.coeff k).coeff n) hrew
      have hn0 : n 0 = m 0 + 1 := by simp [n]
      have hn1 : n 1 = m 1 + 1 := by simp [n]
      have h2 : (((B₁ ^ 2 * T_P3) * S_P3).coeff k).coeff n = ((B₁ ^ 2).coeff k).coeff m := by
        rw [coeff_mul_S_P3, if_pos (by omega)]
        have hsub1 : n - Finsupp.single 1 1 = m + Finsupp.single 0 1 := by
          ext i; fin_cases i <;> simp [n]
        rw [hsub1, coeff_mul_T_P3, if_pos (by simp)]
        have hsub0 : m + Finsupp.single 0 1 - Finsupp.single 0 1 = m := by
          ext i; fin_cases i <;> simp
        rw [hsub0]
      have h1 : ((B₀ ^ 2 * S_P3).coeff k).coeff n = 0 := by simp [hB₀]
      have h3 : ((C₀ ^ 2 * T_P3).coeff k).coeff n = 0 := by
        rw [coeff_mul_T_P3, if_pos (by omega)]
        refine coeff_sq_P3_odd C₀ k _ (Or.inr (Or.inr ?_))
        simp [hn1]; omega
      have h4 : (((C₁ ^ 2 * T_P3) * T_P3).coeff k).coeff n = 0 := by
        rw [coeff_mul_T_P3, if_pos (by omega), coeff_mul_T_P3]
        split_ifs with hgt2
        · refine coeff_sq_P3_odd C₁ k _ (Or.inr (Or.inr ?_))
          simp [hn1]; omega
        · rfl
      have h5 : (((D₀ ^ 2 * S_P3) * V_P3).coeff k).coeff n = 0 := by
        rcases k with _ | k'
        · simp [V_P3]
        · rw [coeff_mul_V_P3, coeff_mul_S_P3, if_pos (by omega)]
          exact coeff_sq_P3_odd D₀ k' _ (Or.inl (by omega))
      have h6 : ((((D₁ ^ 2 * T_P3) * S_P3) * V_P3).coeff k).coeff n = 0 := by
        rcases k with _ | k'
        · simp [V_P3]
        · rw [coeff_mul_V_P3, coeff_mul_S_P3, if_pos (by omega)]
          have hsub : n - Finsupp.single 1 1 = m + Finsupp.single 0 1 := by
            ext i; fin_cases i <;> simp [n]
          rw [hsub, coeff_mul_T_P3, if_pos (by simp)]
          exact coeff_sq_P3_odd D₁ k' _ (Or.inl (by omega))
      simp only [Polynomial.coeff_add, MvPolynomial.coeff_add, Polynomial.coeff_zero,
        MvPolynomial.coeff_zero] at hpt
      rw [h1, h2, h3, h4, h5, h6] at hpt
      simpa using hpt
  have hC₀ : C₀ = 0 := by
    suffices hs : C₀ ^ 2 = 0 by exact (pow_eq_zero_iff two_ne_zero).mp hs
    ext k m
    rw [Polynomial.coeff_zero, MvPolynomial.coeff_zero]
    by_cases hodd : k % 2 = 1 ∨ m 0 % 2 = 1 ∨ m 1 % 2 = 1
    · exact coeff_sq_P3_odd C₀ k m hodd
    · push Not at hodd
      have hm0 : m 0 % 2 = 0 := by omega
      have hm1 : m 1 % 2 = 0 := by omega
      have hk0 : k % 2 = 0 := by omega
      let n : Fin 2 →₀ ℕ := m + Finsupp.single 0 1
      have hpt := congrArg (fun p : P3 => (p.coeff k).coeff n) hrew
      have hn0 : n 0 = m 0 + 1 := by simp [n]
      have hn1 : n 1 = m 1 := by simp [n]
      have h3 : ((C₀ ^ 2 * T_P3).coeff k).coeff n = ((C₀ ^ 2).coeff k).coeff m := by
        rw [coeff_mul_T_P3, if_pos (by omega)]
        have hsub : n - Finsupp.single 0 1 = m := by ext i; fin_cases i <;> simp [n]
        rw [hsub]
      have h1 : ((B₀ ^ 2 * S_P3).coeff k).coeff n = 0 := by simp [hB₀]
      have h2 : (((B₁ ^ 2 * T_P3) * S_P3).coeff k).coeff n = 0 := by simp [hB₁]
      have h4 : (((C₁ ^ 2 * T_P3) * T_P3).coeff k).coeff n = 0 := by
        have hsub : n - Finsupp.single 0 1 = m := by ext i; fin_cases i <;> simp [n]
        rw [coeff_mul_T_P3, if_pos (by omega), hsub, coeff_mul_T_P3]
        split_ifs with hgt2
        · refine coeff_sq_P3_odd C₁ k _ (Or.inr (Or.inl ?_))
          simp; omega
        · rfl
      have h5 : (((D₀ ^ 2 * S_P3) * V_P3).coeff k).coeff n = 0 := by
        rcases k with _ | k'
        · simp [V_P3]
        · rw [coeff_mul_V_P3, coeff_mul_S_P3]
          split_ifs with hgt
          · exact coeff_sq_P3_odd D₀ k' _ (Or.inl (by omega))
          · rfl
      have h6 : ((((D₁ ^ 2 * T_P3) * S_P3) * V_P3).coeff k).coeff n = 0 := by
        rcases k with _ | k'
        · simp [V_P3]
        · rw [coeff_mul_V_P3, coeff_mul_S_P3]
          split_ifs with hgt
          · rw [coeff_mul_T_P3]
            split_ifs with hgt2
            · exact coeff_sq_P3_odd D₁ k' _ (Or.inl (by omega))
            · rfl
          · rfl
      simp only [Polynomial.coeff_add, MvPolynomial.coeff_add, Polynomial.coeff_zero,
        MvPolynomial.coeff_zero] at hpt
      rw [h1, h2, h3, h4, h5, h6] at hpt
      simpa using hpt
  have hC₁ : C₁ = 0 := by
    suffices hs : C₁ ^ 2 = 0 by exact (pow_eq_zero_iff two_ne_zero).mp hs
    ext k m
    rw [Polynomial.coeff_zero, MvPolynomial.coeff_zero]
    by_cases hodd : k % 2 = 1 ∨ m 0 % 2 = 1 ∨ m 1 % 2 = 1
    · exact coeff_sq_P3_odd C₁ k m hodd
    · push Not at hodd
      have hm0 : m 0 % 2 = 0 := by omega
      have hm1 : m 1 % 2 = 0 := by omega
      have hk0 : k % 2 = 0 := by omega
      let n : Fin 2 →₀ ℕ := m + Finsupp.single 0 2
      have hpt := congrArg (fun p : P3 => (p.coeff k).coeff n) hrew
      have hn0 : n 0 = m 0 + 2 := by simp [n]
      have hn1 : n 1 = m 1 := by simp [n]
      have h4 : (((C₁ ^ 2 * T_P3) * T_P3).coeff k).coeff n = ((C₁ ^ 2).coeff k).coeff m := by
        rw [coeff_mul_T_P3, if_pos (by omega), coeff_mul_T_P3, if_pos (by simp [n])]
        have hsub : n - Finsupp.single 0 1 - Finsupp.single 0 1 = m := by
          ext i; fin_cases i <;> simp [n]
        rw [hsub]
      have h1 : ((B₀ ^ 2 * S_P3).coeff k).coeff n = 0 := by simp [hB₀]
      have h2 : (((B₁ ^ 2 * T_P3) * S_P3).coeff k).coeff n = 0 := by simp [hB₁]
      have h3 : ((C₀ ^ 2 * T_P3).coeff k).coeff n = 0 := by simp [hC₀]
      have h5 : (((D₀ ^ 2 * S_P3) * V_P3).coeff k).coeff n = 0 := by
        rcases k with _ | k'
        · simp [V_P3]
        · rw [coeff_mul_V_P3, coeff_mul_S_P3]
          split_ifs with hgt
          · exact coeff_sq_P3_odd D₀ k' _ (Or.inl (by omega))
          · rfl
      have h6 : ((((D₁ ^ 2 * T_P3) * S_P3) * V_P3).coeff k).coeff n = 0 := by
        rcases k with _ | k'
        · simp [V_P3]
        · rw [coeff_mul_V_P3, coeff_mul_S_P3]
          split_ifs with hgt
          · rw [coeff_mul_T_P3]
            split_ifs with hgt2
            · exact coeff_sq_P3_odd D₁ k' _ (Or.inl (by omega))
            · rfl
          · rfl
      simp only [Polynomial.coeff_add, MvPolynomial.coeff_add, Polynomial.coeff_zero,
        MvPolynomial.coeff_zero] at hpt
      rw [h1, h2, h3, h4, h5, h6] at hpt
      simpa using hpt
  have hrewD : (D₀ ^ 2 + T_P3 * D₁ ^ 2) * S_P3 * V_P3 = 0 := by
    rw [hB₀, hB₁, hC₀, hC₁] at h
    simpa using h
  have hD : D₀ ^ 2 + T_P3 * D₁ ^ 2 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hrewD).resolve_right hV_ne)).resolve_right hS_ne
  have hD₀ : D₀ = 0 := by
    suffices hs : D₀ ^ 2 = 0 by exact (pow_eq_zero_iff two_ne_zero).mp hs
    ext k m
    rw [Polynomial.coeff_zero, MvPolynomial.coeff_zero]
    by_cases hodd : k % 2 = 1 ∨ m 0 % 2 = 1 ∨ m 1 % 2 = 1
    · exact coeff_sq_P3_odd D₀ k m hodd
    · push Not at hodd
      have hpt := congrArg (fun p : P3 => (p.coeff k).coeff m) hD
      rw [Polynomial.coeff_add, MvPolynomial.coeff_add, mul_comm T_P3 (D₁ ^ 2), coeff_mul_T_P3] at hpt
      split_ifs at hpt with hgt
      · rw [coeff_sq_P3_odd D₁ k _ (Or.inr (Or.inl (by simp; omega))), add_zero] at hpt
        simpa using hpt
      · simpa using hpt
  have hD₁ : D₁ = 0 := by
    rw [hD₀, zero_pow (by norm_num), zero_add] at hD
    exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp hD).resolve_left hT_ne)
  exact ⟨hB₀, hB₁, hC₀, hC₁, hD₀, hD₁⟩

private noncomputable def M : IntermediateField (↥K_sub) L :=
  IntermediateField.adjoin (↥K_sub) {xL}

private noncomputable def M_carrier : IntermediateField (↥K_sub) L where
  toSubsemiring :=
    { carrier := (Submodule.span (↥K_sub) ({1, xL} : Set L) : Set L)
      mul_mem' := by
        intro a b ha hb
        rw [SetLike.mem_coe, Submodule.mem_span_pair] at ha hb ⊢
        rcases ha with ⟨a₀, a₁, rfl⟩
        rcases hb with ⟨b₀, b₁, rfl⟩
        refine ⟨a₀ * b₀ + a₁ * b₁ * ⟨tL, tL_mem_K⟩, a₀ * b₁ + a₁ * b₀, ?_⟩
        simp only [Algebra.smul_def, K_algebraMap_eq, Subfield.coe_add, Subfield.coe_mul]
        rw [← xL_sq]
        ring
      one_mem' := by
        rw [SetLike.mem_coe]
        exact Submodule.subset_span (by simp)
      add_mem' := fun ha hb => (Submodule.span (↥K_sub) ({1, xL} : Set L)).add_mem ha hb
      zero_mem' := (Submodule.span (↥K_sub) ({1, xL} : Set L)).zero_mem }
  algebraMap_mem' := fun c => by
    rw [SetLike.mem_coe, Algebra.algebraMap_eq_smul_one]
    exact (Submodule.span (↥K_sub) ({1, xL} : Set L)).smul_mem c (Submodule.subset_span (by simp))
  inv_mem' := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; simp
    · rw [SetLike.mem_coe, Submodule.mem_span_pair] at hz
      rcases hz with ⟨a, b, rfl⟩
      have hsqK : (a • (1 : L) + b • xL) ^ 2 = ((a ^ 2 + b ^ 2 * ⟨tL, tL_mem_K⟩ : ↥K_sub) : L) := by
        simp only [Algebra.smul_def, K_algebraMap_eq, mul_one, add_sq_char2 two_eq_zero_L,
          mul_pow, xL_sq]
        simp
      have hsq_ne : (a ^ 2 + b ^ 2 * ⟨tL, tL_mem_K⟩ : ↥K_sub) ≠ 0 := by
        intro h0
        have h0L : ((a ^ 2 + b ^ 2 * ⟨tL, tL_mem_K⟩ : ↥K_sub) : L) = 0 := congrArg Subtype.val h0
        rw [← hsqK] at h0L
        exact hz0 ((pow_eq_zero_iff two_ne_zero).mp h0L)
      let w : ↥K_sub := (a ^ 2 + b ^ 2 * ⟨tL, tL_mem_K⟩)⁻¹
      have hinv : (a • (1 : L) + b • xL)⁻¹ = w • (a • (1 : L) + b • xL) := by
        have hmul : (a • (1 : L) + b • xL) * (w • (a • (1 : L) + b • xL)) = 1 := by
          calc (a • (1 : L) + b • xL) * (w • (a • (1 : L) + b • xL))
              = (w : L) * (a • (1 : L) + b • xL) ^ 2 := by
                  rw [Algebra.smul_def w, K_algebraMap_eq]; ring
            _ = (w : L) * ((a ^ 2 + b ^ 2 * ⟨tL, tL_mem_K⟩ : ↥K_sub) : L) := by rw [hsqK]
            _ = ((w * (a ^ 2 + b ^ 2 * ⟨tL, tL_mem_K⟩) : ↥K_sub) : L) := by simp
            _ = 1 := by simp [w, inv_mul_cancel₀ hsq_ne]
        exact inv_eq_of_mul_eq_one_right hmul
      rw [SetLike.mem_coe, hinv]
      exact (Submodule.span (↥K_sub) ({1, xL} : Set L)).smul_mem w
        (Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩)

private lemma mem_M_iff (z : L) : z ∈ M ↔ ∃ a b : ↥K_sub, z = a • (1 : L) + b • xL := by
  have hle1 : M ≤ M_carrier := by
    rw [M, IntermediateField.adjoin_le_iff]
    intro y hy
    rcases hy with rfl
    exact Submodule.subset_span (by simp)
  have hle2 : M_carrier ≤ M := by
    intro y hy
    change y ∈ Submodule.span (↥K_sub) ({1, xL} : Set L) at hy
    rw [Submodule.mem_span_pair] at hy
    rcases hy with ⟨a, b, rfl⟩
    rw [Algebra.smul_def, Algebra.smul_def]
    exact M.add_mem (M.mul_mem (M.algebraMap_mem a) M.one_mem)
      (M.mul_mem (M.algebraMap_mem b) (IntermediateField.subset_adjoin (↥K_sub) {xL} rfl))
  have heq : M = M_carrier := le_antisymm hle1 hle2
  constructor
  · intro hz
    have hz' : z ∈ M_carrier := heq ▸ hz
    change z ∈ Submodule.span (↥K_sub) ({1, xL} : Set L) at hz'
    rcases Submodule.mem_span_pair.mp hz' with ⟨a, b, rfl⟩
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    have hz' : a • (1 : L) + b • xL ∈ M_carrier :=
      Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩
    exact heq ▸ hz'

private lemma finrank_M : Module.finrank (↥K_sub) M = 2 := by
  let f : Fin 2 → M := ![⟨1, M.one_mem⟩, ⟨xL, IntermediateField.subset_adjoin (↥K_sub) {xL} rfl⟩]
  have hli : LinearIndependent (↥K_sub) f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcL : (∑ i : Fin 2, c i • (f i : L)) = 0 := by
      have := congrArg (fun u : M => (u : L)) hc
      simpa [Fin.sum_univ_two, f] using this
    let d : Fin 8 → ↥K_sub := ![c 0, c 1, 0, 0, 0, 0, 0, 0]
    have hd : (∑ i : Fin 8, d i • basisVecs i) = 0 := by
      rw [Fin.sum_univ_eight]
      simpa [d, basisVecs, Fin.sum_univ_two, f] using hcL
    have hd0 := (Fintype.linearIndependent_iff.mp linearIndependent_basisVecs) d hd
    intro i
    fin_cases i
    · exact hd0 0
    · exact hd0 1
  have hsp : ⊤ ≤ Submodule.span (↥K_sub) (Set.range f) := by
    intro z _
    obtain ⟨a, b, hz⟩ := (mem_M_iff z.1).mp z.2
    have hzeq : z = a • f 0 + b • f 1 := by
      apply Subtype.ext
      simpa [f] using hz
    rw [hzeq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩))
  let bM : Module.Basis (Fin 2) (↥K_sub) M := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis bM, Fintype.card_fin]

private lemma sq_mem_K_imp_mem_M {γ : L} (hγ : γ ^ 2 ∈ K_sub) : γ ∈ M := by
  let c : Fin 8 → ↥K_sub := b8.repr γ
  have hγ_eq : γ = ∑ i : Fin 8, c i • basisVecs i := by
    have := (b8.sum_repr γ).symm
    simpa [c, b8, Module.Basis.mk_apply] using this
  let a : L := (c 0 : L) + (c 1 : L) * xL
  let b : L := (c 2 : L) + (c 4 : L) * xL
  let cb : L := (c 3 : L) + (c 5 : L) * xL
  let d : L := (c 6 : L) + (c 7 : L) * xL
  have hγ_grp : γ = a + b * αL + cb * βL + d * (αL * βL) := by
    rw [hγ_eq, Fin.sum_univ_eight]
    simp only [basisVecs, Algebra.smul_def, K_algebraMap_eq]
    dsimp [a, b, cb, d]
    ring
  have hγ_sq : γ ^ 2 = (a ^ 2 + cb ^ 2 * vL + d ^ 2 * sL) +
      (b ^ 2 * (sL / tL) + cb ^ 2 + d ^ 2 * (sL / tL) * vL) * xL := by
    rw [hγ_grp]
    have h4 : (a + b * αL + cb * βL + d * (αL * βL)) ^ 2 =
        a ^ 2 + b ^ 2 * αL ^ 2 + cb ^ 2 * βL ^ 2 + d ^ 2 * (αL ^ 2 * βL ^ 2) := by
      rw [add_sq_char2 two_eq_zero_L, add_sq_char2 two_eq_zero_L, add_sq_char2 two_eq_zero_L]
      ring
    rw [h4, αL_sq, βL_sq]
    have hxt : xL * xL = tL := by rw [← sq, xL_sq]
    calc a ^ 2 + b ^ 2 * ((sL / tL) * xL) + cb ^ 2 * (vL + xL) +
          d ^ 2 * (((sL / tL) * xL) * (vL + xL))
        = (a ^ 2 + cb ^ 2 * vL + d ^ 2 * ((sL / tL) * (xL * xL))) +
            (b ^ 2 * (sL / tL) + cb ^ 2 + d ^ 2 * (sL / tL) * vL) * xL := by ring
      _ = (a ^ 2 + cb ^ 2 * vL + d ^ 2 * sL) +
            (b ^ 2 * (sL / tL) + cb ^ 2 + d ^ 2 * (sL / tL) * vL) * xL := by
          rw [hxt, div_mul_cancel₀ sL tL_ne_zero]
  have haK : a ^ 2 ∈ K_sub := by
    dsimp [a]
    rw [add_sq_char2 two_eq_zero_L, mul_pow, xL_sq]
    exact K_sub.add_mem (K_sub.pow_mem (c 0).2 2) (K_sub.mul_mem (K_sub.pow_mem (c 1).2 2) tL_mem_K)
  have hbK : b ^ 2 ∈ K_sub := by
    dsimp [b]
    rw [add_sq_char2 two_eq_zero_L, mul_pow, xL_sq]
    exact K_sub.add_mem (K_sub.pow_mem (c 2).2 2) (K_sub.mul_mem (K_sub.pow_mem (c 4).2 2) tL_mem_K)
  have hcbK : cb ^ 2 ∈ K_sub := by
    dsimp [cb]
    rw [add_sq_char2 two_eq_zero_L, mul_pow, xL_sq]
    exact K_sub.add_mem (K_sub.pow_mem (c 3).2 2) (K_sub.mul_mem (K_sub.pow_mem (c 5).2 2) tL_mem_K)
  have hdK : d ^ 2 ∈ K_sub := by
    dsimp [d]
    rw [add_sq_char2 two_eq_zero_L, mul_pow, xL_sq]
    exact K_sub.add_mem (K_sub.pow_mem (c 6).2 2) (K_sub.mul_mem (K_sub.pow_mem (c 7).2 2) tL_mem_K)
  let k₀ : L := a ^ 2 + cb ^ 2 * vL + d ^ 2 * sL - γ ^ 2
  let k₁ : L := b ^ 2 * (sL / tL) + cb ^ 2 + d ^ 2 * (sL / tL) * vL
  have hk₀ : k₀ ∈ K_sub :=
    K_sub.sub_mem (K_sub.add_mem (K_sub.add_mem haK (K_sub.mul_mem hcbK vL_mem_K))
      (K_sub.mul_mem hdK sL_mem_K)) hγ
  have hk₁ : k₁ ∈ K_sub :=
    K_sub.add_mem (K_sub.add_mem (K_sub.mul_mem hbK uL_mem_K) hcbK)
      (K_sub.mul_mem (K_sub.mul_mem hdK uL_mem_K) vL_mem_K)
  have hzero1 : (⟨k₀, hk₀⟩ : ↥K_sub) • basisVecs 0 + (⟨k₁, hk₁⟩ : ↥K_sub) • basisVecs 1 = 0 := by
    change k₀ * 1 + k₁ * xL = 0
    dsimp [k₀, k₁]
    linear_combination -hγ_sq
  let e : Fin 8 → ↥K_sub := ![⟨k₀, hk₀⟩, ⟨k₁, hk₁⟩, 0, 0, 0, 0, 0, 0]
  have he : (∑ i : Fin 8, e i • basisVecs i) = 0 := by
    rw [Fin.sum_univ_eight]
    simpa [e] using hzero1
  have hk1_zero : k₁ = 0 := by
    have := (Fintype.linearIndependent_iff.mp linearIndependent_basisVecs) e he 1
    exact congrArg Subtype.val this
  have hrep : ∀ i : Fin 8, ∃ P Q : P3, Q ≠ 0 ∧ (c i : L) = ι (substTSV P) / ι (substTSV Q) :=
    fun i => mem_K_sub_repr (c i).2
  choose P Q hQ hc_eq using hrep
  let Qcom : P3 := Q 2 * Q 4 * Q 3 * Q 5 * Q 6 * Q 7
  have hQcom_ne : Qcom ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hQ 2) (hQ 4)) (hQ 3)) (hQ 5)) (hQ 6)) (hQ 7)
  let B₀ := P 2 * (Q 4 * Q 3 * Q 5 * Q 6 * Q 7)
  let B₁ := P 4 * (Q 2 * Q 3 * Q 5 * Q 6 * Q 7)
  let C₀ := P 3 * (Q 2 * Q 4 * Q 5 * Q 6 * Q 7)
  let C₁ := P 5 * (Q 2 * Q 4 * Q 3 * Q 6 * Q 7)
  let D₀ := P 6 * (Q 2 * Q 4 * Q 3 * Q 5 * Q 7)
  let D₁ := P 7 * (Q 2 * Q 4 * Q 3 * Q 5 * Q 6)
  have hQsub_ne : ∀ i : Fin 8, ι (substTSV (Q i)) ≠ 0 := fun i => by
    simpa only [map_zero] using ι_injective.ne (fun h => hQ i (substTSV_injective h))
  have hclear_step : ∀ (R N : P3) (i : Fin 8), Qcom = R * Q i → N = P i * R →
      ι (substTSV Qcom) * (c i : L) = ι (substTSV N) := by
    intro R N i hQR hNR
    rw [hc_eq i, hQR, hNR, map_mul, map_mul, map_mul, map_mul,
      mul_assoc, mul_div_cancel₀ _ (hQsub_ne i), mul_comm]
  have hQcL : ι (substTSV Qcom) * (c 2 : L) = ι (substTSV B₀) :=
    hclear_step _ _ 2 (by dsimp [Qcom]; ac_rfl) rfl
  have hQcL4 : ι (substTSV Qcom) * (c 4 : L) = ι (substTSV B₁) :=
    hclear_step _ _ 4 (by dsimp [Qcom]; ac_rfl) rfl
  have hQcL3 : ι (substTSV Qcom) * (c 3 : L) = ι (substTSV C₀) :=
    hclear_step _ _ 3 (by dsimp [Qcom]; ac_rfl) rfl
  have hQcL5 : ι (substTSV Qcom) * (c 5 : L) = ι (substTSV C₁) :=
    hclear_step _ _ 5 (by dsimp [Qcom]; ac_rfl) rfl
  have hQcL6 : ι (substTSV Qcom) * (c 6 : L) = ι (substTSV D₀) :=
    hclear_step _ _ 6 (by dsimp [Qcom]; ac_rfl) rfl
  have hQcL7 : ι (substTSV Qcom) * (c 7 : L) = ι (substTSV D₁) :=
    hclear_step _ _ 7 rfl rfl
  have hclr : ι (substTSV Qcom) ^ 2 * tL * k₁ = 0 := by rw [hk1_zero, mul_zero]
  have hb_mul : (ι (substTSV Qcom) * b) ^ 2 = ι (substTSV (B₀ ^ 2 + T_P3 * B₁ ^ 2)) := by
    have hb' : ι (substTSV Qcom) * b = ι (substTSV B₀) + ι (substTSV B₁) * xL := by
      dsimp [b]; rw [mul_add, hQcL, ← mul_assoc, hQcL4]
    rw [hb', add_sq_char2 two_eq_zero_L, mul_pow, xL_sq]
    simp only [map_add, map_mul, map_pow, substTSV_T, tL]
    ring
  have hcb_mul : (ι (substTSV Qcom) * cb) ^ 2 = ι (substTSV (C₀ ^ 2 + T_P3 * C₁ ^ 2)) := by
    have hcb' : ι (substTSV Qcom) * cb = ι (substTSV C₀) + ι (substTSV C₁) * xL := by
      dsimp [cb]; rw [mul_add, hQcL3, ← mul_assoc, hQcL5]
    rw [hcb', add_sq_char2 two_eq_zero_L, mul_pow, xL_sq]
    simp only [map_add, map_mul, map_pow, substTSV_T, tL]
    ring
  have hd_mul : (ι (substTSV Qcom) * d) ^ 2 = ι (substTSV (D₀ ^ 2 + T_P3 * D₁ ^ 2)) := by
    have hd' : ι (substTSV Qcom) * d = ι (substTSV D₀) + ι (substTSV D₁) * xL := by
      dsimp [d]; rw [mul_add, hQcL6, ← mul_assoc, hQcL7]
    rw [hd', add_sq_char2 two_eq_zero_L, mul_pow, xL_sq]
    simp only [map_add, map_mul, map_pow, substTSV_T, tL]
    ring
  have hcombL : ι (substTSV ((B₀ ^ 2 + T_P3 * B₁ ^ 2) * S_P3 + (C₀ ^ 2 + T_P3 * C₁ ^ 2) * T_P3 +
      (D₀ ^ 2 + T_P3 * D₁ ^ 2) * S_P3 * V_P3)) = 0 := by
    have hadd2 : ∀ u v : P3, ι (substTSV (u + v)) = ι (substTSV u) + ι (substTSV v) :=
      fun u v => by simp only [map_add]
    have hB' : ι (substTSV ((B₀ ^ 2 + T_P3 * B₁ ^ 2) * S_P3)) = (ι (substTSV Qcom) * b) ^ 2 * sL := by
      rw [map_mul, map_mul, ← hb_mul, substTSV_S]; rfl
    have hC' : ι (substTSV ((C₀ ^ 2 + T_P3 * C₁ ^ 2) * T_P3)) = (ι (substTSV Qcom) * cb) ^ 2 * tL := by
      rw [map_mul, map_mul, ← hcb_mul, substTSV_T]; rfl
    have hD' : ι (substTSV ((D₀ ^ 2 + T_P3 * D₁ ^ 2) * S_P3 * V_P3)) = (ι (substTSV Qcom) * d) ^ 2 * sL * vL := by
      rw [map_mul, map_mul, map_mul, map_mul, ← hd_mul, substTSV_S, substTSV_V]; rfl
    rw [hadd2, hadd2, hB', hC', hD', ← hclr]
    dsimp [k₁]
    set q := ι (substTSV Qcom)
    have hst : (sL / tL) * tL = sL := div_mul_cancel₀ sL tL_ne_zero
    calc (q * b) ^ 2 * sL + (q * cb) ^ 2 * tL + (q * d) ^ 2 * sL * vL
        = q ^ 2 * (b ^ 2 * ((sL / tL) * tL) + cb ^ 2 * tL + d ^ 2 * ((sL / tL) * tL) * vL) := by
          rw [hst]; ring
      _ = q ^ 2 * tL * (b ^ 2 * (sL / tL) + cb ^ 2 + d ^ 2 * (sL / tL) * vL) := by ring
  have hcombP3 : (B₀ ^ 2 + T_P3 * B₁ ^ 2) * S_P3 + (C₀ ^ 2 + T_P3 * C₁ ^ 2) * T_P3 +
      (D₀ ^ 2 + T_P3 * D₁ ^ 2) * S_P3 * V_P3 = 0 :=
    substTSV_injective (ι_injective (by simpa using hcombL))
  obtain ⟨hB0, hB1, hC0, hC1, hD0, hD1⟩ := sq_six_terms_zero B₀ B₁ C₀ C₁ D₀ D₁ hcombP3
  have hc2 : (c 2 : L) = 0 := by
    have hP2 : P 2 = 0 := (mul_eq_zero.mp hB0).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hQ 4) (hQ 3)) (hQ 5)) (hQ 6)) (hQ 7))
    rw [hc_eq 2, hP2, map_zero, map_zero, zero_div]
  have hc4 : (c 4 : L) = 0 := by
    have hP4 : P 4 = 0 := (mul_eq_zero.mp hB1).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hQ 2) (hQ 3)) (hQ 5)) (hQ 6)) (hQ 7))
    rw [hc_eq 4, hP4, map_zero, map_zero, zero_div]
  have hc3 : (c 3 : L) = 0 := by
    have hP3 : P 3 = 0 := (mul_eq_zero.mp hC0).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hQ 2) (hQ 4)) (hQ 5)) (hQ 6)) (hQ 7))
    rw [hc_eq 3, hP3, map_zero, map_zero, zero_div]
  have hc5 : (c 5 : L) = 0 := by
    have hP5 : P 5 = 0 := (mul_eq_zero.mp hC1).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hQ 2) (hQ 4)) (hQ 3)) (hQ 6)) (hQ 7))
    rw [hc_eq 5, hP5, map_zero, map_zero, zero_div]
  have hc6 : (c 6 : L) = 0 := by
    have hP6 : P 6 = 0 := (mul_eq_zero.mp hD0).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hQ 2) (hQ 4)) (hQ 3)) (hQ 5)) (hQ 7))
    rw [hc_eq 6, hP6, map_zero, map_zero, zero_div]
  have hc7 : (c 7 : L) = 0 := by
    have hP7 : P 7 = 0 := (mul_eq_zero.mp hD1).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hQ 2) (hQ 4)) (hQ 3)) (hQ 5)) (hQ 6))
    rw [hc_eq 7, hP7, map_zero, map_zero, zero_div]
  have hb0 : b = 0 := by dsimp [b]; rw [hc2, hc4, zero_mul, add_zero]
  have hcb0 : cb = 0 := by dsimp [cb]; rw [hc3, hc5, zero_mul, add_zero]
  have hd0 : d = 0 := by dsimp [d]; rw [hc6, hc7, zero_mul, add_zero]
  rw [hγ_grp, hb0, hcb0, hd0, zero_mul, zero_mul, zero_mul, add_zero, add_zero, add_zero]
  exact (mem_M_iff a).mpr ⟨c 0, c 1, by simp [a, Algebra.smul_def, K_algebraMap_eq]⟩

private lemma M_le_adjoin_of_not_mem {γ : L} (hγ : γ ∉ M) :
    M ≤ IntermediateField.adjoin (↥K_sub) {γ} := by
  let w : L := γ ^ 2
  have hw_sqK : w ^ 2 ∈ K_sub := by
    have : w ^ 2 = γ ^ 4 := by dsimp [w]; ring
    rw [this]
    exact mem_K_pow4 γ
  have hwM : w ∈ M := sq_mem_K_imp_mem_M hw_sqK
  have hw_not_K : w ∉ K_sub := fun hwK => hγ (sq_mem_K_imp_mem_M hwK)
  let W := IntermediateField.adjoin (↥K_sub) {w}
  have hWM : W ≤ M := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rcases hy with rfl
    exact hwM
  let vW : Fin 2 → W := ![⟨1, W.one_mem⟩, ⟨w, IntermediateField.subset_adjoin (↥K_sub) {w} rfl⟩]
  have h1w_li : LinearIndependent (↥K_sub) vW := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcL : (c 0 : L) * 1 + (c 1 : L) * w = 0 := by
      have := congrArg (fun u : W => (u : L)) hc
      simpa [Fin.sum_univ_two, Algebra.smul_def, K_algebraMap_eq, vW] using this
    by_cases hc1 : c 1 = 0
    · have hc0 : (c 0 : L) = 0 := by simpa [hc1] using hcL
      intro i; fin_cases i
      · exact Subtype.ext hc0
      · exact hc1
    · exfalso
      have hwK : w ∈ K_sub := by
        have hweq : w = ((-(c 0 / c 1) : ↥K_sub) : L) := by
          have hc1L : (c 1 : L) ≠ 0 := fun h => hc1 (Subtype.ext h)
          change w = -((c 0 : L) / (c 1 : L))
          field_simp [hc1L]
          linear_combination hcL
        rw [hweq]
        exact (-(c 0 / c 1)).2
      exact hw_not_K hwK
  have : FiniteDimensional (↥K_sub) W :=
    Module.Finite.equiv (intermediateFieldEquivSubmodule W).symm
  have hW_fin : 2 ≤ Module.finrank (↥K_sub) W := by
    have := h1w_li.fintype_card_le_finrank
    simpa using this
  have hW_le_fin : Module.finrank (↥K_sub) W ≤ Module.finrank (↥K_sub) M := by
    rw [intermediateField_finrank_eq W, intermediateField_finrank_eq M]
    exact Submodule.finrank_mono (intermediateField_toSubmodule_mono hWM)
  have hW_eq_M : W.toSubalgebra.toSubmodule = M.toSubalgebra.toSubmodule := by
    refine Submodule.eq_of_le_of_finrank_eq (intermediateField_toSubmodule_mono hWM) ?_
    have hM2 : Module.finrank (↥K_sub) M = 2 := finrank_M
    rw [← intermediateField_finrank_eq W, ← intermediateField_finrank_eq M]
    omega
  have hxW : xL ∈ W := by
    have hxM : xL ∈ M.toSubalgebra.toSubmodule := IntermediateField.subset_adjoin (↥K_sub) {xL} rfl
    rwa [← hW_eq_M] at hxM
  have hW_le_γ : W ≤ IntermediateField.adjoin (↥K_sub) {γ} := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rcases hy with rfl
    exact (IntermediateField.adjoin (↥K_sub) {γ}).pow_mem
      (IntermediateField.subset_adjoin (↥K_sub) {γ} rfl) 2
  rw [M, IntermediateField.adjoin_le_iff]
  intro y hy
  rcases hy with rfl
  exact hW_le_γ hxW

private lemma finrank_adjoin_bounds {γ : L} (hγ : γ ∉ M) :
    3 ≤ Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {γ}) ∧
      Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {γ}) ≤ 4 := by
  classical
  have hM_le : M ≤ IntermediateField.adjoin (↥K_sub) {γ} := M_le_adjoin_of_not_mem hγ
  have hM_lt : M.toSubalgebra.toSubmodule <
      (IntermediateField.adjoin (↥K_sub) {γ}).toSubalgebra.toSubmodule := by
    refine lt_of_le_of_ne (intermediateField_toSubmodule_mono hM_le) ?_
    intro h
    have hmem : γ ∈ M.toSubalgebra.toSubmodule := by
      rw [h]
      exact IntermediateField.subset_adjoin (↥K_sub) {γ} rfl
    exact hγ hmem
  have hlt_fin : Module.finrank (↥K_sub) M.toSubalgebra.toSubmodule <
      Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {γ}).toSubalgebra.toSubmodule :=
    Submodule.finrank_lt_finrank_of_lt hM_lt
  have h3 : 3 ≤ Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {γ}) := by
    rw [← intermediateField_finrank_eq M, ← intermediateField_finrank_eq _, finrank_M] at hlt_fin
    omega
  let v4 : Fin 4 → L := ![1, γ, γ ^ 2, γ ^ 3]
  let S4 := Submodule.span (↥K_sub) (Set.range v4)
  have hγ4 : γ ^ 4 ∈ K_sub := mem_K_pow4 γ
  have h_pow_mem : ∀ n : ℕ, γ ^ n ∈ S4 := by
    intro n
    have h4 : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
    have hmod : n % 4 < 4 := Nat.mod_lt n (by omega)
    have hγ4q : γ ^ (4 * (n / 4)) ∈ K_sub := by
      rw [pow_mul]
      exact K_sub.pow_mem hγ4 (n / 4)
    have hr : γ ^ (n % 4) ∈ S4 := by
      interval_cases hr0 : n % 4
      · exact Submodule.subset_span ⟨0, pow_zero γ⟩
      · exact Submodule.subset_span ⟨1, (pow_one γ).symm⟩
      · exact Submodule.subset_span ⟨2, rfl⟩
      · exact Submodule.subset_span ⟨3, rfl⟩
    have hsplit : γ ^ n = (⟨γ ^ (4 * (n / 4)), hγ4q⟩ : ↥K_sub) • γ ^ (n % 4) := by
      change γ ^ n = γ ^ (4 * (n / 4)) * γ ^ (n % 4)
      rw [← pow_add, ← h4]
    rw [hsplit]
    exact S4.smul_mem _ hr
  have hgen : ∀ z ∈ Set.range v4, ∃ k : ℕ, z = γ ^ k := by
    rintro z ⟨k, rfl⟩
    fin_cases k
    · exact ⟨0, (pow_zero γ).symm⟩
    · exact ⟨1, (pow_one γ).symm⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have hmulS4 : ∀ a b : L, a ∈ S4 → b ∈ S4 → a * b ∈ S4 := by
    intro a b ha hb
    induction ha using Submodule.span_induction with
    | mem x hx =>
      induction hb using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, rfl⟩ := hgen x hx
        obtain ⟨j, rfl⟩ := hgen y hy
        rw [← pow_add]
        exact h_pow_mem (i + j)
      | zero => rw [mul_zero]; exact S4.zero_mem
      | add y₁ y₂ _ _ hy₁ hy₂ => rw [mul_add]; exact S4.add_mem hy₁ hy₂
      | smul c y _ hy =>
        have heq : x * (c • y) = c • (x * y) := by
          rw [Algebra.smul_def, Algebra.smul_def]; ring
        rw [heq]
        exact S4.smul_mem c hy
    | zero => rw [zero_mul]; exact S4.zero_mem
    | add x₁ x₂ _ _ hx₁ hx₂ => rw [add_mul]; exact S4.add_mem hx₁ hx₂
    | smul c x _ hx =>
      have heq : (c • x) * b = c • (x * b) := by
        rw [Algebra.smul_def, Algebra.smul_def]; ring
      rw [heq]
      exact S4.smul_mem c hx
  let A4 : IntermediateField (↥K_sub) L :=
    { toSubsemiring :=
        { carrier := (S4 : Set L)
          mul_mem' := fun ha hb => hmulS4 _ _ ha hb
          one_mem' := Submodule.subset_span ⟨0, rfl⟩
          add_mem' := fun ha hb => S4.add_mem ha hb
          zero_mem' := S4.zero_mem }
      algebraMap_mem' := fun c => by
        rw [SetLike.mem_coe, Algebra.algebraMap_eq_smul_one]
        exact S4.smul_mem c (Submodule.subset_span ⟨0, rfl⟩)
      inv_mem' := by
        intro z hz
        by_cases hz0 : z = 0
        · subst hz0; simp
        · have hz4 : z ^ 4 ∈ K_sub := mem_K_pow4 z
          have hz4_ne : (z ^ 4 : L) ≠ 0 := pow_ne_zero 4 hz0
          have hz3 : z ^ 3 ∈ S4 := by
            rw [show z ^ 3 = z * (z * z) by ring]
            exact hmulS4 _ _ hz (hmulS4 _ _ hz hz)
          have hinv : z⁻¹ = (⟨(z ^ 4)⁻¹, K_sub.inv_mem hz4⟩ : ↥K_sub) • z ^ 3 := by
            change z⁻¹ = (z ^ 4)⁻¹ * z ^ 3
            field_simp [hz0]
          rw [SetLike.mem_coe, hinv]
          exact S4.smul_mem _ hz3 }
  have hleA4 : IntermediateField.adjoin (↥K_sub) {γ} ≤ A4 := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rcases hy with rfl
    exact Submodule.subset_span ⟨1, rfl⟩
  have h4 : Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {γ}) ≤ 4 := by
    have hA4_eq : A4.toSubalgebra.toSubmodule = S4 := by ext; rfl
    have h1 : Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {γ}) ≤
        Module.finrank (↥K_sub) S4 := by
      rw [intermediateField_finrank_eq _, ← hA4_eq]
      exact Submodule.finrank_mono (intermediateField_toSubmodule_mono hleA4)
    have hS4_le : Module.finrank (↥K_sub) S4 ≤ 4 :=
      (finrank_range_le_card (R := ↥K_sub) v4).trans_eq (Fintype.card_fin 4)
    exact le_trans h1 hS4_le
  exact ⟨h3, h4⟩

private lemma finrank_top_eq_8 :
    Module.finrank (↥K_sub) (⊤ : IntermediateField (↥K_sub) L) = 8 := by
  have hfinL : Module.finrank (↥K_sub) L = 8 := by
    rw [Module.finrank_eq_card_basis b8, Fintype.card_fin]
  rw [← hfinL]
  exact (IntermediateField.topEquiv :
    (⊤ : IntermediateField (↥K_sub) L) ≃ₐ[↥K_sub] L).toLinearEquiv.finrank_eq

private lemma isPurelyInseparable_K_L : IsPurelyInseparable (↥K_sub) L := by
  have : CharP (↥K_sub) 2 := charP_K
  have : ExpChar (↥K_sub) 2 := ExpChar.prime Nat.prime_two
  rw [isPurelyInseparable_iff_pow_mem (↥K_sub) 2]
  intro z
  refine ⟨2, ⟨z ^ 4, mem_K_pow4 z⟩, ?_⟩
  change (z ^ 4 : L) = z ^ (2 ^ 2)
  norm_num

end OMA.P_mo_258887

open OMA.P_mo_258887

theorem OMA.solution : type_of% @OMA.S_mo_258887.main := by
  classical
  have hfinL : Module.finrank (↥K_sub) L = 8 := by
    rw [Module.finrank_eq_card_basis b8, Fintype.card_fin]
  refine ⟨↥K_sub, L, inferInstance, inferInstance, inferInstance, inferInstance,
    isPurelyInseparable_K_L, ?_⟩
  intro s hs
  rw [hfinL]
  let s' := s.filter (fun γ => γ ∉ M)
  have hs'_sub : s' ⊆ s := Finset.filter_subset _ _
  have hcard_ge2 : 2 ≤ s'.card := by
    by_contra hlt
    have hle1 : s'.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hc0 | hc1
    · have hempty : s' = ∅ := Finset.card_eq_zero.mp hc0
      have hsubM : IntermediateField.adjoin (↥K_sub) (s : Set L) ≤ M := by
        rw [IntermediateField.adjoin_le_iff]
        intro a ha
        by_contra haM
        have : a ∈ s' := Finset.mem_filter.mpr ⟨ha, haM⟩
        rw [hempty] at this
        exact absurd this (Finset.notMem_empty a)
      rw [hs] at hsubM
      have hfin_le : Module.finrank (↥K_sub) (⊤ : IntermediateField (↥K_sub) L) ≤
          Module.finrank (↥K_sub) M := by
        rw [intermediateField_finrank_eq _, intermediateField_finrank_eq M]
        exact Submodule.finrank_mono (intermediateField_toSubmodule_mono hsubM)
      rw [finrank_top_eq_8, finrank_M] at hfin_le
      omega
    · obtain ⟨γ, hγ_eq⟩ := Finset.card_eq_one.mp hc1
      have hγ_mem : γ ∈ s' := by rw [hγ_eq]; exact Finset.mem_singleton_self γ
      have hγ_notM : γ ∉ M := (Finset.mem_filter.mp hγ_mem).2
      have hsubγ : IntermediateField.adjoin (↥K_sub) (s : Set L) ≤
          IntermediateField.adjoin (↥K_sub) {γ} := by
        rw [IntermediateField.adjoin_le_iff]
        intro a ha
        by_cases haM : a ∈ M
        · exact M_le_adjoin_of_not_mem hγ_notM haM
        · have ha' : a ∈ s' := Finset.mem_filter.mpr ⟨ha, haM⟩
          rw [hγ_eq, Finset.mem_singleton] at ha'
          subst ha'
          exact IntermediateField.subset_adjoin (↥K_sub) {a} rfl
      rw [hs] at hsubγ
      have hfin_le : Module.finrank (↥K_sub) (⊤ : IntermediateField (↥K_sub) L) ≤
          Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {γ}) := by
        rw [intermediateField_finrank_eq _, intermediateField_finrank_eq _]
        exact Submodule.finrank_mono (intermediateField_toSubmodule_mono hsubγ)
      have hle4 := (finrank_adjoin_bounds hγ_notM).2
      rw [finrank_top_eq_8] at hfin_le
      omega
  have hge3 : ∀ γ ∈ s', 3 ≤ Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {γ}) :=
    fun γ hγ => (finrank_adjoin_bounds (Finset.mem_filter.mp hγ).2).1
  have hge1 : ∀ a ∈ s, 1 ≤ Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {a}) :=
    fun a _ => Module.finrank_pos
  have hprod_split : ∏ a ∈ s, Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {a}) =
      (∏ a ∈ s', Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {a})) *
        ∏ a ∈ s \ s', Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {a}) := by
    rw [← Finset.prod_sdiff hs'_sub (f := fun a =>
      Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {a})), mul_comm]
  have hp1 : 9 ≤ ∏ a ∈ s', Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {a}) := by
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ s'.card := Nat.pow_le_pow_right (by omega) hcard_ge2
      _ = ∏ _a ∈ s', 3 := (Finset.prod_const 3).symm
      _ ≤ ∏ a ∈ s', Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {a}) :=
          Finset.prod_le_prod' fun a ha => hge3 a ha
  have hp2 : 1 ≤ ∏ a ∈ s \ s', Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {a}) :=
    Finset.one_le_prod' fun a ha => hge1 a (Finset.sdiff_subset ha)
  rw [hprod_split]
  calc 8 < 9 * 1 := by decide
    _ ≤ (∏ a ∈ s', Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {a})) *
          ∏ a ∈ s \ s', Module.finrank (↥K_sub) (IntermediateField.adjoin (↥K_sub) {a}) :=
        Nat.mul_le_mul hp1 hp2


