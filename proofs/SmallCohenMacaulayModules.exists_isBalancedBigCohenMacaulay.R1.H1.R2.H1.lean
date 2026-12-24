import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R2

/-!
# Balanced big Cohen–Macaulay modules in positive characteristic

A coefficient field and a system of parameters give a finite extension of a power
series ring. Clearing denominators over that ring bounds the colon defects for
all powers of the parameters by a single nonzero element. Localizing the sequence
ring at nonzero constants makes these bounds invertible, and the action given by
iterated Frobenius keeps the maximal ideal proper.

For the existence of coefficient fields, see the Cohen structure theorem in
The Stacks Project, Tag 032A. For the big Cohen–Macaulay existence theorem, see
M. Hochster, Topics in the homological theory of modules over commutative rings,
CBMS Regional Conference Series in Mathematics 24, 1975.

The construction below is the one of the accepted proof of the sibling leaf
`SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R1.H1.R1.H1`, which never uses
the lower bound on the Krull dimension; it therefore also gives the present hypothesis,
whose only difference is the stronger bound `2 < ringKrullDim B`.
-/

/- Lifting a coefficient field in positive characteristic. -/

namespace OMA.PositiveCharBCM

open Polynomial

set_option maxHeartbeats 1000000 in
private theorem exists_lift_field_of_frobenius {K T U : Type*} [Field K] [CommRing T] [CommRing U]
    {p : ℕ} (hp : p.Prime) [ExpChar K p] [ExpChar T p]
    (g : T →+* U) (hg : Function.Surjective g) (hker : ∀ x, g x = 0 → x ^ p = 0)
    (u : K →+* U) : ∃ v : K →+* T, g.comp v = u := by
  classical
  let fr := frobenius K p
  let φ : {f : T →+* T // RingHom.ker g ≤ RingHom.ker f} :=
    ⟨frobenius T p, fun x hx => RingHom.mem_ker.mpr (hker x (RingHom.mem_ker.mp hx))⟩
  let δ := g.liftOfSurjective hg φ
  have hδ (x : T) : δ (g x) = x ^ p := by
    change (δ.comp g) x = (frobenius T p) x
    rw [g.liftOfSurjective_comp hg φ]
  let pr := RingHom.fst K T
  let pt := RingHom.snd K T
  let ρ₀ := fr.prod (δ.comp u)
  let S₀ := ρ₀.range
  let good : Set (Subring (K × T)) := {S | S₀ ≤ S ∧
    (∀ {a b : K × T}, a ∈ S → b ∈ S → a.1 = b.1 → a = b) ∧
    (∀ a : K × T, a ∈ S → g a.2 = u a.1)}
  have hS₀ : S₀ ∈ good := by
    refine ⟨le_rfl, ?_, ?_⟩
    · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hab
      exact congrArg ρ₀ (frobenius_inj K p hab)
    · rintro _ ⟨a, rfl⟩
      obtain ⟨x, hx⟩ := hg (u a)
      change g (δ (u a)) = u (a ^ p)
      rw [← hx, hδ, map_pow, hx, map_pow]
  obtain ⟨S, hmax⟩ := zorn_le₀ good (fun c hc hchain => by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨S₀, hS₀, by simp⟩
    · refine ⟨sSup c, ⟨(hc hne.choose_spec).1.trans (le_sSup hne.choose_spec), ?_, ?_⟩,
        fun _ => le_sSup⟩
      · intro a b ha hb hab
        rw [Subring.mem_sSup_of_directedOn hne hchain.directedOn] at ha hb
        obtain ⟨A, hA, ha⟩ := ha
        obtain ⟨B, hB, hb⟩ := hb
        obtain ⟨C, hC, hAC, hBC⟩ := hchain.directedOn A hA B hB
        exact (hc hC).2.1 (hAC ha) (hBC hb) hab
      · intro a ha
        obtain ⟨A, hA, ha⟩ := (Subring.mem_sSup_of_directedOn hne hchain.directedOn).1 ha
        exact (hc hA).2.2 a ha)
  have hpowers (a : K) : a ^ p ∈ S.map pr :=
    Subring.mem_map.mpr ⟨ρ₀ a, hmax.prop.1 ⟨a, rfl⟩, rfl⟩
  let E : Subfield K :=
    { S.map pr with
      inv_mem' := fun {x} hx => by
        by_cases h : x = 0
        · change x⁻¹ ∈ S.map pr
          rw [h, inv_zero]
          exact (S.map pr).zero_mem
        · have e : x ^ (p - 1) * x⁻¹ ^ p = x⁻¹ := by
            calc
              _ = (x ^ (p - 1) * x⁻¹ ^ (p - 1)) * x⁻¹ := by
                rw [show x⁻¹ ^ p = x⁻¹ ^ (p - 1) * x⁻¹ by
                  rw [← pow_succ, Nat.sub_add_cancel hp.pos], mul_assoc]
              _ = _ := by rw [← mul_pow, mul_inv_cancel₀ h, one_pow, one_mul]
          rw [← e]
          exact (S.map pr).mul_mem ((S.map pr).pow_mem hx _) (hpowers x⁻¹) }
  let prE : S →+* E := (pr.comp S.subtype).codRestrict E
    (fun z => Subring.mem_map.mpr ⟨z, z.property, rfl⟩)
  let e : S ≃+* E := RingEquiv.ofBijective prE
    ⟨fun a b hab => Subtype.ext (hmax.prop.2.1 a.property b.property
      (congrArg Subtype.val hab)), fun ⟨a, ha⟩ => by
        obtain ⟨z, hz, hza⟩ := Subring.mem_map.mp (show a ∈ S.map pr from ha)
        exact ⟨⟨z, hz⟩, Subtype.ext hza⟩⟩
  let ρ : E →+* T := (pt.comp S.subtype).comp e.symm.toRingHom
  have he (x : E) : (e.symm x : K × T).1 = (x : K) :=
    congrArg Subtype.val (e.apply_symm_apply x)
  have hρ (x : E) : g (ρ x) = u (x : K) :=
    (hmax.prop.2.2 (e.symm x) (e.symm x).property).trans (congrArg u (he x))
  suffices hall : ∀ a : K, a ∈ E by
    refine ⟨ρ.comp ((RingHom.id K).codRestrict E hall), ?_⟩
    ext a
    exact hρ ⟨a, hall a⟩
  intro a
  by_contra ha
  let c : E := ⟨a ^ p, hpowers a⟩
  let P : E[X] := X ^ p - C c
  have hP : P = minpoly E a := by
    refine minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp ?_)
      (by
        simp only [P, map_sub, map_pow, aeval_X, aeval_C]
        exact sub_self (a ^ p)) (monic_X_pow_sub_C _ hp.ne_zero)
    intro z hz
    have h := congrArg (fun t : E => (t : K)) hz
    have hza : (z : K) = a := frobenius_inj K p h
    exact ha (hza ▸ z.property)
  obtain ⟨b, hb⟩ := hg (u a)
  let ev : E[X] →+* T := eval₂RingHom ρ b
  have hc : ρ c = δ (u a) := by
    have h : (e.symm c : K × T) = ρ₀ a :=
      hmax.prop.2.1 (e.symm c).property (hmax.prop.1 ⟨a, rfl⟩) (he c)
    exact congrArg Prod.snd h
  have hPzero : ev P = 0 := by
    simp [ev, P, hc, ← hb, hδ]
  let v : E[X] →+* K := (aeval a).toRingHom
  have hvg : g.comp ev = u.comp v := by
    apply Polynomial.ringHom_ext
    · intro z
      change g (eval₂ ρ b (C z)) = u (aeval a (C z))
      rw [eval₂_C, aeval_C]
      exact hρ z
    · simpa [ev, v] using hb
  let S' : Subring (K × T) := (v.prod ev).range
  have hle : S ≤ S' := by
    intro z hz
    refine ⟨C (e ⟨z, hz⟩), Prod.ext ?_ ?_⟩
    · change aeval a (C (e ⟨z, hz⟩)) = z.1
      rw [aeval_C]
      rfl
    · change ev (C (e ⟨z, hz⟩)) = z.2
      simp [ev, ρ, pt]
  have hS' : S' ∈ good := by
    refine ⟨hmax.prop.1.trans hle, ?_, ?_⟩
    · rintro _ _ ⟨f, rfl⟩ ⟨f', rfl⟩ h
      apply Prod.ext h
      change ev f = ev f'
      apply sub_eq_zero.mp
      rw [← map_sub]
      have h₁ : aeval a (f - f') = 0 := by
        rw [map_sub, sub_eq_zero]
        exact h
      obtain ⟨q, hq⟩ := minpoly.dvd E a h₁
      rw [hq, ← hP, map_mul, hPzero, zero_mul]
    · rintro _ ⟨f, rfl⟩
      exact DFunLike.congr_fun hvg f
  have hx : (a, b) ∈ S' := ⟨X, by simp [v, ev]⟩
  have hy : (a, b) ∈ S := (hmax.le_of_ge hS' hle) hx
  exact ha (Subring.mem_map.mpr ⟨(a, b), hy, rfl⟩)

open IsLocalRing

set_option maxHeartbeats 1000000 in
private theorem exists_coefficientField (B : Type*) [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] {p : ℕ} [CharP B p] (hp : p.Prime) :
    ∃ σ : ResidueField B →+* B, (residue B).comp σ = RingHom.id _ := by
  classical
  let I := maximalIdeal B
  let K := ResidueField B
  let : Fact p.Prime := ⟨hp⟩
  let hchar (J : Ideal B) [Nontrivial (B ⧸ J)] : CharP (B ⧸ J) p :=
    (CharP.charP_iff_prime_eq_zero hp).mpr (by
      rw [← map_natCast (Ideal.Quotient.mk J), CharP.cast_eq_zero B p, map_zero])
  let : CharP K p := hchar I
  have hex (n : ℕ) (f : K →+* B ⧸ I ^ (n + 1)) :
      ∃ f' : K →+* B ⧸ I ^ (n + 2),
        (Ideal.Quotient.factorPow I (Nat.le_succ (n + 1))).comp f' = f := by
    let : Nontrivial (B ⧸ I ^ (n + 2)) :=
      Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top
        (Ideal.pow_le_self (by omega)))
    let : CharP (B ⧸ I ^ (n + 2)) p := hchar _
    apply exists_lift_field_of_frobenius hp _ (Ideal.Quotient.factor_surjective _) _ f
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    have hy : y ^ p ∈ (I ^ (n + 1)) ^ p := Ideal.pow_mem_pow hx p
    rw [← pow_mul] at hy
    exact Ideal.pow_le_pow_right
      ((show n + 2 ≤ (n + 1) * 2 by omega).trans (Nat.mul_le_mul_left _ hp.two_le)) hy
  let f₀ : K →+* B ⧸ I ^ (0 + 1) := Ideal.Quotient.factor (le_of_eq (pow_one I).symm)
  let f : (n : ℕ) → K →+* B ⧸ I ^ (n + 1) :=
    Nat.rec f₀ (fun n fn => Classical.choose (hex n fn))
  have hf (n : ℕ) : (Ideal.Quotient.factorPow I (Nat.le_succ (n + 1))).comp (f (n + 1)) =
      f n := Classical.choose_spec (hex n (f n))
  have hmono : StrictMono (fun n : ℕ => n + 1) := fun _ _ h => Nat.succ_lt_succ h
  let σ := IsAdicComplete.StrictMono.liftRingHom I hmono f (fun {m} => hf m)
  refine ⟨σ, ?_⟩
  ext x
  have h₀ : Ideal.Quotient.mk (I ^ (0 + 1)) (σ x) = f₀ x :=
    IsAdicComplete.StrictMono.mk_liftRingHom (n := 0) I hmono f (fun {m} => hf m) x
  change Ideal.Quotient.mk I (σ x) = x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) x
  have hy : f₀ (Ideal.Quotient.mk I y) = Ideal.Quotient.mk (I ^ (0 + 1)) y :=
    Ideal.Quotient.factor_mk _ _
  rw [hy] at h₀
  have h := congrArg (Ideal.Quotient.factor (pow_one I).le) h₀
  rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk] at h

end OMA.PositiveCharBCM

/- Finite torsion free modules and clearing denominators. -/

namespace OMA.PositiveCharBCM

open scoped Pointwise

private theorem mem_smul_top_fun_iff {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (I : Ideal R) (x : ι → R) :
    x ∈ I • (⊤ : Submodule R (ι → R)) ↔ ∀ i, x i ∈ I := by
  classical
  constructor
  · intro h i
    have hi := Submodule.smul_top_le_comap_smul_top I (LinearMap.proj (R := R) (φ := fun _ : ι => R) i) h
    simpa [Ideal.smul_eq_mul] using hi
  · intro h
    have hx : x = ∑ i : ι, x i • Pi.single i (1 : R) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem_smul (h i) (Submodule.mem_top : Pi.single i (1 : R) ∈ (⊤ : Submodule R (ι → R)))

private theorem isPrecomplete_fun {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (I : Ideal R)
    [IsPrecomplete I R] : IsPrecomplete I (ι → R) where
  prec' x hx := by
    have h (i : ι) : ∀ m n, m ≤ n →
        x m i ≡ x n i [SMOD (I ^ m • (⊤ : Submodule R R))] := by
      intro m n hmn
      have h := hx hmn
      rw [SModEq.sub_mem] at h ⊢
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
      exact (mem_smul_top_fun_iff _ _).mp h i
    choose y hy using fun i => IsPrecomplete.prec (I := I) (f := fun n => x n i) inferInstance (fun {m n} => h i m n)
    refine ⟨y, fun n => ?_⟩
    rw [SModEq.sub_mem, mem_smul_top_fun_iff]
    intro i
    have hni := hy i n
    rwa [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at hni

set_option maxHeartbeats 900000 in
private theorem exists_fin_factorization (R B : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing B] [IsDomain B] [Algebra R B] [Module.Finite R B]
    (hinj : Function.Injective (algebraMap R B)) :
    ∃ (n : ℕ) (a : B →ₗ[R] (Fin n → R)) (b : (Fin n → R) →ₗ[R] B),
      ∃ s : R, s ≠ 0 ∧ ∀ x, b (a x) = s • x := by
  classical
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := B)
  let F := Fin n → R
  let b : F →ₗ[R] B := Fintype.linearCombination R v
  have hb : Function.Surjective b :=
    (span_range_eq_top_iff_surjective_fintypeLinearCombination R v).mp hv
  let S := nonZeroDivisors R
  let K := FractionRing R
  let f₁ := LocalizedModule.mkLinearMap S F
  let f₂ := LocalizedModule.mkLinearMap S B
  let : Module K (LocalizedModule S F) := LocalizedModule.moduleOfIsLocalization ..
  let : Module K (LocalizedModule S B) := LocalizedModule.moduleOfIsLocalization ..
  let bK := IsLocalizedModule.mapExtendScalars S f₁ f₂ K b
  have hbK : Function.Surjective bK := IsLocalizedModule.map_surjective S f₁ f₂ b hb
  obtain ⟨t, ht⟩ := bK.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hbK)
  let : Module.FinitePresentation R B := Module.finitePresentation_of_finite R B
  obtain ⟨a, s, ha⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S f₁
    ((t.restrictScalars R).comp f₂)
  have h₂ : Function.Injective f₂ := by
    intro x y hxy
    obtain ⟨u, hu⟩ := IsLocalizedModule.exists_of_eq (S := S) (f := f₂) hxy
    have hu' : algebraMap R B (u : R) ≠ 0 :=
      fun hh => (mem_nonZeroDivisors_iff_ne_zero.mp u.2) (hinj (hh.trans (map_zero _).symm))
    simp only [Submonoid.smul_def, Algebra.smul_def] at hu
    exact mul_left_cancel₀ hu' hu
  refine ⟨n, a, b, s, mem_nonZeroDivisors_iff_ne_zero.mp s.2, fun x => h₂ ?_⟩
  have hh := LinearMap.congr_fun ha x
  change f₁ (a x) = (s : R) • t (f₂ x) at hh
  let bR := IsLocalizedModule.map S f₁ f₂ b
  have h₃ : bR (f₁ (a x)) = f₂ (b (a x)) := IsLocalizedModule.map_apply S f₁ f₂ b (a x)
  have h₄ : bR (t (f₂ x)) = f₂ x := LinearMap.congr_fun ht (f₂ x)
  rw [← h₃, hh, map_smul, h₄, map_smul]

private theorem colon_of_finite_factorization {R B : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [CommRing B] [IsDomain B] [Algebra R B] [Module.Finite R B]
    (hf : Function.Injective (algebraMap R B)) :
    ∃ c : B, c ≠ 0 ∧ ∀ (I : Ideal R) (x : R),
      (∀ v : R, x * v ∈ I → v ∈ I) →
      ∀ y : B, algebraMap R B x * y ∈ I.map (algebraMap R B) →
        c * y ∈ I.map (algebraMap R B) := by
  obtain ⟨n, a, b, s, hs, hab⟩ := exists_fin_factorization R B hf
  refine ⟨algebraMap R B s, fun hc => hs (hf (hc.trans (map_zero _).symm)), ?_⟩
  intro I x hreg y hy
  have hsmul : I • (⊤ : Submodule R B) = (I.map (algebraMap R B)).restrictScalars R :=
    Ideal.smul_top_eq_map I
  have h₁ : x • y ∈ I • (⊤ : Submodule R B) := by
    rw [hsmul, Algebra.smul_def]
    exact hy
  have h₂ := Submodule.smul_top_le_comap_smul_top I a h₁
  change a (x • y) ∈ I • (⊤ : Submodule R (Fin n → R)) at h₂
  rw [map_smul, mem_smul_top_fun_iff] at h₂
  have h₃ : a y ∈ I • (⊤ : Submodule R (Fin n → R)) :=
    (mem_smul_top_fun_iff _ _).mpr (fun i => hreg _ (h₂ i))
  have h₄ := Submodule.smul_top_le_comap_smul_top I b h₃
  change b (a y) ∈ I • (⊤ : Submodule R B) at h₄
  rw [hab, hsmul, Algebra.smul_def] at h₄
  exact h₄

end OMA.PositiveCharBCM

/- A power series subring with the prescribed parameters. -/

namespace OMA.PositiveCharBCM

open IsLocalRing
open scoped Pointwise

set_option maxHeartbeats 700000 in
private theorem extend_completion {R B : Type*} [CommRing R] [CommRing B]
    (I : Ideal R) (J : Ideal B) [IsAdicComplete J B]
    (f : R →+* B) (hf : I.map f ≤ J) :
    ∃ g : AdicCompletion I R →+* B, g.comp (algebraMap R (AdicCompletion I R)) = f := by
  have hpow (n : ℕ) : I ^ n ≤ (J ^ n).comap f := Ideal.map_le_iff_le_comap.mp (by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hf n)
  let v (n : ℕ) : AdicCompletion I R →+* B ⧸ J ^ n :=
    (Ideal.quotientMap _ f (hpow n)).comp (AdicCompletion.evalₐ I n).toRingHom
  have hv {m n : ℕ} (h : m ≤ n) :
      (Ideal.Quotient.factorPow J h).comp (v n) = v m := by
    ext x
    obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
    change Ideal.Quotient.factorPow J h (Ideal.quotientMap _ f (hpow n)
      (AdicCompletion.evalₐ I n (AdicCompletion.mk I R a))) =
        Ideal.quotientMap _ f (hpow m) (AdicCompletion.evalₐ I m (AdicCompletion.mk I R a))
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk,
      Ideal.quotientMap_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq, ← map_sub]
    apply hpow
    have h' := (a.property h).symm
    rwa [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at h'
  refine ⟨IsAdicComplete.liftRingHom J v @hv, ?_⟩
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' J
  intro n r
  change Ideal.Quotient.mk (J ^ n) (IsAdicComplete.liftRingHom J v @hv
    (AdicCompletion.of I R r)) = Ideal.Quotient.mk (J ^ n) (f r)
  rw [IsAdicComplete.mk_liftRingHom J v @hv]
  change Ideal.quotientMap _ f (hpow n) (AdicCompletion.evalₐ I n (AdicCompletion.of I R r)) = _
  rw [AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]

private theorem vars_eq_ker_constantCoeff (ι K : Type*) [CommRing K] :
    MvPolynomial.idealOfVars ι K = RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial ι K →+* K) := by
  refine le_antisymm ?_ ?_
  · rw [MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (MvPolynomial.constantCoeff_X K i)
  · intro f hf
    have h0 : MvPolynomial.coeff 0 f = 0 := by
      rwa [RingHom.mem_ker] at hf
    rw [← pow_one (MvPolynomial.idealOfVars ι K), MvPolynomial.mem_pow_idealOfVars_iff']
    intro m hm
    have hm0 := (Finsupp.degree_eq_zero_iff m).mp (Nat.lt_one_iff.mp hm)
    rwa [hm0]

set_option maxHeartbeats 800000 in
private theorem completion_krullDim_le (K ι : Type*) [Field K] [Fintype ι] :
    ringKrullDim (AdicCompletion (MvPolynomial.idealOfVars ι K) (MvPolynomial ι K)) ≤
      (Fintype.card ι : WithBot ℕ∞) := by
  classical
  let R := MvPolynomial ι K
  let I := MvPolynomial.idealOfVars ι K
  let A := AdicCompletion I R
  let e := (MvPowerSeries.toAdicCompletionAlgEquiv ι K).toRingEquiv
  let : IsNoetherianRing A := isNoetherianRing_of_ringEquiv _ e
  let : I.IsMaximal := by
    change (MvPolynomial.idealOfVars ι K).IsMaximal
    rw [vars_eq_ker_constantCoeff]
    exact RingHom.ker_isMaximal_of_surjective (MvPolynomial.constantCoeff : R →+* K)
      (fun k => ⟨MvPolynomial.C k, MvPolynomial.constantCoeff_C ι k⟩)
  let J := I.map (algebraMap R A)
  let : J.IsMaximal := AdicCompletion.isMaximal_map_of_le I I le_rfl
    (MvPolynomial.idealOfVars_fg ι K)
  let : IsAdicComplete J A := AdicCompletion.isAdicComplete_self I (MvPolynomial.idealOfVars_fg ι K)
  let s := Finset.univ.image (fun i : ι => algebraMap R A (MvPolynomial.X i))
  have hs : Ideal.span (s : Set A) = J := by
    simp only [J, I, Ideal.map_span, s, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      ← Set.range_comp]
    rfl
  have hj : (s : Set A) ⊆ Ring.jacobson A := by
    intro x hx
    rw [← Ideal.jacobson_bot]
    exact IsAdicComplete.le_jacobson_bot J (hs ▸ Ideal.subset_span hx)
  have hdim := ringKrullDim_le_ringKrullDim_quotient_add_card s hj
  let : Field (A ⧸ J) := Ideal.Quotient.field J
  rw [hs, ringKrullDim_eq_zero_of_field (A ⧸ J), zero_add] at hdim
  refine hdim.trans ?_
  exact_mod_cast Finset.card_image_le (s := (Finset.univ : Finset ι)) (f := fun i =>
    algebraMap R A (MvPolynomial.X i))

set_option maxHeartbeats 650000 in
private theorem xpow_weaklyRegular (K : Type*) [CommRing K] {ι : Type*}
    (xs : List ι) (hxs : xs.Nodup) (q : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial ι K)
      (xs.map (fun i => (MvPolynomial.X i : MvPolynomial ι K) ^ q)) := by
  constructor
  intro i hi
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  simp only [List.getElem_map, ← List.map_take, smul_eq_mul]
  have hi' : i < xs.length := by simpa only [List.length_map] using hi
  let j := xs[i]
  have hj : j ∉ xs.take i := by
    intro h
    obtain ⟨k, hk, hkj⟩ := List.mem_take_iff_getElem.mp h
    have he := hxs.getElem_inj_iff.mp hkj
    omega
  let D : Set (ι →₀ ℕ) := (fun k => Finsupp.single k q) '' { k | k ∈ xs.take i }
  have hD : Ideal.ofList ((xs.take i).map (fun k => (MvPolynomial.X k : MvPolynomial ι K) ^ q)) =
      Ideal.span ((fun v => MvPolynomial.monomial v (1 : K)) '' D) := by
    change Ideal.span {x | x ∈ (xs.take i).map _} = _
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_map, D, Set.image_image, Set.mem_image,
      MvPolynomial.X_pow_eq_monomial]
  change ∀ y : MvPolynomial ι K, (MvPolynomial.X j) ^ q * y ∈ _ → y ∈ _
  rw [hD]
  intro y hy
  rw [MvPolynomial.mem_ideal_span_monomial_image] at hy ⊢
  intro d hd
  specialize hy (Finsupp.single j q + d) (by
    simpa only [MvPolynomial.mem_support_iff, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial_mul, one_mul] using MvPolynomial.mem_support_iff.mp hd)
  obtain ⟨_, ⟨k, hk, rfl⟩, hle⟩ := hy
  have hkj : k ≠ j := fun h => hj (h ▸ hk)
  refine ⟨Finsupp.single k q, ⟨k, hk, rfl⟩, fun l => ?_⟩
  by_cases h : l = k
  · subst l
    simpa [Finsupp.single_apply, hkj, Ne.symm hkj] using hle k
  · simp [h]

end OMA.PositiveCharBCM

/- The localization of the sequence ring with its Frobenius action. -/

open IsLocalRing
open scoped Pointwise

namespace OMA.PositiveCharBCM

private def UniformColon (B : Type*) [CommRing B] [IsLocalRing B] : Prop :=
  ∀ (rs : List B), IsSystemOfParameters B rs →
    ∀ i (hi : i < rs.length), ∃ c : B, c ≠ 0 ∧ ∀ q : ℕ, 0 < q → ∀ y : B,
      rs[i] ^ q * y ∈ Ideal.ofList ((rs.take i).map (· ^ q)) →
      c * y ∈ Ideal.ofList ((rs.take i).map (· ^ q))

private theorem ofList_pi_iff {B : Type*} [CommRing B] (rs : List (ℕ → B)) (y : ℕ → B) :
    y ∈ Ideal.ofList rs ↔ ∀ n, y n ∈ Ideal.ofList (rs.map (fun f => f n)) := by
  classical
  induction rs generalizing y with
  | nil => simp [funext_iff]
  | cons f rs ih =>
    simp only [List.map_cons, Ideal.ofList_cons, Submodule.mem_sup,
      Ideal.mem_span_singleton']
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, z, hz, rfl⟩ n
      exact ⟨a n * f n, ⟨a n, rfl⟩, z n, (ih z).1 hz n, rfl⟩
    · intro h
      have hh : ∀ n, ∃ a z : B, z ∈ Ideal.ofList (rs.map (fun f => f n)) ∧
          a * f n + z = y n := by
        intro n
        obtain ⟨_, ⟨a, rfl⟩, z, hz, h⟩ := h n
        exact ⟨a, z, hz, h⟩
      choose a z hz ha using hh
      exact ⟨a * f, ⟨a, rfl⟩, z, (ih z).2 hz, funext ha⟩

set_option maxHeartbeats 600000 in
private theorem bcm_of_map_colon (B L : Type*) [CommRing B] [IsLocalRing B] [CommRing L] [Algebra B L]
    (hm : (maximalIdeal B).map (algebraMap B L) ≠ ⊤)
    (hcolon : ∀ (rs : List B), IsSystemOfParameters B rs →
      ∀ i (hi : i < rs.length) (z : L),
        algebraMap B L rs[i] * z ∈ (Ideal.ofList (rs.take i)).map (algebraMap B L) →
        z ∈ (Ideal.ofList (rs.take i)).map (algebraMap B L)) :
    Module.IsBalancedBigCohenMacaulay B L := by
  have hsmul (I : Ideal B) : I • (⊤ : Submodule B L) =
      (I.map (algebraMap B L)).restrictScalars B := Ideal.smul_top_eq_map I
  have hm' : maximalIdeal B • (⊤ : Submodule B L) ≠ ⊤ := by
    intro h
    apply hm
    ext z
    exact show z ∈ (maximalIdeal B).map (algebraMap B L) ↔ z ∈ (⊤ : Submodule B L) from
      SetLike.ext_iff.mp ((hsmul _).symm.trans h) z
  refine ⟨hm', fun rs hrs => ⟨⟨?_⟩, ?_⟩⟩
  · intro i hi
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem, hsmul]
    intro z hz
    rw [Algebra.smul_def] at hz
    exact hcolon rs hrs i hi z hz
  · intro h
    apply hm'
    have hle : Ideal.ofList rs ≤ maximalIdeal B :=
      Ideal.span_le.mpr fun _ hx => hrs.mem_maximalIdeal hx
    exact le_antisymm le_top (h.le.trans (Submodule.smul_mono hle le_rfl))

private def constantNonzero (B : Type*) [CommRing B] : Submonoid (ℕ → B) :=
  (nonZeroDivisors B).map (Pi.constRingHom ℕ B)

private def frobeniusSequence (B : Type*) [CommRing B] (p : ℕ) [ExpChar B p] :
    B →+* (ℕ → B) := RingHom.pi fun n => iterateFrobenius B p n

private theorem frobeniusSequence_apply {B : Type*} [CommRing B] {p : ℕ} [ExpChar B p]
    (x : B) (n : ℕ) : frobeniusSequence B p x n = x ^ (p ^ n) := rfl

section Localized

variable {B : Type*} [CommRing B] [IsLocalRing B] [IsDomain B]
variable {L : Type*} [CommRing L] [Algebra (ℕ → B) L] [IsLocalization (constantNonzero B) L]
variable (p : ℕ) [ExpChar B p]

private theorem map_maximalIdeal_ne_top [IsAdicComplete (maximalIdeal B) B] (hp : p.Prime) :
    (maximalIdeal B).map ((algebraMap (ℕ → B) L).comp (frobeniusSequence B p)) ≠ ⊤ := by
  rw [← Ideal.map_map, IsLocalization.map_algebraMap_ne_top_iff_disjoint (constantNonzero B) L]
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨b, hb, rfl⟩ h
  have hmem (n : ℕ) : b ∈ (maximalIdeal B) ^ n := by
    have hh : Ideal.map ((Pi.evalRingHom (fun _ => B) n).comp (frobeniusSequence B p))
        (maximalIdeal B) ≤ maximalIdeal B ^ n := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change frobeniusSequence B p x n ∈ maximalIdeal B ^ n
      rw [frobeniusSequence_apply]
      exact Ideal.pow_le_pow_right
        (Nat.le_of_lt (Nat.lt_pow_self (n := n) hp.one_lt))
        (Ideal.pow_mem_pow hx _)
    exact hh (by simpa only [Ideal.map_map, Pi.evalRingHom_apply, Pi.constRingHom_apply,
      Function.const_apply] using Ideal.mem_map_of_mem (Pi.evalRingHom (fun _ => B) n) h)
  have hzero : b = 0 := by
    have hs : IsHausdorff (maximalIdeal B) B := inferInstance
    have hm' : b ∈ (⨅ n : ℕ, maximalIdeal B ^ n • (⊤ : Submodule B B)) :=
      (Submodule.mem_iInf _).mpr (fun n => by rw [Ideal.smul_eq_mul, Ideal.mul_top]; exact hmem n)
    rwa [hs.iInf_pow_smul, Submodule.mem_bot] at hm'
  exact (mem_nonZeroDivisors_iff_ne_zero.mp hb) hzero

private theorem map_colon (hp : p.Prime) (hc : UniformColon B)
    (rs : List B) (hrs : IsSystemOfParameters B rs) (i : ℕ) (hi : i < rs.length) (z : L) :
    ((algebraMap (ℕ → B) L).comp (frobeniusSequence B p)) rs[i] * z ∈
      (Ideal.ofList (rs.take i)).map ((algebraMap (ℕ → B) L).comp (frobeniusSequence B p)) →
    z ∈ (Ideal.ofList (rs.take i)).map ((algebraMap (ℕ → B) L).comp (frobeniusSequence B p)) := by
  let D := constantNonzero B
  let f := frobeniusSequence B p
  let J : Ideal (ℕ → B) := Ideal.ofList ((rs.take i).map f)
  have hJ : (Ideal.ofList (rs.take i)).map ((algebraMap (ℕ → B) L).comp f) =
      J.map (algebraMap (ℕ → B) L) := by
    rw [← Ideal.map_map, Ideal.map_ofList]
  change algebraMap (ℕ → B) L (f rs[i]) * z ∈
      (Ideal.ofList (rs.take i)).map ((algebraMap (ℕ → B) L).comp f) → _
  rw [hJ]
  obtain ⟨w, s, rfl⟩ := IsLocalization.exists_mk'_eq D z
  rw [IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mem_map_algebraMap_iff,
    IsLocalization.mk'_mem_map_algebraMap_iff]
  rintro ⟨d, hd, hmul⟩
  obtain ⟨c, hcn, hcap⟩ := hc rs hrs i hi
  have hcd : (Pi.constRingHom ℕ B) c ∈ D :=
    ⟨c, mem_nonZeroDivisors_iff_ne_zero.mpr hcn, rfl⟩
  refine ⟨(Pi.constRingHom ℕ B) c * d, D.mul_mem hcd hd, ?_⟩
  have hh := (ofList_pi_iff _ _).mp hmul
  apply (ofList_pi_iff _ _).2
  intro n
  have hn := hh n
  simp only [List.map_map, Function.comp_def, f, frobeniusSequence_apply, Pi.mul_apply,
    Pi.constRingHom_apply, Function.const_apply] at hn ⊢
  convert hcap (p ^ n) (pow_pos hp.pos _) (d n * w n) ?_ using 1
  · rw [mul_assoc]
  · convert hn using 1
    ac_rfl

end Localized

universe u

private theorem exists_bcm_of_uniformColon (B : Type u) [CommRing B] [IsLocalRing B]
    [IsDomain B] [IsAdicComplete (maximalIdeal B) B] (p : ℕ) [ExpChar B p]
    (hp : p.Prime) (hc : UniformColon B) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module B W),
      Module.IsBalancedBigCohenMacaulay B W := by
  let L := Localization (constantNonzero B)
  let f := (algebraMap (ℕ → B) L).comp (frobeniusSequence B p)
  let hm := map_maximalIdeal_ne_top (B := B) (L := L) p hp
  let hr := map_colon (L := L) p hp hc
  let : Algebra B L := f.toAlgebra
  refine ⟨L, (inferInstance : CommRing L).toAddCommGroup, Algebra.toModule, ?_⟩
  exact bcm_of_map_colon B L hm hr

end OMA.PositiveCharBCM

/- The uniform colon bound for systems of parameters. -/

namespace OMA.PositiveCharBCM

open IsLocalRing
open scoped Pointwise

set_option maxHeartbeats 800000 in
private theorem finite_of_complete_of_residue {A B : Type*} [CommRing A] [CommRing B]
    [IsNoetherianRing B] [IsLocalRing B] [Algebra A B]
    (I : Ideal A) [IsPrecomplete I A]
    (hI : (I.map (algebraMap A B)).radical = maximalIdeal B)
    (hres : Function.Surjective ((residue B).comp (algebraMap A B))) :
    Module.Finite A B := by
  let J := I.map (algebraMap A B)
  have hjm : J ≤ maximalIdeal B := hI ▸ Ideal.le_radical (I := J)
  let e : (B ⧸ J) →ₐ[A] ResidueField B := Ideal.Quotient.factorₐ A hjm
  let : Module.Finite A (ResidueField B) :=
    Module.Finite.of_surjective (Algebra.linearMap A (ResidueField B)) hres
  have hnil : RingHom.ker e.toRingHom ≤ nilradical (B ⧸ J) := by
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hb : b ∈ maximalIdeal B := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rwa [RingHom.mem_ker] at hx
    have hb' : b ∈ J.radical := hI.symm ▸ hb
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hb'
    refine Ideal.mem_radical_iff.mpr ⟨n, ?_⟩
    change (Ideal.Quotient.mk J b) ^ n ∈ (⊥ : Ideal (B ⧸ J))
    rw [← map_pow, Ideal.mem_bot]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hn
  let : Module.Finite A (B ⧸ J) :=
    Module.finite_of_surjective_of_ker_le_nilradical e
      (Ideal.Quotient.factor_surjective hjm) hnil (Ideal.fg_of_isNoetherianRing _)
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := A) (M := B ⧸ J)
  choose w hw using fun i => Ideal.Quotient.mk_surjective (v i)
  let k : (Fin n → A) →ₗ[A] B := Fintype.linearCombination A w
  have hk (a : Fin n → A) : Ideal.Quotient.mk J (k a) = Fintype.linearCombination A v a := by
    change (Ideal.Quotient.mkₐ A J).toLinearMap (k a) = _
    simp only [k, Fintype.linearCombination_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (hw i)
  let : IsPrecomplete I (Fin n → A) := isPrecomplete_fun I
  have hproper : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal B).ne_top hjm
  let : IsHausdorff I B := IsHausdorff.map_algebraMap_iff.mp
    (IsHausdorff.of_isLocalRing J B hproper)
  apply Module.Finite.of_surjective k (surjective_of_mkQ_comp_surjective (I := I) ?_)
  intro y
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (I • (⊤ : Submodule A B)) y
  obtain ⟨c, hc⟩ := (span_range_eq_top_iff_surjective_fintypeLinearCombination A v).mp hv
    (Ideal.Quotient.mk J b)
  refine ⟨c, ?_⟩
  change Submodule.Quotient.mk (k c) = _
  rw [Submodule.Quotient.eq, Ideal.smul_top_eq_map]
  change k c - b ∈ J
  have heq := (hk c).trans hc
  rwa [Ideal.Quotient.eq] at heq

set_option maxHeartbeats 800000 in
private theorem injective_of_finite_of_dim {A B : Type*} [CommRing A] [IsDomain A] [CommRing B]
    [Algebra A B] [Module.Finite A B] (n : ℕ) (hA : ringKrullDim A ≤ (n : WithBot ℕ∞))
    (hB : ringKrullDim B = (n : WithBot ℕ∞)) :
    Function.Injective (algebraMap A B) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have hspan : Ideal.span {a} ≤ RingHom.ker (algebraMap A B) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (RingHom.mem_ker.mpr ha)
  let g (x : PrimeSpectrum B) :
      PrimeSpectrum.zeroLocus ((Ideal.span {a} : Ideal A) : Set A) :=
    ⟨PrimeSpectrum.comap (algebraMap A B) x, hspan.trans (fun b hb => by
      change algebraMap A B b ∈ x.asIdeal
      rw [RingHom.mem_ker] at hb
      rw [hb]
      exact x.asIdeal.zero_mem)⟩
  have hg : StrictMono g := by
    intro x y hxy
    exact Ideal.IsIntegral.comap_lt_comap (I := x.asIdeal) (J := y.asIdeal) hxy
  have hdim : ringKrullDim B ≤ ringKrullDim (A ⧸ Ideal.span {a}) := by
    rw [ringKrullDim_quotient]
    exact Order.krullDim_le_of_strictMono g hg
  have hle : ringKrullDim B + 1 ≤ (n : WithBot ℕ∞) :=
    (add_le_add hdim le_rfl).trans ((ringKrullDim_quotient_succ_le_of_nonZeroDivisor
      (mem_nonZeroDivisors_iff_ne_zero.mpr hne)).trans hA)
  rw [hB] at hle
  exact Nat.not_succ_le_self n (by exact_mod_cast hle)

set_option maxHeartbeats 1000000 in
private theorem colon_of_coefficientField (B : Type*) [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] [IsDomain B] [IsAdicComplete (maximalIdeal B) B]
    (σ : ResidueField B →+* B) (hσ : (residue B).comp σ = RingHom.id _) :
    UniformColon B := by
  classical
  intro rs hrs
  let K := ResidueField B
  let ι := Fin rs.length
  let R := MvPolynomial ι K
  let I := MvPolynomial.idealOfVars ι K
  let A := AdicCompletion I R
  let e := (MvPowerSeries.toAdicCompletionAlgEquiv ι K).toRingEquiv
  let : IsNoetherianRing A := isNoetherianRing_of_ringEquiv _ e
  let : IsDomain A := e.isDomain_iff.mp (NoZeroDivisors.to_isDomain _)
  let z : ι → B := rs.get
  let φ : R →+* B := MvPolynomial.eval₂Hom σ z
  have hφ : I.map φ ≤ maximalIdeal B := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [MvPolynomial.eval₂Hom_X']
    exact hrs.mem_maximalIdeal (List.get_mem rs j)
  obtain ⟨f, hf⟩ := extend_completion I (maximalIdeal B) φ hφ
  let : Algebra A B := f.toAlgebra
  let ia : Ideal A := I.map (algebraMap R A)
  let : IsAdicComplete ia A := AdicCompletion.isAdicComplete_self I
    (MvPolynomial.idealOfVars_fg ι K)
  have hfX (j : ι) : f ((algebraMap R A) (MvPolynomial.X j)) = z j := by
    change (f.comp (algebraMap R A)) (MvPolynomial.X j) = _
    rw [hf]
    exact MvPolynomial.eval₂Hom_X' σ z j
  have hrs' : (List.finRange rs.length).map z = rs := List.map_get_finRange rs
  have hz : Set.range z = {x | x ∈ rs} := by
    ext b
    exact List.mem_iff_get.symm
  have hrad : (ia.map (algebraMap A B)).radical = maximalIdeal B := by
    change (ia.map f).radical = _
    rw [show ia.map f = Ideal.ofList rs by
      change (I.map (algebraMap R A)).map f = _
      rw [Ideal.map_map, hf]
      change (MvPolynomial.idealOfVars ι K).map φ = _
      rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
      rw [show φ ∘ MvPolynomial.X = z from funext (MvPolynomial.eval₂Hom_X' σ z), hz]]
    exact hrs.radical_eq
  have hsur : Function.Surjective ((residue B).comp (algebraMap A B)) := by
    intro k
    refine ⟨algebraMap R A (MvPolynomial.C k), ?_⟩
    change residue B ((f.comp (algebraMap R A)) (MvPolynomial.C k)) = _
    rw [hf]
    change residue B (MvPolynomial.eval₂Hom σ z (MvPolynomial.C k)) = k
    rw [MvPolynomial.eval₂Hom_C]
    exact DFunLike.congr_fun hσ k
  let : Module.Finite A B := finite_of_complete_of_residue ia hrad hsur
  have hdim : ringKrullDim A ≤ (rs.length : WithBot ℕ∞) := by
    simpa only [Fintype.card_fin] using completion_krullDim_le K (Fin rs.length)
  have hfinj := injective_of_finite_of_dim rs.length hdim hrs.length_eq.symm
    (B := B)
  obtain ⟨c, hc, hcap⟩ := colon_of_finite_factorization hfinj
  intro i hi
  refine ⟨c, hc, fun q _ y hy => ?_⟩
  let xs := List.finRange rs.length
  let a := (xs.map (fun j => (MvPolynomial.X j : R) ^ q)).map (algebraMap R A)
  have ha : a.map (algebraMap A B) = rs.map (· ^ q) := by
    simp only [a, List.map_map, Function.comp_def, map_pow]
    change xs.map (fun j => f (algebraMap R A (MvPolynomial.X j)) ^ q) = _
    simp only [hfX]
    exact List.map_map.symm.trans (congrArg (List.map (· ^ q)) hrs')
  have hreg : RingTheory.Sequence.IsWeaklyRegular A a :=
    (xpow_weaklyRegular K xs (List.nodup_finRange _) q).of_flat
  have hlen : a.length = rs.length := by
    dsimp only [a]
    rw [List.length_map, List.length_map]
    exact List.length_finRange
  have hia : i < a.length := hlen.symm ▸ hi
  have hx : algebraMap A B a[i] = rs[i] ^ q := by
    have hh := List.getElem_of_eq ha (i := i) (by simpa only [List.length_map] using hia)
    simpa only [List.getElem_map] using hh
  have hJ : (Ideal.ofList (a.take i)).map (algebraMap A B) =
      Ideal.ofList ((rs.take i).map (· ^ q)) := by
    rw [Ideal.map_ofList, List.map_take, ha, ← List.map_take]
  rw [← hJ, ← hx] at hy
  rw [← hJ]
  refine hcap _ _ ?_ y hy
  have hreg' := hreg.regular_mod_prev i hia
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem, Ideal.smul_eq_mul, Ideal.mul_top] at hreg'
  exact hreg'

end OMA.PositiveCharBCM

theorem OMA.solution :
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R2.H1 := by
  intro B _ _ _ _ _ p hp hchar _
  let : CharP B p := hchar
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨σ, hσ⟩ := OMA.PositiveCharBCM.exists_coefficientField B hp
  exact OMA.PositiveCharBCM.exists_bcm_of_uniformColon B p hp
    (OMA.PositiveCharBCM.colon_of_coefficientField B σ hσ)
