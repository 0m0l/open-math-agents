import OMAStatements.S_mo_512667
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral

/-!
# Equivariant Demushkin Bases and Non-Finite Generation of Kummer-Cyclotomic Kernels

Refutation of MathOverflow 512667 and classification of equivariant Demushkin bases.
-/


namespace Mathoverflow512667

/-- Uniformizer of a finite extension `K / ℚ_[p]`: an irreducible element of `𝒪_K`. -/
def IsUniformizer (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    (ϖ : K) : Prop :=
  ∃ x : integralClosure (PadicInt.subring p) K, (x : K) = ϖ ∧ Irreducible x

/-- The cardinality `|μ_{p^∞}(K)|` of the `p`-power roots of unity in `K`. -/
noncomputable def pPowerRootsCard (p : ℕ) (K : Type*) [Field K] : ℕ :=
  Nat.card {ζ : K | ∃ n : ℕ, ζ ^ (p ^ n) = 1}

/-- The maximal Galois pro-`p` extension `K(p)` of `K` inside `AlgebraicClosure K`. -/
noncomputable def maxProPExt (p : ℕ) (K : Type*) [Field K] :
    IntermediateField K (AlgebraicClosure K) :=
  sSup {L : IntermediateField K (AlgebraicClosure K) |
    FiniteDimensional K L ∧ Normal K L ∧ IsPGroup p (L ≃ₐ[K] L)}

/-- The Kummer-cyclotomic subextension `K(ζ_{p^∞}, ϖ^{1/p^∞})` inside `AlgebraicClosure K`. -/
noncomputable def kummerExt (p : ℕ) (K : Type*) [Field K] (ϖ : K) :
    IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K {α : AlgebraicClosure K |
    ∃ n : ℕ, α ^ (p ^ n) = 1 ∨ α ^ (p ^ n) = algebraMap K (AlgebraicClosure K) ϖ}

/-- The closed normal kernel `Gal(K(p) / K(ζ_{p^∞}, ϖ^{1/p^∞}))` inside `Gal(K(p)/K)`. -/
noncomputable def kummerKer (p : ℕ) (K : Type*) [Field K] (ϖ : K) :
    Set (maxProPExt p K ≃ₐ[K] maxProPExt p K) :=
  {σ | ∀ α : maxProPExt p K, (α : AlgebraicClosure K) ∈ kummerExt p K ϖ → σ α = α}

/-- The group commutator `[a, b] = a⁻¹ * b⁻¹ * a * b`. -/
def groupComm {H : Type*} [Group H] (a b : H) : H :=
  a⁻¹ * b⁻¹ * a * b

/-- The ordered commutator product `[x 0, x 1] * ⋯ * [x (2m - 2), x (2m - 1)]`. -/
def commPairProd {H : Type*} [Group H] : ℕ → (ℕ → H) → H
  | 0, _ => 1
  | m + 1, x => commPairProd m x * groupComm (x (2 * m)) (x (2 * m + 1))

/-- The Demushkin relator `x₀^q [x₀, x₁] ⋯ [x_d, x_{d+1}]` on `d + 2` generators. -/
def demushkinRelator {H : Type*} [Group H] (q d : ℕ) (x : Fin (d + 2) → H) : H :=
  (x 0) ^ q * commPairProd (d / 2 + 1) (fun i => if h : i < d + 2 then x ⟨i, h⟩ else 1)

/-- The subgroup `(Kˣ)^p` of `p`-th powers in `Kˣ`. -/
def kthPowerSubgroup (p : ℕ) (K : Type*) [Field K] : Subgroup Kˣ :=
  (powMonoidHom p : Kˣ →* Kˣ).range

/-- Whether `N ⊆ G` is the closure of the normal closure of at most `r` elements. -/
def IsClosedNormalGenByLe (G : Type*) [Group G] [TopologicalSpace G] (N : Set G) (r : ℕ) : Prop :=
  ∃ y : Fin r → G, closure ((Subgroup.normalClosure (Set.range y) : Subgroup G) : Set G) = N

/-- Whether `N ⊆ G` is the closure of a finitely generated subgroup of `G`. -/
def IsTopologicallyFGSet (G : Type*) [Group G] [TopologicalSpace G] (N : Set G) : Prop :=
  ∃ (r : ℕ) (y : Fin r → G), closure ((Subgroup.closure (Set.range y) : Subgroup G) : Set G) = N

/-- Existence of an equivariant Demushkin generating tuple of `G_K(p)` matching `kummerKer`. -/
def HasEquivariantDemushkinBasis (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    (ϖ : K) : Prop :=
  let d := Module.finrank ℚ_[p] K
  let q := pPowerRootsCard p K
  let G := (maxProPExt p K ≃ₐ[K] maxProPExt p K)
  ∃ x : Fin (d + 2) → G, (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ ∧
    demushkinRelator q d x = 1 ∧
    ((Subgroup.normalClosure
      (Set.range (fun i : Fin d => x i.succ.succ))).topologicalClosure : Set G) =
        kummerKer p K ϖ

section LocalFieldDVR

variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K]

open Polynomial Finset Subgroup Multiplicative IntermediateField Ideal.Quotient Module Ideal
omit [FiniteDimensional ℚ_[p] K] in
private lemma s1_OE : ∃ S : Subring K, S = (integralClosure (PadicInt.subring p) K).toSubring :=
  ⟨_, rfl⟩
omit [FiniteDimensional ℚ_[p] K] in
private noncomputable def s1_O : Subring K := (s1_OE p K).choose
omit [FiniteDimensional ℚ_[p] K] in
private lemma s1_Om {x : K} : x ∈ s1_O p K ↔ IsIntegral (PadicInt.subring p) x := by
  rw [s1_O, (s1_OE p K).choose_spec]; rfl
omit [FiniteDimensional ℚ_[p] K] in
private noncomputable def x15 : s1_O p K ≃+* integralClosure (PadicInt.subring p) K where
  toFun x := ⟨x.1, (s1_Om p K).mp x.2⟩; invFun x := ⟨x.1, (s1_Om p K).mpr x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl
omit [FiniteDimensional ℚ_[p] K] in
private lemma q12E : ∃ f : K → ℤ, ∀ x, f x = (by
    classical exact if x = 0 then 0 else (Algebra.norm ℚ_[p] x).valuation) := ⟨_, fun _ => rfl⟩
omit [FiniteDimensional ℚ_[p] K] in
private noncomputable def q12 : K → ℤ := (q12E p K).choose
omit [FiniteDimensional ℚ_[p] K] in
private lemma q12s (x : K) : q12 p K x = (by
    classical exact if x = 0 then 0 else (Algebra.norm ℚ_[p] x).valuation) :=
  (q12E p K).choose_spec x
private lemma x2f {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    q12 p K (x * y) = q12 p K x + q12 p K y := by
  simp only [q12s, hx, hy, mul_ne_zero hx hy, ↓reduceIte, map_mul]
  exact Padic.valuation_mul (Algebra.norm_ne_zero_iff.mpr hx) (Algebra.norm_ne_zero_iff.mpr hy)
private lemma w18 {a : ℚ_[p]} (ha : a ≠ 0) :
    q12 p K (algebraMap ℚ_[p] K a) = (Module.finrank ℚ_[p] K : ℤ) * a.valuation := by
  simp [q12s, show algebraMap ℚ_[p] K a ≠ 0 by simpa using ha,
    Algebra.norm_algebraMap, Padic.valuation_pow]
private lemma x23 : q12 p K (p : K) = finrank ℚ_[p] K := by
  simpa [Padic.valuation_p] using w18 p K (a := p) (by exact_mod_cast hp.out.ne_zero)
omit [FiniteDimensional ℚ_[p] K] in
private lemma w0e : (p : K) ≠ 0 :=
  have := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  Nat.cast_ne_zero.mpr hp.out.ne_zero
private lemma w07 {z : K} (hz : z ≠ 0) :
    spectralNorm ℚ_[p] K z ^ finrank ℚ_[p] K = (p : ℝ) ^ (-q12 p K z) := by
  let F := adjoin ℚ_[p] ({z} : Set K); let w : F := ⟨z, mem_adjoin_simple_self ℚ_[p] z⟩
  have hi := Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z
  have hpg := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hi)
  rw [adjoin.powerBasis_dim hi, adjoin.powerBasis_gen hi] at hpg
  have h0 : ‖Algebra.norm ℚ_[p] w‖ = ‖(minpoly ℚ_[p] z).coeff 0‖ := by
    change Algebra.norm ℚ_[p] w = (-1) ^ _ * (minpoly ℚ_[p] w).coeff 0 at hpg
    rw [← minpoly.algHom_eq F.val F.val.injective w] at hpg; simpa using congrArg norm hpg
  have := Module.Free.of_divisionRing ℚ_[p] F; have := Module.Free.of_divisionRing F K
  rw [← finrank_mul_finrank ℚ_[p] F K, pow_mul, adjoin.finrank hi,
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := ℚ_[p]) (L := K) z,
    ← Real.rpow_natCast _ (minpoly ℚ_[p] z).natDegree, ← Real.rpow_mul (norm_nonneg _),
    one_div_mul_cancel (by exact_mod_cast (minpoly.natDegree_pos hi).ne'), Real.rpow_one, ← h0,
    ← norm_pow, ← map_pow, show w ^ finrank F K = Algebra.norm F (algebraMap F K w) from
      (Algebra.norm_algebraMap w).symm, Algebra.norm_norm, show algebraMap F K w = z from rfl,
    Padic.norm_eq_zpow_neg_valuation (Algebra.norm_ne_zero_iff.mpr hz)]
  simp only [zpow_neg, q12s, hz, ↓reduceIte]
private lemma w11 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    spectralNorm ℚ_[p] K x ≤ spectralNorm ℚ_[p] K y ↔ q12 p K y ≤ q12 p K x := by
  rw [← pow_le_pow_iff_left₀ (spectralNorm_nonneg x) (spectralNorm_nonneg y)
    (finrank_pos (R := ℚ_[p]) (M := K)).ne', w07 p K hx, w07 p K hy,
    zpow_le_zpow_iff_right₀ (by exact_mod_cast hp.out.one_lt), neg_le_neg_iff]
private lemma q0f : ∃ n : ℕ, 0 < n ∧ ∃ x : K, x ≠ 0 ∧ q12 p K x = n :=
  ⟨finrank ℚ_[p] K, finrank_pos, p, w0e p K, x23 p K⟩
private noncomputable def s1_f : ℕ := by classical exact Nat.find (q0f p K)
private lemma x67 :
    0 < s1_f p K ∧ ∃ x : K, x ≠ 0 ∧ q12 p K x = (s1_f p K : ℤ) := by
  classical exact Nat.find_spec (q0f p K)
private lemma x1c {x : K} (hx : x ≠ 0) (k : ℤ) :
    q12 p K (x ^ k) = k * q12 p K x := by
  simp only [q12s, hx, zpow_ne_zero k hx, ↓reduceIte, Algebra.norm_zpow,
    Padic.valuation_zpow]
private lemma s1_fDvd (x : K) : (s1_f p K : ℤ) ∣ q12 p K x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx; · simp only [q12s, ↓reduceIte, dvd_zero]
  obtain ⟨hf, π, hπ0, hπv⟩ := x67 p K
  set f := (s1_f p K : ℤ); have hf0 : 0 < f := Nat.cast_pos.mpr hf
  have hr0 := Int.emod_nonneg (q12 p K x) hf0.ne'
  refine Int.dvd_of_emod_eq_zero (by_contra fun hr => ?_)
  have : s1_f p K ≤ (q12 p K x % f).toNat := Nat.find_min' (q0f p K)
    ⟨by omega, _, mul_ne_zero hx (zpow_ne_zero _ hπ0), by
      rw [Int.toNat_of_nonneg hr0, x2f p K hx (zpow_ne_zero _ hπ0),
        x1c p K hπ0 (-(q12 p K x / f)), hπv]
      linarith [Int.mul_ediv_add_emod (q12 p K x) f]⟩
  linarith [Int.emod_lt_of_pos (q12 p K x) hf0, Int.toNat_of_nonneg hr0]
private lemma q00E : ∃ f : K → ℤ, ∀ x, f x = q12 p K x / (s1_f p K : ℤ) := ⟨_, fun _ => rfl⟩
private noncomputable def q00 : K → ℤ := (q00E p K).choose
private lemma q00s (x : K) : q00 p K x = q12 p K x / (s1_f p K : ℤ) := (q00E p K).choose_spec x
private lemma w00 (x : K) :
    q12 p K x = (s1_f p K : ℤ) * q00 p K x := by
  rw [q00s]; exact (Int.mul_ediv_cancel' (s1_fDvd p K x)).symm
private lemma w1a : (0 : ℤ) < s1_f p K := by exact_mod_cast (x67 p K).1
private lemma w08 {x : K} (hx : x ≠ 0) (k : ℤ) :
    q00 p K (x ^ k) = k * q00 p K x := by
  simp only [q00s, x1c p K hx]
  exact Int.mul_ediv_assoc k (s1_fDvd p K x)
private lemma nV_m {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    q00 p K (x * y) = q00 p K x + q00 p K y :=
  mul_left_cancel₀ (w1a p K).ne' <| by
    simp only [mul_add, ← w00, x2f p K hx hy]
private lemma nV_1 : q00 p K 1 = 0 := by
  simp [q00s, q12s]
private lemma q1a {x : K} (hx : x ≠ 0) : q00 p K x⁻¹ = -q00 p K x := by
  simpa using w08 p K hx (-1)
private lemma nV_pw {x : K} (hx : x ≠ 0) (n : ℕ) :
    q00 p K (x ^ n) = (n : ℤ) * q00 p K x := by simpa only [zpow_natCast] using w08 p K hx n
private lemma x5e (x : K) : q00 p K (-x) = q00 p K x := by
  rcases eq_or_ne x 0 with rfl | hx; · simp only [neg_zero]
  have h1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have := nV_pw p K h1 2; rw [neg_one_sq, nV_1] at this
  rw [← neg_one_mul, nV_m p K h1 hx]; omega
private lemma x39 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (q00 p K x) (q00 p K y) ≤ q00 p K (x + y) := by
  have hf := w1a p K; have hna := isNonarchimedean_spectralNorm (K := ℚ_[p]) x y
  have hr : min (q12 p K x) (q12 p K y) ≤ q12 p K (x + y) :=
    (le_total (spectralNorm ℚ_[p] K x) (spectralNorm ℚ_[p] K y)).elim
      (fun h => (min_le_right _ _).trans ((w11 p K hxy hy).mp (max_eq_right h ▸ hna)))
      (fun h => (min_le_left _ _).trans ((w11 p K hxy hx).mp (max_eq_left h ▸ hna)))
  rwa [w00, w00, w00,
    ← mul_min_of_nonneg _ _ hf.le, mul_le_mul_iff_right₀ hf] at hr
private lemma q28 (x : K) :
    x ∈ s1_O p K ↔ x = 0 ∨ 0 ≤ q00 p K x := by
  let R := PadicInt.subring p
  have : IsIntegrallyClosed R := inferInstanceAs (IsIntegrallyClosed ℤ_[p])
  have : IsFractionRing R ℚ_[p] := inferInstanceAs (IsFractionRing ℤ_[p] ℚ_[p])
  have hmon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  refine Iff.trans ?_ (show spectralNorm ℚ_[p] K x ≤ 1 ↔ _ by
    rcases eq_or_ne x 0 with rfl | hx; · simp only [spectralNorm_zero, zero_le_one, true_or]
    simp [← spectralNorm_one (K := ℚ_[p]) (L := K), w11 p K hx one_ne_zero, hx,
      w00, nV_1, mul_nonneg_iff_of_pos_left (w1a p K)])
  rw [s1_Om, spectralNorm, spectralValue_le_one_iff hmon]
  refine ⟨fun hx n => by rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ_[p] hx, coeff_map]
                         exact ((minpoly R x).coeff n).2, fun hc => ?_⟩
  obtain ⟨q, hm, _, hqm⟩ := lifts_and_degree_eq_and_monic (f := algebraMap R ℚ_[p])
    ((lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_, hc n⟩, rfl⟩) hmon
  exact ⟨q, hqm, by rw [show eval₂ _ x q = aeval x (q.map (algebraMap R ℚ_[p])) by
    rw [aeval_def, eval₂_map]; rfl, hm]; exact minpoly.aeval ℚ_[p] x⟩
private lemma pr_14 {x : s1_O p K} (hx : (x : K) ≠ 0) :
    0 ≤ q00 p K (x : K) := ((q28 p K _).mp x.2).resolve_left hx
private lemma x08 (x : s1_O p K) :
    IsUnit x ↔ (x : K) ≠ 0 ∧ q00 p K (x : K) = 0 := by
  let O := s1_O p K
  refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨h0, hv⟩ => .of_mul_eq_one ⟨(x : K)⁻¹, (q28
    p K _).mpr (.inr (by
        simp only [q1a p K h0, hv, neg_zero, Std.le_refl]))⟩ (Subtype.ext (mul_inv_cancel₀ h0))⟩
  subst hu; have hm : ((u : O) : K) * (↑u⁻¹ : O) = 1 := congrArg Subtype.val u.mul_inv
  have h1 := left_ne_zero_of_mul_eq_one hm; have h2 := right_ne_zero_of_mul_eq_one hm
  have := (nV_m p K h1 h2).symm.trans (hm.symm ▸ nV_1 p K)
  exact ⟨h1, by linarith [pr_14 p K h1, pr_14 p K h2]⟩
private lemma x5a {x : K} (hx : x ≠ 0) (hv : q00 p K x = 0) :
    ∃ u : (s1_O p K)ˣ, ((u : s1_O p K) : K) = x :=
  let ⟨u, hu⟩ := (x08 p K
    ⟨x, (q28 p K x).mpr (.inr hv.ge)⟩).mpr ⟨hx, hv⟩
  ⟨u, congrArg Subtype.val hu⟩
private lemma q18E : ∃ e : ℕ, e = (q00 p K (p : K)).toNat := ⟨_, rfl⟩
private noncomputable def q18 : ℕ := (q18E p K).choose
private lemma x1e :
    q18 p K * s1_f p K = Module.finrank ℚ_[p] K := by
  have h := (x23 p K).symm.trans (w00 p K p)
  have := w1a p K; have : (0 : ℤ) < finrank ℚ_[p] K := by exact_mod_cast finrank_pos
  exact_mod_cast (show (q18 p K : ℤ) * s1_f p K = finrank ℚ_[p] K by
    rw [q18, (q18E p K).choose_spec, Int.toNat_of_nonneg (by nlinarith), mul_comm, ← h])
private lemma x4f : q00 p K (p : K) = (q18 p K : ℤ) :=
  mul_left_cancel₀ (w1a p K).ne' <| by
    rw [← w00, x23, ← x1e]; push_cast; ring
private lemma w13 :
    ∃ π : s1_O p K, (π : K) ≠ 0 ∧ q00 p K (π : K) = 1 := by
  obtain ⟨_, x, hx0, hxv⟩ := x67 p K
  have hv : q00 p K x = 1 := by rw [q00s, hxv, Int.ediv_self (w1a p K).ne']
  exact ⟨⟨x, (q28 p K x).mpr (.inr (by omega))⟩, hx0, hv⟩
private lemma q14 (ϖ : K) :
    IsUniformizer p K ϖ ↔ ϖ ≠ 0 ∧ q00 p K ϖ = 1 := by
  have hu := x08 p K; have hmI := q28 p K; let e := x15 p K
  refine ⟨fun ⟨x', hx, hi'⟩ => hx ▸ ?_, fun ⟨h0, h1⟩ => ?_⟩
  · let x : s1_O p K := e.symm x'
    have hi : Irreducible x := (MulEquiv.irreducible_iff e.toMulEquiv).mp hi'
    have hx0 : (x : K) ≠ 0 := fun h => hi.ne_zero (Subtype.ext h)
    have hge : 0 ≤ q00 p K (x : K) := pr_14 p K hx0
    have hne : q00 p K (x : K) ≠ 0 := fun h => hi.not_isUnit ((hu x).mpr ⟨hx0, h⟩)
    refine ⟨hx0, by_contra fun h1 => ?_⟩; obtain ⟨π, hπ0, hπ1⟩ := w13 p K
    have hv : q00 p K ((x : K) * (π : K)⁻¹) = q00 p K (x : K) - 1 := by
      rw [nV_m p K hx0 (inv_ne_zero hπ0), q1a p K hπ0, hπ1]; ring
    rcases hi.isUnit_or_isUnit (a := ⟨_, (hmI _).mpr (.inr (by omega))⟩) (b := π)
        (Subtype.ext (inv_mul_cancel_right₀ hπ0 (x : K)).symm) with h | h
    · exact absurd ((hu _).mp h).2 (by
        change q00 p K ((x : K) * _) ≠ 0; rw [hv]; exact sub_ne_zero.mpr h1)
    · linarith [((hu π).mp h).2]
  · refine ⟨e ⟨ϖ, (hmI ϖ).mpr (.inr (by omega))⟩, rfl, (MulEquiv.irreducible_iff e.toMulEquiv).mpr
      ⟨fun h => by linarith [((hu _).mp h).2], fun a b he => ?_⟩⟩
    have hm : (a : K) * b = ϖ := (congrArg Subtype.val he).symm
    have ha := left_ne_zero_of_mul (hm.symm ▸ h0); have hb := right_ne_zero_of_mul (hm.symm ▸ h0)
    have := (nV_m p K ha hb).symm.trans (hm.symm ▸ h1)
    have := pr_14 p K ha; have := pr_14 p K hb
    exact (eq_or_ne (q00 p K a) 0).elim (fun h => .inl ((hu a).mpr ⟨ha, h⟩))
      (fun _ => .inr ((hu b).mpr ⟨hb, by omega⟩))
private noncomputable def s1_I (k : ℕ) : Ideal (s1_O p K) where
  carrier := {x | (x : K) = 0 ∨ (k : ℤ) ≤ q00 p K (x : K)}
  zero_mem' := .inl rfl
  add_mem' {a b} ha hb := or_iff_not_imp_left.mpr fun hab => by
    change (k : ℤ) ≤ q00 p K ((a : K) + b)
    rcases eq_or_ne (a : K) 0 with h | h; · simpa [h] using hb.resolve_left (by simpa [h] using hab)
    rcases eq_or_ne (b : K) 0 with h' | h'; · simpa only [h', add_zero] using ha.resolve_left h
    exact (le_min (ha.resolve_left h) (hb.resolve_left h')).trans (x39 p K h h' hab)
  smul_mem' c {x} hx := or_iff_not_imp_left.mpr fun hcx => by
    have hc := left_ne_zero_of_mul hcx; have hx0 := right_ne_zero_of_mul hcx
    change (k : ℤ) ≤ q00 p K ((c : K) * x)
    linarith [nV_m p K hc hx0, pr_14 p K hc, hx.resolve_left hx0]
private lemma w01 {a b : ℕ} (h : a ≤ b) : s1_I p K b ≤ s1_I p K a :=
  fun _ hx => hx.imp_right (le_trans (by exact_mod_cast h))
private lemma x51 {m k : ℕ} (x : s1_O p K) {y : s1_O p K}
    (hy0 : (y : K) ≠ 0) (hyv : q00 p K (y : K) = m) :
    x * y ∈ s1_I p K (m + k) ↔ x ∈ s1_I p K k := by
  rcases eq_or_ne (x : K) 0 with hx | hx
  · exact ⟨fun _ => .inl hx, fun _ => .inl (by change (x : K) * y = 0; simp only [hx, zero_mul])⟩
  change (x : K) * y = 0 ∨ _ ≤ q00 p K ((x : K) * y) ↔ (x : K) = 0 ∨ _
  simp only [hx, mul_ne_zero hx hy0, false_or, nV_m p K hx hy0, hyv, Nat.cast_add]; omega
private lemma xa3 {m : ℕ} (x : s1_O p K) {y : s1_O p K}
    (hy0 : (y : K) ≠ 0) (hyv : q00 p K (y : K) = m) : x * y ∈ s1_I p K m :=
  (x51 p K (k := 0) x hy0 hyv).mpr ((q28 p K x.1).mp x.2)
private lemma x90 {m k : ℕ} {x y : s1_O p K} (hy0 : (y : K) ≠ 0)
    (hyv : q00 p K (y : K) = m) (hx : x ∈ s1_I p K (m + k)) :
    ∃ z ∈ s1_I p K k, z * y = x := by
  have hm : (x : K) * (y : K)⁻¹ = 0 ∨ (k : ℤ) ≤ q00 p K ((x : K) * (y : K)⁻¹) :=
    or_iff_not_imp_left.mpr fun h => by
      have hx0 := left_ne_zero_of_mul h; have := hx.resolve_left hx0
      rw [nV_m p K hx0 (inv_ne_zero hy0), q1a p K hy0, hyv]; push_cast at this; omega
  exact ⟨⟨_, (q28 p K _).mpr (hm.imp_right (le_trans (by positivity)))⟩, hm,
    Subtype.ext (inv_mul_cancel_right₀ hy0 (x : K))⟩
private lemma xa2 (m : ℕ) :
    let Im := (s1_I p K m).toAddSubgroup
    Nat.card (Im ⧸ (s1_I p K (m + 1)).toAddSubgroup.addSubgroupOf Im) =
      Nat.card (s1_O p K ⧸ s1_I p K 1) := by
  intro Im; obtain ⟨π, hπ0, hπ1⟩ := w13 p K
  have hm0 : ((π ^ m : s1_O p K) : K) ≠ 0 := pow_ne_zero m hπ0
  have hmv : q00 p K ((π ^ m : s1_O p K) : K) = m := by
    simpa only [SubmonoidClass.coe_pow, hπ1, mul_one] using nV_pw p K hπ0 m
  let f : s1_O p K →+ Im ⧸ (s1_I p K (m + 1)).toAddSubgroup.addSubgroupOf Im :=
    AddMonoidHom.mk' (fun a => QuotientAddGroup.mk ⟨a * π ^ m, xa3 p K a hm0 hmv⟩)
      fun a b => by rw [← QuotientAddGroup.mk_add]; exact congrArg _ (Subtype.ext (add_mul a b _))
  have hfs : Function.Surjective f := fun z => by
    obtain ⟨⟨w, hw⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
    obtain ⟨a, _, rfl⟩ := x90 p K (k := 0) hm0 hmv hw; exact ⟨a, rfl⟩
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hfs).toEquiv,
    show f.ker = (s1_I p K 1).toAddSubgroup from AddSubgroup.ext fun a =>
      (QuotientAddGroup.eq_zero_iff _).trans (x51 p K a hm0 hmv)]; rfl
private lemma x8f :
    Nat.card (s1_O p K ⧸ s1_I p K 1) = p ^ s1_f p K := by
  let O := s1_O p K; let I := s1_I p K
  have hpow k : Nat.card (O ⧸ I k) = Nat.card (O ⧸ I 1) ^ k := by
    induction k with
    | zero => rw [show I 0 = ⊤ from top_unique fun (x : O) _ =>
        (q28 p K x.1).mp x.2]; exact Nat.card_unique
    | succ m ih =>
      have hr : _ * Nat.card (O ⧸ I m) = Nat.card (O ⧸ I (m + 1)) := AddSubgroup.relIndex_mul_index
        (H := (I (m + 1)).toAddSubgroup) (K := (I m).toAddSubgroup) (w01 p K m.le_succ)
      rw [← hr, AddSubgroup.relIndex, AddSubgroup.index, xa2 p K m, ih, pow_succ']
  let R := PadicInt.subring p; let O' := integralClosure R K; let e := x15 p K
  have : IsIntegrallyClosed R := inferInstanceAs (IsIntegrallyClosed ℤ_[p])
  have : IsFractionRing R ℚ_[p] := inferInstanceAs (IsFractionRing ℤ_[p] ℚ_[p])
  have : IsPrincipalIdealRing R := inferInstanceAs (IsPrincipalIdealRing ℤ_[p])
  have : Module.Finite R O' := IsIntegralClosure.finite R ℚ_[p] K O'
  have : IsTorsionFree R O' := .of_smul_eq_zero fun c x h =>
    (mul_eq_zero.mp (show algebraMap ℚ_[p] K c.1 * x.1 = 0 by
      have e := congrArg Subtype.val h; rwa [Algebra.smul_def] at e)).imp
      (fun e => Subtype.ext ((map_eq_zero_iff _ (algebraMap ℚ_[p] K).injective).mp e)) Subtype.ext
  have : Free R O' := free_of_finite_type_torsion_free'
  have := IsIntegralClosure.isLocalization R ℚ_[p] K O'
  let b := Free.chooseBasis R O'; let Ip := span {(p : R)}
  have hsm (y : O') : e (e.symm y * p) = (p : R) • y :=
    Subtype.ext (by change (y : K) * p = _; rw [mul_comm, Algebra.smul_def]; simp)
  let Φ : O →+ (_ → R ⧸ Ip) := AddMonoidHom.mk' (fun x i => mk Ip (b.equivFun (e x) i))
    fun _ _ => funext fun _ => by rw [map_add, map_add, Pi.add_apply, map_add]; rfl
  have hΦs : Function.Surjective Φ := fun g =>
    ⟨e.symm (b.equivFun.symm fun i => (mk_surjective (g i)).choose), funext fun i => by
      change mk Ip (b.equivFun _ i) = _
      rw [e.apply_symm_apply, b.equivFun.apply_symm_apply, (mk_surjective (g i)).choose_spec]⟩
  have hp0 := w0e p K; have hpv := x4f p K
  have hΦk : Φ.ker = (I (q18 p K)).toAddSubgroup := AddSubgroup.ext fun x => ⟨fun hx => by
      choose s hs using fun i => mem_span_singleton.mp (eq_zero_iff_mem.mp (congrFun hx i))
      exact (show e.symm (b.equivFun.symm s) * p = x from e.injective <| (hsm _).trans <|
        b.equivFun.injective <| funext fun i => by
          rw [map_smul, Pi.smul_apply, smul_eq_mul, b.equivFun.apply_symm_apply]
          exact (hs i).symm) ▸ xa3 p K _ hp0 hpv, fun hx => funext fun i => by
      obtain ⟨y, _, rfl⟩ := x90 p K (k := 0) (y := (p : O)) hp0 hpv hx
      change mk Ip (b.equivFun (e (e.symm (e y) * p)) i) = 0
      rw [hsm, map_smul, Pi.smul_apply, smul_eq_mul]
      exact eq_zero_iff_mem.mpr (mem_span_singleton.mpr ⟨_, rfl⟩)⟩
  have hcR : Nat.card (R ⧸ Ip) = p := (Nat.card_congr
    ((quotEquivOfEq PadicInt.maximalIdeal_eq_span_p.symm).trans
      PadicInt.residueField).toEquiv).trans (Nat.card_zmod p)
  have : _root_.Finite (R ⧸ Ip) := Nat.finite_of_card_ne_zero (hcR.symm ▸ hp.out.ne_zero)
  refine Nat.pow_left_injective (fun (h : q18 p K = 0) => (finrank_pos (R := ℚ_[p])
    (M := K)).ne' (by rw [← x1e p K, h, zero_mul])) ?_
  dsimp only; rw [← hpow, show Nat.card (O ⧸ I _) = Nat.card (O ⧸ Φ.ker) by rw [hΦk]; rfl,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hΦs).toEquiv, Nat.card_pi,
    ← pow_mul, mul_comm, x1e,
    finrank_eq_card_basis (b.localizationLocalization ℚ_[p] (nonZeroDivisors R) K)]; simp only [hcR,
        prod_const, card_univ]
private lemma x50 (hq : 1 < pPowerRootsCard p K) :
    ∃ (s : ℕ) (ζ : K), 1 ≤ s ∧ pPowerRootsCard p K = p ^ s ∧
      IsPrimitiveRoot ζ (p ^ s) ∧ (∀ y : K, y ^ p ≠ ζ) ∧
      (p - 1) ∣ Module.finrank ℚ_[p] K := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hpp := hp.out; have hp1 := hpp.one_lt
  have hdvd (n : ℕ) {ξ : K} (hξ : IsPrimitiveRoot ξ (p ^ (n + 1))) :
      p ^ n * (p - 1) ∣ finrank ℚ_[p] K := by
    let q := p ^ (n + 1); have hq0 : 0 < q := pow_pos hpp.pos (n + 1); have : NeZero q := ⟨hq0.ne'⟩
    have h1 {z : K} (hz : IsPrimitiveRoot z q) : 1 - z ≠ 0 :=
      sub_ne_zero.mpr (hz.ne_one (one_lt_pow₀ hp1 n.succ_ne_zero)).symm
    have hle {a b : K} (ha : IsPrimitiveRoot a q) (hb : IsPrimitiveRoot b q) :
        q00 p K (1 - a) ≤ q00 p K (1 - b) := by
      obtain ⟨m, _, rfl⟩ := ha.eq_pow_of_pow_eq_one hb.pow_eq_one; have ha0 := ha.ne_zero hq0.ne'
      have haO := (q28 p K a).mpr (.inr <| ge_of_eq <|
        by simpa [ha.pow_eq_one, nV_1, hq0.ne'] using (nV_pw p K ha0 q).symm)
      have he : 1 - a ^ m = (1 - a) * ∑ i ∈ range m, a ^ i := by linear_combination geom_sum_mul a m
      let sO : s1_O p K := ⟨∑ i ∈ range m, a ^ i, sum_mem fun i _ => pow_mem haO i⟩
      have hs : (sO : K) ≠ 0 := right_ne_zero_of_mul (he ▸ h1 hb)
      rw [he, nV_m p K (h1 ha) hs]; linarith [pr_14 p K hs]
    have hvp : ∀ {S : Finset K}, (∀ z ∈ S, IsPrimitiveRoot z q) →
        q00 p K (∏ z ∈ S, (1 - z)) = #S * q00 p K (1 - ξ) := fun {S} =>
      Finset.induction_on S (by simp [nV_1]) fun z S hz ih h => by
        simp only [mem_insert, forall_eq_or_imp] at h
        rw [prod_insert hz, card_insert_of_notMem hz, nV_m p K (h1 h.1)
          (prod_ne_zero_iff.mpr fun _ hw => h1 (h.2 _ hw)), ih h.2,
          (hle h.1 hξ).antisymm (hle hξ h.1)]; push_cast; ring
    have hv := (x4f p K).symm.trans <| (congrArg (q00 p K) (show (p : K) = _ by
      have h := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots hξ)
      simpa [q, cyclotomic_prime_pow_eq_geom_sum hpp, eval_finsetSum, eval_prod] using h)).trans <|
      hvp fun _ => (mem_primitiveRoots hq0).mp
    rw [hξ.card_primitiveRoots, Nat.totient_prime_pow hpp n.succ_pos, Nat.succ_sub_one] at hv
    exact (Int.ofNat_dvd.mp ⟨_, hv⟩).trans ⟨_, (x1e p K).symm⟩
  let Sf := (range (finrank ℚ_[p] K + 1)).filter fun t => ∃ ζ : K, IsPrimitiveRoot ζ (p ^ t)
  have h0 : Sf.Nonempty := ⟨0, mem_filter.mpr ⟨by simp, 1, by simp⟩⟩
  let s := Sf.max' h0; obtain ⟨ζ, hζ⟩ := (mem_filter.mp (Sf.max'_mem h0)).2
  have hord {ξ : K} {n} (hn : ξ ^ p ^ n = 1) : ξ ^ p ^ s = 1 := by
    obtain ⟨k, _, ho⟩ := (Nat.dvd_prime_pow hpp).mp (orderOf_dvd_of_pow_eq_one hn)
    have hk : IsPrimitiveRoot ξ (p ^ k) := ho ▸ IsPrimitiveRoot.orderOf ξ
    refine orderOf_dvd_iff_pow_eq_one.mp (ho ▸ Nat.pow_dvd_pow p (Sf.le_max' k (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le ?_), ξ, hk⟩)))
    rcases k with _ | m; · exact Nat.zero_le _
    exact (Nat.succ_le_of_lt (Nat.lt_pow_self hp1)).trans ((Nat.le_mul_of_pos_right _
      (Nat.sub_pos_of_lt hp1)).trans (Nat.le_of_dvd finrank_pos (hdvd m hk)))
  have hc : pPowerRootsCard p K = p ^ s := by
    have : NeZero (p ^ s) := ⟨pow_ne_zero s hpp.ne_zero⟩
    exact (Nat.card_congr (Equiv.ofBijective (fun j : Fin (p ^ s) =>
      (⟨ζ ^ j.1, s, by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]⟩ :
        {ξ : K | ∃ n : ℕ, ξ ^ p ^ n = 1}))
      ⟨fun i j h => Fin.ext (hζ.pow_inj i.2 j.2 (congrArg Subtype.val h)), fun ⟨_, _, hn⟩ =>
        let ⟨j, hj, e⟩ := hζ.eq_pow_of_pow_eq_one (hord hn); ⟨⟨j, hj⟩, Subtype.ext e⟩⟩)).symm.trans
      (Nat.card_fin _)
  have hs1 : 1 ≤ s := by_contra fun _ => by rw [hc, show s = 0 by omega, pow_zero] at hq; omega
  have hsp : p ^ (s - 1) * p = p ^ s := by rw [← pow_succ, Nat.sub_add_cancel hs1]
  exact ⟨s, ζ, hs1, hc, hζ, fun y hy => Nat.not_dvd_of_pos_of_lt (pow_pos hpp.pos _)
    ((Nat.pow_lt_pow_iff_right hp1).mpr (by omega)) (hζ.dvd_of_pow_eq_one (p ^ (s - 1)) (by
      rw [← hy, ← pow_mul, mul_comm, hsp]
      exact hord (n := s + 1) (by rw [pow_succ', pow_mul, hy, hζ.pow_eq_one]))),
    by
      simpa only [pow_zero, one_mul] using hdvd 0 (hζ.pow (pow_pos hpp.pos s) (by rw [pow_one,
        ← hsp, mul_comm]))⟩
private noncomputable def s1_U (n : ℕ) (_ : 1 ≤ n) : Subgroup (s1_O p K)ˣ where
  carrier := {u | (u : s1_O p K) - 1 ∈ s1_I p K n}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    let O := s1_O p K; change (a : O) * b - 1 ∈ s1_I p K n
    rw [show (a : O) * b - 1 = (a - 1) * b + (b - 1) by ring]
    exact add_mem (mul_mem_right _ _ ha) hb
  inv_mem' {a} ha := by
    let O := s1_O p K
    have h : (↑a⁻¹ : O) * a = 1 := congrArg Units.val (inv_mul_cancel a)
    change (↑a⁻¹ : O) - 1 ∈ s1_I p K n
    rw [show (↑a⁻¹ : O) - 1 = -(↑a⁻¹ : O) * (a - 1) by linear_combination h]
    exact mul_mem_left _ _ ha
private lemma s1_mkU {n : ℕ} (hn : 1 ≤ n) (x : s1_O p K)
    (hx : x ∈ s1_I p K n) :
    ∃ u : (s1_O p K)ˣ, (u : s1_O p K) = 1 + x ∧ u ∈ s1_U p K n hn := by
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hne : 1 + (x : K) ≠ 0 := fun h => by
    have h1 := eq_neg_of_add_eq_zero_right h
    have := hx.resolve_left (h1.symm ▸ neg_ne_zero.mpr one_ne_zero)
    rw [h1, x5e, nV_1] at this; omega
  obtain ⟨u, hu⟩ := (x08 p K (1 + x)).mpr ⟨hne, by
    change q00 p K (1 + (x : K)) = 0
    rcases eq_or_ne (x : K) 0 with h0 | h0; · simp only [h0, add_zero, nV_1]
    have hx1 := hx.resolve_left h0
    have h1 := x39 p K one_ne_zero h0 hne; rw [nV_1] at h1
    have h2 := x39 p K hne (neg_ne_zero.mpr h0)
      ((add_neg_cancel_right (1 : K) (x : K)).symm ▸ one_ne_zero)
    rw [add_neg_cancel_right, nV_1, x5e] at h2
    exact le_antisymm (by_contra fun _ => not_lt_of_ge h2 (lt_min (by omega) (by omega)))
      (by omega)⟩
  exact ⟨u, hu, show (u : s1_O p K) - 1 ∈ _ by simpa only [hu, add_sub_cancel_left] using hx⟩
private lemma s1_pStep {n : ℕ} (hn : 1 ≤ n) :
    ((s1_U p K (n + 1) (by omega)).subgroupOf (s1_U p K n hn)).index =
      p ^ s1_f p K := by
  let O := s1_O p K; let Un := s1_U p K n hn
  let In := (s1_I p K n).toAddSubgroup; let In1 := (s1_I p K (n + 1)).toAddSubgroup
  let φ : Un →* Multiplicative (In ⧸ In1.addSubgroupOf In) :=
    ⟨⟨fun u => ofAdd (QuotientAddGroup.mk ⟨(u.1 : O) - 1, u.2⟩), ofAdd.injective.eq_iff.mpr
      ((QuotientAddGroup.eq_zero_iff _).mpr (by change (1 : O) - 1 ∈ s1_I p K (n + 1); simp only
        [sub_self, zero_mem]))⟩,
    fun a b => by
      rw [← ofAdd_add, ← QuotientAddGroup.mk_add, ofAdd.injective.eq_iff,
        QuotientAddGroup.eq_iff_sub_mem]
      change ((a.1 : O) * b.1 - 1) - (((a.1 : O) - 1) + ((b.1 : O) - 1)) ∈ s1_I p K (n + 1)
      rw [show ∀ x y : O, (x * y - 1) - ((x - 1) + (y - 1)) = (x - 1) * (y - 1) by intros; ring]
      refine or_iff_not_imp_left.mpr fun h => ?_
      have h1 := left_ne_zero_of_mul h; have h2 := right_ne_zero_of_mul h
      have ha : (n : ℤ) ≤ q00 p K (((a.1 : O) : K) - 1) := a.2.resolve_left h1
      have hb : (n : ℤ) ≤ q00 p K (((b.1 : O) : K) - 1) := b.2.resolve_left h2
      exact (by push_cast; omega : ((n + 1 : ℕ) : ℤ) ≤ _).trans_eq (nV_m p K h1 h2).symm⟩
  have hfs : Function.Surjective φ := fun q => by
    obtain ⟨⟨x, hx⟩, hq⟩ := QuotientAddGroup.mk_surjective (toAdd q)
    obtain ⟨u, hv, hm⟩ := s1_mkU p K hn x hx; exact ⟨⟨u, hm⟩, toAdd.injective (by
      change QuotientAddGroup.mk ⟨(u : O) - 1, _⟩ = toAdd q; simp only [hv, add_sub_cancel_left,
          hq])⟩
  rw [show (s1_U p K (n + 1) _).subgroupOf Un = φ.ker from Subgroup.ext fun u =>
      (ofAdd.injective.eq_iff.trans (QuotientAddGroup.eq_zero_iff (N := In1.addSubgroupOf In)
        (⟨(u.1 : O) - 1, u.2⟩ : In))).symm,
    index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hfs).toEquiv]
  exact (xa2 p K n).trans (x8f p K)
private lemma s1_pAdd {n : ℕ} (hn : 1 ≤ n) :
    ∀ k : ℕ, ((s1_U p K (n + k) (by omega)).subgroupOf (s1_U p K n hn)).index =
      (p ^ s1_f p K) ^ k
  | 0 => relIndex_self (H := s1_U p K n hn)
  | k + 1 => by
    have hs : ∀ t (ht : t = n + k + 1), (s1_U p K t (by omega)).relIndex
        (s1_U p K (n + k) (by omega)) = p ^ s1_f p K := by
      rintro _ rfl; exact s1_pStep p K (by omega)
    rw [← relIndex, ← relIndex_mul_relIndex _ (s1_U p K (n + k) (by omega)) _
      (fun _ h => w01 p K (by omega) h) (fun _ h => w01 p K (by omega) h),
      hs _ (by omega), relIndex, s1_pAdd hn k, pow_succ']
private lemma x10 {k : ℕ} (hk : q18 p K + 1 ≤ k)
    {x : s1_O p K} (hx : x ∈ s1_I p K k) :
    (1 + x) ^ p - 1 - (p : s1_O p K) * x ∈ s1_I p K (q18 p K + (k + 1)) := by
  have hpw {j m : ℕ} (hj : 1 ≤ j) (hm : m ≤ j * k) : x ^ j ∈ s1_I p K m :=
    or_iff_not_imp_left.mpr fun h0 => by
      have hx0 : (x : K) ≠ 0 := fun h => h0 (by change (x : K) ^ j = 0; rw [h, zero_pow (by omega)])
      change (m : ℤ) ≤ q00 p K ((x : K) ^ j); rw [nV_pw p K hx0]
      exact (Nat.cast_le.mpr hm).trans
        (by simpa only [Nat.cast_mul]
            using mul_le_mul_of_nonneg_left (hx.resolve_left hx0) (Nat.cast_nonneg j))
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [add_comm 1 x, add_pow, sum_range_succ, sum_range_succ', sum_range_succ']
  simp only [one_pow, mul_one, zero_add, pow_zero, pow_one, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one]
  rw [sub_sub, show ∀ s : s1_O (q + 2) K, s + x * ↑(q + 2) + 1 + x ^ (q + 2) -
    (1 + ↑(q + 2) * x) = s + x ^ (q + 2) from fun _ => by ring]
  refine add_mem (sum_mem fun j hj => ?_) (hpw (by omega) (by nlinarith))
  obtain ⟨c, hc⟩ := hp.out.dvd_choose_self (by omega) (Nat.add_lt_add_right (mem_range.mp hj) 2)
  rw [hc, Nat.cast_mul, mul_comm ((q + 2 : ℕ) : s1_O (q + 2) K), ← mul_assoc]
  exact (x51 (q + 2) K _ (w0e _ K) (x4f _ K)).mpr
    (mul_mem_right _ _ (hpw (by omega) (by nlinarith)))
private lemma x7a (m : ℕ) (w : s1_O p K) (a : ℕ → s1_O p K)
    (h1 : ∀ k, a k - 1 ∈ s1_I p K m) (ht : ∀ k t, a (k + t) - a k ∈ s1_I p K k)
    (hw : ∀ k, w - a k ^ p ∈ s1_I p K k) :
    ∃ u : K, (u - 1 = 0 ∨ (m : ℤ) ≤ q00 p K (u - 1)) ∧ u ^ p = w := by
  let _ : NormedField K := spectralNorm.normedField ℚ_[p] K
  let d := finrank ℚ_[p] K; have hd : 0 < d := finrank_pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  let r : ℝ := (p : ℝ)⁻¹ ^ s1_f p K
  have hr : r < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1)
    (x67 p K).1.ne'
  have hbd {k : ℕ} {z : K} : z = 0 ∨ (k : ℤ) ≤ q00 p K z ↔ ‖z‖ ^ d ≤ r ^ k := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [true_or, norm_zero, zero_pow hd.ne', true_iff]; positivity
    rw [show ‖z‖ = spectralNorm ℚ_[p] K z from rfl, w07 p K hz,
      show r ^ k = (p : ℝ) ^ (-((s1_f p K * k : ℕ) : ℤ)) by
        rw [zpow_neg, zpow_natCast, ← inv_pow, ← pow_mul], zpow_le_zpow_iff_right₀ hp1,
      neg_le_neg_iff, w00, Nat.cast_mul, mul_le_mul_iff_right₀ (w1a p K)]
    exact or_iff_right hz
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete (show CauchySeq fun k => (a k : K) from
    Metric.cauchySeq_iff'.mpr fun ε hε =>
      let ⟨N, hN⟩ := exists_pow_lt_of_lt_one (pow_pos hε d) hr
      ⟨N, fun k hk => lt_of_pow_lt_pow_left₀ d hε.le <| by
        rw [dist_eq_norm]; exact (hbd.mp (Nat.add_sub_cancel' hk ▸ ht N (k - N))).trans_lt hN⟩)
  exact ⟨u, hbd.mpr (le_of_tendsto ((hu.sub tendsto_const_nhds).norm.pow d)
    (.of_forall fun k => hbd.mp (h1 k))), (sub_eq_zero.mp <| norm_eq_zero.mp <|
      eq_zero_of_pow_eq_zero <| le_antisymm
        (le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub (hu.pow p)).norm.pow d)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr)
          (.of_forall fun k => hbd.mp (hw k))) (by positivity)).symm⟩
private lemma s1_uBij (hodd : Odd p) :
    let e := q18 p K
    let m := e + 1
    (∀ u ∈ s1_U p K m (by omega), u ^ p ∈ s1_U p K (m + e) (by omega)) ∧
    (∀ u ∈ s1_U p K m (by omega), u ^ p = 1 → u = 1) ∧
    (∀ w ∈ s1_U p K (m + e) (by omega), ∃ u ∈ s1_U p K m (by omega), u ^ p = w) := by
  intro e m; let _ := hodd; let O := s1_O p K
  have hp0 := w0e p K; have hpv := x4f p K
  refine ⟨fun u hu => ?_, fun u hu hup => by_contra fun hne => ?_, fun w hw => ?_⟩
  · have h := add_mem (w01 p K (by omega) (x10 p K le_rfl hu))
      (mul_comm (p : O) _ ▸ add_comm e m ▸ (x51 p K ((u : O) - 1) hp0 hpv).mpr hu)
    rwa [sub_add_cancel, add_sub_cancel] at h
  · have hx0 : (((u : O) - 1 : O) : K) ≠ 0 :=
      fun h => hne (Units.ext (Subtype.ext (sub_eq_zero.mp h)))
    have hxv := hu.resolve_left hx0; have hk := Int.toNat_of_nonneg (le_trans (by positivity) hxv)
    have hr := neg_mem (x10 p K (by exact_mod_cast hk ▸ hxv) (.inr hk.le))
    rw [add_sub_cancel, show (u : O) ^ p - 1 = 0 by
      change ((u ^ p : Oˣ) : O) - 1 = 0; simp only [hup, Units.val_one,
          sub_self], zero_sub, neg_neg, mul_comm] at hr
    have := ((x51 p K _ hp0 hpv).mp hr).resolve_left hx0; push_cast at this; omega
  · let Um := s1_U p K m (by omega); let U (k : ℕ) := s1_U p K (e + (m + k)) (by omega)
    have hst (k u) (hu : u ∈ Um) (hv : w * (u ^ p)⁻¹ ∈ U k) : ∃ u' ∈ Um,
        (u' : O) - u ∈ s1_I p K (m + k) ∧ w * (u' ^ p)⁻¹ ∈ U (k + 1) := by
      obtain ⟨x, hxk, hxp⟩ := x90 p K (y := (p : O)) hp0 hpv hv
      obtain ⟨δ, hδv, hδm⟩ := s1_mkU p K (by omega) x hxk; let d : O := ↑(δ ^ p)⁻¹
      refine ⟨u * δ, mul_mem hu (w01 p K (by omega) hδm), by
        simpa [Units.val_mul, hδv, mul_add] using mul_mem_left _ (u : O) hxk, ?_⟩
      change ((w * ((u * δ) ^ p)⁻¹ : Oˣ) : O) - 1 ∈ s1_I p K (e + (m + k + 1))
      rw [mul_pow, mul_inv_rev, mul_comm (δ ^ p)⁻¹, ← mul_assoc, Units.val_mul,
        show ((w * (u ^ p)⁻¹ : Oˣ) : O) * d - 1 = -d * ((1 + x) ^ p - 1 - p * x) by
          have hd : (1 + x) ^ p * d = 1 := hδv ▸ congrArg Units.val (mul_inv_cancel (δ ^ p))
          linear_combination d * hxp.symm + hd]
      exact mul_mem_left _ _ (x10 p K (by omega) hxk)
    let seq : ∀ k, {u : Oˣ // u ∈ Um ∧ w * (u ^ p)⁻¹ ∈ U k} := Nat.rec
      ⟨1, one_mem _, by rw [one_pow, inv_one, mul_one]; change w ∈ s1_U p K (e + m) _
                        simpa only [add_comm e m] using hw⟩
      fun k s => let h := hst k s.1 s.2.1 s.2.2; ⟨h.choose, h.choose_spec.1, h.choose_spec.2.2⟩
    obtain ⟨uK, hum, hup⟩ := x7a p K m w (fun k => (seq k).1) (fun k => (seq k).2.1)
      (fun k t => w01 p K (k.le_add_left m) <| by
        induction t with
        | zero => simp only [Nat.add_zero, sub_self, zero_mem]
        | succ t ih =>
          have h := add_mem (w01 p K (by omega)
            (hst _ _ (seq (k + t)).2.1 (seq (k + t)).2.2).choose_spec.2.1) ih
          rw [sub_add_sub_cancel] at h; rwa [← add_assoc])
      fun k => w01 p K (show k ≤ e + (m + k) by omega) <| by
        rw [show (w : O) - ((seq k).1 : O) ^ p =
          (((w * ((seq k).1 ^ p)⁻¹ : Oˣ) : O) - 1) * ((seq k).1 ^ p : Oˣ) by
            rw [sub_mul, one_mul, ← Units.val_mul, inv_mul_cancel_right]; rfl]
        exact mul_mem_right _ _ (seq k).2.2
    obtain ⟨uL, hv, hm⟩ := s1_mkU p K (by omega)
      ⟨uK - 1, (q28 p K _).mpr (hum.imp_right (le_trans (by positivity)))⟩ hum
    exact ⟨uL, hm, Units.ext (Subtype.ext (by
      change ((uL : O) : K) ^ p = w; simpa [congrArg Subtype.val hv] using hup))⟩
private lemma x44 :
    _root_.Finite (s1_O p K ⧸ s1_I p K 1) ∧
    Nontrivial (s1_O p K ⧸ s1_I p K 1) ∧
    (∀ x : s1_O p K ⧸ s1_I p K 1, x ≠ 0 →
      ∃ u : (s1_O p K)ˣ, mk (s1_I p K 1) u = x) ∧
    (∀ x : (s1_O p K ⧸ s1_I p K 1)ˣ, x ^ p = 1 → x = 1) := by
  let O := s1_O p K; let I1 := s1_I p K 1
  have hlift (x : O ⧸ I1) (hx : x ≠ 0) : ∃ u : Oˣ, mk I1 u = x := by
    obtain ⟨a, rfl⟩ := mk_surjective x; have hn := mt eq_zero_iff_mem.mpr hx
    have ha : (a : K) ≠ 0 := fun h => hn (.inl h); have := pr_14 p K ha
    exact ((x08 p K a).mpr
      ⟨ha, by_contra fun _ => hn (.inr (by omega))⟩).imp fun _ => congrArg _
  have : I1.IsMaximal := maximal_of_isField I1 ⟨⟨0, 1, fun h => by
    have : (1 : ℤ) ≤ q00 p K 1 := (eq_zero_iff_mem.mp h.symm).resolve_left (by simp)
    rw [nV_1] at this; omega⟩, mul_comm, fun hx => let ⟨u, hu⟩ := hlift _ hx
      ⟨mk I1 (u⁻¹ : Oˣ), by rw [← hu, ← map_mul, Units.mul_inv, map_one]⟩⟩
  let _ := Ideal.Quotient.field I1; have hcr := x8f p K
  have hf := Nat.finite_of_card_ne_zero (hcr.symm ▸ pow_ne_zero _ hp.out.ne_zero)
  refine ⟨hf, inferInstance, hlift, fun x hxp => ?_⟩; classical let _ := Fintype.ofFinite (O ⧸ I1)
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (x67 p K).1.ne'
  refine Units.ext ((FiniteField.pow_card (x : O ⧸ I1)).symm.trans ?_)
  rw [← Nat.card_eq_fintype_card, hcr, ht, pow_succ', pow_mul (x : O ⧸ I1),
    ← Units.val_pow_eq_pow_val, hxp, Units.val_one, one_pow]
private lemma s1_u1Idx (hodd : Odd p) (hq : 1 < pPowerRootsCard p K) :
    (powMonoidHom p : s1_U p K 1 le_rfl →* s1_U p K 1 le_rfl).range.index =
      p ^ (finrank ℚ_[p] K + 1) := by
  let O := s1_O p K; let U1 := s1_U p K 1 le_rfl
  let P : U1 →* U1 := powMonoidHom p; obtain ⟨_, _, _, hrinj⟩ := x44 p K
  obtain ⟨s, ζq, hs1, _, hζq, _, _⟩ := x50 p K hq
  set ζ := ζq ^ p ^ (s - 1); have hζ : IsPrimitiveRoot ζ p :=
    hζq.pow (pow_pos hp.out.pos s) (by rw [← pow_succ, Nat.sub_add_cancel hs1])
  let val (t : P.ker) : K := ((t.1.1 : O) : K)
  have hvi : Function.Injective val := fun a b (h : ((a.1.1 : O) : K) = _) =>
    Subtype.ext (Subtype.ext (Units.ext (Subtype.ext h)))
  let π1 : Oˣ →* (O ⧸ s1_I p K 1)ˣ := Units.map (mk (s1_I p K 1)).toMonoidHom
  have hζ0 := hζ.ne_zero hp.out.ne_zero
  obtain ⟨u, hu⟩ := x5a p K hζ0 ((mul_eq_zero.mp ((nV_pw p K hζ0 p).symm.trans
    (hζ.pow_eq_one.symm ▸ nV_1 p K))).resolve_left (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  have hup : u ^ p = 1 := Units.ext (Subtype.ext (by
    change ((u : O) : K) ^ p = 1; rw [hu, hζ.pow_eq_one]))
  have hm : (u : O) - 1 ∈ s1_I p K 1 := eq_zero_iff_mem.mp (by
    rw [map_sub, map_one, sub_eq_zero]
    exact congrArg Units.val (hrinj (π1 u) (by rw [← map_pow, hup, map_one])))
  have huP : P ⟨u, hm⟩ = 1 := Subtype.ext
    (by rw [powMonoidHom_apply, SubmonoidClass.coe_pow]; exact hup)
  let uζ : P.ker := ⟨⟨u, hm⟩, huP⟩; let φ (j : Fin p) : P.ker := uζ ^ j.1
  have hφ (j : Fin p) : val (φ j) = ζ ^ j.1 := by
    rw [show val (φ j) = (((uζ.1 ^ j.1 : U1).1 : O) : K) by rw [← SubmonoidClass.coe_pow],
      SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, hu]
  have hup1 (v : P.ker) : val v ^ p = 1 := by
    rw [← SubmonoidClass.coe_pow, ← Units.val_pow_eq_pow_val, ← SubmonoidClass.coe_pow]
    exact congrArg (fun t : U1 => ((t.1 : O) : K)) v.2
  have hck : Nat.card P.ker = p := (Nat.card_congr (Equiv.ofBijective φ
    ⟨fun i j h => Fin.ext (hζ.pow_inj i.2 j.2 ((hφ i).symm.trans
      ((congrArg val h).trans (hφ j)))), fun v =>
      let ⟨j, hj, e⟩ := hζ.eq_pow_of_pow_eq_one (hup1 v)
      ⟨⟨j, hj⟩, hvi ((hφ ⟨j, hj⟩).trans e)⟩⟩)).symm.trans (Nat.card_fin p)
  let e := q18 p K; let d := finrank ℚ_[p] K
  obtain ⟨hmm, hinj, hsurj⟩ := s1_uBij p K hodd
  have he1 : 1 ≤ e + 1 := Nat.le_add_left 1 e
  have he2 : 1 ≤ e + 1 + e := Nat.le_add_right_of_le he1
  let Um := (s1_U p K (e + 1) he1).subgroupOf U1
  have hmap : Um.map P = (s1_U p K (e + 1 + e) he2).subgroupOf U1 :=
    le_antisymm (map_le_iff_le_comap.mpr fun u hu => by
      change (P u).1 ∈ s1_U p K (e + 1 + e) he2
      rw [powMonoidHom_apply, SubmonoidClass.coe_pow]; exact hmm u.1 hu)
      fun u hu => let ⟨v, hv, hvp⟩ := hsurj u.1 hu
        ⟨⟨v, w01 p K he1 hv⟩, hv,
          Subtype.ext (by rw [powMonoidHom_apply, SubmonoidClass.coe_pow]; exact hvp)⟩
  have hki : (Um ⊔ P.ker).index * p = Um.index := by
    have h0 : Um.subgroupOf P.ker = ⊥ := eq_bot_iff.mpr fun ⟨u, hk⟩ hm =>
      Subtype.ext (Subtype.ext (hinj u.1 hm (by
        rw [← SubmonoidClass.coe_pow]; exact congrArg Subtype.val hk)))
    rw [← relIndex_mul_index (le_sup_left : Um ≤ _), mul_comm, relIndex_sup_left, relIndex, h0,
      index_bot, hck]
  have hd : (p ^ s1_f p K) ^ e = p ^ d := by
    rw [← pow_mul, mul_comm, x1e]
  have hpa : ∀ m k, m = 1 + k → ∀ hm,
      ((s1_U p K m hm).subgroupOf U1).index = (p ^ s1_f p K) ^ k := by
    rintro _ k rfl _; exact s1_pAdd p K le_rfl k
  have h1 : Um.index = p ^ d := (hpa _ e (add_comm e 1) _).trans hd
  have h2 : (Um.map P).index = p ^ d * p ^ d := (congrArg Subgroup.index hmap).trans
    ((hpa _ (e + e) (by omega) _).trans (by rw [pow_add, hd]))
  have hi := congrArg (· * p) (Um.index_map P)
  rw [h2, mul_right_comm (Um ⊔ P.ker).index, hki, h1, mul_assoc, ← pow_succ] at hi
  exact mul_left_cancel₀ (pow_ne_zero d hp.out.ne_zero) hi.symm
private lemma s1_uIdx (hodd : Odd p) (hq : 1 < pPowerRootsCard p K) :
    (powMonoidHom p : (s1_O p K)ˣ →* (s1_O p K)ˣ).range.index =
      p ^ (finrank ℚ_[p] K + 1) := by
  let O := s1_O p K; let U1 := s1_U p K 1 le_rfl; let I1 := s1_I p K 1
  let red : Oˣ →* (O ⧸ I1)ˣ := Units.map (mk I1).toMonoidHom
  have hred u : red u = 1 ↔ u ∈ U1 :=
    Units.ext_iff.trans (show mk I1 u = mk I1 1 ↔ _ from Ideal.Quotient.eq)
  obtain ⟨_, _, hlift, hrinj⟩ := x44 p K
  have hs : Function.Surjective (fun z : (O ⧸ I1)ˣ => z ^ p) :=
    _root_.Finite.injective_iff_surjective.mp fun a b (h : a ^ p = b ^ p) =>
      eq_of_mul_inv_eq_one (hrinj (a * b⁻¹) (Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_mul, mul_pow, ← Units.val_pow_eq_pow_val, h,
          Units.val_pow_eq_pow_val, ← mul_pow, Units.mul_inv, Units.val_one, one_pow])))
  let P : Oˣ →* Oˣ := powMonoidHom p; have hsup : U1 ⊔ P.range = ⊤ := top_unique fun u _ => by
    obtain ⟨z, hz : z ^ p = red u⟩ := hs (red u); obtain ⟨v, hv⟩ := hlift z z.ne_zero
    exact inv_mul_cancel_right u (v ^ p) ▸ mul_mem_sup ((hred _).mp (by
      rw [map_mul, map_inv, map_pow, show red v = z from Units.ext hv, hz, mul_inv_cancel]))
      ⟨v, rfl⟩
  rw [← relIndex_top_right, ← hsup, relIndex_sup_right, relIndex,
    show P.range.subgroupOf U1 = (powMonoidHom p : U1 →* U1).range from Subgroup.ext fun u =>
      ⟨fun ⟨v, (hv : v ^ p = u.1)⟩ => ⟨⟨v, (hred v).mp (hrinj (red v)
        (by rw [← map_pow, hv, (hred u.1).mpr u.2]))⟩,
          Subtype.ext (by rw [powMonoidHom_apply, SubmonoidClass.coe_pow]; exact hv)⟩,
       fun ⟨v, hv⟩ => ⟨v.1, by
        change v.1 ^ p = u.1
        rw [← SubmonoidClass.coe_pow]; exact congrArg Subtype.val hv⟩⟩, s1_u1Idx p K hodd hq]

/-- Local Kummer rank: `|Kˣ / (Kˣ)^p| = p ^ ([K : ℚ_[p]] + 2)` for odd `p` and `q > 1`. -/
theorem local_kummer_rank_eq (hodd : Odd p) (hq : 1 < pPowerRootsCard p K) :
    Nat.card (Kˣ ⧸ kthPowerSubgroup p K) = p ^ (Module.finrank ℚ_[p] K + 2) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩; let O := s1_O p K; let nv := q00 p K
  obtain ⟨π, hπ0, hπ1⟩ := w13 p K; let πU := Units.mk0 (π : K) hπ0
  have hπz (k : ℤ) : q00 p K (πU ^ k : Kˣ) = k := by
    simpa only [πU, Units.val_zpow_eq_zpow_val, Units.val_mk0, hπ1, mul_one] using w08 p K hπ0 k
  let vH : Kˣ →* Multiplicative (ZMod p) := ⟨⟨fun x => ofAdd (nv x : ZMod p),
    by simp only [Units.val_one, nV_1, Int.cast_zero, ofAdd_zero, nv]⟩, fun x y => by
      simp only [Units.val_mul, nV_m p K x.ne_zero y.ne_zero, Int.cast_add, ofAdd_add, nv]⟩
  have hvs : Function.Surjective vH := fun z => ⟨πU ^ (toAdd z).val, by
    change ofAdd (q00 p K (πU ^ ((toAdd z).val : ℤ) : Kˣ) : ZMod p) = z
    rw [hπz, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]⟩
  let PK := kthPowerSubgroup p K; let ι : Oˣ →* Kˣ := Units.map O.subtype.toMonoidHom
  have hle : PK ≤ vH.ker := fun _ ⟨y, hy⟩ => by
    subst hy; change ofAdd (nv ((y : K) ^ p) : ZMod p) = 1
    simp [nv, nV_pw p K y.ne_zero, ofAdd_zero]
  have hu0 (u : Oˣ) : nv u = 0 := ((x08 p K u).mp u.isUnit).2
  have hsup : ι.range ⊔ PK = vH.ker := le_antisymm
    (sup_le (fun _ ⟨u, hu⟩ => hu ▸ by simp [vH, ι, hu0 u, ofAdd_zero]) hle) fun x hx => by
      obtain ⟨k, hk : q00 p K x = _⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        (ofAdd.injective hx)
      let y := (πU ^ k) ^ p; obtain ⟨u, hu⟩ := x5a p K (x * y⁻¹).ne_zero (by
        rw [Units.val_mul, Units.val_inv_eq_inv_val,
          nV_m p K x.ne_zero (inv_ne_zero y.ne_zero), q1a p K y.ne_zero]; rw [hk,
          Units.val_pow_eq_pow_val, nV_pw p K (Units.ne_zero _), hπz, add_neg_cancel])
      exact inv_mul_cancel_right x y ▸ (Units.ext hu : ι u = _) ▸ mul_mem_sup ⟨u, rfl⟩ ⟨πU ^ k, rfl⟩
  have hcom : PK.comap ι = (powMonoidHom p : Oˣ →* Oˣ).range := Subgroup.ext fun u =>
    ⟨fun ⟨y, (hy : y ^ p = ι u)⟩ => by
      have hv := (nV_pw p K y.ne_zero p).symm.trans
        ((congrArg (fun z : Kˣ => nv z) hy).trans (hu0 u))
      obtain ⟨v, hvu⟩ := x5a p K y.ne_zero (by simpa [hp.out.ne_zero] using hv)
      exact ⟨v, Units.ext (Subtype.ext (by
        change ((v : O) : K) ^ p = u; rw [hvu]; exact congrArg Units.val hy))⟩,
     fun ⟨v, hv⟩ => ⟨ι v, hv ▸ (map_pow ι v p).symm⟩⟩
  rw [← index_eq_card, ← relIndex_mul_index hle, index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective vH hvs).toEquiv,
    show Nat.card (Multiplicative (ZMod p)) = p from Nat.card_zmod p, ← hsup, relIndex_sup_right,
    MonoidHom.range_eq_map, ← relIndex_comap, relIndex_top_right, hcom,
    s1_uIdx p K hodd hq, ← pow_succ]

end LocalFieldDVR

section HeisenbergKummer

open Polynomial IntermediateField Finset Subgroup Module

/-- The finite Heisenberg group `Heis_3(𝔽_p)` on `(ZMod p)^3`. -/
def HeisenbergFp (p : ℕ) : Type :=
  ZMod p × ZMod p × ZMod p
private lemma pr_00 {p : ℕ} {x y : HeisenbergFp p} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1)
    (h3 : x.2.2 = y.2.2) : x = y := Prod.ext h1 (Prod.ext h2 h3)

instance instGroupHeisenbergFp (p : ℕ) : Group (HeisenbergFp p) where
  one := (0, 0, 0); inv x := (-x.1, -x.2.1, -x.2.2 + x.1 * x.2.1)
  mul x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + x.1 * y.2.1)
  mul_assoc x y z := Prod.ext (add_assoc x.1 y.1 z.1) <| Prod.ext (add_assoc x.2.1 y.2.1 z.2.1) <|
    show x.2.2 + y.2.2 + x.1 * y.2.1 + z.2.2 + (x.1 + y.1) * z.2.1 =
      x.2.2 + (y.2.2 + z.2.2 + y.1 * z.2.1) + x.1 * (y.2.1 + z.2.1) from (congrArg₂ (· + ·)
        (add_right_comm (x.2.2 + y.2.2) (x.1 * y.2.1) z.2.2) ((add_mul x.1 y.1 z.2.1).trans
          (add_comm _ _))).trans <| (add_add_add_comm _ _ _ _).trans <| congrArg₂ (· + ·)
            ((congrArg (· + _) (add_assoc x.2.2 ..)).trans (add_assoc x.2.2 ..)) (mul_add ..).symm
  one_mul x := Prod.ext (zero_add x.1) <| Prod.ext (zero_add x.2.1) <|
    (congrArg (_ + ·) (zero_mul x.2.1)).trans ((add_zero _).trans (zero_add x.2.2))
  mul_one x := Prod.ext (add_zero x.1) <| Prod.ext (add_zero x.2.1) <|
    (congrArg (_ + ·) (mul_zero x.1)).trans ((add_zero _).trans (add_zero x.2.2))
  inv_mul_cancel x := Prod.ext (neg_add_cancel x.1) <| Prod.ext (neg_add_cancel x.2.1) <| (congrArg₂
    (· + ·) (neg_add_cancel_comm x.2.2 _) (neg_mul x.1 x.2.1)).trans (add_neg_cancel _)
private lemma pr_01 (p : ℕ) (x : HeisenbergFp p) : ∀ n : ℕ, x ^ n = ((n : ZMod p) * x.1,
    (n : ZMod p) * x.2.1, (n : ZMod p) * x.2.2 + ((n * (n - 1) / 2 : ℕ) : ZMod p) * (x.1 * x.2.1))
  | 0 => pr_00 (by simp; rfl) (by simp; rfl) (by simp; rfl)
  | n + 1 => by rw [pow_succ, pr_01 p x n, ← Nat.choose_two_right, ← Nat.choose_two_right,
                  Nat.choose_succ_succ', Nat.choose_one_right]; refine pr_00 ?_ ?_ ?_ <;>
                  (change _ + _ = _; push_cast; ring)
private lemma hFp_p (p : ℕ) (hodd : Odd p) (x : HeisenbergFp p) :
    x ^ p = 1 := by
  obtain ⟨r, hr⟩ := hodd; rw [pr_01, show p * (p - 1) / 2 = p * r by
    rw [show p - 1 = 2 * r by omega, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]]
  exact pr_00 (by simp; rfl) (by simp; rfl) (by simp; rfl)
private lemma pr_06 (p : ℕ) [hp : Fact p.Prime] :
    Nat.card (HeisenbergFp p) = p ^ 3 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩; simp [HeisenbergFp, pow_three]

/-- The central subgroup `{(0, 0, c)}` of `HeisenbergFp p`. -/
def heisenbergCenter (p : ℕ) : Subgroup (HeisenbergFp p) where
  carrier := {x | x.1 = 0 ∧ x.2.1 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' ha hb := ⟨(congrArg₂ (· + ·) ha.1 hb.1).trans (add_zero (0 : ZMod p)),
    (congrArg₂ (· + ·) ha.2 hb.2).trans (add_zero (0 : ZMod p))⟩
  inv_mem' ha := ⟨(congrArg Neg.neg ha.1).trans (neg_zero : -(0 : ZMod p) = 0),
    (congrArg Neg.neg ha.2).trans (neg_zero : -(0 : ZMod p) = 0)⟩
private lemma pr_07 (p : ℕ) :
    heisenbergCenter p ≤ Subgroup.center (HeisenbergFp p) := fun _ ⟨h1, h2⟩ =>
  mem_center_iff.mpr fun g => pr_00 (by change g.1 + _ = _ + g.1; simp [h1])
    (by change g.2.1 + _ = _ + g.2.1; simp only [h2, add_zero, zero_add])
    (by change g.2.2 + _ + g.1 * _ = _ + g.2.2 + _ * g.2.1; simp only [add_comm, h2, mul_zero,
        add_zero, h1, zero_mul])
private lemma q11 {p : ℕ} (hp : p ≠ 0) {K : Type*} [Field K] {a : K}
    (ha : ∀ y : K, y ^ p ≠ a) : a ≠ 0 := fun h => ha 0 (h.symm ▸ zero_pow hp)
private lemma q2d {p : ℕ} (hp : p ≠ 0) {K F : Type*} [Field K] [Field F] [Algebra K F]
    {a : K} (ha : a ≠ 0) {x : F} (hx : x ^ p = algebraMap K F a) : x ≠ 0 := fun h =>
  ha ((algebraMap K F).injective (by rw [map_zero, ← hx, h, zero_pow hp]))
private lemma q10 {K A B F : Type*} [CommSemiring K] [Semiring A] [Algebra K A] [Semiring B]
    [Algebra K B] [FunLike F A B] [AlgHomClass F K A B] (f : F) (c : K) (x : A) :
    f (c • x) = c • f x := by simp only [Algebra.smul_def, map_mul, AlgHomClass.commutes]
private lemma w1c {K F : Type*} [Field K] [Field F] [Algebra K F] (a : K) (x : F) (n : ℕ) :
    (a • x) ^ n = a ^ n • x ^ n := by simp only [Algebra.smul_def, mul_pow, map_pow]
private lemma pr_12 {K F : Type*} [Field K] [Field F] [Algebra K F] {g : F ≃ₐ[K] F}
    {ζ : K} {x : F} (hg : g x = ζ • x) : ∀ k : ℕ, (g ^ k) x = ζ ^ k • x
  | 0 => by simp only [pow_zero, AlgEquiv.one_apply, one_smul]
  | k + 1 => by
    rw [pow_succ', AlgEquiv.mul_apply, pr_12 hg k, map_smul, hg, smul_smul, pow_succ]
private lemma pr_03 {K F : Type*} [Field K] [Field F] [Algebra K F] {g : F ≃ₐ[K] F}
    {x : F} (hg : g x = x) : ∀ k : ℕ, (g ^ k) x = x
  | 0 => rfl
  | k + 1 => by rw [pow_succ', AlgEquiv.mul_apply, pr_03 hg k, hg]
private lemma x1a {G : Type*} [Monoid G] {p : ℕ} [NeZero p] {g : G} (hg : g ^ p = 1)
    (n : ℕ) : g ^ (n : ZMod p).val = g ^ n := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hg, one_pow, one_mul]
private lemma q20 {G : Type*} [Monoid G] {p : ℕ} [NeZero p] {g : G} (hg : g ^ p = 1)
    (a b : ZMod p) : g ^ (a + b).val = g ^ a.val * g ^ b.val := by
  rw [← pow_add, ← x1a hg (_ + _), Nat.cast_add, a.natCast_zmod_val, b.natCast_zmod_val]
private lemma w05 {p : ℕ} [NeZero p] {K F : Type*} [Field K] [Field F] [Algebra K F]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {x : F} (hx : x ≠ 0) {a b : ZMod p}
    (h : ζ ^ a.val • x = ζ ^ b.val • x) : a = b := by
  rw [Algebra.smul_def, Algebra.smul_def] at h; rw [← a.natCast_zmod_val, ← b.natCast_zmod_val,
    hζ.pow_inj a.val_lt b.val_lt ((algebraMap K F).injective (mul_right_cancel₀ hx h))]
private lemma q0e {p : ℕ} [NeZero p] {K F : Type*} [Field K] [Field F] [Algebra K F]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {x : F} (hx : x ≠ 0) {a : ZMod p}
    (h : ζ ^ a.val • x = x) : a = 0 := w05 hζ hx (by
        simpa only [ZMod.val_zero, pow_zero, one_smul] using h)
private lemma q1d {p : ℕ} [NeZero p] {K F : Type*} [Field K] [Field F] [Algebra K F]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {x y : F} (hx : x ≠ 0) (h : y ^ p = x ^ p) :
    ∃ c : ZMod p, y = ζ ^ c.val • x :=
  let ⟨k, hk, he⟩ := (hζ.map_of_injective (algebraMap K F).injective).eq_pow_of_pow_eq_one
    (show (y * x⁻¹) ^ p = 1 by rw [mul_pow, h, inv_pow, mul_inv_cancel₀ (pow_ne_zero p hx)])
  ⟨k, by rw [ZMod.val_natCast_of_lt hk, Algebra.smul_def, map_pow, he, inv_mul_cancel_right₀ hx]⟩
private lemma x1d {p : ℕ} [NeZero p] {K F : Type*} [Field K] [Field F] [Algebra K F]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) {x : F} (hx : x ≠ 0) {c : K}
    (hxp : x ^ p = algebraMap K F c) :
    ∃ χ : Additive (F ≃ₐ[K] F) →+ ZMod p, ∀ g, g x = ζ ^ (χ (.ofMul g)).val • x := by
  choose χ hχ using fun g : F ≃ₐ[K] F =>
    q1d hζ hx (by rw [← map_pow, hxp, g.commutes] : g x ^ p = x ^ p)
  exact ⟨AddMonoidHom.mk' (fun g => χ g.toMul) fun f g => w05 hζ hx <|
    (hχ (f.toMul * g.toMul)).symm.trans (by
      rw [AlgEquiv.mul_apply, hχ, map_smul, hχ, smul_smul, ← q20 hζ.pow_eq_one, add_comm]),
    hχ⟩
private lemma w0f {K F : Type*} [Field K] [Field F] [Algebra K F] {S : Set (F ≃ₐ[K] F)}
    {x : F} (h : ∀ g ∈ S, g x = x) : x ∈ fixedField (Subgroup.closure S) := fun ⟨_, hg⟩ =>
  Subgroup.closure_induction h rfl (fun f _ _ _ hf hg => (congrArg f hg).trans hf)
    (fun (f : F ≃ₐ[K] F) _ hf => f.injective ((f.apply_symm_apply x).trans hf.symm)) hg
private lemma x3a {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {S : Set Ω}
    {f g : adjoin K S ≃ₐ[K] adjoin K S}
    (h : ∀ x (hx : x ∈ S), f ⟨x, subset_adjoin K S hx⟩ = g ⟨x, subset_adjoin K S hx⟩) : f = g :=
  AlgEquiv.ext (AlgHom.congr_fun (adjoin_algHom_ext K (φ₁ := f.toAlgHom) (φ₂ := g.toAlgHom) h))
private lemma x1b {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω]
    {L E : IntermediateField K Ω} (hLE : L ≤ E) {g : E ≃ₐ[K] E} {σ : L ≃ₐ[K] L}
    (h1 : ∀ x, g (inclusion hLE x) = inclusion hLE (σ x)) :
    ∀ j x, (g ^ j) (inclusion hLE x) = inclusion hLE ((σ ^ j) x)
  | 0, _ => rfl
  | j + 1, x => by
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, x1b hLE h1 j x, h1]
private lemma w20 {p : ℕ} (hp : p.Prime) {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] {S T : Set Ω} [FiniteDimensional K (adjoin K S)] {β : adjoin K S}
    (hβ : ∀ y : adjoin K S, y ^ p ≠ β) {γ : Ω} (hγp : γ ^ p = (β : Ω)) (hT : T = S ∪ {γ}) :
    let L := adjoin K S; let E := adjoin K T
    ∃ (_ : FiniteDimensional K E), finrank K E = finrank K L * p ∧
      ∀ {hLE : L ≤ E} (ρ : L ≃ₐ[K] L) (c : E), (c : Ω) ^ p = (ρ β : Ω) →
        ∃ ρE : E ≃ₐ[K] E, (∀ s, ρE (inclusion hLE s) = inclusion hLE (ρ s)) ∧
          ρE ⟨γ, subset_adjoin K T (hT ▸ .inr rfl)⟩ = c := by
  intro L E; have hm := monic_X_pow_sub_C β hp.ne_zero
  have hr : aeval γ (X ^ p - C β : L[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hγp, sub_eq_zero]; rfl
  have hi : IsIntegral L γ := ⟨_, hm, hr⟩; have hmp := (minpoly.eq_of_irreducible_of_monic
    (X_pow_sub_C_irreducible_of_prime hp hβ) hr hm).symm
  let E' := adjoin L ({γ} : Set Ω)
  have hEr : E'.restrictScalars K = E := by rw [adjoin_adjoin_left, ← hT]
  have : FiniteDimensional L E' := adjoin.finiteDimensional hi
  have : FiniteDimensional K E' := Module.Finite.trans L E'
  have : FiniteDimensional K E := hEr ▸ (inferInstance : FiniteDimensional K E')
  have := Module.Free.of_divisionRing K L; have := Module.Free.of_divisionRing L E'
  have := Module.Free.of_divisionRing K E'; have := Module.Free.of_divisionRing K E
  refine ⟨‹_›, by rw [← hEr]; change finrank K E' = _
                  rw [← finrank_mul_finrank K L E', adjoin.finrank hi, hmp, natDegree_X_pow_sub_C],
    fun {hLE} ρ c hcp => ?_⟩
  let iL := (inclusion hLE).comp ρ.toAlgHom; let e1 := (adjoinRootEquivAdjoin L hi).symm
  have hev : eval₂ iL c (minpoly L γ) = 0 := by
    rw [hmp, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]; exact Subtype.ext (sub_eq_zero.mpr hcp)
  obtain ⟨φ, hφs, hφg⟩ : ∃ φ : E →ₐ[K] E, (∀ s, φ (inclusion hLE s) = iL s) ∧
      φ ⟨γ, subset_adjoin K T (hT ▸ .inr rfl)⟩ = c :=
    ⟨(AdjoinRoot.liftAlgHom _ iL c hev).comp
      ((e1.restrictScalars K).toAlgHom.comp (inclusion hEr.ge)),
     fun s => (congrArg _ (e1.commutes s)).trans (AdjoinRoot.liftAlgHom_of _ iL c hev s),
     (congrArg _ (adjoinRootEquivAdjoin_symm_apply_gen L hi)).trans
       (AdjoinRoot.liftAlgHom_root _ iL c hev)⟩
  exact ⟨AlgEquiv.ofBijective φ
    ⟨φ.injective, LinearMap.surjective_of_injective (f := φ.toLinearMap) φ.injective⟩, hφs, hφg⟩
private lemma q21 {p : ℕ} (hp : p.Prime) {K Ω : Type*} [Field K]
    [Field Ω] [Algebra K Ω] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a : K}
    (ha : ∀ y : K, y ^ p ≠ a) {w : Ω} (hw : w ^ p = algebraMap K Ω a) :
    let L := IntermediateField.adjoin K ({w} : Set Ω)
    Module.finrank K L = p ∧ Normal K L ∧
      ∃ σ : (L ≃ₐ[K] L), σ ⟨w, IntermediateField.mem_adjoin_simple_self K w⟩ =
        ⟨algebraMap K Ω ζ * w,
          mul_mem (L.algebraMap_mem ζ) (IntermediateField.mem_adjoin_simple_self K w)⟩ ∧
        ∀ k : ℕ, (σ ^ k) ⟨w, IntermediateField.mem_adjoin_simple_self K w⟩ =
          ⟨algebraMap K Ω (ζ ^ k) * w,
            mul_mem (L.algebraMap_mem (ζ ^ k)) (IntermediateField.mem_adjoin_simple_self K w)⟩ := by
  classical intro L; have hB : adjoin K (∅ : Set Ω) = ⊥ := adjoin_empty K Ω
  let eB := (botEquiv K Ω).toLinearEquiv
  have : FiniteDimensional K (adjoin K (∅ : Set Ω)) := hB.symm ▸ .equiv eB.symm
  obtain ⟨_, hd, hlift⟩ := w20 hp (S := ∅) (β := algebraMap K _ a) (fun y hy => by
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (by rw [← hB]; exact y.2 : (y : Ω) ∈ ⊥)
    exact ha c ((algebraMap K Ω).injective (by
      rw [map_pow, hc]; exact congrArg Subtype.val hy))) hw (Set.empty_union _).symm
  have hd' : finrank K L = p := hd.trans (by rw [hB, eB.finrank_eq, Module.finrank_self, one_mul])
  let wL : L := ⟨w, mem_adjoin_simple_self K w⟩; have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨σ, _, hσw⟩ := hlift (hLE := adjoin.mono K _ _ (Set.empty_subset _)) .refl (ζ • wL)
    (by change (ζ • w) ^ p = _; rw [w1c, hζ.pow_eq_one, one_smul, hw]; rfl)
  change σ wL = ζ • wL at hσw
  have hw0 := q2d hp.ne_zero (q11 hp.ne_zero ha) (Subtype.ext hw : wL ^ p = _)
  have hle : p ≤ Fintype.card (L ≃ₐ[K] L) := by
    simpa using Fintype.card_le_of_injective (fun j : ZMod p => σ ^ j.val) fun i j h =>
      w05 hζ hw0 (by simpa only [pr_12 hσw] using congrArg (· wL) h)
  exact ⟨hd', (IsGalois.of_card_aut_eq_finrank K L (Nat.card_eq_fintype_card.trans
    (((hd' ▸ AlgEquiv.card_le).antisymm hle).trans hd'.symm))).to_normal, σ,
    by rw [hσw, Algebra.smul_def]; rfl, fun k => by rw [pr_12 hσw, Algebra.smul_def]; rfl⟩
private lemma x04 {p : ℕ} [hp : Fact p.Prime] {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a : K} (ha : ∀ y : K, y ^ p ≠ a)
    {u : Ω} (hu : u ^ p = algebraMap K Ω a) :
    let L1 := adjoin K ({u} : Set Ω)
    finrank K L1 = p ∧ Normal K L1 ∧ ∃ σ1 : L1 ≃ₐ[K] L1,
      σ1 ⟨u, mem_adjoin_simple_self K u⟩ = ζ • ⟨u, mem_adjoin_simple_self K u⟩ ∧
      σ1 ^ p = 1 ∧ (∀ τ : L1 ≃ₐ[K] L1, ∃ j < p, σ1 ^ j = τ) ∧
      ∀ α : L1, algebraMap K L1 (Algebra.norm K α) = ∏ j ∈ range p, (σ1 ^ j) α := by
  classical intro L1; obtain ⟨hd, hn1, σ1, hσu', _⟩ := q21 hp.out hζ ha hu
  have : FiniteDimensional K L1 := finite_of_finrank_pos (hd ▸ hp.out.pos)
  have : IsGalois K L1 := IsGalois.mk; let u1 : L1 := ⟨u, mem_adjoin_simple_self K u⟩
  have hσu : σ1 u1 = ζ • u1 := hσu'.trans (Algebra.smul_def ζ u1).symm
  have hu1 := q2d hp.out.ne_zero (q11 hp.out.ne_zero ha)
    (Subtype.ext hu : u1 ^ p = algebraMap K L1 a)
  have hbij : Function.Bijective (fun j : Fin p => σ1 ^ j.1) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => Fin.ext <| hζ.pow_inj i.2 j.2 <|
      (algebraMap K L1).injective <| mul_right_cancel₀ hu1 (by
        have e := congrArg (· u1) h
        rwa [pr_12 hσu, pr_12 hσu, Algebra.smul_def, Algebra.smul_def] at e),
      by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hd]⟩
  refine ⟨hd, hn1, σ1, hσu, x3a fun _ hx => by
      rcases Set.mem_singleton_iff.mp hx with rfl
      change (σ1 ^ p) u1 = u1; rw [pr_12 hσu, hζ.pow_eq_one, one_smul],
    fun τ => let ⟨j, hj⟩ := hbij.2 τ; ⟨j.1, j.2, hj⟩, fun α => ?_⟩
  rw [Algebra.norm_eq_prod_automorphisms, ← (Equiv.ofBijective _ hbij).prod_comp]
  exact Fin.prod_univ_eq_prod_range (fun j => (σ1 ^ j) α) p
private lemma x95 {p : ℕ} [NeZero p] {G : Type*} [Group G] {σ τ z : G}
    (hσ : σ ^ p = 1) (hτ : τ ^ p = 1) (hz : z ^ p = 1)
    (hzσ : Commute z σ) (hzτ : Commute z τ) (hτσ : τ * σ = σ * τ * z) :
    ∃ ϕ : HeisenbergFp p →* G, ∀ x, ϕ x = σ ^ x.2.1.val * τ ^ x.1.val * z ^ x.2.2.val := by
  have h1 n : τ * σ ^ n = σ ^ n * τ * z ^ n := by
    induction n with
    | zero => simp only [pow_zero, mul_one, one_mul]
    | succ n ih => rw [pow_succ σ, pow_succ' z, ← mul_assoc, ih, mul_assoc, (hzσ.pow_left n).eq,
        ← mul_assoc (σ ^ n * τ), mul_assoc (σ ^ n), hτσ]; simp only [mul_assoc]
  have hcp m n : τ ^ m * σ ^ n = σ ^ n * τ ^ m * z ^ (m * n) := by
    induction m with
    | zero => simp only [pow_zero, one_mul, mul_one, zero_mul]
    | succ m ih => rw [pow_succ τ, mul_assoc, h1, ← mul_assoc (τ ^ m), ← mul_assoc (τ ^ m), ih,
        mul_assoc (σ ^ n * τ ^ m), (hzτ.pow_left _).eq, add_mul, one_mul, pow_add]
                   simp only [mul_assoc]
  refine ⟨⟨⟨fun x => σ ^ x.2.1.val * τ ^ x.1.val * z ^ x.2.2.val, by
    simp only [show (1 : HeisenbergFp p) = (0, 0, 0) from rfl, ZMod.val_zero, pow_zero,
        mul_one]⟩, fun x y => ?_⟩, fun _ => rfl⟩
  let a2 := y.2.1.val; let b1 := x.1.val; let b2 := y.1.val; let c1 := x.2.2.val
  change σ ^ (x.2.1 + y.2.1).val * τ ^ (x.1 + y.1).val * z ^ (x.2.2 + y.2.2 + x.1 * y.2.1).val = _
  rw [q20 hσ, q20 hτ, add_comm (x.2.2 + y.2.2), q20 hz, q20 hz,
    show z ^ (x.1 * y.2.1).val = z ^ (b1 * a2) by
      rw [← x1a hz (b1 * a2), Nat.cast_mul, x.1.natCast_zmod_val, y.2.1.natCast_zmod_val]]
  simp only [mul_assoc]; congr 1
  rw [← mul_assoc (z ^ c1) (σ ^ a2), ((hzσ.pow_left _).pow_right _).eq, mul_assoc (σ ^ a2),
    ← mul_assoc (z ^ c1) (τ ^ b2), ((hzτ.pow_left _).pow_right _).eq, mul_assoc (τ ^ b2),
    ← mul_assoc (τ ^ b1) (σ ^ a2), hcp]; simp only [mul_assoc]
  rw [← mul_assoc (z ^ (b1 * a2)) (τ ^ b2), ((hzτ.pow_left _).pow_right _).eq, mul_assoc (τ ^ b2)]
private lemma x97 {p : ℕ} [hp : Fact p.Prime] {K Ω : Type*} [Field K] [CharZero K]
    [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a b : K}
    (ha : ∀ y : K, y ^ p ≠ a) (hba : ∀ (r : ℕ) (y : K), y ^ p ≠ a ^ r * b) {u w : Ω}
    (hu : u ^ p = algebraMap K Ω a) (hw : w ^ p = algebraMap K Ω b)
    (α : adjoin K ({u} : Set Ω)) (hα0 : α ≠ 0) (hnα : Algebra.norm K α = b) :
    let L12 := adjoin K ({u, w} : Set Ω)
    ∃ E : IntermediateField K Ω,
      L12 ≤ E ∧ FiniteDimensional K E ∧ Normal K E ∧ ∃ ψ : (E ≃ₐ[K] E) ≃* HeisenbergFp p, ∀ τ,
        (∀ x : E, (x : Ω) ∈ L12 → τ x = x) ↔ ψ τ ∈ heisenbergCenter p := by
  classical
  let L1 := adjoin K ({u} : Set Ω); have : NeZero p := ⟨hp.out.ne_zero⟩
  have hb0 := q11 hp.out.ne_zero fun y hy => hba 0 y (by rwa [pow_zero, one_mul])
  have hu0 := q2d hp.out.ne_zero (q11 hp.out.ne_zero ha) hu
  have hw0 := q2d hp.out.ne_zero hb0 hw
  obtain ⟨hd1, _, σ1, hσ1u, hσ1p, hσ1s, hnorm⟩ := x04 hζ ha hu
  have : FiniteDimensional K L1 := finite_of_finrank_pos (hd1 ▸ hp.out.pos)
  have : IsGalois K L1 := IsGalois.mk; let u1 : L1 := ⟨u, mem_adjoin_simple_self K u⟩
  have hb_np (y : L1) (hy : y ^ p = algebraMap K L1 b) : False := by
    obtain ⟨c, hc⟩ := q1d hζ (q2d hp.out.ne_zero hb0 hy)
      (by rw [← map_pow, hy, σ1.commutes] : σ1 y ^ p = y ^ p)
    let r := (-c).val; have hfix : σ1 (y * u1 ^ r) = y * u1 ^ r := by
      rw [map_mul, map_pow, hc, hσ1u, w1c, smul_mul_assoc, mul_smul_comm, smul_smul,
        ← pow_add, ← x1a hζ.pow_eq_one, show ((c.val + r : ℕ) : ZMod p) = 0 by
          rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel],
        ZMod.val_zero, pow_zero, one_smul]
    have hf : y * u1 ^ r ∈ (⊥ : IntermediateField K L1) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, fixingSubgroup_bot]
      exact fun ⟨τ, _⟩ => let ⟨j, _, hj⟩ := hσ1s τ; hj ▸ pr_03 hfix j
    obtain ⟨d, hd⟩ := mem_bot.mp hf; exact hba r d <| (algebraMap K L1).injective <| by
      rw [map_pow, hd, mul_pow, hy, ← pow_mul, mul_comm r, pow_mul,
        show u1 ^ p = algebraMap K L1 a from Subtype.ext hu, map_mul, map_pow, mul_comm]
  intro L12; obtain ⟨_, hd12, hlift12⟩ := w20 hp.out (S := {u}) hb_np hw
    Set.singleton_union.symm
  have hL1 : L1 ≤ L12 := adjoin.mono K _ _ (Set.singleton_subset_iff.mpr (.inl rfl))
  let i1 := inclusion hL1; let w12 : L12 := ⟨w, subset_adjoin K _ (.inr rfl)⟩
  obtain ⟨σ12, hσ12L, hσ12w⟩ := hlift12 (hLE := hL1) σ1 w12 (by rw [σ1.commutes]; exact hw)
  obtain ⟨τ12, hτ12L, hτ12w⟩ := hlift12 (hLE := hL1) .refl (ζ • w12) (by
    change (ζ • w) ^ p = _; rw [w1c, hζ.pow_eq_one, one_smul, hw]; rfl)
  change ∀ s, σ12 (i1 s) = i1 (σ1 s) at hσ12L; change ∀ s, τ12 (i1 s) = i1 s at hτ12L
  change σ12 w12 = w12 at hσ12w; change τ12 w12 = ζ • w12 at hτ12w
  have hc12 : σ12 * τ12 = τ12 * σ12 := x3a (by
    rintro _ (rfl | rfl)
    · change σ12 (τ12 (i1 u1)) = τ12 (σ12 (i1 u1)); rw [hτ12L, hσ12L, hτ12L]
    · change σ12 (τ12 w12) = τ12 (σ12 w12); rw [hσ12w, hτ12w, q10, hσ12w])
  obtain ⟨β, hβ0, hσβ⟩ : ∃ β : L1, β ≠ 0 ∧ σ1 β⁻¹ = β⁻¹ * algebraMap K L1 b * (α⁻¹) ^ p := by
    let β : L1 := ∏ j ∈ range p, (σ1 ^ j) α ^ j
    refine ⟨β, prod_ne_zero_iff.mpr fun j _ =>
      pow_ne_zero j ((map_ne_zero_iff _ (σ1 ^ j).injective).mpr hα0), ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero
    have hmul : σ1 β * algebraMap K L1 b = β * α ^ p := by
      rw [← hnα, hnorm α]; simp only [β, map_prod, map_pow, ← AlgEquiv.mul_apply, ← pow_succ']
      rw [hm, prod_range_succ, (hm ▸ hσ1p : σ1 ^ m.succ = 1), AlgEquiv.one_apply,
        prod_range_succ' (fun j => (σ1 ^ j) α), prod_range_succ' (fun j => (σ1 ^ j) α ^ j)]
      simp only [pow_zero, AlgEquiv.one_apply, mul_one]
      rw [mul_mul_mul_comm, ← prod_mul_distrib]; simp only [← pow_succ]
    have : algebraMap K L1 b ≠ 0 := (map_ne_zero_iff _ (algebraMap K L1).injective).mpr hb0
    rw [map_inv₀, show σ1 β = β * (algebraMap K L1 b)⁻¹ * α ^ p from
      mul_right_cancel₀ this (hmul.trans (by rw [mul_right_comm, inv_mul_cancel_right₀ this])),
      mul_inv, mul_inv, inv_inv, inv_pow]
  obtain ⟨γ, hγp⟩ := IsAlgClosed.exists_pow_nat_eq (i1 β⁻¹ : Ω) hp.out.pos
  have hb0' : (i1 β⁻¹ : Ω) ≠ 0 := fun h => inv_ne_zero hβ0 (Subtype.ext h)
  have hγ0 : γ ≠ 0 := fun h => hb0' (hγp ▸ h.symm ▸ zero_pow hp.out.ne_zero)
  have hβ_np (y : L12) (hy : y ^ p = i1 β⁻¹) : False := by
    have hy0 : y ≠ 0 := fun h => hb0' (by rw [← hy, h]; exact zero_pow hp.out.ne_zero)
    have hb1 : y * w12 * (i1 α)⁻¹ ≠ 0 := mul_ne_zero
      (mul_ne_zero hy0 fun h => hw0 (congrArg Subtype.val h))
      (inv_ne_zero ((map_ne_zero_iff i1 i1.injective).mpr hα0))
    obtain ⟨r, hr⟩ := q1d hζ hb1 (show σ12 y ^ p = _ by
      rw [← map_pow, hy, hσ12L, hσβ, map_mul, map_mul, ← hy, map_pow, map_inv₀, mul_pow, mul_pow,
        show w12 ^ p = i1 (algebraMap K L1 b) from Subtype.ext hw])
    obtain ⟨t, ht⟩ := q1d hζ hy0 (by rw [← map_pow, hy, hτ12L] : τ12 y ^ p = y ^ p)
    have hne : σ12 (τ12 y) ≠ 0 := by
      rw [ht, q10, hr, smul_smul, ← pow_add]
      exact smul_ne_zero (pow_ne_zero _ (hζ.ne_zero hp.out.ne_zero)) hb1
    have he : σ12 (τ12 y) = algebraMap K L12 ζ * σ12 (τ12 y) := (AlgEquiv.ext_iff.mp hc12 y).trans
      (by rw [← Algebra.smul_def]; change τ12 (σ12 y) = ζ • σ12 (τ12 y)
          simp only [hr, ht, q10, map_mul, map_inv₀, hτ12w, hτ12L, smul_mul_assoc,
            mul_smul_comm, smul_smul]; congr 1; ring)
    exact hζ.ne_one hp.out.one_lt ((algebraMap K L12).injective
      (mul_right_cancel₀ hne (he.symm.trans (by rw [map_one, one_mul]))))
  obtain ⟨hEf, hdE, hliftE⟩ := w20 hp.out hβ_np hγp Set.union_singleton.symm
  let E := adjoin K (insert γ {u, w} : Set Ω)
  have hLE : L12 ≤ E := adjoin.mono K _ _ (Set.subset_insert _ _)
  let i2 := inclusion hLE; let γE : E := ⟨γ, subset_adjoin K _ (.inl rfl)⟩
  let uE := i2 (i1 u1); let wE := i2 w12
  have hEd : finrank K E = p ^ 3 := by rw [hdE, hd12, hd1, pow_succ, pow_succ, pow_one]
  obtain ⟨σE, hσE, hσγ⟩ := hliftE (hLE := hLE) σ12 (γE * wE * (i2 (i1 α))⁻¹) (by
    change (γ * w * (α : Ω)⁻¹) ^ p = _; rw [hσ12L, mul_pow, mul_pow, hγp, hw]
    exact (congrArg Subtype.val hσβ).symm)
  obtain ⟨τE, hτE, hτγ⟩ := hliftE (hLE := hLE) τ12 γE (by rw [hτ12L]; exact hγp)
  obtain ⟨zE, hzE, hzγ⟩ := hliftE (hLE := hLE) .refl (ζ • γE) (by
    change (ζ • γ) ^ p = _; rw [w1c, hζ.pow_eq_one, one_smul, hγp]; rfl)
  change ∀ s, σE (i2 s) = i2 (σ12 s) at hσE; change ∀ s, τE (i2 s) = i2 (τ12 s) at hτE
  change ∀ s, zE (i2 s) = i2 s at hzE
  change σE γE = _ at hσγ; change τE γE = _ at hτγ; change zE γE = _ at hzγ
  have hext {f g : E ≃ₐ[K] E} (h1 : f uE = g uE) (h2 : f wE = g wE) (h3 : f γE = g γE) : f = g :=
    x3a (by rintro _ (rfl | rfl | rfl); exacts [h3, h1, h2])
  have hσu : σE uE = ζ • uE := by rw [hσE, hσ12L, hσ1u, q10, q10]
  have hσw : σE wE = wE := by rw [hσE, hσ12w]
  have hτu : τE uE = uE := by rw [hτE, hτ12L]
  have hτw : τE wE = ζ • wE := by rw [hτE, hτ12w, q10]
  have hzu : zE uE = uE := hzE _; have hzw : zE wE = wE := hzE _
  have hsp {g : E ≃ₐ[K] E} {x} (h : g x = ζ • x) : (g ^ p) x = x := by
    rw [pr_12 h p, hζ.pow_eq_one, one_smul]
  have h2 (f g : E ≃ₐ[K] E) (x) : (f * g) x = f (g x) := rfl
  have hzσ : Commute zE σE := hext (by simp only [h2, hσu, hzu, q10])
    (by simp only [h2, hσw, hzw])
    (by simp only [h2, hσγ, hzγ, hzw, hzE, q10, map_mul, map_inv₀, smul_mul_assoc])
  have hzτ : Commute zE τE := hext (by simp only [h2, hτu, hzu])
    (by simp only [h2, hτw, hzw, q10]) (by simp only [h2, hτγ, hzγ, q10])
  have hτσ : τE * σE = σE * τE * zE := hext (by simp only [h2, hσu, hτu, hzu, q10])
    (by simp only [h2, hσw, hτw, hzw, q10]) (by
      simp only [h2, hσγ, hzγ, hτγ, hτw, hτE, hτ12L, q10, map_mul, map_inv₀, mul_smul_comm,
        smul_mul_assoc])
  have hzp : zE ^ p = 1 := hext (pr_03 hzu p) (pr_03 hzw p) (hsp hzγ)
  have hτp : τE ^ p = 1 := hext (pr_03 hτu p) (hsp hτw) (pr_03 hτγ p)
  have hσp : σE ^ p = 1 := hext (hsp hσu) (pr_03 hσw p) <| by
    have hk k : (σE ^ k) γE = γE * wE ^ k * (∏ j ∈ range k, (σE ^ j) (i2 (i1 α)))⁻¹ := by
        induction k with
        | zero => change γE = _; rw [pow_zero, prod_range_zero, inv_one, mul_one, mul_one]
        | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hσγ, map_mul, map_mul, map_inv₀,
            pr_03 hσw, ih, prod_range_succ, pow_succ, mul_inv_rev]; ring
    have hL j : (σE ^ j) (i2 (i1 α)) = i2 (i1 ((σ1 ^ j) α)) :=
      (x1b hLE hσE j _).trans (congrArg i2 (x1b hL1 hσ12L j α))
    change (σE ^ p) γE = γE; rw [hk p, show ∏ j ∈ range p, (σE ^ j) (i2 (i1 α)) = wE ^ p by
      simp_rw [hL, ← map_prod, ← hnorm, hnα]; exact Subtype.ext hw.symm,
      mul_inv_cancel_right₀ (pow_ne_zero p fun h => hw0 (congrArg Subtype.val h))]
  obtain ⟨ϕ, hϕ⟩ := x95 hσp hτp hzp hzσ hzτ hτσ
  have hact x : ϕ x uE = ζ ^ x.2.1.val • uE ∧ ϕ x wE = ζ ^ x.1.val • wE :=
    ⟨by simp only [hϕ, h2, pr_03 hzu, pr_03 hτu, pr_12 hσu],
     by simp only [hϕ, h2, pr_03 hzw, pr_12 hτw, q10, pr_03 hσw]⟩
  have huE : uE ≠ 0 := (hu0 <| congrArg (·.1) ·); have hwE : wE ≠ 0 := (hw0 <| congrArg (·.1) ·)
  have hinj : Function.Injective ϕ := fun x y h => eq_of_mul_inv_eq_one <| by
    set d := x * y⁻¹; have h1 : ϕ d = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    obtain ⟨hu1, hw1⟩ := hact d; rw [h1, AlgEquiv.one_apply] at hu1 hw1
    have hd1 := q0e hζ hwE hw1.symm; have hd2 := q0e hζ huE hu1.symm
    exact pr_00 hd1 hd2 (q0e hζ (fun h0 => hγ0 (congrArg Subtype.val h0))
      ((pr_12 hzγ _).symm.trans (by
        simpa only [hϕ, hd1, hd2, ZMod.val_zero, pow_zero, mul_one, one_mul, AlgEquiv.one_apply]
          using congrArg (· γE) h1)))
  let _ : Fintype (HeisenbergFp p) := inferInstanceAs (Fintype (ZMod p × ZMod p × ZMod p))
  have hc := Nat.card_eq_fintype_card.symm.trans (pr_06 p)
  have hce := (Fintype.card_le_of_injective ϕ hinj).antisymm (hc ▸ hEd ▸ AlgEquiv.card_le)
  have := Module.Free.of_divisionRing K E
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (E ≃ₐ[K] E) ≃* HeisenbergFp p, ∀ x, ψ.symm x = ϕ x :=
    ⟨(MulEquiv.ofBijective ϕ
      ((Fintype.bijective_iff_injective_and_card ϕ).mpr ⟨hinj, hce⟩)).symm, fun _ => rfl⟩
  refine ⟨E, hLE, hEf, (IsGalois.of_card_aut_eq_finrank K E
    (by rw [Nat.card_eq_fintype_card, ← hce, hc, hEd])).to_normal, ψ, fun τ => ?_⟩
  obtain ⟨x, rfl⟩ := ψ.symm.surjective τ; rw [ψ.apply_symm_apply, hψ]
  exact ⟨fun hf => ⟨q0e hζ hwE ((hact x).2.symm.trans (hf wE w12.2)),
      q0e hζ huE ((hact x).1.symm.trans (hf uE (i1 u1).2))⟩, fun ⟨h1, h2⟩ s hs => by
      simp only [hϕ, h1, h2, ZMod.val_zero, pow_zero, mul_one, one_mul]
      exact pr_03 (hzE ⟨s.1, hs⟩) _⟩

private lemma x96 {p : ℕ} [hp : Fact p.Prime] (hodd : Odd p) {K Ω : Type*} [Field K]
    [CharZero K] [Field Ω] [Algebra K Ω] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a b : K}
    (ha : ∀ y : K, y ^ p ≠ a) (hba : ∀ (r : ℕ) (y : K), y ^ p ≠ a ^ r * b) {u w : Ω}
    (hu : u ^ p = algebraMap K Ω a) (hw : w ^ p = algebraMap K Ω b)
    (E : IntermediateField K Ω) (hLE : adjoin K ({u, w} : Set Ω) ≤ E)
    [FiniteDimensional K E] [Normal K E] (ψ : (E ≃ₐ[K] E) ≃* HeisenbergFp p)
    (hψc : ∀ τ : E ≃ₐ[K] E,
      (∀ x : E, (x : Ω) ∈ adjoin K ({u, w} : Set Ω) → τ x = x) ↔ ψ τ ∈ heisenbergCenter p) :
    ∃ α : adjoin K ({u} : Set Ω), α ≠ 0 ∧ Algebra.norm K α = b := by
  classical
  have hb0 := q11 hp.out.ne_zero fun y hy => hba 0 y (by rwa [pow_zero, one_mul])
  let L1 := adjoin K ({u} : Set Ω)
  have : NeZero p := ⟨hp.out.ne_zero⟩; have : IsGalois K E := IsGalois.mk
  obtain ⟨hd1, _, σ1, hσ1u, _, _, hnorm⟩ := x04 hζ ha hu
  have hu12 := subset_adjoin K ({u, w} : Set Ω) (.inl rfl)
  have hw12 := subset_adjoin K ({u, w} : Set Ω) (.inr rfl)
  let uE : E := ⟨u, hLE hu12⟩; let wE : E := ⟨w, hLE hw12⟩
  have hu0 := q2d hp.out.ne_zero (q11 hp.out.ne_zero ha)
    (Subtype.ext hu : uE ^ p = _)
  have hw0 := q2d hp.out.ne_zero hb0 (Subtype.ext hw : wE ^ p = _)
  obtain ⟨χu, hχu⟩ := x1d hζ hu0 (Subtype.ext hu : uE ^ p = _)
  obtain ⟨χw, hχw⟩ := x1d hζ hw0 (Subtype.ext hw : wE ^ p = _)
  let φ := AddMonoidHom.prod χu χw; let mkH (r s t : ZMod p) : HeisenbergFp p := (r, s, t)
  have hsc t : ψ (ψ.symm (mkH 0 0 t)) ∈ heisenbergCenter p := by
    rw [ψ.apply_symm_apply]; exact ⟨rfl, rfl⟩
  have hker g : φ (.ofMul g) = 0 ↔ ψ g ∈ heisenbergCenter p := (Prod.ext_iff.trans
    ⟨fun ⟨h1, h2⟩ x hx => by
      obtain ⟨y, hy, e⟩ := (show adjoin K ({u, w} : Set Ω) ≤
          (fixedField (closure ({g} : Set _))).map E.val from adjoin_le_iff.mpr (by
        rintro _ (rfl | rfl)
        exacts [⟨uE, w0f (by rintro _ h; rw [Set.mem_singleton_iff.mp h, hχu g,
            show χu _ = 0 from h1, ZMod.val_zero, pow_zero, one_smul]), rfl⟩,
          ⟨wE, w0f (by rintro _ h; rw [Set.mem_singleton_iff.mp h, hχw g,
            show χw _ = 0 from h2, ZMod.val_zero, pow_zero, one_smul]), rfl⟩])) hx
      exact Subtype.ext e ▸ hy ⟨g, subset_closure rfl⟩,
     fun hf => ⟨q0e hζ hu0 ((hχu g).symm.trans (hf uE hu12)),
       q0e hζ hw0 ((hχw g).symm.trans (hf wE hw12))⟩⟩).trans (hψc g)
  let lin := (AddMonoidHom.mk' (fun x : ZMod p × ZMod p => φ (.ofMul (ψ.symm (mkH x.1 x.2 0))))
    fun x y => by
      rw [show mkH (x + y).1 (x + y).2 0 = mkH x.1 x.2 0 * mkH y.1 y.2 0 * mkH 0 0 (-(x.1 * y.2))
          from pr_00 (add_zero _).symm (add_zero _).symm
            (by change (0 : ZMod p) = 0 + 0 + _ + -_ + _ * 0; ring), ψ.symm.map_mul,
        ψ.symm.map_mul, ofMul_mul, ofMul_mul, map_add, map_add,
        (hker (ψ.symm (mkH 0 0 _))).mpr (hsc _), add_zero]).toZModLinearMap p
  have hls : Function.Surjective lin := _root_.Finite.injective_iff_surjective.mp fun x y h => by
    have hc := (hker _).mp (show lin (x - y) = 0 by rw [map_sub, h, sub_self])
    rw [ψ.apply_symm_apply] at hc; exact sub_eq_zero.mp (Prod.ext hc.1 hc.2)
  obtain ⟨⟨a1, b1⟩, hv1⟩ := hls (1, 0); obtain ⟨⟨a2, b2⟩, hv2⟩ := hls (0, 1)
  let δ := a1 * b2 - b1 * a2; have hδ : δ ≠ 0 := fun hd => zero_ne_one (α := ZMod p) <| by
    have h0 (r s) (e1 : r * a1 = s * a2) (e2 : r * b1 = s * b2) : r = 0 := by
      have := congrArg lin (Prod.ext e1 e2 : r • (a1, b1) = s • (a2, b2))
      rw [map_smul, map_smul, hv1, hv2] at this; simpa only [smul_eq_mul, mul_one, mul_zero]
          using (Prod.mk.inj this).1
    have hd' := sub_eq_zero.mp hd
    rw [show (a2, b2) = 0 from Prod.ext (h0 a2 a1 (mul_comm _ _) (by rw [mul_comm a2, hd'.symm]))
      (h0 b2 b1 (by rw [mul_comm b2, hd']) (mul_comm _ _)), map_zero] at hv2
    exact (Prod.mk.inj hv2).2
  let sh := ψ.symm (mkH a1 b1 0); let th := ψ.symm (mkH a2 b2 0); let zh := ψ.symm (mkH 0 0 δ)
  have hexp (g : E ≃ₐ[K] E) : g ^ p = 1 :=
    ψ.injective (by rw [map_pow, map_one, hFp_p p hodd])
  have hzc' (g) : Commute zh g := ψ.injective <| by
    simpa only [map_mul] using (mem_center_iff.mp (pr_07 p (hsc δ)) (ψ g)).symm
  have hst : sh * th = th * sh * zh := ψ.injective <| by
    simp only [sh, th, zh, map_mul, ψ.apply_symm_apply]
    have h1 (x y : ZMod p) : x + y = y + x + 0 := by ring
    exact pr_00 (h1 _ _) (h1 _ _) (by change (0 : ZMod p) + 0 + _ = 0 + 0 + _ + δ + _; ring)
  have hzf := (hψc zh).mpr (hsc δ); obtain ⟨hv1u : χu _ = 1, hv1w : χw _ = 0⟩ := Prod.mk.inj hv1
  obtain ⟨hv2u : χu _ = 0, hv2w : χw _ = 1⟩ := Prod.mk.inj hv2
  have hsu : sh uE = ζ • uE := by rw [hχu, hv1u, ZMod.val_one p, pow_one]
  have hsw : sh wE = wE := by rw [hχw, hv1w, ZMod.val_zero, pow_zero, one_smul]
  have htu : th uE = uE := by rw [hχu, hv2u, ZMod.val_zero, pow_zero, one_smul]
  have htw : th wE = ζ • wE := by rw [hχw, hv2w, ZMod.val_one p, pow_one]
  let Ft := fixedField (zpowers th); have hnot : ¬ ∀ y : Ft, zh y.1 = y.1 := fun hall => by
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp
      (by rw [← fixingSubgroup_fixedField (zpowers th)]; exact fun y => hall y : zh ∈ _)
    have h0 : χw (.ofMul (th ^ n)) = 0 := (Prod.mk.inj (hn ▸ (hker zh).mpr (hsc δ))).2
    rw [ofMul_zpow, map_zsmul, hv2w, zsmul_one] at h0
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp h0
    rw [zpow_mul, zpow_natCast, hexp th, one_zpow] at hn
    exact hδ (congrArg (·.2.2) ((ψ.apply_symm_apply (0, 0, δ)).symm.trans
      (by change ψ zh = 1; rw [← hn, map_one])))
  let ch (j : ZMod p) : Ft →* E := (zh ^ j.val).toMonoidHom.comp Ft.val.toMonoidHom
  have hci : Function.Injective ch := fun i j h => by_contra fun hne => hnot fun y => by
    have hd : (zh ^ (i - j).val) y.1 = y.1 := (zh ^ j.val).injective <| by
      rw [← AlgEquiv.mul_apply, ← q20 (hexp zh), add_sub_cancel]
      exact DFunLike.congr_fun h y
    have hf := pr_03 hd (i - j)⁻¹.val
    rwa [← pow_mul, ← x1a (hexp zh), Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, mul_inv_cancel₀ (sub_ne_zero.mpr hne), ZMod.val_one p, pow_one] at hf
  obtain ⟨y, hγ0⟩ : ∃ y : Ft, ∑ j : ZMod p, (ζ⁻¹ ^ j.val) • (zh ^ j.val) y.1 ≠ 0 :=
    by_contra fun ha => one_ne_zero (α := E) <| by
      simpa using Fintype.linearIndependent_iff.mp ((linearIndependent_monoidHom Ft E).comp ch hci)
        (fun j => algebraMap K E (ζ⁻¹ ^ j.val))
        (funext fun y => by_contra fun h => ha ⟨y, by simpa [ch, Algebra.smul_def] using h⟩) 0
  set γ : E := ∑ j : ZMod p, (ζ⁻¹ ^ j.val) • (zh ^ j.val) y.1; have hγt : th γ = γ := by
    simp only [γ, map_sum, q10]; refine sum_congr rfl fun j _ => congrArg _ ?_
    rw [← AlgEquiv.mul_apply, ((hzc' th).symm.pow_right _).eq]
    exact congrArg _ (y.2 ⟨th, mem_zpowers th⟩)
  have hζ0 := hζ.ne_zero hp.out.ne_zero; have hγz : zh γ = ζ • γ := by
    simp only [γ, map_sum, q10, smul_sum, ← AlgEquiv.mul_apply, ← pow_succ']
    exact Fintype.sum_equiv (Equiv.addRight (1 : ZMod p)) _ _ fun j => by
      simp only [Equiv.coe_addRight, q20 (hexp zh), q20 hζ.inv.pow_eq_one, pow_one,
        ZMod.val_one p, pow_succ zh j.val, smul_smul, mul_left_comm ζ, mul_inv_cancel₀ hζ0, mul_one]
  have hts : th (sh γ) = ζ⁻¹ • sh γ := by
    rw [← inv_smul_smul₀ hζ0 (th (sh γ)), ← q10 th, ← q10 sh, ← hγz, ← AlgEquiv.mul_apply,
      ← AlgEquiv.mul_apply, ← hst, AlgEquiv.mul_apply, hγt]
  let q0 := sh γ * γ⁻¹ * wE; have hqt : th q0 = q0 := by
    simp only [q0, map_mul, map_inv₀, hts, hγt, htw, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_inv_cancel₀ hζ0, one_smul]
  have hqz : zh q0 = q0 := by
    have hzs : zh (sh γ) = ζ • sh γ := by
      rw [← AlgEquiv.mul_apply, (hzc' sh).eq, AlgEquiv.mul_apply, hγz, q10]
    have h0 : algebraMap K E ζ ≠ 0 := (map_ne_zero_iff _ (algebraMap K E).injective).mpr hζ0
    simp only [q0, map_mul, map_inv₀, hzs, hγz, hzf wE hw12, Algebra.smul_def, mul_inv_rev]
    rw [mul_comm γ⁻¹, ← mul_assoc (_ * _), mul_right_comm _ (sh γ), mul_inv_cancel₀ h0, one_mul]
  let Htz := Subgroup.closure ({th, zh} : Set _); let Ftz := fixedField Htz
  have hH : p ^ 2 ≤ Nat.card Htz := by
    simpa only [Nat.card_prod, Nat.card_zmod, sq] using Nat.card_le_card_of_injective
      (fun x : ZMod p × ZMod p => (⟨th ^ x.1.val * zh ^ x.2.val, mul_mem
        (pow_mem (subset_closure (.inl rfl)) _) (pow_mem (subset_closure (.inr rfl)) _)⟩ : Htz))
      fun x y h => by
        have he : th ^ x.1.val * zh ^ x.2.val = _ := congrArg Subtype.val h
        have h1 := w05 hζ hw0 (by
          simpa only [AlgEquiv.mul_apply, pr_03 (hzf wE hw12), pr_12 htw]
            using congrArg (· wE) he)
        rw [h1] at he; exact Prod.ext h1 (w05 hζ hγ0
          (by simpa only [pr_12 hγz] using congrArg (· γ) (mul_left_cancel he)))
  have := Module.Free.of_divisionRing K Ftz; have := Module.Free.of_divisionRing Ftz E
  have htwr := finrank_mul_finrank K Ftz E
  rw [finrank_fixedField_eq_card Htz, ← IsGalois.card_aut_eq_finrank K E, Nat.card_congr ψ.toEquiv,
    pr_06 p] at htwr
  let eF := (equivMap Ftz E.val).toLinearEquiv
  have : FiniteDimensional K (Ftz.map E.val) := .equiv eF
  have hL1e : L1 = Ftz.map E.val := eq_of_le_of_finrank_le (adjoin_le_iff.mpr <|
    Set.singleton_subset_iff.mpr ⟨uE, w0f (by
      rintro _ (rfl | rfl); exacts [htu, hzf uE hu12]), rfl⟩)
    (by rw [hd1, eF.symm.finrank_eq]; exact Nat.le_of_mul_le_mul_right
          ((Nat.mul_le_mul_left _ hH).trans_eq (htwr.trans (pow_succ' p 2))) (pow_pos hp.out.pos 2))
  let α : L1 := ⟨q0, hL1e ▸ ⟨q0, w0f (by rintro _ (rfl | rfl); exacts [hqt, hqz]), rfl⟩⟩
  have hL1E : L1 ≤ E := (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hu12)).trans hLE
  have hshj := x1b hL1E (g := sh) (σ := σ1) (AlgHom.congr_fun <| adjoin_algHom_ext K
    (φ₁ := sh.toAlgHom.comp (inclusion hL1E)) (φ₂ := (inclusion hL1E).comp σ1.toAlgHom) fun _ ht =>
      by rcases Set.mem_singleton_iff.mp ht with rfl
         exact hsu.trans ((q10 (inclusion hL1E) ζ _).symm.trans (congrArg _ hσ1u.symm)))
  have htel n : γ * ∏ j ∈ range n, (sh ^ j) q0 = (sh ^ n) γ * wE ^ n := by
    induction n with
    | zero => rw [prod_range_zero, mul_one, pow_zero, pow_zero, AlgEquiv.one_apply, mul_one]
    | succ n ih =>
      rw [prod_range_succ, ← mul_assoc, ih, mul_right_comm, ← map_mul, show γ * q0 = sh γ * wE by
          dsimp only [q0]; rw [← mul_assoc, ← mul_assoc, mul_comm γ (sh γ),
            mul_inv_cancel_right₀ hγ0], map_mul, pr_03 hsw, ← AlgEquiv.mul_apply, ← pow_succ,
        pow_succ wE]; ring
  have hq0 : q0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((map_ne_zero_iff sh sh.injective).mpr hγ0) (inv_ne_zero hγ0)) hw0
  refine ⟨α, fun h => hq0 (Subtype.ext (congrArg Subtype.val h : (q0 : Ω) = 0)),
    (algebraMap K E).injective ?_⟩
  rw [← (inclusion hL1E).commutes, hnorm α, map_prod, prod_congr rfl fun j _ => (hshj j α).symm]
  exact mul_left_cancel₀ hγ0 ((htel p).trans
    (by rw [hexp sh, AlgEquiv.one_apply]; exact congrArg _ (Subtype.ext hw)))

/-- `K(u, w)` embeds centrally in a `HeisenbergFp p` Galois extension iff `b` is a `K(u)ˣ`-norm. -/
theorem heisenberg_kummer_iff_isNorm (p : ℕ) [Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a b : K}
    (ha : ∀ y : K, y ^ p ≠ a)
    (hba : ∀ (r : ℕ) (y : K), y ^ p ≠ a ^ r * b)
    {u w : AlgebraicClosure K} (hu : u ^ p = algebraMap K (AlgebraicClosure K) a)
    (hw : w ^ p = algebraMap K (AlgebraicClosure K) b) :
    (let L12 := IntermediateField.adjoin K ({u, w} : Set (AlgebraicClosure K))
     ∃ E : IntermediateField K (AlgebraicClosure K), L12 ≤ E ∧ FiniteDimensional K E ∧ Normal K E ∧
       ∃ ψ : (E ≃ₐ[K] E) ≃* HeisenbergFp p, ∀ τ : (E ≃ₐ[K] E),
           (∀ x : E, (x : AlgebraicClosure K) ∈ L12 → τ x = x) ↔ ψ τ ∈ heisenbergCenter p) ↔
    (∃ α : IntermediateField.adjoin K ({u} : Set (AlgebraicClosure K)),
      α ≠ 0 ∧ Algebra.norm K α = b) :=
  ⟨fun ⟨E, hLE, _, _, ψ, hψc⟩ => x96 hodd hζ ha hba hu hw E hLE ψ hψc,
   fun ⟨α, hα0, hnα⟩ => x97 hζ ha hba hu hw α hα0 hnα⟩

end HeisenbergKummer

section CyclotomicUnitNorms

open Polynomial Finset
private lemma q13 (p : ℕ) [Fact p.Prime] (k : ℕ) (a : ℤ_[p]) :
    (p : ℤ_[p]) ^ k ∣ a ↔ ‖a‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
private lemma x25 {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} :
    PadicInt.toZMod a = 0 ↔ (p : ℤ_[p]) ∣ a := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
private lemma x8b {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (h : ¬(p : ℤ_[p]) ∣ a) : IsUnit a :=
  PadicInt.isUnit_iff.mpr ((PadicInt.norm_le_one a).antisymm
    (not_lt.mp ((PadicInt.norm_lt_one_iff_dvd a).not.mpr h)))
private lemma x76 {p : ℕ} [Fact p.Prime] : ¬(p : ℤ_[p]) ∣ 1 := fun h =>
  one_ne_zero (α := ZMod p) (by simpa only [one_ne_zero, map_one] using x25.mpr h)
private lemma q0d {R : Type*} [CommRing R] {π x : R} :
    Ideal.Quotient.mk (Ideal.span {π}) x = 0 ↔ π ∣ x :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
private lemma s2_pmod {M : Type*} [Monoid M] {x : M} {p : ℕ} (h : x ^ p = 1) (n : ℕ) :
    x ^ (n % p) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, h, one_pow, one_mul]
private lemma x43 {M : Type*} [CommMonoid M] {p : ℕ} [NeZero p] (f : ℕ → M) :
    ∏ j : ZMod p, f j.val = ∏ j : Fin p, f j.1 :=
  (Fintype.prod_equiv ⟨fun j : Fin p => (j.1 : ZMod p), fun z => ⟨z.val, z.val_lt⟩,
    fun j => Fin.ext (ZMod.val_natCast_of_lt j.2), ZMod.natCast_zmod_val⟩ _ _
    fun j => congrArg f (ZMod.val_natCast_of_lt j.2).symm).symm
private lemma x38 {S : Type*} [CommRing S] {T : Subring S} {x : T} {n : ℕ}
    (h : IsPrimitiveRoot (x : S) n) : IsPrimitiveRoot x n :=
  (IsPrimitiveRoot.iff_def x n).mpr
    ⟨Subtype.ext h.pow_eq_one, fun l e => h.dvd_of_pow_eq_one l (congrArg (·.1) e)⟩
private lemma x9f {K : Type*} [Field K] [DecidableEq K] {n : ℕ} (hn : 0 < n) {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) : nthRootsFinset n (1 : K) = (range n).image (ζ ^ ·) := by
  have : NeZero n := ⟨hn.ne'⟩; ext; simpa [mem_nthRootsFinset hn] using ⟨hζ.eq_pow_of_pow_eq_one,
    fun ⟨_, _, e⟩ => by rw [← e, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]⟩
private lemma x8d {R : Type*} [CommRing R] (y : R) : ∀ k : ℕ, y ^ 2 ∣ (1 + y) ^ k - (1 + k * y)
  | 0 => by simp
  | k + 1 => by
    convert dvd_add (dvd_mul_of_dvd_right (x8d y k) (1 + y)) (dvd_mul_left _ (k : R)) using 1
    push_cast; ring
private lemma x8c {p : ℕ} [hp : Fact p.Prime] (hodd : Odd p) {R : Type*} [CommRing R] (y : R) :
    (p : R) * y ^ 2 ∣ (1 + y) ^ p - (1 + p * y + y ^ p) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 3 :=
    ⟨p - 3, by obtain ⟨_, rfl⟩ := hodd; have := hp.out.two_le; omega⟩
  rw [add_comm (1 : R), add_pow, sum_range_succ, sum_range_succ', sum_range_succ']
  simp only [one_pow, mul_one, zero_add, pow_zero, pow_one, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.choose_self, Nat.cast_one]
  have hd : ((m + 3 : ℕ) : R) * y ^ 2 ∣
      ∑ i ∈ range (m + 1), y ^ (i + 2) * ((m + 3).choose (i + 2) : R) :=
    dvd_sum fun i hi => by
      obtain ⟨q, e⟩ := hp.out.dvd_choose_self (i + 1).succ_ne_zero
        (by have := mem_range.mp hi; omega)
      exact ⟨y ^ i * q, by rw [pow_add, show i + 2 = (i + 1).succ from rfl, e, Nat.cast_mul]; ring⟩
  convert hd using 1; ring
private lemma x9e {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (z : ℤ_[p]) : IsUnit (1 + (p : ℤ_[p]) ^ k * z) :=
  have _ := hp; x8b fun h => x76 <| by
    simpa only [add_sub_cancel_right] using dvd_sub h (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega
      : k ≠ 0)) z)
private lemma s2_lim {p : ℕ} [hp : Fact p.Prime] (seq : ℕ → ℤ_[p])
    (hstep : ∀ n, (p : ℤ_[p]) ^ (n + 1) ∣ (seq (n + 1) - seq n)) :
    ∃ w : ℤ_[p], Filter.Tendsto seq Filter.atTop (nhds w) :=
  cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric (↑p)⁻¹ (↑p)⁻¹
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)) fun n => by
      rw [dist_comm, dist_eq_norm, ← pow_succ', inv_pow, ← zpow_natCast, ← zpow_neg]
      exact (q13 p _ _).mp (hstep n)
private lemma x98 (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {k : ℕ} (hk : 1 ≤ k) (r : ℕ) {R : Type*} [CommRing R] (z : R) :
    (p : R) ^ (k + r + 1) ∣ ((1 + (p : R) ^ k * z) ^ (p ^ r) - (1 + (p : R) ^ (k + r) * z)) := by
  have : 3 ≤ p := by obtain ⟨_, rfl⟩ := hodd; have := hp.out.two_le; omega
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨c, hc⟩ := ih; let j := k + r; let y : R := p ^ j * (z + p * c)
    rw [pow_succ p r, pow_mul, eq_add_of_sub_eq hc, ← add_assoc, show (p : R) ^ (j + 1) * c +
      (1 + p ^ j * z) = 1 + y by simp only [y, pow_succ]; ring]
    convert dvd_add (dvd_add ((show (p : R) ^ (j + 2) ∣ p * y ^ 2 by
        rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_succ']
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _).trans (x8c hodd y))
      (by
        rw [mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by dsimp [j]; nlinarith)) _ : _ ∣ y ^ p))
      (dvd_mul_right _ c) using 1; simp only [y, j, pow_succ]; ring
private lemma s2_tot {p m k : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (hm : 1 ≤ m) (hk : 1 ≤ k)
    {R : Type*} [CommRing R] (y : R) : (p : R) ^ (k + m) ∣
      (1 + (p : R) ^ k * y) ^ (p ^ (m - 1) * (p - 1)) - (1 - (p : R) ^ (k + m - 1) * y) := by
  obtain ⟨c, hc⟩ := (show (p : R) ^ (k + 1) ∣ ((p : R) ^ k * y) ^ 2 by
    rw [mul_pow, ← pow_mul]; exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _).trans
    (x8d _ (p - 1))
  let w : R := ↑(p - 1) * y + p * c; let t := k + m - 1
  obtain ⟨r, hr⟩ := x98 p hodd hk (m - 1) w
  rw [show k + (m - 1) = t by omega, show t + 1 = k + m by omega] at hr; refine ⟨r + y + c, ?_⟩
  rw [pow_mul', eq_add_of_sub_eq hc, show (p : R) ^ (k + 1) * c + (1 + ↑(p - 1) * (p ^ k * y))
    = 1 + p ^ k * w by simp only [w, pow_succ]; ring, eq_add_of_sub_eq hr,
    show k + m - 1 = t from rfl, show k + m = t + 1 by omega]
  simp only [w, pow_succ, Nat.cast_sub hp.out.one_le, Nat.cast_one]; ring
private lemma x4e {R : Type*} [CommRing R] {π u h : R} (d : R) {n : ℕ} (hn : 1 ≤ n)
    (hu : π ^ n ∣ u - 1) (hh : π ^ (n + 1) ∣ h - (1 + d)) (hc : π ^ (n + 1) ∣ u - 1 + d) :
    π ^ (n + 1) ∣ u * h - 1 := by
  have h1 := pow_dvd_pow π n.le_succ; have hd : π ^ n ∣ d := by
      simpa only [add_sub_cancel_left] using dvd_sub (h1.trans hc) hu
  convert dvd_add (dvd_add hc hh) ((pow_dvd_pow _ (by omega)).trans
    (pow_add π n n ▸ mul_dvd_mul hu (dvd_add (h1.trans hh) hd))) using 1; ring
private lemma x26 {p s : ℕ} (hp : p.Prime) {R : Type*} [CommRing R] {ξ : R}
    (hpow : ξ ^ (p ^ (s + 1)) = 1) (hne : ξ ^ (p ^ s) ≠ 1) :
    IsPrimitiveRoot ξ (p ^ (s + 1)) := by
  obtain ⟨t, ht, ho⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow)
  have e : t = s + 1 := ht.antisymm <| by_contra fun _ => hne <| by
    rw [show s = t + (s - t) by omega, pow_add, pow_mul, ← ho, pow_orderOf_eq_one, one_pow]
  exact (IsPrimitiveRoot.iff_def _ _).mpr ⟨hpow, fun _ h => e ▸ ho ▸ orderOf_dvd_of_pow_eq_one h⟩
private lemma w0b {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) {R : Type*} [CommRing R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ (p ^ m)) : IsPrimitiveRoot (ζ ^ p ^ (m - 1)) p := by
  simpa [show p ^ m = p ^ (m - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hm],
    Nat.mul_div_cancel_left _ (pow_pos hp.pos _)] using
    hζ.pow_of_dvd (pow_ne_zero _ hp.ne_zero) (pow_dvd_pow p (m.sub_le 1))
private noncomputable def q35 (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] (ζ : R)
    (f : R[X]) : R[X] := contract p (∏ j : ZMod p, f.comp (C (ζ ^ j.val) * X))
private lemma xa1 {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R] {ζ : R}
    (hζ : IsPrimitiveRoot ζ p) (Q : R[X]) :
    expand R p (q35 p ζ Q) = ∏ j : ZMod p, Q.comp (C (ζ ^ j.val) * X) := by
  set P := ∏ j : ZMod p, Q.comp (C (ζ ^ j.val) * X)
  have h : P.comp (C ζ * X) = P := by
    rw [Polynomial.prod_comp]; refine Fintype.prod_equiv (.addRight 1) _ _ fun _ => ?_
    rw [comp_assoc]; simp [← mul_assoc, ← pow_succ, ZMod.val_add, ZMod.val_one,
      s2_pmod hζ.pow_eq_one]
  ext n; rw [q35, coeff_expand hp.out.pos]; split_ifs with hd
  · rw [coeff_contract hp.out.ne_zero, Nat.div_mul_cancel hd]
  · refine (by_contra fun h0 => hd <| hζ.dvd_of_pow_eq_one n <| mul_left_cancel₀ h0 ?_).symm
    have hc := congrArg (·.coeff n) h; simp only [comp_eq_sum_left, sum_def, finsetSum_coeff,
      mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
      sum_ite_eq] at hc; rw [if_pos (mem_support_iff.mpr h0)] at hc; rw [hc, mul_one]

section LocalHelpers
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
private noncomputable def q1e : ℤ_[p] →+* s1_O p K where
  toFun a := ⟨algebraMap ℚ_[p] K a,
    (s1_Om p K).mpr ((integralClosure (PadicInt.subring p) K).algebraMap_mem ⟨a.1, a.2⟩)⟩
  map_one' := Subtype.ext (map_one _); map_zero' := Subtype.ext (map_zero _)
  map_mul' _ _ := Subtype.ext (by simp); map_add' _ _ := Subtype.ext (by simp)
private noncomputable def x32 {n : ℕ} (hn : n ≠ 0) {x : K} (hx : x ^ n = 1) :
    s1_O p K := ⟨x, (s1_Om p K).mpr ⟨X ^ n - 1, monic_X_pow_sub_C _ hn, by simp [hx]⟩⟩
private lemma x0b [FiniteDimensional ℚ_[p] K] {x : K} (h : x ∈ s1_O p K) :
    spectralNorm ℚ_[p] K x ≤ 1 :=
  let ⟨P, m, e⟩ := (s1_Om p K).mp h; (norm_root_le_spectralValue (f := spectralAlgNorm ℚ_[p] K)
    isPowMul_spectralNorm isNonarchimedean_spectralNorm (m.map (PadicInt.subring p).subtype)
    (by rwa [aeval_def, eval₂_map])).trans
    ((spectralValue_le_one_iff (m.map _)).mpr fun n => by rw [coeff_map]; exact (P.coeff n).2)
private noncomputable def q24 [FiniteDimensional ℚ_[p] K] : s1_O p K →* ℤ_[p] :=
  ⟨⟨fun x => ⟨Algebra.norm ℚ_[p] x.1, (by
      simpa [← spectralNorm_extends (L := ℚ_[p])] using x0b
        ((s1_Om p ℚ_[p]).mpr (Algebra.isIntegral_norm ℚ_[p] ((s1_Om p K).mp x.2))))⟩,
    Subtype.ext (map_one _)⟩, fun a b => Subtype.ext (map_mul _ a.1 b.1)⟩
private lemma s2_ker [FiniteDimensional ℚ_[p] K] {m : ℕ} {u : (s1_O p K)ˣ} :
    u ∈ (Units.map ((PadicInt.toZModPow m).toMonoidHom.comp q24)).ker ↔
      ∃ z : ℤ_[p], Algebra.norm ℚ_[p] (u : K) = 1 + (p : ℚ_[p]) ^ m * z := by
  rw [MonoidHom.mem_ker, Units.ext_iff]; change PadicInt.toZModPow m _ = 1 ↔ _
  rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow m), ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; exact
    ⟨fun ⟨z, h⟩ => ⟨z, eq_add_of_sub_eq' (congrArg (·.1) h)⟩,
      fun ⟨z, h⟩ => ⟨z, Subtype.ext (sub_eq_of_eq_add' h)⟩⟩

variable [FiniteDimensional ℚ_[p] K]
private lemma q38 {π x : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1) :
    IsUnit x ↔ ¬π ∣ x := by
  rw [x08]; refine ⟨fun ⟨a, v⟩ ⟨q, e⟩ => ?_, fun h => ?_⟩
  · have e : x.1 = π.1 * q.1 := congrArg (·.1) e; have b := right_ne_zero_of_mul (e ▸ a)
    rw [e, nV_m p K h0 b, h1] at v
    linarith [((q28 p K _).mp q.2).resolve_left b]
  · have a : x.1 ≠ 0 := fun e => h ⟨0, Subtype.ext (by
      simp only [e, mul_zero, ZeroMemClass.coe_zero])⟩
    have := ((q28 p K x.1).mp x.2).resolve_left a
    exact ⟨a, by_contra fun _ => h ⟨⟨x.1 * (π : K)⁻¹, (q28 p K _).mpr
      (.inr (by rw [nV_m p K a (inv_ne_zero h0), q1a p K h0, h1]; omega))⟩,
      Subtype.ext (by change _ = (π : K) * _; rw [mul_comm, inv_mul_cancel_right₀ h0])⟩⟩
private lemma x29 {π y : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1)
    (hy : π ∣ y) : IsUnit (1 + y) :=
  (q38 h0 h1).mpr fun h => (q38 h0 h1).mp isUnit_one (by
      simpa only [add_sub_cancel_right] using dvd_sub h hy)
private lemma x9d {x : K} (h0 : x ≠ 0) (h1 : q00 p K x = 1) :
    ∀ n : ℤ, q00 p K (x ^ n) = n
  | .ofNat _ => by simp [nV_pw p K h0, h1]
  | .negSucc _ => by rw [zpow_negSucc, q1a p K (pow_ne_zero _ h0), nV_pw p K h0, h1,
      Int.negSucc_eq]; push_cast; ring
private lemma x59 {π : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1)
    {x : K} (hx : x ≠ 0) : ∃ u : (s1_O p K)ˣ, x = (u : K) * (π : K) ^ q00 p K x := by
  have hz := zpow_ne_zero (q00 p K x) h0; have hi := inv_ne_zero hz
  have hv : q00 p K (x * ((π : K) ^ q00 p K x)⁻¹) = 0 := by
    simp only [nV_m p K hx hi, q1a p K hz, x9d h0 h1, add_neg_cancel]
  obtain ⟨u, hu⟩ := (x08 p K
    ⟨_, (q28 p K _).mpr (.inr hv.ge)⟩).mpr ⟨mul_ne_zero hx hi, hv⟩
  exact ⟨u, by rw [congrArg (·.1) hu, inv_mul_cancel_right₀ hz]⟩
private lemma x75 {π : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1) :
    ∃ u : (s1_O p K)ˣ, (p : s1_O p K) = u * π ^ q18 p K := by
  have _ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨u, hu⟩ := x59 h0 h1 (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact ⟨u, Subtype.ext (by rwa [x4f, zpow_natCast] at hu)⟩
private lemma x8e {π : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1) :
    π ∣ (p : s1_O p K) :=
  (x75 h0 h1).choose_spec ▸ dvd_mul_of_dvd_right (dvd_pow_self _ fun e =>
    Module.finrank_pos.ne' (by simpa only [e, zero_mul] using (x1e p K).symm)) _
private lemma x8a {π : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1)
    {a : ℤ_[p]} : π ∣ q1e (K := K) a ↔ (p : ℤ_[p]) ∣ a :=
  ⟨fun h => by_contra fun hn => (q38 h0 h1).mp ((x8b hn).map _) h,
    fun ⟨_, e⟩ => by rw [e, map_mul, map_natCast]; exact dvd_mul_of_dvd_left (x8e h0 h1) _⟩
private lemma xa0 {k : ℕ} {a : ℤ_[p]} :
    (p : s1_O p K) ^ k ∣ q1e (K := K) a → (p : ℤ_[p]) ^ k ∣ a := fun ⟨q, e⟩ =>
  (q13 p k a).mpr <| by
    let _ := spectralNorm.normedField ℚ_[p] K
    have h := congrArg (fun x : s1_O p K => ‖x.1‖) e
    rw [Submonoid.coe_mul, norm_mul, SubmonoidClass.coe_pow, norm_pow, show ((p :
      s1_O p K) : K) = algebraMap ℚ_[p] K p by simp, show ‖algebraMap ℚ_[p] K p‖ = (p :
      ℝ)⁻¹ from (spectralNorm_extends _).trans Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
      at h
    exact (spectralNorm_extends (L := K) (a : ℚ_[p])).symm.trans_le
      (h.trans_le (mul_le_of_le_one_right (by positivity) (x0b q.2)))
private lemma x77 {π : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1) :
    CharP (s1_O p K ⧸ Ideal.span {π}) p := ⟨fun n => by
  rw [← map_natCast ((Ideal.Quotient.mk (.span {π})).comp (q1e (p := p) (K := K))),
    RingHom.comp_apply, q0d,
    x8a h0 h1, ← x25, map_natCast, ZMod.natCast_eq_zero_iff]⟩
private lemma x2a (hi : s1_f p K = 1) {π x : s1_O p K} (h0 : (π : K) ≠ 0)
    (h1 : q00 p K π = 1) {n : ℕ} (hx : π ^ n ∣ x) :
    ∃ c : Fin p, π ^ (n + 1) ∣ x + c.1 * π ^ n := by
  obtain ⟨q, rfl⟩ := hx; have hp : p.Prime := Fact.out; have _ := x77 h0 h1
  let Q := s1_O p K ⧸ Ideal.span {π}; let g := ZMod.castHom dvd_rfl Q
  have hc : Nat.card (s1_O p K ⧸ s1_I p K 1) = p := by
    simpa only [hi, pow_one] using x8f p K
  have hs := Ideal.Quotient.factor_surjective (S := s1_I p K 1) (T := .span {π}) fun _ h =>
    Ideal.mem_span_singleton.mpr <| by_contra fun hn => hp.ne_one <| hc.symm.trans <|
      @Nat.card_unique _ ⟨0⟩ <| Ideal.Quotient.subsingleton_iff.mpr <|
        Ideal.eq_top_of_isUnit_mem _ h ((q38 h0 h1).mpr hn)
  have _ := Nat.finite_of_card_ne_zero (hc ▸ hp.ne_zero); have _ : Finite Q := .of_surjective _ hs
  let _ : Fintype Q := .ofFinite Q; have _ : Nontrivial Q :=
    ⟨⟨0, 1, fun h => (q38 h0 h1).mp isUnit_one (q0d.mp h.symm)⟩⟩
  obtain ⟨z, hz⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨g.injective, le_antisymm
    (Fintype.card_le_of_injective g g.injective) (by
      simpa only [← Nat.card_eq_fintype_card, ← hc,
        Nat.card_zmod] using Nat.card_le_card_of_surjective _ hs)⟩).2
    (Ideal.Quotient.mk (.span {π}) (-q))
  obtain ⟨r, hr⟩ := q0d.mp <| show Ideal.Quotient.mk (.span {π}) (q + z.val) = 0 by
    rw [map_add, map_natCast, ← map_natCast g, ZMod.natCast_zmod_val, hz, map_neg, add_neg_cancel]
  exact ⟨⟨z.val, z.val_lt⟩, r, by linear_combination π ^ n * hr⟩
private lemma x86 [IsGalois ℚ_[p] K] {π ζ : s1_O p K} (h0 : (π : K) ≠ 0)
    (h1 : q00 p K π = 1) (hζ : IsPrimitiveRoot (ζ : K) p) (hπζ : π ∣ 1 - ζ) (f : ℤ_[p][X])
    {k : ℕ} (hk : 1 ≤ k) : C ((p : s1_O p K) ^ k) ∣
      (q35 p ζ)^[k] (f.map q1e) - (q35 p ζ)^[k - 1] (f.map q1e) := by
  have hp : p.Prime := Fact.out; have hpn := hp.ne_zero; have _ := x77 h0 h1
  have _ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let R := s1_O p K; let F n := (q35 p ζ)^[n] (f.map (q1e (K := K)))
  have hF n : F (n + 1) = q35 p ζ (F n) := Function.iterate_succ_apply' _ n _
  let mk := Ideal.Quotient.mk (Ideal.span {π}); let sh (Q : R[X]) (j : ZMod p) :=
    Q.comp (C (ζ ^ j.val) * X)
  have hsh Q j : (sh Q j).map mk = Q.map mk := by
    simp [sh, Polynomial.map_comp, show mk ζ = 1 from (sub_eq_zero.mp (q0d.mpr hπζ)).symm]
  have hbp {x : R} (hx : ∀ σ : Gal(K/ℚ_[p]), σ x.1 = x.1) (hπ : π ∣ x) : (p : R) ∣ x := by
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp <| by
      rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ_[p] K),
        IntermediateField.fixingSubgroup_bot]; exact fun σ => hx σ.1
    have ha : q1e ⟨q, by
      simpa only [← spectralNorm_extends (L := K),
        hq] using x0b x.2⟩ = x :=
      Subtype.ext hq
    obtain ⟨c, hc⟩ := (x8a h0 h1).mp (ha ▸ hπ); exact ⟨q1e c, by
        simp only [← ha, hc, map_mul, map_natCast]⟩
  have hrg : ∀ n (σ : Gal(K/ℚ_[p])), ((F n).map R.subtype).map σ.toRingHom = (F n).map R.subtype :=
    Nat.rec (fun σ => Polynomial.ext fun _ => by
      simp only [F, Function.iterate_zero, id_eq, coeff_map]; exact σ.commutes _)
      fun n ih σ => Polynomial.ext fun i => by
        set G := (∏ j, sh (F n) j).map R.subtype
        simpa [hF, q35, coeff_contract hpn, coeff_map, G, sh] using congrArg (·.coeff (i * p))
          (show G.map σ.toRingHom = G by
            simp only [G, sh, Polynomial.map_prod, Polynomial.map_comp, Polynomial.map_mul,
              Polynomial.map_C, Polynomial.map_X, ih σ]
            refine Fintype.prod_equiv (hζ.autToPow ℚ_[p] σ).mulLeft _ _ fun j =>
              congrArg (fun a => ((F n).map R.subtype).comp (C a * X)) ?_
            change σ (ζ.1 ^ j.val) = ζ.1 ^ (_ * j).val; rw [map_pow, ← hζ.autToPow_spec ℚ_[p] σ,
              ← pow_mul, ← s2_pmod hζ.pow_eq_one, ← ZMod.val_mul])
  have hfx n i (σ : Gal(K/ℚ_[p])) : σ ((F n).coeff i).1 = ((F n).coeff i).1 := by
    have h := congrArg (·.coeff i) (hrg n σ); simp only [coeff_map] at h; exact h
  induction k, hk using Nat.le_induction with
  | base =>
    refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_; rw [pow_one]
    refine hbp (x := (F 1 - F 0).coeff i) (fun _ => by simp [hfx]) (q0d.mp ?_)
    rw [coeff_sub]; change mk ((q35 p ζ (F 0)).coeff i - (F 0).coeff i) = 0
    have h1' : ((q35 p ζ (F 0)).map mk).coeff i = mk ((F 0).coeff i) ^ p := by
      rw [q35, map_contract hpn, ← coe_mapRingHom mk, map_prod,
        prod_congr rfl fun j _ => (congrFun (coe_mapRingHom mk) _).trans (hsh (F 0) j),
        prod_const, card_univ, ZMod.card, coeff_contract hpn, ← map_frobenius_expand p, coeff_map,
        mul_comm i p, coeff_expand_mul' hp.pos, coeff_map, frobenius_def]
    rw [map_sub, ← coeff_map, h1', show (F 0).coeff i = q1e (f.coeff i) from coeff_map _ _,
      ← map_pow, ← map_sub, ← map_pow, ← map_sub]
    exact q0d.mpr ((x8a h0 h1).mpr ((x25 (a := f.coeff i ^ p - f.coeff i)).mp
      (by rw [map_sub, map_pow, ZMod.pow_card, sub_self])))
  | succ k hk ih =>
    obtain ⟨u, hu⟩ := ih; let a := F (k - 1); let d := C ((p : R) ^ k)
    have halg (x y z w v : R[X]) :
        (x + y * z) * (y * w + v) - x * v = y * (x * w + z * (y * w + v)) := by ring
    have hpr (s : Finset (ZMod p)) : ∃ S, ∏ j ∈ s, sh (F k) j - ∏ j ∈ s, sh a j = d * S ∧
        S.map mk = #s * u.map mk * a.map mk ^ (#s - 1) := by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by
        simp only [prod_empty, sub_self, mul_zero, Polynomial.map_zero,
          card_empty, Nat.cast_zero, zero_mul, and_self]⟩
      | insert j t ht h1 =>
        obtain ⟨S, hS, hm⟩ := h1; refine ⟨sh a j * S + sh u j * (d * S + ∏ l ∈ t, sh a l), by
          rw [prod_insert ht, prod_insert ht, show sh (F k) j = sh a j + d * sh u j by
            dsimp [sh]; rw [eq_add_of_sub_eq (show F k - a = _ from hu), add_comm, add_comp,
              mul_comp, C_comp], eq_add_of_sub_eq hS]; exact halg .., ?_⟩
        have hp' : (∏ l ∈ t, sh a l).map mk = ∏ l ∈ t, (sh a l).map mk := by
          rw [← coe_mapRingHom, map_prod]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hp', d,
          hm, hsh, show mk ((p : R) ^ k) = 0 from q0d.mpr (dvd_pow (x8e h0 h1) (by omega)),
          C_0, zero_mul, zero_add, prod_const, card_insert_of_notMem ht, Nat.add_sub_cancel]
        cases #t with
        | zero => simp
        | succ => simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring
    obtain ⟨S, hS, hm⟩ := hpr univ; refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_
    have ha : (F (k + 1) - F k).coeff i = (p : R) ^ k * S.coeff (i * p) := by
      dsimp [sh] at hS; rw [coeff_sub, hF, congrArg (·.coeff i) (Nat.sub_add_cancel hk ▸ hF _ :
        F k = q35 p ζ a), q35, q35, coeff_contract hpn, coeff_contract hpn, ← coeff_sub,
        hS, coeff_C_mul]
    change (p : R) ^ (k + 1) ∣ (F (k + 1) - F k).coeff i; rw [ha, pow_succ]
    refine mul_dvd_mul_left _ <| hbp (fun σ => mul_left_cancel₀
      (pow_ne_zero k (Nat.cast_ne_zero.mpr hpn)) <| by
        have h : ((F (k + 1)).coeff i).1 - ((F k).coeff i).1 = p ^ k * (S.coeff (i * p)).1 := by
          simpa using congrArg (·.1) ha
        have hs := congrArg σ h; simp only [map_sub, map_mul, map_pow, map_natCast, hfx] at hs
        exact hs.symm.trans h) <|
      q0d.mp (by change mk _ = 0; rw [← coeff_map, hm]; simp only [card_univ, ZMod.card,
        CharP.cast_eq_zero, zero_mul, coeff_zero])

end LocalHelpers
private lemma x72 {p m : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (hm : 1 ≤ m) {K : Type*}
    [Field K] [Algebra ℚ_[p] K] {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ m)) :
    IsIntegral ℚ_[p] (1 - ζ) ∧ (minpoly ℚ_[p] (1 - ζ)).natDegree = p ^ (m - 1) * (p - 1) ∧
      (minpoly ℚ_[p] (1 - ζ)).coeff 0 = p := by
  have h1 := hp.out; have := h1.pos; let d := p ^ (m - 1) * (p - 1)
  have hev := (hodd.tsub_odd odd_one).mul_left (p ^ (m - 1))
  let P := cyclotomic (p ^ m) ℤ_[p]; let Q := P.comp (1 - X)
  have hPd : P.natDegree = d := by rw [natDegree_cyclotomic, Nat.totient_prime_pow h1 (by omega)]
  have h1d : (1 - X : ℤ_[p][X]).natDegree = 1 := by compute_degree!
  have hQd : Q.natDegree = d := by rw [natDegree_comp, hPd, h1d, mul_one]
  have hQm : Q.Monic := by
    rw [Monic, leadingCoeff_comp (h1d.symm ▸ one_ne_zero), (cyclotomic.monic _ _).leadingCoeff,
      one_mul, hPd, leadingCoeff, h1d, coeff_sub, coeff_one, if_neg one_ne_zero, coeff_X_one,
      zero_sub, hev.neg_one_pow]
  have hQ0 : Q.coeff 0 = p := by
    rw [coeff_zero_eq_eval_zero, eval_comp, show P = _ from
      Nat.sub_add_cancel hm ▸ cyclotomic_prime_pow_eq_geom_sum h1]; simp [eval_finsetSum]
  have hmd : Q.map PadicInt.toZMod = X ^ d := by
    rw [Polynomial.map_comp, map_cyclotomic, show cyclotomic (p ^ m) (ZMod p) = (X - 1) ^ d by
      simpa [show p ^ m - p ^ (m - 1) = d by dsimp [d]; rw [Nat.mul_sub_left_distrib, mul_one,
        ← pow_succ, Nat.sub_add_cancel hm]] using cyclotomic_mul_prime_pow_eq (ZMod p)
        (Nat.not_dvd_of_pos_of_lt one_pos h1.one_lt) hm, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, pow_comp, sub_comp, X_comp, one_comp,
      show (1 - X - 1 : (ZMod p)[X]) = -X by ring, neg_pow, hev.neg_one_pow, one_mul]
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr h1.ne_zero
  have hpP := (Ideal.span_singleton_prime hp0).mpr PadicInt.irreducible_p.prime
  have hr : aeval (1 - ζ) (Q.map (algebraMap ℤ_[p] ℚ_[p])) = 0 := by
    simpa [Q, P, Polynomial.map_comp, aeval_def, ← eval_map] using
      hζ.isRoot_cyclotomic (pow_pos h1.pos m)
  have e := (minpoly.eq_of_irreducible_of_monic
    ((IsPrimitive.irreducible_iff_irreducible_map_fraction_map hQm.isPrimitive).mp <|
      (hQm.isEisensteinAt_of_mem_of_notMem hpP.ne_top (fun {n} hn => Ideal.mem_span_singleton.mpr <|
        x25.mp <| by simpa [coeff_map, (hQd ▸ hn).ne] using congrArg (·.coeff n) hmd) fun h =>
        x76 <| (mul_dvd_mul_iff_left hp0).mp <| by
          rw [hQ0, Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq] at h
          simpa only [mul_one] using h).irreducible
        hpP hQm.isPrimitive (hQd ▸ mul_pos (by positivity) (Nat.sub_pos_of_lt h1.one_lt)))
    hr (hQm.map _)).symm
  exact ⟨⟨_, hQm.map _, hr⟩, e ▸ (hQm.natDegree_map _).trans hQd, by
      simp only [e, coeff_map, hQ0, map_natCast]⟩
private lemma x4a (p : ℕ) [Fact p.Prime] (hodd : Odd p) {n : ℕ} (hn : 1 ≤ n)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ (p ^ n)) : p ^ (n - 1) * (p - 1) ≤ Module.finrank ℚ_[p] K := by
  obtain ⟨hi, hd, _⟩ := x72 hodd hn hξ; rw [← hd, ← IntermediateField.adjoin.finrank hi]
  exact Nat.le_of_dvd Module.finrank_pos ⟨_, (Module.finrank_mul_finrank ℚ_[p] _ K).symm⟩
private lemma w04 (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {m : ℕ} (hm : 1 ≤ m) (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ m)) (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set K) = ⊤) :
    Module.finrank ℚ_[p] K = p ^ (m - 1) * (p - 1) ∧ Normal ℚ_[p] K ∧
    Algebra.norm ℚ_[p] (1 - ζ) = (p : ℚ_[p]) ∧ s1_f p K = 1 ∧
    q18 p K = p ^ (m - 1) * (p - 1) ∧ IsUniformizer p K (1 - ζ) ∧
    pPowerRootsCard p K = p ^ m := by
  classical
  have h1 := hp.out.one_lt; have hpm := pow_pos hp.out.pos m; have _ : NeZero (p ^ m) := ⟨hpm.ne'⟩
  obtain ⟨hint, hd, hQ0⟩ := x72 hodd hm hζ
  let pb := (IntermediateField.adjoin.powerBasis hint).map <| (IntermediateField.equivOfEq
    (top_unique fun _ _ => Algebra.adjoin_le (Set.singleton_subset_iff.mpr <|
      show ζ ∈ IntermediateField.adjoin ℚ_[p] ({1 - ζ} : Set K) by
        simpa only [sub_sub_cancel] using sub_mem (one_mem _)
          (IntermediateField.mem_adjoin_simple_self ℚ_[p] (1 - ζ)))
      (hgen ▸ Algebra.mem_top))).trans IntermediateField.topEquiv
  have hpbd : pb.dim = p ^ (m - 1) * (p - 1) :=
    (IntermediateField.adjoin.powerBasis_dim hint).trans hd
  have hdK := pb.finrank.trans hpbd
  have hn : Algebra.norm ℚ_[p] (1 - ζ) = p := by
    simpa [show pb.gen = 1 - ζ from rfl, hpbd, ((hodd.tsub_odd odd_one).mul_left _).neg_one_pow,
      hQ0] using Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
  have : IsSplittingField ℚ_[p] K (X ^ p ^ m - 1) := ⟨by simpa using X_pow_sub_one_splits hζ,
    top_unique <| hgen ▸ Algebra.adjoin_mono (Set.singleton_subset_iff.mpr <|
      (mem_rootSet_of_ne (by
        simpa only [ne_eq,
          map_one] using X_pow_sub_C_ne_zero hpm (1 : ℚ_[p]))).mpr
        (by rw [aeval_def, eval₂_sub, eval₂_X_pow, eval₂_one, hζ.pow_eq_one, sub_self]))⟩
  have hnm : Normal ℚ_[p] K := .of_isSplittingField (X ^ p ^ m - 1)
  have : IsGalois ℚ_[p] K := ⟨⟩
  have hm1 := one_lt_pow₀ h1 (by omega : m ≠ 0); have h0 := sub_ne_zero.mpr (hζ.ne_one hm1).symm
  have hle {a b : K} (ha : IsPrimitiveRoot a (p ^ m)) (hb : IsPrimitiveRoot b (p ^ m)) :
      q00 p K (1 - a) ≤ q00 p K (1 - b) := by
    obtain ⟨k, _, rfl⟩ := ha.eq_pow_of_pow_eq_one hb.pow_eq_one
    have e : 1 - a ^ k = (1 - a) * ∑ j ∈ range k, a ^ j := by rw [mul_comm, geom_sum_mul_neg]
    obtain ⟨c, d⟩ := mul_ne_zero_iff.mp (e ▸ sub_ne_zero.mpr (hb.ne_one hm1).symm)
    rw [e, nV_m p K c d]; exact le_add_of_nonneg_right
      (((q28 p K (∑ j ∈ range k, a ^ j)).mp
        (sum_mem fun j _ => pow_mem (x32 hpm.ne' ha.pow_eq_one).2 j)).resolve_left d)
  have hv : ∀ s : Finset Gal(K/ℚ_[p]), q00 p K (∏ σ ∈ s, σ (1 - ζ)) =
      s.card * q00 p K (1 - ζ) := Finset.induction
    (by simpa using ((x08 p K 1).mp isUnit_one).2) fun σ s hs ih => by
      have hσ := hζ.map_of_injective σ.injective
      rw [prod_insert hs, card_insert_of_notMem hs, nV_m p K ((map_ne_zero_iff σ
        σ.injective).mpr h0) (prod_ne_zero_iff.mpr fun τ _ => (map_ne_zero_iff τ τ.injective).mpr
          h0), ih, map_sub, map_one, (hle hσ hζ).antisymm (hle hζ hσ)]; push_cast; ring
  have hr := (w18 p K (Nat.cast_ne_zero.mpr hp.out.ne_zero)).symm.trans
    (w00 p K (algebraMap ℚ_[p] K (p : ℚ_[p])))
  rw [Padic.valuation_p, mul_one, ← hn, Algebra.norm_eq_prod_automorphisms, hv, card_univ,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank] at hr
  have hv1 : (s1_f p K : ℤ) * q00 p K (1 - ζ) = 1 :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') (by linear_combination hr.symm)
  have hi := le_antisymm (by exact_mod_cast Int.le_of_dvd one_pos ⟨_, hv1.symm⟩)
    (x67 p K).1
  refine ⟨hdK, hnm, hn, hi, by simpa only [hi, mul_one, hdK] using x1e p K,
    (q14 p K _).mpr ⟨h0, by simpa only [hi, Nat.cast_one, one_mul] using hv1⟩, ?_⟩
  change Nat.card {x : K | ∃ n, x ^ p ^ n = 1} = _
  rw [show {x : K | ∃ n, x ^ p ^ n = 1} = ↑(nthRootsFinset (p ^ m) (1 : K)) from Set.ext fun x =>
    ⟨fun hx => (mem_nthRootsFinset hpm _).mpr <| by_contra fun hne => by
      let n := Nat.find hx; let k := n - m - 1; have : m < n := lt_of_not_ge fun h => hne (by
        rw [← Nat.add_sub_of_le h, pow_add, pow_mul, Nat.find_spec hx, one_pow])
      exact (hdK ▸ x4a p hodd m.succ_pos K (x26 hp.out
        (ξ := x ^ p ^ k) (by
          simpa only [← pow_mul, ← pow_add, show k + (m + 1) = n by omega] using Nat.find_spec hx)
        (by
          simpa [← pow_mul, ← pow_add, show k + m = n - 1 by omega] using
            Nat.find_min hx (by omega)))).not_gt
        (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right h1 (by omega)) (by omega)),
      fun h => ⟨m, (mem_nthRootsFinset hpm _).mp h⟩⟩, x9f hpm hζ, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, card_image_of_injOn fun _ a _ b => hζ.injOn_pow a b, card_range]

/-- For odd prime `p`, `m ≥ 1`, and `K = ℚ_[p](ζ_{p^m})`, `N_{K/ℚ_[p]}(𝒪_Kˣ) = 1 + p^m ℤ_[p]`. -/
theorem cyclotomic_padic_unit_norm_eq (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {m : ℕ} (hm : 1 ≤ m) (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ m)) (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set K) = ⊤) :
    Set.range (fun u : (integralClosure (PadicInt.subring p) K)ˣ => Algebra.norm ℚ_[p] (u : K)) =
      {y : ℚ_[p] | ∃ z : ℤ_[p], y = 1 + (p : ℚ_[p]) ^ m * (z : ℚ_[p])} := by
  classical
  have := hp.out.pos; have _ : NeZero (p ^ m) := ⟨by positivity⟩; let R := s1_O p K
  obtain ⟨hdK, hnm, _, hi, hrK, hu0, _⟩ := w04 p hodd hm K hζ hgen
  have _ := hnm; have _ : IsGalois ℚ_[p] K := ⟨⟩; let ζR : R := x32 ‹NeZero _›.out hζ.pow_eq_one
  let π : R := 1 - ζR; obtain ⟨h0, h1⟩ := (q14 p K π.1).mp hu0
  let ζ₁ := ζR ^ p ^ (m - 1); have hζ₁ : IsPrimitiveRoot (ζ₁ : K) p :=
    w0b hp.out hm hζ
  ext y; refine ⟨fun ⟨u', hu⟩ => hu ▸ ?_, fun ⟨z, hz⟩ => ?_⟩
  · let u : Rˣ := Units.map (x15 p K).symm.toRingHom.toMonoidHom u'
    have hap : ∀ k, ∃ f : ℤ_[p][X], π ^ k ∣ u.1 - (f.map q1e).eval ζR :=
      Nat.rec ⟨0, by simp⟩ fun k ⟨f, hf⟩ => let ⟨c, hc⟩ := x2a hi h0 h1 (dvd_neg.mpr hf)
        ⟨f + C (c.1 : ℤ_[p]) * (1 - X) ^ k, by convert dvd_neg.mpr hc using 1; simp [π]; ring⟩
    obtain ⟨f, hf⟩ := hap (q18 p K * m); let fR := f.map (q1e (K := K))
    let x := fR.eval ζR; let F k := (q35 p ζ₁)^[k] fR
    have h1x : (p : ℤ_[p]) ^ m ∣ q24 u.1 - q24 x := xa0 (K := K) <| q0d.mp <| by
      obtain ⟨u0, hu1⟩ := x75 h0 h1
      obtain ⟨w, hw⟩ := (pow_mul π _ m ▸ pow_dvd_pow_of_dvd
        (⟨↑u0⁻¹, by rw [hu1, mul_comm, u0.inv_mul_cancel_left]⟩ : (p : R) ∣ _) m).trans hf
      let g (σ : Gal(K/ℚ_[p])) (a : R) : R :=
        ⟨σ a.1, (s1_Om p K).mpr (((s1_Om p K).mp a.2).map (σ.restrictScalars (PadicInt.subring p)))⟩
      simp only [map_sub, show ∀ a, q1e (q24 a) = ∏ σ, g σ a from fun a => Subtype.ext
        (by rw [SubmonoidClass.coe_finsetProd]; exact Algebra.norm_eq_prod_automorphisms ℚ_[p] a.1),
        map_prod, sub_eq_zero]
      exact prod_congr rfl fun σ _ => sub_eq_zero.mp <| q0d.mpr
        ⟨g σ w, Subtype.ext (by simpa [g] using congrArg (σ ·.1) hw)⟩
    have hit : ∀ r ≤ m, ∀ b : R, (F r).eval (b ^ p ^ r) =
        ∏ a : Fin (p ^ r), fR.eval (ζR ^ (a.1 * p ^ (m - r)) * b) :=
      Nat.rec (fun _ b => by rw [show p ^ 0 = 1 from rfl, Fin.prod_univ_one]; simp [F])
        fun r ih _ b => by
        let t := m - (r + 1); have hsp := congrArg (·.eval (b ^ p ^ r))
          (xa1 (x38 (T := R) hζ₁) (F r))
        simp only [expand_eq_comp_X_pow, eval_comp, eval_pow, eval_X, eval_prod, eval_mul,
          eval_C] at hsp
        rw [show F (r + 1) = _ from Function.iterate_succ_apply' _ r _, pow_succ, pow_mul, hsp,
          x43 fun j => (F r).eval (ζ₁ ^ j * b ^ p ^ r), prod_congr rfl fun j _ =>
            show _ = ∏ a : Fin (p ^ r), fR.eval (ζR ^ ((p * a.1 + j.1) * p ^ t) * b) by
              rw [show ζ₁ ^ j.1 * b ^ p ^ r = (ζR ^ (j.1 * p ^ t) * b) ^ p ^ r by
                rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add,
                  show t + r = m - 1 by omega, mul_comm (p ^ _)], ih (by omega)]
              exact prod_congr rfl fun _ _ => by
                rw [← mul_assoc, ← pow_add, show m - r = t + 1 by omega, pow_succ']; congr 2; ring,
          prod_comm]
        exact (Fintype.prod_prod_type fun y : Fin (p ^ r) × Fin p =>
          fR.eval (ζR ^ ((p * y.1.1 + y.2.1) * p ^ t) * b)).symm.trans
          (Fintype.prod_equiv finProdFinEquiv _ _ fun ⟨_, _⟩ => by
            dsimp [finProdFinEquiv]; congr 3; ring)
    have hgd : (F m).eval 1 = (F (m - 1)).eval 1 * q1e (q24 x) := Subtype.ext <| by
      let g k := (fR.eval (ζR ^ k)).1; have hp' : p ^ m = p ^ (m - 1) * p := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      have hev r (hr : r ≤ m) : ((F r).eval 1).1 = ∏ a ∈ range (p ^ r), g (a * p ^ (m - r)) := by
        simpa [g, ← Fin.prod_univ_eq_prod_range, SubmonoidClass.coe_finsetProd] using
          congrArg (·.1) (hit r hr 1)
      let e := Equiv.ofBijective (hζ.autToPow ℚ_[p]) <| (Fintype.bijective_iff_injective_and_card
        _).mpr ⟨fun a b h => AlgEquiv.ext fun _ => Algebra.adjoin_le (S := AlgHom.equalizer
          a.toAlgHom b.toAlgHom) (Set.singleton_subset_iff.mpr <| by
            change a ζ = b ζ; rw [← hζ.autToPow_spec ℚ_[p] a, ← hζ.autToPow_spec ℚ_[p] b, h])
          (hgen ▸ Algebra.mem_top), by
            rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdK,
              ZMod.card_units_eq_totient, Nat.totient_prime_pow hp.out (by omega)]⟩
      change ((F m).eval 1).1 = ((F (m - 1)).eval 1).1 * algebraMap ℚ_[p] K (Algebra.norm ℚ_[p] x.1)
      rw [hev m le_rfl, hev (m - 1) (m.sub_le 1), Nat.sub_self, show m - (m - 1) = 1 by omega,
        ← prod_filter_mul_prod_filter_not (range (p ^ m)) (p ∣ ·),
        Algebra.norm_eq_prod_automorphisms ℚ_[p] x.1]; simp only [pow_zero, pow_one, mul_one]
      rw [show filter (p ∣ ·) (range (p ^ m)) = (range (p ^ (m - 1))).image (· * p) by
          ext; simpa only [mem_filter, mem_range, mem_image, hp'] using
            ⟨fun ⟨h, k, e⟩ => ⟨k, Nat.lt_of_mul_lt_mul_right (by rwa [e, mul_comm] at h),
              e ▸ mul_comm _ _⟩, fun ⟨k, hk, e⟩ =>
              ⟨e ▸ Nat.mul_lt_mul_of_pos_right hk ‹0 < p›, e ▸ dvd_mul_left _ _⟩⟩,
        prod_image fun _ _ _ _ => Nat.eq_of_mul_eq_mul_right ‹_›,
        show filter (¬p ∣ ·) (range (p ^ m)) = univ.image fun σ => (e σ : ZMod (p ^ m)).val by
          ext; simpa [← ZMod.isUnit_natCast_iff_not_dvd_pow hp.out hm] using
            ⟨fun ⟨h, u⟩ => ⟨e.symm u.unit, by simp [ZMod.val_natCast_of_lt h]⟩,
              fun ⟨_, h⟩ => h ▸ ⟨ZMod.val_lt _, by simp⟩⟩,
        prod_image fun _ _ _ _ h => e.injective (Units.ext (ZMod.val_injective _ h))]
      refine congrArg (_ * ·) (prod_congr rfl fun σ _ => ?_)
      simp only [g, x, fR, e, Equiv.ofBijective_apply, eval_map, eval₂_eq_sum_range, map_sum,
        AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul,
        map_pow, show (ζR : K) = ζ from rfl, ← hζ.autToPow_spec ℚ_[p] σ]
      exact sum_congr rfl fun i _ => congrArg (· * _) (σ.commutes (f.coeff i : ℚ_[p])).symm
    have hdv {k} (hk : 1 ≤ k) : (p : R) ^ k ∣ (F k).eval 1 - (F (k - 1)).eval 1 :=
      let ⟨q, hq⟩ := x86 h0 h1 hζ₁ (by
          simpa only [one_pow, π] using sub_dvd_pow_sub_pow 1 ζR _) f hk
      ⟨q.eval 1, by simpa using congrArg (·.eval 1) hq⟩
    have hgc : ∀ r, π ∣ (F r).eval 1 - x := Nat.rec (q0d.mp <| by
        simp [F, x, eval_eq_sum_range, show Ideal.Quotient.mk (Ideal.span {π}) ζR = 1 from
          (sub_eq_zero.mp (q0d.mpr dvd_rfl)).symm])
      fun r ih => by
        simpa using dvd_add ((dvd_pow (x8e h0 h1) r.succ_ne_zero).trans (hdv r.succ_pos)) ih
    obtain ⟨v, hv⟩ := (q38 h0 h1 (x := (F (m - 1)).eval 1)).mpr fun hd =>
      (q38 h0 h1).mp u.isUnit <| by
        convert dvd_add ((dvd_pow_self _ (by
          rw [hrK, ← hdK]; exact (mul_pos Module.finrank_pos hm).ne')).trans hf)
          (dvd_sub hd (hgc (m - 1))) using 1; ring
    obtain ⟨w, hw⟩ := hdv hm
    obtain ⟨z, hz⟩ := dvd_add h1x <| xa0 (K := K) (a := q24 x - 1) ⟨↑v⁻¹ * w, by
      rw [map_sub, map_one]; rw [← hv] at hgd hw; rw [hgd] at hw
      have h1 := congrArg ((↑v⁻¹ : R) * ·) hw
      rwa [mul_sub, ← mul_assoc, v.inv_mul, one_mul, mul_left_comm] at h1⟩
    exact ⟨z, eq_add_of_sub_eq' (by
      rw [sub_add_sub_cancel] at hz
      change (q24 u.1 : ℚ_[p]) - 1 = _
      simpa using congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) hz)⟩
  · let d := p ^ (m - 1) * (p - 1); let a : ℤ_[p] := 1 + p ^ m * z
    let sq : ∀ j, {x : ℤ_[p] // (p : ℤ_[p]) ^ (m + j) ∣ a * x ^ d - 1} :=
      Nat.rec ⟨1, z, by simp [a]⟩ fun j ⟨x, hx⟩ => let r := hx.choose; ⟨x * (1 + p ^ (j + 1) * r),
        by
          rw [mul_pow, ← mul_assoc, show m + j.succ = m + j + 1 by omega]
          exact x4e (-(p ^ (m + j) * r)) (by omega) hx
            (by simpa [← sub_eq_add_neg, add_comm (j + 1), ← add_assoc] using
              s2_tot hodd hm j.succ_pos r)
            (by rw [hx.choose_spec, add_neg_cancel]; exact dvd_zero _)⟩
    obtain ⟨w, hw⟩ := s2_lim (fun j => (sq j).1) fun j =>
      ⟨(sq j).1 * (sq j).2.choose, by change (sq j).1 * _ - _ = _; ring⟩
    have he : a * w ^ d = 1 := eq_of_sub_eq_zero <| tendsto_nhds_unique
      (((hw.pow d).const_mul a).sub tendsto_const_nhds) <| squeeze_zero_norm
        (fun j => by simpa [Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg] using
          (q13 p j _).mp ((pow_dvd_pow _ (by omega)).trans (sq j).2))
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p)))
    obtain ⟨v, hv⟩ := x8b fun h =>
      x76 (he ▸ dvd_mul_of_dvd_right (dvd_pow h (hdK ▸ Module.finrank_pos.ne')) a)
    refine ⟨Units.map ((x15 p K).toRingHom.comp q1e).toMonoidHom v⁻¹, ?_⟩
    change Algebra.norm ℚ_[p] (algebraMap ℚ_[p] K (v⁻¹ : ℤ_[p]ˣ).1) = _
    rw [Algebra.norm_algebraMap, hdK, hz, ← PadicInt.coe_pow]
    exact (congrArg (fun t : ℤ_[p] => (t : ℚ_[p])) (show (v⁻¹ : ℤ_[p]ˣ).1 ^ d = a by
      rw [← mul_one ((v⁻¹ : ℤ_[p]ˣ).1 ^ d), ← he, ← hv, mul_left_comm, ← mul_pow, v.inv_mul,
        one_pow, mul_one])).trans (by simp [a])
private noncomputable def x85 {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K] [Algebra ℚ_[p] K]
    [Field L] [Algebra ℚ_[p] L] [Algebra K L] [IsScalarTower ℚ_[p] K L] :
    s1_O p K →+* s1_O p L where
  toFun x := ⟨algebraMap K L x.1, (s1_Om p L).mpr <| let ⟨P, h, e⟩ := (s1_Om p K).mp x.2; ⟨P, h, by
    rw [← map_zero (algebraMap K L), ← e, eval₂_eq_sum_range, eval₂_eq_sum_range, map_sum]
    refine sum_congr rfl fun k _ => ?_; rw [map_mul, map_pow]; refine congrArg (· * _) ?_
    simp only [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]⟩⟩
  map_zero' := Subtype.ext (map_zero _); map_one' := Subtype.ext (map_one _)
  map_add' _ _ := Subtype.ext (map_add _ _ _); map_mul' _ _ := Subtype.ext (map_mul _ _ _)
private noncomputable def xa6 {p : ℕ} [Fact p.Prime] {K L : Type*} [Field K]
    [Algebra ℚ_[p] K] [Field L] [Algebra ℚ_[p] L] [Algebra K L] [IsScalarTower ℚ_[p] K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    s1_O p L →* s1_O p K :=
  have := IsScalarTower.of_algebraMap_eq (R := PadicInt.subring p) (S := K) (A := L) fun r =>
    IsScalarTower.algebraMap_apply ℚ_[p] K L r.1
  ⟨⟨fun x => ⟨Algebra.norm K x.1, (s1_Om p K).mpr (Algebra.isIntegral_norm K ((s1_Om p L).mp x.2))⟩,
    Subtype.ext (map_one _)⟩, fun a b => Subtype.ext (map_mul _ a.1 b.1)⟩
private lemma x79 {p d t : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (hdt : p * t = d + t)
    {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {π : s1_O p K} (u0 : (s1_O p K)ˣ)
    (hup : (p : s1_O p K) = u0 * π ^ d)
    (hmp : ∀ r {x : s1_O p K}, π ^ (d + r) ∣ x ↔ (p : s1_O p K) * π ^ r ∣ x)
    {a : (s1_O p K)ˣ} (ha : (p : s1_O p K) * π ^ (t + 1) ∣ a.1 - 1) :
    ∃ v : (s1_O p K)ˣ, a = (v ^ p)⁻¹ := by
  let RK := s1_O p K
  have hnx j (w : RK) (hw : (p : RK) * π ^ (t + 1 + j) ∣ a.1 * w ^ p - 1) :
      ∃ w' : RK, (p : RK) * π ^ (t + 1 + (j + 1)) ∣ a.1 * w' ^ p - 1 ∧ π ^ j ∣ w' - w := by
    obtain ⟨c, hc⟩ := hw; let r := t + 1 + j; let z := -(π ^ r * c)
    have hz : π ^ r ∣ z := ⟨-c, by dsimp [z]; ring⟩
    refine ⟨w * (1 + z), (hmp (r + 1)).mp ?_, -w * π ^ (t + 1) * c,
      by dsimp [z, r]; rw [pow_add]; ring⟩
    rw [mul_pow, ← mul_assoc, ← add_assoc]
    refine x4e (n := d + r) (p * z) (by dsimp [r]; omega) ((hmp r).mpr ⟨c, hc⟩) ?_
      ⟨0, by rw [hc, mul_zero]; dsimp only [z]; rw [mul_neg, ← mul_assoc, add_neg_cancel]⟩
    convert dvd_add ((hmp (r + 1)).mpr ((mul_dvd_mul_left _ ((pow_dvd_pow _ (by dsimp [r]; omega)
      ).trans (pow_mul π r 2 ▸ pow_dvd_pow_of_dvd hz 2))).trans (x8c hodd z)))
      ((pow_dvd_pow π (by
        obtain ⟨k, hk⟩ := hodd; have h1 := hp.out.one_lt; dsimp only [r]
        clear * - hdt hk h1; subst hk; nlinarith [Nat.zero_le (k * j)])).trans
        (pow_mul π r p ▸ pow_dvd_pow_of_dvd hz p)) using 1
    · rw [add_assoc]
    · ring
  let sq : ∀ j, {w : RK // (p : RK) * π ^ (t + 1 + j) ∣ a.1 * w ^ p - 1} :=
    Nat.rec ⟨1, by simpa only [Nat.zero_eq, add_zero, one_pow, mul_one] using ha⟩ fun j x =>
      ⟨(hnx j x.1 x.2).choose, (hnx j x.1 x.2).choose_spec.1⟩
  let _ := spectralNorm.normedField ℚ_[p] K; have _ := spectralNorm.completeSpace ℚ_[p] K
  let ρ := ‖(π : K)‖; have hρ {k} {x : RK} : π ^ k ∣ x → ‖(x : K)‖ ≤ ρ ^ k := fun ⟨q, e⟩ => by
    rw [e, Submonoid.coe_mul, norm_mul, SubmonoidClass.coe_pow, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) k) (x0b q.2)
  have hρ1 : ρ < 1 := lt_of_not_ge fun h => (Padic.norm_p_lt_one (p := p)).not_ge <|
    (one_le_pow₀ (n := d) h).trans <| by
      rw [← norm_pow, ← SubmonoidClass.coe_pow, show π ^ d = ↑u0⁻¹ * (p : RK) by
        rw [hup, u0.inv_mul_cancel_left], Submonoid.coe_mul, norm_mul, mul_comm,
        show ‖((p : RK) : K)‖ = ‖(p : ℚ_[p])‖ from
          (congrArg (spectralNorm ℚ_[p] K) (by simp)).trans (spectralNorm_extends (p : ℚ_[p]))]
      exact mul_le_of_le_one_right (norm_nonneg _) (x0b (↑u0⁻¹ : RK).2)
  obtain ⟨W, hW⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_geometric ρ 1 hρ1
    (f := fun j => ((sq j).1 : K)) fun j => by
      rw [dist_comm, dist_eq_norm, ← AddSubgroupClass.coe_sub, one_mul]
      exact hρ (hnx j (sq j).1 (sq j).2).choose_spec.2
  have he : a.1.1 * W ^ p = 1 := eq_of_sub_eq_zero <| tendsto_nhds_unique
    (((hW.pow p).const_mul _).sub tendsto_const_nhds) <| squeeze_zero_norm
      (fun j => show ‖((a.1 * (sq j).1 ^ p - 1 : RK) : K)‖ ≤ ρ ^ j from
        hρ ((pow_dvd_pow π (by omega)).trans ((hmp _).mpr (sq j).2)))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hρ1)
  have hw : a.1 * (⟨W, (s1_Om p K).mpr (IsIntegral.of_pow hp.out.pos (by
    rw [← one_mul (W ^ p), ← show (a⁻¹ : RKˣ).1.1 * a.1.1 = 1 from congrArg (·.1) a.inv_mul,
      mul_assoc, he, mul_one]; exact (s1_Om p K).mp a⁻¹.1.2))⟩ : RK) ^ p = 1 := Subtype.ext he
  obtain ⟨v, hv⟩ := (isUnit_pow_iff hp.out.ne_zero).mp (IsUnit.of_mul_eq_one_right a.1 hw)
  exact ⟨v, eq_inv_of_mul_eq_one_left (Units.ext (by change a.1 * v.1 ^ p = 1; rwa [hv]))⟩

private lemma x94 {p s : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (hs : 1 ≤ s)
    {K : Type*} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p ^ s)) (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set K) = ⊤)
    (hiK : s1_f p K = 1) {π : s1_O p K} (h0 : (π : K) ≠ 0) (h1 : q00 p K π = 1)
    {H : Subgroup (s1_O p K)ˣ}
    (hHM : H ≤ (Units.map ((PadicInt.toZModPow s.succ).toMonoidHom.comp
      (q24 (p := p) (K := K)))).ker)
    (hhi : ∀ u : _ˣ, π ^ p ^ s ∣ u.1 - 1 → u ∈ H)
    (hlo : ∀ u : _ˣ, ∀ k < p ^ s - 1, ∃ h ∈ H, π ^ (k + 1) ∣ (u * h).1 - 1) :
    H = (Units.map ((PadicInt.toZModPow s.succ).toMonoidHom.comp
      (q24 (p := p) (K := K)))).ker := by
  let φ := Units.map ((PadicInt.toZModPow s.succ).toMonoidHom.comp (q24 (p := p) (K := K)))
  have : 3 ≤ p ^ s := (by have := hp.out.two_le; obtain ⟨_, rfl⟩ := hodd; omega : 3 ≤ p).trans
    (Nat.le_self_pow (by omega) p); let m := p ^ s - 1
  obtain ⟨w, hwe⟩ := x29 h0 h1 (dvd_pow_self π (by omega : m ≠ 0))
  have hsj : Function.Surjective fun c : Fin p => QuotientGroup.mk (s := H) (w⁻¹ ^ c.1) := fun q =>
    let ⟨u, hu⟩ := QuotientGroup.mk_surjective q; hu ▸ by
      obtain ⟨h, hh, hv⟩ := hlo u (m - 1) (by omega); rw [show m - 1 + 1 = m by omega] at hv
      obtain ⟨c, hc⟩ := x2a hiK h0 h1 hv; refine ⟨c, QuotientGroup.eq.mpr ?_⟩
      rw [inv_pow, inv_inv, mul_comm _ u, ← mul_inv_cancel_right (u * w ^ c.1) h, mul_right_comm u]
      exact mul_mem (hhi _ (by
        rw [show p ^ s = m + 1 by omega]; exact x4e _ (by omega) hv
          (by rw [Units.val_pow_eq_pow_val, hwe]; exact (pow_dvd_pow π (by omega)).trans (pow_mul π
            m 2 ▸ x8d _ _)) hc)) (inv_mem hh)
  choose f' hf using fun c : Fin p =>
    (Set.ext_iff.mp (cyclotomic_padic_unit_norm_eq p hodd hs K hζ hgen) _).mpr ⟨c.1, rfl⟩
  let f c := Units.map (x15 p K).symm.toRingHom.toMonoidHom (f' c)
  have hv c : ((φ (f c) : _ˣ) : ZMod (p ^ (s + 1))).val = 1 + p ^ s * c.1 := by
    change (PadicInt.toZModPow _ _).val = _
    rw [show q24 (f c).1 = (1 + p ^ s * c.1 : ℕ) from
      Subtype.ext ((hf c).trans (by push_cast; rfl)), map_natCast, ZMod.val_natCast_of_lt
      (lt_of_lt_of_le (Nat.add_lt_add_right (one_lt_pow₀ hp.out.one_lt (Nat.ne_of_gt hs)) _)
        (by rw [pow_succ, add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ c.2))]
  have : Finite (_ ⧸ H) := .of_surjective _ hsj
  have h2 : H.index ≤ p := by simpa [Subgroup.index] using Nat.card_le_card_of_surjective _ hsj
  have h3 : p ≤ φ.ker.index :=
    (Nat.card_le_card_of_injective (fun c => QuotientGroup.mk (s := φ.ker) (f c)) fun a b h =>
      Fin.ext <| by
        have e : (φ (f a))⁻¹ * φ (f b) = 1 := by simpa using (QuotientGroup.eq.mp h : φ _ = 1)
        have h' := congrArg (fun x : _ˣ => x.1.val) (eq_of_inv_mul_eq_one e)
        rw [hv a, hv b] at h'; exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos s)
          (Nat.add_left_cancel h')).trans_eq' (Nat.card_fin p)
  let a := H.relIndex φ.ker; have h1 : a * φ.ker.index = H.index := Subgroup.relIndex_mul_index hHM
  refine hHM.antisymm (Subgroup.relIndex_eq_one.mp (by_contra fun (h : a ≠ 1) => ?_))
  rcases (by omega : a = 0 ∨ 2 ≤ a) with e | e
  · exact Nat.card_pos.ne' (by
    simpa only [Subgroup.index, e, Nat.succ_eq_add_one,
      zero_mul] using h1.symm)
  · have hp0 := hp.out.pos; clear_value a; clear * - e h1 h2 h3 hp0; nlinarith
private lemma x66 (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p) {s : ℕ} (hs : 1 ≤ s)
    (K L : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] [Algebra K L]
    [IsScalarTower ℚ_[p] K L] [FiniteDimensional K L] [IsGalois K L]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ s)) (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set K) = ⊤)
    {ξL : L} (hξ1 : IsPrimitiveRoot ξL (p ^ (s + 1)))
    (hgL : Algebra.adjoin ℚ_[p] ({ξL} : Set L) = ⊤) (hξp : ξL ^ p = algebraMap K L ζ)
    (hdL : Module.finrank K L = p) (σ : Gal(L/K))
    (hσξ : ∀ j : ℕ, (σ ^ j) ξL = algebraMap K L ((ζ ^ p ^ (s - 1)) ^ j) * ξL)
    (hnp : ∀ y : L, algebraMap K L (Algebra.norm K y) = ∏ j : ZMod p, (σ ^ j.val) y)
    (hka : ∀ {j}, 1 ≤ j → j < p → ∀ a b : K,
      Algebra.norm K (algebraMap K L a + algebraMap K L b * ξL ^ j) = a ^ p + b ^ p * ζ ^ j) :
    (∀ ϖ : K, IsUniformizer p K ϖ →
      ((∃ y : L, y ≠ 0 ∧ Algebra.norm K y = ϖ) ↔
        ∃ z : ℤ_[p],
          Algebra.norm ℚ_[p] ϖ = (p : ℚ_[p]) * (1 + (p : ℚ_[p]) ^ (s + 1) * (z : ℚ_[p])))) ∧
    (∀ c : Fin p, let ϖc : K := (1 + (c.1 : K) * (p : K)) * (1 - ζ)
      IsUniformizer p K ϖc ∧
      ((∃ y : L, y ≠ 0 ∧ Algebra.norm K y = ϖc) ↔ c = 0)) := by
  classical
  have := Module.Free.of_divisionRing ℚ_[p] K; have := Module.Free.of_divisionRing ℚ_[p] L
  have := Module.Free.of_divisionRing K L
  let t := p ^ (s - 1); have hp0 := hp.out.pos; have hp1 := hp.out.one_lt
  have hpn := hp.out.ne_zero; let d := t * (p - 1); have ht0 : 0 < t := pow_pos hp0 _
  have hp3 : 3 ≤ p := by obtain ⟨_, rfl⟩ := hodd; omega
  have hps : p * t = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
  have hsd : d + t = p ^ s := by
    dsimp [d]; rw [Nat.mul_sub_left_distrib, mul_one, mul_comm t, hps]
    exact Nat.sub_add_cancel (hps ▸ Nat.le_mul_of_pos_left t hp0)
  obtain ⟨hdK, hnK, hn0, hiK, hrK, hu0, _⟩ := w04 p hodd hs K hζ hgen
  have _ := hnK; have _ : IsGalois ℚ_[p] K := ⟨⟩
  obtain ⟨_, _, hnL, _, _, huL, _⟩ := w04 p hodd s.succ_pos L hξ1 hgL
  let RK := s1_O p K; let RL := s1_O p L
  let ζR : RK := x32 (pow_ne_zero s hpn) hζ.pow_eq_one; let π : RK := 1 - ζR
  let ζ₁ := ζR ^ t; have hζ₁ : IsPrimitiveRoot (ζ₁ : K) p := w0b hp.out hs hζ
  let ξR : RL := x32 (pow_ne_zero (s + 1) hpn) hξ1.pow_eq_one; let πL : RL := 1 - ξR
  obtain ⟨h0, h1⟩ := (q14 p K π.1).mp hu0
  obtain ⟨hL0, hL1⟩ := (q14 p L πL.1).mp huL
  let mR : RK →+* RL := x85; let nR : RL →* RK := xa6
  have hnπ : nR πL = π := Subtype.ext <| by
    change Algebra.norm K (1 - ξL) = 1 - ζ; have h := hka le_rfl hp1 1 (-1)
    rwa [map_one, map_neg, map_one, pow_one, pow_one, neg_one_mul, ← sub_eq_add_neg, one_pow,
      hodd.neg_one_pow, neg_one_mul, ← sub_eq_add_neg] at h
  have hπ : πL ∣ mR π := by
    rw [show mR π = 1 - ξR ^ p from Subtype.ext
      (by change algebraMap K L (1 - ζ) = 1 - ξL ^ p; rw [map_sub, map_one, hξp])]
    exact (one_pow p : (1 : RL) ^ p = 1) ▸ sub_dvd_pow_sub_pow (1 : RL) ξR p
  let nU := Units.map nR; let H := nU.range; obtain ⟨u0, hup⟩ := x75 h0 h1; rw [hrK] at hup
  have hKp (v : RKˣ) : v ^ p ∈ H := ⟨Units.map mR.toMonoidHom v, Units.ext (Subtype.ext (by
      rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow]
      exact (Algebra.norm_algebraMap v.1.1).trans (by rw [hdL])))⟩
  have hmp r {x : RK} : π ^ (d + r) ∣ x ↔ (p : RK) * π ^ r ∣ x := by
    rw [pow_add, hup, mul_assoc]; exact ⟨fun ⟨c, e⟩ => ⟨↑u0⁻¹ * c, by
      rw [e, ← mul_assoc _ _ c, mul_right_comm (u0 : RK), u0.mul_inv, one_mul]⟩,
      fun ⟨c, e⟩ => ⟨u0 * c, by rw [e, mul_comm (u0 : RK), mul_assoc]⟩⟩
  have hsub {r} (hr : 1 ≤ r) (x : RK) (hx : π ^ r ∣ x) :
      π ^ (d + r + 1) ∣ (1 + x) ^ p - (1 + p * x + x ^ p) :=
    (hmp (r + 1)).mpr <| (mul_dvd_mul_left _ ((pow_dvd_pow _ (by omega)).trans
      (pow_mul π r 2 ▸ pow_dvd_pow_of_dvd hx 2))).trans (x8c hodd x)
  have hhi (u : RKˣ) (hu : π ^ p ^ s ∣ u.1 - 1) : u ∈ H := by
    obtain ⟨q, hq⟩ := (hmp t).mp (hsd.symm ▸ hu); let y := -(π ^ t * q)
    have hy : π ^ t ∣ y := ⟨-q, by dsimp [y]; ring⟩
    obtain ⟨v0, hv0⟩ := x29 hL0 hL1 (dvd_mul_left πL (mR y)); let u' := u * nU v0
    have hu' : (p : RK) * π ^ (t + 1) ∣ u'.1 - 1 := (hmp _).mp <| by
      rw [← add_assoc, hsd]; refine x4e (n := p ^ s) (p * y) (Nat.one_le_pow _ _ hp0) hu ?_
        ⟨0, by rw [hq, mul_zero]; dsimp only [y]; ring⟩
      rw [show (nU v0).1 = (1 + y) ^ p - y ^ p + y ^ p * π from Subtype.ext (by
        have h := hka le_rfl hp1 (1 + y.1) (-y.1); rw [hodd.neg_pow, pow_one] at h
        have hv : (v0.1 : L) = algebraMap K L (1 + y.1) + algebraMap K L (-y.1) * ξL := by
          rw [show (v0.1 : L) = (1 + mR y * πL : RL).1 from congrArg (·.1) hv0]
          change (1 : L) + algebraMap K L y.1 * (1 - ξL) = _; push_cast; ring
        exact (congrArg (Algebra.norm K) hv).trans (h.trans (by
          change _ = (1 + y.1) ^ p - y.1 ^ p + y.1 ^ p * (1 - ζ); ring)))]
      have h2 : π ^ (p ^ s + 1) ∣ y ^ p * π := by
        rw [← hps, mul_comm p t, pow_succ, pow_mul]
        exact mul_dvd_mul_right (pow_dvd_pow_of_dvd hy p) π
      convert dvd_add (hsd ▸ hsub ht0 y hy) h2 using 1; ring
    obtain ⟨v, huv⟩ := x79 hodd (hps.trans hsd.symm) u0 hup hmp hu'
    rw [← mul_inv_cancel_right u (nU v0)]; change u' * _ ∈ H
    rw [huv]; exact mul_mem (inv_mem (hKp v)) (inv_mem ⟨v0, rfl⟩)
  have hlo (u : RKˣ) : ∀ k < p ^ s - 1, ∃ h ∈ H, π ^ (k + 1) ∣ (u * h).1 - 1 :=
    Nat.rec (fun _ => ⟨u⁻¹ ^ p, hKp u⁻¹, (pow_one π).symm ▸ (q0d.mp <| by
      have _ := x77 h0 h1
      obtain ⟨c, hc⟩ := x2a hiK h0 h1 (n := 0) (x := -(u⁻¹).1)
        ⟨-(u⁻¹).1, by rw [pow_zero, one_mul]⟩
      have e : Ideal.Quotient.mk (.span {π}) (u⁻¹).1 = ZMod.castHom dvd_rfl _ (c.1 : ZMod p) := by
        rw [map_natCast, ← neg_add_eq_zero, ← map_neg,
          ← map_natCast (Ideal.Quotient.mk (.span {π})),
          ← map_add]; exact q0d.mpr (by rwa [pow_zero, mul_one, pow_one] at hc)
      rw [show u * u⁻¹ ^ p = u⁻¹ ^ (p - 1) by
        rw [← mul_inv_cancel_left u (u⁻¹ ^ (p - 1)), ← pow_succ', Nat.sub_add_cancel hp.out.one_le],
        Units.val_pow_eq_pow_val, map_sub, map_one, map_pow, e, ← map_pow,
        ZMod.pow_card_sub_one_eq_one fun h =>
          (q38 h0 h1).mp u⁻¹.isUnit (q0d.mp (by rw [e, h, map_zero])),
        map_one, sub_self])⟩) fun k ih hk => by
      let n := k + 1; obtain ⟨h, hh, hv⟩ := ih (by omega); let r := n / p
      obtain ⟨c, hc⟩ := x2a hiK h0 h1 hv; have hna : p * r + n % p = n := Nat.div_add_mod n p
      have hdg : n + 1 ≤ d + r := by
        have h2 := Nat.mod_lt n hp0
        have hrt : r + 1 ≤ t := Nat.lt_of_mul_lt_mul_left (a := p)
          (lt_of_le_of_lt (Nat.mul_div_le n p) (by dsimp only [n]; clear * - hk hps; omega))
        rcases hrt.eq_or_lt with hr1 | hr1
        · dsimp only [n] at hna h2 ⊢; clear_value r d; clear * - hr1 hk hsd hps hna h2; omega
        · have h1 := Nat.mul_le_mul_right (p - 1) (show r + 2 ≤ t from hr1)
          have h3 := Nat.le_mul_of_pos_left r hp0
          have h4 : (r + 2) * (p - 1) + r = p * r + 2 * p - 2 := by
            rw [Nat.mul_sub_left_distrib, mul_one, add_mul, mul_comm r p]
            clear_value r; clear * - h3 hp3; omega
          dsimp only [d, n] at h1 h2 hna ⊢; clear_value r; clear * - h1 h2 h4 hna hp3; omega
      suffices ∃ v : RLˣ, π ^ (n + 1) ∣ nR v.1 - (1 + c.1 * π ^ n) from let ⟨v, hvn⟩ := this
        ⟨h * nU v, mul_mem hh ⟨v, rfl⟩, mul_assoc u h _ ▸ x4e _ k.succ_pos hv hvn hc⟩
      rcases eq_or_ne r 0 with hr0 | hr0
      · let f := 1 + C (c.1 : ℤ_[p]) * (1 - X) ^ n
        obtain ⟨v, hv1⟩ := x29 hL0 hL1
          (dvd_mul_of_dvd_right (dvd_pow_self πL k.succ_ne_zero) (c.1 : RL))
        obtain ⟨q, hq⟩ := x86 h0 h1 hζ₁
          ((one_pow t : (1 : RK) ^ t = 1) ▸ sub_dvd_pow_sub_pow (1 : RK) ζR t) f le_rfl
        have he := congrArg (fun g => (g.map mR).eval ξR)
          (xa1 (x38 (T := RK) hζ₁) (f.map q1e))
        rw [expand_eq_comp_X_pow, Polynomial.map_comp, Polynomial.map_pow, map_X, eval_comp,
          eval_pow, eval_X, show ξR ^ p = mR ζR from Subtype.ext hξp, eval_map, eval₂_at_apply,
          ← coe_mapRingHom mR, map_prod, eval_prod] at he
        have hnv : nR v.1 = _ := Subtype.ext ((algebraMap K L).injective <| by
          change algebraMap K L (Algebra.norm K v.1.1) = (mR _).1
          rw [hnp, he, SubmonoidClass.coe_finsetProd]; refine prod_congr rfl fun j _ => Eq.trans
            (b := 1 + (c.1 : L) * (1 - algebraMap K L ((ζ ^ t) ^ j.val) * ξL) ^ n)
            (by rw [congrArg (·.1) hv1]; change (σ ^ j.val) (1 + (c.1 : L) * (1 - ξL) ^ n) = _
                rw [map_add, map_one, map_mul, map_natCast, map_pow, map_sub, map_one, hσξ])
            (by simp [coe_mapRingHom, f, n, mR, x85, ζR, ζ₁, ξR, x32]))
        exact ⟨v, ((pow_dvd_pow _ (hr0 ▸ hdg)).trans (hup ▸ dvd_mul_left _ _)).trans ⟨q.eval ζR, by
          rw [hnv]; simpa [f, π] using congrArg (·.eval ζR) hq⟩⟩
      · let D := π ^ (p * r); let P z := ∃ v : RLˣ, π ^ (n + 1) ∣ nR v.1 - (1 + D * z)
        have hD : π ^ (n + 1) ∣ D * D := pow_add π _ _ ▸ pow_dvd_pow π (by
          have h1 := Nat.mod_lt n hp0; have h2 := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hr0)
          dsimp only [n] at h1 hna ⊢; clear_value r; clear * - h1 h2 hna; omega)
        have halg (x y a b u q1 q2 w m : RK)
            (e1 : x - (1 + u * a) = m * q1) (e2 : y - (1 + u * b) = m * q2) (ew : u * u = m * w) :
            x * y - (1 + u * (a + b)) = m * (q1 * y + q2 * (1 + u * a) + w * (a * b)) := by
          calc x * y - (1 + u * (a + b)) = (x - (1 + u * a)) * y +
              (1 + u * a) * (y - (1 + u * b)) + u * u * (a * b) := by ring
            _ = _ := by rw [e1, e2, ew]; ring
        have hadd {a b} : P a → P b → P (a + b) := fun ⟨v, q, e⟩ ⟨v', q', e'⟩ =>
          let ⟨w, hw⟩ := hD; ⟨v * v', _, show nR (v.1 * v'.1) - _ = _ from
            (congrArg (· - _) (map_mul nR v.1 v'.1)).trans (halg _ _ _ _ _ _ _ _ _ e e' hw)⟩
        have hpz : P 0 := ⟨1, 0, by
          rw [Units.val_one, map_one, mul_zero, add_zero, sub_self, mul_zero]⟩
        have hnat {z} (hz : P z) : ∀ l : ℕ, P (l * z) :=
          Nat.rec (by rwa [Nat.cast_zero, zero_mul]) fun l ih => by
            rw [Nat.cast_succ, add_one_mul]; exact hadd ih hz
        have hmon {j} (hj : j < p) : P ((-1) ^ j * ζR ^ j) := by
          let x : RK := (-1) ^ j * π ^ r; have hx : π ^ r ∣ x := dvd_mul_left _ _
          obtain ⟨v, hv1⟩ := x29 hL0 hL1 (y := mR x * ξR ^ j) (by
            rw [map_mul, map_pow, map_pow]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hπ hr0) _) _)
          refine ⟨v, ?_⟩; rcases eq_or_ne j 0 with rfl | _
          · rw [show nR v.1 = (1 + x) ^ p from Subtype.ext (by
                rw [hv1, pow_zero, mul_one, ← map_one mR, ← map_add]
                exact (Algebra.norm_algebraMap (1 + x).1).trans (by rw [hdL]; rfl)),
              show D * _ = x ^ p by
                simp only [D, x, pow_zero, one_mul, mul_one, ← pow_mul,
                  mul_comm p r]]
            convert dvd_add ((pow_dvd_pow _ (by omega)).trans (hsub (Nat.pos_of_ne_zero hr0) x hx))
              ((pow_dvd_pow _ hdg).trans ((hmp r).mpr (mul_dvd_mul_left _ hx))) using 1; ring
          · refine ⟨0, ?_⟩; rw [mul_zero, sub_eq_zero, hv1, ← map_one mR]; refine Subtype.ext ?_
            refine (hka (by omega) hj 1 x.1).trans ?_
            change 1 ^ p + ((-1 : K) ^ j * π.1 ^ r) ^ p * _ = 1 + π.1 ^ (p * r) * ((-1) ^ j * ζ ^ j)
            rw [one_pow, mul_pow, pow_right_comm (-1 : K), hodd.neg_one_pow, ← pow_mul, mul_comm r]
            ring
        rw [show (c.1 : RK) * π ^ n = D * (c.1 * π ^ (n % p)) by
          nth_rw 1 [← hna]; rw [pow_add, mul_left_comm]]; change P _
        rw [show π = -1 * ζR + 1 by ring, add_pow, mul_sum]
        refine sum_induction _ P (fun _ _ => hadd) hpz fun j hj => ?_
        rw [one_pow, mul_one, mul_pow, mul_comm (_ * _), ← mul_assoc, ← Nat.cast_mul]
        exact hnat (hmon (by have := mem_range.mp hj; have := Nat.mod_lt n hp0; omega)) _
  let φ := Units.map ((PadicInt.toZModPow s.succ).toMonoidHom.comp (q24 (p := p) (K := K)))
  let M := φ.ker; have hpQ : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hpn
  have hHM : H ≤ M := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨z, hz⟩ := (Set.ext_iff.mp (cyclotomic_padic_unit_norm_eq p hodd s.succ_pos L hξ1
      hgL) _).mp ⟨Units.map (x15 p L).toRingHom.toMonoidHom v, rfl⟩
    exact s2_ker.mpr ⟨z, (Algebra.norm_norm (S := K) (a := (v : L))).trans hz⟩
  have hHMe := x94 hodd hs hζ hgen hiK h0 h1 hHM hhi hlo
  have hI ϖ (hϖ : IsUniformizer p K ϖ) : (∃ y : L, y ≠ 0 ∧ Algebra.norm K y = ϖ) ↔
      ∃ z : ℤ_[p], Algebra.norm ℚ_[p] ϖ = p * (1 + (p : ℚ_[p]) ^ (s + 1) * z) := by
    obtain ⟨a0, a1⟩ := (q14 p K ϖ).mp hϖ
    refine ⟨fun ⟨y, hy0, hy⟩ => ?_, fun ⟨z, hz⟩ => ?_⟩
    · obtain ⟨v, hv⟩ := x59 hL0 hL1 hy0
      obtain ⟨u1, uv⟩ := (x08 p K _).mp (nU v).isUnit
      have he : Algebra.norm K πL.1 = π.1 := congrArg (·.1) hnπ
      have hπn : ∀ k : ℤ, Algebra.norm K (πL.1 ^ k) = π.1 ^ k
        | (k : ℕ) => by rw [zpow_natCast, zpow_natCast, map_pow, he]
        | .negSucc n => by
            have hK0 := pow_ne_zero (n + 1) h0; rw [zpow_negSucc, zpow_negSucc]
            exact mul_left_cancel₀ hK0 (by rw [mul_inv_cancel₀ hK0, ← he, ← map_pow, ← map_mul,
              mul_inv_cancel₀ (pow_ne_zero _ hL0), map_one])
      rw [← hy, hv, map_mul, hπn, show Algebra.norm K v.1.1 = (nU v).1.1 from rfl,
        nV_m p K u1 (zpow_ne_zero _ h0), uv, zero_add, x9d h0 h1] at a1
      obtain ⟨z, hz⟩ := s2_ker.mp (hHM ⟨v, rfl⟩); have hnL' : Algebra.norm ℚ_[p] πL.1 = p := hnL
      refine ⟨z, by rw [← hy, Algebra.norm_norm (S := K), hv, a1, zpow_one, map_mul, hnL',
        mul_comm, ← Algebra.norm_norm (S := K), show Algebra.norm K v.1.1 = (nU v).1.1 from rfl,
        hz]⟩
    · obtain ⟨u, hu⟩ := x59 h0 h1 a0; rw [a1, zpow_one] at hu
      have hnπ' : Algebra.norm ℚ_[p] π.1 = p := hn0; obtain ⟨v, hv⟩ : u ∈ H := hHMe ▸ s2_ker.mpr
        ⟨z, mul_left_cancel₀ hpQ (by rw [← hnπ', ← map_mul, mul_comm π.1, ← hu, hz, hnπ'])⟩
      exact ⟨v * πL.1, mul_ne_zero ((x08 p L _).mp v.isUnit).1 hL0, by
        rw [map_mul, show Algebra.norm K v.1.1 = u.1.1 from congrArg (·.1.1) hv,
          show Algebra.norm K πL.1 = π.1 from congrArg (·.1) hnπ, ← hu]⟩
  refine ⟨hI, fun c => ?_⟩
  let zc : ℤ_[p] := 1 + p ^ 1 * c.1; let zI := q1e (p := p) (K := K)
  have hK : 1 + (c.1 : K) * p = zI zc := by simp [zI, zc, q1e, mul_comm]
  obtain ⟨a0, av⟩ := (x08 p K _).mp
    ((x9e le_rfl (c.1 : ℤ_[p])).map zI)
  have hu := (q14 p K ((1 + (c.1 : K) * p) * π.1)).mpr
    ⟨mul_ne_zero (hK ▸ a0) h0, by rw [hK, nV_m p K a0 h0, av, h1, zero_add]⟩
  have hnπ0 : Algebra.norm ℚ_[p] π.1 = p := hn0
  refine ⟨hu, (hI _ hu).trans ⟨fun ⟨z, hz⟩ => Fin.ext <| by_contra fun (hc : c.1 ≠ 0) =>
    Nat.not_dvd_of_pos_of_lt (by omega) c.2 <| (ZMod.natCast_eq_zero_iff c.1 p).mp <| by
      rw [map_mul, hnπ0, mul_comm _ (p : ℚ_[p]), mul_right_inj' hpQ, hK,
        show (zI zc : K) = algebraMap ℚ_[p] K zc from rfl, Algebra.norm_algebraMap, hdK] at hz
      have hd : (p : ℤ_[p]) ^ s * p ∣ p ^ s * c.1 := pow_succ (p : ℤ_[p]) s ▸ by
        have h1 : (p : ℤ_[p]) ^ (s + 1) ∣ zc ^ d - 1 :=
          ⟨z, Subtype.ext (by push_cast; exact sub_eq_of_eq_add' hz)⟩
        convert dvd_sub (add_comm 1 s ▸ s2_tot hodd hs le_rfl (c.1 : ℤ_[p])) h1 using 1
        rw [Nat.add_sub_cancel]; dsimp only [zc, d, t]; ring
      simpa using x25.mpr
        ((mul_dvd_mul_iff_left (pow_ne_zero s (Nat.cast_ne_zero.mpr hpn))).mp hd),
    fun h => h ▸ ⟨0, by simp [π, ζR, x32, hn0]⟩⟩⟩

/-- Uniformizer norm dichotomy for `L = K(ζ_{p^{s+1}})` over `K = ℚ_[p](ζ_{p^s})` (`Odd p`). -/
theorem cyclotomic_uniformizer_norm_dichotomy (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s : ℕ} (hs : 1 ≤ s) (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ s)) (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set K) = ⊤)
    {ξ : AlgebraicClosure K} (hξ : ξ ^ p = algebraMap K (AlgebraicClosure K) ζ) :
    (∀ ϖ : K, IsUniformizer p K ϖ →
      ((∃ y : IntermediateField.adjoin K ({ξ} : Set (AlgebraicClosure K)),
          y ≠ 0 ∧ Algebra.norm K y = ϖ) ↔
        ∃ z : ℤ_[p],
          Algebra.norm ℚ_[p] ϖ = (p : ℚ_[p]) * (1 + (p : ℚ_[p]) ^ (s + 1) * (z : ℚ_[p])))) ∧
    (∀ c : Fin p, let ϖc : K := (1 + (c.1 : K) * (p : K)) * (1 - ζ)
      IsUniformizer p K ϖc ∧
      ((∃ y : IntermediateField.adjoin K ({ξ} : Set (AlgebraicClosure K)),
          y ≠ 0 ∧ Algebra.norm K y = ϖc) ↔ c = 0)) := by
  classical
  let L := IntermediateField.adjoin K ({ξ} : Set (AlgebraicClosure K)); let t := p ^ (s - 1)
  have hp0 := hp.out.pos; have hp1 := hp.out.one_lt; have hpn := hp.out.ne_zero
  let d := t * (p - 1); have ht0 : 0 < t := by positivity
  have hp3 : 3 ≤ p := by obtain ⟨_, rfl⟩ := hodd; omega
  have hps : p * t = p ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs]
  have hsd : d + t = p ^ s := by
    dsimp [d]; rw [Nat.mul_sub_left_distrib, mul_one, mul_comm t, hps]
    exact Nat.sub_add_cancel (hps ▸ Nat.le_mul_of_pos_left t hp0)
  obtain ⟨hdK, hnK, hn0, hiK, hrK, hu0, _⟩ := w04 p hodd hs K hζ hgen
  have _ := hnK; have _ : IsGalois ℚ_[p] K := ⟨⟩
  have _ := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let ξL : L := ⟨ξ, IntermediateField.mem_adjoin_simple_self K ξ⟩
  have hξp : ξL ^ p = algebraMap K L ζ := Subtype.ext hξ
  have hpr {A : Type _} [Field A] [Algebra K A] {y : A} (hy : y ^ p = algebraMap K A ζ) :
      IsPrimitiveRoot y (p ^ (s + 1)) :=
    x26 hp.out (by rw [pow_succ', pow_mul, hy, ← map_pow, hζ.pow_eq_one, map_one])
      fun h => (Nat.pow_lt_pow_right hp1 (by omega : s - 1 < s)).not_ge <| Nat.le_of_dvd ht0 <|
        hζ.dvd_of_pow_eq_one _ <| (algebraMap K A).injective <| by
          rw [map_pow, ← hy, ← pow_mul, hps, h, map_one]
  have hξ1 := hpr hξp; let ζ₁ := ζ ^ t; have hζ₁ := w0b hp.out hs hζ
  obtain ⟨hdL, hnmL, σ, _, hσp⟩ := q21 hp.out hζ₁ (fun _ hy => (hdK ▸
    x4a p hodd s.succ_pos K (hpr (A := K) (by simpa using hy))).not_gt
    (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp1 (by omega)) (by omega))) hξ
  have : FiniteDimensional K L := .of_finrank_pos (hdL ▸ hp0); have _ := hnmL
  have : IsGalois K L := ⟨⟩; let aL := ((algebraMap K L).comp (algebraMap ℚ_[p] K)).toAlgebra
  let _ := @Algebra.toModule ℚ_[p] L _ _ aL; have _ := @IsScalarTower.of_algebraMap_eq ℚ_[p] K L
    _ _ _ _ _ aL fun _ => rfl; have _ : FiniteDimensional ℚ_[p] L := Module.Finite.trans K L
  have hgL : Algebra.adjoin ℚ_[p] ({ξL} : Set L) = ⊤ := by
    let F := IntermediateField.adjoin ℚ_[p] ({ξL} : Set L)
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsIntegral.isIntegral ξL).isAlgebraic]
    refine top_unique fun x _ => show x ∈ F.toSubalgebra.toSubmodule from
      Submodule.eq_top_of_finrank_eq
        ((Submodule.finrank_le F.toSubalgebra.toSubmodule).antisymm ?_) ▸ Submodule.mem_top
    have := Module.Free.of_divisionRing ℚ_[p] K; have := Module.Free.of_divisionRing K L
    rw [← Module.finrank_mul_finrank ℚ_[p] K L, hdK, show Module.finrank K L = p from hdL,
      mul_comm _ p, ← mul_assoc, hps]
    exact x4a p hodd s.succ_pos F
      (x38 (T := F.toSubring) (x := ⟨ξL, IntermediateField.mem_adjoin_simple_self _ _⟩) hξ1)
  obtain ⟨_, _, hnL, _, _, huL, _⟩ := w04 p hodd s.succ_pos L hξ1 hgL
  have hσξ j : (σ ^ j) ξL = algebraMap K L (ζ₁ ^ j) * ξL := Subtype.ext (congrArg (·.1) (hσp j))
  have hnp y : algebraMap K L (Algebra.norm K y) = ∏ j : ZMod p, (σ ^ j.val) y :=
    (Algebra.norm_eq_prod_automorphisms K y).trans (Equiv.prod_comp (.ofBijective _
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => ZMod.val_injective p <|
        hζ₁.injOn_pow (mem_range.mpr i.val_lt) (mem_range.mpr j.val_lt) <| (algebraMap K
          L).injective <| mul_right_cancel₀ (hξ1.ne_zero (by positivity)) ((hσξ _).symm.trans
          ((congrArg (· ξL) h).trans (hσξ _))), by
        rw [ZMod.card, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, hdL]⟩)) _).symm
  have hka {j} (h1 : 1 ≤ j) (hj : j < p) (a b : K) :
      Algebra.norm K (algebraMap K L a + algebraMap K L b * ξL ^ j) = a ^ p + b ^ p * ζ ^ j :=
    (algebraMap K L).injective <| by
      have hL := (hζ₁.pow_of_coprime j (hp.out.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt h1 hj)).symm).map_of_injective (algebraMap K L).injective
      rw [hnp, map_add, map_mul, map_pow, map_pow, map_pow _ ζ, ← hξp, pow_right_comm ξL,
        ← mul_pow, hL.pow_add_pow_eq_prod_add_mul (algebraMap K L a) (algebraMap K L b * ξL ^ j)
          hodd, x9f hp0 hL, prod_image fun _ x _ y => hL.injOn_pow x y,
        ← Fin.prod_univ_eq_prod_range, x43 fun i => (σ ^ i) _]
      exact prod_congr rfl fun i _ => by
        simp only [ζ₁, map_add, map_mul, map_pow, hσξ, ← pow_mul]
        rw [(σ ^ i.1).commutes, (σ ^ i.1).commutes]; ring
  exact x66 p hodd hs K L hζ hgen hξ1 hgL hξp hdL σ hσξ hnp hka

end CyclotomicUnitNorms
private lemma q2c (p n : ℕ) [Fact p.Prime] (a b : ℤ_[p]) :
    (p : ℤ_[p]) ^ n ∣ (a - b) ↔ PadicInt.toZModPow n a = PadicInt.toZModPow n b := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow n, RingHom.mem_ker, map_sub, sub_eq_zero]
private lemma x19 {p k n : ℕ} [Fact p.Prime] {d : ℝ} {a b : ℤ_[p]}
    (hn : (p : ℝ) ^ (-(n : ℤ)) < d) (hk : n ≤ k) (h : (p : ℤ_[p]) ^ k ∣ (a - b)) : dist a b < d :=
  (dist_eq_norm a b).symm ▸
    ((q13 p n _).mp (dvd_trans (pow_dvd_pow _ hk) h)).trans_lt hn
private lemma x3b {G : Type*} [Group G] {s : Set G} {p : G → Prop}
    (hmem : ∀ x ∈ s, p x) (hone : p 1)
    (hconj : ∀ g x, x ∈ Subgroup.normalClosure s → p x → p (g * x * g⁻¹))
    (hmul : ∀ x y, x ∈ Subgroup.normalClosure s → y ∈ Subgroup.normalClosure s →
      p x → p y → p (x * y))
    (hinv : ∀ x, x ∈ Subgroup.normalClosure s → p x → p x⁻¹)
    {z : G} (hz : z ∈ Subgroup.normalClosure s) : p z :=
  let H : Subgroup G := ⟨⟨⟨{w | w ∈ Subgroup.normalClosure s ∧ p w},
    fun a b => ⟨mul_mem a.1 b.1, hmul _ _ a.1 b.1 a.2 b.2⟩⟩, ⟨one_mem _, hone⟩⟩,
    fun a => ⟨inv_mem a.1, hinv _ a.1 a.2⟩⟩
  have : H.Normal :=
    ⟨fun _ h g => ⟨Subgroup.Normal.conj_mem inferInstance _ h.1 g, hconj g _ h.1 h.2⟩⟩
  ((Subgroup.normalClosure_le_normal fun _ h =>
    ⟨Subgroup.subset_normalClosure h, hmem _ h⟩ : _ ≤ H) hz).2
private lemma x05 {M : Type*} [CommMonoid M] {ζ : M} {n a b : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (ha : a < n) (hb : b < n) (h : ζ ^ a = ζ ^ b) : a = b :=
  hζ.injOn_pow (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hb) h

section ArithmeticObstruction

open QuotientGroup
open Subtype (ext)
open Nat (card)
open Fin (snoc init)
open Set (range)
open Subgroup (closure center mem_center_iff subset_closure closure_le)
open Module (finrank finite_of_finrank_pos finrank_mul_finrank)
open Multiplicative hiding ext
open Polynomial hiding ext
open IntermediateField hiding ext
open PadicInt hiding ext
open AlgEquiv hiding ext
open ZMod hiding card smul_mem
open IsGalois hiding mk normalClosure
open IsAlgClosed hiding mk

section Helpers

variable {p : ℕ} [hp : Fact p.Prime] {K F R : Type*} [Field K] [Field F] [Field R]
  [Algebra K F] [Algebra K R] [Algebra F R]
private lemma w17 {a b : R} {L : IntermediateField K R} (ha : a ∈ L) (hb : b ∈ L) :
    adjoin K {a, b} ≤ L := by
  rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]; exact ⟨ha, hb⟩
private lemma x74 {L E : IntermediateField K R} {σ : E ≃ₐ[K] E}
    (h : L ≤ (FixedBy.intermediateField K E σ).map E.val) {x : E} (hx : (x : R) ∈ L) : σ x = x :=
  let ⟨z, hz, e⟩ := h hx; (ext e : z = x) ▸ hz
private lemma x71 {A B : IntermediateField K R} (h : A ≤ B) (hA : A = ⊥) (g : B ≃ₐ[K] B) :
    g ∈ (inclusion h).fieldRange.fixingSubgroup := by
  rintro ⟨_, z, rfl⟩; obtain ⟨a, e⟩ := mem_bot.mp (hA.le z.2)
  exact (congrArg g (ext e : algebraMap K B a = ⟨z.1, h z.2⟩).symm).trans
    ((g.commutes a).trans (ext e))
private lemma x21 {A B : IntermediateField K R} [FiniteDimensional K A] (h : A ≤ B) :
    IsOpen ((inclusion h).fieldRange.fixingSubgroup : Set (B ≃ₐ[K] B)) :=
  have : FiniteDimensional K (inclusion h).fieldRange :=
    (ofInjectiveField (inclusion h)).toLinearEquiv.finiteDimensional
  (inclusion h).fieldRange.fixingSubgroup_isOpen
private lemma x49 {A B : IntermediateField K R} [Normal K A] [Algebra A B]
    [IsScalarTower K A B] (h : ∀ y : A, (algebraMap A B y : R) = y) (g : B ≃ₐ[K] B) (x : A) :
    (g.restrictNormal A x : R) = g (algebraMap A B x) :=
  (h _).symm.trans (congrArg (·.1) (g.restrictNormal_commutes A x))
private def q3a [IsScalarTower K F R] (A : IntermediateField F R)
    (B : IntermediateField K R) (h : A.restrictScalars K = B) : A ≃ₐ[K] B :=
  ⟨⟨fun x => ⟨x.1, h ▸ x.2⟩, fun x => ⟨x.1, h.symm ▸ x.2⟩, fun _ => rfl, fun _ => rfl⟩,
    fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

omit hp in
private lemma x22 {u v : R} (h : v ^ p = u) :
    (adjoin (adjoin F ({u} : Set R)) ({v} : Set R)).restrictScalars F = adjoin F ({v} : Set R) := by
  rw [restrictScalars_adjoin_eq_sup, sup_eq_right, adjoin_le_iff, Set.singleton_subset_iff, ← h]
  exact pow_mem (mem_adjoin_simple_self F v) p
private lemma pr_15 {N : ℕ} [NeZero N] {M : Type*} [CommMonoid M] {z : M} (hz : z ^ N = 1)
    (k : ℕ) : z ^ (k : ZMod N).val = z ^ k := by
  rw [val_natCast]; conv_rhs => rw [← Nat.mod_add_div k N, pow_add, pow_mul, hz, one_pow]
  exact (mul_one _).symm
private lemma q27 {N : ℕ} [NeZero N] {M : Type*} [CommMonoid M] {z : M}
    (hz : IsPrimitiveRoot z N) {a b : ZMod N} (h : z ^ a.val = z ^ b.val) : a = b :=
  val_injective N (x05 hz a.val_lt b.val_lt h)
private lemma w03 {a : K} (ha : a ≠ 0) : algebraMap K F a ≠ 0 :=
  (map_ne_zero_iff _ (algebraMap K F).injective).mpr ha
private lemma x18 {a : K} (ha : a ≠ 0) {z : F} (hz : z ^ p = algebraMap K F a) : z ≠ 0 :=
  fun h => w03 ha (by rw [← hz, h, zero_pow hp.out.ne_zero])
private lemma x58 {u : Kˣ} {c : K} (hc : c ^ p = u) :
    (mk u : Kˣ ⧸ kthPowerSubgroup p K) = 1 :=
  (eq_one_iff _).mpr ⟨Units.mk0 c fun h => u.ne_zero (by rw [← hc, h, zero_pow hp.out.ne_zero]),
    Units.ext hc⟩
private lemma x83 (x : Kˣ ⧸ kthPowerSubgroup p K) : x ^ p = 1 :=
  let ⟨_, h⟩ := mk_surjective x; h ▸ x58 rfl
private lemma x37 (u : Multiplicative (ZMod p)) : u ^ p = 1 :=
  show ofAdd (p • toAdd u) = 1 by simp
private noncomputable def x73 {r : K} (hζ : IsPrimitiveRoot r p) {z : F} (hz : z ≠ 0)
    {c : K} (hc : z ^ p = algebraMap K F c) : {l : (F ≃ₐ[K] F) →* Multiplicative (ZMod p) //
      ∀ g, g z = algebraMap K F (r ^ (toAdd (l g)).val) * z} := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have act (g : F ≃ₐ[K] F) : ∃ k : ZMod p, g z = algebraMap K F (r ^ k.val) * z :=
    let ⟨k, _, h⟩ := (hζ.map_of_injective (algebraMap K F).injective).eq_pow_of_pow_eq_one
      (show (g z * z⁻¹) ^ p = 1 by
        rw [mul_pow, ← map_pow, hc, g.commutes, ← hc, inv_pow, mul_inv_cancel₀ (pow_ne_zero p hz)])
    ⟨k, by rw [pr_15 hζ.pow_eq_one, map_pow, h, inv_mul_cancel_right₀ hz]⟩
  let fn g := (act g).choose; have sp g := (act g).choose_spec
  have inj {a b : ZMod p} (h : algebraMap K F (r ^ a.val) * z = algebraMap K F (r ^ b.val) * z) :=
    congrArg ofAdd (q27 hζ ((algebraMap K F).injective (mul_right_cancel₀ hz h)))
  refine ⟨⟨⟨fun g => ofAdd (fn g), inj ((sp 1).symm.trans (by simp))⟩, fun g t =>
    ofAdd_add (fn g) (fn t) ▸ inj ((sp (g * t)).symm.trans ?_)⟩, sp⟩
  change g (t z) = _; rw [sp t, map_mul, g.commutes, sp g, ← mul_assoc, ← map_mul, ← pow_add,
    ← pr_15 hζ.pow_eq_one (_ + _), add_comm]; simp [fn]
private lemma w02 {z : F} (hζ : IsPrimitiveRoot z p) {a b : F} (hb : b ≠ 0)
    (ha : ∀ y : F, y ^ p ≠ a) {w : R} (hw : w ^ p = algebraMap F R a)
    (y : adjoin F ({w} : Set R)) (hy : y ^ p = algebraMap F _ b) :
    ∃ r < p, ∃ c : F, c ^ p = b * a ^ r := by
  obtain ⟨hd, _, g, hgs, _⟩ := q21 hp.out hζ ha hw
  let L := adjoin F ({w} : Set R); have _ : NeZero p := ⟨hp.out.ne_zero⟩
  have _ := finite_of_finrank_pos (hd ▸ hp.out.pos)
  let wL : L := ⟨w, mem_adjoin_simple_self F w⟩; let H := Subgroup.zpowers g
  let l := x73 hζ (x18 hb hy) hy; let r := (-toAdd (l.1 g)).val
  have hwσ : g wL = algebraMap F L z * wL := ext (congrArg (·.1) hgs)
  have hf : y * wL ^ r ∈ fixedField H := fun ⟨_, hg⟩ => Subgroup.zpowers_le.mpr
    (show g ∈ MulAction.stabilizer (L ≃ₐ[F] L) (y * wL ^ r) from show g (y * wL ^ r) = _ by
      rw [map_mul, map_pow, l.2 g, hwσ, mul_pow, mul_mul_mul_comm, ← map_pow, ← map_mul, ← pow_add,
        ← pr_15 hζ.pow_eq_one (_ + r)]; simp [r]) hg
  have := Module.Free.of_divisionRing F (fixedField H)
  have := Module.Free.of_divisionRing (fixedField H) L
  have hb0 : fixedField H = ⊥ := IntermediateField.finrank_eq_one_iff.mp <|
    (hp.out.eq_one_or_self_of_dvd _
      ⟨_, ((finrank_mul_finrank F (fixedField H) L).trans hd).symm⟩).resolve_right fun he =>
      hζ.ne_one hp.out.one_lt <| (algebraMap F R).injective <| mul_right_cancel₀
        (x18 (fun h => ha 0 (by simp [h, hp.out.ne_zero])) hw) <| by
        have h1 := ((Submodule.eq_top_of_finrank_eq (he.trans hd.symm) :
          (fixedField H).toSubalgebra.toSubmodule = ⊤).ge trivial : wL ∈ fixedField H)
          ⟨g, Subgroup.mem_zpowers g⟩
        simpa only [map_one, one_mul] using (congrArg (·.1) hgs).symm.trans (congrArg (·.1) h1)
  obtain ⟨c, hc⟩ := mem_bot.mp (hb0.le hf)
  exact ⟨r, val_lt _, c, (algebraMap F L).injective <| by
    rw [map_pow, hc, mul_pow, hy, ← pow_mul, mul_comm r, pow_mul,
      (ext hw : wL ^ p = algebraMap F L a), map_mul, map_pow]⟩
private lemma s3_norm (hodd : Odd p) {a : F} (ha : ∀ y : F, y ^ p ≠ a) {w : R}
    (hw : w ^ p = algebraMap F R a) :
    Algebra.norm F (⟨w, mem_adjoin_simple_self F w⟩ : adjoin F ({w} : Set R)) = a := by
  have := Module.Free.of_divisionRing F (adjoin F ({w} : Set R))
  have hae : aeval w (X ^ p - C a : F[X]) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hw, sub_self]
  have hi : IsIntegral F w := ⟨X ^ p - C a, monic_X_pow_sub_C a hp.out.ne_zero, hae⟩
  have hm := (minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp.out ha)
    hae (monic_X_pow_sub_C a hp.out.ne_zero)).symm
  have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (adjoin.powerBasis hi)
  rw [← minpoly.algHom_eq (adjoin F ({w} : Set R)).val Subtype.val_injective,
    adjoin.powerBasis_gen hi, adjoin.powerBasis_dim, hm, natDegree_X_pow_sub_C,
    hodd.neg_one_pow] at hn
  change Algebra.norm F (⟨w, mem_adjoin_simple_self F w⟩ : adjoin F ({w} : Set R)) = _ at hn
  simpa [hm, hp.out.ne_zero.symm] using hn
private lemma x70 {w : K} (hζ : IsPrimitiveRoot w p) (E : IntermediateField K R)
    [FiniteDimensional K E] [Normal K E] (A : Subgroup (Kˣ ⧸ kthPowerSubgroup p K))
    (hE : ∀ b : Kˣ, (∃ y : E, y ^ p = algebraMap K E b) → mk b ∈ A) :
    ∀ {m : ℕ} (c : Fin m → Kˣ) (_ : ∀ e : Fin m → ZMod p, mk (∏ i, c i ^ (e i).val) ∈ A → e = 0)
      (r : Fin m → R) (_ : ∀ i, r i ^ p = algebraMap K R (c i)), let F := E ⊔ adjoin K (range r)
      FiniteDimensional K F ∧ Normal K F ∧ finrank K F = finrank K E * p ^ m ∧
      ∀ (d : Kˣ) (y : F), y ^ p = algebraMap K F d →
        ∃ e : Fin m → ZMod p, mk (d * ∏ i, c i ^ (e i).val) ∈ A
  | 0, _, _, r, _ => by
    have := Module.Free.of_divisionRing K E
    have h : E ⊔ adjoin K (range r) = E := by rw [Set.range_eq_empty, adjoin_empty, sup_bot_eq]
    let e := equivOfEq h; have := Module.Free.of_divisionRing K ↥(E ⊔ adjoin K (range r))
    exact ⟨e.symm.toLinearEquiv.finiteDimensional, h.symm ▸ inferInstance,
      by rw [e.toLinearEquiv.finrank_eq, pow_zero, mul_one], fun d y hy => ⟨0, by
        simp only [Pi.zero_apply, ZMod.val_zero, pow_zero, Finset.prod_const_one, mul_one]
        exact hE d ⟨e y, ext (show (y : R) ^ p = _ from congrArg (·.1) hy)⟩⟩⟩
  | m + 1, c, hi, r, hr => by
    have : Fact (1 < p) := ⟨hp.out.one_lt⟩; have _ : NeZero p := ⟨hp.out.ne_zero⟩
    have hsn (e : Fin m → ZMod p) (x : ZMod p) : ∏ i, c i ^ (snoc (α := fun _ => ZMod p)
        e x i).val = (∏ i, init c i ^ (e i).val) * c (.last m) ^ x.val := by
      rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last, init]
    obtain ⟨hf0, hn0, hd0, hrad⟩ := x70 hζ E A hE (init c) (fun e he => funext fun i => by
        simpa only [Fin.snoc_castSucc, Pi.zero_apply] using congrFun
          (hi (snoc e 0) (by rwa [hsn, ZMod.val_zero, pow_zero, mul_one])) i.castSucc)
      (init r) fun i => hr i.castSucc
    let F0 := E ⊔ adjoin K (range (init r)); have _ := hf0; have _ := hn0
    have hnp (z : F0) (hz : z ^ p = algebraMap K F0 (c (.last m))) : False := by
      obtain ⟨e, he⟩ := hrad _ z hz; exact one_ne_zero (α := ZMod p) <| by
        simpa only [Fin.snoc_last, Pi.zero_apply] using congrFun
          (hi (snoc e 1) (by rwa [hsn, val_one, pow_one, mul_comm])) (.last m)
    have _ := (q21 hp.out hζ
      (fun z hz => hnp (algebraMap K F0 z) (by rw [← map_pow, hz])) (hr _)).2.1
    have hζF := hζ.map_of_injective (algebraMap K F0).injective
    obtain ⟨hdr, _⟩ := q21 hp.out hζF hnp (hr _)
    let F' := adjoin F0 ({r (.last m)} : Set R)
    have _ := finite_of_finrank_pos (hdr ▸ hp.out.pos); have _ : FiniteDimensional K F' :=
      Module.Finite.trans F0 F'
    have hFe : E ⊔ adjoin K (range r) = F0 ⊔ adjoin K {r (.last m)} := by
      conv_lhs => rw [← Fin.snoc_init_self r]
      rw [Fin.range_snoc, Set.insert_eq, Set.union_comm, adjoin_union, sup_assoc]
    let eF := q3a F' _ (by rw [restrictScalars_adjoin_eq_sup, ← hFe])
    have := Module.Free.of_divisionRing K F0; have := Module.Free.of_divisionRing F0 F'
    have := Module.Free.of_divisionRing K F'
    have := Module.Free.of_divisionRing K ↥(E ⊔ adjoin K (range r))
    refine ⟨eF.toLinearEquiv.finiteDimensional,
      hFe ▸ @IntermediateField.normal_sup K R _ _ _ F0 _ hn0 ‹_›, by
        rw [← eF.toLinearEquiv.finrank_eq, ← finrank_mul_finrank K F0 F', hd0, hdr, pow_succ,
          mul_assoc], fun d y hy => ?_⟩
    obtain ⟨t, ht, z, hz⟩ := w02 hζF (w03 d.ne_zero) hnp (hr _) (eF.symm y)
      (ext (show (y : R) ^ p = _ from congrArg (·.1) hy))
    obtain ⟨e, he⟩ := hrad (d * c _ ^ t) z
      (by rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]; exact hz)
    exact ⟨snoc e t, by rwa [hsn, val_natCast_of_lt ht, mul_comm _ (c _ ^ t), ← mul_assoc]⟩
private lemma w1f {m : ℕ} [CharZero K] {w : K} (hζ : IsPrimitiveRoot w p)
    (E : IntermediateField K R) [FiniteDimensional K E] [Normal K E]
    (A : Subgroup (Kˣ ⧸ kthPowerSubgroup p K))
    (hE : ∀ b : Kˣ, (∃ y : E, y ^ p = algebraMap K E b) → mk b ∈ A) (c : Fin m → Kˣ)
    (hi : ∀ e : Fin m → ZMod p, mk (∏ i, c i ^ (e i).val) ∈ A → e = 0) (r : Fin m → R)
    (hr : ∀ i, r i ^ p = algebraMap K R (c i)) :
    let F := E ⊔ adjoin K (range r)
    FiniteDimensional K F ∧ Normal K F ∧
    ∃ I : (F ≃ₐ[K] F) ≃* (E ≃ₐ[K] E) × (Fin m → Multiplicative (ZMod p)),
      ∀ (g : F ≃ₐ[K] F) (x : E), ((I g).1 x : R) = g ⟨x.1, (le_sup_left : E ≤ F) x.2⟩ := by
  let F := E ⊔ adjoin K (range r)
  obtain ⟨hFf, hFn, hFd, _⟩ := x70 hζ E A hE c hi r hr
  have : FiniteDimensional K F := hFf; have _ : Normal K F := hFn
  have : IsGalois K E := .mk; have _ : IsGalois K F := .mk
  let _ : Algebra E F := (inclusion (le_sup_left : E ≤ F)).toAlgebra
  have : IsScalarTower K E F := .of_algebraMap_eq fun _ => rfl
  let rF (i : Fin m) : F := ⟨r i, (le_sup_right : _ ≤ F) (subset_adjoin K _ ⟨i, rfl⟩)⟩
  let l i := x73 hζ (x18 (c i).ne_zero (ext (hr i) : rF i ^ p = _)) (ext (hr i))
  let f := (restrictNormalHom (K₁ := F) E).prod (MonoidHom.pi fun i => (l i).1)
  have rc := x49 (A := E) (B := F) fun _ => rfl
  refine ⟨hFf, hFn, .ofBijective f <| (Nat.bijective_iff_injective_and_card f).mpr
    ⟨(injective_iff_map_eq_one f).mpr fun g h1 => AlgEquiv.ext fun z => x74 (sup_le
      (fun x hx => ⟨⟨x, (le_sup_left : E ≤ F) hx⟩, ext <| (rc g ⟨x, hx⟩).symm.trans
        (by rw [show g.restrictNormal E = 1 from (Prod.mk.inj h1).1]; rfl), rfl⟩)
      (adjoin_le_iff.mpr <| Set.range_subset_iff.mpr fun i => ⟨rF i, show g (rF i) = _ by
        rw [(l i).2, show (l i).1 g = 1 from congrFun (Prod.mk.inj h1).2 i, toAdd_one, val_zero,
          pow_zero, map_one, one_mul], rfl⟩)) z.2,
     by rw [card_aut_eq_finrank K F, hFd, Nat.card_prod, card_aut_eq_finrank, Nat.card_pi]
        simp only [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]⟩, rc⟩
private lemma w0d (hodd : Odd p) {r : F} (hζ : IsPrimitiveRoot r p) (w : ℕ → R)
    (hw0 : ∃ a : F, (∀ y : F, y ^ p ≠ a) ∧ w 0 = algebraMap F R a)
    (hst : ∀ k, w (k + 1) ^ p = w k) : ∀ n, finrank F (adjoin F ({w n} : Set R)) = p ^ n ∧
      ∀ y : adjoin F ({w n} : Set R), y ^ p ≠ ⟨w n, mem_adjoin_simple_self F (w n)⟩
  | 0 => by
    obtain ⟨a, ha, h0⟩ := hw0
    have hb : adjoin F {w 0} = ⊥ :=
      eq_bot_iff.mpr (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (h0 ▸ ⟨a, rfl⟩)))
    refine ⟨by rw [hb, IntermediateField.finrank_bot, pow_zero], fun y hy => ?_⟩
    obtain ⟨c, hc⟩ := mem_bot.mp (hb.le y.2)
    exact ha c <| (algebraMap F R).injective (by rw [map_pow, hc, ← h0]; exact congrArg (·.1) hy)
  | n + 1 => by
    obtain ⟨hdn, hnp⟩ := w0d hodd hζ w hw0 hst n; let Fn := adjoin F ({w n} : Set R)
    have _ := finite_of_finrank_pos (hdn ▸ pow_pos hp.out.pos n)
    obtain ⟨hd1, _⟩ := q21 hp.out
      (hζ.map_of_injective (algebraMap F Fn).injective) hnp (hst n)
    let E' := adjoin Fn ({w (n + 1)} : Set R)
    let e := q3a E' _ (x22 (F := F) (hst n))
    have _ := finite_of_finrank_pos (hd1 ▸ hp.out.pos)
    have : FiniteDimensional F E' := Module.Finite.trans Fn E'
    have := Module.Free.of_divisionRing F Fn; have := Module.Free.of_divisionRing Fn E'
    have := Module.Free.of_divisionRing F E'
    have := Module.Free.of_divisionRing F ↥(adjoin F ({w (n + 1)} : Set R))
    exact ⟨by rw [← e.toLinearEquiv.finrank_eq, ← finrank_mul_finrank F Fn E', hdn, hd1, pow_succ],
        fun y hy => hnp (Algebra.norm Fn (e.symm y)) <| by
        rw [← map_pow, (ext (show (y : R) ^ p = _ from congrArg (·.1) hy) :
          e.symm y ^ p = ⟨_, mem_adjoin_simple_self Fn _⟩), s3_norm hodd hnp (hst n)]⟩
private lemma x0f [IsAlgClosed R] (a : R) :
    ∃ f : ℕ → R, f 0 = a ∧ (∀ n, f (n + 1) ^ p = f n) ∧ ∀ n, f n ^ p ^ n = a := by
  let f : ℕ → R := Nat.rec a fun _ z => (exists_pow_nat_eq z hp.out.pos).choose
  have hs n : f (n + 1) ^ p = f n := (exists_pow_nat_eq (f n) hp.out.pos).choose_spec
  exact ⟨f, rfl, hs, fun n => by
    induction n with | zero => exact pow_one a | succ n ih => rw [pow_succ', pow_mul, hs, ih]⟩
private lemma x42 (z y : ℕ → F) (hz : ∀ n, IsPrimitiveRoot (z n) (p ^ n))
    (hzs : ∀ n, z (n + 1) ^ p = z n) (hy : ∀ n, y n ^ p ^ n = 1) (hys : ∀ n, y (n + 1) ^ p = y n) :
    ∃ a : ℤ_[p], ∀ n, y n = z n ^ (toZModPow n a).val := by
  have _ m : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have ch n := (hz n).eq_pow_of_pow_eq_one (hy n); let fn n := (ch n).choose; let f n : ℤ := fn n
  have hfs n := (ch n).choose_spec.2
  have hd (n : ℕ) : (p : ℤ) ^ n ∣ f (n + 1) - f n := by
    rw [← Nat.cast_pow, ← intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    simpa [f] using q27 (hz n) (a := fn (n + 1)) (b := fn n) (by
      rw [pr_15 (hz n).pow_eq_one, pr_15 (hz n).pow_eq_one, hfs, ← hys, ← hfs, ← pow_mul,
        mul_comm, pow_mul, hzs])
  exact ⟨ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub f p hd), fun n => by
    rw [toZModPow_ofIntSeq_of_pow_dvd_sub f p hd n, Int.cast_natCast, pr_15 (hz n).pow_eq_one,
      hfs]⟩
private lemma x65 {r : ℕ} (hr0 : r ≠ 0) (hr : r < p) {a z : F} (hz : z ≠ 0)
    (h : a ^ p = z ^ r) : ∃ b : F, b ^ p = z := ⟨a ^ r.gcdA p * z ^ r.gcdB p, by
  rw [mul_pow, ← zpow_natCast (a ^ _), ← zpow_natCast (z ^ _), ← zpow_mul, ← zpow_mul,
    mul_comm (r.gcdA p), zpow_mul, zpow_natCast, h, ← zpow_natCast z, ← zpow_mul, ← zpow_add₀ hz,
    mul_comm (r.gcdB p), ← Nat.gcd_eq_gcd_ab, (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) hr)).symm.gcd_eq_one, Nat.cast_one,
    zpow_one]⟩
private lemma x64 (hodd : Odd p) {z0 z1 w : K} (hz1 : IsPrimitiveRoot z1 p)
    (hnp0 : ∀ y : K, y ^ p ≠ z0) (hw0 : w ≠ 0) (hnpw : ∀ r c, c ^ p ≠ w * z0 ^ r) (zs : ℕ → R)
    (h0 : zs 0 = algebraMap K R z0) (hzs : ∀ n, zs (n + 1) ^ p = zs n) :
    ∀ n (y : adjoin K ({zs n} : Set R)), y ^ p ≠ algebraMap K _ w := by
  have hch := w0d hodd hz1 zs ⟨z0, hnp0, h0⟩ hzs
  let L (k : ℕ) := adjoin K ({zs k} : Set R)
  have hzL k := hz1.map_of_injective (algebraMap K (L k)).injective
  have h1 (m : ℕ) : ∀ z : L (m + 1), z ^ p ≠ algebraMap K _ w := by
    induction m with
    | zero => exact fun z hz =>
        let ⟨r, _, c, hc⟩ := w02 hz1 hw0 hnp0 (h0 ▸ hzs 0) z hz; hnpw r c hc
    | succ m ih =>
      intro z hz
      obtain ⟨r, hr, c, hc⟩ := w02 (hzL (m + 1)) (w03 hw0) (hch (m + 1)).2
        (hzs (m + 1)) ⟨z.1, show z.1 ∈ (adjoin _ _).restrictScalars K from
          (x22 (F := K) (hzs (m + 1))).ge z.2⟩
        (ext (show (z : R) ^ p = algebraMap K R w from congrArg (·.1) hz))
      rcases eq_or_ne r 0 with rfl | hr0
      · exact ih c (by rwa [pow_zero, mul_one] at hc)
      obtain ⟨hd0, _⟩ := q21 hp.out (hzL m) (hch m).2 (hzs m)
      let E0 := adjoin (L m) ({zs (m + 1)} : Set R)
      have := Module.Free.of_divisionRing (L m) E0
      have : FiniteDimensional (L m) E0 := finite_of_finrank_pos (hd0 ▸ hp.out.pos)
      let c0 : E0 := ⟨c.1, show c.1 ∈ E0.restrictScalars K from
        (x22 (F := K) (hzs m)).ge c.2⟩
      let wm := algebraMap K (L m) w; let zm : L m := ⟨zs m, mem_adjoin_simple_self K _⟩
      have hn0 := congrArg (Algebra.norm (L m)) (show c0 ^ p = algebraMap (L m) E0 wm *
        (⟨zs (m + 1), mem_adjoin_simple_self (L m) _⟩ : E0) ^ r from ext
          (show (c : R) ^ p = algebraMap K R w * zs (m + 1) ^ r from congrArg (·.1) hc))
      rw [map_pow, map_mul, map_pow, Algebra.norm_algebraMap, hd0,
        s3_norm hodd (hch m).2 (hzs m)] at hn0
      obtain ⟨b, hb⟩ := x65 hr0 hr
        (fun h => (hch m).2 0 (by rw [zero_pow hp.out.ne_zero]; exact h.symm))
        (show (Algebra.norm (L m) c0 * wm⁻¹) ^ p = zm ^ r by
          rw [mul_pow, hn0, inv_pow, mul_right_comm,
            mul_inv_cancel₀ (pow_ne_zero p (w03 hw0)), one_mul])
      exact (hch m).2 b hb
  rintro (_ | m) y hy
  · obtain ⟨c, hc⟩ := mem_bot.mp
      ((adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (h0 ▸ ⟨z0, rfl⟩)) : L 0 ≤ ⊥) y.2)
    exact hnpw 0 c <| (algebraMap K R).injective <| by
      rw [pow_zero, mul_one, map_pow, hc]; exact congrArg (·.1) hy
  · exact h1 m y hy
private lemma x93 {E : IntermediateField K R} [Algebra.IsAlgebraic K E]
    {Ks : ℕ → IntermediateField K R} (hm : Monotone Ks) (hdir : ∀ x : E, ∃ n, (x : R) ∈ Ks n)
    (t : ℕ → E ≃ₐ[K] E) (hts : ∀ k (x : E), (x : R) ∈ Ks k → t (k + 1) x = t k x) :
    ∃ g : E ≃ₐ[K] E, ∀ n (x : E), (x : R) ∈ Ks n → g x = t n x := by
  have hc {a b} (h : a ≤ b) (x : E) : (x : R) ∈ Ks a → t b x = t a x :=
    Nat.le_induction (fun _ => rfl) (fun k hk ih hx => (hts k x (hm hk hx)).trans (ih hx)) b h
  let ix x := (hdir x).choose; have hix x := (hdir x).choose_spec
  have hf (x : E) n (hx : (x : R) ∈ Ks n) : t (ix x) x = t n x :=
    (hc (le_max_left _ n) x (hix x)).symm.trans (hc (le_max_right _ n) x hx)
  have hl u v := hm (le_max_left (ix u) (ix v)) (hix u)
  have hr u v := hm (le_max_right (ix u) (ix v)) (hix v)
  let f : E →ₐ[K] E :=
    { toFun := fun x => t (ix x) x, map_one' := (hf 1 0 (one_mem _)).trans (map_one _)
      map_zero' := (hf 0 0 (zero_mem _)).trans (map_zero _)
      commutes' := fun c => (hf _ 0 ((Ks 0).algebraMap_mem c)).trans ((t 0).commutes c)
      map_mul' := fun u v => by
        rw [hf _ _ (mul_mem (hl u v) (hr u v)), map_mul, hf u _ (hl u v), hf v _ (hr u v)]
      map_add' := fun u v => by
        rw [hf _ _ (add_mem (hl u v) (hr u v)), map_add, hf u _ (hl u v), hf v _ (hr u v)] }
  exact ⟨ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), fun n x => hf x n⟩

end Helpers
private lemma x0a {G : Type*} [CommGroup G] {p r : ℕ}
    (hexp : ∀ g : G, g ^ p = 1) (hp : 0 < p) (y : Fin r → G) :
    Nat.card (Subgroup.closure (Set.range y)) ≤ p ^ r := by
  have : NeZero p := ⟨hp.ne'⟩
  let f : Multiplicative (Fin r → ZMod p) →* G :=
    ⟨⟨fun e => ∏ i, y i ^ (toAdd e i).val, by simp⟩, fun a b => by
      simp only [toAdd_mul, Pi.add_apply, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, ← pr_15 (hexp _) (_ + _)]; simp⟩
  have hs : (closure (range y) : Set G) ⊆ range f :=
    (closure_le f.range).mpr <| Set.range_subset_iff.mpr fun i => by
      classical
      exact ⟨ofAdd (Pi.single i 1), show ∏ j, y j ^ (Pi.single (M := fun _ => ZMod p) i 1 j).val =
        y i by rw [Finset.prod_eq_single i (fun j _ h => by rw [Pi.single_eq_of_ne h]; simp only
          [val_zero, pow_zero])
                 (by simp), Pi.single_eq_same, ← Nat.cast_one, pr_15 (hexp _), pow_one]⟩
  exact (Nat.card_mono (Set.finite_range f) hs).trans ((Finite.card_range_le f).trans (by simp))
private lemma x84 {p : ℕ} [hp : Fact p.Prime] {V : Type*} [CommGroup V]
    [Finite V] (hexp : ∀ v : V, v ^ p = 1) (A : Subgroup V) :
    ∀ m : ℕ, p ^ m ≤ Nat.card (V ⧸ A) →
      ∃ v : Fin m → V, ∀ e : Fin m → ZMod p, (∏ i : Fin m, (v i) ^ (e i).val) ∈ A → e = 0
  | 0, _ => ⟨Fin.elim0, fun _ _ => funext fun i => i.elim0⟩
  | m + 1, hle => by
    obtain ⟨v, hv⟩ := x84 hexp A m
      ((Nat.pow_le_pow_right hp.out.pos m.le_succ).trans hle)
    let q := mk' A; have _ : Fact (1 < p) := ⟨hp.out.one_lt⟩
    have hqe (x : V ⧸ A) : x ^ p = 1 :=
      let ⟨_, h⟩ := mk_surjective x; h ▸ by rw [← mk_pow, hexp]; rfl
    let B := closure (range (q ∘ v))
    have hlt : card B < card (V ⧸ A) :=
      (x0a hqe hp.out.pos (q ∘ v)).trans_lt
        ((Nat.pow_lt_pow_right hp.out.one_lt m.lt_succ_self).trans_le hle)
    obtain ⟨x, hx⟩ : ∃ x, x ∉ B := Classical.byContradiction fun h => hlt.ne <| by
      rw [show B = ⊤ from top_unique fun x _ => Classical.not_not.mp (h ⟨x, ·⟩), Subgroup.card_top]
    obtain ⟨w, rfl⟩ := mk_surjective x; refine ⟨snoc v w, fun e he => ?_⟩
    have hpr : q (∏ i, v i ^ (e i.castSucc).val) * q w ^ (e (.last m)).val = 1 := by
      simpa [Fin.prod_univ_castSucc, Fin.snoc_castSucc] using
        (show q (∏ i, snoc (α := fun _ => V) v w i ^ (e i).val) = 1 from (eq_one_iff _).mpr he)
    have hl : e (.last m) = 0 := Classical.byContradiction fun hne => hx <| by
      have hm := B.pow_mem (show q w ^ (e (.last m)).val ∈ B by
        rw [eq_inv_of_mul_eq_one_right hpr, map_prod]
        exact B.inv_mem (B.prod_mem fun i _ => B.pow_mem (subset_closure ⟨i, rfl⟩) _))
        (e (.last m))⁻¹.val
      rwa [← pow_mul, ← pr_15 (hqe _), Nat.cast_mul, natCast_zmod_val, natCast_zmod_val,
        mul_inv_cancel₀ hne, val_one, pow_one] at hm
    rw [hl, val_zero, pow_zero, mul_one] at hpr
    exact funext (Fin.lastCases hl (congrFun (hv _ ((eq_one_iff _).mp hpr))))
private lemma x11 {p m k : ℕ} [hp : Fact p.Prime] {K R : Type*} [Field K] [Field R]
    [Algebra K R] [IsAlgClosed R] (A : Subgroup (Kˣ ⧸ kthPowerSubgroup p K))
    (hc : card (Kˣ ⧸ kthPowerSubgroup p K) = p ^ (m + k)) (hA : card A ≤ p ^ k) :
    ∃ (c : Fin m → Kˣ) (r : Fin m → R),
      (∀ e : Fin m → ZMod p, mk (∏ i, c i ^ (e i).val) ∈ A → e = 0) ∧
      ∀ i, r i ^ p = algebraMap K R (c i) := by
  let Q := Kˣ ⧸ kthPowerSubgroup p K; let q : Kˣ →* Q := mk' (kthPowerSubgroup p K)
  have _ : Finite Q := Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ hp.out.ne_zero)
  have h1 : p ^ k * p ^ m = card A * A.index :=
    (mul_comm _ _).trans ((pow_add p m k).symm.trans (hc.symm.trans A.card_mul_index.symm))
  have h2 : card A * A.index ≤ p ^ k * A.index := Nat.mul_le_mul_right A.index hA
  obtain ⟨v, hv⟩ := x84 (V := Q) x83 A m (A.index_eq_card ▸
    Nat.le_of_mul_le_mul_left (h1.le.trans h2) (pow_pos hp.out.pos k))
  obtain ⟨c, hc'⟩ : ∃ c : Fin m → Kˣ, ∀ i, q (c i) = v i :=
    ⟨fun i => (mk_surjective (v i)).choose, fun i => (mk_surjective (v i)).choose_spec⟩
  have hr i := exists_pow_nat_eq (algebraMap K R (c i : K)) hp.out.pos
  refine ⟨c, fun i => (hr i).choose, fun e he => hv e ?_, fun i => (hr i).choose_spec⟩
  rwa [show ∏ i, v i ^ (e i).val = q (∏ i, c i ^ (e i).val) by
    rw [map_prod]; exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hc']]

/-- The multiplicative group `1 + q ℤ_[p]` as a subtype of `ℤ_[p]`. -/
def OnePlusQ (p q : ℕ) [Fact p.Prime] : Type :=
  {u : ℤ_[p] // (q : ℤ_[p]) ∣ (u - 1)}

lemma onePlusQ_inv_exists {p q : ℕ} [Fact p.Prime] (hdvd : p ∣ q)
    (u : OnePlusQ p q) : ∃ v : ℤ_[p], u.1 * v = 1 ∧ (q : ℤ_[p]) ∣ (v - 1) :=
  u.2.elim fun z hz => have hlt : ‖1 - u.1‖ < 1 := (norm_sub_rev (1 : ℤ_[p]) u.1).trans_lt <|
    (PadicInt.norm_lt_one_iff_dvd _).mpr ((Nat.cast_dvd_cast hdvd).trans ⟨z, hz⟩)
  have hu : IsUnit u.1 := PadicInt.isUnit_iff.mpr <| (PadicInt.norm_le_one u.1).antisymm (not_lt.mp
    fun h => (((norm_one.symm.trans (congrArg (‖·‖) (sub_add_cancel 1 u.1).symm)).trans_le
      (PadicInt.nonarchimedean _ u.1)).trans_lt (max_lt hlt h)).false); let w : ℤ_[p] := ↑hu.unit⁻¹
  ⟨w, hu.mul_val_inv, -(z * w), ((congrArg₂ (· - ·) (one_mul w).symm hu.mul_val_inv.symm).trans
    ((sub_mul 1 u.1 w).symm.trans (congrArg (· * w) ((neg_sub u.1 1).symm.trans (congrArg (-·) hz))
      ))).trans ((neg_mul _ w).trans ((congrArg (-·) (mul_assoc _ z w)).trans (mul_neg ..).symm))⟩

noncomputable instance instCommGroupOnePlusQ (p q : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    CommGroup (OnePlusQ p q) where
  one := ⟨1, (sub_self (1 : ℤ_[p])).symm ▸ dvd_zero _⟩
  mul a b := ⟨a.1 * b.1, let ⟨x, hx⟩ := a.2; let ⟨y, hy⟩ := b.2; ⟨x * b.1 + y, ((sub_add_sub_cancel
    (a.1 * b.1) b.1 1).symm.trans (congrArg₂ (· + ·) ((sub_one_mul a.1 b.1).symm.trans (hx ▸
      mul_assoc _ x b.1)) hy)).trans (mul_add (q : ℤ_[p]) (x * b.1) y).symm⟩⟩
  inv a := ⟨_, (Classical.choose_spec (onePlusQ_inv_exists Fact.out a)).2⟩
  mul_assoc _ _ _ := ext (mul_assoc ..); one_mul _ := ext (one_mul _); mul_one _ := ext (mul_one _)
  mul_comm _ _ := ext (mul_comm ..); inv_mul_cancel a := ext <|
    (mul_comm _ a.1).trans (Classical.choose_spec (onePlusQ_inv_exists Fact.out a)).1
noncomputable instance instMetricSpaceOnePlusQ (p q : ℕ) [Fact p.Prime] :
    MetricSpace (OnePlusQ p q) := Subtype.metricSpace

/-- The compact pro-`p` semidirect product `ℤ_[p] ⋊ (1 + q ℤ_[p])`. -/
def ZpSemidirect (p q : ℕ) [Fact p.Prime] : Type :=
  ℤ_[p] × OnePlusQ p q

noncomputable instance instGroupZpSemidirect (p q : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    Group (ZpSemidirect p q) where
  one := (0, 1)
  mul x y := (x.1 + x.2.1 * y.1, x.2 * y.2)
  inv x := (-(x.2⁻¹).1 * x.1, x.2⁻¹)
  mul_assoc x y z := Prod.ext ((add_assoc x.1 _ _).trans (congrArg (x.1 + ·)
    ((congrArg (_ + ·) (mul_assoc x.2.1 y.2.1 z.1)).trans (mul_add x.2.1 y.1 _).symm)))
    (mul_assoc x.2 y.2 z.2)
  one_mul x := Prod.ext ((zero_add _).trans (one_mul x.1)) (one_mul x.2); mul_one x := Prod.ext
    ((congrArg (x.1 + ·) (mul_zero x.2.1)).trans (add_zero x.1)) (mul_one x.2); inv_mul_cancel x :=
    Prod.ext ((congrArg (· + _) (neg_mul _ x.1)).trans (neg_add_cancel _)) (inv_mul_cancel x.2)

noncomputable instance instMetricSpaceZpSemidirect (p q : ℕ) [Fact p.Prime] :
    MetricSpace (ZpSemidirect p q) := Prod.metricSpaceMax

instance instT2ZpSemidirect (p q : ℕ) [Fact p.Prime] : T2Space (ZpSemidirect p q) := inferInstance

instance instCompactZpSemidirect (p q : ℕ) [Fact p.Prime] : CompactSpace (ZpSemidirect p q) := by
  have : CompactSpace ℤ_[p] := isCompact_univ_iff.mp <|
    isCompact_iff_totallyBounded_isComplete.mpr ⟨Metric.totallyBounded_iff.mpr fun d hdp =>
      let ⟨n, hn⟩ := exists_pow_neg_lt p hdp
      have : NeZero (p ^ n) := ⟨pow_ne_zero n (Fact.out : p.Prime).ne_zero⟩
      ⟨range fun k : Fin (p ^ n) => (k.1 : ℤ_[p]), Set.finite_range _, fun x _ =>
        Set.mem_biUnion ⟨⟨(toZModPow n x).val, val_lt _⟩, rfl⟩ <|
          x19 hn le_rfl ((q2c p n x _).mpr (by simp only [natCast_val, ringHom_map_cast]))⟩,
      completeSpace_iff_isComplete_univ.mp inferInstance⟩
  have he : {u : ℤ_[p] | (q : ℤ_[p]) ∣ (u - 1)} = range fun z : ℤ_[p] => 1 + q * z :=
    Set.ext fun _ => ⟨fun ⟨z, e⟩ => ⟨z, by linear_combination -e⟩,
      fun ⟨z, e⟩ => ⟨z, by linear_combination -e⟩⟩
  have : CompactSpace (OnePlusQ p q) := isCompact_iff_compactSpace.mp
    (show IsCompact {u : ℤ_[p] | _} from he.symm ▸ isCompact_range (by fun_prop))
  exact instCompactSpaceProd

instance instIsTopGroupZpSemidirect (p q : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    IsTopologicalGroup (ZpSemidirect p q) := by
  have h1 (u : OnePlusQ p q) : u.1 * (u⁻¹).1 = 1 := congrArg (·.1) (mul_inv_cancel u)
  have hn u : ‖(u⁻¹ : OnePlusQ p q).1‖ = 1 :=
    isUnit_iff.mp ⟨⟨_, u.1, mul_comm u.1 _ ▸ h1 u, h1 u⟩, rfl⟩
  have hi : Continuous fun u : OnePlusQ p q => (u⁻¹).1 := Metric.continuous_iff.mpr fun u d hdp =>
    ⟨d, hdp, fun v hv => by
      rwa [dist_eq_norm, show (v⁻¹).1 - (u⁻¹).1 = -(v⁻¹).1 * (u⁻¹).1 * (v.1 - u.1) by
        linear_combination (u⁻¹).1 * h1 v - (v⁻¹).1 * h1 u, norm_mul, norm_mul, norm_neg, hn, hn,
        one_mul, one_mul]⟩
  exact { continuous_mul := (by fun_prop : Continuous fun x : ZpSemidirect p q × ZpSemidirect p q =>
            (x.1.1 + x.1.2.1 * x.2.1, (⟨x.1.2.1 * x.2.2.1, (x.1.2 * x.2.2).2⟩ : OnePlusQ p q)))
          continuous_inv := ((hi.comp continuous_snd).neg.mul continuous_fst).prodMk
            ((hi.comp continuous_snd).subtype_mk _) }
private lemma x82 (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s : ℕ} (hs : 1 ≤ s) [Fact (p ∣ p ^ s)] {Q : Type*} [Group Q] (hexp : ∀ g : Q, g ^ p = 1)
    (φ : ZpSemidirect p (p ^ s) →* Q)
    (hopen : IsOpen (φ.ker : Set (ZpSemidirect p (p ^ s)))) :
    Nat.card φ.range ≤ p ^ 2 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let inl : Multiplicative ℤ_[p] →* ZpSemidirect p (p ^ s) := ⟨⟨(toAdd ·, 1), rfl⟩,
    fun a b => Prod.ext (by change _ = toAdd a + 1 * toAdd b; simp only [toAdd_mul,
      one_mul]) (one_mul 1).symm⟩
  let inr : OnePlusQ p (p ^ s) →* ZpSemidirect p (p ^ s) :=
    ⟨⟨(0, ·), rfl⟩, fun u _ => Prod.ext (by change (0 : ℤ_[p]) = 0 + u.1 * 0; simp only [mul_zero,
      add_zero]) rfl⟩
  let f := φ.comp inr
  let mk1 (x : ℤ_[p]) : OnePlusQ p (p ^ s) := ⟨1 + p ^ s * x, x, by push_cast; ring⟩
  have hdv {m} (a b : OnePlusQ p (p ^ s)) :
      (p : ℤ_[p]) ^ m ∣ (a.1 - b.1) → (p : ℤ_[p]) ^ m ∣ ((a * b⁻¹).1 - 1) := fun ⟨c, hc⟩ =>
    ⟨(b⁻¹).1 * c, by
      have h1 : b.1 * (b⁻¹).1 = 1 := congrArg (·.1) (mul_inv_cancel b)
      change a.1 * (b⁻¹).1 - 1 = _; linear_combination (b⁻¹).1 * hc + h1⟩
  obtain ⟨ε, hdp, hb⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds (one_mem _))
  obtain ⟨M, hM⟩ := exists_pow_neg_lt p hdp
  have hbo {k} {u : OnePlusQ p (p ^ s)} (h : M ≤ k) (hu : (p : ℤ_[p]) ^ k ∣ (u.1 - 1)) : f u = 1 :=
    hb (max_lt (show dist (0 : ℤ_[p]) 0 < ε by
      simpa only [dist_self,
        gt_iff_lt] using hdp) (x19 hM h hu))
  have h1k (d : ℕ) : ∀ k, M - k = d → s < k → ∀ u, (p : ℤ_[p]) ^ k ∣ (u.1 - 1) → f u = 1 := by
    induction d with
    | zero => exact fun _ _ _ _ => hbo (by omega)
    | succ d ih =>
      intro k _ _ u ⟨z, hz⟩; let w := mk1 ((p : ℤ_[p]) ^ (k - 1 - s) * z)
      have hwp : (w ^ p).1 = (1 + (p : ℤ_[p]) ^ (k - 1) * z) ^ p :=
        (map_pow (⟨⟨(·.1), rfl⟩, fun _ _ => rfl⟩ : OnePlusQ p (p ^ s) →* ℤ_[p]) w p).trans
          (congrArg (· ^ p) (show w.1 = _ by
            change 1 + _ = _; rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)]))
      have hd := x98 p hodd (by omega : 1 ≤ k - 1) 1 z
      rw [pow_one, ← hwp, show k - 1 + 1 = k by omega,
        show 1 + (p : ℤ_[p]) ^ k * z = u.1 by linear_combination -hz, dvd_sub_comm] at hd
      have h1 := ih (k + 1) (by omega) (by omega) _ (hdv u (w ^ p) hd)
      rwa [map_mul, map_inv, map_pow, hexp, inv_one, mul_one] at h1
  have hcg {a b} (h : (p : ℤ_[p]) ^ (s + 1) ∣ (a.1 - b.1)) : f a = f b := eq_of_mul_inv_eq_one
    (by rw [← map_inv, ← map_mul]; exact h1k _ _ rfl s.lt_succ_self _ (hdv a b h))
  have huk (k : ℕ) : f (mk1 k) = f (mk1 1) ^ k := by
    induction k with
    | zero => rw [pow_zero, show mk1 ↑(0 : ℕ) = 1 from ext (by change 1 + _ = 1; simp), map_one]
    | succ k ih =>
      rw [pow_succ, ← ih, ← map_mul]
      exact hcg ((show (mk1 ↑(k + 1)).1 - (mk1 k * mk1 1).1 = -k * (p : ℤ_[p]) ^ (2 * s) by
        change 1 + _ - (1 + _) * (1 + _) = _; rw [two_mul, pow_add]; push_cast; ring) ▸
        dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  have hmod (x : ℤ_[p]) : ∃ j : Fin p, ∃ b, x = j.1 + p * b :=
    let r := (toZModPow 1 x).val; let ⟨b, e⟩ := (q2c p 1 x r).mpr (by
        simp only [natCast_val, ringHom_map_cast, r])
    ⟨⟨r, pow_one p ▸ val_lt _⟩, b, by rw [pow_one (p : ℤ_[p])] at e; linear_combination e⟩
  let fn (jk : Fin p × Fin p) : Q := φ (inl (ofAdd 1)) ^ jk.1.1 * f (mk1 1) ^ jk.2.1
  refine (Nat.card_mono (Set.finite_range fn) ?_).trans
    ((Finite.card_range_le fn).trans (by simp [sq]))
  rintro _ ⟨⟨a, u⟩, rfl⟩; obtain ⟨z, hz⟩ := u.2; push_cast at hz
  obtain ⟨j, b, rfl⟩ := hmod a; obtain ⟨k, t, rfl⟩ := hmod z; refine ⟨(j, k), symm ?_⟩
  rw [show ((j.1 + p * b, u) : ZpSemidirect p (p ^ s)) =
      inl (ofAdd 1) ^ j.1 * inl (ofAdd b) ^ p * inr u by
    rw [← map_pow inl, ← map_pow inl]; exact Prod.ext
      (by change _ = j.1 • (1 : ℤ_[p]) + 1 * (p • b) + (1 * 1) * 0; simp)
      (by change u = 1 * 1 * u; rw [one_mul, one_mul]),
    map_mul, map_mul, map_pow, map_pow, hexp, mul_one]
  exact congrArg (_ * ·) ((hcg (b := mk1 k.1)
    ⟨t, by change u.1 - (1 + _) = _; rw [pow_succ]; linear_combination hz⟩).trans (huk k.1))
private lemma x41 {p : ℕ} (s : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] {z w : K} (hζ : z ^ p ^ s = 1) (hv0 : w ≠ 0)
    (hw1 : q00 p K w = 1) (r : ℕ) (c : K) : c ^ p ≠ w * z ^ r := fun h => by
  have hz1 : (z ^ r) ^ p ^ s = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  have hz0 : z ^ r ≠ 0 := fun e =>
    zero_ne_one ((zero_pow (pow_ne_zero s hp.out.ne_zero)).symm.trans (e ▸ hz1))
  have hc0 : c ≠ 0 := fun e => mul_ne_zero hv0 hz0 (by
      simp only [← h, e, ne_eq, hp.out.ne_zero, not_false_eq_true, zero_pow])
  have hv := (nV_pw p K hc0 p).symm.trans (h.symm ▸ nV_m p K hv0 hz0)
  rw [hw1, (mul_eq_zero.mp ((nV_pw p K hz0 _).symm.trans (hz1.symm ▸ nV_1 p K))
    ).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero s hp.out.ne_zero)), add_zero] at hv
  exact (Nat.one_lt_cast.mpr hp.out.one_lt : (1 : ℤ) < p).not_ge
    (Int.le_of_dvd one_pos ⟨_, hv.symm⟩)
private noncomputable def x63 {p q s : ℕ} [hp : Fact p.Prime] [Fact (p ∣ q)]
    {K R : Type*} [Field K] [Field R] [Algebra K R] {E : IntermediateField K R}
    {Ks : ℕ → IntermediateField K R} (hK : ∀ n, Ks n ≤ E) [∀ n, FiniteDimensional K (Ks n)]
    (hm : Monotone Ks) (hdir : ∀ x : E, ∃ n, (x : R) ∈ Ks n) (e : (E ≃ₐ[K] E) ≃* ZpSemidirect p q)
    (hs : ∀ n g, (∀ x : E, (x : R) ∈ Ks n → g x = x) ↔
      (p : ℤ_[p]) ^ n ∣ (e g).1 ∧ (p : ℤ_[p]) ^ (s + n) ∣ ((e g).2.1 - 1)) :
    (E ≃ₐ[K] E) ≃ₜ* ZpSemidirect p q :=
  ⟨e, continuous_of_continuousAt_one e.toMonoidHom <| Metric.tendsto_nhds.mpr fun d hdp => by
    obtain ⟨n, hn⟩ := exists_pow_neg_lt p hdp
    refine Filter.mem_of_superset ((x21 (hK n)).mem_nhds (one_mem _)) fun g hg => ?_
    obtain ⟨ha, hu⟩ := (hs n g).mp fun x hx => hg ⟨x, ⟨x.1, hx⟩, rfl⟩; rw [map_one]
    exact max_lt (x19 hn le_rfl (show _ ∣ (e g).1 - 0 by simpa only [sub_zero] using ha))
      (x19 hn (Nat.le_add_left n s) hu),
   continuous_of_continuousAt_one e.symm.toMonoidHom <| continuousAt_def.mpr fun W hW => by
    classical
    obtain ⟨L, hLf, hLW⟩ := (krullTopology_mem_nhds_one_iff K E _).mp (by simpa using hW)
    have _ := hLf; let B := Module.finBasis K L
    let n := Finset.univ.sup fun i => (hdir (B i)).choose
    refine Metric.mem_nhds_iff.mpr ⟨(p : ℝ) ^ (-(↑(s + n) : ℤ)), zpow_pos
      (Nat.cast_pos.mpr hp.out.pos) _, fun z hz => hLW fun y => ((hs n _).mpr ?_) y.1 <| by
        rw [congrArg (·.1) (B.sum_repr y).symm, AddSubmonoidClass.coe_finsetSum,
          AddSubmonoidClass.coe_finsetSum]
        exact sum_mem fun i _ => smul_mem _
          (hm (Finset.le_sup (Finset.mem_univ i)) (hdir (B i)).choose_spec)⟩
    change _ ∣ (e (e.symm z)).1 ∧ _ ∣ (e (e.symm z)).2.1 - 1; rw [e.apply_symm_apply]
    have d1 : dist z.1 0 ≤ _ := (le_max_left _ (dist z.2 1)).trans hz.le
    have d2 : dist z.2.1 1 ≤ _ := (le_max_right (dist z.1 0) _).trans hz.le
    rw [dist_eq_norm, sub_zero] at d1; rw [dist_eq_norm] at d2
    exact ⟨dvd_trans (pow_dvd_pow _ (Nat.le_add_left n s))
        ((q13 p (s + n) z.1).mpr d1),
      (q13 p (s + n) _).mpr d2⟩⟩
private lemma x87 {p q s : ℕ} [hp : Fact p.Prime] (hq : q = p ^ s) [Fact (p ∣ q)]
    {K F : Type*} [Field K] [Field F] [Algebra K F] {r0 v : K} (z w : ℕ → F)
    (hz : ∀ n, IsPrimitiveRoot (z n) (p ^ (s + n))) (hzs : ∀ n, z (n + 1) ^ p = z n)
    (hz0 : z 0 = algebraMap K F r0) (hw0 : ∀ n, w n ≠ 0) (hws : ∀ n, w (n + 1) ^ p = w n)
    (hwp : ∀ n, w n ^ p ^ n = algebraMap K F v) : ∃ I : (F ≃ₐ[K] F) →* ZpSemidirect p q,
      (∀ m g (r : F), r ^ p ^ m = 1 → g r = r ^ (toZModPow m (I g).2.1).val) ∧
      ∀ g n, g (w n) = (z n ^ p ^ s) ^ (toZModPow n (I g).1).val * w n := by
  have _ m : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩; let u n := z n ^ p ^ s
  have hxP n : IsPrimitiveRoot (u n) (p ^ n) := (hz n).pow (pow_pos hp.out.pos _) (pow_add p s n)
  have hxs n : u (n + 1) ^ p = u n := by rw [← pow_mul, mul_comm, pow_mul, hzs]
  have hul (g : F ≃ₐ[K] F) := x42 u (g ∘ u) hxP hxs
    (fun n => by simp [← map_pow, (hxP n).pow_eq_one]) fun n => by simp [← map_pow, hxs]
  have hal (g : F ≃ₐ[K] F) := x42 u (fun n => g (w n) * (w n)⁻¹) hxP hxs
    (fun n => by rw [mul_pow, ← map_pow, hwp, g.commutes, ← hwp, inv_pow,
                   mul_inv_cancel₀ (pow_ne_zero _ (hw0 n))])
    fun n => by rw [mul_pow, ← map_pow, inv_pow, hws]
  let fa g := (hal g).choose; let fu g := (hul g).choose
  have hxu g n : g (u n) = u n ^ (toZModPow n (fu g)).val := (hul g).choose_spec n
  have hwa g n : g (w n) = u n ^ (toZModPow n (fa g)).val * w n := by
    rw [← (hal g).choose_spec n, inv_mul_cancel_right₀ (hw0 n)]
  have hcy m (g : F ≃ₐ[K] F) (r : F) (h : r ^ p ^ m = 1) : g r = r ^ (toZModPow m (fu g)).val := by
    obtain ⟨j, _, rfl⟩ := (hxP m).eq_pow_of_pow_eq_one h
    rw [map_pow, hxu, ← pow_mul, mul_comm, pow_mul]
  have huq g : (q : ℤ_[p]) ∣ (fu g - 1) := by
    rw [hq, Nat.cast_pow, q2c, map_one]
    exact q27 (hz 0) ((hcy _ g _ (hz 0).pow_eq_one).symm.trans
      (by rw [← Nat.cast_one, pr_15 (hz 0).pow_eq_one, pow_one, hz0, g.commutes]))
  have ez {a b} (h : ∀ n, u n ^ (toZModPow n a).val = u n ^ (toZModPow n b).val) : a = b :=
    ext_of_toZModPow.mp fun n => q27 (hxP n) (h n)
  exact ⟨⟨⟨fun g => (fa g, ⟨fu g, huq g⟩), Prod.ext
      (ez fun n => mul_right_cancel₀ (hw0 n) <| (hwa 1 n).symm.trans <| by
        change _ = u n ^ (toZModPow n 0).val * w n; simp)
      (ext <| ez fun n => (hxu 1 n).symm.trans <| by
        change _ = u n ^ (toZModPow n 1).val
        rw [one_apply, map_one, ← Nat.cast_one, pr_15 (hxP n).pow_eq_one, pow_one])⟩,
    fun g t => Prod.ext (ez fun n => mul_right_cancel₀ (hw0 n) <| (hwa _ n).symm.trans <| by
        change g (t (w n)) = u n ^ (toZModPow n (fa g + fu g * fa t)).val * w n
        rw [hwa t, map_mul, map_pow, hxu, hwa g, ← mul_assoc, ← pow_mul, ← pow_add, map_add,
          map_mul, ← pr_15 (hxP n).pow_eq_one (_ + _), add_comm]; simp)
      (ext <| ez fun n => (hxu _ n).symm.trans <| by
        change g (t (u n)) = u n ^ (toZModPow n (fu g * fu t)).val
        rw [hxu t, map_pow, hxu g, ← pow_mul, map_mul, ← pr_15 (hxP n).pow_eq_one (_ * _)]
        simp)⟩, hcy, hwa⟩
private lemma x4d (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hq : 1 < pPowerRootsCard p K) {ϖ : K} (hϖ : IsUniformizer p K ϖ) :
    ∃ (s : ℕ) (_ : 1 ≤ s) (_ : pPowerRootsCard p K = p ^ s) (_ : Fact (p ∣ pPowerRootsCard p K))
      (Kstage : ℕ → IntermediateField K (AlgebraicClosure K)),
      (∀ n, Kstage n ≤ kummerExt p K ϖ ∧ FiniteDimensional K (Kstage n) ∧ Normal K (Kstage n) ∧
        Module.finrank K (Kstage n) = p ^ (2 * n)) ∧
      kummerExt p K ϖ ≤ maxProPExt p K ∧
      Normal K (kummerExt p K ϖ) ∧
      ∃ iso : (kummerExt p K ϖ ≃ₐ[K] kummerExt p K ϖ) ≃ₜ*
          ZpSemidirect p (pPowerRootsCard p K),
        (∀ (n : ℕ) (σ : kummerExt p K ϖ ≃ₐ[K] kummerExt p K ϖ),
          (∀ x : kummerExt p K ϖ, (x : AlgebraicClosure K) ∈ Kstage n → σ x = x) ↔
            (p : ℤ_[p]) ^ n ∣ (iso σ).1 ∧ (p : ℤ_[p]) ^ (s + n) ∣ ((iso σ).2.1 - 1)) ∧
        (∀ (m : ℕ) (σ : kummerExt p K ϖ ≃ₐ[K] kummerExt p K ϖ) (ζ : kummerExt p K ϖ),
          ζ ^ (p ^ m) = 1 →
            ∃ u : ℕ, (p : ℤ_[p]) ^ m ∣ ((iso σ).2.1 - (u : ℤ_[p])) ∧ σ ζ = ζ ^ u) := by
  let R := AlgebraicClosure K; have _ m : NeZero (p ^ m) := ⟨pow_ne_zero m hp.out.ne_zero⟩
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨s, r0, hs, hq_eq, h0z, hnp0, _⟩ := x50 p K hq
  have s0 := (one_pos.trans_le hs).ne'; have ht := Nat.sub_add_cancel hs
  have hpd : Fact (p ∣ pPowerRootsCard p K) := ⟨hq_eq ▸ dvd_pow_self p s0⟩
  let q := pPowerRootsCard p K; have _ : Fact (1 < p ^ s) := ⟨one_lt_pow₀ hp.out.one_lt s0⟩
  obtain ⟨hv0, hw1⟩ := (q14 p K ϖ).mp hϖ
  obtain ⟨zs, h0r, hrs, hrp0⟩ := x0f (p := p) (algebraMap K R r0)
  obtain ⟨ws, hw0s, hvs, hvp⟩ := x0f (p := p) (algebraMap K R ϖ)
  have hr1 := w0b hp.out hs h0z
  have hrp n : IsPrimitiveRoot (zs n) (p ^ (s + n)) := by
    rw [← ht, add_right_comm]; refine x26 hp.out
      (by rw [← add_right_comm, ht, add_comm, pow_add, pow_mul, hrp0, ← map_pow, h0z.pow_eq_one,
            map_one]) fun h1 => hr1.ne_one hp.out.one_lt <| (algebraMap K R).injective ?_
    rw [map_one, map_pow, ← hrp0 n, ← pow_mul, ← pow_add, add_comm, h1]
  have hw_ne n : ws n ≠ 0 := fun h => w03 hv0 (by rw [← hvp n, h, zero_pow (NeZero.ne _)])
  let Ks (n : ℕ) : IntermediateField K R := adjoin K {zs n, ws n}
  have hzK n : zs n ∈ Ks n := subset_adjoin K _ (.inl rfl); have hwK n : ws n ∈ Ks n :=
    subset_adjoin K _ (.inr rfl)
  have hz1 n (α : R) (h : α ^ p ^ (s + n) = 1) : α ∈ Ks n :=
    let ⟨j, _, e⟩ := (hrp n).eq_pow_of_pow_eq_one h; e ▸ pow_mem (hzK n) j
  have hmem n (α : R) (h : α ^ p ^ (s + n) = 1 ∨ α ^ p ^ n = algebraMap K R ϖ) : α ∈ Ks n :=
    h.elim (hz1 n α) fun h2 => inv_mul_cancel_right₀ (hw_ne n) α ▸ mul_mem (hz1 n _ <| by
      rw [mul_pow, inv_pow, pow_add, mul_comm (p ^ s), pow_mul, pow_mul, h2, hvp n, ← inv_pow,
        ← mul_pow, mul_inv_cancel₀ (w03 hv0), one_pow]) (hwK n)
  have hst n : Ks n ≤ kummerExt p K ϖ ∧ FiniteDimensional K (Ks n) ∧
      Normal K (Ks n) ∧ finrank K (Ks n) = p ^ (2 * n) := by
    let Kc := adjoin K ({zs n} : Set R); let E' := adjoin Kc ({ws n} : Set R)
    have hcd := (w0d hodd hr1 zs ⟨r0, hnp0, h0r⟩ hrs n).1
    have _ := finite_of_finrank_pos (hcd ▸ pow_pos hp.out.pos n)
    have hrd := (w0d hodd (hr1.map_of_injective (algebraMap K Kc).injective) ws
      ⟨_, x64 hodd hr1 hnp0 hv0 (x41 s h0z.pow_eq_one hv0 hw1) zs h0r hrs n,
        hw0s⟩ hvs n).1
    have _ := finite_of_finrank_pos (hrd ▸ pow_pos hp.out.pos n); have _ : FiniteDimensional K E' :=
      Module.Finite.trans Kc E'
    let e := q3a E' (Ks n)
      (by rw [restrictScalars_adjoin_eq_sup, ← adjoin_union, Set.singleton_union])
    have := Module.Free.of_divisionRing K Kc; have := Module.Free.of_divisionRing Kc E'
    have := Module.Free.of_divisionRing K E'; have := Module.Free.of_divisionRing K (Ks n)
    refine ⟨w17 (subset_adjoin K _ ⟨s + n, .inl (hrp n).pow_eq_one⟩)
        (subset_adjoin K _ ⟨n, .inr (hvp n)⟩), e.toLinearEquiv.finiteDimensional,
      normal_iff_forall_map_le.mpr fun f => ?_, by
        rw [← e.toLinearEquiv.finrank_eq, ← finrank_mul_finrank K Kc E', hcd, hrd, ← pow_add,
          two_mul]⟩
    rw [adjoin_map, Set.image_pair]
    exact w17 (hz1 n _ (by rw [← map_pow, (hrp n).pow_eq_one, map_one]))
      (hmem n _ (.inr (by rw [← map_pow, hvp n, f.commutes])))
  have hke : kummerExt p K ϖ = ⨆ n, Ks n := le_antisymm
    (adjoin_le_iff.mpr fun α ⟨n, h⟩ => le_iSup Ks n <| hmem n α <|
      h.imp (fun h1 => by rw [pow_add, mul_comm, pow_mul, h1, one_pow]) id)
    (iSup_le fun n => (hst n).1)
  have hm : Monotone Ks := monotone_nat_of_le_succ fun n =>
    w17 (hrs n ▸ pow_mem (hzK _) p) (hvs n ▸ pow_mem (hwK _) p)
  have _ n : FiniteDimensional K (Ks n) := (hst n).2.1
  have _ n : Normal K (Ks n) := (hst n).2.2.1; have _ n : IsGalois K (Ks n) := .mk
  let E := kummerExt p K ϖ
  have hkle : kummerExt p K ϖ ≤ maxProPExt p K := by
    rw [hke]; exact iSup_le fun n => le_sSup ⟨(hst n).2.1, (hst n).2.2.1,
      .of_card (by rw [card_aut_eq_finrank, (hst n).2.2.2])⟩
  have hkn : Normal K (kummerExt p K ϖ) := by rw [hke]; exact normal_iSup K R Ks
  have : IsGalois K E := .mk; have hdir (x : E) : ∃ n, (x : R) ∈ Ks n :=
    Set.mem_iUnion.mp ((coe_iSup_of_directed hm.directed_le).symm ▸ hke ▸ x.2)
  let zE (n : ℕ) : E := ⟨zs n, (hst n).1 (hzK n)⟩; let wE (n : ℕ) : E := ⟨ws n, (hst n).1 (hwK n)⟩
  have hw0 n : wE n ≠ 0 := fun h => hw_ne n (congrArg (·.1) h)
  have hzP n : IsPrimitiveRoot (zE n) (p ^ (s + n)) :=
    (IsPrimitiveRoot.map_iff_of_injective E.val.injective).mp (hrp n)
  obtain ⟨I, hcy, hwa⟩ := x87 hq_eq zE wE hzP (fun n => ext (hrs n)) (ext h0r) hw0
    (fun n => ext (hvs n)) fun n => (ext (hvp n) : wE n ^ p ^ n = algebraMap K E ϖ)
  have hzu σ n : σ (zE n) = zE n ^ (toZModPow (s + n) (I σ).2.1).val := hcy _ σ _ (hzP n).pow_eq_one
  have heq n {σ t : E ≃ₐ[K] E} : (∀ x : E, (x : R) ∈ Ks n → σ x = t x) ↔
      toZModPow n (I σ).1 = toZModPow n (I t).1 ∧
      toZModPow (s + n) (I σ).2.1 = toZModPow (s + n) (I t).2.1 :=
    ⟨fun h => ⟨q27 ((hzP n).pow (pow_pos hp.out.pos _) (pow_add p s n)) <|
        mul_right_cancel₀ (hw0 n) <| (hwa σ n).symm.trans ((h _ (hwK n)).trans (hwa t n)),
      q27 (hzP n) <| (hzu σ n).symm.trans ((h _ (hzK n)).trans (hzu t n))⟩,
     fun ⟨ha, hu⟩ x hx => (apply_symm_apply t (σ x)).symm.trans <| congrArg t <|
       x74 (σ := t⁻¹ * σ) (w17
         ⟨zE n, t.symm_apply_eq.mpr ((hzu σ n).trans (hu ▸ (hzu t n).symm)), rfl⟩
         ⟨wE n, t.symm_apply_eq.mpr ((hwa σ n).trans (ha ▸ (hwa t n).symm)), rfl⟩) hx⟩
  have hIs n σ : (∀ x : E, (x : R) ∈ Ks n → σ x = x) ↔
      (p : ℤ_[p]) ^ n ∣ (I σ).1 ∧ (p : ℤ_[p]) ^ (s + n) ∣ ((I σ).2.1 - 1) := by
    rw [← sub_zero (I σ).1, q2c, q2c]
    exact (heq n (t := 1)).trans (by rw [map_one]; rfl)
  have hsrj : Function.Surjective I := fun y => by
    let mp n (x : ZpSemidirect p q) : Fin (p ^ n) × Fin (p ^ n) :=
      (⟨(toZModPow n x.1).val, val_lt _⟩, ⟨(toZModPow (s + n) x.2.1).val / p ^ s,
        Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact val_lt _)⟩)
    have hmp n {a b} (h : mp n a = mp n b) :
        toZModPow n a.1 = toZModPow n b.1 ∧ toZModPow (s + n) a.2.1 = toZModPow (s + n) b.2.1 := by
      have hr (u : OnePlusQ p q) : (toZModPow (s + n) u.1).val % p ^ s = 1 := by
        have hc := congrArg ZMod.val (cast_toZModPow s (s + n) (Nat.le_add_right s n) u.1)
        rwa [((q2c p s u.1 1).mp (by rw [← Nat.cast_pow, ← hq_eq]; exact u.2)).trans
          (map_one _), val_one, cast_eq_val, val_natCast] at hc
      refine ⟨val_injective _ (congrArg (Fin.val ∘ Prod.fst) h), val_injective _ ?_⟩
      rw [← Nat.div_add_mod (toZModPow _ a.2.1).val (p ^ s), ← Nat.div_add_mod
        (toZModPow _ b.2.1).val (p ^ s), show (toZModPow _ a.2.1).val / p ^ s = _ from
          congrArg (Fin.val ∘ Prod.snd) h, hr a.2, hr b.2]; rfl
    have hts n : ∃ t : E ≃ₐ[K] E, toZModPow n (I t).1 = toZModPow n y.1 ∧
        toZModPow (s + n) (I t).2.1 = toZModPow (s + n) y.2.1 := by
      let _ : Algebra (Ks n) E := (inclusion (hst n).1).toAlgebra
      have : IsScalarTower K (Ks n) E := .of_algebraMap_eq fun _ => rfl
      obtain ⟨g, hg⟩ := ((Nat.bijective_iff_injective_and_card
        (fun g : Ks n ≃ₐ[K] Ks n => mp n (I (g.liftNormal E)))).mpr
        ⟨fun g1 g2 h => AlgEquiv.ext fun x => (inclusion (hst n).1).injective <|
          (g1.liftNormal_commutes E x).symm.trans
            (((heq n).mpr (hmp n h) ⟨x.1, (hst n).1 x.2⟩ x.2).trans (g2.liftNormal_commutes E x)),
         by rw [card_aut_eq_finrank, (hst n).2.2.2, two_mul, pow_add, Nat.card_prod,
              Nat.card_fin]⟩).2 (mp n y)
      exact ⟨g.liftNormal E, hmp n hg⟩
    have hsg n := (hts n).choose_spec
    have hct {a b} (h : a ≤ b) {u v w : ℤ_[p]} (hu : toZModPow b u = toZModPow b w)
        (hv : toZModPow a v = toZModPow a w) : toZModPow a u = toZModPow a v := by
      rw [← cast_toZModPow a b h, hu, cast_toZModPow a b h, hv]
    obtain ⟨σ, hf⟩ := x93 hm hdir (fun n => (hts n).choose) fun k => (heq k).mpr
      ⟨hct k.le_succ (hsg (k + 1)).1 (hsg k).1, hct (s + k).le_succ (hsg (k + 1)).2 (hsg k).2⟩
    have hσy n := ((heq n).mp (hf n)).imp (·.trans (hsg n).1) (·.trans (hsg n).2)
    exact ⟨σ, Prod.ext (ext_of_toZModPow.mp fun n => (hσy n).1) (ext <| ext_of_toZModPow.mp fun n =>
      hct (Nat.le_add_left n s) (hσy n).2 rfl)⟩
  let eqv : (E ≃ₐ[K] E) ≃* ZpSemidirect p q := .ofBijective I
    ⟨(injective_iff_map_eq_one I).mpr fun σ h1 => AlgEquiv.ext fun x => let ⟨n, hx⟩ := hdir x
      (hIs n σ).mpr (h1 ▸ ⟨dvd_zero _, by
        change _ ∣ (1 : ℤ_[p]) - 1; rw [sub_self]; exact dvd_zero _⟩) x hx, hsrj⟩
  exact ⟨s, hs, hq_eq, hpd, Ks, hst, hkle, hkn,
    x63 (fun n => (hst n).1) hm hdir eqv hIs, hIs, fun m σ ζ h =>
      ⟨(toZModPow m (I σ).2.1).val, (q2c p m (I σ).2.1 _).mpr
        (by rw [map_natCast, natCast_zmod_val]), hcy m σ ζ h⟩⟩

/-- Structure of `Gal(kummerExt p K ϖ / K)` as `ℤ_[p] ⋊ (1 + q ℤ_[p])` for odd `p` and `q > 1`. -/
theorem kummer_galois_structure (p : ℕ) [Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hq : 1 < pPowerRootsCard p K) {ϖ : K} (hϖ : IsUniformizer p K ϖ) :
    ∃ _ : Fact (p ∣ pPowerRootsCard p K),
      kummerExt p K ϖ ≤ maxProPExt p K ∧ Normal K (kummerExt p K ϖ) ∧
      Nonempty ((kummerExt p K ϖ ≃ₐ[K] kummerExt p K ϖ) ≃ₜ*
        ZpSemidirect p (pPowerRootsCard p K)) :=
  let ⟨_, _, _, h, _, _, hle, hn, iso, _⟩ := x4d p hodd K hq hϖ
  ⟨h, hle, hn, ⟨iso⟩⟩
private lemma q25 (p : ℕ) (K : Type*) [Field K] : Normal K (maxProPExt p K) := by
  let S := {L : IntermediateField K (AlgebraicClosure K) |
    FiniteDimensional K L ∧ Normal K L ∧ IsPGroup p (L ≃ₐ[K] L)}
  have _ (L : S) : Normal K L.1 := L.2.2.1
  rw [show maxProPExt p K = ⨆ L : S, L.1 from sSup_eq_iSup' S]
  exact normal_iSup K (AlgebraicClosure K) Subtype.val
private lemma x9c {p q s n r : ℕ} [hp : Fact p.Prime] (hodd : Odd p) (hs : 1 ≤ s)
    (hq : q = p ^ s) [Fact (p ∣ q)] {K Ω : Type*} [Field K] [CharZero K] [Field Ω] [Algebra K Ω]
    {M E Ks F : IntermediateField K Ω} [hf : FiniteDimensional K F] [hn : Normal K F]
    [Normal K M] [Normal K E] (hFM : F ≤ M) (hKs : Ks ≤ E) (hKF : Ks ≤ F) (hkle : E ≤ M)
    (iso : (E ≃ₐ[K] E) ≃ₜ* ZpSemidirect p q)
    (hiso : ∀ t, (∀ x : E, x.1 ∈ Ks → t x = x) ↔
      (p : ℤ_[p]) ^ n ∣ (iso t).1 ∧ (p : ℤ_[p]) ^ (s + n) ∣ ((iso t).2.1 - 1))
    {P : Type*} [Group P] [Finite P] (hPc : p ^ (r + 3) ≤ card P) (hPe : ∀ g : P, g ^ p = 1)
    (l : (inclusion hKF).fieldRange.fixingSubgroup →* P) (hψs : Function.Surjective l)
    (hZc : ∀ g, (∀ x : F, x.1 ∈ E → g.1 x = x) → l g ∈ center P)
    (y : Fin r → M ≃ₐ[K] M) (b : Bool) (hb : b → Ks = ⊥)
    (hy : _root_.closure ((bif b then Subgroup.normalClosure (range y)
      else closure (range y) : Subgroup _) : Set _) =
        {σ : M ≃ₐ[K] M | ∀ α : M, α.1 ∈ E → σ α = α}) : False := by
  subst hq; let L := E ⊓ F
  have : IsGalois K M := .mk; have _ : IsGalois K F := .mk
  have : Fact (p ∣ p ^ (s + n)) := ⟨dvd_pow_self p (by omega)⟩; let iE := inclusion hkle
  obtain ⟨rF, rcF⟩ : ∃ r : (M ≃ₐ[K] M) →* F ≃ₐ[K] F,
      ∀ (g : M ≃ₐ[K] M) (x : F), (r g x : Ω) = g ⟨x.1, hFM x.2⟩ := by
    let _ : Algebra F M := (inclusion hFM).toAlgebra
    have : IsScalarTower K F M := .of_algebraMap_eq fun _ => rfl
    exact ⟨restrictNormalHom F, x49 (A := F) (B := M) fun _ => rfl⟩
  obtain ⟨rLE, rcLE, hrLEs⟩ : ∃ r : (E ≃ₐ[K] E) →* L ≃ₐ[K] L,
      (∀ (g : E ≃ₐ[K] E) (x : L), (r g x : Ω) = g ⟨x.1, x.2.1⟩) ∧ Function.Surjective r := by
    let _ : Algebra L E := (inclusion (inf_le_left : L ≤ E)).toAlgebra
    have : IsScalarTower K L E := .of_algebraMap_eq fun _ => rfl
    exact ⟨restrictNormalHom L, x49 (A := L) (B := E) fun _ => rfl,
      restrictNormalHom_surjective E⟩
  obtain ⟨rLF, rcLF, hrLFs⟩ : ∃ r : (F ≃ₐ[K] F) →* L ≃ₐ[K] L,
      (∀ (g : F ≃ₐ[K] F) (x : L), (r g x : Ω) = g ⟨x.1, x.2.2⟩) ∧ Function.Surjective r := by
    let _ : Algebra L F := (inclusion (inf_le_right : L ≤ F)).toAlgebra
    have : IsScalarTower K L F := .of_algebraMap_eq fun _ => rfl
    exact ⟨restrictNormalHom L, x49 (A := L) (B := F) fun _ => rfl,
      restrictNormalHom_surjective F⟩
  let H0 := (inclusion hKF).fieldRange.fixingSubgroup
  let N := (rLF.ker.comap H0.subtype).map l
  have : N.Normal := Subgroup.Normal.map (Subgroup.Normal.comap inferInstance _) l hψs
  let j := (mk' N).comp l
  have hwd {a b : H0} (e : rLF a.1 = rLF b.1) : j a = j b := eq_of_inv_mul_eq_one <| by
    rw [← map_inv, ← map_mul]; exact (eq_one_iff _).mpr
      ⟨a⁻¹ * b, show rLF (a.1⁻¹ * b.1) = 1 by rw [map_mul, map_inv, inv_mul_eq_one, e], rfl⟩
  obtain ⟨sc, hsc, hsc1, hsc2⟩ : ∃ sc : ZpSemidirect p (p ^ (s + n)) →* ZpSemidirect p (p ^ s),
      Continuous sc ∧ (∀ x, (sc x).1 = (p : ℤ_[p]) ^ n * x.1) ∧ (∀ x, (sc x).2.1 = x.2.1) :=
    ⟨⟨⟨fun x => (p ^ n * x.1, ⟨x.2.1, dvd_trans (by
        rw [Nat.cast_pow, Nat.cast_pow]; exact pow_dvd_pow _ (Nat.le_add_right s n)) x.2.2⟩),
      Prod.ext (mul_zero _) rfl⟩, fun x y => Prod.ext
      (by change _ * (x.1 + x.2.1 * y.1) = _ + x.2.1 * _; rw [mul_add, mul_left_comm]) rfl⟩,
     (continuous_const.mul continuous_fst).prodMk
       ((continuous_subtype_val.comp continuous_snd).subtype_mk _), fun _ => rfl, fun _ => rfl⟩
  let qL := rLE.comp (iso.symm.toMonoidHom.comp sc)
  have hlf x : ∃ a : H0, rLF a.1 = qL x :=
    let ⟨g, hg⟩ := hrLFs (qL x)
    ⟨⟨g, by
      rintro ⟨_, z, rfl⟩; refine ext <| (rcLF g ⟨z.1, hKs z.2, hKF z.2⟩).symm.trans ?_
      rw [show rLF g = rLE (iso.symm (sc x)) from hg]
      exact (rcLE _ _).trans <| congrArg (·.1) <| ((hiso _).mpr (by
        rw [iso.apply_symm_apply, hsc1, hsc2]
        exact ⟨dvd_mul_right _ _, by exact_mod_cast x.2.2⟩))
        ⟨z.1, hKs z.2⟩ z.2⟩, hg⟩
  let fn x := (hlf x).choose; have hsp x := (hlf x).choose_spec
  let f : ZpSemidirect p (p ^ (s + n)) →* P ⧸ N := ⟨⟨fun x => j (fn x),
      (hwd (b := 1) ((hsp 1).trans ((map_one qL).trans (map_one rLF).symm))).trans (map_one j)⟩,
    fun x y => (hwd (b := fn x * fn y) <| (hsp _).trans <| by
      rw [map_mul qL, ← hsp x, ← hsp y, ← map_mul]; rfl).trans (map_mul j ..)⟩
  have _ := (ofInjectiveField (inclusion (inf_le_right : L ≤ F))
    ).symm.toLinearEquiv.finiteDimensional
  have hle := x82 p hodd (by omega)
    (fun q => let ⟨_, h⟩ := mk_surjective q; h ▸ by rw [← mk_pow, hPe]; rfl) f <|
    Subgroup.isOpen_mono (H₁ := (inclusion (inf_le_left : L ≤ E)).fieldRange.fixingSubgroup.comap
      (iso.symm.toMonoidHom.comp sc))
      (fun x hx => (hwd (b := 1) <| (hsp x).trans <| (AlgEquiv.ext fun z =>
        ext ((rcLE _ z).trans (congrArg (·.1) (hx ⟨_, z, rfl⟩)))).trans (map_one rLF).symm).trans
        (map_one j))
      ((iso.symm.continuous.comp hsc).isOpen_preimage _ (x21 (inf_le_left : L ≤ E)))
  rw [show f.range = ⊤ from top_unique fun q _ => by
    obtain ⟨a, rfl⟩ := (mk'_surjective N).comp hψs q
    obtain ⟨k, hts⟩ := hrLEs (rLF a.1)
    obtain ⟨⟨c, hc⟩, hu⟩ := (hiso k).mp fun x hx => ext <| (rcLE k ⟨x.1, x.2, hKF hx⟩).symm.trans <|
        (congrArg (fun g : L ≃ₐ[K] L => (g _).1) hts).trans <|
          (rcLF a.1 _).trans (congrArg (·.1) (a.2 ⟨_, ⟨x.1, hx⟩, rfl⟩))
    let x : ZpSemidirect p (p ^ (s + n)) := (c, ⟨(iso k).2.1, by rwa [Nat.cast_pow]⟩)
    exact ⟨x, hwd <| (hsp x).trans <| (congrArg rLE <| iso.injective <|
      (iso.apply_symm_apply (sc x)).trans
        (Prod.ext ((hsc1 x).trans hc.symm) (ext (hsc2 x)) : sc x = _)).trans hts⟩,
    Subgroup.card_top] at hle
  let K0 : Set (M ≃ₐ[K] M) := {σ | ∀ α : M, α.1 ∈ E → σ α = α}
  have hyK i : y i ∈ K0 := by
    rw [show K0 = _ from hy.symm]; refine _root_.subset_closure ?_
    cases b; exacts [subset_closure ⟨i, rfl⟩, Subgroup.subset_normalClosure ⟨i, rfl⟩]
  let H := H0.comap rF; let θ := l.comp ((rF.comp H.subtype).codRestrict H0 (·.2))
  let yH (i : Fin r) : H := ⟨y i, by
    rintro ⟨_, z, rfl⟩; exact ext ((rcF _ _).trans (congrArg (·.1) (hyK i _ (hKs z.2))))⟩
  let yC (i : Fin r) : center P := ⟨θ (yH i), hZc _ fun x hx =>
    ext ((rcF (y i) x).trans (congrArg (·.1) (hyK i _ hx)))⟩
  let C := (closure (range yC)).map (center P).subtype
  let T := (C.comap θ).map H.subtype
  have hsub : K0 ⊆ T := (show K0 = _ from hy.symm) ▸ closure_minimal (by
      have hi : range y ⊆ T := Set.range_subset_iff.mpr fun i =>
        ⟨yH i, ⟨yC i, subset_closure ⟨i, rfl⟩, rfl⟩, rfl⟩
      cases b
      · exact (closure_le T).mpr hi
      exact fun _ => x3b (fun _ => (hi ·)) (one_mem T)
        (fun g _ _ ⟨u, ⟨c, hc, e⟩, hu⟩ => hu ▸ let gH : H := ⟨g, x71 hKF (hb rfl) (rF g)⟩
          ⟨gH * u * gH⁻¹, ⟨c, hc, by
            change c.1 = _ at e ⊢; rw [map_mul, map_mul, map_inv, ← e, mem_center_iff.mp c.2,
              mul_inv_cancel_right]⟩, rfl⟩) (fun _ _ _ _ => mul_mem) (fun _ _ => inv_mem))
    (T.isClosed_of_isOpen <| Subgroup.isOpen_mono (fun g hg => by
      have h1 : rF g = 1 := AlgEquiv.ext fun x =>
        ext ((rcF g x).trans (congrArg (·.1) (hg ⟨_, x, rfl⟩)))
      let gH : H := ⟨g, show rF g ∈ H0 from h1.symm ▸ H0.one_mem⟩
      exact ⟨gH, show θ gH ∈ C by
        rw [show θ gH = l 1 from congrArg l (ext h1), map_one]; exact C.one_mem, rfl⟩)
      (x21 hFM))
  let _ : CommGroup (center P) := { (inferInstance : Group _) with
    mul_comm := fun a b => ext (mem_center_iff.mp b.2 a.1) }
  have hNC : card N ≤ p ^ r := by
    refine (Nat.card_mono (C : Set P).toFinite ?_).trans <| (Nat.card_image_le (Set.toFinite _)
      ).trans (x0a (fun z => ext (hPe z.1)) hp.out.pos yC)
    rintro _ ⟨a, ha : rLF a.1 = 1, rfl⟩; let J := iE.fieldRange.fixingSubgroup.map rF
    obtain ⟨t, hgs, he⟩ : a.1 ∈ J := by
      rw [← fixingSubgroup_fixedField J]; rintro ⟨z, hz⟩
      obtain ⟨w, hw⟩ := (InfiniteGalois.fixedField_fixingSubgroup iE.fieldRange).le (fun ⟨t, hgs⟩ =>
        ext ((rcF t z).symm.trans (congrArg (·.1) (hz ⟨_, t, hgs, rfl⟩))) : inclusion hFM z ∈ _)
      exact ext <| (rcLF a.1 ⟨z.1, (congrArg (·.1) hw : w.1 = z.1) ▸ w.2, z.2⟩
        ).symm.trans (by rw [ha]; rfl)
    obtain ⟨k, hC, hu⟩ := hsub fun z hz => hgs ⟨z, ⟨z.1, hz⟩, rfl⟩
    exact (congrArg l (ext ((congrArg rF hu).trans he)) : θ k = l a) ▸ hC
  exact ((Nat.pow_lt_pow_right hp.out.one_lt (r + 2).lt_succ_self).trans_le hPc).not_ge <| by
    rw [← Subgroup.card_mul_index N, Subgroup.index_eq_card, pow_add]; exact Nat.mul_le_mul hNC hle

/-- If `ϖ ∈ N_{K(ζ^{1/p})/K}(K(ζ^{1/p})ˣ)`, `kummerKer p K ϖ` needs `> d` normal generators. -/
theorem norm_uniformizer_heisenberg_obstruction (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hq : 1 < pPowerRootsCard p K) {ζ : K} (hζ : IsPrimitiveRoot ζ (pPowerRootsCard p K))
    {ξ : AlgebraicClosure K} (hξ : ξ ^ p = algebraMap K (AlgebraicClosure K) ζ)
    {ϖ : K} (hϖ : IsUniformizer p K ϖ)
    (hnorm : ∃ α : IntermediateField.adjoin K ({ξ} : Set (AlgebraicClosure K)),
      α ≠ 0 ∧ Algebra.norm K α = ϖ) :
    ¬ IsClosedNormalGenByLe (maxProPExt p K ≃ₐ[K] maxProPExt p K) (kummerKer p K ϖ)
        (Module.finrank ℚ_[p] K) ∧
    ¬ HasEquivariantDemushkinBasis p K ϖ := by
  suffices hno : ¬ IsClosedNormalGenByLe _ (kummerKer p K ϖ) (finrank ℚ_[p] K) from
    ⟨hno, fun ⟨x, _, _, hk⟩ => hno ⟨fun i => x i.succ.succ, hk⟩⟩
  rintro ⟨y, hy⟩; let R := AlgebraicClosure K; let d := finrank ℚ_[p] K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨s, hs, hq_eq, _, Ks, hst, hkle, hkn, iso, hiso, _⟩ := x4d p hodd K hq hϖ
  obtain ⟨_, r0, _, hq', h0z, hnp0, _⟩ := x50 p K hq
  rw [hq_eq] at hζ hq'; obtain rfl := Nat.pow_right_injective hp.out.one_lt hq'
  obtain ⟨hv0, hw1⟩ := (q14 p K ϖ).mp hϖ
  have hr_np z (hz : z ^ p = ζ) : False := let ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one h0z.pow_eq_one
    hnp0 (z ^ k) (by rw [← pow_mul, mul_comm, pow_mul, hz, hk])
  have hr1 := w0b hp.out hs hζ
  have hnpϖ := x41 s hζ.pow_eq_one hv0 hw1
  obtain ⟨w, hw⟩ := exists_pow_nat_eq (algebraMap K R ϖ) hp.out.pos
  obtain ⟨E, hLE, hEf, hEn, f, hfc⟩ := (heisenberg_kummer_iff_isNorm p hodd K hr1 hr_np
    (fun r z h => hnpϖ r z (mul_comm ϖ _ ▸ h)) hξ hw).mpr hnorm
  have _ := hEf; have _ := hEn; have _ : IsGalois K E := .mk
  let uz := Units.mk0 ζ (hζ.ne_zero (pow_ne_zero s hp.out.ne_zero)); let uw := Units.mk0 ϖ hv0
  let gA (i : Fin 2) : Kˣ ⧸ kthPowerSubgroup p K := if i = 0 then mk uz else mk uw
  let A := closure (range gA)
  obtain ⟨c, r, hci, hr⟩ := x11 (R := R) A (local_kummer_rank_eq p K hodd hq)
    (x0a x83 hp.out.pos gA)
  have hEA (b : Kˣ) : (∃ z : E, z ^ p = algebraMap K E b) → mk b ∈ A := fun ⟨z, hzp⟩ => by
    let l := x73 hr1 (x18 b.ne_zero hzp) hzp
    obtain ⟨y12, hy12⟩ := (InfiniteGalois.fixedField_fixingSubgroup (inclusion hLE).fieldRange).le
      (show z ∈ _ from fun ⟨g, hg⟩ => by
        obtain ⟨h1, h2⟩ := (hfc g).mp fun x hx => hg ⟨x, ⟨x.1, hx⟩, rfl⟩
        let u : HeisenbergFp p := ((f g).2.2, 0, 0); let v : HeisenbergFp p := (0, 1, 0)
        have he : f g = u * v * u⁻¹ * v⁻¹ := Prod.ext
          (h1.trans (by change (0 : ZMod p) = u.1 + 0 + -u.1 + -0
                        rw [add_zero, neg_zero, add_zero, add_neg_cancel])) (Prod.ext
          (h2.trans (by change (0 : ZMod p) = 0 + 1 + -0 + -1
                        rw [zero_add, neg_zero, add_zero, add_neg_cancel]))
          (by change u.1 = 0 + 0 + u.1 * 1 + (-0 + _ * 0) + _ * -0 +
                (-0 + 0 * 1) + (u.1 + 0 + -u.1) * -1
              simp only [zero_add, add_zero, neg_zero, mul_zero, zero_mul, mul_one,
                add_neg_cancel]))
        have hl1 : l.1 g = 1 := by
          rw [← f.symm_apply_apply g, he]
          simp only [map_mul, map_inv, mul_inv_cancel_comm, mul_inv_cancel]
        change g z = z; rw [l.2 g, hl1, toAdd_one, val_zero, pow_zero, map_one, one_mul])
    let Kx := adjoin K ({ξ} : Set R)
    have _ := finite_of_finrank_pos ((q21 hp.out hr1 hr_np hξ).1 ▸ hp.out.pos)
    obtain ⟨r2, _, y1, hy1⟩ := w02 (hr1.map_of_injective (algebraMap K Kx).injective)
      (w03 b.ne_zero) (fun t ht =>
        let ⟨k, _, c0, hc0⟩ := w02 hr1 hv0 hr_np hξ t ht; hnpϖ k c0 hc0) hw
      ((q3a (adjoin Kx ({w} : Set R)) _
        (by rw [restrictScalars_adjoin_eq_sup, ← adjoin_union, Set.singleton_union])).symm y12)
      (ext ((congrArg (· ^ p) (congrArg (·.1) hy12)).trans (congrArg (·.1) hzp)))
    obtain ⟨r1, _, c0, hc0⟩ := w02 hr1 (mul_ne_zero b.ne_zero (pow_ne_zero r2 hv0)) hr_np hξ
      y1 (by rw [map_mul, map_pow]; exact hy1)
    let qK := mk' (kthPowerSubgroup p K)
    have h1 : qK b * (qK uw ^ r2 * qK uz ^ r1) = 1 := by
      rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
      exact x58 (p := p) (by
        change c0 ^ p = b.1 * (ϖ ^ r2 * ζ ^ r1); exact hc0.trans (mul_assoc _ _ _))
    exact (eq_inv_of_mul_eq_one_left h1 : mk b = _) ▸ A.inv_mem (A.mul_mem
      (A.pow_mem (subset_closure ⟨1, rfl⟩) r2) (A.pow_mem (subset_closure ⟨0, rfl⟩) r1))
  obtain ⟨hFf, hFn, I, hI⟩ := w1f hr1 E A hEA c hci r hr
  let F := E ⊔ adjoin K (range r); have _ := hFf; have _ := hFn; have _ := hkn
  let Θ := I.trans (f.prodCongr (.refl _))
  have _ := Nat.finite_of_card_ne_zero (pr_06 p ▸ pow_ne_zero 3 hp.out.ne_zero)
  have hPc : card (HeisenbergFp p × (Fin d → Multiplicative (ZMod p))) = p ^ (d + 3) := by
    rw [Nat.card_prod, pr_06, Nat.card_pi, pow_add, mul_comm]
    simp only [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have _ := (hst 0).2.1; have hKb : Ks 0 = ⊥ := finrank_eq_one_iff.mp (hst 0).2.2.2
  have : Normal K (maxProPExt p K) := q25 p K
  exact x9c (M := maxProPExt p K) hodd hs hq_eq
    (le_sSup ⟨hFf, hFn, .of_card (by rw [Nat.card_congr Θ.toEquiv, hPc])⟩)
    (hst 0).1 (show Ks 0 ≤ F from hKb.symm ▸ bot_le) hkle iso (hiso 0) hPc.ge
    (fun g => Prod.ext (hFp_p p hodd g.1) (funext fun i => x37 (g.2 i)))
    (Θ.toMonoidHom.comp (Subgroup.subtype _))
    (fun q => ⟨⟨Θ.symm q, x71 _ hKb _⟩, Θ.apply_symm_apply q⟩)
    (fun g hgf => mem_center_iff.mpr fun t => Prod.ext
      (mem_center_iff.mp (pr_07 p <| (hfc _).mp fun x hx =>
        ext <| (hI g.1 x).trans <| congrArg (·.1) <|
          hgf ⟨x.1, (le_sup_left : E ≤ F) x.2⟩ <| (w17 (subset_adjoin K _ ⟨s + 1, .inl (by
              rw [pow_succ', pow_mul, hξ, ← map_pow, hζ.pow_eq_one, map_one])⟩)
            (subset_adjoin K _ ⟨1, .inr (by rwa [pow_one])⟩) : _ ≤ kummerExt p K ϖ) hx) t.1)
      (mul_comm t.2 _)) y true (fun _ => hKb) hy

/-- `kummerKer p K ϖ` is never topologically finitely generated for odd `p` and `q > 1`. -/
theorem kummer_kernel_not_topologically_fg (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hq : 1 < pPowerRootsCard p K) {ϖ : K} (hϖ : IsUniformizer p K ϖ) :
    ¬ IsTopologicallyFGSet (maxProPExt p K ≃ₐ[K] maxProPExt p K) (kummerKer p K ϖ) := by
  rintro ⟨r, y, hy⟩; let R := AlgebraicClosure K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨s, hs, hq_eq, _, Ks, hst, hkle, hkn, iso, hiso, _⟩ := x4d p hodd K hq hϖ
  let n := r + 1; let Kn := Ks n; obtain ⟨hKn_k, hKn_f, hKn_n, hKn_d⟩ := hst n
  have _ := hKn_f; have _ := hKn_n; have _ := hkn
  let algKn : Algebra ℚ_[p] Kn := ((algebraMap K Kn).comp (algebraMap ℚ_[p] K)).toAlgebra
  let _ : Module ℚ_[p] Kn := algKn.toModule
  have : IsScalarTower ℚ_[p] K Kn := .of_algebraMap_eq fun _ => rfl
  have hfKn : @FiniteDimensional ℚ_[p] Kn _ _ algKn.toModule := Module.Finite.trans K Kn
  let D := @finrank ℚ_[p] Kn _ _ algKn.toModule
  have hD : r < D := r.lt_succ_self.trans_le <| ((by omega : n ≤ 2 * n).trans
    (Nat.lt_pow_self hp.out.one_lt).le).trans <| by
      have := Module.Free.of_divisionRing ℚ_[p] K; have := Module.Free.of_divisionRing K Kn
      rw [show D = _ from (finrank_mul_finrank ℚ_[p] K Kn).symm, hKn_d]
      exact Nat.le_mul_of_pos_left _ Module.finrank_pos
  obtain ⟨_, r0, hs0, _, h0z, _⟩ := x50 p K hq
  have hζ1 := (w0b hp.out hs0 h0z).map_of_injective (algebraMap K Kn).injective
  have hqKn : 1 < pPowerRootsCard p Kn := by
    let S : Set Kn := {x | ∃ k, x ^ p ^ k = 1}
    have : Finite S := (((X : Kn[X]) ^ p ^ D - 1).rootSet_finite Kn).subset fun x ⟨_, hk⟩ => by
      rw [mem_rootSet_of_ne (by
        rw [← map_one (C : Kn →+* Kn[X])]
        exact X_pow_sub_C_ne_zero (pow_pos hp.out.pos D) (1 : Kn))]
      obtain ⟨_ | j, _, hj⟩ := (Nat.dvd_prime_pow hp.out).mp (orderOf_dvd_of_pow_eq_one hk)
      · rw [orderOf_eq_one_iff.mp hj, map_sub, map_pow, map_one, aeval_X, one_pow, sub_self]
      have hjD : j < D := (Nat.lt_pow_self hp.out.one_lt).trans_le <|
        (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hp.out.one_lt)).trans
          (@x4a p hp hodd (j + 1) (by omega) Kn _ algKn hfKn x
            (hj ▸ IsPrimitiveRoot.orderOf x))
      rw [map_sub, map_pow, map_one, aeval_X,
        orderOf_dvd_iff_pow_eq_one.mp (hj ▸ pow_dvd_pow p hjD), sub_self]
    have : Nontrivial S := ⟨⟨1, 0, one_pow _⟩, ⟨_, 1, (pow_one p).symm ▸ hζ1.pow_eq_one⟩,
      fun h => hζ1.ne_one hp.out.one_lt (congrArg (·.1) h).symm⟩
    exact Finite.one_lt_card
  obtain ⟨c, rn, hci, hrn⟩ := x11 (R := R) (k := 0) ⊥
    (@local_kummer_rank_eq p hp Kn _ algKn hfKn hodd hqKn) (by rw [Subgroup.card_bot, pow_zero])
  let M : IntermediateField Kn R := ⊥ ⊔ adjoin Kn (range rn); let MK := M.restrictScalars K
  obtain ⟨hMf, hMn, In, _⟩ := w1f hζ1 ⊥ ⊥ (fun _ ⟨z, hz⟩ =>
    let ⟨c0, hc0⟩ := mem_bot.mp z.2; x58 <| (algebraMap Kn R).injective
      (by rw [map_pow, hc0]; exact congrArg (·.1) hz)) c hci rn hrn
  have _ := hMf; have _ := hMn; let F := normalClosure K MK R
  have : FiniteDimensional K MK := show FiniteDimensional K M from Module.Finite.trans Kn M
  have _ := normalClosure.is_finiteDimensional K MK R; have _ := normalClosure.normal K MK R
  have : IsGalois K F := .mk; have hKM : Kn ≤ MK := fun x hx => M.algebraMap_mem ⟨x, hx⟩
  have hKF := hKM.trans (le_normalClosure MK); let KnF := (inclusion hKF).fieldRange
  let _ : Algebra Kn F := (inclusion hKF).toAlgebra
  have : IsScalarTower K Kn F := .of_algebraMap_eq fun _ => rfl
  have _ := Normal.tower_top_of_normal K Kn F; let _ : Algebra M F :=
    (inclusion (le_normalClosure MK)).toAlgebra
  have : IsScalarTower Kn M F := .of_algebraMap_eq fun _ => rfl
  let fk : KnF.fixingSubgroup →* (F ≃ₐ[Kn] F) :=
    ⟨⟨fun g => { g.1.toRingEquiv with commutes' := fun z => g.2 ⟨_, z, rfl⟩ }, rfl⟩, fun _ _ => rfl⟩
  have hpg : IsPGroup p (F ≃ₐ[K] F) := by
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (show IsPGroup p KnF.fixingSubgroup from fun g => ⟨1, by
      rw [pow_one]; refine ext <| AlgEquiv.ext fun z =>
        x74 (σ := (g ^ p).1) ((normalClosure_def' MK).le.trans <| iSup_le fun f => ?_) z.2
      have hfF : MK.map f ≤ F := (le_iSup (MK.map ·) f).trans (normalClosure_def' MK).ge
      have hfK : Kn.map f ≤ Kn := normal_iff_forall_map_le.mp hKn_n f
      refine (map_mono f (show MK = Kn ⊔ adjoin K (range rn) by
        change (⊥ ⊔ adjoin Kn (range rn)).restrictScalars K = _
        rw [bot_sup_eq, restrictScalars_adjoin_eq_sup]).le).trans ?_
      rw [IntermediateField.map_sup, adjoin_map]
      refine sup_le (hfK.trans fun x hx => ⟨⟨x, hKF hx⟩, (g ^ p).2 ⟨_, ⟨x, hx⟩, rfl⟩, rfl⟩)
        (adjoin_le_iff.mpr <| Set.image_subset_iff.mpr <| Set.range_subset_iff.mpr fun i => ?_)
      let y : F := ⟨f (rn i), hfF ⟨_, (le_sup_right : _ ≤ M) (subset_adjoin Kn _ ⟨i, rfl⟩), rfl⟩⟩
      refine ⟨y, show (fk (g ^ p)) y = y from ?_, rfl⟩
      rcases eq_or_ne y 0 with h0 | h0
      · rw [h0, map_zero]
      let l := x73 hζ1 h0 (ext
        ((map_pow f _ p).symm.trans (congrArg f (hrn i))) :
          y ^ p = algebraMap Kn F ⟨f (c i).1.1, hfK ⟨_, (c i).1.2, rfl⟩⟩)
      rw [l.2, show l.1 _ = 1 by rw [map_pow fk, map_pow l.1, x37], toAdd_one, val_zero,
        pow_zero, map_one, one_mul]⟩)
    exact .of_card (by
      have := Module.Free.of_divisionRing K KnF; have := Module.Free.of_divisionRing KnF F
      have := Module.Free.of_divisionRing K Kn; have := Module.Free.of_divisionRing K F
      rw [card_aut_eq_finrank, ← finrank_mul_finrank K KnF F, show finrank K KnF = p ^ (2 * n) from
          (ofInjectiveField (inclusion hKF)).symm.toLinearEquiv.finrank_eq.trans hKn_d,
        ← card_fixingSubgroup_eq_finrank, ha, ← pow_add])
  have : Normal K (maxProPExt p K) := q25 p K
  exact x9c (M := maxProPExt p K) hodd hs hq_eq (le_sSup ⟨‹_›, ‹_›, hpg⟩) hKn_k hKF hkle iso
    (hiso n)
    (by rw [Nat.card_pi]; simpa [D] using Nat.pow_le_pow_right hp.out.pos (by omega))
    (fun q => funext fun i => x37 (q i))
    (((MonoidHom.snd _ _).comp In.toMonoidHom).comp ((restrictNormalHom M).comp fk))
    ((Prod.snd_surjective.comp In.surjective).comp <| (restrictNormalHom_surjective F).comp
      fun t => ⟨⟨t.restrictScalars K, by rintro ⟨_, z, rfl⟩; exact t.commutes z⟩, rfl⟩)
    (fun _ _ => mem_center_iff.mpr (mul_comm · _)) y false Bool.noConfusion hy

/-- Cyclotomic counterexample `K = ℚ_[p](ζ_{p^s})` with uniformizer `ϖ = 1 - ζ_{p^s}` (`p` odd). -/
theorem cyclotomic_padic_counterexample (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
      (_ : FiniteDimensional ℚ_[p] K) (ϖ : K), Module.finrank ℚ_[p] K = p ^ (s - 1) * (p - 1) ∧
      pPowerRootsCard p K = p ^ s ∧
      1 < pPowerRootsCard p K ∧
      IsUniformizer p K ϖ ∧
      ¬ IsClosedNormalGenByLe (maxProPExt p K ≃ₐ[K] maxProPExt p K) (kummerKer p K ϖ)
          (Module.finrank ℚ_[p] K) ∧
      ¬ HasEquivariantDemushkinBasis p K ϖ ∧
      ¬ IsTopologicallyFGSet (maxProPExt p K ≃ₐ[K] maxProPExt p K) (kummerKer p K ϖ) := by
  let R := AlgebraicClosure ℚ_[p]
  obtain ⟨v1, h0⟩ := exists_root (∑ j ∈ Finset.range p, (X : R[X]) ^ j) <| ne_of_gt <|
    natDegree_pos_iff_degree_pos.mp <| (Nat.sub_pos_of_lt hp.out.one_lt).trans_le <|
      le_natDegree_of_ne_zero (by simp [finsetSum_coeff, hp.out.pos])
  have hsm : ∑ j ∈ Finset.range p, v1 ^ j = 0 := by
    simpa only [IsRoot.def, eval_finsetSum,
      eval_pow, eval_X] using h0
  obtain ⟨ch, _, _, hcp⟩ := x0f (p := p) v1; let r0 := ch (s - 1)
  have h0z : IsPrimitiveRoot r0 (p ^ s) := Nat.sub_add_cancel hs ▸ x26 hp.out
    (by rw [pow_succ, pow_mul, hcp]; exact sub_eq_zero.mp (by rw [← geom_sum_mul, hsm, zero_mul]))
    fun h1 => hp.out.ne_zero (by rw [hcp] at h1; simpa [h1] using hsm)
  let K := adjoin ℚ_[p] ({r0} : Set R); let r : K := ⟨r0, mem_adjoin_simple_self ℚ_[p] r0⟩
  have hi : IsIntegral ℚ_[p] r0 := ⟨X ^ p ^ s - 1, monic_X_pow_sub_C _
    (pow_ne_zero s hp.out.ne_zero), by simp [h0z.pow_eq_one]⟩
  have hζ : IsPrimitiveRoot r (p ^ s) :=
    (IsPrimitiveRoot.map_iff_of_injective K.val.injective).mp h0z
  have hg : Algebra.adjoin ℚ_[p] ({r} : Set K) = ⊤ := top_unique fun x _ => by
    have hx : (x : R) ∈ Algebra.adjoin ℚ_[p] {r0} :=
      adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic ▸ x.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx ⊢; obtain ⟨Q, hQ⟩ := hx
    exact ⟨Q, ext ((Q.hom_eval₂ _ K.val.toRingHom r).trans hQ)⟩
  have _ := adjoin.finiteDimensional hi
  obtain ⟨hd, _, _, _, _, hu, hqe⟩ := w04 p hodd hs K hζ hg
  have hq : 1 < pPowerRootsCard p K := hqe ▸ one_lt_pow₀ hp.out.one_lt (by omega)
  obtain ⟨_, hξ⟩ := exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) r) hp.out.pos
  obtain ⟨h1, h2⟩ := norm_uniformizer_heisenberg_obstruction p hodd K hq (hqe ▸ hζ) hξ hu (by
    simpa using ((cyclotomic_uniformizer_norm_dichotomy p hodd hs K hζ hg hξ).2 0).2)
  exact ⟨K, inferInstance, _, hd, hqe, hq, hu, h1, h2,
    kummer_kernel_not_topologically_fg p hodd K hq hu⟩

/-- Disproof of the equivariant Demushkin presentation conjecture for local pro-`p` groups. -/
theorem mathoverflow_512667 :
    ¬ (∀ (p : ℕ) [Fact p.Prime], Odd p →
      ∀ (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K],
        let d := Module.finrank ℚ_[p] K
        let q := pPowerRootsCard p K
        1 < q →
        ∀ (ϖ : K), IsUniformizer p K ϖ →
          let G := (maxProPExt p K ≃ₐ[K] maxProPExt p K)
          ∃ x : Fin (d + 2) → G, (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ ∧
            demushkinRelator q d x = 1 ∧
            ((Subgroup.normalClosure
              (Set.range (fun i : Fin d => x i.succ.succ))).topologicalClosure : Set G) =
                kummerKer p K ϖ) := by
  intro hall; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨K, _, ϖ, _, _, hq, hϖ, _, hnb, _⟩ :=
    cyclotomic_padic_counterexample 3 ⟨1, rfl⟩ (s := 1) le_rfl
  exact hnb (hall 3 ⟨1, rfl⟩ K hq ϖ hϖ)

end ArithmeticObstruction

end Mathoverflow512667

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512667.main) :=
  fun H => Mathoverflow512667.mathoverflow_512667 fun p _ ho K _ _ _ hq ϖ hϖ =>
    let ⟨x, h1, h2, h3⟩ := H p ho K hq ϖ hϖ
    let f i := if h : i < Module.finrank ℚ_[p] K + 2 then x ⟨i, h⟩ else 1
    have hc : ∀ m, OMA.S_mo_512667.commPairProd m f = Mathoverflow512667.commPairProd m f :=
      Nat.rec rfl fun _ => congrArg (· * _)
    ⟨x, h1, by
      change x 0 ^ Mathoverflow512667.pPowerRootsCard p K * Mathoverflow512667.commPairProd _ f = 1
      rw [← hc]; exact h2, h3⟩
