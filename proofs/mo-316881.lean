import OMAStatements.S_mo_316881
import Mathlib

/-!
# Disproof of MathOverflow 316881: Abelian variety over `ℚ` with many roots of unity

We prove `¬ (type_of% @OMA.S_mo_316881.main)`: no abelian variety `A` over `ℚ` of dimension `g ≥ 1`
can have, for every odd prime `p`, at most one subgroup `G ⊂ A[p](ℚ̄)` of order `p` with
`ζ_p ∉ ℚ(G)`.

Proof outline:
1. Construct an actual complex conjugation involution `c ∈ Gal(ℚ̄/ℚ)` via an embedding `ℚ̄ →ₐ[ℚ] ℂ`,
   and prove `IsCyclotomicMult p c (-1)` for every prime `p`, so `c(ζ) = ζ⁻¹ ≠ ζ` for every odd
   prime `p` and primitive `p`-th root of unity `ζ ∈ ℚ̄`.
2. For any alternating non-degenerate bilinear form `B` on a `2g`-dimensional `ℤ/pℤ`-vector space
   `V` (`p` odd) and any involution `T : V ≃ₗ V` satisfying `B(Tx, Ty) = -B(x, y)`, prove that the
   `+1`-eigenspace `V₊ = ker(T - id)` has `dim V₊ = g`.
3. **Case `g ≥ 2`**: Pick any odd prime `p ∤ polDeg`. Since `dim V₊ = g ≥ 2`, choose two linearly
   independent vectors `v₁, v₂ ∈ V₊`. The order-`p` subgroups `G₁ = ⟨v₁⟩` and `G₂ = ⟨v₂⟩` are
   distinct and fixed pointwise by `c`, so `ζ_p ∉ ℚ(G₁)` and `ζ_p ∉ ℚ(G₂)`.
4. **Case `g = 1`**: At a prime `ℓ` of good reduction, the Frobenius characteristic polynomial is
   `P = X² + b X + c₀ ∈ ℤ[X]`. From Galois equivariance of the Weil pairing for large primes `p`,
   we deduce `c₀ = ℓ`. From the Weil modulus bound `‖z‖² = ℓ` on the complex roots of `P`, we get
   `b² ≤ 4ℓ`, and since `ℓ` is prime (`4ℓ` is not a square), the discriminant `D = b² - 4ℓ < 0`.
5. Using the Jacobi symbol and quadratic reciprocity (`jacobiSym.quadratic_reciprocity'` + CRT),
   prove that for any `D < 0` and `M > 0`, there is an odd prime `p ∤ M` with
   `¬ IsSquare (D : ZMod p)`.
6. At such a prime `p ∤ 2 * ℓ * polDeg`, `ρ_p(frob)` has no eigenvalue in `ℤ/pℤ`, hence fixes no
   order-`p` subgroup of `A[p]`. Thus `G₀ = V₊` (fixed pointwise by `c`) and `G₁ = ρ_p(frob)(G₀)`
   (fixed pointwise by `frob * c * frob⁻¹`) are two distinct order-`p` subgroups with `ζ_p ∉ ℚ(G₀)`
   and `ζ_p ∉ ℚ(G₁)`.
-/

namespace ProofMO316881

open OMA.S_mo_316881
open scoped NumberTheorySymbols

noncomputable section

/-! ### Section 1: Complex Conjugation in `Gal(ℚ̄/ℚ)` and Primitive `p`-th Roots of Unity -/

/-- Existence of a primitive `p`-th root of unity in `AlgebraicClosure ℚ` for every prime `p`. -/
lemma exists_primitiveRoot_algClosure (p : ℕ) [Fact p.Prime] :
    ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : NeZero (p : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) p

/-- Construct complex conjugation `c : GalQ` (`c * c = 1`) acting as `ζ ↦ ζ⁻¹` on all primitive
`p`-th roots of unity. -/
lemma exists_complex_conj :
    ∃ c : GalQ, c * c = 1 ∧ ∀ (p : ℕ) [Fact p.Prime], IsCyclotomicMult p c (-1) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  let ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let conjC : ℂ →ₐ[ℚ] ℂ :=
    { toRingHom := starRingEnd ℂ
      commutes' := fun q => by
        change starRingEnd ℂ (q : ℂ) = (q : ℂ)
        exact map_ratCast (starRingEnd ℂ) q }
  have hmem : ∀ x : AlgebraicClosure ℚ, ∃ y : AlgebraicClosure ℚ, ι y = conjC (ι x) := by
    intro x
    have hint : IsIntegral ℚ x := ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
    let P : Polynomial ℚ := minpoly ℚ x
    have hPsplit : (P.map (algebraMap ℚ (AlgebraicClosure ℚ))).Splits :=
      IsAlgClosed.splits _
    have h1 : Polynomial.aeval (ι x) P = 0 := by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have hroot : Polynomial.aeval (conjC (ι x)) P = 0 := by
      rw [Polynomial.aeval_algHom_apply, h1, map_zero]
    have hPlead : (P.map (algebraMap ℚ (AlgebraicClosure ℚ))).leadingCoeff = 1 :=
      ((minpoly.monic hint).map _).leadingCoeff
    let rts := (P.map (algebraMap ℚ (AlgebraicClosure ℚ))).roots
    have hfac : P.map (algebraMap ℚ (AlgebraicClosure ℚ)) =
        (rts.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
      have h := hPsplit.eq_prod_roots
      rw [hPlead, Polynomial.C_1, one_mul] at h
      exact h
    have hfacC : P.map (algebraMap ℚ ℂ) =
        (rts.map (fun r => Polynomial.X - Polynomial.C (ι r))).prod := by
      have hmap : P.map (algebraMap ℚ ℂ) =
          (P.map (algebraMap ℚ (AlgebraicClosure ℚ))).map ι.toRingHom := by
        rw [Polynomial.map_map]
        congr 1
        ext q
        exact (ι.commutes q).symm
      rw [hmap, hfac, Polynomial.map_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun r _ => ?_
      simp
    have hrootC : Polynomial.eval (conjC (ι x)) (P.map (algebraMap ℚ ℂ)) = 0 := by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def]
      exact hroot
    rw [hfacC, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hrootC
    rw [Multiset.mem_map] at hrootC
    obtain ⟨q, hq_mem, hq_zero⟩ := hrootC
    rw [Multiset.mem_map] at hq_mem
    obtain ⟨r, _, rfl⟩ := hq_mem
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq_zero
    exact ⟨r, hq_zero.symm⟩
  let cFun : AlgebraicClosure ℚ → AlgebraicClosure ℚ := fun x => Classical.choose (hmem x)
  have hcFun : ∀ x, ι (cFun x) = conjC (ι x) := fun x => Classical.choose_spec (hmem x)
  have hinv : ∀ x, cFun (cFun x) = x := fun x => by
    apply ι.injective
    change ι (cFun (cFun x)) = ι x
    rw [hcFun, hcFun]
    exact Complex.conj_conj (ι x)
  let c : GalQ :=
    { toFun := cFun
      invFun := cFun
      left_inv := hinv
      right_inv := hinv
      map_mul' := fun x y => by
        apply ι.injective
        change ι (cFun (x * y)) = ι (cFun x * cFun y)
        rw [hcFun, map_mul, map_mul, map_mul, hcFun, hcFun]
      map_add' := fun x y => by
        apply ι.injective
        change ι (cFun (x + y)) = ι (cFun x + cFun y)
        rw [hcFun, map_add, map_add, map_add, hcFun, hcFun]
      commutes' := fun q => by
        apply ι.injective
        change ι (cFun (algebraMap ℚ (AlgebraicClosure ℚ) q)) =
          ι (algebraMap ℚ (AlgebraicClosure ℚ) q)
        rw [hcFun, ι.commutes, conjC.commutes] }
  refine ⟨c, ?_, ?_⟩
  · ext x; exact hinv x
  · intro p hp ζ hζ
    have hp_pos : 0 < p := hp.out.pos
    have hpow : (ι ζ) ^ p = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    have hnorm_pow : ‖ι ζ‖ ^ p = 1 := by
      have := congrArg (fun z : ℂ => ‖z‖) hpow
      simpa [norm_pow] using this
    have hnorm : ‖ι ζ‖ = 1 := by
      have h0 : 0 ≤ ‖ι ζ‖ := norm_nonneg _
      rcases lt_trichotomy ‖ι ζ‖ 1 with hlt | heq | hgt
      · exfalso; linarith [pow_lt_one₀ h0 hlt hp.out.ne_zero]
      · exact heq
      · exfalso; linarith [one_lt_pow₀ hgt hp.out.ne_zero]
    have hconj_inv : conjC (ι ζ) = (ι ζ)⁻¹ := by
      have hmul : ι ζ * conjC (ι ζ) = 1 := by
        change ι ζ * starRingEnd ℂ (ι ζ) = 1
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
      exact eq_inv_of_mul_eq_one_right hmul
    have hcζ : c ζ = ζ⁻¹ := by
      apply ι.injective
      change ι (cFun ζ) = ι ζ⁻¹
      rw [hcFun, hconj_inv, map_inv₀]
    have hval : (-1 : ZMod p).val = p - 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero with ⟨k, rfl⟩
      exact ZMod.val_neg_one k
    rw [hcζ, hval]
    have hmul : ζ ^ (p - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hp_pos, hζ.pow_eq_one]
    exact (eq_inv_of_mul_eq_one_left hmul).symm

/-- For an odd prime `p`, a primitive `p`-th root of unity satisfies `ζ⁻¹ ≠ ζ`. -/
lemma primitiveRoot_inv_ne_self {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {ζ : AlgebraicClosure ℚ} (hζ : IsPrimitiveRoot ζ p) :
    ζ ^ (-1 : ZMod p).val ≠ ζ := by
  have hval : (-1 : ZMod p).val = p - 1 := by
    rcases Nat.exists_eq_succ_of_ne_zero hp.out.ne_zero with ⟨k, rfl⟩
    exact ZMod.val_neg_one k
  rw [hval]
  intro heq
  have hsq : ζ ^ 2 = 1 := by
    have hmul : ζ ^ (p - 1) * ζ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, hζ.pow_eq_one]
    rw [heq, ← sq] at hmul
    exact hmul
  have hdvd : p ∣ 2 := hζ.dvd_of_pow_eq_one 2 hsq
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  exact hp2 (le_antisymm hle hp.out.two_le)

/-! ### Section 2: Symplectic Involution Eigenspace Dimension (`dim V₊ = g`) -/

/-- Any totally isotropic subspace of a `2g`-dimensional space with a non-degenerate alternating
bilinear form has dimension at most `g`. -/
lemma finrank_le_of_isotropic {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {g : ℕ} (hdim : Module.finrank K V = 2 * g)
    (B : V →ₗ[K] V →ₗ[K] K) (hnondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    (W : Submodule K V) (hiso : ∀ x ∈ W, ∀ y ∈ W, B x y = 0) :
    Module.finrank K W ≤ g := by
  let ρ : V →ₗ[K] Module.Dual K W :=
    { toFun := fun v => (B v).comp W.subtype
      map_add' := fun u v => by ext w; simp
      map_smul' := fun c v => by ext w; simp }
  have hW_le : W ≤ LinearMap.ker ρ := by
    intro x hx
    rw [LinearMap.mem_ker]
    ext y
    exact hiso x hx y.1 y.2
  have hle_ker : Module.finrank K W ≤ Module.finrank K (LinearMap.ker ρ) :=
    Submodule.finrank_mono hW_le
  have hB_inj : Function.Injective B := by
    intro x y hxy
    apply sub_eq_zero.mp
    exact hnondeg (x - y) fun z => by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      exact LinearMap.congr_fun hxy z
  have hB_surj : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hB_inj
  have hρ_surj : Function.Surjective ρ := by
    intro f
    obtain ⟨fV, hfV⟩ := f.exists_extend
    obtain ⟨v, hv⟩ := hB_surj fV
    refine ⟨v, ?_⟩
    change (B v).comp W.subtype = f
    rw [hv, hfV]
  have hrange : LinearMap.range ρ = ⊤ := LinearMap.range_eq_top.mpr hρ_surj
  have hrk := LinearMap.finrank_range_add_finrank_ker ρ
  rw [hrange, finrank_top, Subspace.dual_finrank_eq, hdim] at hrk
  omega

/-- For an odd prime `p`, a `2g`-dimensional `ZMod p`-vector space `V` with a non-degenerate
alternating form `B`, and an involution `T : V ≃ₗ V` with `B(Tx, Ty) = -B(x, y)`, the
`+1`-eigenspace `ker(T - id)` has dimension exactly `g`. -/
lemma finrank_eigenspace_pos_eq {p g : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (hdim : Module.finrank (ZMod p) V = 2 * g)
    (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hnondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    (T : V ≃ₗ[ZMod p] V) (hT2 : ∀ x, T (T x) = x)
    (hBT : ∀ x y, B (T x) (T y) = - B x y) :
    Module.finrank (ZMod p) (LinearMap.ker (T.toLinearMap - LinearMap.id)) = g := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    exact hp2 (le_antisymm hle hp.out.two_le)
  let Vplus := LinearMap.ker (T.toLinearMap - LinearMap.id)
  let Vminus := LinearMap.ker (T.toLinearMap + LinearMap.id)
  have hdisj : Disjoint Vplus Vminus := by
    rw [Submodule.disjoint_def]
    intro v hv1 hv2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv1
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg] at hv2
    have h2v : (2 : ZMod p) • v = 0 := by
      have hvv : v = -v := hv1.symm.trans hv2
      rw [two_smul]
      exact (congrArg (v + ·) hvv).trans (add_neg_cancel v)
    have := congrArg (fun x => (2 : ZMod p)⁻¹ • x) h2v
    simpa [smul_smul, inv_mul_cancel₀ h2ne] using this
  have hsup : Vplus ⊔ Vminus = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let vp : V := (2 : ZMod p)⁻¹ • (v + T v)
    let vm : V := (2 : ZMod p)⁻¹ • (v - T v)
    have hvp : vp ∈ Vplus := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
      dsimp only [vp]
      change T ((2 : ZMod p)⁻¹ • (v + T v)) = (2 : ZMod p)⁻¹ • (v + T v)
      rw [map_smul, map_add, hT2, add_comm]
    have hvm : vm ∈ Vminus := by
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
      dsimp only [vm]
      change T ((2 : ZMod p)⁻¹ • (v - T v)) + (2 : ZMod p)⁻¹ • (v - T v) = 0
      rw [map_smul, map_sub, hT2, ← smul_add]
      have : T v - v + (v - T v) = 0 := by abel
      rw [this, smul_zero]
    have hsum : vp + vm = v := by
      dsimp only [vp, vm]
      rw [← smul_add]
      have hadd : v + T v + (v - T v) = (2 : ZMod p) • v := by rw [two_smul]; abel
      rw [hadd, smul_smul, inv_mul_cancel₀ h2ne, one_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup hvp hvm
  have hsum_dim : Module.finrank (ZMod p) Vplus + Module.finrank (ZMod p) Vminus = 2 * g := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Vplus Vminus
    rw [hsup, finrank_top, hdisj.eq_bot, finrank_bot, add_zero, hdim] at h
    exact h.symm
  have hiso_plus : ∀ x ∈ Vplus, ∀ y ∈ Vplus, B x y = 0 := by
    intro x hx y hy
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx hy
    have hx' : T x = x := hx
    have hy' : T y = y := hy
    have h := hBT x y
    rw [hx', hy'] at h
    have h2 : (2 : ZMod p) * B x y = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  have hiso_minus : ∀ x ∈ Vminus, ∀ y ∈ Vminus, B x y = 0 := by
    intro x hx y hy
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg] at hx hy
    have hx' : T x = -x := hx
    have hy' : T y = -y := hy
    have h := hBT x y
    rw [hx', hy', map_neg, map_neg, LinearMap.neg_apply, neg_neg] at h
    have h2 : (2 : ZMod p) * B x y = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  have hle1 := finrank_le_of_isotropic hdim B hnondeg Vplus hiso_plus
  have hle2 := finrank_le_of_isotropic hdim B hnondeg Vminus hiso_minus
  change Module.finrank (ZMod p) Vplus = g
  omega

/-- A 1-dimensional `ZMod p`-submodule has `Nat.card = p`. -/
lemma natCard_span_singleton {p : ℕ} [hp : Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {v : V} (hv : v ≠ 0) :
    Nat.card (Submodule.span (ZMod p) {v}).toAddSubgroup = p := by
  let e : ZMod p ≃ (Submodule.span (ZMod p) {v}).toAddSubgroup :=
    { toFun := fun a => ⟨a • v, Submodule.smul_mem _ a (Submodule.subset_span rfl)⟩
      invFun := fun x => Classical.choose (Submodule.mem_span_singleton.mp x.2)
      left_inv := fun a => by
        have h := Classical.choose_spec (Submodule.mem_span_singleton.mp
          (Submodule.smul_mem (Submodule.span (ZMod p) {v}) a (Submodule.subset_span rfl)))
        have hsub : (Classical.choose (Submodule.mem_span_singleton.mp
            (Submodule.smul_mem (Submodule.span (ZMod p) {v}) a (Submodule.subset_span rfl))) - a)
            • v = 0 := by rw [sub_smul, h, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
      right_inv := fun x => Subtype.ext
        (Classical.choose_spec (Submodule.mem_span_singleton.mp x.2)) }
  rw [← Nat.card_congr e, Nat.card_zmod]

/-! ### Section 3: Non-Square Prime Divisor for Strictly Negative Integers via Jacobi Symbols -/

/-- Every positive natural number factors as `m^2 * d` with `d ≥ 1` squarefree. -/
lemma exists_sq_mul_squarefree :
    ∀ n : ℕ, 0 < n → ∃ m d : ℕ, 0 < m ∧ Squarefree d ∧ n = m ^ 2 * d := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsf : Squarefree n
    · exact ⟨1, n, one_pos, hsf, by ring⟩
    · rw [Squarefree] at hsf
      push Not at hsf
      obtain ⟨k, hk_dvd, hk_nu⟩ := hsf
      have hk_ne0 : k ≠ 0 := by rintro rfl; simp at hk_dvd; omega
      have hk_ge2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        exact hk_nu (hk1 ▸ isUnit_one)
      obtain ⟨r, hr⟩ := hk_dvd
      have hr_pos : 0 < r := by
        by_contra h0; have hr0 : r = 0 := by omega
        rw [hr0, mul_zero] at hr; omega
      have hr_lt : r < n := by
        rw [hr]; have hk2 : 2 ≤ k * k := by nlinarith
        nlinarith
      obtain ⟨m, d, hm_pos, hd_sf, hr_eq⟩ := ih r hr_lt hr_pos
      refine ⟨k * m, d, Nat.mul_pos (by omega) hm_pos, hd_sf, ?_⟩
      rw [hr, hr_eq]; ring

/-- Remove all powers of a prime `q` from a positive natural number `K`: `K = q^v * S` with
`q.Coprime S` and `0 < S`. -/
lemma exists_prime_pow_mul_coprime (q : ℕ) (hq : q.Prime) :
    ∀ K : ℕ, 0 < K → ∃ v S : ℕ, 0 < S ∧ q.Coprime S ∧ K = q ^ v * S := by
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
    intro hK
    by_cases hdvd : q ∣ K
    · obtain ⟨K', hK'⟩ := hdvd
      have hK'_pos : 0 < K' := by
        by_contra h0; have : K' = 0 := by omega
        rw [this, mul_zero] at hK'; omega
      have hK'_lt : K' < K := by
        rw [hK']; have hq2 : 2 ≤ q := hq.two_le; nlinarith
      obtain ⟨v, S, hS, hcop, hEq⟩ := ih K' hK'_lt hK'_pos
      refine ⟨v + 1, S, hS, hcop, ?_⟩
      rw [hK', hEq, pow_succ']; ring
    · exact ⟨0, K, hK, hq.coprime_iff_not_dvd.mpr hdvd, by simp⟩

/-- Every odd prime `q` has a natural number `r` with `J(r | q) = -1`. -/
lemma exists_nat_jacobiSym_eq_neg_one (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ r : ℕ, J((r : ℤ) | q) = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hchar : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hq2
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hchar
  refine ⟨x.val, ?_⟩
  rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
  simpa [ZMod.natCast_zmod_val] using hx

/-- For every strictly negative integer `D < 0` and positive integer `M > 0`, there exists an odd
prime `p` not dividing `M` such that `D` is not a square in `ZMod p`. -/
lemma exists_odd_prime_nonsquare_of_neg {D : ℤ} (hD : D < 0) {M : ℕ} (hM : 0 < M) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ M ∧ ¬ IsSquare (D : ZMod p) := by
  have hn_pos : 0 < D.natAbs := Int.natAbs_pos.mpr (ne_of_lt hD)
  have hD_eq : D = - (D.natAbs : ℤ) := by omega
  obtain ⟨m, d, hm_pos, hd_sf, hnd⟩ := exists_sq_mul_squarefree D.natAbs hn_pos
  have hd_pos : 0 < d := by
    by_contra h0; have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hnd; omega
  have finish : ∀ N : ℕ, Odd N → J(-(d : ℤ) | N) = -1 →
      (∀ p : ℕ, p.Prime → p ∣ N → ¬ p ∣ M * m) →
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ M ∧ ¬ IsSquare (D : ZMod p) := by
    intro N hNodd hJN hcop
    obtain ⟨p, hp, hpN, hJp⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJN
    have hp2 : p ≠ 2 := hNodd.ne_two_of_dvd_nat hpN
    have hpMm : ¬ p ∣ M * m := hcop p hp hpN
    have hpM : ¬ p ∣ M := fun h => hpMm (dvd_mul_of_dvd_left h m)
    have hpm : ¬ p ∣ m := fun h => hpMm (dvd_mul_of_dvd_right h M)
    have hcop_m : Int.gcd (m : ℤ) p = 1 := by
      rw [Int.gcd_natCast_natCast]
      change m.Coprime p
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd.mpr hpm
    have hJD : J(D | p) = -1 := by
      have hD_fac : D = (m : ℤ) ^ 2 * (-(d : ℤ)) := by
        rw [hD_eq, hnd]; push_cast; ring
      rw [hD_fac, jacobiSym.mul_left, jacobiSym.sq_one' hcop_m, one_mul, hJp]
    exact ⟨p, hp, hp2, hpM, ZMod.nonsquare_of_jacobiSym_eq_neg_one hJD⟩
  by_cases hd_even : 2 ∣ d
  · obtain ⟨d₀, hd₀_eq⟩ := hd_even
    have hd₀_odd : Odd d₀ := by
      rw [Nat.odd_iff]
      by_contra h2
      have h2d : 2 ∣ d₀ := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨d', hd'⟩ := h2d
      have h4 : 2 * 2 ∣ d := ⟨d', by rw [hd₀_eq, hd']; ring⟩
      exact (by decide : ¬ IsUnit (2 : ℕ)) (hd_sf 2 h4)
    have hd₀_sf : Squarefree d₀ := hd_sf.squarefree_of_dvd ⟨2, by rw [hd₀_eq, mul_comm]⟩
    by_cases hd₀_1 : d₀ = 1
    · -- Case `d = 2`: `N = 8 * (M * m) - 1 ≡ 7 (mod 8)` has `J(-2 | N) = -1`.
      have hd2 : d = 2 := by rw [hd₀_eq, hd₀_1, mul_one]
      have hMm_pos : 0 < M * m := Nat.mul_pos hM hm_pos
      let N := 8 * (M * m) - 1
      have hNmod8 : N % 8 = 7 := by dsimp only [N]; omega
      have hNmod2 : N % 2 ≠ 0 := by omega
      have hNodd : Odd N := Nat.odd_iff.mpr (by omega)
      have hJN : J(-(d : ℤ) | N) = -1 := by
        rw [hd2]
        change J((-2 : ℤ) | N) = -1
        rw [jacobiSym.at_neg_two hNodd, ZMod.χ₈'_nat_eq_if_mod_eight, hNmod8, if_neg hNmod2]
        decide
      refine finish N hNodd hJN fun p hp hpN hpMm => ?_
      have h8 : p ∣ 8 * (M * m) := dvd_mul_of_dvd_right hpMm 8
      have hsub : 8 * (M * m) - N = 1 := by dsimp only [N]; omega
      exact hp.not_dvd_one (hsub ▸ Nat.dvd_sub h8 hpN)
    · -- Case `d = 2 * d₀` with `d₀ > 1` odd squarefree.
      obtain ⟨q, hq, hqd₀⟩ := Nat.exists_prime_and_dvd hd₀_1
      have hq2 : q ≠ 2 := hd₀_odd.ne_two_of_dvd_nat hqd₀
      obtain ⟨d₁, hd₁_eq⟩ := hqd₀
      have hd₁_odd : Odd d₁ := by
        rw [hd₁_eq] at hd₀_odd; exact (Nat.odd_mul.mp hd₀_odd).2
      have hcop_qd₁ : q.Coprime d₁ := by
        refine hq.coprime_iff_not_dvd.mpr fun hqd₁ => ?_
        obtain ⟨k, hk⟩ := hqd₁
        have hq2d : q * q ∣ d₀ := ⟨k, by rw [hd₁_eq, hk]; ring⟩
        exact hq.ne_one (Nat.isUnit_iff.mp (hd₀_sf q hq2d))
      obtain ⟨v, S, hS_pos, hcop_qS, hMm_eq⟩ :=
        exists_prime_pow_mul_coprime q hq (M * m) (Nat.mul_pos hM hm_pos)
      obtain ⟨r, hr⟩ := exists_nat_jacobiSym_eq_neg_one q hq hq2
      have hcop_q8 : q.Coprime 8 := by
        rw [show (8 : ℕ) = 2 ^ 3 from rfl]
        have hq_ndvd2 : ¬ q ∣ 2 := fun h =>
          hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
        exact (hq.coprime_iff_not_dvd.mpr hq_ndvd2).pow_right 3
      let A := 8 * d₁ * S
      have hcop_qA : q.Coprime A := (hcop_q8.mul_right hcop_qd₁).mul_right hcop_qS
      obtain ⟨b, hb_q, hb_A⟩ := Nat.chineseRemainder hcop_qA r 1
      let N := b + q * A
      have hN_q : N ≡ r [MOD q] := by
        dsimp only [N]
        have : q * A ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q A)
        simpa using hb_q.add this
      have hN_A : N ≡ 1 [MOD A] := by
        dsimp only [N]
        have : q * A ≡ 0 [MOD A] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left A q)
        simpa using hb_A.add this
      have hN_8 : N % 8 = 1 := by
        have h := hN_A.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right 8 d₁) S)
        simpa [Nat.ModEq] using h
      have hNmod2 : N % 2 ≠ 0 := by omega
      have hNodd : Odd N := Nat.odd_iff.mpr (by omega)
      have hN_d₁ : N ≡ 1 [MOD d₁] := hN_A.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left d₁ 8) S)
      have hN_S : N ≡ 1 [MOD S] := hN_A.of_dvd (dvd_mul_left S (8 * d₁))
      have hJN : J(-(d : ℤ) | N) = -1 := by
        rw [hd₀_eq]
        have hcast : -((2 * d₀ : ℕ) : ℤ) = (-2 : ℤ) * (d₀ : ℤ) := by push_cast; ring
        rw [hcast, jacobiSym.mul_left, jacobiSym.at_neg_two hNodd, ZMod.χ₈'_nat_eq_if_mod_eight,
          hN_8, if_neg hNmod2, if_pos (Or.inl rfl), one_mul,
          jacobiSym.quadratic_reciprocity' hd₀_odd hNodd]
        have hqr : qrSign N d₀ = 1 := by
          rw [qrSign.neg_one_pow hNodd hd₀_odd]
          have hev : Even (N / 2) := ⟨N / 4, by omega⟩
          exact (hev.mul_right _).neg_one_pow
        rw [hqr, one_mul, hd₁_eq, jacobiSym.mul_right' (N : ℤ) hq.ne_zero hd₁_odd.pos.ne']
        have hJq : J((N : ℤ) | q) = -1 := by
          have hmod : (N : ℤ) % (q : ℤ) = (r : ℤ) % (q : ℤ) := by exact_mod_cast hN_q
          rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left, hr]
        have hJd₁ : J((N : ℤ) | d₁) = 1 := by
          have hmod : (N : ℤ) % (d₁ : ℤ) = (1 : ℤ) % (d₁ : ℤ) := by exact_mod_cast hN_d₁
          rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left, jacobiSym.one_left]
        rw [hJq, hJd₁, mul_one]
      refine finish N hNodd hJN fun p hp hpN hpMm => ?_
      rw [hMm_eq] at hpMm
      rcases hp.dvd_mul.mp hpMm with hpqv | hpS
      · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpqv)
        subst hpq
        have h0 : N ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpN
        have hqr0 : p ∣ r := Nat.modEq_zero_iff_dvd.mp (hN_q.symm.trans h0)
        have hJ0 : J((r : ℤ) | p) = 0 := by
          have : NeZero p := ⟨hp.ne_zero⟩
          rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
          intro hcop
          exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hqr0 (dvd_refl p))
        rw [hr] at hJ0; norm_num at hJ0
      · have h0 : N ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpN
        have h1 : N ≡ 1 [MOD p] := hN_S.of_dvd hpS
        exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (h1.symm.trans h0))
  · -- `d` is odd and squarefree
    have hd_odd : Odd d := Nat.odd_iff.mpr (by omega)
    by_cases hd1 : d = 1
    · -- Case `d = 1`: `N = 4 * (M * m) - 1 ≡ 3 (mod 4)` has `J(-1 | N) = -1`.
      have hMm_pos : 0 < M * m := Nat.mul_pos hM hm_pos
      let N := 4 * (M * m) - 1
      have hNmod4 : N % 4 = 3 := by dsimp only [N]; omega
      have hNodd : Odd N := Nat.odd_iff.mpr (by omega)
      have hJN : J(-(d : ℤ) | N) = -1 := by
        rw [hd1, Nat.cast_one, jacobiSym.at_neg_one hNodd, ZMod.χ₄_nat_three_mod_four hNmod4]
      refine finish N hNodd hJN fun p hp hpN hpMm => ?_
      have h4 : p ∣ 4 * (M * m) := dvd_mul_of_dvd_right hpMm 4
      have hsub : 4 * (M * m) - N = 1 := by dsimp only [N]; omega
      exact hp.not_dvd_one (hsub ▸ Nat.dvd_sub h4 hpN)
    · -- Case `d > 1` odd squarefree.
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
      have hq2 : q ≠ 2 := hd_odd.ne_two_of_dvd_nat hqd
      obtain ⟨d₁, hd₁_eq⟩ := hqd
      have hd₁_odd : Odd d₁ := by
        rw [hd₁_eq] at hd_odd; exact (Nat.odd_mul.mp hd_odd).2
      have hcop_qd₁ : q.Coprime d₁ := by
        refine hq.coprime_iff_not_dvd.mpr fun hqd₁ => ?_
        obtain ⟨k, hk⟩ := hqd₁
        have hq2d : q * q ∣ d := ⟨k, by rw [hd₁_eq, hk]; ring⟩
        exact hq.ne_one (Nat.isUnit_iff.mp (hd_sf q hq2d))
      obtain ⟨v, S, hS_pos, hcop_qS, hMm_eq⟩ :=
        exists_prime_pow_mul_coprime q hq (M * m) (Nat.mul_pos hM hm_pos)
      obtain ⟨r, hr⟩ := exists_nat_jacobiSym_eq_neg_one q hq hq2
      have hcop_q4 : q.Coprime 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 from rfl]
        have hq_ndvd2 : ¬ q ∣ 2 := fun h =>
          hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
        exact (hq.coprime_iff_not_dvd.mpr hq_ndvd2).pow_right 2
      let A := 4 * d₁ * S
      have hcop_qA : q.Coprime A := (hcop_q4.mul_right hcop_qd₁).mul_right hcop_qS
      obtain ⟨b, hb_q, hb_A⟩ := Nat.chineseRemainder hcop_qA r 1
      let N := b + q * A
      have hN_q : N ≡ r [MOD q] := by
        dsimp only [N]
        have : q * A ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right q A)
        simpa using hb_q.add this
      have hN_A : N ≡ 1 [MOD A] := by
        dsimp only [N]
        have : q * A ≡ 0 [MOD A] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left A q)
        simpa using hb_A.add this
      have hN_4 : N % 4 = 1 := by
        have h := hN_A.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right 4 d₁) S)
        simpa [Nat.ModEq] using h
      have hNodd : Odd N := Nat.odd_iff.mpr (by omega)
      have hN_d₁ : N ≡ 1 [MOD d₁] := hN_A.of_dvd (dvd_mul_of_dvd_left (dvd_mul_left d₁ 4) S)
      have hN_S : N ≡ 1 [MOD S] := hN_A.of_dvd (dvd_mul_left S (4 * d₁))
      have hJN : J(-(d : ℤ) | N) = -1 := by
        rw [jacobiSym.neg (d : ℤ) hNodd, ZMod.χ₄_nat_one_mod_four hN_4, one_mul,
          jacobiSym.quadratic_reciprocity' hd_odd hNodd]
        have hqr : qrSign N d = 1 := by
          rw [qrSign.neg_one_pow hNodd hd_odd]
          have hev : Even (N / 2) := ⟨N / 4, by omega⟩
          exact (hev.mul_right _).neg_one_pow
        rw [hqr, one_mul, hd₁_eq, jacobiSym.mul_right' (N : ℤ) hq.ne_zero hd₁_odd.pos.ne']
        have hJq : J((N : ℤ) | q) = -1 := by
          have hmod : (N : ℤ) % (q : ℤ) = (r : ℤ) % (q : ℤ) := by exact_mod_cast hN_q
          rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left, hr]
        have hJd₁ : J((N : ℤ) | d₁) = 1 := by
          have hmod : (N : ℤ) % (d₁ : ℤ) = (1 : ℤ) % (d₁ : ℤ) := by exact_mod_cast hN_d₁
          rw [jacobiSym.mod_left, hmod, ← jacobiSym.mod_left, jacobiSym.one_left]
        rw [hJq, hJd₁, mul_one]
      refine finish N hNodd hJN fun p hp hpN hpMm => ?_
      rw [hMm_eq] at hpMm
      rcases hp.dvd_mul.mp hpMm with hpqv | hpS
      · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpqv)
        subst hpq
        have h0 : N ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpN
        have hqr0 : p ∣ r := Nat.modEq_zero_iff_dvd.mp (hN_q.symm.trans h0)
        have hJ0 : J((r : ℤ) | p) = 0 := by
          have : NeZero p := ⟨hp.ne_zero⟩
          rw [jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast]
          intro hcop
          exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hqr0 (dvd_refl p))
        rw [hr] at hJ0; norm_num at hJ0
      · have h0 : N ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpN
        have h1 : N ≡ 1 [MOD p] := hN_S.of_dvd hpS
        exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (h1.symm.trans h0))

/-! ### Section 4: Determinant of a 2D Alternating-Form Multiplier and Quadratic Discriminant -/

/-- On a 2-dimensional vector space `V` with a non-degenerate alternating bilinear form `B`, if
`B (M x) (M y) = c * B x y` for all `x, y`, then `M.det = c`. -/
lemma det_eq_of_alternating_two {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hdim : Module.finrank K V = 2)
    (B : V →ₗ[K] V →ₗ[K] K) (halt : ∀ x, B x x = 0)
    (hnondeg : ∀ x, (∀ y, B x y = 0) → x = 0)
    (M : V →ₗ[K] V) (c : K) (hBM : ∀ x y, B (M x) (M y) = c * B x y) :
    M.det = c := by
  let b : Module.Basis (Fin 2) K V := Module.finBasisOfFinrankEq K V hdim
  have hskew : ∀ x y, B y x = - B x y := fun x y => by
    have h := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hB01_ne : B (b 0) (b 1) ≠ 0 := by
    intro h0
    have hall : ∀ y, B (b 0) y = 0 := by
      intro y
      have hy : y = b.repr y 0 • b 0 + b.repr y 1 • b 1 := by
        conv_lhs => rw [← b.sum_repr y]
        rw [Fin.sum_univ_two]
      rw [hy, map_add, map_smul, map_smul, halt, h0, smul_zero, smul_zero, add_zero]
    exact b.ne_zero 0 (hnondeg (b 0) hall)
  let A : Matrix (Fin 2) (Fin 2) K := LinearMap.toMatrix b b M
  have hdet : M.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
    rw [← LinearMap.det_toMatrix b M]
    exact Matrix.det_fin_two A
  have hMb0 : M (b 0) = A 0 0 • b 0 + A 1 0 • b 1 := by
    conv_lhs => rw [← b.sum_repr (M (b 0))]
    rw [Fin.sum_univ_two]
    simp [A, LinearMap.toMatrix_apply]
  have hMb1 : M (b 1) = A 0 1 • b 0 + A 1 1 • b 1 := by
    conv_lhs => rw [← b.sum_repr (M (b 1))]
    rw [Fin.sum_univ_two]
    simp [A, LinearMap.toMatrix_apply]
  have hcalc : B (M (b 0)) (M (b 1)) = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * B (b 0) (b 1) := by
    rw [hMb0, hMb1]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      halt, mul_zero, zero_add, add_zero, hskew (b 0) (b 1)]
    ring
  have heq : (A 0 0 * A 1 1 - A 0 1 * A 1 0) * B (b 0) (b 1) = c * B (b 0) (b 1) :=
    hcalc.symm.trans (hBM (b 0) (b 1))
  rw [hdet]
  exact mul_right_cancel₀ hB01_ne heq

/-- Any monic degree-2 polynomial over `ℤ` equals `X^2 + C (P.coeff 1) * X + C (P.coeff 0)`. -/
lemma eq_quadratic_of_monic_deg_two {P : Polynomial ℤ} (hmon : P.Monic) (hdeg : P.natDegree = 2) :
    P = Polynomial.X ^ 2 + Polynomial.C (P.coeff 1) * Polynomial.X +
      Polynomial.C (P.coeff 0) := by
  ext n
  rcases n with _ | _ | _ | n
  · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
  · have h2 : P.coeff 2 = 1 := by rw [← hdeg]; exact hmon.leadingCoeff
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, h2]; norm_num
  · have hgt : P.natDegree < n + 3 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> first | contradiction | omega | ring

/-- If a monic degree-2 integer polynomial `P = X² + b X + ℓ` (with `ℓ` prime) has all complex
roots of squared modulus `ℓ`, then its discriminant `b² - 4ℓ` is strictly negative. -/
lemma disc_neg_of_weil_quadratic {ℓ : ℕ} (hℓ : ℓ.Prime) {P : Polynomial ℤ}
    (hmon : P.Monic) (hdeg : P.natDegree = 2) (hc0 : P.coeff 0 = (ℓ : ℤ))
    (hweil : ∀ z : ℂ, Polynomial.aeval z P = 0 → ‖z‖ ^ 2 = (ℓ : ℝ)) :
    P.coeff 1 ^ 2 - 4 * (ℓ : ℤ) < 0 := by
  set b : ℤ := P.coeff 1
  have hP_eq : P = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C (ℓ : ℤ) := by
    rw [← hc0]; exact eq_quadratic_of_monic_deg_two hmon hdeg
  have hdeg_ne : P.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]; decide
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ P hdeg_ne
  have hα_eq : α ^ 2 + (b : ℂ) * α + (ℓ : ℂ) = 0 := by
    rw [hP_eq] at hα; simpa using hα
  let β : ℂ := -(b : ℂ) - α
  have hβ : Polynomial.aeval β P = 0 := by
    rw [hP_eq]
    simp only [map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
    dsimp only [β]
    push_cast
    linear_combination hα_eq
  have hna : ‖α‖ ^ 2 = (ℓ : ℝ) := hweil α hα
  have hnb : ‖β‖ ^ 2 = (ℓ : ℝ) := hweil β hβ
  have hαβ : α + β = -(b : ℂ) := by dsimp only [β]; ring
  have hnorm_sum : |(b : ℝ)| ≤ ‖α‖ + ‖β‖ := by
    have h1 : ‖-(b : ℂ)‖ = |(b : ℝ)| := by rw [norm_neg, Complex.norm_intCast]
    rw [← h1, ← hαβ]
    exact norm_add_le α β
  have hsq_le : (b : ℝ) ^ 2 ≤ 4 * (ℓ : ℝ) := by
    have h1 : (b : ℝ) ^ 2 = |(b : ℝ)| ^ 2 := (sq_abs _).symm
    have h2 : |(b : ℝ)| ^ 2 ≤ (‖α‖ + ‖β‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hnorm_sum 2
    have h3 : (‖α‖ + ‖β‖) ^ 2 ≤ 2 * (‖α‖ ^ 2 + ‖β‖ ^ 2) := by
      nlinarith [sq_nonneg (‖α‖ - ‖β‖)]
    linarith
  have hsq_int : b ^ 2 ≤ 4 * (ℓ : ℤ) := by exact_mod_cast hsq_le
  have hne : b ^ 2 ≠ 4 * (ℓ : ℤ) := by
    intro heq
    have hnat : b.natAbs ^ 2 = 4 * ℓ := by
      have : ((b.natAbs ^ 2 : ℕ) : ℤ) = ((4 * ℓ : ℕ) : ℤ) := by
        push_cast; rw [sq_abs]; exact heq
      exact Int.ofNat.inj this
    have h2 : 2 ∣ b.natAbs := by
      have : 2 ∣ b.natAbs ^ 2 := ⟨2 * ℓ, by omega⟩
      exact Nat.prime_two.dvd_of_dvd_pow this
    obtain ⟨k, hk⟩ := h2
    have hk2 : k ^ 2 = ℓ := by
      have : 4 * k ^ 2 = 4 * ℓ := by rw [← hnat, hk]; ring
      omega
    have hkdvd : k ∣ ℓ := ⟨k, by rw [← hk2, sq]⟩
    rcases hℓ.eq_one_or_self_of_dvd k hkdvd with rfl | hk_eq
    · norm_num at hk2; exact hℓ.ne_one hk2.symm
    · rw [hk_eq] at hk2
      have hge := hℓ.two_le
      nlinarith
  omega

end

end ProofMO316881

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316881.main) := by
  rintro ⟨A, hA⟩
  obtain ⟨c, hc2, hc_cyc⟩ := ProofMO316881.exists_complex_conj
  have hc_apply2 : ∀ (p : ℕ) [Fact p.Prime] (x : A.torsion p),
      A.galoisRep p c (A.galoisRep p c x) = x := by
    intro p _ x
    change (A.galoisRep p c * A.galoisRep p c) x = x
    rw [← map_mul, hc2, map_one]; rfl
  have not_zeta_of_fixer : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (G : AddSubgroup (A.torsion p)) (σ : OMA.S_mo_316881.GalQ),
        (∀ x ∈ G, A.galoisRep p σ x = x) →
        OMA.S_mo_316881.IsCyclotomicMult p σ (-1) →
        ¬ OMA.S_mo_316881.ZetaInField A p G := by
    intro p _ hp2 G σ hfix hcyc hz
    obtain ⟨ζ, hζ⟩ := ProofMO316881.exists_primitiveRoot_algClosure p
    have heq := hz ζ hζ σ hfix
    rw [hcyc ζ hζ] at heq
    exact ProofMO316881.primitiveRoot_inv_ne_self hp2 hζ heq
  by_cases hg : 2 ≤ A.dim
  · -- Case `g ≥ 2`: pick any odd prime `p > polDeg` (so `p ∤ polDeg`).
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 3 (A.polDeg + 1))
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp2 : p ≠ 2 := by omega
    have hp_ndvd : ¬ p ∣ A.polDeg := fun hd => by
      have hle := Nat.le_of_dvd A.polDeg_pos hd; omega
    let T := A.galoisRep p c
    let Vplus := LinearMap.ker (T.toLinearMap - LinearMap.id)
    have hVplus_dim : Module.finrank (ZMod p) Vplus = A.dim :=
      ProofMO316881.finrank_eigenspace_pos_eq hp2 (A.finrank_torsion p)
        (A.weilPairing p hp_ndvd) (A.weilPairing_nondeg p hp_ndvd) T (hc_apply2 p)
        (by
          intro x y
          have h := A.weilPairing_equivariant p hp_ndvd c (-1) (hc_cyc p) x y
          simpa using h)
    let b := Module.finBasisOfFinrankEq (ZMod p) Vplus hVplus_dim
    let i0 : Fin A.dim := ⟨0, by omega⟩
    let i1 : Fin A.dim := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by
      intro h
      have hv : (0 : ℕ) = 1 := congrArg Fin.val h
      exact absurd hv (by decide)
    let v0 : A.torsion p := (b i0).1
    let v1 : A.torsion p := (b i1).1
    have hv0_ne : v0 ≠ 0 := fun h => b.ne_zero i0 (Subtype.ext h)
    have hv1_ne : v1 ≠ 0 := fun h => b.ne_zero i1 (Subtype.ext h)
    let G0 : AddSubgroup (A.torsion p) := (Submodule.span (ZMod p) {v0}).toAddSubgroup
    let G1 : AddSubgroup (A.torsion p) := (Submodule.span (ZMod p) {v1}).toAddSubgroup
    have hcard0 : Nat.card G0 = p := ProofMO316881.natCard_span_singleton hv0_ne
    have hcard1 : Nat.card G1 = p := ProofMO316881.natCard_span_singleton hv1_ne
    have hfix0 : ∀ x ∈ G0, A.galoisRep p c x = x := by
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul]
      have h0 : T v0 = v0 := by
        have hm := (b i0).2
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hm
        exact hm
      rw [h0]
    have hfix1 : ∀ x ∈ G1, A.galoisRep p c x = x := by
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul]
      have h1 : T v1 = v1 := by
        have hm := (b i1).2
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hm
        exact hm
      rw [h1]
    have hG01 : G0 = G1 :=
      hA p hp2 G0 G1 hcard0 hcard1
        (not_zeta_of_fixer p hp2 G0 c hfix0 (hc_cyc p))
        (not_zeta_of_fixer p hp2 G1 c hfix1 (hc_cyc p))
    have hv0_in_G1 : v0 ∈ G1 := hG01 ▸ Submodule.subset_span (Set.mem_singleton v0)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv0_in_G1
    have hsub : a • b i1 = b i0 := Subtype.ext ha
    have h0_eq : (b.repr (a • b i1)) i0 = (b.repr (b i0)) i0 :=
      congrArg (fun f => f i0) (congrArg b.repr hsub)
    simp only [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hi01, smul_zero] at h0_eq
    exact zero_ne_one h0_eq
  · -- Case `g = 1` (elliptic curve over `ℚ`)
    have hg1 : A.dim = 1 := by have := A.dim_pos; omega
    obtain ⟨ℓ, hℓ, frob, P, hPmon, hPdeg, hfrob_cyc, hfrob_char, hPweil⟩ := A.good_frob
    rw [hg1, mul_one] at hPdeg
    -- Step 1: Prove `P.coeff 0 = (ℓ : ℤ)` by comparing determinants mod a huge prime `q`.
    have hc0 : P.coeff 0 = (ℓ : ℤ) := by
      let bound := (P.coeff 0 - (ℓ : ℤ)).natAbs + ℓ + A.polDeg + 3
      obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes bound
      have : Fact q.Prime := ⟨hq_prime⟩
      have hq_ne_l : q ≠ ℓ := by omega
      have hq_ndvd : ¬ q ∣ A.polDeg := fun hd => by
        have := Nat.le_of_dvd A.polDeg_pos hd; omega
      have hdim_q : Module.finrank (ZMod q) (A.torsion q) = 2 := by
        rw [A.finrank_torsion q, hg1]
      have hdet_l : (A.galoisRep q frob).toLinearMap.det = (ℓ : ZMod q) :=
        ProofMO316881.det_eq_of_alternating_two hdim_q (A.weilPairing q hq_ndvd)
          (A.weilPairing_alt q hq_ndvd) (A.weilPairing_nondeg q hq_ndvd)
          (A.galoisRep q frob).toLinearMap (ℓ : ZMod q)
          (A.weilPairing_equivariant q hq_ndvd frob (ℓ : ZMod q) (hfrob_cyc q hq_ne_l))
      have hdet_char : (A.galoisRep q frob).toLinearMap.det =
          ((A.galoisRep q frob).toLinearMap.charpoly).coeff 0 := by
        rw [LinearMap.det_eq_sign_charpoly_coeff, hdim_q]; simp
      rw [hfrob_char q hq_ne_l, Polynomial.coeff_map, eq_intCast] at hdet_char
      have hmod : ((P.coeff 0 - (ℓ : ℤ) : ℤ) : ZMod q) = 0 := by
        push_cast; rw [← hdet_char, hdet_l, sub_self]
      have hdvd : (q : ℤ) ∣ P.coeff 0 - (ℓ : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hmod
      have hnat_dvd : q ∣ (P.coeff 0 - (ℓ : ℤ)).natAbs := Int.natCast_dvd.mp hdvd
      have hzero : (P.coeff 0 - (ℓ : ℤ)).natAbs = 0 := by
        by_contra hne0
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hnat_dvd
        omega
      omega
    -- Step 2: Discriminant `D = b² - 4ℓ < 0`, pick odd prime `p ∤ 2 * ℓ * polDeg` with
    -- `¬ IsSquare (D : ZMod p)`.
    have hD_neg : P.coeff 1 ^ 2 - 4 * (ℓ : ℤ) < 0 :=
      ProofMO316881.disc_neg_of_weil_quadratic hℓ hPmon hPdeg hc0 hPweil
    have hM_pos : 0 < 2 * ℓ * A.polDeg :=
      Nat.mul_pos (Nat.mul_pos (by decide) hℓ.pos) A.polDeg_pos
    obtain ⟨p, hp_prime, hp2, hp_ndvdM, hD_nsq⟩ :=
      ProofMO316881.exists_odd_prime_nonsquare_of_neg hD_neg hM_pos
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_ne_l : p ≠ ℓ := fun heq =>
      hp_ndvdM (heq ▸ dvd_mul_of_dvd_left (dvd_mul_left ℓ 2) A.polDeg)
    have hp_ndvd_pol : ¬ p ∣ A.polDeg := fun hd =>
      hp_ndvdM (dvd_mul_of_dvd_right hd (2 * ℓ))
    -- Step 3: `M = ρ_p(frob)` has no eigenvalue in `ZMod p`.
    let M : A.torsion p →ₗ[ZMod p] A.torsion p := (A.galoisRep p frob).toLinearMap
    have hno_eig : ∀ (v : A.torsion p) (r : ZMod p), v ≠ 0 → M v ≠ r • v := by
      intro v r hv hMv
      have hch := LinearMap.aeval_self_charpoly M
      rw [hfrob_char p hp_ne_l, ProofMO316881.eq_quadratic_of_monic_deg_two hPmon hPdeg,
        hc0] at hch
      have happ := LinearMap.congr_fun hch v
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_X,
        eq_intCast, map_add, map_pow, map_mul, Polynomial.aeval_X,
        LinearMap.add_apply, LinearMap.zero_apply] at happ
      have hM2v : (M ^ 2) v = (r ^ 2) • v := by
        change M (M v) = (r ^ 2) • v
        rw [hMv, map_smul, hMv, smul_smul, sq]
      have hcomb : (r ^ 2 + (P.coeff 1 : ZMod p) * r + (ℓ : ZMod p)) • v = 0 := by
        have h1 : (M ^ 2) v + (P.coeff 1 : ZMod p) • (M v) + (ℓ : ZMod p) • v = 0 := by
          rw [Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]
          simpa [Module.algebraMap_end_apply] using happ
        rw [hM2v, hMv, smul_smul] at h1
        rw [add_smul, add_smul]
        exact h1
      have hroot : r ^ 2 + (P.coeff 1 : ZMod p) * r + (ℓ : ZMod p) = 0 :=
        (smul_eq_zero.mp hcomb).resolve_right hv
      apply hD_nsq
      refine ⟨2 * r + (P.coeff 1 : ZMod p), ?_⟩
      push_cast
      linear_combination -4 * hroot
    -- Step 4: `G₀ = ker(ρ_p(c) - id)` and `G₁ = ρ_p(frob)(G₀)` are distinct order-`p` subgroups.
    let T := A.galoisRep p c
    let Vplus := LinearMap.ker (T.toLinearMap - LinearMap.id)
    have hVplus_dim : Module.finrank (ZMod p) Vplus = 1 := by
      have h := ProofMO316881.finrank_eigenspace_pos_eq hp2 (A.finrank_torsion p)
        (A.weilPairing p hp_ndvd_pol) (A.weilPairing_nondeg p hp_ndvd_pol) T (hc_apply2 p)
        (by
          intro x y
          have heq := A.weilPairing_equivariant p hp_ndvd_pol c (-1) (hc_cyc p) x y
          simpa using heq)
      rw [hg1] at h
      exact h
    let b0 := Module.finBasisOfFinrankEq (ZMod p) Vplus hVplus_dim
    let v0 : A.torsion p := (b0 0).1
    have hv0_ne : v0 ≠ 0 := fun h => b0.ne_zero 0 (Subtype.ext h)
    let v1 : A.torsion p := M v0
    have hv1_ne : v1 ≠ 0 := fun h =>
      hv0_ne ((A.galoisRep p frob).injective (by simpa [v1, M] using h))
    let G0 : AddSubgroup (A.torsion p) := (Submodule.span (ZMod p) {v0}).toAddSubgroup
    let G1 : AddSubgroup (A.torsion p) := (Submodule.span (ZMod p) {v1}).toAddSubgroup
    have hcard0 : Nat.card G0 = p := ProofMO316881.natCard_span_singleton hv0_ne
    have hcard1 : Nat.card G1 = p := ProofMO316881.natCard_span_singleton hv1_ne
    have hTv0 : T v0 = v0 := by
      have hm := (b0 0).2
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hm
      exact hm
    have hfix0 : ∀ x ∈ G0, A.galoisRep p c x = x := by
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul]; exact congrArg (a • ·) hTv0
    let c' : OMA.S_mo_316881.GalQ := frob * c * frob⁻¹
    have hfix1 : ∀ x ∈ G1, A.galoisRep p c' x = x := by
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul]
      congr 1
      dsimp only [c', v1, M]
      rw [map_mul, map_mul, map_inv]
      change A.galoisRep p frob (T ((A.galoisRep p frob)⁻¹ (A.galoisRep p frob v0))) =
        A.galoisRep p frob v0
      have hinv : (A.galoisRep p frob)⁻¹ (A.galoisRep p frob v0) = v0 := by
        change ((A.galoisRep p frob)⁻¹ * A.galoisRep p frob) v0 = v0
        rw [inv_mul_cancel]; rfl
      rw [hinv, hTv0]
    have hc'_cyc : OMA.S_mo_316881.IsCyclotomicMult p c' (-1) := by
      intro ζ hζ
      have hζ' : IsPrimitiveRoot (frob⁻¹ ζ) p := hζ.map_of_injective frob⁻¹.injective
      change frob (c (frob⁻¹ ζ)) = ζ ^ (-1 : ZMod p).val
      rw [hc_cyc p (frob⁻¹ ζ) hζ', map_pow]
      have hcancel : frob (frob⁻¹ ζ) = ζ := by
        change (frob * frob⁻¹) ζ = ζ
        rw [mul_inv_cancel]; rfl
      rw [hcancel]
    have hG01 : G0 = G1 :=
      hA p hp2 G0 G1 hcard0 hcard1
        (not_zeta_of_fixer p hp2 G0 c hfix0 (hc_cyc p))
        (not_zeta_of_fixer p hp2 G1 c' hfix1 hc'_cyc)
    have hv1_in_G0 : v1 ∈ G0 := hG01.symm ▸ Submodule.subset_span (Set.mem_singleton v1)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv1_in_G0
    exact hno_eig v0 r hv0_ne hr.symm
