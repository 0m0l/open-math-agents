import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
Proof of `arxiv-2009.08622.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3`.
When the elliptic curve `y² = x³ + A x + B` over `K = RatFunc ℚ` has nonzero discriminant `Δ ≠ 0`
and `g = X³ + A X + B` has at least two roots in `K`, `g` splits into three distinct linear
factors over `K`. Hence `AdjoinRoot g ≃ₐ[K] K × K × K`, its integral closure over `ℚ[X]` is
isomorphic to `ℚ[X] × ℚ[X] × ℚ[X]`, and every ideal is principal. Thus `S = {⊤}` suffices with
`b = ⊤`, `f = 1`, `h = u`, and `m = 0`.
-/

-- Credit: @GusEllerm

open Polynomial
open OMA.S_arxiv_2009_08622

namespace Arxiv200908622H3

noncomputable section

private lemma cubic_no_repeated_root {K : Type*} [Field K] [CharZero K]
    {A B : K} (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    ∀ r : K, (X ^ 3 + C A * X + C B).eval r = 0 →
      (Polynomial.derivative (X ^ 3 + C A * X + C B)).eval r ≠ 0 := by
  intro r hr hder
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C] at hr
  have hd : Polynomial.derivative (X ^ 3 + C A * X + C B) = 3 * X ^ 2 + C A := by
    simp [Polynomial.derivative_add, map_ofNat]
    ring
  rw [hd] at hder
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat] at hder
  have hA : A = -(3 * r ^ 2) := by linear_combination hder
  have hB : B = 2 * r ^ 3 := by linear_combination hr - r * hder
  apply hdisc
  rw [hA, hB]
  ring

private lemma cubic_splits_distinct {K : Type*} [Field K] [CharZero K]
    {A B : K} (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hroots : 2 ≤ Multiset.card (X ^ 3 + C A * X + C B : K[X]).roots) :
    ∃ r₁ r₂ r₃ : K, r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧
      (X ^ 3 + C A * X + C B : K[X]) = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
  set g : K[X] := X ^ 3 + C A * X + C B
  have hg_monic : g.Monic := by
    have h1 : (X ^ 3 : K[X]).Monic := monic_X_pow 3
    have hdeg : (C A * X + C B : K[X]).degree < (X ^ 3 : K[X]).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (degree_mul_le _ _) ?_
        calc (C A).degree + X.degree ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
          _ < 3 := by norm_num
      · exact lt_of_le_of_lt degree_C_le (by norm_num)
    simpa [g, add_assoc] using h1.add_of_left hdeg
  have hg_ne : g ≠ 0 := hg_monic.ne_zero
  have hg_deg : g.natDegree = 3 := by
    have h1 : (X ^ 3 : K[X]).natDegree = 3 := natDegree_X_pow 3
    have hdeg : (C A * X + C B : K[X]).degree < (X ^ 3 : K[X]).degree := by
      rw [degree_X_pow]
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (degree_mul_le _ _) ?_
        calc (C A).degree + X.degree ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
          _ < 3 := by norm_num
      · exact lt_of_le_of_lt degree_C_le (by norm_num)
    rw [show g = X ^ 3 + (C A * X + C B) by simp [g, add_assoc],
      natDegree_add_eq_left_of_degree_lt hdeg, h1]
  have hnodup : ∀ r : K, g.eval r = 0 → (Polynomial.derivative g).eval r ≠ 0 :=
    cubic_no_repeated_root hdisc
  obtain ⟨r₁, hr₁⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card g.roots)
  have hev₁ : g.eval r₁ = 0 := (mem_roots hg_ne).mp hr₁
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hev₁
  have hq_ne : q ≠ 0 := fun h0 => hg_ne (by rw [hq, h0, mul_zero])
  have hq_monic : q.Monic :=
    (monic_X_sub_C r₁).of_mul_monic_left (by rwa [← hq])
  have hq_deg : q.natDegree = 2 := by
    have := hg_deg
    rw [hq, natDegree_mul (monic_X_sub_C r₁).ne_zero hq_ne, natDegree_X_sub_C] at this
    omega
  have hr₁_not_q : q.eval r₁ ≠ 0 := by
    intro hq0
    apply hnodup r₁ hev₁
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
    simp [hq0]
  have hroots_g : g.roots = r₁ ::ₘ q.roots := by
    rw [hq, roots_mul (mul_ne_zero (monic_X_sub_C r₁).ne_zero hq_ne), roots_X_sub_C]
    rfl
  have hcard_q : 1 ≤ Multiset.card q.roots := by
    rw [hroots_g, Multiset.card_cons] at hroots
    omega
  obtain ⟨r₂, hr₂⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Multiset.card q.roots)
  have hev₂ : q.eval r₂ = 0 := (mem_roots hq_ne).mp hr₂
  obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr hev₂
  have hp_ne : p ≠ 0 := fun h0 => hq_ne (by rw [hp, h0, mul_zero])
  have hp_monic : p.Monic :=
    (monic_X_sub_C r₂).of_mul_monic_left (by rwa [← hp])
  have hp_deg : p.natDegree = 1 := by
    have := hq_deg
    rw [hp, natDegree_mul (monic_X_sub_C r₂).ne_zero hp_ne, natDegree_X_sub_C] at this
    omega
  set r₃ : K := -p.coeff 0
  have hp_eq : p = X - C r₃ := by
    have h1 := eq_X_add_C_of_natDegree_le_one (le_of_eq hp_deg)
    have hc1 : p.coeff 1 = 1 := by
      rw [← hp_deg]
      exact hp_monic
    rw [hc1] at h1
    simpa [r₃, sub_eq_add_neg, map_neg] using h1
  have hg_fac : g = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
    rw [hq, hp, hp_eq, mul_assoc]
  have hpair : ∀ a b c : K, g = (X - C a) * (X - C b) * (X - C c) → a ≠ b := by
    intro a b c hfac hab
    subst hab
    have heva : g.eval a = 0 := by simp [hfac]
    apply hnodup a heva
    rw [hfac, Polynomial.derivative_mul, Polynomial.derivative_mul]
    simp
  refine ⟨r₁, r₂, r₃,
    hpair r₁ r₂ r₃ hg_fac,
    hpair r₁ r₃ r₂ (by rw [hg_fac]; ring),
    hpair r₂ r₃ r₁ (by rw [hg_fac]; ring),
    hg_fac⟩

private lemma adjoinRoot_equiv_prod3 {K : Type*} [Field K] {g : K[X]}
    {r₁ r₂ r₃ : K} (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hg : g = (X - C r₁) * (X - C r₂) * (X - C r₃)) :
    Nonempty (AdjoinRoot g ≃ₐ[K] K × K × K) := by
  let φ : AdjoinRoot g →ₐ[K] K × K × K :=
    AdjoinRoot.liftAlgHom g (Algebra.ofId K (K × K × K)) (r₁, r₂, r₃) (by
      rw [hg, eval₂_mul, eval₂_mul, eval₂_sub, eval₂_sub, eval₂_sub, eval₂_X, eval₂_C, eval₂_C, eval₂_C]
      ext <;> simp)
  have hφ_of : ∀ c : K, φ (AdjoinRoot.of g c) = (c, c, c) := fun c => by
    have := φ.commutes c
    rw [show AdjoinRoot.of g c = algebraMap K (AdjoinRoot g) c from rfl, this]
    ext <;> simp [Algebra.algebraMap_eq_smul_one]
  have hφ_root : φ (AdjoinRoot.root g) = (r₁, r₂, r₃) := by
    simp [φ, AdjoinRoot.liftAlgHom]
  have hφ_mk : ∀ p : K[X], φ (AdjoinRoot.mk g p) = (p.eval r₁, p.eval r₂, p.eval r₃) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, hp, hq, eval_add, Prod.mk_add_mk]
    | monomial n a =>
      have hmk : AdjoinRoot.mk g (monomial n a) =
          AdjoinRoot.of g a * (AdjoinRoot.root g) ^ n := by
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
        rfl
      rw [hmk, map_mul, map_pow, hφ_of, hφ_root]
      ext <;> simp [eval_monomial]
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [hφ_mk] at hx
    have h1 : p.eval r₁ = 0 := congrArg Prod.fst hx
    have h2 : p.eval r₂ = 0 := congrArg (fun t => t.2.1) hx
    have h3 : p.eval r₃ = 0 := congrArg (fun t => t.2.2) hx
    obtain ⟨q₁, hq₁⟩ := dvd_iff_isRoot.mpr h1
    have h2' : q₁.eval r₂ = 0 := by
      have : (r₂ - r₁) * q₁.eval r₂ = 0 := by
        simpa [hq₁, eval_mul, eval_sub, eval_X, eval_C] using h2
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h12.symm)
    obtain ⟨q₂, hq₂⟩ := dvd_iff_isRoot.mpr h2'
    have h3' : q₂.eval r₃ = 0 := by
      have : (r₃ - r₁) * ((r₃ - r₂) * q₂.eval r₃) = 0 := by
        simpa [hq₁, hq₂, eval_mul, eval_sub, eval_X, eval_C] using h3
      have h3'' := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h13.symm)
      exact (mul_eq_zero.mp h3'').resolve_left (sub_ne_zero.mpr h23.symm)
    obtain ⟨q₃, hq₃⟩ := dvd_iff_isRoot.mpr h3'
    have hdvd : g ∣ p := ⟨q₃, by rw [hq₁, hq₂, hq₃, hg]; ring⟩
    exact (AdjoinRoot.mk_eq_zero).mpr hdvd
  have hsurj : Function.Surjective φ := by
    intro ⟨a, b, c⟩
    set θ := AdjoinRoot.root g
    set e₁ := AdjoinRoot.of g ((r₁ - r₂)⁻¹ * (r₁ - r₃)⁻¹) * (θ - AdjoinRoot.of g r₂) * (θ - AdjoinRoot.of g r₃)
    set e₂ := AdjoinRoot.of g ((r₂ - r₁)⁻¹ * (r₂ - r₃)⁻¹) * (θ - AdjoinRoot.of g r₁) * (θ - AdjoinRoot.of g r₃)
    set e₃ := AdjoinRoot.of g ((r₃ - r₁)⁻¹ * (r₃ - r₂)⁻¹) * (θ - AdjoinRoot.of g r₁) * (θ - AdjoinRoot.of g r₂)
    have he₁ : φ e₁ = (1, 0, 0) := by
      simp only [e₁, map_mul, map_sub, hφ_of, hφ_root, θ]
      ext
      · simp [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr h12), inv_mul_cancel₀ (sub_ne_zero.mpr h13),
          mul_left_comm]
      · simp
      · simp
    have he₂ : φ e₂ = (0, 1, 0) := by
      simp only [e₂, map_mul, map_sub, hφ_of, hφ_root, θ]
      ext
      · simp
      · simp [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr h12.symm), inv_mul_cancel₀ (sub_ne_zero.mpr h23),
          mul_left_comm]
      · simp
    have he₃ : φ e₃ = (0, 0, 1) := by
      simp only [e₃, map_mul, map_sub, hφ_of, hφ_root, θ]
      ext
      · simp
      · simp
      · simp [mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr h13.symm), inv_mul_cancel₀ (sub_ne_zero.mpr h23.symm),
          mul_left_comm]
    refine ⟨AdjoinRoot.of g a * e₁ + AdjoinRoot.of g b * e₂ + AdjoinRoot.of g c * e₃, ?_⟩
    simp only [map_add, map_mul, hφ_of, he₁, he₂, he₃]
    ext <;> simp
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

private lemma isPrincipalIdealRing_prod {A B : Type*} [CommRing A] [CommRing B]
    [IsPrincipalIdealRing A] [IsPrincipalIdealRing B] :
    IsPrincipalIdealRing (A × B) := by
  constructor
  intro I
  let I₁ : Ideal A := I.map (RingHom.fst A B)
  let I₂ : Ideal B := I.map (RingHom.snd A B)
  obtain ⟨a, ha⟩ := Submodule.IsPrincipal.principal I₁
  obtain ⟨b, hb⟩ := Submodule.IsPrincipal.principal I₂
  have ha_mem : a ∈ I₁ := by rw [ha]; exact Ideal.subset_span (Set.mem_singleton a)
  have hb_mem : b ∈ I₂ := by rw [hb]; exact Ideal.subset_span (Set.mem_singleton b)
  have ha0 : (a, (0 : B)) ∈ I := by
    rw [Ideal.mem_map_iff_of_surjective (RingHom.fst A B) Prod.fst_surjective] at ha_mem
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := ha_mem
    have hmul : ((1 : A), (0 : B)) * (x, y) ∈ I := I.mul_mem_left _ hxy
    simpa using hmul
  have h0b : ((0 : A), b) ∈ I := by
    rw [Ideal.mem_map_iff_of_surjective (RingHom.snd A B) Prod.snd_surjective] at hb_mem
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hb_mem
    have hmul : ((0 : A), (1 : B)) * (x, y) ∈ I := I.mul_mem_left _ hxy
    simpa using hmul
  have hab : (a, b) ∈ I := by
    simpa using I.add_mem ha0 h0b
  refine ⟨(a, b), ?_⟩
  apply le_antisymm
  · intro ⟨x, y⟩ hxy
    have hx : x ∈ Ideal.span ({a} : Set A) := by
      change x ∈ Submodule.span A ({a} : Set A)
      rw [← ha]
      exact Ideal.mem_map_of_mem (RingHom.fst A B) hxy
    have hy : y ∈ Ideal.span ({b} : Set B) := by
      change y ∈ Submodule.span B ({b} : Set B)
      rw [← hb]
      exact Ideal.mem_map_of_mem (RingHom.snd A B) hxy
    rw [Ideal.mem_span_singleton] at hx hy ⊢
    obtain ⟨r, rfl⟩ := hx
    obtain ⟨s, rfl⟩ := hy
    exact ⟨(r, s), by ext <;> simp⟩
  · rw [Ideal.span_singleton_le_iff_mem]
    exact hab

private lemma isPrincipalIdealRing_integralClosure_of_equiv
    {g : (RatFunc ℚ)[X]} (e : AdjoinRoot g ≃ₐ[RatFunc ℚ] RatFunc ℚ × RatFunc ℚ × RatFunc ℚ) :
    IsPrincipalIdealRing (integralClosure ℚ[X] (AdjoinRoot g)) := by
  let eR : AdjoinRoot g ≃ₐ[ℚ[X]] RatFunc ℚ × RatFunc ℚ × RatFunc ℚ :=
    e.restrictScalars ℚ[X]
  let ι : ℚ[X] →+* RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ)
  have hι_inj : Function.Injective ι := IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have hint_iff : ∀ x : AdjoinRoot g, IsIntegral ℚ[X] x ↔
      ∃ p₁ p₂ p₃ : ℚ[X], eR x = (ι p₁, ι p₂, ι p₃) := by
    intro x
    constructor
    · intro hx
      have he : IsIntegral ℚ[X] (eR x) := hx.map eR.toAlgHom
      have h1 : IsIntegral ℚ[X] (eR x).1 := he.map (AlgHom.fst ℚ[X] _ _)
      have h2 : IsIntegral ℚ[X] (eR x).2.1 :=
        (he.map (AlgHom.snd ℚ[X] _ _)).map (AlgHom.fst ℚ[X] _ _)
      have h3 : IsIntegral ℚ[X] (eR x).2.2 :=
        (he.map (AlgHom.snd ℚ[X] _ _)).map (AlgHom.snd ℚ[X] _ _)
      obtain ⟨p₁, hp₁⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
      obtain ⟨p₂, hp₂⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2
      obtain ⟨p₃, hp₃⟩ := IsIntegrallyClosed.isIntegral_iff.mp h3
      exact ⟨p₁, p₂, p₃, by ext <;> simp [ι, hp₁, hp₂, hp₃]⟩
    · rintro ⟨p₁, p₂, p₃, hp⟩
      have he : IsIntegral ℚ[X] (eR x) := by
        rw [hp]
        refine ⟨(X - C p₁) * (X - C p₂) * (X - C p₃),
          ((monic_X_sub_C p₁).mul (monic_X_sub_C p₂)).mul (monic_X_sub_C p₃), ?_⟩
        ext <;> simp [ι]
      simpa using he.map eR.symm.toAlgHom
  let f : ℚ[X] × ℚ[X] × ℚ[X] →+* integralClosure ℚ[X] (AdjoinRoot g) :=
    { toFun := fun p => ⟨eR.symm (ι p.1, ι p.2.1, ι p.2.2),
        (hint_iff _).mpr ⟨p.1, p.2.1, p.2.2, by simp⟩⟩
      map_one' := by
        apply Subtype.ext
        simp [ι]
      map_mul' := fun p q => by
        apply Subtype.ext
        simpa [ι, map_mul] using eR.symm.map_mul (ι p.1, ι p.2.1, ι p.2.2) (ι q.1, ι q.2.1, ι q.2.2)
      map_zero' := by
        apply Subtype.ext
        simp [ι]
      map_add' := fun p q => by
        apply Subtype.ext
        simpa [ι, map_add] using eR.symm.map_add (ι p.1, ι p.2.1, ι p.2.2) (ι q.1, ι q.2.1, ι q.2.2) }
  have hf_bij : Function.Bijective f := by
    constructor
    · intro p q h
      have h1 : (f p : AdjoinRoot g) = (f q : AdjoinRoot g) := congrArg Subtype.val h
      have h2 := congrArg eR h1
      simp only [f, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, AlgEquiv.apply_symm_apply] at h2
      exact Prod.ext (hι_inj (congrArg Prod.fst h2))
        (Prod.ext (hι_inj (congrArg (fun t => t.2.1) h2))
          (hι_inj (congrArg (fun t => t.2.2) h2)))
    · intro ⟨x, hx⟩
      obtain ⟨p₁, p₂, p₃, hp⟩ := (hint_iff x).mp hx
      refine ⟨(p₁, p₂, p₃), ?_⟩
      apply Subtype.ext
      change eR.symm (ι p₁, ι p₂, ι p₃) = x
      rw [← hp, AlgEquiv.symm_apply_apply]
  let eO : ℚ[X] × ℚ[X] × ℚ[X] ≃+* integralClosure ℚ[X] (AdjoinRoot g) :=
    RingEquiv.ofBijective f hf_bij
  have : IsPrincipalIdealRing (ℚ[X] × ℚ[X] × ℚ[X]) :=
    letI := isPrincipalIdealRing_prod (A := ℚ[X]) (B := ℚ[X])
    isPrincipalIdealRing_prod (A := ℚ[X]) (B := ℚ[X] × ℚ[X])
  exact IsPrincipalIdealRing.of_surjective eO.toRingHom eO.surjective

end

end Arxiv200908622H3

theorem OMA.solution :
    OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro P hΔ g hroots d hd
  have hdisc : 4 * (genericCurve P).a₄ ^ 3 + 27 * (genericCurve P).a₆ ^ 2 ≠ 0 := by
    intro h0
    apply hΔ
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, genericCurve] at h0 ⊢
    linear_combination -16 * h0
  obtain ⟨r₁, r₂, r₃, h12, h13, h23, hg⟩ :=
    Arxiv200908622H3.cubic_splits_distinct hdisc hroots
  obtain ⟨e⟩ := Arxiv200908622H3.adjoinRoot_equiv_prod3 h12 h13 h23 hg
  have : IsPrincipalIdealRing (integralClosure ℚ[X] (AdjoinRoot g)) :=
    Arxiv200908622H3.isPrincipalIdealRing_integralClosure_of_equiv e
  refine ⟨{⊤}, ?_⟩
  intro z a hz ⟨m, hle, _⟩
  obtain ⟨u, hu⟩ := Submodule.IsPrincipal.principal a
  have hu_unit : IsUnit (u : AdjoinRoot g) := by
    set dO : integralClosure ℚ[X] (AdjoinRoot g) :=
      algebraMap ℚ[X] (integralClosure ℚ[X] (AdjoinRoot g)) d
    have hd_unit : IsUnit (dO : AdjoinRoot g) := by
      have hval : (dO : AdjoinRoot g) = algebraMap (RatFunc ℚ) (AdjoinRoot g) (algebraMap ℚ[X] (RatFunc ℚ) d) := by
        change algebraMap ℚ[X] (AdjoinRoot g) d = _
        rw [IsScalarTower.algebraMap_apply ℚ[X] (RatFunc ℚ) (AdjoinRoot g)]
      rw [hval]
      have hdK : algebraMap ℚ[X] (RatFunc ℚ) d ≠ 0 := by
        intro h0
        exact hd (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa using h0))
      exact (isUnit_iff_ne_zero.mpr hdK).map (algebraMap (RatFunc ℚ) (AdjoinRoot g))
    have hdmz_mem : dO ^ m * z ∈ a ^ 2 := by
      apply hle
      exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_singleton _))
        (Ideal.subset_span (Set.mem_singleton _))
    rw [hu, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hdmz_mem
    obtain ⟨w, hw⟩ := hdmz_mem
    have hdvd : (u : AdjoinRoot g) ∣ ((dO ^ m * z : integralClosure ℚ[X] (AdjoinRoot g)) : AdjoinRoot g) := by
      refine ⟨(u * w : integralClosure ℚ[X] (AdjoinRoot g)), ?_⟩
      have hw' := congrArg (fun t : integralClosure ℚ[X] (AdjoinRoot g) => (t : AdjoinRoot g)) hw
      simpa [pow_two, mul_assoc] using hw'
    have hprod_unit : IsUnit ((dO ^ m * z : integralClosure ℚ[X] (AdjoinRoot g)) : AdjoinRoot g) := by
      simpa using (hd_unit.pow m).mul hz
    exact isUnit_of_dvd_unit hdvd hprod_unit
  refine ⟨⊤, Finset.mem_singleton_self ⊤, 1, u, by simp, hu_unit, 0, ?_, ?_⟩
  · simp [hu]
  · simp [hu]
