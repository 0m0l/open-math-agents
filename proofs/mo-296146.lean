import OMAStatements.S_mo_296146

open OMA.S_mo_296146
open Ideal Polynomial

namespace OMA.P_mo_296146

section Completion

variable {R : Type} [CommRing R]

private lemma completion_mul_cancel [IsDomain R] {a : R} (ha : a ≠ 0)
    (x : AdicCompletion (span {a}) R)
    (hx : algebraMap R (AdicCompletion (span {a}) R) a * x = 0) : x = 0 := by
  let I : Ideal R := span {a}
  apply AdicCompletion.ext
  intro n
  let J : Ideal R := I ^ (n + 1) • ⊤
  obtain ⟨r, hr⟩ := (Ideal.Quotient.mk_surjective (I := J)) (x.val (n + 1))
  have he : (Ideal.Quotient.mk J) (a * r) = 0 := by
    have h := congrArg (fun y : AdicCompletion I R => y.val (n + 1)) hx
    change (Ideal.Quotient.mk J a) * x.val (n + 1) = 0 at h
    rw [map_mul, hr, h]
  have hd : a ^ (n + 1) ∣ a * r := by
    simpa [J, I, smul_eq_mul, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      using (Ideal.Quotient.eq_zero_iff_mem.mp he)
  rw [pow_succ', mul_dvd_mul_iff_left ha] at hd
  have hzero : Ideal.Quotient.mk (I ^ n • ⊤) r = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa [I, smul_eq_mul, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hd
  have hc := x.property (Nat.le_succ n)
  rw [← hr] at hc
  exact hc.symm.trans hzero

end Completion

section Roots

variable {R : Type} [CommRing R] {p : ℕ} [hp : Fact p.Prime]

omit hp in
private lemma root_power (s : ℕ → R) (hs : ∀ n, s (n + 1) ^ p = s n) (n : ℕ) :
    s n ^ p ^ n = s 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_mul, hs, ih]

variable [Fact (¬ IsUnit (p : R))]

private def rootsModp (s : ℕ → R) (hs : ∀ n, s (n + 1) ^ p = s n) :
    PreTilt R p :=
  ⟨fun n => Ideal.Quotient.mk _ (s n), fun n => by rw [← map_pow, hs]⟩

private lemma rootsModp_coeff (s : ℕ → R) (hs : ∀ n, s (n + 1) ^ p = s n) (n : ℕ) :
    PreTilt.coeff n (rootsModp s hs) = Ideal.Quotient.mk _ (s n) := rfl

omit hp [Fact (¬ IsUnit (p : R))] in
private lemma mk_modp_zero_iff (r : R) :
    Ideal.Quotient.mk (pIdeal R p) r = 0 ↔ (p : R) ∣ r :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

private lemma root_annihilator [IsDomain R] (hp0 : (p : R) ≠ 0)
    {s : R} {m : ℕ} (hm : 2 ≤ m) (hs : s ^ m = (p : R))
    (z : ModP R p) (hz : Ideal.Quotient.mk _ s * z = 0) : z ^ p = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hb : (p : R) ∣ s * b := (mk_modp_zero_iff (p := p) _).mp (by rwa [map_mul])
  have hsn : s ≠ 0 := by
    intro h
    exact hp0 (hs.symm.trans (by simp [h, show m ≠ 0 by omega]))
  have hsplit : m = (m - 1) + 1 := by omega
  have hpow : s ^ m = s * s ^ (m - 1) := by
    conv_lhs => rw [hsplit, pow_succ']
  rw [← hs, hpow, mul_dvd_mul_iff_left hsn] at hb
  rw [← map_pow, mk_modp_zero_iff, ← hs]
  have he : m ≤ (m - 1) * p := by
    have ht := Nat.mul_le_mul_left (m - 1) hp.out.two_le
    omega
  exact (pow_dvd_pow s he).trans (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hb p)

private lemma preTilt_div [IsDomain R] [IsIntegrallyClosed R] (hp0 : (p : R) ≠ 0)
    (s : ℕ → R) (h0 : s 0 = p) (hs : ∀ n, s (n + 1) ^ p = s n)
    (x : PreTilt R p) (hx : PreTilt.coeff 0 x = 0) :
    ∃ y : PreTilt R p, x = rootsModp s hs * y := by
  classical
  let q := Ideal.Quotient.mk (pIdeal R p)
  have hlift (n : ℕ) : ∃ b : R, q (s n * b) = PreTilt.coeff n x := by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
    have hz : q (a ^ p ^ n) = 0 := by
      rw [map_pow, ha]
      change Perfection.coeffMonoidHom (ModP R p) p n x ^ p ^ n = 0
      simpa only [zero_add] using (Perfection.coeffMonoidHom_pow_p_pow' x 0 n).trans hx
    have hd : s n ^ p ^ n ∣ a ^ p ^ n := by
      rw [root_power s hs, h0]
      exact (mk_modp_zero_iff (p := p) _).mp hz
    obtain ⟨b, rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff
      (pow_ne_zero n hp.out.ne_zero)).mp hd
    exact ⟨b, ha⟩
  choose b hb using hlift
  let c := fun n => q (b n)
  have hc (n : ℕ) : q (s n) * c n = PreTilt.coeff n x := by
    simpa only [c, map_mul] using hb n
  have hshift (n : ℕ) : c (n + 2) ^ p ^ 2 = c (n + 1) ^ p := by
    have hmul : q (s (n + 1)) * (c (n + 2) ^ p - c (n + 1)) = 0 := by
      rw [mul_sub, hc, ← hs (n + 1), map_pow, ← mul_pow, hc, PreTilt.coeff_pow_p, sub_self]
    have he : 2 ≤ p ^ (n + 1) := by
      rw [pow_succ']
      exact le_trans hp.out.two_le
        (Nat.le_mul_of_pos_right p (pow_pos hp.out.pos _))
    have hz := root_annihilator hp0 he ((root_power s hs (n + 1)).trans h0) _ hmul
    rwa [sub_pow_char, sub_eq_zero, ← pow_mul, ← pow_two] at hz
  let y : PreTilt R p := ⟨fun n => c (n + 1) ^ p, fun n => by
    rw [← pow_mul, ← pow_two]
    exact hshift n⟩
  refine ⟨y, Perfection.ext (fun n => ?_)⟩
  change PreTilt.coeff n x = q (s n) * c (n + 1) ^ p
  rw [← hs n, map_pow, ← mul_pow, hc, PreTilt.coeff_pow_p]

end Roots

section Kernel

variable {A B : Type} [CommRing A] [CommRing B]
variable (f : A →+* B) (a ξ₀ : A)

private lemma principal_kernel [IsAdicComplete (span {a}) A]
    (hreg : ∀ b : B, f a * b = 0 → b = 0) (hξ : f ξ₀ = 0)
    (happrox : ∀ x : A, f x = 0 → ∃ y z : A, x = ξ₀ * y + a * z) :
    RingHom.ker f = span {ξ₀} := by
  classical
  apply le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem (RingHom.ker f)).mpr hξ)
  intro x hx
  change f x = 0 at hx
  let J := RingHom.ker f
  have hstep (x : J) : ∃ y : A, ∃ z : J, (x : A) = ξ₀ * y + a * (z : A) := by
    obtain ⟨y, z, h⟩ := happrox x x.property
    have hz := congrArg f h
    have hzero : f (x : A) = 0 := x.property
    simp only [map_add, map_mul, hξ, hzero, zero_mul, zero_add] at hz
    exact ⟨y, ⟨z, hreg (f z) hz.symm⟩, h⟩
  choose q r h using hstep
  let rem (n : ℕ) : J := Nat.rec ⟨x, hx⟩ (fun _ z => r z) n
  let approx (n : ℕ) : A := ∑ i ∈ Finset.range n, a ^ i * q (rem i)
  have happroxSucc (n : ℕ) : approx (n + 1) = approx n + a ^ n * q (rem n) :=
    Finset.sum_range_succ _ _
  have hsum (n : ℕ) : x = ξ₀ * approx n + a ^ n * (rem n).val := by
    induction n with
    | zero => simp [approx, rem]
    | succ n ih =>
      rw [happroxSucc, pow_succ]
      conv_lhs => rw [ih, h (rem n)]
      change ξ₀ * approx n + a ^ n * (ξ₀ * q (rem n) + a * (rem (n + 1)).val) = _
      ring
  let I : Ideal A := span {a}
  have hCauchy {m n : ℕ} (hmn : m ≤ n) :
      approx m ≡ approx n [SMOD (I ^ m • ⊤ : Submodule A A)] := by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      refine ih.trans ?_
      rw [happroxSucc, SModEq.comm, SModEq.sub_mem]
      simp only [smul_eq_mul, Ideal.mul_top, add_sub_cancel_left]
      rw [show I ^ m = span {a ^ m} by exact Ideal.span_singleton_pow _ _,
        Ideal.mem_span_singleton]
      exact ((pow_dvd_pow a hmn).trans (dvd_mul_right _ _))
  obtain ⟨y, hy⟩ := IsPrecomplete.prec (I := I) (M := A) inferInstance @hCauchy
  apply Ideal.mem_span_singleton.mpr
  refine ⟨y, ?_⟩
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  have ha : a ^ n * (rem n).val ∈ I ^ n := by
    rw [show I ^ n = span {a ^ n} by exact Ideal.span_singleton_pow _ _,
      Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have h1 : x ≡ ξ₀ * approx n [SMOD I ^ n] := by
    rw [SModEq.sub_mem]
    nth_rewrite 1 [hsum n]
    simpa only [add_sub_cancel_left] using ha
  have h2 : approx n ≡ y [SMOD I ^ n] := by
    simpa only [smul_eq_mul, Ideal.mul_top] using hy n
  simpa only [smul_eq_mul, Ideal.mul_top] using h1.trans (SModEq.mul (SModEq.refl _) h2)

end Kernel

section WittClosure

variable (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p]

private lemma vIntoL : Function.Injective (algebraMap (V p k) (L p k)) := by
  rw [IsScalarTower.algebraMap_eq (V p k) (K p k) (L p k)]
  exact (algebraMap (K p k) (L p k)).injective.comp (IsFractionRing.injective _ _)

private lemma vIntoO : Function.Injective (algebraMap (V p k) (O p k)) :=
  fun _ _ h => vIntoL p k (congrArg Subtype.val h)

private lemma p_ne_zero : (p : O p k) ≠ 0 := by
  have h := (WittVector.irreducible (p := p) (k := k)).ne_zero
  exact fun hzero => h ((vIntoO p k) (by simpa using hzero))

private lemma o_closed : IsIntegrallyClosed (O p k) := by
  letI : Algebra.IsAlgebraic (V p k) (L p k) :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic (K p k) (L p k))
  letI : IsFractionRing (O p k) (L p k) :=
    integralClosure.isFractionRing_of_algebraic fun x hx =>
      (injective_iff_map_eq_zero (algebraMap (V p k) (L p k))).mp
        (vIntoL p k) x hx
  exact IsIntegrallyClosed.of_isIntegrallyClosedIn (O p k) (L p k)

private lemma root_exists (x : O p k) : ∃ y : O p k, y ^ p = x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x : L p k) hp.out.pos
  refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
  exact IsIntegral.of_pow hp.out.pos (hy.symm ▸ x.property)

private noncomputable def modEquiv : ModP (C p k) p ≃+* ModP (O p k) p := by
  let f := (AdicCompletion.evalOneₐ (pIdeal (O p k) p)).toRingHom
  have h : RingHom.ker f = pIdeal (C p k) p := by
    rw [AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton _)]
    simp [pIdeal, map_span]
  exact (Ideal.quotEquivOfEq h.symm).trans
    (RingHom.quotientKerEquivOfSurjective (AdicCompletion.evalOneₐ_surjective _))

private lemma modEquiv_apply_mk (x : O p k) :
    modEquiv p k (Ideal.Quotient.mk _ (algebraMap (O p k) (C p k) x)) =
      Ideal.Quotient.mk _ x := rfl

private lemma minpoly_test [IsAlgClosed k] (x : L p k) :
    x ∈ integralClosure (V p k) (L p k) ↔
      ∀ n : ℕ, (minpoly (K p k) x).coeff n ∈ Set.range (algebraMap (V p k) (K p k)) := by
  change IsIntegral (V p k) x ↔
    ∀ n, (minpoly (K p k) x).coeff n ∈ (algebraMap (V p k) (K p k)).range
  rw [← Polynomial.mem_map_range]
  constructor
  · intro hx
    exact ⟨minpoly (V p k) x, (minpoly.isIntegrallyClosed_eq_field_fractions' _ hx).symm⟩
  · rintro ⟨g, hg⟩
    change g.map (algebraMap (V p k) (K p k)) = minpoly (K p k) x at hg
    have hm := minpoly.monic (Algebra.IsAlgebraic.isAlgebraic (R := K p k) x).isIntegral
    refine ⟨g, ?_, ?_⟩
    · rw [← hg] at hm
      exact Polynomial.monic_of_injective (IsFractionRing.injective (V p k) (K p k)) hm
    · change Polynomial.aeval x g = 0
      rw [← Polynomial.aeval_map_algebraMap (K p k), hg, minpoly.aeval]

private lemma theta_surj : Function.Surjective (θ p k) := by
  apply surjective_fontaineTheta
  intro x
  let e := modEquiv p k
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e x)
  obtain ⟨b, hb⟩ := root_exists p k a
  refine ⟨Ideal.Quotient.mk _ (algebraMap (O p k) (C p k) b), e.injective ?_⟩
  change e ((Ideal.Quotient.mk _ (algebraMap (O p k) (C p k) b)) ^ p) = e x
  rw [map_pow, show e (Ideal.Quotient.mk _ (algebraMap (O p k) (C p k) b)) =
    Ideal.Quotient.mk _ b from modEquiv_apply_mk p k b, ← map_pow, hb, ha]

private lemma theta_ξ (s : ℕ → O p k) (h0 : s 0 = p) (hs : ∀ n, s (n + 1) ^ p = s n) :
    θ p k (ξ p k s hs) = 0 := by
  rw [ξ, map_sub, WittVector.fontaineTheta_teichmuller, map_natCast, sub_eq_zero]
  apply Perfection.teichmuller_spec
  intro n
  refine ⟨algebraMap (O p k) (C p k) (s n), rfl, ?_⟩
  rw [← map_pow, root_power s hs, h0, map_natCast]
  exact SModEq.refl _

private lemma tilt_div (s : ℕ → O p k) (h0 : s 0 = p) (hs : ∀ n, s (n + 1) ^ p = s n)
    (x : PreTilt (C p k) p) (hx : PreTilt.coeff 0 x = 0) :
    ∃ y : PreTilt (C p k) p, x = pTilt p k s hs * y := by
  let e := modEquiv p k
  let i : PreTilt (O p k) p →+* PreTilt (C p k) p := Perfection.map p e.symm.toRingHom
  let j : PreTilt (C p k) p →+* PreTilt (O p k) p := Perfection.map p e.toRingHom
  letI := o_closed p k
  have h0j : PreTilt.coeff 0 (j x) = 0 := by
    change e (PreTilt.coeff 0 x) = 0
    rw [hx, map_zero]
  obtain ⟨y, hy⟩ := preTilt_div (p_ne_zero p k) s h0 hs (j x) h0j
  refine ⟨i y, Perfection.ext (fun n => ?_)⟩
  apply e.injective
  have heq := congrArg (PreTilt.coeff n) hy
  rw [map_mul, rootsModp_coeff] at heq
  change e (PreTilt.coeff n x) =
    e (PreTilt.coeff n (pTilt p k s hs) * PreTilt.coeff n (i y))
  rw [map_mul, show e (PreTilt.coeff n (pTilt p k s hs)) = _ from modEquiv_apply_mk p k (s n)]
  change e (PreTilt.coeff n x) = _ * e (e.symm (PreTilt.coeff n y))
  rwa [e.apply_symm_apply]

private lemma theta_kernel (s : ℕ → O p k) (h0 : s 0 = p) (hs : ∀ n, s (n + 1) ^ p = s n) :
    RingHom.ker (θ p k) = span {ξ p k s hs} := by
  have hreg (b : C p k) (hb : θ p k (p : WittVector p (PreTilt (C p k) p)) * b = 0) :
      b = 0 := by
    simp only [map_natCast] at hb
    exact completion_mul_cancel (p_ne_zero p k) b (by simpa using hb)
  refine principal_kernel (θ p k) p (ξ p k s hs) hreg (theta_ξ p k s h0 hs) ?_
  intro x hx
  have h := WittVector.mk_fontaineTheta x
  rw [show WittVector.fontaineTheta (C p k) p x = 0 from hx, map_zero] at h
  obtain ⟨y, hy⟩ := tilt_div p k s h0 hs (x.coeff 0) h.symm
  let w := WittVector.teichmuller p y
  have hw : (x - ξ p k s hs * w).coeff 0 = 0 := by
    change WittVector.constantCoeff (x - ξ p k s hs * w) = 0
    rw [map_sub, map_mul, ξ, map_sub, map_natCast,
      (CharP.cast_eq_zero_iff (PreTilt (C p k) p) p p).mpr (dvd_refl p), sub_zero]
    simpa only [w, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
      sub_eq_zero] using hy
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp
    ((WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr hw)
  refine ⟨w, z, ?_⟩
  rw [← hz]
  ring

end WittClosure
end OMA.P_mo_296146

open OMA.P_mo_296146 in
theorem OMA.solution : type_of% @OMA.S_mo_296146.main := by
  intro p hp k hk hc ha
  refine ⟨minpoly_test p k, ⟨modEquiv p k, modEquiv_apply_mk p k⟩, theta_surj p k, ?_⟩
  classical
  choose root hroot using root_exists p k
  let s (n : ℕ) : O p k := root^[n] p
  have hs (n : ℕ) : s (n + 1) ^ p = s n := by
    simpa only [s, Function.iterate_succ_apply'] using hroot (s n)
  have h := theta_kernel p k s rfl hs
  exact ⟨s, rfl, hs, h, fun N => by rw [h, Ideal.span_singleton_pow]⟩
