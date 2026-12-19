import OMAStatements.S_mo_134537

open AlgebraicGeometry CategoryTheory
open OMA.S_mo_134537 (FormallySmooth)

universe u

namespace OMA_Helpers

private noncomputable abbrev S (R : Type u) [CommRing R] := Spec (CommRingCat.of R)

private noncomputable abbrev sp {A B : Type u} [CommRing A] [CommRing B]
    (q : A →+* B) : S B ⟶ S A :=
  Spec.map (CommRingCat.ofHom q)

private theorem sp_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (g : B →+* C) (f : A →+* B) : sp g ≫ sp f = sp (g.comp f) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]

private theorem sp_inj {A B : Type u} [CommRing A] [CommRing B] :
    Function.Injective (sp (A := A) (B := B)) := by
  intro f g h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

private theorem sp_surj {A B : Type u} [CommRing A] [CommRing B] :
    Function.Surjective (sp (A := A) (B := B)) := by
  intro f
  refine ⟨(Spec.preimage f).hom, ?_⟩
  exact Spec.map_preimage f

private theorem smooth_of_global {X Y : Scheme.{u}} (f : X ⟶ Y)
    (H : ∀ (R : Type u) [CommRing R] (I : Ideal R), I ^ 2 = ⊥ →
      ∀ (g : S R ⟶ Y) (h : S (R ⧸ I) ⟶ X),
        sp (Ideal.Quotient.mk I) ≫ g = h ≫ f →
        ∃ l : S R ⟶ X, sp (Ideal.Quotient.mk I) ≫ l = h ∧ l ≫ f = g) :
    FormallySmooth f := by
  classical
  intro R _ I hI g h hh
  obtain ⟨l, hl, hlf⟩ := H R I hI g h hh
  refine ⟨{1}, by simp, ?_⟩
  intro r hr
  let a := algebraMap R (Localization.Away r)
  let J := Ideal.map a I
  let q := Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp a)
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem a hx))
  change ∃ l' : S (Localization.Away r) ⟶ X,
    sp (Ideal.Quotient.mk J) ≫ l' = sp q ≫ h ∧ l' ≫ f = sp a ≫ g
  have sq : sp (Ideal.Quotient.mk J) ≫ sp a = sp q ≫ sp (Ideal.Quotient.mk I) := by
    rw [sp_comp, sp_comp]
    rfl
  refine ⟨sp a ≫ l, ?_, ?_⟩
  · rw [← Category.assoc, sq, Category.assoc, hl]
  · rw [Category.assoc, hlf]

private theorem smooth_id (X : Scheme.{u}) : FormallySmooth (𝟙 X) := by
  apply smooth_of_global
  intro R _ I hI g h hh
  exact ⟨g, by simpa using hh, by simp⟩

private theorem sq_zero_of_mem {R : Type u} [CommRing R] {I : Ideal R}
    (hI : I ^ 2 = ⊥) {x : R} (hx : x ∈ I) : x ^ 2 = 0 := by
  have hm : x ^ 2 ∈ I ^ 2 := by
    rw [pow_two, pow_two]
    exact Ideal.mul_mem_mul hx hx
  simpa [hI] using hm

private theorem smooth_quot {A K : Type u} [CommRing A] [CommRing K] (q : A →+* K)
    (hq : Function.Surjective q)
    (hs : ∀ a, q a = 0 → ∃ b, q b = 0 ∧ b ^ 2 = a) : FormallySmooth (sp q) := by
  apply smooth_of_global
  intro R _ I hI g h hh
  obtain ⟨g, rfl⟩ := sp_surj g
  obtain ⟨h, rfl⟩ := sp_surj h
  have comm : (Ideal.Quotient.mk I).comp g = h.comp q :=
    sp_inj (by simpa only [sp_comp] using hh)
  have hk : RingHom.ker q ≤ RingHom.ker g := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := hs a ha
    change g (b ^ 2) = 0
    rw [map_pow]
    apply sq_zero_of_mem hI
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have e := DFunLike.congr_fun comm b
    simpa [hb] using e
  let l := q.liftOfSurjective hq ⟨g, hk⟩
  have hl : l.comp q = g := RingHom.liftOfSurjective_comp q hq ⟨g, hk⟩
  refine ⟨sp l, ?_, by rw [sp_comp, hl]⟩
  rw [sp_comp]
  congr 1
  ext x
  obtain ⟨a, rfl⟩ := hq x
  have e := DFunLike.congr_fun comm a
  exact (congrArg (Ideal.Quotient.mk I) (DFunLike.congr_fun hl a)).trans e

private theorem sp_surj_of_nil {A K : Type u} [CommRing A] [CommRing K] (q : A →+* K)
    (hq : Function.Surjective q) (hk : ∀ a, q a = 0 → IsNilpotent a) :
    Function.Surjective (sp q).base := by
  change Function.Surjective (PrimeSpectrum.comap q)
  apply (PrimeSpectrum.isHomeomorph_comap q ?_ ?_).surjective
  · intro x
    obtain ⟨a, ha⟩ := hq x
    exact ⟨1, Nat.zero_lt_one, a, by simpa using ha⟩
  · intro a ha
    exact mem_nilradical.mpr (hk a ha)

private theorem no_smooth {R K : Type u} [CommRing R] [CommRing K]
    (c : K →+* R) (I : Ideal R) (hI : I ^ 2 = ⊥)
    (h2 : (2 : R) = 0) (x : R) (hx : x ^ 2 ∈ I) (hn : x ^ 2 ≠ 0) :
    ¬ FormallySmooth (sp ((Ideal.Quotient.mk I).comp c)) := by
  intro H
  let q := Ideal.Quotient.mk I
  obtain ⟨s, hs, hl⟩ := H R I hI (sp c) (𝟙 (S (R ⧸ I))) (by rw [sp_comp, Category.id_comp])
  apply hn
  change x ^ 2 ∈ (⊥ : Submodule R R)
  apply Submodule.mem_of_span_eq_top_of_smul_pow_mem _ (s : Set R) hs
  intro ⟨r, hr⟩
  let a := algebraMap R (Localization.Away r)
  let J := Ideal.map a I
  let qr := Ideal.Quotient.lift I ((Ideal.Quotient.mk J).comp a)
    (fun y hy => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem a hy))
  obtain ⟨l, he, _⟩ := hl r hr
  obtain ⟨l, rfl⟩ := sp_surj l
  have comm : (Ideal.Quotient.mk J).comp l = qr :=
    sp_inj (by simpa only [sp_comp, Category.comp_id] using he)
  have hsub : l (q x) - a x ∈ J := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
    exact DFunLike.congr_fun comm (q x)
  have hJ : J ^ 2 = ⊥ := by
    change (I.map a) ^ 2 = ⊥
    rw [← Ideal.map_pow, hI, Ideal.map_bot]
  have hz : (l (q x) - a x) ^ 2 = 0 := sq_zero_of_mem hJ hsub
  have htwo : (2 : Localization.Away r) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg a h2
  have heq : l (q x) ^ 2 - (a x) ^ 2 =
      (l (q x) - a x) ^ 2 + 2 * a x * (l (q x) - a x) := by ring
  rw [hz, htwo, zero_mul, zero_mul, add_zero] at heq
  have hqx : l (q x) ^ 2 = 0 := by
    rw [← map_pow, ← map_pow]
    exact (congrArg l (Ideal.Quotient.eq_zero_iff_mem.mpr hx)).trans (map_zero l)
  have ha : a (x ^ 2) = 0 := by
    rw [map_pow, ← sub_eq_zero.mp heq, hqx]
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers r)
    (Localization.Away r) (x ^ 2)).mp ha
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp m.property
  exact ⟨n, by simpa [smul_eq_mul, hn] using hm⟩

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section
variable (k : Type u) [Field k] [CharP k 2]

private noncomputable abbrev C := PerfectClosure (Polynomial k) 2

private noncomputable abbrev inc : Polynomial k →+* C k := PerfectClosure.of (Polynomial k) 2

private noncomputable abbrev t : C k := inc k Polynomial.X

private theorem inc_inj : Function.Injective (inc k) := by
  intro f g h
  rw [PerfectClosure.of_apply, PerfectClosure.of_apply, PerfectClosure.eq_iff] at h
  exact h

private theorem closure_mul_zero (a b : C k) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  obtain ⟨⟨n, f⟩, rfl⟩ := PerfectClosure.mk_surjective _ _ a
  obtain ⟨⟨m, g⟩, rfl⟩ := PerfectClosure.mk_surjective _ _ b
  rw [PerfectClosure.mk_mul_mk, PerfectClosure.zero_def, PerfectClosure.eq_iff] at h
  have hp : f ^ 2 ^ m * g ^ 2 ^ n = 0 := by
    simpa [← coe_iterateFrobenius, iterateFrobenius_def] using h
  rcases mul_eq_zero.mp hp with hf | hg
  · left
    rw [eq_zero_of_pow_eq_zero hf, PerfectClosure.mk_zero_right]
  · right
    rw [eq_zero_of_pow_eq_zero hg, PerfectClosure.mk_zero_right]

private theorem closure_pow (n : ℕ) (f : Polynomial k) :
    PerfectClosure.mk (Polynomial k) 2 (n, f) ^ (2 ^ n) = inc k f := by
  induction n with
  | zero => simp [PerfectClosure.of_apply]
  | succ n ih =>
    rw [pow_succ', pow_mul, PerfectClosure.mk_pow, PerfectClosure.mk_succ_pow, ih]

private noncomputable abbrev J : Ideal (C k) := Ideal.span {t k}

private noncomputable abbrev B := C k ⧸ (J k ^ 2)

private noncomputable abbrev mB : C k →+* B k := Ideal.Quotient.mk (J k ^ 2)

private noncomputable abbrev I : Ideal (B k) := Ideal.map (mB k) (J k)

private noncomputable abbrev A := B k ⧸ I k

private noncomputable abbrev pi : C k →+* A k := (Ideal.Quotient.mk (I k)).comp (mB k)

private noncomputable abbrev constants : k →+* B k := (mB k).comp ((inc k).comp Polynomial.C)

private theorem I_square : I k ^ 2 = ⊥ := by
  rw [← Ideal.map_pow]
  apply le_antisymm ?_ bot_le
  rw [Ideal.map_le_iff_le_comap]
  intro y hy
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hy

private theorem B_sq_surj (a : B k) : ∃ b : B k, b ^ 2 = a := by
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, hb⟩ := surjective_frobenius (C k) 2 v
  exact ⟨mB k b, (map_pow (mB k) _ _).trans (congrArg (mB k) hb)⟩

variable [PerfectRing k 2]

private noncomputable def ev : C k →+* k :=
  PerfectClosure.lift (Polynomial k) 2 k Polynomial.constantCoeff

private theorem ev_inc (f : Polynomial k) : ev k (inc k f) = f.coeff 0 := by
  exact DFunLike.congr_fun
    ((PerfectClosure.lift (Polynomial k) 2 k).left_inv Polynomial.constantCoeff) f

private theorem ev_J {y : C k} (hy : y ∈ J k) : ev k y = 0 := by
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hy
  rw [map_mul, ev_inc, Polynomial.coeff_X_zero, zero_mul]

private noncomputable def evB : B k →+* k :=
  Ideal.Quotient.lift (J k ^ 2) (ev k)
    (fun _ hy => ev_J k (by
      simpa only [pow_one] using Ideal.pow_le_pow_right (by decide : 1 ≤ 2) hy))

private noncomputable def evA : A k →+* k :=
  Ideal.Quotient.lift (I k) (evB k) (by
    have hh : I k ≤ RingHom.ker (evB k) := by
      rw [Ideal.map_le_iff_le_comap]
      exact fun _ hy => ev_J k hy
    exact fun y hy => hh hy)

private theorem evA_pi (y : C k) : evA k (pi k y) = ev k y := rfl

private theorem evA_constants (x : k) :
    evA k (Ideal.Quotient.mk (I k) (constants k x)) = x := by
  change evA k (pi k (inc k (Polynomial.C x))) = x
  rw [evA_pi, ev_inc, Polynomial.coeff_C_zero]

private theorem t_survives : mB k (t k) ≠ 0 := by
  intro h
  have ht := Ideal.Quotient.eq_zero_iff_mem.mp h
  change t k ∈ J k ^ 2 at ht
  change t k ∈ Ideal.span {t k} ^ 2 at ht
  rw [Ideal.span_singleton_pow] at ht
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ht
  have hmul : t k * (1 - t k * b) = 0 := by
    calc
      t k * (1 - t k * b) = t k - t k ^ 2 * b := by ring
      _ = 0 := sub_eq_zero.mpr hb
  rcases closure_mul_zero k _ _ hmul with hzero | hzero
  · exact Polynomial.X_ne_zero (inc_inj k (hzero.trans (map_zero (inc k)).symm))
  · have hc := congrArg (ev k) hzero
    simp [ev_inc, Polynomial.coeff_X_zero] at hc

private theorem evA_nil (a : A k) (ha : evA k a = 0) : IsNilpotent a := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective b
  change evA k (pi k v) = 0 at ha
  rw [evA_pi] at ha
  obtain ⟨⟨n, f⟩, rfl⟩ := PerfectClosure.mk_surjective _ _ v
  have hpow := closure_pow k n f
  have hc : f.coeff 0 = 0 := by
    rw [← ev_inc k, ← hpow, map_pow, ha]
    exact zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
  have hm : inc k f ∈ J k :=
    Ideal.mem_span_singleton.mpr (map_dvd (inc k) (Polynomial.X_dvd_iff.mpr hc))
  refine ⟨2 ^ n, ?_⟩
  change (pi k _) ^ (2 ^ n) = 0
  rw [← map_pow, hpow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem (mB k) hm)

private theorem evA_root (a : A k) (ha : evA k a = 0) :
    ∃ b : A k, evA k b = 0 ∧ b ^ 2 = a := by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, hy⟩ := B_sq_surj k x
  let b := Ideal.Quotient.mk (I k) y
  have hb : b ^ 2 = Ideal.Quotient.mk (I k) x :=
    ((Ideal.Quotient.mk (I k)).map_pow y 2).symm.trans
      (congrArg (Ideal.Quotient.mk (I k)) hy)
  refine ⟨b, eq_zero_of_pow_eq_zero (n := 2) ?_, hb⟩
  rw [← map_pow, hb, ha]

private theorem counterexample :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ S k) (f : S k ⟶ Y),
      f ≫ p = 𝟙 (S k) ∧ FormallySmooth f ∧
        Function.Surjective f.base ∧ ¬ FormallySmooth p := by
  let c := (Ideal.Quotient.mk (I k)).comp (constants k)
  have he : Function.Surjective (evA k) := fun x => ⟨c x, evA_constants k x⟩
  refine ⟨S (A k), sp c, sp (evA k), ?_, smooth_quot _ he (evA_root k),
    sp_surj_of_nil _ he (evA_nil k), ?_⟩
  · rw [sp_comp]
    have hc : (evA k).comp c = RingHom.id k := by
      ext x
      exact evA_constants k x
    rw [hc]
    exact Spec.map_id _
  · obtain ⟨x, hx⟩ := B_sq_surj k (mB k (t k))
    have hC : (2 : C k) = 0 := CharP.cast_eq_zero (C k) 2
    have htwo : (2 : B k) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (mB k) hC
    apply no_smooth (constants k) (I k) (I_square k) htwo x
    · rw [hx]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _)
    · rw [hx]
      exact t_survives k

end

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134537.main) := by
  intro h
  obtain ⟨Y, p, f, hp, hf, hs, hn⟩ := OMA_Helpers.counterexample (ULift (ZMod 2))
  exact hn (h _ _ _ _ _ f hp (OMA_Helpers.smooth_id _) hf hs)
