import OMAStatements.S_mo_250872

open Ideal RingTheory.Sequence
open scoped Pointwise
namespace OMA.Mo250872

noncomputable abbrev sp {D : Type*} [CommRing D] (z : D) : Ideal D := Ideal.span {z}
lemma sp_le {D : Type*} [CommRing D] {I : Ideal D} {z : D} : sp z ≤ I ↔ z ∈ I := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  rfl

section
variable {D : Type*} [CommRing D] {p k : Ideal D} [p.IsPrime] {T u X : D}

abbrev L (p : Ideal D) [p.IsPrime] := Localization.AtPrime p
noncomputable abbrev f (p : Ideal D) [p.IsPrime] := algebraMap D (L p)

lemma sym_def (n : ℕ) (r : D) : r ∈ p.symbolicPower n ↔ f p r ∈ (Ideal.map (f p) p)^n := by
  unfold Ideal.symbolicPower
  rw [Ideal.map_pow]
  rfl

lemma ext_symbolic (n : ℕ) {J : Ideal D} (heq : Ideal.map (f p) J = (Ideal.map (f p) p) ^ n)
    (hs : ∀ s r : D, s ∉ p → s*r ∈ J → r ∈ J) : p.symbolicPower n = J := by
  ext r
  rw [sym_def, ← heq, IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl]
  exact ⟨fun ⟨s,h,h'⟩ => hs s r h h', fun h => ⟨1, p.primeCompl.one_mem, by simpa⟩⟩

lemma powerStep {E : Type*} [CommRing E] (k : Ideal E) (u : E) (hk : k*k = ⊥) (n : ℕ) :
    (sp u ⊔ k)^(n+2) = sp u * (sp u ⊔ k)^(n+1) := by
  have h2 : (sp u ⊔ k)^2 = sp u * (sp u ⊔ k) := by
    rw [pow_two, Ideal.sup_mul, Ideal.mul_sup k, hk, sup_bot_eq, mul_comm k]
    exact sup_eq_left.mpr (Ideal.mul_mono_right le_sup_right)
  calc
    (sp u ⊔ k)^(n+2) = (sp u ⊔ k)^2*(sp u ⊔ k)^n := by rw [← pow_add, add_comm]
    _ = _ := by rw [h2, mul_assoc, ← pow_succ']

lemma mapP (hp : p = sp T ⊔ sp u ⊔ k) (hu : u^2 = X^2*T) (hX : X ∉ p) :
    Ideal.map (f p) p = sp (f p u) ⊔ Ideal.map (f p) k := by
  have hun : IsUnit (f p X) := IsLocalization.map_units (L p) (⟨X,hX⟩ : p.primeCompl)
  have hh : f p u ^ 2 = f p X ^ 2 * f p T := by
    simpa only [map_mul, map_pow] using congrArg (f p) hu
  have ht : f p T ∈ sp (f p u) := by
    have H : f p u ^ 2 ∈ sp (f p u) := by
      rw [pow_two]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
    rw [hh] at H
    exact (Ideal.unit_mul_mem_iff_mem _ (hun.pow 2)).mp H
  have he := congrArg (Ideal.map (f p)) hp
  simpa only [Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_eq_right.mpr (sp_le.mpr ht)] using he

lemma mapped_step (hp : p = sp T ⊔ sp u ⊔ k) (hk : k*k = ⊥) (hu : u^2 = X^2*T) (hX : X ∉ p) (n : ℕ) :
    (Ideal.map (f p) p) ^ (n+2) = sp (f p u) * (Ideal.map (f p) p) ^ (n+1) := by
  rw [mapP hp hu hX]
  apply powerStep
  rw [← Ideal.map_mul, hk, Ideal.map_bot]

lemma mapped_odd (hp : p = sp T ⊔ sp u ⊔ k) (hk : k*k = ⊥) (hu : u^2 = X^2*T) (hX : X ∉ p) (n : ℕ) :
    (Ideal.map (f p) p) ^ (2*n+1) = Ideal.map (f p) (sp (T^n)*p) := by
  have hstep := mapped_step hp hk hu hX
  have hun : IsUnit (f p X) := IsLocalization.map_units (L p) (⟨X,hX⟩ : p.primeCompl)
  have he : sp (f p u) * sp (f p u) = sp (f p T) := by
    rw [Ideal.span_singleton_mul_span_singleton, ← pow_two, ← map_pow, hu, map_mul, map_pow, ← Ideal.span_singleton_mul_span_singleton]
    have H : sp (f p X ^ 2) = ⊤ := Ideal.span_singleton_eq_top.mpr (hun.pow 2)
    change sp (f p X ^ 2) * sp (f p T) = sp (f p T)
    rw [H, Ideal.top_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1 = (2*n+1)+2 by omega, hstep (2*n+1), hstep (2*n), ← mul_assoc, he, ih]
    simp only [Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_pow]
    rw [← mul_assoc, Ideal.span_singleton_mul_span_singleton, pow_succ']

lemma symStep (hp : p = sp T ⊔ sp u ⊔ k) (hk : k*k = ⊥) (hu : u^2 = X^2*T) (hX : X ∉ p)
    (hinj : Function.Injective (fun r : D => u*r)) (n : ℕ) (r : D) :
    r ∈ p.symbolicPower (n+1) ↔ u*r ∈ p.symbolicPower (n+2) := by
  have hm := mapped_step hp hk hu hX n
  have hh : (Ideal.map (f p) p) ^ (n+2) = Ideal.map (f p) (sp u * p^(n+1)) := by
    rw [hm, Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
  rw [sym_def, sym_def, hh, ← Ideal.map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl,
    IsLocalization.algebraMap_mem_map_algebraMap_iff p.primeCompl]
  constructor
  · rintro ⟨s,hs,hr⟩
    exact ⟨s,hs,Ideal.mem_span_singleton_mul.mpr ⟨s*r,hr,by ring⟩⟩
  · rintro ⟨s,hs,hr⟩
    obtain ⟨a,ha,he⟩ := Ideal.mem_span_singleton_mul.mp hr
    have : a = s*r := hinj (he.trans (by ring))
    exact ⟨s,hs,this ▸ ha⟩
end

section
variable {D M : Type*} [CommRing D] [AddCommGroup M] [Module D M]

lemma reg_iff_ker (r : D) : IsSMulRegular M r ↔ ∀ m : M, r • m = 0 → m = 0 := by
  constructor
  · intro h m hm
    apply h
    change r • m = r • (0 : M)
    rwa [smul_zero]
  · intro h a b hab
    change r • a = r • b at hab
    apply sub_eq_zero.mp (h _ _)
    rw [smul_sub, hab, sub_self]

lemma qreg {I : Ideal D} {r : D} (h : ∀ a : D, r * a ∈ I → a ∈ I) : IsSMulRegular (D ⧸ I) r := by
  apply (reg_iff_ker r).mpr
  intro m
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective m
  intro hm
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa [map_mul, Algebra.smul_def] using hm

lemma mem_smul_q {I : Ideal D} (r a : D) : (Ideal.Quotient.mk I a) ∈ r • (⊤ : Submodule D (D ⧸ I)) ↔
      a ∈ I ⊔ sp r := by
  rw [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_sup]
  constructor
  · rintro ⟨v,-,hv⟩
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective v
    have he : Ideal.Quotient.mk I (a-r*b) = 0 := by
      rw [map_sub, map_mul, sub_eq_zero]
      simpa [Algebra.smul_def] using hv.symm
    exact ⟨a-r*b, Ideal.Quotient.eq_zero_iff_mem.mp he, r*b,
      Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _)), by ring⟩
  · rintro ⟨b,hb,c,hc,rfl⟩
    obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton'.mp hc
    exact ⟨Ideal.Quotient.mk I d, trivial, by simp [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.mpr hb, mul_comm]⟩

lemma qreg₂ {I : Ideal D} {r s : D} (h : ∀ a : D, s*a ∈ I ⊔ sp r → a ∈ I ⊔ sp r) :
    IsSMulRegular (QuotSMulTop r (D ⧸ I)) s := by
  apply (reg_iff_ker s).mpr
  intro m
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ m
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective v
  intro hm
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply (mem_smul_q r a).mpr
  apply h
  apply (mem_smul_q r (s*a)).mp
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change Submodule.Quotient.mk (p := r • (⊤ : Submodule D (D ⧸ I))) (Ideal.Quotient.mk I (s*a)) = 0
  rw [(Ideal.Quotient.mk I).map_mul]
  change Submodule.Quotient.mk (p := r • (⊤ : Submodule D (D ⧸ I))) (s • Ideal.Quotient.mk I a) = 0
  rw [Submodule.Quotient.mk_smul]
  exact hm

lemma sqmem_iff (r : D) (w : M) : w ∈ r • (⊤ : Submodule D M) ↔ ∃ a : M, r • a = w := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  simp

lemma reg_nonunit [IsLocalRing D] {rs : List D} (hr : IsRegular M rs) :
    ∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal D := by
  intro r hm
  change ¬ IsUnit r
  intro hu
  have hmem : r ∈ Ideal.ofList rs := Ideal.subset_span (show r ∈ {a | a ∈ rs} from hm)
  have he : Ideal.ofList rs = ⊤ := Ideal.eq_top_of_isUnit_mem _ hmem hu
  exact hr.top_ne_smul (by rw [he, Submodule.top_smul])

lemma no_long_of_socle [IsLocalRing D] (x : D) (hx : IsSMulRegular M x) (w : M)
    (hw : w ∉ x • (⊤ : Submodule D M))
    (hs : ∀ z ∈ IsLocalRing.maximalIdeal D, z • w ∈ x • (⊤ : Submodule D M))
    (rs : List D) (hr : IsRegular M rs) : rs.length ≤ 1 := by
  have hm := reg_nonunit hr
  cases rs with
  | nil => simp
  | cons z rs =>
    cases rs with
    | nil => simp
    | cons q rs =>
      exfalso
      obtain ⟨hz, hq⟩ := (isRegular_cons_iff M z (q :: rs)).mp hr
      have hq' := ((isRegular_cons_iff (QuotSMulTop z M) q rs).mp hq).1
      obtain ⟨v, hv⟩ := (sqmem_iff x _).mp (hs z (hm z (by simp)))
      obtain ⟨a, ha⟩ := (sqmem_iff x _).mp (hs q (hm q (by simp)))
      have hvz : q • v = z • a := hx (show x • (q • v) = x • (z • a) by rw [smul_comm x q, hv, smul_comm q z, ← ha, smul_comm z x])
      have h0 : (Submodule.Quotient.mk (p := z • (⊤ : Submodule D M)) (q • v)) = 0 := by
        rw [hvz, Submodule.Quotient.mk_eq_zero]
        exact (sqmem_iff z _).mpr ⟨a, rfl⟩
      have hv0 : (Submodule.Quotient.mk (p := z • (⊤ : Submodule D M)) v) = 0 :=
        (reg_iff_ker q).mp hq' _ h0
      obtain ⟨b, hb⟩ := (sqmem_iff z _).mp ((Submodule.Quotient.mk_eq_zero _).mp hv0)
      have he : x • b = w := hz (show z • (x • b) = z • w by rw [smul_comm z x, hb, hv])
      exact hw ((sqmem_iff x _).mpr ⟨b, he⟩)

lemma rreg {I : Ideal D} {r : D} (h : ∀ a : D, r*a ∈ I → a ∈ I) : IsSMulRegular (D ⧸ I • (⊤ : Submodule D D)) r := by
  have he : I • (⊤ : Submodule D D) = I := by
    change I * ⊤ = I
    exact Ideal.mul_top I
  rw [he]
  exact qreg h

lemma depthLower {rs : List D} (hr : IsRegular M rs) : (rs.length : ENat) ≤ Module.depth D M := by
  unfold Module.depth
  exact le_sSup ⟨rs, hr, rfl⟩

lemma depthUpper (k : ℕ) (hb : ∀ rs : List D, IsRegular M rs → rs.length ≤ k) :
    Module.depth D M ≤ k := by
  unfold Module.depth
  apply sSup_le
  rintro _ ⟨rs, hr, rfl⟩
  exact_mod_cast hb rs hr
end

abbrev B := PowerSeries ℚ
abbrev S := PowerSeries B
abbrev A := PowerSeries S
abbrev M := A × A
noncomputable abbrev Xs : S := PowerSeries.X
noncomputable abbrev Ys : S := PowerSeries.C (PowerSeries.X : B)
noncomputable abbrev x : A := PowerSeries.C Xs
noncomputable abbrev y : A := PowerSeries.C Ys
noncomputable abbrev t : A := PowerSeries.X
noncomputable def ram : A := x ^ 2 * t
noncomputable abbrev C := QuadraticAlgebra A ram 0

noncomputable def U : Module.End A M where
  toFun v := (-x*y*v.1 + (t-y^2)*v.2, x^2*v.1 + x*y*v.2)
  map_add' v w := by apply Prod.ext <;> dsimp <;> ring
  map_smul' a v := by apply Prod.ext <;> dsimp <;> ring

lemma U_sq : U * U = ram • (1 : Module.End A M) + (0 : A) • U := by
  apply LinearMap.ext
  intro v
  apply Prod.ext <;> simp [U, Module.End.mul_apply, ram] <;> ring

noncomputable def action : C →ₐ[A] Module.End A M := QuadraticAlgebra.lift ⟨U, U_sq⟩
noncomputable instance : Module C M := Module.compHom M action.toRingHom
noncomputable instance : Module Cᵐᵒᵖ M := Module.compHom M (RingEquiv.toOpposite C).symm.toRingHom
instance : IsCentralScalar C M := ⟨fun _ _ => rfl⟩

lemma action_formula (c : C) (v : M) : c • v = c.re • v + c.im • U v := by
  change action c v = _
  rw [action, QuadraticAlgebra.lift_apply_apply]
  rfl

noncomputable instance : IsScalarTower A C M := by
  constructor
  intro a c v
  change action (a • c) v = a • action c v
  rw [map_smul]
  rfl

instance : IsScalarTower A Cᵐᵒᵖ M where
  smul_assoc a c v := smul_assoc a c.unop v

noncomputable abbrev R := TrivSqZeroExt C M
noncomputable instance : CommRing R := TrivSqZeroExt.commRing
noncomputable abbrev sc := algebraMap A R
noncomputable abbrev T : R := sc t
noncomputable abbrev X : R := sc x
noncomputable abbrev Y : R := sc y
noncomputable abbrev u : R := TrivSqZeroExt.inl QuadraticAlgebra.omega
noncomputable abbrev elem (a b c d : A) : R := ⟨⟨a,b⟩,c,d⟩

noncomputable def evalC : C →+* S where
  toFun c := PowerSeries.constantCoeff c.re
  map_one' := by rfl
  map_zero' := by rfl
  map_add' c d := by change PowerSeries.constantCoeff (c.re + d.re) = _; exact map_add _ _ _
  map_mul' c d := by simp [QuadraticAlgebra.re_mul, ram]

noncomputable def ev : R →+* S := evalC.comp (TrivSqZeroExt.fstHom C C M).toRingHom
lemma ev_def (r : R) : ev r = PowerSeries.constantCoeff r.fst.re := rfl
noncomputable def P : Ideal R := RingHom.ker ev
instance : P.IsPrime := RingHom.ker_isPrime ev

lemma unit_test (r : R) : IsUnit r ↔ IsUnit (ev r) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, QuadraticAlgebra.isUnit_iff_norm_isUnit, PowerSeries.isUnit_iff_constantCoeff, ev_def]
  let z : C := r.fst
  change IsUnit (PowerSeries.constantCoeff (z.re*z.re + (0:A)*z.re*z.im - ram*z.im*z.im)) ↔
    IsUnit (PowerSeries.constantCoeff z.re)
  simp [ram]

instance : IsLocalRing R := by
  apply IsLocalRing.of_is_unit_or_is_unit_of_add_one
  intro a b h
  rw [unit_test, unit_test]
  apply IsLocalRing.isUnit_or_isUnit_of_add_one
  rw [← ev.map_add, h, ev.map_one]

noncomputable def coords : R ≃ₗ[A] (A × A) × M where
  toFun r := ((r.fst.re, r.fst.im), r.snd)
  invFun p := ⟨⟨p.1.1,p.1.2⟩,p.2⟩
  left_inv r := by cases r; rfl
  right_inv p := by rcases p with ⟨⟨a,b⟩,v⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : Module.Finite A R := Module.Finite.of_injective coords.toLinearMap coords.injective
instance : IsNoetherianRing R := IsNoetherianRing.of_finite A R

lemma sc_mul_elem (a b c d e : A) : sc a * elem b c d e = elem (a*b) (a*c) (a*d) (a*e) := by
  rw [← Algebra.smul_def]
  rfl

lemma u_mul_elem (b c d e : A) : u * elem b c d e = elem (x^2*t*c) b (-x*y*d+(t-y^2)*e) (x^2*d+x*y*e) := by
  apply TrivSqZeroExt.ext
  · change QuadraticAlgebra.omega * (⟨b,c⟩ : C) = ⟨x^2*t*c,b⟩
    rw [QuadraticAlgebra.omega_mul_mk]
    simp [ram]
  · simp [action_formula, TrivSqZeroExt.snd_mul, U]

lemma u_sq : u ^ 2 = X ^ 2 * T := by
  calc
    u ^ 2 = u * elem 0 1 0 0 := pow_two u
    _ = sc (x^2*t) := by
      rw [u_mul_elem]
      change elem (x^2*t*1) 0 (-x*y*0+(t-y^2)*0) (x^2*0+x*y*0) = elem (x^2*t) 0 0 0
      simp only [mul_one, mul_zero, add_zero]
    _ = _ := by rw [sc.map_mul, sc.map_pow]

lemma scalar_inj (a : A) (ha : a ≠ 0) : Function.Injective (fun r : R => sc a * r) := by
  rintro ⟨⟨b,c⟩,d,e⟩ ⟨⟨f,g⟩,h,i⟩ heq
  change sc a * elem b c d e = sc a * elem f g h i at heq
  rw [sc_mul_elem, sc_mul_elem] at heq
  have H : ∀ p q : A, a*p = a*q → p=q := fun _ _ => mul_left_cancel₀ ha
  congr 2
  · exact H _ _ (congrArg (fun r : R => r.fst.re) heq)
  · exact H _ _ (congrArg (fun r : R => r.fst.im) heq)
  · exact H _ _ (congrArg (fun r : R => r.snd.1) heq)
  · exact H _ _ (congrArg (fun r : R => r.snd.2) heq)

lemma dvs (a b c d e : A) : sc a ∣ elem b c d e ↔ a ∣ b ∧ a ∣ c ∧ a ∣ d ∧ a ∣ e := by
  constructor
  · rintro ⟨⟨⟨q,r⟩,s,w⟩, hh⟩
    change elem b c d e = sc a * elem q r s w at hh
    rw [sc_mul_elem] at hh
    exact ⟨⟨q, congrArg (fun r : R => r.fst.re) hh⟩, ⟨r, congrArg (fun r : R => r.fst.im) hh⟩,
      ⟨s, congrArg (fun r : R => r.snd.1) hh⟩, ⟨w, congrArg (fun r : R => r.snd.2) hh⟩⟩
  · rintro ⟨⟨q,rfl⟩,⟨r,rfl⟩,⟨s,rfl⟩,⟨w,rfl⟩⟩
    exact ⟨elem q r s w, (sc_mul_elem ..).symm⟩

lemma decomp (a b c d : A) : elem a b c d = sc a + u * sc b + TrivSqZeroExt.inr (c,d) := by
  rw [mul_comm u, show u = elem 0 1 0 0 from rfl, sc_mul_elem]
  simp only [mul_zero, mul_one]
  apply TrivSqZeroExt.ext
  · apply QuadraticAlgebra.ext <;> simp <;> rfl
  · change (c,d) = ((0,0) : M) + (0,0) + (c,d)
    simp

noncomputable def K : Ideal R := RingHom.ker (TrivSqZeroExt.fstHom C C M).toRingHom

lemma memP (a b c d : A) : elem a b c d ∈ P ↔ t ∣ a := PowerSeries.X_dvd_iff.symm

lemma p_decomp : P = sp T ⊔ sp u ⊔ K := by
  apply le_antisymm
  · rintro ⟨⟨a,b⟩,c,d⟩ hr
    change elem a b c d ∈ P at hr
    obtain ⟨q,rfl⟩ := (memP a b c d).mp hr
    change elem (t*q) b c d ∈ _
    have h₁ : T * sc q ∈ sp T := Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    have h₂ : u * sc b ∈ sp u := Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    have h₃ : TrivSqZeroExt.inr (c,d) ∈ K := rfl
    rw [decomp, sc.map_mul]
    exact Ideal.add_mem _ (Ideal.add_mem _ ((le_sup_left : sp T ≤ sp T ⊔ sp u).trans le_sup_left h₁)
      ((le_sup_right : sp u ≤ sp T ⊔ sp u).trans le_sup_left h₂)) ((le_sup_right : K ≤ _ ) h₃)
  · apply sup_le (sup_le _ _) _
    · exact sp_le.mpr (by change PowerSeries.constantCoeff t = 0; simp)
    · exact sp_le.mpr rfl
    · rintro ⟨a,v⟩ ha
      change a = 0 at ha
      subst a
      rfl

lemma k_sq : K * K = ⊥ := by
  rw [eq_bot_iff]
  apply Ideal.mul_le.mpr
  rintro ⟨a,v⟩ ha ⟨b,w⟩ hb
  change a = 0 at ha
  change b = 0 at hb
  subst a b
  change TrivSqZeroExt.inr v * TrivSqZeroExt.inr w ∈ _
  simp

lemma X_notP : X ∉ P := by
  change PowerSeries.constantCoeff x ≠ 0
  simpa only [PowerSeries.constantCoeff_C] using (PowerSeries.X_ne_zero (R := B))

lemma u_inj : Function.Injective (fun r : R => u*r) := by
  intro a b hab
  have hx : x ≠ 0 := fun h => X_notP (by change PowerSeries.constantCoeff x = 0; rw [h,map_zero])
  apply scalar_inj (x^2*t) (mul_ne_zero (pow_ne_zero _ hx) PowerSeries.X_ne_zero)
  have he : sc (x^2*t) = u*u := by rw [← pow_two u, u_sq, sc.map_mul, sc.map_pow]
  change sc (x^2*t)*a = sc (x^2*t)*b
  change u*a = u*b at hab
  rw [he, mul_assoc, mul_assoc, hab]

lemma test_mod_T (s r : R) (hs : s ∉ P) (h : T ∣ s*r) : T ∣ r := by
  rcases s with ⟨⟨a,b⟩,c,d⟩
  change PowerSeries.constantCoeff a ≠ 0 at hs
  change T ∣ elem a b c d * r at h
  let p := u * sc b
  let q : R := TrivSqZeroExt.inr (c,d)
  have hp : T ∣ p^2 := by
    change T ∣ (u*sc b)^2
    rw [mul_pow, u_sq]
    exact ⟨X^2 * sc b ^ 2, by ring⟩
  have hq : q^2 = 0 := by simp [q, pow_two]
  have h3 : T ∣ (p+q)^3 := by
    rw [show (p+q)^3 = p^2 * (p+3*q) + q^2*(3*p+q) by ring, hq, zero_mul, add_zero]
    exact dvd_mul_of_dvd_left hp _
  let v := p+q
  have he : (sc a + v) * r = elem a b c d * r := by rw [decomp a b c d]; dsimp [v,p,q]; ring
  have h4 : T ∣ sc a ^ 3 * r := by
    have hplus : sc a ^ 3 * r + v^3*r ∈ sp T := by
      apply Ideal.mem_span_singleton.mpr
      rw [show sc a ^ 3 * r + v^3*r = (sc a^2 - sc a*v + v^2)*((sc a+v)*r) by ring, he]
      exact dvd_mul_of_dvd_right h _
    have hlast : v^3*r ∈ sp T := Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left h3 _)
    exact Ideal.mem_span_singleton.mp (by simpa only [add_sub_cancel_right] using (sp T).sub_mem hplus hlast)
  rcases r with ⟨⟨a₁,b₁⟩,c₁,d₁⟩
  change T ∣ sc a ^ 3 * elem a₁ b₁ c₁ d₁ at h4
  rw [← sc.map_pow, sc_mul_elem, dvs] at h4
  change T ∣ elem a₁ b₁ c₁ d₁
  rw [dvs]
  have f (w : A) (hw : t ∣ a^3*w) : t ∣ w := by
    rw [PowerSeries.X_dvd_iff, map_mul, map_pow] at hw
    exact PowerSeries.X_dvd_iff.mpr ((mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ hs))
  exact ⟨f _ h4.1, f _ h4.2.1, f _ h4.2.2.1, f _ h4.2.2.2⟩

lemma test_mod_pow (s r : R) (hs : s ∉ P) (n : ℕ) (h : T^n ∣ s*r) : T^n ∣ r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    have ht : T ∣ T^(n+1) := ⟨T^n, pow_succ' _ _⟩
    obtain ⟨q,rfl⟩ := test_mod_T s r hs (ht.trans h)
    have hh : T^n ∣ s*q := by
      obtain ⟨v,hv⟩ := h
      refine ⟨v, scalar_inj t PowerSeries.X_ne_zero ?_⟩
      change T*(s*q) = T*(T^n*v)
      rw [← mul_assoc, mul_comm T s, mul_assoc, hv, pow_succ' T n, mul_assoc]
    obtain ⟨w,hw⟩ := ih q hh
    exact ⟨w, by rw [hw, pow_succ' T n, mul_assoc]⟩

noncomputable def Q (k : ℕ) : Ideal R := sp (T^k)*P
lemma Q_sat (n : ℕ) (s r : R) (hs : s ∉ P) (h : s*r ∈ Q n) : r ∈ Q n := by
  obtain ⟨a,ha,he⟩ := Ideal.mem_span_singleton_mul.mp h
  obtain ⟨b,rfl⟩ := test_mod_pow s r hs n ⟨a,he.symm⟩
  have hab : a = s*b := scalar_inj (t^n) (pow_ne_zero _ PowerSeries.X_ne_zero) (by
    simpa only [sc.map_pow, mul_left_comm s (T^n)] using he)
  have hb : b ∈ P := ((inferInstance : P.IsPrime).mem_or_mem (hab ▸ ha)).resolve_left hs
  exact Ideal.mem_span_singleton_mul.mpr ⟨b,hb,rfl⟩

lemma q_symbolic (n : ℕ) : P.symbolicPower (2*n+1) = Q n :=
  ext_symbolic _ (mapped_odd p_decomp k_sq u_sq X_notP n).symm (Q_sat n)

noncomputable abbrev E (n : ℕ) := P.symbolicPower (2*n+2)
lemma even_mem (n : ℕ) (r : R) : r ∈ E n ↔ u*r ∈ Q (n+1) := by
  have h := symStep p_decomp k_sq u_sq X_notP u_inj (2*n+1) r
  rwa [show 2*n+1+2 = 2*(n+1)+1 by omega, q_symbolic] at h

lemma q_mem (n : ℕ) (a b c d : A) : elem a b c d ∈ Q n ↔ t^(n+1) ∣ a ∧ t^n ∣ b ∧ t^n ∣ c ∧ t^n ∣ d := by
  change elem a b c d ∈ sp (T^n) * P ↔ _
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨⟨⟨a',b'⟩,c',d'⟩,ha,he⟩
    obtain ⟨z,hz⟩ := (memP a' b' c' d').mp ha
    change T^n * elem a' b' c' d' = elem a b c d at he
    rw [← sc.map_pow, sc_mul_elem] at he
    refine ⟨⟨z, ?_⟩,⟨b',?_⟩,⟨c',?_⟩,⟨d',?_⟩⟩
    · have h := (congrArg (fun r : R => r.fst.re) he).symm
      change a = t^n*a' at h
      rwa [hz, ← mul_assoc, ← pow_succ t n] at h
    · exact (congrArg (fun r : R => r.fst.im) he).symm
    · exact (congrArg (fun r : R => r.snd.1) he).symm
    · exact (congrArg (fun r : R => r.snd.2) he).symm
  · rintro ⟨⟨a',rfl⟩,⟨b',rfl⟩,⟨c',rfl⟩,⟨d',rfl⟩⟩
    refine ⟨elem (t*a') b' c' d', (memP ..).mpr (dvd_mul_right _ _), ?_⟩
    rw [← sc.map_pow, sc_mul_elem, ← mul_assoc, ← pow_succ t n]

lemma s_decomp (a : S) (ha : ¬ IsUnit a) : ∃ b c : S, a = Xs*b + Ys*c := by
  have h₀ : PowerSeries.constantCoeff (PowerSeries.constantCoeff a) = 0 := by
    by_contra he
    exact ha (PowerSeries.isUnit_iff_constantCoeff.mpr (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr he)))
  obtain ⟨d,hd⟩ := PowerSeries.X_dvd_iff.mpr h₀
  have hdvd : Xs ∣ a - PowerSeries.C (PowerSeries.constantCoeff a) := by
    rw [PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C, sub_self]
  obtain ⟨b,hb⟩ := hdvd
  refine ⟨b, PowerSeries.C d, ?_⟩
  rw [← (PowerSeries.C (R := B)).map_mul, ← hd, ← hb]
  ring

lemma max_split (r : R) (h : r ∈ IsLocalRing.maximalIdeal R) :
    ∃ b c : S, r - X*sc (PowerSeries.C b) - Y*sc (PowerSeries.C c) ∈ P := by
  have hm : ¬ IsUnit (ev r) := fun hr => h ((unit_test r).mpr hr)
  obtain ⟨b,c,he⟩ := s_decomp (ev r) hm
  refine ⟨b,c,?_⟩
  change ev (r-X*sc (PowerSeries.C b)-Y*sc (PowerSeries.C c)) = 0
  rw [ev.map_sub, ev.map_sub, ev.map_mul, ev.map_mul]
  change ev r - PowerSeries.constantCoeff x * PowerSeries.constantCoeff (PowerSeries.C b) -
    PowerSeries.constantCoeff y * PowerSeries.constantCoeff (PowerSeries.C c) = 0
  simp only [PowerSeries.constantCoeff_C, he]
  ring

lemma x_reg_coeff (n : ℕ) (a : A) : t^n ∣ x*a ↔ t^n ∣ a := by
  simp only [PowerSeries.X_pow_dvd_iff, PowerSeries.coeff_C_mul, mul_eq_zero, PowerSeries.X_ne_zero, false_or]

lemma x_dvd_coeff (a : A) : x ∣ a ↔ ∀ i, PowerSeries.constantCoeff (PowerSeries.coeff i a) = 0 := by
  constructor
  · rintro ⟨b,rfl⟩ i
    simp
  · intro h
    have hh (i : ℕ) : Xs ∣ PowerSeries.coeff i a := PowerSeries.X_dvd_iff.mpr (h i)
    choose g hg using hh
    refine ⟨PowerSeries.mk g, ?_⟩
    apply PowerSeries.ext
    intro i
    simpa only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] using hg i

lemma modx_coeff (n : ℕ) (a : A) : a ∈ sp (t^n) ⊔ sp x ↔ ∀ i < n, PowerSeries.constantCoeff (PowerSeries.coeff i a) = 0 := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨b,hb,c,hc,rfl⟩ i hi
    have hbi := PowerSeries.X_pow_dvd_iff.mp (Ideal.mem_span_singleton.mp hb) i hi
    rw [map_add, hbi, zero_add]
    exact (x_dvd_coeff c).mp (Ideal.mem_span_singleton.mp hc) i
  · intro h
    let b : A := PowerSeries.mk (fun i => if i < n then 0 else PowerSeries.coeff i a)
    refine ⟨b, Ideal.mem_span_singleton.mpr (PowerSeries.X_pow_dvd_iff.mpr ?_), a-b,
      Ideal.mem_span_singleton.mpr ((x_dvd_coeff _).mpr ?_), by ring⟩
    · intro i hi
      simp [b,hi]
    · intro i
      by_cases hi : i < n
      · simpa [b,hi] using h i hi
      · simp [b,hi]

lemma y_reg_modx (n : ℕ) (a : A) : y*a ∈ sp (t^n) ⊔ sp x ↔ a ∈ sp (t^n) ⊔ sp x := by
  simp only [modx_coeff, PowerSeries.coeff_C_mul, map_mul, PowerSeries.constantCoeff_C,
    mul_eq_zero, PowerSeries.X_ne_zero, false_or]

lemma add_coord {I : Ideal R} {J H : Ideal A}
    (hh : ∀ a b c d, elem a b c d ∈ I ↔ a ∈ J ∧ b ∈ H ∧ c ∈ H ∧ d ∈ H)
    (z a b c d : A) : elem a b c d ∈ I ⊔ sp (sc z) ↔
      a ∈ J ⊔ sp z ∧ b ∈ H ⊔ sp z ∧ c ∈ H ⊔ sp z ∧ d ∈ H ⊔ sp z := by
  constructor
  · intro h
    obtain ⟨⟨⟨p,q⟩,v,w⟩, hp, ⟨⟨p',q'⟩,v',w'⟩, hp', he⟩ := Submodule.mem_sup.mp h
    have ⟨h₁,h₂,h₃,h₄⟩ := (hh p q v w).mp hp
    have ⟨j₁,j₂,j₃,j₄⟩ := (dvs z p' q' v' w').mp (Ideal.mem_span_singleton.mp hp')
    exact ⟨Submodule.mem_sup.mpr ⟨p,h₁,p',Ideal.mem_span_singleton.mpr j₁,congrArg (fun r : R => r.fst.re) he⟩,
      Submodule.mem_sup.mpr ⟨q,h₂,q',Ideal.mem_span_singleton.mpr j₂,congrArg (fun r : R => r.fst.im) he⟩,
      Submodule.mem_sup.mpr ⟨v,h₃,v',Ideal.mem_span_singleton.mpr j₃,congrArg (fun r : R => r.snd.1) he⟩,
      Submodule.mem_sup.mpr ⟨w,h₄,w',Ideal.mem_span_singleton.mpr j₄,congrArg (fun r : R => r.snd.2) he⟩⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    obtain ⟨p,hp,p',hp',rfl⟩ := Submodule.mem_sup.mp h₁
    obtain ⟨q,hq,q',hq',rfl⟩ := Submodule.mem_sup.mp h₂
    obtain ⟨v,hv,v',hv',rfl⟩ := Submodule.mem_sup.mp h₃
    obtain ⟨w,hw,w',hw',rfl⟩ := Submodule.mem_sup.mp h₄
    exact Submodule.mem_sup.mpr ⟨elem p q v w,(hh ..).mpr ⟨hp,hq,hv,hw⟩,
      elem p' q' v' w', Ideal.mem_span_singleton.mpr ((dvs ..).mpr
      ⟨Ideal.mem_span_singleton.mp hp',Ideal.mem_span_singleton.mp hq',Ideal.mem_span_singleton.mp hv',Ideal.mem_span_singleton.mp hw'⟩),rfl⟩

lemma x_Q (n : ℕ) (r : R) (h : X*r ∈ Q n) : r ∈ Q n := by
  rcases r with ⟨⟨a,b⟩,c,d⟩
  change X * elem a b c d ∈ Q n at h
  change elem a b c d ∈ Q n
  simpa only [sc_mul_elem, q_mem, x_reg_coeff] using h

lemma y_Q (n : ℕ) (r : R) (h : Y*r ∈ Q n ⊔ sp X) : r ∈ Q n ⊔ sp X := by
  rcases r with ⟨⟨a,b⟩,c,d⟩
  change Y * elem a b c d ∈ Q n ⊔ sp X at h
  have hh := add_coord (I := Q n) (J := sp (t^(n+1))) (H := sp (t^n))
    (fun a b c d => by simp only [q_mem, Ideal.mem_span_singleton]) x
  simp only [sc_mul_elem, hh, y_reg_modx] at h
  exact (hh ..).mpr h

lemma xyz_mem : T ∈ IsLocalRing.maximalIdeal R ∧ X ∈ IsLocalRing.maximalIdeal R ∧ Y ∈ IsLocalRing.maximalIdeal R := by
  refine ⟨?_,?_,?_⟩
  · change ¬ IsUnit T
    rw [unit_test]
    change ¬ IsUnit (PowerSeries.constantCoeff t)
    simp
  · change ¬ IsUnit X
    rw [unit_test]
    change ¬ IsUnit (PowerSeries.constantCoeff x)
    simp [PowerSeries.isUnit_iff_constantCoeff]
  · change ¬ IsUnit Y
    rw [unit_test]
    change ¬ IsUnit (PowerSeries.constantCoeff y)
    simp [PowerSeries.isUnit_iff_constantCoeff]

lemma xyz_list : ∀ r ∈ [T,X,Y], r ∈ IsLocalRing.maximalIdeal R := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  exacts [xyz_mem.1,xyz_mem.2.1,xyz_mem.2.2]

lemma odd_depth (n : ℕ) : 2 ≤ Module.depth R (R ⧸ P.symbolicPower (2*n+1)) := by
  rw [q_symbolic]
  have : Nontrivial (R ⧸ Q n) := by
    apply nontrivial_of_ne (1 : R ⧸ Q n) 0
    intro h
    have hQ : (1 : R) ∈ Q n := Ideal.Quotient.eq_zero_iff_mem.mp h
    have hP : (1 : R) ∈ P := Ideal.mul_le_right hQ
    apply (inferInstance : P.IsPrime).ne_top
    apply top_unique
    intro a _
    simpa only [mul_one] using Ideal.mul_mem_left P a hP
  have hm : ∀ r ∈ [X,Y], r ∈ IsLocalRing.maximalIdeal R := by
    intro r hr
    exact xyz_list r (List.mem_cons_of_mem T hr)
  have hr : IsWeaklyRegular (R ⧸ Q n) [X,Y] := by
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
    exact ⟨qreg (x_Q n), qreg₂ (y_Q n)⟩
  exact depthLower (IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal _ hm hr)

lemma x_E (n : ℕ) : IsSMulRegular (R ⧸ E n) X := by
  apply qreg
  intro a ha
  apply (even_mem n a).mpr
  apply x_Q
  rw [mul_left_comm X u]
  exact (even_mem n (X*a)).mp ha

noncomputable def w (n : ℕ) : R := elem 0 0 (t^n) 0
noncomputable def w' (n : ℕ) : R := elem 0 0 0 (t^n)
noncomputable def lam (n : ℕ) (r : R) : S :=
  Xs * PowerSeries.coeff n r.snd.1 + Ys * PowerSeries.coeff n r.snd.2

lemma lam_E (n : ℕ) (r : R) (hr : r ∈ E n) : lam n r = 0 := by
  rcases r with ⟨⟨a,b⟩,c,d⟩
  change elem a b c d ∈ E n at hr
  have h := (even_mem n _).mp hr
  rw [u_mul_elem, q_mem] at h
  have hc := PowerSeries.X_pow_dvd_iff.mp h.2.2.2 n (Nat.lt_succ_self n)
  rw [show x^2*c+x*y*d = x*(x*c)+x*(y*d) by ring, map_add,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, ← mul_add] at hc
  exact (mul_eq_zero.mp hc).resolve_left PowerSeries.X_ne_zero

lemma w_not (n : ℕ) : w n ∉ E n ⊔ sp X := by
  intro h
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hb
  have H := congrArg (lam n) (he.symm.trans (congrArg (a + ·) hz))
  have hadd : ∀ r s : R, lam n (r+s) = lam n r + lam n s := by
    intro r s
    simp only [lam,TrivSqZeroExt.snd_add,Prod.fst_add,Prod.snd_add,map_add]
    ring
  have hsc : lam n (X*z) = Xs*lam n z := by
    rcases z with ⟨⟨a,b⟩,c,d⟩
    change lam n (X*elem a b c d) = _
    rw [sc_mul_elem]
    change Xs * PowerSeries.coeff n (x*c) + Ys * PowerSeries.coeff n (x*d) =
      Xs * (Xs * PowerSeries.coeff n c + Ys * PowerSeries.coeff n d)
    simp only [PowerSeries.coeff_C_mul]
    ring
  rw [hadd, lam_E n a ha, zero_add, hsc] at H
  have h1 : lam n (w n) = Xs := by simp [lam,w]
  rw [h1] at H
  have h2 : 1 = lam n z := mul_left_cancel₀ PowerSeries.X_ne_zero (by simpa only [mul_one] using H)
  have h0 := congrArg (fun s : S => PowerSeries.constantCoeff (PowerSeries.constantCoeff s)) h2
  simp [lam] at h0

lemma T_w (n : ℕ) : T*w n ∈ Q (n+1) := by
  simp only [w, sc_mul_elem, mul_zero, q_mem, dvd_zero, true_and, and_true]
  rw [← pow_succ' t n]

lemma p_w (n : ℕ) (r : R) (hr : r ∈ P) : r*w n ∈ E n := by
  rw [p_decomp] at hr
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hr
  obtain ⟨c,hc,d,hd,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hc
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp hd
  have hk : b*w n = 0 := by
    have hh := Ideal.mul_mem_mul hb (show w n ∈ K from rfl)
    rwa [k_sq, Ideal.mem_bot] at hh
  rw [add_mul, add_mul, hk, add_zero, hv, hz]
  apply Ideal.add_mem
  · rw [mul_right_comm]
    apply Ideal.mul_mem_right
    exact (even_mem n _).mpr (Ideal.mul_mem_left _ _ (T_w n))
  · rw [mul_right_comm]
    apply Ideal.mul_mem_right
    apply (even_mem n _).mpr
    rw [← mul_assoc, ← pow_two u, u_sq, mul_assoc]
    exact Ideal.mul_mem_left _ _ (T_w n)

lemma shift_w (n : ℕ) : Y*w n - X*w' n ∈ E n := by
  apply (even_mem n _).mpr
  have h : Y*w n - X*w' n = elem 0 0 (y*t^n) (-(x*t^n)) := by
    rw [w, w', sc_mul_elem, sc_mul_elem]
    simp only [mul_zero]
    change elem (0-0) (0-0) (y*t^n-0) (0-x*t^n) = _
    simp
  rw [h,u_mul_elem, show -x*y*(y*t^n)+(t-y^2)*(-(x*t^n)) = t^(n+1)*(-x) by rw [pow_succ' t n]; ring,
    show x^2*(y*t^n)+x*y*(-(x*t^n)) = 0 by ring]
  simp [q_mem]

lemma w_socle (n : ℕ) (r : R) (hr : r ∈ IsLocalRing.maximalIdeal R) : r*w n ∈ E n ⊔ sp X := by
  obtain ⟨b,c,hp⟩ := max_split r hr
  have he : r*w n = (r-X*sc (PowerSeries.C b)-Y*sc (PowerSeries.C c))*w n +
    (Y*w n-X*w' n)*sc (PowerSeries.C c) + X*(sc (PowerSeries.C b)*w n + w' n*sc (PowerSeries.C c)) := by ring
  rw [he]
  apply Ideal.add_mem
  · apply (show E n ≤ E n ⊔ sp X from le_sup_left)
    exact Ideal.add_mem _ (p_w _ _ hp) (Ideal.mul_mem_right _ _ (shift_w n))
  · apply (show sp X ≤ E n ⊔ sp X from le_sup_right)
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

lemma even_depth (n : ℕ) : Module.depth R (R ⧸ E n) ≤ 1 := by
  have hn : (Ideal.Quotient.mk (E n) (w n)) ∉ X • (⊤ : Submodule R (R ⧸ E n)) :=
    fun h => w_not n ((mem_smul_q X (w n)).mp h)
  apply depthUpper 1
  apply no_long_of_socle X (x_E n) _ hn
  intro r hr
  rw [Algebra.smul_def]
  change Ideal.Quotient.mk (E n) r * Ideal.Quotient.mk (E n) (w n) ∈ _
  rw [← (Ideal.Quotient.mk (E n)).map_mul]
  exact (mem_smul_q _ _).mpr (w_socle n r hr)

lemma tx_reg (r : R) (h : X*r ∈ sp T) : r ∈ sp T := by
  rcases r with ⟨⟨a,b⟩,c,d⟩
  change X*elem a b c d ∈ sp T at h
  change elem a b c d ∈ sp T
  have hh := x_reg_coeff 1
  simp only [pow_one] at hh
  simpa only [Ideal.mem_span_singleton, sc_mul_elem, dvs, hh] using h

lemma txy_reg (r : R) (h : Y*r ∈ sp T ⊔ sp X) : r ∈ sp T ⊔ sp X := by
  rcases r with ⟨⟨a,b⟩,c,d⟩
  change Y*elem a b c d ∈ sp T ⊔ sp X at h
  have hh := add_coord (I := sp T) (J := sp (t^1)) (H := sp (t^1))
    (fun a b c d => by simp only [pow_one, Ideal.mem_span_singleton, dvs]) x
  simp only [sc_mul_elem, hh, y_reg_modx] at h
  exact (hh ..).mpr h

lemma cm_regs : IsRegular R [T,X,Y] := by
  apply IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal R xyz_list
  constructor
  intro i hi
  simp at hi
  interval_cases i
  · apply rreg
    intro r hr
    simp only [List.take_zero, Ideal.ofList_nil, Ideal.mem_bot] at hr ⊢
    exact scalar_inj t PowerSeries.X_ne_zero (by simpa using hr)
  · change IsSMulRegular (R ⧸ Ideal.ofList [T] • (⊤ : Submodule R R)) X
    rw [Ideal.ofList_singleton]
    exact rreg tx_reg
  · change IsSMulRegular (R ⧸ Ideal.ofList [T,X] • (⊤ : Submodule R R)) Y
    have he : Ideal.ofList [T,X] = sp T ⊔ sp X := by
      rw [show [T,X] = [T] ++ [X] by rfl, Ideal.ofList_append, Ideal.ofList_singleton, Ideal.ofList_singleton]
    rw [he]
    exact rreg txy_reg

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
lemma dim_le_three : ringKrullDim R ≤ 3 := by
  classical
  let F : Finset R := {T,X,Y}
  let m := IsLocalRing.maximalIdeal R
  let I : Ideal R := Ideal.span (F : Set R)
  have hgen : T ∈ I ∧ X ∈ I ∧ Y ∈ I := by
    refine ⟨Ideal.subset_span ?_, Ideal.subset_span ?_, Ideal.subset_span ?_⟩ <;>
      change _ ∈ F <;> simp only [F,Finset.mem_insert,Finset.mem_singleton,true_or,or_true]
  have hIm : I ≤ m := by
    apply Ideal.span_le.mpr
    intro a ha
    change a ∈ F at ha
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [xyz_mem.1,xyz_mem.2.1,xyz_mem.2.2]
  have hP : P ≤ I.radical := by
    rw [p_decomp]
    apply sup_le (sup_le _ _) _
    · exact sp_le.mpr (Ideal.le_radical hgen.1)
    · apply sp_le.mpr
      exact ⟨2, u_sq ▸ Ideal.mul_mem_left I _ hgen.1⟩
    · intro b hb
      have hh := Ideal.mul_mem_mul hb hb
      rw [k_sq, Ideal.mem_bot, ← pow_two] at hh
      exact ⟨2, hh ▸ I.zero_mem⟩
  have hh : m ≤ I.radical := by
    intro r hr
    obtain ⟨b,c,hp⟩ := max_split r hr
    have H := (I.radical).add_mem (hP hp) (Ideal.le_radical (Ideal.mul_mem_right (sc (PowerSeries.C c)) I hgen.2.2))
    have H' := (I.radical).add_mem H (Ideal.le_radical (Ideal.mul_mem_right (sc (PowerSeries.C b)) I hgen.2.1))
    simpa only [sub_add_cancel] using H'
  have hmmin : m ∈ I.minimalPrimes := by
    refine ⟨⟨inferInstance,hIm⟩, ?_⟩
    intro a ha hle
    let : a.IsPrime := ha.1
    exact hh.trans (by simpa only [Ideal.IsPrime.radical] using (Ideal.radical_mono ha.2))
  have hheight := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmmin
  have hcard : F.card ≤ 3 := by
    calc
      F.card ≤ ({X,Y} : Finset R).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by
        have h := Finset.card_insert_le X ({Y} : Finset R)
        rw [Finset.card_singleton] at h
        omega
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
  change (↑m.height : WithBot ENat) ≤ (↑(3 : ENat) : WithBot ENat)
  exact WithBot.coe_le_coe.mpr (hheight.trans (by exact_mod_cast hcard : (F.card : ENat) ≤ 3))

lemma cm_dim : ringKrullDim R = (Module.depth R R : WithBot ENat) := by
  have length_le (rs : List R) (hr : IsRegular R rs) : (rs.length : WithBot ENat) ≤ ringKrullDim R := by
    have he := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs hr
    let : Nontrivial (R ⧸ Ideal.ofList rs) := by
      have h := hr.quot_ofList_smul_nontrivial ⊤
      rw [show Ideal.ofList rs • (⊤ : Submodule R R) = Ideal.ofList rs from Ideal.mul_top _] at h
      exact h
    rw [← he]
    exact le_add_of_nonneg_left ringKrullDim_nonneg_of_nontrivial
  have h3 : (3 : ENat) ≤ Module.depth R R := depthLower cm_regs
  have hd : Module.depth R R = 3 := le_antisymm (depthUpper 3 (fun rs h => by
    exact_mod_cast (length_le rs h).trans dim_le_three)) h3
  have hle : (3 : WithBot ENat) ≤ ringKrullDim R := length_le _ cm_regs
  rw [hd,le_antisymm dim_le_three hle]
  rfl

section
variable {D E M N : Type*} [CommRing D] [CommRing E]
  [AddCommGroup M] [AddCommGroup N] [Module D M] [Module E N]

lemma depth_map_le (f : D ≃+* E) (e : M ≃+ N) (h : ∀ d m, e (d • m) = f d • e m) : Module.depth D M ≤ Module.depth E N := by
  unfold Module.depth
  apply sSup_le
  rintro d ⟨rs, hr, rfl⟩
  apply le_sSup
  refine ⟨rs.map f, ?_, by simp⟩
  apply (AddEquiv.isRegular_congr (e := e) (bs := rs.map f) ?_).mp hr
  clear hr
  induction rs with
  | nil => exact List.Forall₂.nil
  | cons a rs ih => exact List.Forall₂.cons (h a) ih

lemma depth_iso (f : D ≃+* E) (e : M ≃+ N) (h : ∀ d m, e (d • m) = f d • e m) : Module.depth D M = Module.depth E N := by
  apply le_antisymm (depth_map_le f e h)
  apply depth_map_le f.symm e.symm
  intro d m
  apply e.injective
  simp only [AddEquiv.apply_symm_apply, h, RingEquiv.apply_symm_apply]
end

lemma cm_local_to_cm {D : Type*} [CommRing D] [IsLocalRing D]
    (h : ringKrullDim D = (Module.depth D D : WithBot ENat)) : IsCohenMacaulayRing D := by
  intro p hp
  have he : p = IsLocalRing.maximalIdeal D := IsLocalRing.eq_maximalIdeal hp
  have hu : p.primeCompl ≤ IsUnit.submonoid D := by
    intro x hx
    change x ∉ p at hx
    rw [he] at hx
    change ¬ ¬ IsUnit x at hx
    exact not_not.mp hx
  let e : D ≃+* Localization.AtPrime p := (IsLocalization.atUnits D p.primeCompl hu).toRingEquiv
  rw [← ringKrullDim_eq_of_ringEquiv e, ← depth_iso e e.toAddEquiv (fun a b => e.map_mul a b)]
  exact h

end OMA.Mo250872

open OMA.Mo250872

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250872.main) := by
  intro h
  obtain ⟨N,hN⟩ := h R (cm_local_to_cm cm_dim) P
  have ho := odd_depth N
  have he := even_depth N
  rw [hN (2*N+1) (by omega)] at ho
  change Module.depth R (R ⧸ P.symbolicPower (2*N+2)) ≤ 1 at he
  rw [hN (2*N+2) (by omega)] at he
  have hn : (2 : ENat) ≤ 1 := ho.trans he
  exact (by norm_num : ¬ (2 : ENat) ≤ 1) hn