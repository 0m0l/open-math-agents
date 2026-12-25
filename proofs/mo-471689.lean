import OMAStatements.S_mo_471689

open OMA.S_mo_471689 NumberField FractionalIdeal
open scoped nonZeroDivisors

variable {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
variable {m : ℕ}

private theorem boundedIdeal (hm : 0 < m) (I : FI K) (h : I ^ m = 1) : I ≤ 1 := by
  intro x hx
  have hp : ∀ n : ℕ, x ^ n ∈ I ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_succ]; exact mul_mem_mul ih hx
  have he := hp m
  rw [h, mem_one_iff] at he
  obtain ⟨a, ha⟩ := he
  have hi : IsIntegral ℤ (x ^ m) := ha ▸ (show IsIntegral ℤ (a : K) from a.property)
  exact (mem_one_iff _).mpr ⟨⟨x, IsIntegral.of_pow hm hi⟩, rfl⟩

private theorem torsion (hm : 0 < m) (I : FI K) (h : I ^ m = 1) : I = 1 := by
  apply le_antisymm (boundedIdeal hm I h)
  have hn : I ≠ 0 := by
    intro e
    simp [e, zero_pow hm.ne'] at h
  have hb := boundedIdeal hm I⁻¹ (by rw [inv_pow, h, inv_one])
  have he : I * I⁻¹ ≤ I * 1 := by gcongr
  simpa [hn] using he

private theorem spanDiv (a b : K) :
    spanSingleton (𝓞 K)⁰ (a / b) =
      spanSingleton (𝓞 K)⁰ a / spanSingleton (𝓞 K)⁰ b := by
  rw [div_eq_mul_inv, div_eq_mul_inv, spanSingleton_inv, spanSingleton_mul_spanSingleton]

private theorem unitSpan (a : K) :
    spanSingleton (𝓞 K)⁰ a = 1 ↔ ∃ u : (𝓞 K)ˣ, (u.val : K) = a := by
  rw [← spanSingleton_one (S := (𝓞 K)⁰) (P := K), eq_comm, spanSingleton_eq_spanSingleton]
  apply exists_congr
  intro u
  change (u.val : K) * 1 = a ↔ _
  rw [mul_one]

private theorem classes (hm : 0 < m) (x y : L) (I J : (FI K)ˣ)
    (hx : Represents m x I) (hy : Represents m y J) :
    (I = J ↔ UnitRoot K m (x / y)) ∧
    (ClassGroup.mk K I = ClassGroup.mk K J ↔
      ∃ c : K, c ≠ 0 ∧ UnitRoot K m (x / y / algebraMap K L c)) := by
  obtain ⟨a, ha, ea⟩ := hx
  obtain ⟨b, hb, eb⟩ := hy
  have eqv (c : K) (hc : c ≠ 0) :
      UnitRoot K m (x / y / algebraMap K L c) ↔
      I.val / J.val = spanSingleton (𝓞 K)⁰ c := by
    unfold UnitRoot
    rw [div_pow, div_pow, ha, hb, ← map_pow, ← map_div₀, ← map_div₀]
    simp only [(algebraMap K L).injective.eq_iff]
    simp_rw [show ∀ z : K, a / b / c ^ m = z ↔ z = a / b / c ^ m from fun _ => eq_comm]
    rw [← unitSpan, spanDiv, spanDiv, ea, eb, ← spanSingleton_pow,
      ← div_pow, ← div_pow]
    constructor
    · intro h
      exact (div_eq_one_iff_eq (spanSingleton_ne_zero_iff.mpr hc)).mp (torsion hm _ h)
    · intro e
      rw [e, div_self (spanSingleton_ne_zero_iff.mpr hc), one_pow]
  constructor
  · have e := eqv 1 one_ne_zero
    rw [map_one, _root_.div_one, spanSingleton_one, div_eq_one_iff_eq J.ne_zero] at e
    exact (Units.ext_iff).trans e.symm
  rw [← div_eq_one, ← map_div, ClassGroup.mk_eq_one_iff, isPrincipal_iff]
  simp only [Units.val_div_eq_div_val]
  change (∃ c : K, I.val / J.val = spanSingleton (𝓞 K)⁰ c) ↔ _
  constructor
  · rintro ⟨c, e⟩
    have hc : c ≠ 0 := spanSingleton_ne_zero_iff.mp (e ▸ div_ne_zero I.ne_zero J.ne_zero)
    exact ⟨c, hc, (eqv c hc).mpr e⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, (eqv c hc).mp h⟩

omit [NumberField K] in
private theorem descend (u : L) (a : K) (hu : u ≠ 0) (hi : IsIntegral ℤ u)
    (hj : IsIntegral ℤ u⁻¹) (e : u ^ m = algebraMap K L a) :
    ∃ v : (𝓞 K)ˣ, (v.val : K) = a := by
  have ha : a ≠ 0 := by
    intro h
    rw [h, map_zero] at e
    exact pow_ne_zero _ hu e
  have ia : IsIntegral ℤ a := (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
    (e ▸ hi.pow m)
  have ib : IsIntegral ℤ a⁻¹ := by
    apply (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
    rw [map_inv₀, ← e, ← inv_pow]
    exact hj.pow m
  refine ⟨Units.mkOfMulEqOne (⟨a,ia⟩ : 𝓞 K) ⟨a⁻¹,ib⟩ ?_, rfl⟩
  apply Subtype.ext
  exact mul_inv_cancel₀ ha

variable {p : ℕ} {T F : Type} [Field T] [NumberField T] [Field F] [Algebra F L]

omit [NumberField K] in
private theorem prodAway {I J : FI K} (hi : Away p I) (hj : Away p J) :
    Away p (I * J) := by
  obtain ⟨d, hd, h⟩ := hi
  obtain ⟨e, he, k⟩ := hj
  exact ⟨d * e, hd.mul_left he, by rw [Nat.cast_mul]; exact mul_mem_mul h k⟩

private theorem productIndex (I J : Index K p m) : Good p m (I.val * J.val) := by
  obtain ⟨hi, hi', a, ha⟩ := I.property
  obtain ⟨hj, hj', b, hb⟩ := J.property
  change Away p (I.val.val * J.val.val) ∧ Away p (I.val.val * J.val.val)⁻¹ ∧
    ∃ c : K, spanSingleton (𝓞 K)⁰ c = (I.val.val * J.val.val) ^ m
  rw [mul_inv]
  exact ⟨prodAway hi hj, prodAway hi' hj', a*b, by
    rw [← spanSingleton_mul_spanSingleton, ha, hb, mul_pow]⟩

section Extension
variable [Algebra K T]

private theorem extSpan (a : K) : extendedHom T (𝓞 T) (spanSingleton (𝓞 K)⁰ a) =
    spanSingleton (𝓞 T)⁰ (algebraMap K T a) := by
  rw [extendedHom_spanSingleton]
  congr 1
  apply DFunLike.congr_fun
  apply IsFractionRing.ringHom_ext (A := 𝓞 K)
  intro x
  unfold IsFractionRing.map
  rw [IsLocalization.map_eq]
  rfl

private theorem extAway {I : FI K} (h : Away p I) : Away p (extendedHom T (𝓞 T) I) := by
  obtain ⟨d, hd, e⟩ := h
  refine ⟨d, hd, spanSingleton_le_iff_mem.mp ?_⟩
  rw [← map_natCast (algebraMap K T), ← extSpan, ← sup_eq_right, sup_eq_add, ← map_add,
    ← sup_eq_add, sup_eq_right.mpr (spanSingleton_le_iff_mem.mpr e)]

private theorem up [Algebra T L] [IsScalarTower K T L] (I : Index K p m) :
    ∃ J : Index T p (m*p), J.val.val = extendedHom T (𝓞 T) I.val.val ∧
        ∀ x : L, Represents m x I.val → Represents (m*p) x J.val := by
  let f : FI K →+* FI T := extendedHom T (𝓞 T)
  let J := Units.map f.toMonoidHom I.val
  have eqn (a : K) (ha : spanSingleton (𝓞 K)⁰ a = I.val.val ^ m) :
      spanSingleton (𝓞 T)⁰ ((algebraMap K T a)^p) = J.val ^ (m*p) := by
    rw [← spanSingleton_pow, ← extSpan, ha, map_pow, pow_mul]
    rfl
  obtain ⟨h, k, a, ha⟩ := I.property
  have hj : Good p (m*p) J := by
    refine ⟨extAway h, ?_, _, eqn a ha⟩
    rw [← Units.val_inv_eq_inv_val]
    unfold J
    rw [← map_inv]
    change Away p (f (I.val⁻¹).val)
    rw [Units.val_inv_eq_inv_val]
    exact extAway k
  refine ⟨⟨J,hj⟩, rfl, ?_⟩
  rintro x ⟨b, hb, eb⟩
  exact ⟨_, by rw [pow_mul, hb, map_pow, ← IsScalarTower.algebraMap_apply K T L], eqn b eb⟩
end Extension

private theorem cover [IsAlgClosed L] (hm : 0 < m) (I : Index K p m) :
    ∃ x : L, Represents m x I.val := by
  obtain ⟨a, ha⟩ := I.property.2.2
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L a) hm
  exact ⟨x, a, hx, ha⟩

private theorem full [IsAlgClosed L] (hm : 0 < m) (C : Classes K p m) :
    ∃ (I : Index K p m) (x : L), cls I = C ∧ Represents m x I.val := by
  obtain ⟨I,h⟩ := C.property
  obtain ⟨x,hx⟩ := cover (L := L) hm I
  exact ⟨I,x,Subtype.ext h,hx⟩

private theorem layerNormal [Normal F L]
    (base : ∀ a : K, ∃ b : F, algebraMap F L b = algebraMap K L a) :
    Normal F (layer K F L p m) := by
  apply IntermediateField.normal_iff_forall_map_le.mpr
  intro g
  unfold layer
  rw [IntermediateField.adjoin_map]
  apply IntermediateField.adjoin.mono
  rintro _ ⟨x, ⟨I, a, ha, ea⟩, rfl⟩
  obtain ⟨b,hb⟩ := base a
  exact ⟨I,a,by rw [← map_pow, ha, ← hb, g.commutes],ea⟩

private theorem restriction (D U : IntermediateField F L) [Normal F D] [Normal F U]
    (i : D ≤ U) : ∃ r : AutF U →* AutF D, Function.Surjective r ∧
    ∀ g x, IntermediateField.inclusion i (r g x) = g (IntermediateField.inclusion i x) := by
  let : Algebra D U := (IntermediateField.inclusion i).toRingHom.toAlgebra
  let : IsScalarTower F D U := IsScalarTower.of_algebraMap_eq fun x =>
    ((IntermediateField.inclusion i).commutes x).symm
  exact ⟨AlgEquiv.restrictNormalHom D, AlgEquiv.restrictNormalHom_surjective U,
    fun g x => AlgEquiv.restrictNormal_commutes g D x⟩

private theorem nonzeroRep (hm : 0 < m) {x : L} {I : (FI K)ˣ}
    (hx : Represents m x I) : x ≠ 0 := by
  obtain ⟨a, ha, ea⟩ := hx
  have hn : a ≠ 0 := spanSingleton_ne_zero_iff.mp (ea.symm ▸ pow_ne_zero m I.ne_zero)
  rintro rfl
  rw [zero_pow hm.ne'] at ha
  exact (show algebraMap K L a ≠ 0 by simp [hn]) ha.symm

private theorem multiplyRep {I J : (FI K)ˣ} {x y : L}
    (hx : Represents m x I) (hy : Represents m y J) : Represents m (x*y) (I*J) := by
  obtain ⟨a,ha,ea⟩ := hx
  obtain ⟨b,hb,eb⟩ := hy
  refine ⟨a*b, by rw [mul_pow, ha, hb, map_mul], ?_⟩
  change _ = (I.val * J.val)^m
  rw [← spanSingleton_mul_spanSingleton, ea, eb, mul_pow]

section Symbols
variable (base : ∀ a : K, ∃ b : F, algebraMap F L b = algebraMap K L a)
  (units : ∀ z : L, UnitRoot K m z → ∃ b : F, algebraMap F L b = z)

include base in
private theorem isRoot (hm : 0 < m) (g : L ≃ₐ[F] L) {I : (FI K)ˣ} {x : L}
    (hx : Represents m x I) : (g x / x)^m = 1 := by
  have hn := pow_ne_zero m (nonzeroRep hm hx)
  obtain ⟨a, ha, _⟩ := hx
  obtain ⟨b,hb⟩ := base a
  rw [div_pow, ← map_pow, show g (x^m) = x^m by rw [ha, ← hb, g.commutes], div_self hn]

include base units in
private theorem independent (hm : 0 < m) (g : L ≃ₐ[F] L) {I J : Index K p m} {x y : L}
    (hx : Represents m x I.val) (hy : Represents m y J.val) (e : cls I = cls J) :
    g x / x = g y / y := by
  obtain ⟨c,hc,h⟩ := (classes hm x y I.val J.val hx hy).2.mp (congrArg Subtype.val e)
  obtain ⟨b,hb⟩ := units _ h
  obtain ⟨d,hd⟩ := base c
  have fix : g (x / y / algebraMap K L c) = x / y / algebraMap K L c := by
    rw [← hb, g.commutes]
  rw [map_div₀, ← hd, g.commutes, hd] at fix
  have hxy := (div_left_inj' (by simp [hc] : algebraMap K L c ≠ 0)).mp fix
  have hx0 := nonzeroRep hm hx
  have hy0 := nonzeroRep hm hy
  rw [map_div₀, div_eq_div_iff (show g y ≠ 0 by simp [hy0]) hy0] at hxy
  rw [div_eq_div_iff hx0 hy0, hxy, mul_comm]

include base units in
private theorem makePairs [Normal F L] [IsAlgClosed L] (hm : 0 < m)
    (U : IntermediateField F L) [Normal F U] (i : layer K F L p m ≤ U) :
    Pairs K p m U := by
  let D := layer K F L p m
  have nd : Normal F D := layerNormal base
  obtain ⟨r, sur, comm⟩ := restriction D U i
  let res : (L ≃ₐ[F] L) →* AutF D := AlgEquiv.restrictNormalHom D
  have onto : Function.Surjective res := AlgEquiv.restrictNormalHom_surjective L
  choose lift hlift using (show Function.Surjective res from onto)
  choose idx root hc hr using (full (L := L) (K := K) (p := p) hm)
  let Q : AutF D → Classes K p m → Mu L m :=
    fun h C => ⟨lift h (root C) / root C, isRoot base hm (lift h) (hr C)⟩
  have eval (h : AutF D) (I : Index K p m) (x : L) (hx : Represents m x I.val) (e : x ∈ D) :
      (Q h (cls I)).val = (h (⟨x,e⟩ : D) : L) / x := by
    have he : (h (⟨x,e⟩ : D) : L) = lift h x := by
      have z : (res (lift h) (⟨x,e⟩ : D) : L) = lift h x :=
        AlgEquiv.restrictNormalHom_apply D (lift h) ⟨x,e⟩
      rw [hlift] at z
      exact z
    rw [he]
    exact independent base units hm _ (hr (cls I)) hx (hc (cls I))
  have ev (g : L ≃ₐ[F] L) (I : Index K p m) (x : L) (hx : Represents m x I.val) :
      (Q (res g) (cls I)).val = g x / x := by
    have e : x ∈ D := IntermediateField.subset_adjoin F _ (show x ∈ radicals K L p m from ⟨I,hx⟩)
    rw [eval _ I x hx e]
    exact congrArg (fun z : L => z / x) (AlgEquiv.restrictNormalHom_apply D g ⟨x,e⟩)
  refine ⟨i, r, sur, comm, fun g I => Q (r g) (cls I), Q, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro I x hx
    have e : x ∈ D := IntermediateField.subset_adjoin F _ (show x ∈ radicals K L p m from ⟨I,hx⟩)
    refine ⟨e, ?_, fun h => eval h I x hx e⟩
    intro g
    rw [eval _ I x hx e]
    exact congrArg (fun z : U => (z : L) / x) (comm g ⟨x,e⟩)
  · intro a b C
    obtain ⟨g,rfl⟩ := onto a
    obtain ⟨h,rfl⟩ := onto b
    obtain ⟨I,x,rfl,hx⟩ := full (L := L) hm C
    rw [← map_mul, ev _ I x hx, ev _ I x hx, ev _ I x hx]
    have hx0 := nonzeroRep hm hx
    obtain ⟨b,hb⟩ := units (h x / x) ⟨1, by simpa using isRoot base hm h hx⟩
    have fix : g (h x / x) = h x / x := by rw [← hb, g.commutes]
    rw [map_div₀] at fix
    change g (h x) / x = g x / x * (h x / x)
    rw [← fix]
    have gx : g x ≠ 0 := by simp [hx0]
    field_simp
  · intro I J
    let H : Index K p m := ⟨_, productIndex I J⟩
    refine ⟨H, rfl, map_mul (ClassGroup.mk K) I.val J.val, ?_⟩
    intro h
    obtain ⟨g,rfl⟩ := onto h
    obtain ⟨x,hx⟩ := cover (L := L) hm I
    obtain ⟨y,hy⟩ := cover (L := L) hm J
    rw [ev _ H (x*y) (multiplyRep hx hy), ev _ I x hx, ev _ J y hy, map_mul, mul_div_mul_comm]
end Symbols

private theorem domainProof [IsAlgClosed L] (hm : 0 < m) : Domain K L p m := by
  constructor
  · intro x
    constructor
    · rintro ⟨I,a,ha,ea⟩
      have hn : a ≠ 0 := spanSingleton_ne_zero_iff.mp (ea.symm ▸ pow_ne_zero m I.val.ne_zero)
      exact ⟨a,I.val,hn,I.property.1,I.property.2.1,ea,ha⟩
    · rintro ⟨a,I,_,h,k,ea,ha⟩
      exact ⟨⟨I,h,k,a,ea⟩,a,ha,ea⟩
  · have pick (x : ↥(radicals K L p m)) : ∃ I : Index K p m, Represents m x.val I.val :=
      x.property
    choose q hq using pick
    refine ⟨q, ?_, hq, ?_, ?_⟩
    · intro I
      obtain ⟨x,hx⟩ := cover (L := L) hm I
      let z : ↥(radicals K L p m) := ⟨x,I,hx⟩
      refine ⟨z, Subtype.ext ((classes hm _ _ _ _ (hq z) hx).1.mpr ?_)⟩
      exact (classes hm _ _ _ _ hx hx).1.mp rfl
    · intro x y
      exact Subtype.ext_iff.trans (classes hm _ _ _ _ (hq x) (hq y)).1
    · intro x y
      exact Subtype.ext_iff.trans (classes hm _ _ _ _ (hq x) (hq y)).2

theorem OMA.solution : type_of% @OMA.S_mo_471689.main := by
  intro K L _ _ _ _ F T _ _ _ _ _ _ _ _ _ _ _ p n hp units
  let m := p ^ n
  have hm : 0 < m := pow_pos hp.pos _
  have below : ∀ a : T, ∃ b : F, algebraMap F L b = algebraMap T L a :=
    fun a => ⟨algebraMap T F a, (IsScalarTower.algebraMap_apply T F L a).symm⟩
  have base : ∀ a : K, ∃ b : F, algebraMap F L b = algebraMap K L a := by
    intro a
    rw [IsScalarTower.algebraMap_apply K T L]
    exact below _
  have step : radicals K L p m ⊆ radicals T L p (p^(n+1)) := by
    rw [pow_succ]
    rintro x ⟨I,hx⟩
    obtain ⟨J,_,hj⟩ := up (L := L) (T := T) I
    exact ⟨J,hj x hx⟩
  refine ⟨descend, classes hm, ?_, domainProof hm, domainProof (pow_pos hp.pos _), full hm, ?_, step, ?_⟩
  · intro I a ha
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L a) hm
    exact ⟨x,hx,a,hx,ha⟩
  · intro I
    refine ⟨?_, by rw [pow_succ]; exact up I⟩
    change (ClassGroup.mk K I.val)^m = 1
    rw [← map_pow, ClassGroup.mk_eq_one_iff, isPrincipal_iff]
    obtain ⟨a,ha⟩ := I.property.2.2
    exact ⟨a, by rw [Units.val_pow_eq_pow_val, ← ha]⟩
  · have nu : Normal F (layer T F L p (p^(n+1))) := layerNormal below
    exact makePairs base units hm _ (IntermediateField.adjoin.mono F _ _ step)
