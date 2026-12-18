import OMAStatements.S_mo_354378
import Mathlib

-- Problem: mo-354378
-- Upstream: https://mathoverflow.net/questions/354378
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P354378

open OMA.S_mo_354378

theorem mk_eq_zero_zero {k : Type} [CommRing k] {C : CochainComplex k} (z : cocycles C 0) :
    (Submodule.Quotient.mk z : Cohom C 0) = 0 ↔ z = 0 := by
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.mem_bot k

theorem mem_cob_succ {k : Type} [CommRing k] {C : CochainComplex k} {n : ℕ}
    (z : cocycles C (n + 1)) :
    z ∈ coboundaries C (n + 1) ↔ ∃ y, C.d n y = z.1 := by
  show z ∈ LinearMap.range (dToCocycles C n) ↔ _
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

theorem mk_eq_zero_succ {k : Type} [CommRing k] {C : CochainComplex k} {n : ℕ}
    (z : cocycles C (n + 1)) :
    (Submodule.Quotient.mk z : Cohom C (n + 1)) = 0 ↔ ∃ y, C.d n y = z.1 := by
  rw [Submodule.Quotient.mk_eq_zero, mem_cob_succ]

theorem cohomMap_mk {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D)
    (n : ℕ) (z : cocycles C n) :
    cohomMap f n (Submodule.Quotient.mk z) = Submodule.Quotient.mk (cocyclesMap f n z) := rfl

theorem cohom_subsingleton {k : Type} [CommRing k] {C : CochainComplex k} (n : ℕ)
    (h : Subsingleton (C.obj n).carrier) : Subsingleton (Cohom C n) := by
  constructor
  intro a b
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  have hxy : x = y := Subtype.ext (@Subsingleton.elim _ h _ _)
  rw [hxy]

def P {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D) (n : ℕ) :
    Submodule k (C.obj n).carrier :=
  (cocycles D n).comap (f.map n)

def toZ {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D) (n : ℕ) :
    P f n →ₗ[k] cocycles D n where
  toFun x := ⟨f.map n x.1, x.2⟩
  map_add' x y := by apply Subtype.ext; exact map_add (f.map n) x.1 y.1
  map_smul' c x := by apply Subtype.ext; exact map_smul (f.map n) c x.1

def gP {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D) (n : ℕ) :
    P f n →ₗ[k] Cohom D n :=
  (coboundaries D n).mkQ ∘ₗ toZ f n

theorem gP_apply {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D)
    (n : ℕ) (p : P f n) : gP f n p = Submodule.Quotient.mk (toZ f n p) := rfl

def dK {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D) (n : ℕ) :
    P f n →ₗ[k] cocycles (relComplex f) (n + 1) where
  toFun x := ⟨⟨C.d n x.1, by
      change f.map (n + 1) (C.d n x.1) = 0
      rw [f.comm n x.1]
      exact x.2⟩, by
      change (relComplex f).d (n + 1) _ = 0
      apply Subtype.ext
      exact C.d_comp_d n x.1⟩
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_add (C.d n) x.1 y.1
  map_smul' c x := by
    apply Subtype.ext
    apply Subtype.ext
    exact map_smul (C.d n) c x.1

def phi {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D) (n : ℕ) :
    P f n →ₗ[k] Cohom (relComplex f) (n + 1) :=
  (coboundaries (relComplex f) (n + 1)).mkQ ∘ₗ dK f n

theorem phi_apply {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D)
    (n : ℕ) (p : P f n) : phi f n p = Submodule.Quotient.mk (dK f n p) := rfl

theorem ker_le {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D)
    (hf : ∀ n, Function.Surjective (f.map n)) (n : ℕ) :
    LinearMap.ker (gP f n) ≤ LinearMap.ker (phi f n) := by
  intro p hp
  rw [LinearMap.mem_ker] at hp ⊢
  rw [gP_apply] at hp
  rw [phi_apply, mk_eq_zero_succ]
  cases n with
  | zero =>
    rw [mk_eq_zero_zero] at hp
    have h0 : f.map 0 p.1 = 0 := congrArg Subtype.val hp
    exact ⟨⟨p.1, h0⟩, rfl⟩
  | succ m =>
    rw [mk_eq_zero_succ] at hp
    obtain ⟨y, hy⟩ := hp
    obtain ⟨w, rfl⟩ := hf m y
    have hk : f.map (m + 1) (p.1 - C.d m w) = 0 := by
      rw [map_sub, f.comm]
      exact sub_eq_zero.mpr hy.symm
    refine ⟨⟨p.1 - C.d m w, hk⟩, ?_⟩
    apply Subtype.ext
    change C.d (m + 1) (p.1 - C.d m w) = C.d (m + 1) p.1
    rw [map_sub, C.d_comp_d, sub_zero]

theorem gP_surj {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D)
    (hf : ∀ n, Function.Surjective (f.map n)) (n : ℕ) : Function.Surjective (gP f n) := by
  intro c
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨x, hx⟩ := hf n z.1
  have hxP : x ∈ P f n := by
    change D.d n (f.map n x) = 0
    rw [hx]
    exact z.2
  refine ⟨⟨x, hxP⟩, ?_⟩
  rw [gP_apply]
  congr 1
  exact Subtype.ext hx

theorem phi_eq {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D)
    (hf : ∀ n, Function.Surjective (f.map n)) (n : ℕ) (p p' : P f n)
    (h : gP f n p = gP f n p') : phi f n p = phi f n p' := by
  have h1 : p - p' ∈ LinearMap.ker (gP f n) := by
    rw [LinearMap.mem_ker, map_sub, h, sub_self]
  have h2 := ker_le f hf n h1
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h2
  exact h2

noncomputable def delta {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D)
    (hf : ∀ n, Function.Surjective (f.map n)) (n : ℕ) :
    Cohom D n →ₗ[k] Cohom (relComplex f) (n + 1) where
  toFun c := phi f n (Function.surjInv (gP_surj f hf n) c)
  map_add' a b := by
    refine (phi_eq f hf n _ _ ?_).trans (map_add (phi f n) _ _)
    rw [map_add, Function.surjInv_eq (gP_surj f hf n), Function.surjInv_eq (gP_surj f hf n),
      Function.surjInv_eq (gP_surj f hf n)]
  map_smul' c a := by
    refine (phi_eq f hf n _ _ ?_).trans (map_smul (phi f n) c _)
    rw [map_smul, Function.surjInv_eq (gP_surj f hf n), Function.surjInv_eq (gP_surj f hf n)]

theorem delta_gP {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D)
    (hf : ∀ n, Function.Surjective (f.map n)) (n : ℕ) (p : P f n) :
    delta f hf n (gP f n p) = phi f n p := by
  show phi f n (Function.surjInv (gP_surj f hf n) (gP f n p)) = phi f n p
  exact phi_eq f hf n _ _ (Function.surjInv_eq (gP_surj f hf n) _)

theorem inj0 {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D) :
    Function.Injective (cohomMap (relIncl f) 0) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [cohomMap_mk, mk_eq_zero_zero] at hc
  rw [mk_eq_zero_zero]
  have h1 := congrArg Subtype.val hc
  apply Subtype.ext
  apply Subtype.ext
  exact h1

theorem exact_mid {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D)
    (hf : ∀ n, Function.Surjective (f.map n)) (n : ℕ) :
    LinearMap.ker (cohomMap f n) = LinearMap.range (cohomMap (relIncl f) n) := by
  ext c
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [cohomMap_mk] at h
    cases n with
    | zero =>
      rw [mk_eq_zero_zero] at h
      have hz : f.map 0 z.1 = 0 := congrArg Subtype.val h
      refine ⟨Submodule.Quotient.mk ⟨⟨z.1, hz⟩, ?_⟩, ?_⟩
      · change (relComplex f).d 0 _ = 0
        apply Subtype.ext
        exact z.2
      · rfl
    | succ m =>
      rw [mk_eq_zero_succ] at h
      obtain ⟨y, hy⟩ := h
      obtain ⟨w, rfl⟩ := hf m y
      have hk : f.map (m + 1) (z.1 - C.d m w) = 0 := by
        rw [map_sub, f.comm]
        exact sub_eq_zero.mpr hy.symm
      refine ⟨Submodule.Quotient.mk ⟨⟨z.1 - C.d m w, hk⟩, ?_⟩, ?_⟩
      · change (relComplex f).d (m + 1) _ = 0
        apply Subtype.ext
        change C.d (m + 1) (z.1 - C.d m w) = 0
        rw [map_sub, C.d_comp_d, sub_zero]
        exact z.2
      · rw [cohomMap_mk, Submodule.Quotient.eq, mem_cob_succ]
        refine ⟨-w, ?_⟩
        change C.d m (-w) = (z.1 - C.d m w) - z.1
        rw [map_neg]
        abel
  · rintro ⟨c', hc'⟩
    rw [← hc']
    obtain ⟨z', rfl⟩ := Submodule.Quotient.mk_surjective _ c'
    rw [cohomMap_mk, cohomMap_mk]
    have h0 : cocyclesMap f n (cocyclesMap (relIncl f) n z') = 0 :=
      Subtype.ext (LinearMap.mem_ker.mp z'.1.2)
    rw [h0, Submodule.Quotient.mk_zero]

theorem exact_delta1 {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D)
    (hf : ∀ n, Function.Surjective (f.map n)) (n : ℕ) :
    LinearMap.ker (delta f hf n) = LinearMap.range (cohomMap f n) := by
  ext c
  obtain ⟨p, rfl⟩ := gP_surj f hf n c
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    rw [delta_gP, phi_apply, mk_eq_zero_succ] at h
    obtain ⟨y, hy⟩ := h
    have hcz : C.d n (p.1 - y.1) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val hy).symm
    refine ⟨Submodule.Quotient.mk ⟨p.1 - y.1, hcz⟩, ?_⟩
    rw [cohomMap_mk, gP_apply]
    congr 1
    apply Subtype.ext
    change f.map n (p.1 - y.1) = f.map n p.1
    rw [map_sub, LinearMap.mem_ker.mp y.2, sub_zero]
  · rintro ⟨c', hc'⟩
    rw [← hc']
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c'
    have hzP : z.1 ∈ P f n := (cocyclesMap f n z).2
    have he : cohomMap f n (Submodule.Quotient.mk z) = gP f n ⟨z.1, hzP⟩ := rfl
    rw [he, delta_gP, phi_apply]
    have h0 : dK f n ⟨z.1, hzP⟩ = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      exact z.2
    rw [h0, Submodule.Quotient.mk_zero]

theorem exact_delta2 {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D)
    (hf : ∀ n, Function.Surjective (f.map n)) (n : ℕ) :
    LinearMap.ker (cohomMap (relIncl f) (n + 1)) = LinearMap.range (delta f hf n) := by
  ext c
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    rw [cohomMap_mk, mk_eq_zero_succ] at h
    obtain ⟨y, hy⟩ := h
    have hyP : y ∈ P f n := by
      change D.d n (f.map n y) = 0
      rw [← f.comm, hy]
      exact LinearMap.mem_ker.mp z.1.2
    refine ⟨gP f n ⟨y, hyP⟩, ?_⟩
    rw [delta_gP, phi_apply]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    exact hy
  · rintro ⟨c', rfl⟩
    obtain ⟨p, rfl⟩ := gP_surj f hf n c'
    rw [delta_gP, phi_apply, cohomMap_mk, mk_eq_zero_succ]
    exact ⟨p.1, rfl⟩

theorem fib_lift {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D)
    (m : ℕ) (w : (C.obj m).carrier) :
    ∃ y : ((mappingFiber f).obj m).carrier,
      (mappingFiber f).d m y =
        ((C.d m w, f.map m w) : (C.obj (m + 1)).carrier × (D.obj m).carrier) := by
  cases m with
  | zero => exact ⟨w, rfl⟩
  | succ m' =>
    refine ⟨(w, 0), ?_⟩
    apply Prod.ext
    · rfl
    · change f.map (m' + 1) w - D.d m' 0 = f.map (m' + 1) w
      rw [map_zero, sub_zero]

theorem fib_inj_helper {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D)
    (hf : ∀ n, Function.Surjective (f.map n)) (m : ℕ)
    (y : ((mappingFiber f).obj m).carrier)
    (hy : ((mappingFiber f).d m y : (C.obj (m + 1)).carrier × (D.obj m).carrier).2 = 0) :
    ∃ w : ((relComplex f).obj m).carrier,
      C.d m w.1 = ((mappingFiber f).d m y : (C.obj (m + 1)).carrier × (D.obj m).carrier).1 := by
  cases m with
  | zero => exact ⟨⟨y, hy⟩, rfl⟩
  | succ m' =>
    obtain ⟨v, hv⟩ := hf m' y.2
    have hk : f.map (m' + 1) (y.1 - C.d m' v) = 0 := by
      have h2 : f.map (m' + 1) y.1 - D.d m' y.2 = 0 := hy
      rw [map_sub, f.comm, hv]
      exact h2
    refine ⟨⟨y.1 - C.d m' v, hk⟩, ?_⟩
    change C.d (m' + 1) (y.1 - C.d m' v) = C.d (m' + 1) y.1
    rw [map_sub, C.d_comp_d, sub_zero]

theorem fib_bij {k : Type} [CommRing k] {C D : CochainComplex k} (f : CochainMap C D)
    (hf : ∀ n, Function.Surjective (f.map n)) (n : ℕ) :
    Function.Bijective (cohomMap (fiberIncl f) n) := by
  cases n with
  | zero =>
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rw [cohomMap_mk, mk_eq_zero_zero] at hc
      rw [mk_eq_zero_zero]
      have h1 := congrArg Subtype.val hc
      apply Subtype.ext
      apply Subtype.ext
      exact h1
    · intro c
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      have hz : ((C.d 0 z.1, f.map 0 z.1) : (C.obj 1).carrier × (D.obj 0).carrier) = 0 :=
        LinearMap.mem_ker.mp z.2
      refine ⟨Submodule.Quotient.mk ⟨⟨z.1, congrArg Prod.snd hz⟩, ?_⟩, rfl⟩
      change (relComplex f).d 0 _ = 0
      apply Subtype.ext
      exact congrArg Prod.fst hz
  | succ m =>
    constructor
    · rw [injective_iff_map_eq_zero]
      intro c hc
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      rw [cohomMap_mk, mk_eq_zero_succ] at hc
      obtain ⟨y, hy⟩ := hc
      have hy' : ((mappingFiber f).d m y : (C.obj (m + 1)).carrier × (D.obj m).carrier) =
          (z.1.1, 0) := hy
      obtain ⟨w, hw⟩ := fib_inj_helper f hf m y (congrArg Prod.snd hy')
      rw [mk_eq_zero_succ]
      exact ⟨w, Subtype.ext (hw.trans (congrArg Prod.fst hy'))⟩
    · intro c
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      have hz : ((C.d (m + 1) z.1.1, f.map (m + 1) z.1.1 - D.d m z.1.2) :
          (C.obj (m + 2)).carrier × (D.obj (m + 1)).carrier) = 0 :=
        LinearMap.mem_ker.mp z.2
      obtain ⟨w, hw⟩ := hf m z.1.2
      have hk : f.map (m + 1) (z.1.1 - C.d m w) = 0 := by
        rw [map_sub, f.comm, hw]
        exact congrArg Prod.snd hz
      have hd : C.d (m + 1) (z.1.1 - C.d m w) = 0 := by
        rw [map_sub, C.d_comp_d, sub_zero]
        exact congrArg Prod.fst hz
      refine ⟨Submodule.Quotient.mk ⟨⟨z.1.1 - C.d m w, hk⟩, ?_⟩, ?_⟩
      · change (relComplex f).d (m + 1) _ = 0
        apply Subtype.ext
        exact hd
      · rw [cohomMap_mk, Submodule.Quotient.eq, mem_cob_succ]
        obtain ⟨y, hy⟩ := fib_lift f m (-w)
        refine ⟨y, ?_⟩
        rw [hy]
        apply Prod.ext
        · change C.d m (-w) = (z.1.1 - C.d m w) - z.1.1
          rw [map_neg]
          abel
        · change f.map m (-w) = 0 - z.1.2
          rw [map_neg, hw, zero_sub]

end OMA.P354378

open OMA.S_mo_354378 in
theorem OMA.solution : type_of% @OMA.S_mo_354378.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k A _ _ _ I ΩA ΩQ q
    refine ⟨fun n => ⟨?_, q.surj n, ?_⟩, ?_, ?_, ?_⟩
    · intro a b h
      exact Subtype.ext h
    · show LinearMap.range (LinearMap.ker _).subtype = _
      exact Submodule.range_subtype _
    · intro a
      have h := q.deg0_mk a
      constructor
      · intro ha
        have ha' : q.toCochainMap.map 0 a = 0 := ha
        rw [h] at ha'
        exact Ideal.Quotient.eq_zero_iff_mem.mp ha'
      · intro ha
        show q.toCochainMap.map 0 a = 0
        rw [h]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    · simpa using ΩA.leibniz 1 1
    · intro a b ha ha' hb'
      refine ⟨I.mul_mem_right b ha, ?_⟩
      rw [ΩA.leibniz, ha', hb', smul_zero, smul_zero, add_zero]
  · intro k A _ _ _ I ΩA ΩQ q
    exact ⟨OMA.P354378.delta q.toCochainMap q.surj, OMA.P354378.inj0 q.toCochainMap,
      fun n => ⟨OMA.P354378.exact_mid _ q.surj n, OMA.P354378.exact_delta1 _ q.surj n,
        OMA.P354378.exact_delta2 _ q.surj n⟩⟩
  · intro k A _ _ _ I ΩA ΩQ q n
    exact OMA.P354378.fib_bij _ q.surj n
  · intro k A _ _ _ I ΩA ΩQ q
    constructor
    · intro hQ n
      constructor
      · cases n with
        | zero => exact OMA.P354378.inj0 _
        | succ m =>
          rw [injective_iff_map_eq_zero]
          intro c hc
          have hc' : c ∈ LinearMap.ker (cohomMap (relIncl q.toCochainMap) (m + 1)) := hc
          rw [OMA.P354378.exact_delta2 _ q.surj m] at hc'
          obtain ⟨d, rfl⟩ := hc'
          have hs := OMA.P354378.cohom_subsingleton m (hQ m)
          rw [@Subsingleton.elim _ hs d 0, map_zero]
      · intro c
        have hs := OMA.P354378.cohom_subsingleton n (hQ n)
        have hc : c ∈ LinearMap.ker (cohomMap q.toCochainMap n) := by
          rw [LinearMap.mem_ker]
          exact @Subsingleton.elim _ hs _ _
        rw [OMA.P354378.exact_mid _ q.surj n] at hc
        exact LinearMap.mem_range.mp hc
    · intro hinj n
      have hK : ∀ m, Subsingleton ((relComplex q.toCochainMap).obj m).carrier := fun m =>
        ⟨fun a b => Subtype.ext (hinj m
          ((LinearMap.mem_ker.mp a.2).trans (LinearMap.mem_ker.mp b.2).symm))⟩
      refine ⟨OMA.P354378.cohom_subsingleton n (hK n), ?_, ?_⟩
      · rw [injective_iff_map_eq_zero]
        intro c hc
        have hc' : c ∈ LinearMap.ker (cohomMap q.toCochainMap n) := hc
        rw [OMA.P354378.exact_mid _ q.surj n] at hc'
        obtain ⟨d, rfl⟩ := hc'
        have hs := OMA.P354378.cohom_subsingleton n (hK n)
        rw [@Subsingleton.elim _ hs d 0, map_zero]
      · intro c
        have hs := OMA.P354378.cohom_subsingleton (n + 1) (hK (n + 1))
        have hc : c ∈ LinearMap.ker (OMA.P354378.delta q.toCochainMap q.surj n) := by
          rw [LinearMap.mem_ker]
          exact @Subsingleton.elim _ hs _ _
        rw [OMA.P354378.exact_delta1 _ q.surj n] at hc
        exact LinearMap.mem_range.mp hc
