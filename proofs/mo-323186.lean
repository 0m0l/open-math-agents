import OMAStatements.S_mo_323186

open Polynomial

universe u

namespace Cone323186

noncomputable def quad {T : Type*} [CommRing T] (a : T) : Polynomial T :=
  X ^ 2 - C a

abbrev Root {T : Type*} [CommRing T] (a : T) := AdjoinRoot (quad a)

lemma monic_quad {T : Type*} [CommRing T] (a : T) : (quad a).Monic := by
  exact Polynomial.monic_X_pow_sub_C a (by decide)

lemma deg_quad {T : Type*} [CommRing T] [Nontrivial T] (a : T) :
    (quad a).natDegree = 2 := by
  exact Polynomial.natDegree_X_pow_sub_C

lemma sq_root {T : Type*} [CommRing T] (a : T) :
    (AdjoinRoot.root (quad a)) ^ 2 = algebraMap T (Root a) a := by
  have h := AdjoinRoot.eval₂_root (quad a)
  change Polynomial.eval₂ (algebraMap T (Root a)) (AdjoinRoot.root (quad a))
    (X ^ 2 - C a) = 0 at h
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  exact sub_eq_zero.mp h

noncomputable def liftRoot {T V : Type*} [CommRing T] [CommRing V]
    {a : T} (f : T →+* V) (b : V) (h : b ^ 2 = f a) : Root a →+* V :=
  AdjoinRoot.lift f b (by simpa [quad] using sub_eq_zero.mpr h)

@[simp] lemma liftRoot_root {T V : Type*} [CommRing T] [CommRing V] {a : T}
    (f : T →+* V) (b : V) (h : b ^ 2 = f a) :
    liftRoot f b h (AdjoinRoot.root (quad a)) = b := by
  simp [liftRoot]

@[simp] lemma liftRoot_algebraMap {T V : Type*} [CommRing T] [CommRing V] {a : T}
    (f : T →+* V) (b : V) (h : b ^ 2 = f a) (c : T) :
    liftRoot f b h (algebraMap T (Root a) c) = f c := by
  simp [liftRoot]

@[simp] lemma liftRoot_of {T V : Type*} [CommRing T] [CommRing V] {a : T}
    (f : T →+* V) (b : V) (h : b ^ 2 = f a) (c : T) :
    liftRoot f b h (AdjoinRoot.of (quad a) c) = f c :=
  liftRoot_algebraMap f b h c

abbrev K := ULift.{u} ℚ
def R := Polynomial (Polynomial K.{u})

noncomputable instance : CommRing R.{u} :=
  inferInstanceAs (CommRing (Polynomial (Polynomial K.{u})))

instance : IsDomain R.{u} :=
  inferInstanceAs (IsDomain (Polynomial (Polynomial K.{u})))
noncomputable def x : R.{u} := X
noncomputable def y : R.{u} := C X
abbrev A := Root (x.{u}*y.{u})
abbrev P := Root x.{u}
abbrev B := Root (AdjoinRoot.of (quad x.{u}) y.{u})

noncomputable def z : A.{u} := AdjoinRoot.root _
noncomputable def s : B.{u} := algebraMap P.{u} B.{u} (AdjoinRoot.root (quad x))
noncomputable def t : B.{u} := AdjoinRoot.root _

lemma s_sq : s.{u} ^ 2 = algebraMap R B x := by
  change (algebraMap P B (AdjoinRoot.root (quad x))) ^ 2 = _
  rw [← map_pow, sq_root, ← IsScalarTower.algebraMap_apply]

lemma t_sq : t.{u} ^ 2 = algebraMap R B y := by
  rw [t, sq_root]
  exact (IsScalarTower.algebraMap_apply R.{u} P.{u} B.{u} y).symm

lemma st_sq : (s.{u} * t)^2 = algebraMap R B (x*y) := by
  rw [mul_pow, s_sq, t_sq, map_mul]

noncomputable def ab : A.{u} →+* B.{u} :=
  liftRoot (algebraMap R B) (s*t) st_sq

noncomputable instance : Algebra A.{u} B.{u} := ab.toAlgebra

instance : IsScalarTower R.{u} A.{u} B.{u} := IsScalarTower.of_algebraMap_eq fun r =>
  (liftRoot_algebraMap (algebraMap R B) (s*t) st_sq r).symm

lemma z_ab : algebraMap A.{u} B.{u} z = s*t := liftRoot_root _ _ st_sq

noncomputable instance rootFree {T : Type*} [CommRing T] (a : T) :
    Module.Free T (Root a) := (monic_quad a).free_adjoinRoot

instance rootFinite {T : Type*} [CommRing T] (a : T) : Module.Finite T (Root a) :=
  Module.Finite.of_basis (AdjoinRoot.powerBasis' (monic_quad a)).basis

instance : Module.Finite R.{u} B.{u} := Module.Finite.trans P.{u} B.{u}

instance : Module.Finite A.{u} B.{u} := Module.Finite.of_restrictScalars_finite R.{u} A.{u} B.{u}

instance : Module.Flat R.{u} B.{u} := Module.Flat.trans R.{u} P.{u} B.{u}

end Cone323186

namespace Cone323186

lemma flatPair {T M : Type*} [CommRing T] [AddCommGroup M] [Module T M] [Module.Flat T M]
    (a b : T) (v w : M) (h : a • v + b • w = 0) :
    ∃ (n : ℕ) (p q : Fin n → T) (r : Fin n → M),
      (v = ∑ j, p j • r j) ∧ (w = ∑ j, q j • r j) ∧
        ∀ j, a * p j + b * q j = 0 := by
  let f : Fin 2 → T := ![a, b]
  let g : Fin 2 → M := ![v, w]
  have h₀ : ∑ j, f j • g j = 0 := by simpa [f, g, Fin.sum_univ_two] using h
  have hh := Module.Flat.iff_forall_isTrivialRelation.mp (inferInstance : Module.Flat T M) h₀
  obtain ⟨n, c, r, hc, hr⟩ := hh
  refine ⟨n, fun j => c 0 j, fun j => c 1 j, r, ?_, ?_, ?_⟩
  · simpa [g] using hc 0
  · simpa [g] using hc 1
  · intro j
    simpa [f, Fin.sum_univ_two, smul_eq_mul] using hr j

noncomputable def vertex : R.{u} →+* K.{u} :=
  (Polynomial.evalRingHom (0 : K)).comp (Polynomial.evalRingHom (0 : Polynomial K))

@[simp] lemma vertex_x : vertex.{u} x = 0 := by
  change Polynomial.eval (0 : K.{u}) (Polynomial.eval (0 : Polynomial K.{u}) X) = 0
  simp

@[simp] lemma vertex_y : vertex.{u} y = 0 := by
  change Polynomial.eval (0 : K.{u})
    (Polynomial.eval (0 : Polynomial K.{u}) (C X)) = 0
  simp

abbrev D := TrivSqZeroExt K.{u} K.{u}

noncomputable def epsilon : D.{u} := ⟨0, 1⟩

@[simp] lemma epsilon_sq : epsilon.{u} ^ 2 = 0 := by
  rw [pow_two]
  apply TrivSqZeroExt.ext
  · change (0 : K.{u}) * 0 = 0
    simp
  · rw [TrivSqZeroExt.snd_mul]
    simp [epsilon]

noncomputable def aVertex : A.{u} →+* D.{u} :=
  liftRoot ((algebraMap K.{u} D.{u}).comp vertex) epsilon (by simp [RingHom.comp_apply])

noncomputable def pVertex : P.{u} →+* D.{u} :=
  liftRoot ((algebraMap K.{u} D.{u}).comp vertex) epsilon (by simp [RingHom.comp_apply])

noncomputable def bVertex : B.{u} →+* D.{u} :=
  liftRoot pVertex 0 (by
    change (0 : D.{u}) ^ 2 = pVertex (algebraMap R.{u} P.{u} y)
    simp [pVertex])

@[simp] lemma aVertex_z : aVertex.{u} z = epsilon := by
  change aVertex (AdjoinRoot.root (quad (x*y))) = _
  simp [aVertex]

@[simp] lemma bVertex_s : bVertex.{u} s = epsilon := by simp [bVertex, pVertex, s]

@[simp] lemma bVertex_t : bVertex.{u} t = 0 := by simp [bVertex, t]

lemma cross : algebraMap A B z * s = algebraMap R B x * t := by
  rw [z_ab, ← s_sq]
  ring

lemma notFlat : ¬ Module.Flat A.{u} B.{u} := by
  intro h
  have : Module.Flat A.{u} B.{u} := h
  have hr : z • s + (-(algebraMap R.{u} A.{u} x)) • t = 0 := by
    simp only [Algebra.smul_def, map_neg, ← IsScalarTower.algebraMap_apply R A B]
    rw [cross]
    ring
  obtain ⟨n, p, q, r, hs, _, hrel⟩ := flatPair z (-(algebraMap R.{u} A.{u} x)) s t hr
  have vanish (j : Fin n) : bVertex (algebraMap A B (p j)) = 0 := by
    have hh := congrArg aVertex (hrel j)
    have hε : epsilon * aVertex (p j) = 0 := by
      simpa [aVertex, z] using hh
    have hfst : (aVertex (p j)).fst = 0 := by
      have h := congrArg TrivSqZeroExt.snd hε
      first
      | change (0 : K.{u}) * (aVertex (p j)).snd + (aVertex (p j)).fst * 1 = 0 at h
      | change (0 : K.{u}) * (aVertex (p j)).snd + 1 * (aVertex (p j)).fst = 0 at h
      simpa using h
    have hcmp : bVertex.comp ab =
        (algebraMap K D).comp (((TrivSqZeroExt.fstHom K.{u} K.{u} K.{u}).toRingHom).comp aVertex) := by
      apply AdjoinRoot.ringHom_ext
      · apply RingHom.ext
        intro v
        change bVertex (algebraMap A.{u} B.{u} (algebraMap R.{u} A.{u} v)) =
          algebraMap K.{u} D.{u} (aVertex (algebraMap R.{u} A.{u} v)).fst
        rw [← IsScalarTower.algebraMap_apply R.{u} A.{u} B.{u},
          IsScalarTower.algebraMap_apply R.{u} P.{u} B.{u}]
        simp [bVertex, pVertex, aVertex] <;> rfl
      · change bVertex (algebraMap A.{u} B.{u} z) = algebraMap K.{u} D.{u} (aVertex z).fst
        rw [z_ab, map_mul, bVertex_s, bVertex_t, aVertex_z]
        rw [show (epsilon : D.{u}).fst = 0 from rfl, map_zero, mul_zero]
    change (bVertex.comp ab) (p j) = 0
    rw [hcmp]
    simp [hfst]
  have hh := congrArg bVertex hs
  have hzero : (epsilon : D.{u}) = 0 := by
    rw [map_sum] at hh
    simpa only [bVertex_s, Algebra.smul_def, map_mul, vanish, zero_mul, Finset.sum_const_zero] using hh
  exact one_ne_zero (congrArg TrivSqZeroExt.snd hzero)

end Cone323186

namespace Cone323186

lemma x_ne : x.{u} ≠ 0 := Polynomial.X_ne_zero

lemma y_ne : y.{u} ≠ 0 := by
  exact Polynomial.C_ne_zero.mpr Polynomial.X_ne_zero

lemma cancel_y_div (n m : ℕ) {a : R.{u}} (h : x^n ∣ y^m * a) : x^n ∣ a := by
  let b : Polynomial (Polynomial K.{u}) := a
  have hh : X^n ∣ (C (X : Polynomial K.{u}))^m * b := h
  suffices X^n ∣ b from this
  rw [← map_pow] at hh
  rw [Polynomial.X_pow_dvd_iff] at hh ⊢
  intro i hi
  have he := hh i hi
  rw [Polynomial.coeff_C_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ Polynomial.X_ne_zero)

lemma smul_injective {T S : Type*} [CommRing T] [IsDomain T] [CommRing S] [Algebra T S]
    [Module.Flat T S] (d : T) (hd : d ≠ 0) :
    Function.Injective fun s : S => algebraMap T S d * s := by
  intro a b hab
  have h : d • (a - b) + (0 : T) • (0 : S) = 0 := by
    simpa [Algebra.smul_def, mul_sub, sub_eq_zero] using hab
  obtain ⟨n, p, q, r, hsub, _, hrel⟩ := flatPair d (0 : T) (a-b) (0 : S) h
  have hp (j : Fin n) : p j = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hd
    simpa using hrel j
  exact sub_eq_zero.mp (by simpa [hp] using hsub)

lemma flat_cross {S : Type*} [CommRing S] [Algebra R.{u} S] [Module.Flat R.{u} S]
    (n m : ℕ) (a b : S)
    (h : algebraMap R.{u} S (y^m) * a = algebraMap R.{u} S (x^n) * b) :
    ∃ c : S, a = algebraMap R.{u} S (x^n) * c ∧ b = algebraMap R.{u} S (y^m) * c := by
  have hh : y.{u}^m • a + (-(x.{u}^n)) • b = 0 := by
    simp only [Algebra.smul_def, map_neg, neg_mul, ← sub_eq_add_neg, sub_eq_zero]
    exact h
  obtain ⟨k, p, q, r, ha, _, hrel⟩ := flatPair (y^m) (-(x^n)) a b hh
  have hp (j : Fin k) : x^n ∣ p j := by
    apply cancel_y_div n m
    refine ⟨q j, ?_⟩
    simpa only [neg_mul, ← sub_eq_add_neg, sub_eq_zero] using hrel j
  choose v hv using hp
  let c : S := ∑ j, v j • r j
  have hc : a = algebraMap R.{u} S (x^n) * c := by
    rw [ha]
    simp only [c, Algebra.smul_def, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hv j, map_mul, mul_assoc]
  refine ⟨c, hc, ?_⟩
  apply smul_injective (S := S) (x^n) (pow_ne_zero n x_ne)
  change algebraMap R.{u} S (x^n) * b =
    algebraMap R.{u} S (x^n) * (algebraMap R.{u} S (y^m) * c)
  rw [← h, hc]
  ring

end Cone323186

namespace Cone323186

noncomputable def liftB {V : Type*} [CommRing V] (f : R.{u} →+* V) (b c : V)
    (hb : b ^ 2 = f x) (hc : c ^ 2 = f y) : B.{u} →+* V :=
  liftRoot (liftRoot f b hb) c (by simpa using hc)

@[simp] lemma liftB_s {V : Type*} [CommRing V] (f : R.{u} →+* V)
    (b c : V) (hb : b ^ 2 = f x) (hc : c ^ 2 = f y) :
    liftB f b c hb hc s = b := by simp [liftB, s]

@[simp] lemma liftB_t {V : Type*} [CommRing V] (f : R.{u} →+* V)
    (b c : V) (hb : b ^ 2 = f x) (hc : c ^ 2 = f y) :
    liftB f b c hb hc t = c := by simp [liftB, t]

@[simp] lemma liftB_map {V : Type*} [CommRing V] (f : R.{u} →+* V)
    (b c : V) (hb : b ^ 2 = f x) (hc : c ^ 2 = f y) (r : R.{u}) :
    liftB f b c hb hc (algebraMap R B r) = f r := by
  rw [IsScalarTower.algebraMap_apply R P B]
  simp [liftB]

noncomputable def axis : Bool → R.{u}
  | false => x
  | true => y

noncomputable def sheet : Bool → B.{u}
  | false => s
  | true => t

lemma axes_mul (i : Bool) : axis.{u} i * axis (!i) = x*y := by
  cases i <;> simp [axis, mul_comm]

lemma sheets_mul (i : Bool) : sheet.{u} i * sheet (!i) = algebraMap A B z := by
  cases i <;> simp [sheet, z_ab, mul_comm]

lemma sheet_sq (i : Bool) : sheet.{u} i ^ 2 = algebraMap R B (axis i) := by
  cases i <;> simp [axis, sheet, s_sq, t_sq]

noncomputable def liftSheets {V : Type*} [CommRing V] (i : Bool) (f : R.{u} →+* V)
    (b c : V) (hb : b ^ 2 = f (axis i)) (hc : c ^ 2 = f (axis (!i))) : B.{u} →+* V :=
  match i with
  | false => liftB f b c hb hc
  | true => liftB f c b hc hb

@[simp] lemma liftSheets_left {V : Type*} [CommRing V] (i : Bool) (f : R.{u} →+* V)
    (b c : V) (hb : b ^ 2 = f (axis i)) (hc : c ^ 2 = f (axis (!i))) :
    liftSheets i f b c hb hc (sheet i) = b := by
  cases i
  · exact liftB_s f b c hb hc
  · exact liftB_t f c b hc hb

@[simp] lemma liftSheets_right {V : Type*} [CommRing V] (i : Bool) (f : R.{u} →+* V)
    (b c : V) (hb : b ^ 2 = f (axis i)) (hc : c ^ 2 = f (axis (!i))) :
    liftSheets i f b c hb hc (sheet (!i)) = c := by
  cases i
  · exact liftB_t f b c hb hc
  · exact liftB_s f c b hc hb

@[simp] lemma liftSheets_map {V : Type*} [CommRing V] (i : Bool) (f : R.{u} →+* V)
    (b c : V) (hb : b ^ 2 = f (axis i)) (hc : c ^ 2 = f (axis (!i))) (r : R.{u}) :
    liftSheets i f b c hb hc (algebraMap R B r) = f r := by
  cases i
  · exact liftB_map f b c hb hc r
  · exact liftB_map f c b hc hb r

noncomputable def baseCoord (i : Bool) : A.{u} := algebraMap R.{u} A.{u} (axis i)
abbrev LA (i : Bool) := Localization.Away (baseCoord.{u} i)
abbrev LB (i : Bool) := Localization.Away (ab.{u} (baseCoord i))

noncomputable def chartMap (i : Bool) : LA.{u} i →+* LB.{u} i :=
  IsLocalization.Away.lift (baseCoord i)
    (g := (algebraMap B.{u} (LB i)).comp ab)
    (IsLocalization.Away.algebraMap_isUnit (ab (baseCoord i)))

lemma chartMap_apply (i : Bool) (a : A.{u}) :
    chartMap i (algebraMap A (LA i) a) = algebraMap B (LB i) (ab a) := by
  exact IsLocalization.Away.lift_eq _ _ _

noncomputable def qCoord (i : Bool) : LA.{u} i := algebraMap A (LA i) (baseCoord i)

abbrev Q (i : Bool) := Root (qCoord.{u} i)

noncomputable def qRoot (i : Bool) : Q.{u} i := AdjoinRoot.root _

lemma qUnit (i : Bool) : IsUnit (qCoord.{u} i) :=
  IsLocalization.Away.algebraMap_isUnit (baseCoord i)

noncomputable def qInv (i : Bool) : Q.{u} i :=
  algebraMap (LA i) (Q i) ↑((qUnit i).unit⁻¹)

noncomputable def aToQ (i : Bool) : A.{u} →+* Q.{u} i :=
  (algebraMap (LA i) (Q i)).comp (algebraMap A (LA i))

lemma qRoot_sq (i : Bool) : qRoot.{u} i ^ 2 = aToQ i (baseCoord i) := sq_root _

lemma qInv_mul (i : Bool) : aToQ i (baseCoord i) * qInv.{u} i = 1 := by
  change algebraMap (LA i) (Q i) (qCoord i) * _ = 1
  have h := congrArg (fun d : LA i => d * ↑((qUnit i).unit⁻¹)) (qUnit i).unit_spec.symm
  change qCoord i * ↑((qUnit i).unit⁻¹) = ↑(qUnit i).unit * ↑((qUnit i).unit⁻¹) at h
  rw [Units.mul_inv] at h
  rw [qInv, ← map_mul, h, map_one]

noncomputable def qOther (i : Bool) : Q.{u} i := aToQ i z * qRoot i * qInv i

lemma qOther_sq (i : Bool) : qOther.{u} i ^ 2 = aToQ i (baseCoord (!i)) := by
  have hz : z.{u} ^ 2 = baseCoord i * baseCoord (!i) := by
    rw [z, sq_root, baseCoord, baseCoord, ← map_mul, axes_mul]
  calc
    qOther i ^ 2 = (aToQ i z) ^ 2 * (qRoot i) ^ 2 * (qInv i) ^ 2 := by
      unfold qOther
      ring
    _ = aToQ i (baseCoord (!i)) * (aToQ i (baseCoord i) * qInv i) ^ 2 := by
      rw [← map_pow, hz, map_mul, qRoot_sq]
      ring
    _ = _ := by rw [qInv_mul]; simp

noncomputable def bToQ (i : Bool) : B.{u} →+* Q.{u} i :=
  liftSheets i ((aToQ i).comp (algebraMap R A)) (qRoot i) (qOther i)
    (show qRoot i ^ 2 = ((aToQ i).comp (algebraMap R A)) (axis i) from qRoot_sq i)
    (show qOther i ^ 2 = ((aToQ i).comp (algebraMap R A)) (axis (!i)) from qOther_sq i)

lemma bToQ_sheet (i : Bool) : bToQ i (sheet i) = qRoot i :=
  liftSheets_left i _ _ _ _ _

lemma bToQ_other (i : Bool) : bToQ i (sheet (!i)) = qOther i :=
  liftSheets_right i _ _ _ _ _

lemma bToQ_map (i : Bool) (r : R.{u}) :
    bToQ i (algebraMap R B r) = aToQ i (algebraMap R A r) :=
  liftSheets_map i _ _ _ _ _ r

lemma bToQ_ab (i : Bool) : (bToQ i).comp ab = aToQ i := by
  apply AdjoinRoot.ringHom_ext
  · ext r
    change bToQ i (algebraMap A B (algebraMap R A r)) = _
    rw [← IsScalarTower.algebraMap_apply R A B]
    exact bToQ_map i r
  · change bToQ i (algebraMap A B z) = aToQ i z
    rw [← sheets_mul i, map_mul]
    rw [bToQ_sheet, bToQ_other]
    unfold qOther
    calc
      qRoot i * (aToQ i z * qRoot i * qInv i) =
          aToQ i z * (qRoot i ^ 2 * qInv i) := by ring
      _ = aToQ i z := by rw [qRoot_sq, qInv_mul, mul_one]

noncomputable def lbToQ (i : Bool) : LB.{u} i →+* Q.{u} i :=
  IsLocalization.Away.lift (ab (baseCoord i)) (by
    change IsUnit (((bToQ i).comp ab) (baseCoord i))
    rw [bToQ_ab]
    exact (qUnit i).map (algebraMap (LA i) (Q i)))

noncomputable def qToLB (i : Bool) : Q.{u} i →+* LB.{u} i :=
  liftRoot (chartMap i) (algebraMap B (LB i) (sheet i)) (by
    rw [← map_pow, sheet_sq, qCoord, chartMap_apply]
    rw [IsScalarTower.algebraMap_apply R.{u} A.{u} B.{u}]
    rfl)

end Cone323186

namespace Cone323186

lemma lbToQ_map (i : Bool) (b : B.{u}) :
    lbToQ i (algebraMap B (LB i) b) = bToQ i b := by
  apply IsLocalization.Away.lift_eq

lemma qToLB_map (i : Bool) (a : A.{u}) :
    qToLB i (aToQ i a) = algebraMap B (LB i) (ab a) := by
  calc
    _ = chartMap i (algebraMap A (LA i) a) := liftRoot_algebraMap _ _ _ _
    _ = _ := chartMap_apply i a

lemma qToLB_root (i : Bool) :
    qToLB i (qRoot i) = algebraMap B (LB i) (sheet.{u} i) := by
  exact liftRoot_root _ _ _

lemma qToLB_other (i : Bool) :
    qToLB i (qOther i) = algebraMap B (LB i) (sheet.{u} (!i)) := by
  let ψ := algebraMap B (LB i)
  have he : (ψ (sheet i))^2 * qToLB i (qInv i) = 1 := by
    simpa only [map_mul, map_one, ← qRoot_sq, map_pow, qToLB_root] using
      congrArg (qToLB i) (qInv_mul i)
  calc
    qToLB i (qOther i) = ψ (ab z) * ψ (sheet i) * qToLB i (qInv i) := by
      rw [qOther, map_mul, map_mul, qToLB_map, qToLB_root]
    _ = ψ (sheet (!i)) * ((ψ (sheet i))^2 * qToLB i (qInv i)) := by
      have hh := congrArg ψ (sheets_mul i)
      change ψ (sheet i * sheet (!i)) = ψ (ab z) at hh
      rw [← hh, map_mul]
      ring
    _ = _ := by rw [he, mul_one]

lemma liftB_ext {V : Type*} [CommRing V] (f g : B.{u} →+* V)
    (hR : ∀ a : R.{u}, f (algebraMap R B a) = g (algebraMap R B a))
    (hs : f s = g s) (ht : f t = g t) : f = g := by
  apply AdjoinRoot.ringHom_ext
  · apply AdjoinRoot.ringHom_ext
    · ext a
      change f (algebraMap P B (algebraMap R P a)) = g (algebraMap P B (algebraMap R P a))
      rw [← IsScalarTower.algebraMap_apply]
      exact hR a
    · exact hs
  · exact ht

lemma lbToQ_right (i : Bool) :
    (qToLB i).comp (lbToQ i) = RingHom.id (LB.{u} i) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (ab (baseCoord i)))
  apply liftB_ext
  · intro r
    change qToLB i (lbToQ i (algebraMap B (LB i) (algebraMap R B r))) = _
    rw [lbToQ_map, bToQ_map, qToLB_map]
    change algebraMap B (LB i) (algebraMap A B (algebraMap R A r)) =
      algebraMap B (LB i) (algebraMap R B r)
    rw [← IsScalarTower.algebraMap_apply R A B]
  · change qToLB i (lbToQ i (algebraMap B (LB i) s)) = algebraMap B (LB i) s
    rw [lbToQ_map]
    cases i
    · change qToLB false (bToQ false (sheet false)) = algebraMap B (LB false) (sheet false)
      rw [bToQ_sheet, qToLB_root]
    · change qToLB true (bToQ true (sheet (!true))) = algebraMap B (LB true) (sheet (!true))
      rw [bToQ_other, qToLB_other]
  · change qToLB i (lbToQ i (algebraMap B (LB i) t)) = algebraMap B (LB i) t
    rw [lbToQ_map]
    cases i
    · change qToLB false (bToQ false (sheet (!false))) = algebraMap B (LB false) (sheet (!false))
      rw [bToQ_other, qToLB_other]
    · change qToLB true (bToQ true (sheet true)) = algebraMap B (LB true) (sheet true)
      rw [bToQ_sheet, qToLB_root]

lemma lbToQ_left (i : Bool) :
    (lbToQ i).comp (qToLB i) = RingHom.id (Q.{u} i) := by
  apply AdjoinRoot.ringHom_ext
  · apply IsLocalization.ringHom_ext (Submonoid.powers (baseCoord i))
    apply RingHom.ext
    intro a
    change lbToQ i (qToLB i (aToQ i a)) = aToQ i a
    rw [qToLB_map, lbToQ_map]
    exact DFunLike.congr_fun (bToQ_ab i) a
  · change lbToQ i (qToLB i (qRoot i)) = qRoot i
    rw [qToLB_root, lbToQ_map]
    exact bToQ_sheet i

noncomputable def chartEquiv (i : Bool) : Q.{u} i ≃+* LB.{u} i :=
  RingEquiv.ofRingHom (qToLB i) (lbToQ i) (lbToQ_right i) (lbToQ_left i)

end Cone323186

namespace Cone323186

noncomputable def standardQuad {T : Type*} [CommRing T] (d : T) (h₂ : IsUnit (2 : T)) :
    StandardEtalePair T where
  f := quad d
  monic_f := monic_quad d
  g := X
  cond := by
    have hu : (2 : T) * ↑(h₂.unit⁻¹) = 1 :=
      (congrArg (fun r : T => r * ↑(h₂.unit⁻¹)) h₂.unit_spec.symm).trans (Units.mul_inv _)
    have hderiv : (quad d).derivative = C (2 : T) * X := by
      calc
        (quad d).derivative = X + X := by simp [quad, pow_two, Polynomial.derivative_mul]
        _ = C (2 : T) * X := by rw [map_ofNat, two_mul]
    refine ⟨C ↑(h₂.unit⁻¹), 0, 1, ?_⟩
    rw [hderiv, mul_zero, add_zero, pow_one]
    calc
      C (2 : T) * X * C ↑(h₂.unit⁻¹) = C ((2 : T) * ↑(h₂.unit⁻¹)) * X := by
        rw [map_mul]
        ring
      _ = X := by rw [hu, map_one, one_mul]

lemma quadEtale {T : Type*} [CommRing T] (d : T) (hd : IsUnit d) (h₂ : IsUnit (2 : T)) :
    Algebra.Etale T (Root d) := by
  let P := standardQuad d h₂
  let r : Root d := AdjoinRoot.root (quad d)
  have hr : IsUnit r := by
    have h : IsUnit (r^2) := by
      change IsUnit ((AdjoinRoot.root (quad d))^2)
      rw [sq_root]
      exact hd.map _
    obtain ⟨v, hv⟩ := h
    refine ⟨Units.mkOfMulEqOne r (r * ↑v⁻¹) ?_, rfl⟩
    rw [← mul_assoc, ← pow_two, ← hv]
    exact Units.mul_inv v
  let e := IsLocalization.atUnit (AdjoinRoot P.f)
    (Localization.Away (AdjoinRoot.mk P.f P.g)) (AdjoinRoot.mk P.f P.g) hr
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans (e.symm.restrictScalars T))

lemma twoUnit (i : Bool) : IsUnit (2 : LA.{u} i) := by
  let f := (algebraMap A.{u} (LA i)).comp
    ((algebraMap R.{u} A.{u}).comp (C.comp (C : K.{u} →+* Polynomial K.{u})))
  have h : IsUnit (2 : K.{u}) := isUnit_iff_ne_zero.mpr (by
    intro e
    have hh : (2 : ℚ) = 0 := congrArg ULift.down e
    norm_num at hh)
  simpa only [map_ofNat] using h.map f

lemma chartEtale (i : Bool) : (chartMap.{u} i).Etale := by
  have hQ : Algebra.Etale (LA.{u} i) (Q.{u} i) := quadEtale _ (qUnit i) (twoUnit i)
  letI : Algebra (LA.{u} i) (LB.{u} i) := (chartMap i).toAlgebra
  let e : Q.{u} i ≃ₐ[LA.{u} i] LB.{u} i :=
    { chartEquiv i with commutes' := fun a => liftRoot_algebraMap _ _ _ a }
  have := Algebra.Etale.of_equiv e
  exact RingHom.etale_algebraMap.mpr this

end Cone323186

open AlgebraicGeometry CategoryTheory

namespace Cone323186

noncomputable def coneMap : Spec (CommRingCat.of B.{u}) ⟶ Spec (CommRingCat.of A.{u}) :=
  Spec.map (CommRingCat.ofHom ab)

noncomputable def coord (r : R.{u}) : Γ(Spec (CommRingCat.of A.{u}), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of A.{u})).inv (algebraMap R.{u} A.{u} r)

noncomputable def puncture : (Spec (CommRingCat.of A.{u})).Opens :=
  (Spec (CommRingCat.of A.{u})).basicOpen (coord x) ⊔ (Spec (CommRingCat.of A.{u})).basicOpen (coord y)

noncomputable def puncturedMap : (↑(coneMap.{u} ⁻¹ᵁ puncture.{u}) : Scheme) ⟶ Spec (CommRingCat.of A.{u}) :=
  (coneMap.{u} ∣_ puncture.{u}) ≫ puncture.{u}.ι

lemma finiteRestriction {V Y Z : Scheme.{u}} (p : V ⟶ Y)
    (U : Y.Opens) (j : (↑(p ⁻¹ᵁ U) : Scheme) ⟶ Z) (g : Z ⟶ Y)
    [IsFinite p] [IsOpenImmersion j] [IsFinite g]
    (h : j ≫ g = (p ∣_ U) ≫ U.ι) :
    ∃ k : (↑(p ⁻¹ᵁ U) : Scheme) ⟶ ↑(g ⁻¹ᵁ U),
      k ≫ (g ⁻¹ᵁ U).ι = j ∧ IsOpenImmersion k ∧ IsFinite k := by
  have hr : Set.range j ⊆ Set.range (g ⁻¹ᵁ U).ι := by
    rintro z ⟨v, rfl⟩
    have hh := congrArg (fun q : (↑(p ⁻¹ᵁ U) : Scheme) ⟶ Y => q v) h
    exact ⟨⟨j v, by change g (j v) ∈ U; rw [show g (j v) = U.ι ((p ∣_ U) v) from hh]; exact ((p ∣_ U) v).2⟩, rfl⟩
  let k := IsOpenImmersion.lift (g ⁻¹ᵁ U).ι j hr
  have hk : k ≫ (g ⁻¹ᵁ U).ι = j := IsOpenImmersion.lift_fac _ _ _
  have hkg : k ≫ (g ∣_ U) = p ∣_ U := by
    apply (cancel_mono U.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hk, h]
  have : IsOpenImmersion (k ≫ (g ⁻¹ᵁ U).ι) := by rw [hk]; infer_instance
  have : IsFinite (k ≫ (g ∣_ U)) := by rw [hkg]; infer_instance
  exact ⟨k, hk, IsOpenImmersion.of_comp k (g ⁻¹ᵁ U).ι, IsFinite.of_comp k (g ∣_ U)⟩

lemma coneMapFinite : IsFinite coneMap.{u} := by
  apply (IsFinite.SpecMap_iff (CommRingCat.ofHom ab)).2
  change Module.Finite A.{u} B.{u}
  infer_instance

instance : QuasiCompact puncturedMap.{u} := by
  have := coneMapFinite.{u}
  change QuasiCompact ((coneMap ∣_ puncture) ≫ puncture.ι)
  let Y := Spec (CommRingCat.of A.{u})
  have hc : IsCompact (puncture.{u} : Set Y) := by
    change IsCompact ((Y.basicOpen (coord x) : Set Y) ∪ (Y.basicOpen (coord y) : Set Y))
    exact ((isAffineOpen_top Y).basicOpen (coord x)).isCompact.union
      ((isAffineOpen_top Y).basicOpen (coord y)).isCompact
  have : CompactSpace (↑(↑puncture.{u} : Scheme)) := isCompact_iff_compactSpace.mp hc
  have : QuasiCompact puncture.{u}.ι := quasiCompact_of_compactSpace _
  infer_instance

instance : IsSeparated puncturedMap.{u} := by
  have := coneMapFinite.{u}
  change IsSeparated ((coneMap ∣_ puncture) ≫ puncture.ι)
  infer_instance

instance : QuasiSeparated puncturedMap.{u} := inferInstance

end Cone323186

open AlgebraicGeometry CategoryTheory Opposite

namespace Cone323186

noncomputable def chartOpen (i : Bool) : Spec (CommRingCat.of (LB.{u} i)) ⟶
    Spec (CommRingCat.of B.{u}) :=
  Spec.map (CommRingCat.ofHom (algebraMap B.{u} (LB i)))

lemma chartOpen_immersion (i : Bool) : IsOpenImmersion (chartOpen.{u} i) :=
  IsOpenImmersion.of_isLocalization (ab (baseCoord i))

lemma chartOpen_etale (i : Bool) : Etale (chartOpen.{u} i ≫ coneMap) := by
  let lA := Spec.map (CommRingCat.ofHom (algebraMap A.{u} (LA.{u} i)))
  let lc := Spec.map (CommRingCat.ofHom (chartMap.{u} i))
  have hlA : IsOpenImmersion lA := IsOpenImmersion.of_isLocalization (baseCoord i)
  have hlc : Etale lc := (HasRingHomProperty.Spec_iff (P := @Etale)).2 (chartEtale i)
  have h : chartOpen i ≫ coneMap = lc ≫ lA := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (chartMap_apply i a).symm
  rw [h]
  infer_instance

lemma chartOpen_range (i : Bool) :
    Set.range (chartOpen.{u} i) =
      (coneMap ⁻¹ᵁ (Spec (CommRingCat.of A.{u})).basicOpen (coord (axis i)) : Set _) := by
  change Set.range (PrimeSpectrum.comap (algebraMap B.{u} (LB i))) = _
  rw [PrimeSpectrum.localization_away_comap_range _ (ab (baseCoord i))]
  have e : (Spec (CommRingCat.of A.{u})).basicOpen (coord (axis i)) =
      PrimeSpectrum.basicOpen (baseCoord i) := by
    exact basicOpen_eq_of_affine (R := CommRingCat.of A.{u}) (baseCoord i)
  rw [e]
  exact congrArg (fun V : (Spec (CommRingCat.of B.{u})).Opens =>
    (V : Set (Spec (CommRingCat.of B.{u}))))
    (SpecMap_preimage_basicOpen (CommRingCat.ofHom ab) (baseCoord i)).symm

instance : Etale puncturedMap.{u} := by
  let W := coneMap.{u} ⁻¹ᵁ puncture.{u}
  let l (i : Bool) : Spec (CommRingCat.of (LB.{u} i)) ⟶ ↑W :=
    IsOpenImmersion.lift W.ι (chartOpen i) (by
      rw [chartOpen_range]
      intro p hp
      exact ⟨⟨p, by
        cases i
        · exact Or.inl hp
        · exact Or.inr hp⟩, rfl⟩)
  have hl (i : Bool) : l i ≫ W.ι = chartOpen i := IsOpenImmersion.lift_fac _ _ _
  have hli (i : Bool) : IsOpenImmersion (l i) := by
    have : IsOpenImmersion (l i ≫ W.ι) := by rw [hl]; exact chartOpen_immersion i
    exact IsOpenImmersion.of_comp (l i) W.ι
  let U (i : Bool) : (↑W : Scheme).Opens := (l i).opensRange
  have hU : iSup U = ⊤ := by
    apply top_unique
    intro w _
    have hw : w.1 ∈ W := w.2
    have hc : ∃ i : Bool, w.1 ∈ Set.range (chartOpen i) := by
      change coneMap w.1 ∈ puncture at hw
      rcases hw with hx | hy
      · exact ⟨false, (chartOpen_range false).symm ▸ hx⟩
      · exact ⟨true, (chartOpen_range true).symm ▸ hy⟩
    obtain ⟨i, p, hp⟩ := hc
    exact (le_iSup U i) ⟨p, Subtype.ext (show W.ι (l i p) = w.1 from by
      rw [show W.ι (l i p) = chartOpen i p from congrArg (fun q => q p) (hl i), hp])⟩
  have : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale)
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Etale) U hU
  intro i
  have hh : l i ≫ puncturedMap = chartOpen i ≫ coneMap := by
    rw [puncturedMap, morphismRestrict_ι, ← Category.assoc, hl]
  have hle : Etale (l i ≫ puncturedMap) := by rw [hh]; exact chartOpen_etale i
  have hr : Set.range ⇑(U i).ι = Set.range ⇑(l i) := by
    ext p
    exact ⟨fun ⟨q, hq⟩ => hq ▸ q.2, fun hp => ⟨⟨p, hp⟩, rfl⟩⟩
  let e := IsOpenImmersion.isoOfRangeEq (U i).ι (l i) hr
  have he : e.hom ≫ l i = (U i).ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  rw [← he, Category.assoc]
  exact HasRingHomProperty.comp_of_isOpenImmersion (@Etale) e.hom _ hle

end Cone323186

open AlgebraicGeometry CategoryTheory Opposite

namespace Cone323186

noncomputable def restriction {V : Scheme.{u}} {U W : V.Opens} (h : U ≤ W) :
    Γ(V, W) →+* Γ(V, U) :=
  (V.presheaf.map (homOfLE h).op).hom

lemma restriction_comp {V : Scheme.{u}} {U W T : V.Opens}
    (h : U ≤ W) (k : W ≤ T) (a : Γ(V, T)) :
    restriction h (restriction k a) = restriction (h.trans k) a := by
  change (V.presheaf.map (homOfLE k).op ≫ V.presheaf.map (homOfLE h).op).hom a =
    (V.presheaf.map (homOfLE (h.trans k)).op).hom a
  rw [← Functor.map_comp]
  rfl

lemma basic_injective {V : Scheme.{u}} [IsAffine V]
    (a : R.{u} →+* Γ(V, ⊤)) (r : R.{u}) (hr : r ≠ 0)
    (hflat : letI := a.toAlgebra; Module.Flat R.{u} Γ(V, ⊤)) :
    Function.Injective (restriction (U := V.basicOpen (a r)) le_top) := by
  letI : Algebra R.{u} Γ(V, ⊤) := a.toAlgebra
  have : Module.Flat R.{u} Γ(V, ⊤) := hflat
  have := (isAffineOpen_top V).isLocalization_basicOpen (a r)
  apply IsLocalization.injective (M := Submonoid.powers (a r)) Γ(V, V.basicOpen (a r))
  rintro _ ⟨n, rfl⟩
  change (a r)^n ∈ nonZeroDivisors ↑Γ(V, ⊤)
  rw [← map_pow, mem_nonZeroDivisors_iff]
  have h (b : Γ(V, ⊤)) (hb : a (r^n) * b = 0) : b = 0 := by
    apply smul_injective (S := Γ(V, ⊤)) (r^n) (pow_ne_zero n hr)
    change a (r^n) * b = a (r^n) * 0
    simpa only [mul_zero] using hb
  exact ⟨h, fun b hb => h b (by simpa only [mul_comm] using hb)⟩

lemma hartogs {V : Scheme.{u}} [IsAffine V] (a : R.{u} →+* Γ(V, ⊤))
    (hflat : letI := a.toAlgebra; Module.Flat R.{u} Γ(V, ⊤)) :
    Function.Bijective (restriction (U := V.basicOpen (a x) ⊔ V.basicOpen (a y)) le_top) := by
  letI : Algebra R.{u} Γ(V, ⊤) := a.toAlgebra
  have : Module.Flat R.{u} Γ(V, ⊤) := hflat
  let U := V.basicOpen (a x)
  let W := V.basicOpen (a y)
  let P := U ⊔ W
  let rwP : Γ(V, P) →+* Γ(V, W) := restriction le_sup_right
  let ruP : Γ(V, P) →+* Γ(V, U) := restriction le_sup_left
  let ru : Γ(V, ⊤) →+* Γ(V, U) := restriction le_top
  let rw' : Γ(V, ⊤) →+* Γ(V, W) := restriction le_top
  let ri : Γ(V, ⊤) →+* Γ(V, U ⊓ W) := restriction le_top
  have hinj : Function.Injective ri := by
    have e : U ⊓ W = V.basicOpen (a (x*y)) := by
      rw [map_mul, Scheme.basicOpen_mul]
    exact (congrArg (fun O : V.Opens =>
      Function.Injective (restriction (V := V) (U := O) le_top)) e).mpr
      (basic_injective a (x*y) (mul_ne_zero x_ne y_ne) hflat)
  have hu : IsLocalization.Away (a x) Γ(V, U) :=
    (isAffineOpen_top V).isLocalization_basicOpen (a x)
  have hw : IsLocalization.Away (a y) Γ(V, W) :=
    (isAffineOpen_top V).isLocalization_basicOpen (a y)
  constructor
  · intro b c e
    apply basic_injective a x x_ne hflat
    have hb : ruP (restriction (U := P) le_top b) = ru b :=
      restriction_comp (V := V) (le_sup_left : U ≤ P) le_top b
    have hc : ruP (restriction (U := P) le_top c) = ru c :=
      restriction_comp (V := V) (le_sup_left : U ≤ P) le_top c
    exact hb.symm.trans ((congrArg ruP e).trans hc)
  · intro p
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (a x) (ruP p)
    obtain ⟨m, c, hc⟩ := IsLocalization.Away.surj (a y) (rwP p)
    change ruP p * (ru (a x))^n = ru b at hb
    change rwP p * (rw' (a y))^m = rw' c at hc
    have hex : a (y^m) * b = a (x^n) * c := by
      apply hinj
      let rp : Γ(V, P) →+* Γ(V, U ⊓ W) :=
        restriction ((inf_le_left : U ⊓ W ≤ U).trans le_sup_left)
      have hb' : rp p * (ri (a x))^n = ri b := by
        have h := congrArg (restriction (V := V) (inf_le_left : U ⊓ W ≤ U)) hb
        simpa only [map_mul, map_pow, restriction_comp, ru, ruP, rp, ri] using h
      have hc' : rp p * (ri (a y))^m = ri c := by
        have h := congrArg (restriction (V := V) (inf_le_right : U ⊓ W ≤ W)) hc
        simpa only [map_mul, map_pow, restriction_comp, rw', rwP, rp, ri] using h
      simp only [map_mul, map_pow]
      rw [← hb', ← hc']
      ring
    obtain ⟨d, hd, he⟩ := flat_cross n m b c hex
    refine ⟨d, ?_⟩
    have hdU : ru d = ruP p := by
      change b = a (x^n) * d at hd
      rw [map_pow] at hd
      rw [hd, map_mul, map_pow] at hb
      apply ((IsLocalization.Away.algebraMap_isUnit (S := Γ(V, U)) (a x)).pow n).mul_right_cancel
      change ru d * (ru (a x))^n = ruP p * (ru (a x))^n
      exact (mul_comm (ru d) ((ru (a x))^n)).trans hb.symm
    have hdW : rw' d = rwP p := by
      change c = a (y^m) * d at he
      rw [map_pow] at he
      rw [he, map_mul, map_pow] at hc
      apply ((IsLocalization.Away.algebraMap_isUnit (S := Γ(V, W)) (a y)).pow m).mul_right_cancel
      change rw' d * (rw' (a y))^m = rwP p * (rw' (a y))^m
      exact (mul_comm (rw' d) ((rw' (a y))^m)).trans hc.symm
    change restriction (U := P) le_top d = p
    refine V.sheaf.eq_of_locally_eq₂ (homOfLE (le_sup_left : U ≤ P))
      (homOfLE (le_sup_right : W ≤ P)) (show P ≤ U ⊔ W from le_rfl) _ _ ?_ ?_
    · exact (restriction_comp (V := V) (le_sup_left : U ≤ P) le_top d).trans hdU
    · exact (restriction_comp (V := V) (le_sup_right : W ≤ P) le_top d).trans hdW

end Cone323186

namespace Cone323186

lemma prod_fst_flat {S T : Type*} [CommRing S] [CommRing T] :
    (RingHom.fst S T).Flat := by
  letI : Algebra (S × T) S := (RingHom.fst S T).toAlgebra
  change Module.Flat (S × T) S
  let f : S →ₗ[S × T] S × T :=
    { toFun := fun s => (s, 0)
      map_add' := by intro a b; ext <;> simp
      map_smul' := by
        intro a b
        change (a.1 * b, (0 : T)) = (a.1 * b, a.2 * 0)
        simp }
  let g : S × T →ₗ[S × T] S := (Algebra.ofId (S × T) S).toLinearMap
  exact Module.Flat.of_retract f g (by ext s; rfl)

lemma clopenRestriction {V : Scheme.{u}} (U W : V.Opens)
    (hu : U ⊔ W = ⊤) (hw : U ⊓ W = ⊥) :
    (restriction (U := U) le_top).Flat := by
  let q : Γ(V, ⊤) →+* Γ(V, U) × Γ(V, W) :=
    (restriction le_top).prod (restriction le_top)
  have hq : Function.Bijective q := by
    constructor
    · intro a b e
      have h₁ := congrArg Prod.fst e
      have h₂ := congrArg Prod.snd e
      exact V.sheaf.eq_of_locally_eq₂ (homOfLE (le_top : U ≤ ⊤))
        (homOfLE (le_top : W ≤ ⊤)) (by rw [hu]) a b h₁ h₂
    · intro p
      let F : Bool → V.Opens := fun b => cond b W U
      let a : (b : Bool) → Γ(V, F b) := fun b =>
        match b with
        | false => p.1
        | true => p.2
      have hf : iSup F = ⊤ := by simpa [F, iSup_bool_eq, sup_comm] using hu
      have hcomp (i j : Bool) :
          restriction (U := F i ⊓ F j) inf_le_left (a i) =
            restriction (U := F i ⊓ F j) inf_le_right (a j) := by
        have hbot : Subsingleton Γ(V, ⊥) := by
          refine ⟨fun b c => ?_⟩
          let b' := CommRingCat.ofHom (Polynomial.evalRingHom b)
          let c' := CommRingCat.ofHom (Polynomial.evalRingHom c)
          have h := congrArg (fun f : CommRingCat.of (Polynomial ↑Γ(V, ⊥)) ⟶ Γ(V, ⊥) =>
            f.hom Polynomial.X) (V.sheaf.isTerminalOfEmpty.hom_ext b' c')
          change Polynomial.eval b Polynomial.X = Polynomial.eval c Polynomial.X at h
          simpa only [Polynomial.eval_X] using h
        cases i <;> cases j
        · rfl
        · exact (hw ▸ hbot).elim _ _
        · exact ((show W ⊓ U = ⊥ by rw [inf_comm, hw]) ▸ hbot).elim _ _
        · rfl
      obtain ⟨s, hs, _⟩ := V.sheaf.existsUnique_gluing F a hcomp
      change (↑Γ(V, iSup F)) at s
      have hU : restriction (U := U) (le_iSup F false) s = p.1 := hs false
      have hW : restriction (U := W) (le_iSup F true) s = p.2 := hs true
      refine ⟨restriction (le_of_eq hf.symm) s, Prod.ext ?_ ?_⟩
      · exact (restriction_comp (V := V) (U := U) le_top (le_of_eq hf.symm) s).trans hU
      · exact (restriction_comp (V := V) (U := W) le_top (le_of_eq hf.symm) s).trans hW
  exact RingHom.Flat.comp (RingHom.Flat.of_bijective hq) prod_fst_flat

end Cone323186

open AlgebraicGeometry CategoryTheory Opposite

namespace Cone323186

lemma appTop_comp_eq {X Y Z : Scheme.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) :
    (p ≫ q).appTop.hom = p.appTop.hom.comp q.appTop.hom := by
  exact congrArg CommRingCat.Hom.hom (Scheme.Γ.map_comp q.op p.op)

lemma appTop_open_eq {X : Scheme.{u}} (U : X.Opens) :
    U.ι.appTop.hom = U.topIso.inv.hom.comp (restriction le_top) := by
  let I := U.ι ''ᵁ (⊤ : (↑U : Scheme).Opens)
  let r := X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
  let a : Γ(X, ⊤) ⟶ Γ(X, I) := U.ι.appTop
  let t : Γ(X, U) ⟶ Γ(X, I) := U.topIso.inv
  change a.hom = t.hom.comp r.hom
  have ha : a = X.presheaf.map (homOfLE (le_top : I ≤ ⊤)).op := Scheme.Opens.ι_appTop U
  have ht : t = X.presheaf.map (eqToHom U.ι_image_top).op := Scheme.Opens.topIso_inv U
  have h : a = r ≫ t := by
    rw [ha, ht]
    exact
      (congrArg (fun f : op (⊤ : X.Opens) ⟶ op I => X.presheaf.map f)
        (Subsingleton.elim _ ((homOfLE (le_top : U ≤ ⊤)).op ≫ (eqToHom U.ι_image_top).op))).trans
      (X.presheaf.map_comp _ _)
  exact (congrArg CommRingCat.Hom.hom h).trans (CommRingCat.hom_comp _ _)

lemma appTop_iso {X Y : Scheme.{u}} (j : X ⟶ Y) [IsIso j] :
    IsIso j.appTop := by
  change IsIso (Scheme.Γ.map j.op)
  infer_instance

lemma appTop_flat {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (g : X ⟶ Y) [Flat g] : g.appTop.hom.Flat :=
  (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp inferInstance

lemma algebraMap_flat {T S : Type*} [CommRing T] [CommRing S] [Algebra T S]
    [Module.Flat T S] : (algebraMap T S).Flat := by
  exact RingHom.flat_algebraMap_iff.mpr inferInstance

lemma appTop_clopen_flat {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (hj : IsClosed (Set.range j)) : j.appTop.hom.Flat := by
  let U := j.opensRange
  let W : Y.Opens := ⟨(Set.range j)ᶜ, hj.isOpen_compl⟩
  have hsup : U ⊔ W = ⊤ := by
    ext x
    change x ∈ Set.range j ∨ x ∉ Set.range j ↔ True
    exact iff_true_intro (em _)
  have hinf : U ⊓ W = ⊥ := by
    ext x
    change x ∈ Set.range j ∧ x ∉ Set.range j ↔ False
    exact ⟨fun h => h.2 h.1, False.elim⟩
  have hι : U.ι.appTop.hom.Flat := by
    rw [appTop_open_eq]
    exact (clopenRestriction U W hsup hinf).comp
      (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso U.topIso.inv))
  have hr : Set.range ⇑j = Set.range ⇑U.ι := by
    ext y
    constructor
    · intro hy
      exact ⟨⟨y, hy⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.2
  let e := IsOpenImmersion.isoOfRangeEq j U.ι hr
  have he : e.hom ≫ U.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  rw [← he, appTop_comp_eq]
  have : IsIso e.hom.appTop := appTop_iso e.hom
  exact hι.comp
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso e.hom.appTop))

lemma extension_flat {V : Scheme.{u}} [IsAffine V] (a : R.{u} →+* Γ(V, ⊤))
    (hflat : letI := a.toAlgebra; Module.Flat R.{u} Γ(V, ⊤)) :
    Function.Bijective
      (V.basicOpen (a x) ⊔ V.basicOpen (a y)).ι.appTop.hom := by
  rw [appTop_open_eq]
  exact (ConcreteCategory.bijective_of_isIso
    (V.basicOpen (a x) ⊔ V.basicOpen (a y)).topIso.inv).comp (hartogs a hflat)

end Cone323186

open AlgebraicGeometry CategoryTheory Opposite

namespace Cone323186

noncomputable def coordMap : R.{u} →+* Γ(Spec (CommRingCat.of A.{u}), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of A.{u})).inv.hom.comp (algebraMap R.{u} A.{u})

lemma preimagePuncture {V : Scheme.{u}} (p : V ⟶ Spec (CommRingCat.of A.{u})) :
    p ⁻¹ᵁ puncture =
      V.basicOpen ((p.appTop.hom.comp coordMap) x) ⊔
      V.basicOpen ((p.appTop.hom.comp coordMap) y) := by
  change (p ⁻¹ᵁ (Spec (CommRingCat.of A.{u})).basicOpen (coord x)) ⊔
    (p ⁻¹ᵁ (Spec (CommRingCat.of A.{u})).basicOpen (coord y)) = _
  rw [Scheme.Hom.preimage_basicOpen_top, Scheme.Hom.preimage_basicOpen_top]
  rfl

lemma coordMapFlat : coordMap.{u}.Flat := by
  exact (algebraMap_flat (T := R.{u}) (S := A.{u})).comp
    (RingHom.Flat.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A.{u})).inv))

lemma coordMapCone :
    coneMap.{u}.appTop.hom.comp coordMap =
      (Scheme.ΓSpecIso (CommRingCat.of B.{u})).inv.hom.comp (algebraMap R.{u} B.{u}) := by
  apply RingHom.ext
  intro r
  have hh := DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ab)))
    (algebraMap R.{u} A.{u} r)
  change (Scheme.ΓSpecIso (CommRingCat.of B.{u})).inv
    (algebraMap A.{u} B.{u} (algebraMap R.{u} A.{u} r)) =
      coneMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of A.{u})).inv (algebraMap R.{u} A.{u} r)) at hh
  rw [← IsScalarTower.algebraMap_apply] at hh
  exact hh.symm

lemma noFactor (Z : Scheme.{u}) (j : (↑(coneMap.{u} ⁻¹ᵁ puncture.{u}) : Scheme) ⟶ Z)
    (g : Z ⟶ Spec (CommRingCat.of A.{u})) (e : j ≫ g = puncturedMap.{u})
    (hj : IsOpenImmersion j) (hg : IsFinite g) (hf : Flat g) : False := by
  have := coneMapFinite.{u}
  have : IsAffine Z := isAffine_of_isAffineHom g
  have hG : g.appTop.hom.Flat := appTop_flat g
  have hR : (g.appTop.hom.comp coordMap).Flat := coordMapFlat.comp hG
  have hC : Function.Bijective (g ⁻¹ᵁ puncture).ι.appTop.hom := by
    rw [preimagePuncture]
    exact extension_flat _ hR
  obtain ⟨k, hk, hko, hkf⟩ := finiteRestriction coneMap puncture j g e
  have hK : k.appTop.hom.Flat := appTop_clopen_flat k (k.isClosedMap.isClosed_range)
  have hJ : j.appTop.hom.Flat := by
    rw [← hk, appTop_comp_eq]
    exact (RingHom.Flat.of_bijective hC).comp hK
  have hF : puncturedMap.{u}.appTop.hom.Flat := by
    rw [← e, appTop_comp_eq]
    exact hG.comp hJ
  have hRB : (coneMap.appTop.hom.comp coordMap).Flat := by
    rw [coordMapCone]
    exact (algebraMap_flat (T := R.{u}) (S := B.{u})).comp
      (RingHom.Flat.of_bijective
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B.{u})).inv))
  have hB : Function.Bijective (coneMap.{u} ⁻¹ᵁ puncture).ι.appTop.hom := by
    rw [preimagePuncture]
    exact extension_flat _ hRB
  let eB := RingEquiv.ofBijective (coneMap.{u} ⁻¹ᵁ puncture).ι.appTop.hom hB
  have hEq : puncturedMap.{u}.appTop.hom =
      (coneMap.{u} ⁻¹ᵁ puncture).ι.appTop.hom.comp coneMap.appTop.hom := by
    rw [puncturedMap, morphismRestrict_ι, appTop_comp_eq]
  have hF' := hF.comp (RingHom.Flat.of_bijective (f := eB.symm.toRingHom) eB.symm.bijective)
  have hCone : coneMap.{u}.appTop.hom.Flat := by
    have hc : eB.symm.toRingHom.comp puncturedMap.{u}.appTop.hom = coneMap.appTop.hom := by
      rw [hEq]
      ext a
      exact eB.symm_apply_apply _
    exact hc ▸ hF'
  have hConeFlat : Flat coneMap.{u} :=
    (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mpr hCone
  have hFinal : ab.{u}.Flat := (HasRingHomProperty.Spec_iff (P := @Flat)
    (φ := CommRingCat.ofHom ab)).mp hConeFlat
  exact notFlat hFinal

end Cone323186

open Cone323186

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323186.main) := by
  intro h
  obtain ⟨Z, j, g, e, hj, hg, hf⟩ := h puncturedMap
  exact noFactor Z j g e hj hg hf
