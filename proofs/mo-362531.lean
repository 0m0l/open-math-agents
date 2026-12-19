import OMAStatements.S_mo_362531

namespace OMA.S_mo_362531
open Polynomial
abbrev Idx := ℕ × ℕ

def commut {D : Type*} [Ring D] (a b : D) := a*b-b*a

theorem cm_mul {D : Type*} [Ring D] (z a b : D) : commut z (a*b) = commut z a * b + a * commut z b := by
  unfold commut; noncomm_ring

theorem cm_add {D : Type*} [Ring D] (z a b : D) : commut z (a+b) = commut z a + commut z b := by
  unfold commut; noncomm_ring

theorem cm_mul_left {D : Type*} [Ring D] (z a b : D) : commut (a*b) z = a * commut b z + commut a z * b := by
  unfold commut; noncomm_ring

theorem cm_pow {D : Type*} [Ring D] (x y : D) (h : commut y x = 1) (i : ℕ) : commut y (x^(i+1)) = (i+1) • x^i := by
  induction i with
  | zero => simpa using h
  | succ i ih => rw [pow_succ x (i+1), cm_mul, ih, h, mul_one, smul_mul_assoc, ← pow_succ]; exact (succ_nsmul _ _).symm

theorem cm_pow_left {D : Type*} [Ring D] (x y : D) (h : commut y x = 1) (j : ℕ) : commut (y^(j+1)) x = (j+1) • y^j := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [pow_succ' y (j+1), cm_mul_left, ih, h, one_mul, mul_smul_comm, ← pow_succ']; exact (succ_nsmul _ _).symm

section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable {E : Type*} [Ring E] [Algebra R E]

noncomputable abbrev qi : A →ₗ[R] PDAlgebra R A :=
  (RingQuot.mkAlgHom R (pdRel R A)).toLinearMap.comp
    ((TensorAlgebra.ι R).comp (LinearMap.inl R A (Derivation R A A)))
noncomputable abbrev qt : Derivation R A A →ₗ[R] PDAlgebra R A :=
  (RingQuot.mkAlgHom R (pdRel R A)).toLinearMap.comp
    ((TensorAlgebra.ι R).comp (LinearMap.inr R A (Derivation R A A)))

def Relations (i : A →ₗ[R] E) (t : Derivation R A A →ₗ[R] E) : Prop :=
  i 1 = 1 ∧ (∀ a b, i (a*b) = i a*i b) ∧ (∀ (a : A) s, t (a • s) = i a*t s) ∧
  (∀ s a, commut (t s) (i a) = i (s a)) ∧ (∀ s v, commut (t s) (t v) = t ⁅s,v⁆)

theorem qr : Relations (qi (R := R) (A := A)) qt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := RingQuot.mkAlgHom_rel R (s := pdRel R A) (Or.inl ⟨rfl, rfl⟩)
    exact h.trans (map_one _)
  · intro a b
    exact (RingQuot.mkAlgHom_rel R (s := pdRel R A) (Or.inr (Or.inl ⟨a,b,rfl,rfl⟩))).trans (map_mul _ _ _)
  · intro a s
    exact (RingQuot.mkAlgHom_rel R (s := pdRel R A) (Or.inr (Or.inr (Or.inl ⟨a,s,rfl,rfl⟩)))).trans (map_mul _ _ _)
  · intro s a
    have h := RingQuot.mkAlgHom_rel R (s := pdRel R A) (Or.inr (Or.inr (Or.inr (Or.inl ⟨s,a,rfl,rfl⟩))))
    rw [map_sub, map_mul, map_mul] at h
    exact h
  · intro s t
    have h := RingQuot.mkAlgHom_rel R (s := pdRel R A) (Or.inr (Or.inr (Or.inr (Or.inr ⟨s,t,rfl,rfl⟩))))
    rw [map_sub, map_mul, map_mul] at h
    exact h

noncomputable def pdLift (i : A →ₗ[R] E) (t : Derivation R A A →ₗ[R] E) (h : Relations i t) :
    PDAlgebra R A →ₐ[R] E := by
  let l := TensorAlgebra.lift R (i.coprod t)
  have hi (a : A) : l (functionGen R A a) = i a := by simp [l, functionGen]
  have ht (s : Derivation R A A) : l (fieldGen R A s) = t s := by simp [l, fieldGen]
  refine RingQuot.liftAlgHom R ⟨l, ?_⟩
  intro u v huv
  rcases huv with ⟨rfl,rfl⟩ | ⟨a,b,rfl,rfl⟩ | ⟨a,s,rfl,rfl⟩ | ⟨s,a,rfl,rfl⟩ | ⟨s,t',rfl,rfl⟩
  · simpa only [hi, map_one] using h.1
  · simpa only [hi, map_mul] using h.2.1 a b
  · simpa only [hi, ht, map_mul] using h.2.2.1 a s
  · simpa only [hi, ht, map_mul, map_sub, commut] using h.2.2.2.1 s a
  · simpa only [ht, map_mul, map_sub, commut] using h.2.2.2.2 s t'

@[simp] theorem pdLift_qi (i : A →ₗ[R] E) (t : Derivation R A A →ₗ[R] E) (h : Relations i t) (a : A) :
    pdLift i t h (qi a) = i a := by
  change pdLift i t h (RingQuot.mkAlgHom R (pdRel R A) (functionGen R A a)) = _
  simp [pdLift, functionGen]
@[simp] theorem pdLift_qt (i : A →ₗ[R] E) (t : Derivation R A A →ₗ[R] E) (h : Relations i t) (s : Derivation R A A) :
    pdLift i t h (qt s) = t s := by
  change pdLift i t h (RingQuot.mkAlgHom R (pdRel R A) (fieldGen R A s)) = _
  simp [pdLift, fieldGen]

theorem pd_ext (F G : PDAlgebra R A →ₐ[R] E) (hi : ∀ a : A, F (qi a) = G (qi a))
    (ht : ∀ s : Derivation R A A, F (qt s) = G (qt s)) : F = G := by
  apply RingQuot.ringQuot_ext'
  apply TensorAlgebra.hom_ext
  apply LinearMap.ext
  rintro ⟨a,s⟩
  have h : (a,s) = (a,0) + (0,s) := by simp
  change F ((RingQuot.mkAlgHom R (pdRel R A)) (TensorAlgebra.ι R (a,s))) =
    G ((RingQuot.mkAlgHom R (pdRel R A)) (TensorAlgebra.ι R (a,s)))
  rw [h]
  simp only [map_add]
  exact congrArg₂ (· + ·) (hi a) (ht s)
end

section
variable {R E : Type*} [CommRing R] [Ring E] [Algebra R E]
abbrev Jet (E : Type*) := TrivSqZeroExt E E

def jetPair {V : Type*} [AddCommGroup V] [Module R V] (a b : V →ₗ[R] E) : V →ₗ[R] Jet E where
  toFun v := ⟨a v, b v⟩
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add a x y
    · exact map_add b x y
  map_smul' r x := by
    apply TrivSqZeroExt.ext
    · exact map_smul a r x
    · exact map_smul b r x

@[simp] theorem jetPair_fst {V : Type*} [AddCommGroup V] [Module R V] (a b : V →ₗ[R] E) (v : V) : (jetPair a b v).fst = a v := rfl
@[simp] theorem jetPair_snd {V : Type*} [AddCommGroup V] [Module R V] (a b : V →ₗ[R] E) (v : V) : (jetPair a b v).snd = b v := rfl

theorem jet_mul (a b : Jet E) : (a*b).snd = a.snd*b.fst + a.fst*b.snd := by
  rw [TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, add_comm]

theorem drv_mul (d : algebraDerivations R E) (a b : E) : d.val (a*b) = d.val a*b+a*d.val b := d.property a b
theorem drv_one (d : algebraDerivations R E) : d.val 1 = 0 := by
  have h := drv_mul d 1 1
  simp only [mul_one, one_mul] at h
  exact add_left_cancel (show d.val 1 + d.val 1 = d.val 1 + 0 by rw [add_zero, ← h])
theorem drv_cm (d : algebraDerivations R E) (a b : E) :
    d.val (commut a b) = commut (d.val a) b + commut a (d.val b) := by
  simp only [commut, map_sub, drv_mul]
  noncomm_ring

noncomputable def drvJet (d : algebraDerivations R E) : E →ₐ[R] Jet E :=
  AlgHom.ofLinearMap (jetPair LinearMap.id d.val) (by
    apply TrivSqZeroExt.ext <;> simp [drv_one]) (by
    intro a b
    apply TrivSqZeroExt.ext <;> simp only [jetPair_fst, jetPair_snd, LinearMap.id_apply,
      TrivSqZeroExt.fst_mul, jet_mul, drv_mul])

@[simp] theorem drvJet_snd (d : algebraDerivations R E) (a : E) : (drvJet d a).snd = d.val a := rfl
@[simp] theorem drvJet_fst (d : algebraDerivations R E) (a : E) : (drvJet d a).fst = a := rfl

noncomputable def fromJet (F : E →ₐ[R] Jet E) (h : ∀ a, (F a).fst = a) : algebraDerivations R E :=
  ⟨((TrivSqZeroExt.sndHom E E).restrictScalars R).comp F.toLinearMap, fun a b => by
    change (F (a*b)).snd = (F a).snd*b + a*(F b).snd
    rw [map_mul, jet_mul, h, h]⟩

@[simp] theorem fromJet_apply (F : E →ₐ[R] Jet E) (h : ∀ a, (F a).fst = a) (a : E) : (fromJet F h).val a = (F a).snd := rfl

def evalEnd (a : E) : (E →ₗ[R] E) →ₗ[R] E where
  toFun F := F a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
end

section
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable (f : A →ₗ[R] PDAlgebra R A) (g : Derivation R A A →ₗ[R] PDAlgebra R A)

def LinearRelations : Prop := f 1 = 0 ∧
  (∀ a b, f (a*b) = f a*qi b + qi a*f b) ∧
  (∀ (a : A) s, g (a • s) = f a*qt s + qi a*g s) ∧
  (∀ s a, commut (g s) (qi a) + commut (qt s) (f a) = f (s a)) ∧
  (∀ s t, commut (g s) (qt t) + commut (qt s) (g t) = g ⁅s,t⁆)

theorem linear_to_jet (h : LinearRelations f g) : Relations (jetPair qi f) (jetPair qt g) := by
  have Q := qr (R := R) (A := A)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply TrivSqZeroExt.ext
    · exact Q.1
    · exact h.1
  · intro a b
    apply TrivSqZeroExt.ext
    · exact Q.2.1 a b
    · simpa only [jetPair_fst, jetPair_snd, jet_mul] using h.2.1 a b
  · intro a s
    apply TrivSqZeroExt.ext
    · exact Q.2.2.1 a s
    · simpa only [jetPair_fst, jetPair_snd, jet_mul] using h.2.2.1 a s
  · intro s a
    apply TrivSqZeroExt.ext
    · exact Q.2.2.2.1 s a
    · simp only [commut, TrivSqZeroExt.snd_sub, jetPair_fst, jetPair_snd, jet_mul]
      rw [← h.2.2.2.1 s a]
      unfold commut
      noncomm_ring
  · intro s t
    apply TrivSqZeroExt.ext
    · exact Q.2.2.2.2 s t
    · simp only [commut, TrivSqZeroExt.snd_sub, jetPair_fst, jetPair_snd, jet_mul]
      rw [← h.2.2.2.2 s t]
      unfold commut
      noncomm_ring

theorem general : LinearRelations f g ↔ ∃! d : algebraDerivations R (PDAlgebra R A),
    (∀ a, d.val (qi a) = f a) ∧ (∀ s, d.val (qt s) = g s) := by
  let D := PDAlgebra R A
  constructor
  · intro h
    let F := pdLift _ _ (linear_to_jet f g h)
    have hfi (a : A) : F (qi a) = ⟨qi a, f a⟩ := pdLift_qi _ _ _ a
    have hft (s : Derivation R A A) : F (qt s) = ⟨qt s, g s⟩ := pdLift_qt _ _ _ s
    have hh : (TrivSqZeroExt.fstHom R D D).comp F = AlgHom.id R D := by
      apply pd_ext
      · intro a; change (F (qi a)).fst = qi a; rw [hfi]; rfl
      · intro s; change (F (qt s)).fst = qt s; rw [hft]; rfl
    have hf (a : D) : (F a).fst = a := DFunLike.congr_fun hh a
    refine ⟨fromJet F hf, ⟨fun a => congrArg TrivSqZeroExt.snd (hfi a), fun s => congrArg TrivSqZeroExt.snd (hft s)⟩, ?_⟩
    rintro d ⟨hi, ht⟩
    have hd : drvJet d = F := by
      apply pd_ext
      · intro a; rw [hfi]; exact TrivSqZeroExt.ext rfl (hi a)
      · intro s; rw [hft]; exact TrivSqZeroExt.ext rfl (ht s)
    apply Subtype.ext
    exact LinearMap.ext fun a => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hd a)
  · rintro ⟨d, ⟨hi, ht⟩, _⟩
    have Q := qr (R := R) (A := A)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← hi, Q.1, drv_one]
    · intro a b; rw [← hi, ← hi, ← hi, Q.2.1, drv_mul]
    · intro a s; rw [← ht, ← hi, ← ht, Q.2.2.1, drv_mul]
    · intro s a
      have h := congrArg d.val (Q.2.2.2.1 s a)
      simpa only [drv_cm, hi, ht] using h
    · intro s t
      have h := congrArg d.val (Q.2.2.2.2 s t)
      simpa only [drv_cm, ht] using h
end

section
variable {R : Type*} [CommRing R] {E : Type*} [Ring E] [Algebra R E]
abbrev W (R : Type*) [CommRing R] := PDAlgebra R (Polynomial R)
noncomputable abbrev wx (R : Type*) [CommRing R] : W R := qi X
noncomputable abbrev wy (R : Type*) [CommRing R] : W R := qt derivative'

theorem wxwy : commut (wy R) (wx R) = 1 := by
  change commut (qt derivative') (qi X) = (1 : W R)
  rw [(qr (R := R) (A := Polynomial R)).2.2.2.1, derivative'_apply, derivative_X, (qr (R := R) (A := Polynomial R)).1]

theorem cm_aeval (x y : E) (h : commut y x = 1) (a : Polynomial R) :
    commut y (aeval x a) = aeval x (derivative a) := by
  induction a using Polynomial.induction_on with
  | C r => rw [aeval_C, derivative_C, map_zero, commut, Algebra.commutes r y, sub_self]
  | add p q hp hq => simp only [map_add, cm_add, hp, hq]
  | monomial n r ih =>
      rw [pow_succ, ← mul_assoc, map_mul, cm_mul, ih, aeval_X, h, mul_one]
      simp only [derivative_mul, derivative_X, mul_one, map_add, map_mul, aeval_X]

theorem field_eq (s : Derivation R (Polynomial R) (Polynomial R)) : s = s X • derivative' := by
  apply Polynomial.derivation_ext
  simp [Derivation.smul_apply, smul_eq_mul]

theorem field_eval (s : Derivation R (Polynomial R) (Polynomial R)) (a : Polynomial R) :
    s a = s X * derivative a :=
  (congrArg (fun t : Derivation R (Polynomial R) (Polynomial R) => t a) (field_eq s)).trans rfl

noncomputable def polyField (x y : E) : Derivation R (Polynomial R) (Polynomial R) →ₗ[R] E :=
  (LinearMap.mulRight R y).comp ((aeval x).toLinearMap.comp (mkDerivationEquiv R).symm.toLinearMap)

@[simp] theorem polyField_apply (x y : E) (s : Derivation R (Polynomial R) (Polynomial R)) :
    polyField x y s = aeval x (s X) * y := by simp [polyField]

theorem prod_cm (a b c : E) (h : a*b = b*a) : commut (a*c) b = a*commut c b := by
  unfold commut
  rw [← mul_assoc b a, ← h]
  noncomm_ring

theorem field_cm (a b y : E) (h : a*b = b*a) :
    commut (a*y) (b*y) = (a*commut y b-b*commut y a)*y := by
  simp only [commut, mul_sub, sub_mul, ← mul_assoc, h]
  noncomm_ring

theorem polyRelations (x y : E) (h : commut y x = 1) : Relations (R := R) (aeval x).toLinearMap (polyField x y) := by
  have m (a b : Polynomial R) : aeval x a * aeval x b = aeval x b * aeval x a := by
    rw [← map_mul, ← map_mul, mul_comm a b]
  refine ⟨map_one (aeval x), map_mul (aeval x), ?_, ?_, ?_⟩
  · intro a s
    simp only [polyField_apply, AlgHom.toLinearMap_apply, Derivation.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  · intro s a
    simp only [polyField_apply, AlgHom.toLinearMap_apply]
    rw [prod_cm _ _ _ (m _ _), cm_aeval x y h, field_eval s a, map_mul]
  · intro s t
    simp only [polyField_apply, Derivation.commutator_apply]
    rw [field_cm _ _ _ (m _ _), cm_aeval x y h, cm_aeval x y h, field_eval s (t X), field_eval t (s X), map_sub, map_mul, map_mul]

noncomputable def wLift (x y : E) (h : commut y x = 1) : W R →ₐ[R] E :=
  pdLift (aeval x).toLinearMap (polyField x y) (polyRelations x y h)

@[simp] theorem wLift_x (x y : E) (h : commut y x = 1) : wLift (R := R) x y h (wx R) = x := by
  unfold wLift wx
  rw [pdLift_qi]; exact aeval_X x

@[simp] theorem wLift_y (x y : E) (h : commut y x = 1) : wLift (R := R) x y h (wy R) = y := by
  unfold wLift wy
  rw [pdLift_qt, polyField_apply, derivative'_apply, derivative_X, map_one, one_mul]

theorem w_ext (F G : W R →ₐ[R] E) (hx : F (wx R) = G (wx R)) (hy : F (wy R) = G (wy R)) : F = G := by
  let Q := qr (R := R) (A := Polynomial R)
  let i : Polynomial R →ₐ[R] W R := AlgHom.ofLinearMap qi Q.1 Q.2.1
  have hi : F.comp i = G.comp i := Polynomial.algHom_ext hx
  have he (a : Polynomial R) : F (qi a) = G (qi a) := DFunLike.congr_fun hi a
  apply pd_ext F G he
  intro s
  rw [congrArg qt (field_eq s), Q.2.2.1, map_mul, map_mul, he, hy]
end

section
variable (R : Type*) [CommRing R]
abbrev Poly2 := Polynomial (Polynomial R)
noncomputable def opX : Module.End R (Poly2 R) := LinearMap.mulLeft R X
noncomputable def opY : Module.End R (Poly2 R) :=
  (derivative (R := Polynomial R)).restrictScalars R + LinearMap.mulLeft R (C X)

theorem op_rel : commut (opY R) (opX R) = 1 := by
  apply LinearMap.ext
  intro a
  change derivative (X*a) + C X*(X*a) - X*(derivative a+C X*a) = a
  rw [derivative_mul, derivative_X, one_mul]
  ring

theorem opX_pow (i : ℕ) (a : Poly2 R) : (opX R ^ i) a = X^i*a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_assoc]
    rfl

theorem opY_pow (j : ℕ) : (opY R ^ j) 1 = C (X^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    change derivative (C (X^j)) + C X * C (X^j) = C (X^(j+1))
    rw [derivative_C, zero_add, pow_succ', map_mul]

theorem op_coeff (i j k l : ℕ) :
    (((opX R^i * opY R^j) 1).coeff k).coeff l = if (i,j) = (k,l) then 1 else 0 := by
  rw [Module.End.mul_apply, opY_pow, opX_pow, mul_comm, C_mul_X_pow_eq_monomial, coeff_monomial]
  by_cases h : i = k
  · subst k; simp [coeff_X_pow, eq_comm]
  · simp [h]

variable {D : Type*} [Ring D] [Algebra R D]
def word (x y : D) (k : Idx) := x^k.1*y^k.2

noncomputable def evalOne : Module.End R (Poly2 R) →ₗ[R] Poly2 R where
  toFun F := F 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem independent_word (x y : D) (F : D →ₐ[R] Module.End R (Poly2 R))
    (hx : F x = opX R) (hy : F y = opY R) : LinearIndependent R (word x y) := by
  classical
  rw [linearIndependent_iff']
  intro s g H k hk
  let L : D →ₗ[R] R := (lcoeff R k.2).comp (((lcoeff (Polynomial R) k.1).restrictScalars R).comp
    ((evalOne R).comp F.toLinearMap))
  have LL (a : Idx) : L (word x y a) = if a = k then 1 else 0 := by
    change ((F (word x y a) 1).coeff k.1).coeff k.2 = _
    rw [word, map_mul, map_pow, map_pow, hx, hy]
    exact op_coeff R a.1 a.2 k.1 k.2
  have h := congrArg L H
  simp only [map_sum, map_smul, map_zero, LL] at h
  rw [Finset.sum_eq_single_of_mem k hk (fun a _ ha => by simp [ha])] at h
  simpa using h

theorem span_word (x y : D) (h : commut y x = 1)
    (univ : ∀ (S : Subalgebra R D) (a b : S), (a : D) = x → (b : D) = y →
      commut b a = 1 → ∃ F : D →ₐ[R] S, F x = a ∧ F y = b)
    (uniq : ∀ (F G : D →ₐ[R] D), F x = G x → F y = G y → F = G) :
    Submodule.span R (Set.range (word x y)) = ⊤ := by
  let M := Submodule.span R (Set.range (word x y))
  have mem (i j : ℕ) : word x y (i,j) ∈ M := Submodule.subset_span ⟨_,rfl⟩
  have hx (a : D) (ha : a ∈ M) : a*x ∈ M := by
    refine Submodule.span_induction (p := fun a _ => a*x ∈ M) ?_ (by simp [M]) ?_ ?_ ha
    · rintro _ ⟨⟨i,j⟩,rfl⟩
      cases j with
      | zero => simpa [word, pow_succ] using mem (i+1) 0
      | succ j =>
        have h' : y^(j+1)*x = x*y^(j+1) + (j+1) • y^j := by
          rw [← sub_eq_iff_eq_add']
          exact cm_pow_left x y h j
        change x^i*y^(j+1)*x ∈ M
        rw [mul_assoc, h', mul_add, mul_smul_comm, ← mul_assoc, ← pow_succ]
        exact M.add_mem (mem (i+1) (j+1)) (M.nsmul_mem (mem i j) (j+1))
    · intro a b _ _ ha hb
      rw [add_mul]; exact M.add_mem ha hb
    · intro r a _ ha
      rw [smul_mul_assoc]; exact M.smul_mem r ha
  have hy (a : D) (ha : a ∈ M) : a*y ∈ M := by
    refine Submodule.span_induction (p := fun a _ => a*y ∈ M) ?_ (by simp [M]) ?_ ?_ ha
    · rintro _ ⟨⟨i,j⟩,rfl⟩
      simpa only [word, pow_succ y j, mul_assoc] using mem i (j+1)
    · intro a b _ _ ha hb
      rw [add_mul]; exact M.add_mem ha hb
    · intro r a _ ha
      rw [smul_mul_assoc]; exact M.smul_mem r ha
  have step (z : D) (hz : ∀ a ∈ M, a*z ∈ M) (a : D) (ha : a ∈ M) (n : ℕ) : a*z^n ∈ M := by
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [pow_succ, ← mul_assoc]; exact hz _ ih
  have hm (a b : D) (ha : a ∈ M) (hb : b ∈ M) : a*b ∈ M := by
    refine Submodule.span_induction (p := fun b _ => a*b ∈ M) ?_ (by simp [M]) ?_ ?_ hb
    · rintro _ ⟨⟨i,j⟩,rfl⟩
      rw [word, ← mul_assoc]
      exact step y hy _ (step x hx a ha i) j
    · intro b c _ _ hb hc
      rw [mul_add]; exact M.add_mem hb hc
    · intro r b _ hb
      rw [mul_smul_comm]; exact M.smul_mem r hb
  have h1 : (1 : D) ∈ M := by simpa [word] using mem 0 0
  let S : Subalgebra R D := { M with
    mul_mem' := fun ha hb => hm _ _ ha hb
    algebraMap_mem' := fun r => by simpa [Algebra.smul_def] using M.smul_mem r h1 }
  let a : S := ⟨x, by change x ∈ M; simpa [word] using mem 1 0⟩
  let b : S := ⟨y, by change y ∈ M; simpa [word] using mem 0 1⟩
  obtain ⟨F, hF1, hF2⟩ := univ S a b rfl rfl (Subtype.ext h)
  have he : S.val.comp F = AlgHom.id R D := uniq _ _ (congrArg Subtype.val hF1) (congrArg Subtype.val hF2)
  apply top_unique
  intro d _
  have hd : (F d : D) = d := DFunLike.congr_fun he d
  rw [← hd]
  exact (F d).property
end

section
variable (R : Type*) [CommRing R]

theorem wi : LinearIndependent R (word (wx R) (wy R)) :=
  independent_word R _ _ (wLift (opX R) (opY R) (op_rel R)) (wLift_x _ _ _) (wLift_y _ _ _)

theorem ws : Submodule.span R (Set.range (word (wx R) (wy R))) = ⊤ := by
  apply span_word R _ _ wxwy
  · intro S a b ha hb h
    refine ⟨wLift a b h, ?_, ?_⟩
    · exact wLift_x a b h
    · exact wLift_y a b h
  · exact w_ext

noncomputable def wb : Module.Basis Idx R (W R) := Module.Basis.mk (wi R) (ws R).ge

@[simp] theorem wb_apply (i j : ℕ) : wb R (i,j) = wx R ^ i * wy R ^ j := by
  exact Module.Basis.mk_apply _ _ _
end

section
variable {R D : Type*} [CommRing R] [Ring D] [Algebra R D]

theorem coord_dx (x y : D) (h : commut y x = 1)
    (B : Module.Basis Idx R D) (hB : ∀ i j, B (i,j) = x^i*y^j) (a : D) (k : Idx) :
    B.repr (commut y a) k = (k.1+1 : ℕ) • B.repr a (k.1+1,k.2) := by
  let L := (B.coord k).comp (LinearMap.mulLeft R y - LinearMap.mulRight R y)
  have hh : L = (k.1+1 : ℕ) • B.coord (k.1+1,k.2) := by
    apply B.ext
    rintro ⟨i,j⟩
    have hy : commut y (y^j) = 0 := sub_eq_zero.mpr (Commute.refl y |>.pow_right j).eq
    change B.coord k (commut y (B (i,j))) = (k.1+1 : ℕ) • B.coord (k.1+1,k.2) (B (i,j))
    nth_rewrite 1 [hB i j]
    rw [cm_mul, hy, mul_zero, add_zero]
    cases i with
    | zero => simp [commut, Prod.mk.injEq]
    | succ i =>
      rw [cm_pow x y h, smul_mul_assoc, ← hB i j]
      rcases k with ⟨k,l⟩
      simp only [map_nsmul, Module.Basis.coord_apply, Module.Basis.repr_self_apply, Prod.mk.injEq, Nat.succ.injEq]
      by_cases he : i = k ∧ j = l
      · obtain ⟨rfl,rfl⟩ := he; simp
      · simp [he]
  exact DFunLike.congr_fun hh a

theorem coord_dy (x y : D) (h : commut y x = 1)
    (B : Module.Basis Idx R D) (hB : ∀ i j, B (i,j) = x^i*y^j) (a : D) (k : Idx) :
    B.repr (commut a x) k = (k.2+1 : ℕ) • B.repr a (k.1,k.2+1) := by
  let L := (B.coord k).comp (LinearMap.mulRight R x - LinearMap.mulLeft R x)
  have hh : L = (k.2+1 : ℕ) • B.coord (k.1,k.2+1) := by
    apply B.ext
    rintro ⟨i,j⟩
    have hx : commut (x^i) x = 0 := sub_eq_zero.mpr (Commute.refl x |>.pow_left i).eq
    change B.coord k (commut (B (i,j)) x) = (k.2+1 : ℕ) • B.coord (k.1,k.2+1) (B (i,j))
    nth_rewrite 1 [hB i j]
    rw [cm_mul_left, hx, zero_mul, add_zero]
    cases j with
    | zero => simp [commut, Prod.mk.injEq]
    | succ j =>
      rw [cm_pow_left x y h, mul_smul_comm, ← hB i j]
      rcases k with ⟨k,l⟩
      simp only [map_nsmul, Module.Basis.coord_apply, Module.Basis.repr_self_apply, Prod.mk.injEq, Nat.succ.injEq]
      by_cases he : i = k ∧ j = l
      · obtain ⟨rfl,rfl⟩ := he; simp
      · simp [he]
  exact DFunLike.congr_fun hh a
end

section
variable (R : Type*) [CommRing R]
abbrev Coefs := Idx →₀ R
abbrev Ki (k : Idx) := ↥(coefficientKernel R (k.1+1) (k.2+1))

theorem ki_mem (k : Idx) (a b : R) : (a,b) ∈ coefficientKernel R (k.1+1) (k.2+1) ↔
    (k.1+1 : ℕ) • a + (k.2+1 : ℕ) • b = 0 := by
  change (↑(k.1+1) : R) • a + (↑(k.2+1) : R) • b = 0 ↔ _
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

def Good : Submodule R (Coefs R × Coefs R) where
  carrier := {z | ∀ k : Idx, (z.1 (k.1+1,k.2), z.2 (k.1,k.2+1)) ∈ coefficientKernel R (k.1+1) (k.2+1)}
  zero_mem' := fun k => (coefficientKernel R (k.1+1) (k.2+1)).zero_mem
  add_mem' := fun ha hb k => (coefficientKernel R (k.1+1) (k.2+1)).add_mem (ha k) (hb k)
  smul_mem' := fun r _ ha k => (coefficientKernel R (k.1+1) (k.2+1)).smul_mem r (ha k)

@[simp] theorem pull_apply {α β : Type*} (f : α → β) (h : Function.Injective f) (u : β →₀ R) (a : α) :
    Finsupp.lcomapDomain (R := R) f h u a = u (f a) := by
  rw [Finsupp.lcomapDomain_apply, Finsupp.comapDomain_apply]

theorem shiftF_inj : Function.Injective (fun k : Idx => (k.1+1,k.2)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa using h

theorem shiftG_inj : Function.Injective (fun k : Idx => (k.1,k.2+1)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa using h

noncomputable def interior (z : Good R) : DirectSum Idx (Ki R) := by
  let f := Finsupp.lcomapDomain (R := R) _ shiftF_inj z.val.1
  let g := Finsupp.lcomapDomain (R := R) _ shiftG_inj z.val.2
  exact DFinsupp.mk (f.support ∪ g.support) (fun k => ⟨(z.val.1 (k.val.1+1,k.val.2), z.val.2 (k.val.1,k.val.2+1)), z.property k.val⟩)

@[simp] theorem interior_val (z : Good R) (k : Idx) : (interior R z k).val = (z.val.1 (k.1+1,k.2), z.val.2 (k.1,k.2+1)) := by
  classical
  unfold interior
  dsimp only
  rw [DFinsupp.mk_apply]
  split
  · rfl
  · rename_i h
    simp only [Finset.mem_union, not_or, Finsupp.mem_support_iff, not_not] at h
    have h1 := (pull_apply R _ shiftF_inj z.val.1 k).symm.trans h.1
    have h2 := (pull_apply R _ shiftG_inj z.val.2 k).symm.trans h.2
    change _ = (z.val.1 (k.1+1,k.2), z.val.2 (k.1,k.2+1))
    exact Prod.ext h1.symm h2.symm

noncomputable def pack : Good R →ₗ[R] ((Polynomial R × Polynomial R) × DirectSum Idx (Ki R)) := by
  let L := (basisMonomials R).repr.symm.toLinearMap
  let f := Finsupp.lcomapDomain (fun j : ℕ => ((0 : ℕ),j)) (by intro a b h; simpa using h) (R := R) (M := R)
  let g := Finsupp.lcomapDomain (fun i : ℕ => (i,(0 : ℕ))) (by intro a b h; simpa using h) (R := R) (M := R)
  refine { toFun := fun z => ((L (f z.val.1), L (g z.val.2)), interior R z), map_add' := ?_, map_smul' := ?_ }
  · intro a b
    apply Prod.ext
    · apply Prod.ext
      · change L (f (a.val.1 + b.val.1)) = L (f a.val.1) + L (f b.val.1)
        simp only [map_add]
      · change L (g (a.val.2 + b.val.2)) = L (g a.val.2) + L (g b.val.2)
        simp only [map_add]
    · apply DFinsupp.ext
      intro k
      apply Subtype.ext
      change (interior R (a+b) k).val = (interior R a k + interior R b k).val
      rw [interior_val]
      change _ = (interior R a k).val + (interior R b k).val
      rw [interior_val, interior_val]
      rfl
  · intro r a
    apply Prod.ext
    · apply Prod.ext
      · change L (f (r • a.val.1)) = r • L (f a.val.1)
        simp only [map_smul]
      · change L (g (r • a.val.2)) = r • L (g a.val.2)
        simp only [map_smul]
    · apply DFinsupp.ext
      intro k
      apply Subtype.ext
      change (interior R (r • a) k).val = r • (interior R a k).val
      rw [interior_val, interior_val]
      rfl

theorem basis_coeff (p : Polynomial R) (i : ℕ) : (basisMonomials R).repr p i = p.coeff i := rfl

@[simp] theorem pack_f (z : Good R) (j : ℕ) : (pack R z).1.1.coeff j = z.val.1 (0,j) := by
  change ((basisMonomials R).repr.symm _).coeff j = _
  rw [← basis_coeff, LinearEquiv.apply_symm_apply]
  exact pull_apply R (fun j : ℕ => (0,j)) _ z.val.1 j
@[simp] theorem pack_g (z : Good R) (i : ℕ) : (pack R z).1.2.coeff i = z.val.2 (i,0) := by
  change ((basisMonomials R).repr.symm _).coeff i = _
  rw [← basis_coeff, LinearEquiv.apply_symm_apply]
  exact pull_apply R (fun i : ℕ => (i,0)) _ z.val.2 i
@[simp] theorem pack_int (z : Good R) (k : Idx) : ((pack R z).2 k).val = (z.val.1 (k.1+1,k.2), z.val.2 (k.1,k.2+1)) := interior_val R z k

theorem pack_injective : Function.Injective (pack R) := by
  intro a b h
  apply Subtype.ext
  apply Prod.ext <;> apply Finsupp.ext <;> rintro ⟨i,j⟩
  · cases i with
    | zero => simpa only [pack_f] using congrArg (fun t => t.1.1.coeff j) h
    | succ i => exact congrArg Prod.fst ((pack_int R a (i,j)).symm.trans ((congrArg (fun t => (t.2 (i,j)).val) h).trans (pack_int R b (i,j))))
  · cases j with
    | zero => simpa only [pack_g] using congrArg (fun t => t.1.2.coeff i) h
    | succ j => exact congrArg Prod.snd ((pack_int R a (i,j)).symm.trans ((congrArg (fun t => (t.2 (i,j)).val) h).trans (pack_int R b (i,j))))

noncomputable def unfoldF (p : Polynomial R) (z : DirectSum Idx (Ki R)) : Coefs R := by
  classical
  refine Finsupp.onFinset (p.support.image (fun j => (0,j)) ∪ z.support.image (fun k => (k.1+1,k.2)))
    (fun k => match k.1 with | 0 => p.coeff k.2 | i+1 => (z (i,k.2)).val.1) ?_
  rintro ⟨i,j⟩ h
  cases i with
  | zero => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr h))
  | succ i =>
    have hz : (i,j) ∈ z.support := DFinsupp.mem_support_iff.mpr (fun hz => h (congrArg (fun k : Ki R (i,j) => k.val.1) hz))
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun k : Idx => (k.1+1,k.2)) hz)

noncomputable def unfoldG (p : Polynomial R) (z : DirectSum Idx (Ki R)) : Coefs R := by
  classical
  refine Finsupp.onFinset (p.support.image (fun i => (i,0)) ∪ z.support.image (fun k => (k.1,k.2+1)))
    (fun k => match k.2 with | 0 => p.coeff k.1 | j+1 => (z (k.1,j)).val.2) ?_
  rintro ⟨i,j⟩ h
  cases j with
  | zero => exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr h))
  | succ j =>
    have hz : (i,j) ∈ z.support := DFinsupp.mem_support_iff.mpr (fun hz => h (congrArg (fun k : Ki R (i,j) => k.val.2) hz))
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun k : Idx => (k.1,k.2+1)) hz)

theorem pack_surjective : Function.Surjective (pack R) := by
  rintro ⟨⟨f,g⟩,z⟩
  let t : Good R := ⟨(unfoldF R f z, unfoldG R g z), fun k => (z k).property⟩
  refine ⟨t, Prod.ext (Prod.ext ?_ ?_) ?_⟩
  · apply Polynomial.ext
    intro j
    rw [pack_f]
    rfl
  · apply Polynomial.ext
    intro i
    rw [pack_g]
    rfl
  · apply DFinsupp.ext
    intro k
    apply Subtype.ext
    rw [pack_int]
    rfl

noncomputable def toGood : algebraDerivations R (W R) →ₗ[R] Good R := by
  let B := wb R
  let F : algebraDerivations R (W R) →ₗ[R] Coefs R × Coefs R :=
    (B.repr.toLinearMap.comp ((evalEnd (R := R) (wx R)).comp (algebraDerivations R (W R)).subtype)).prod
      (B.repr.toLinearMap.comp ((evalEnd (R := R) (wy R)).comp (algebraDerivations R (W R)).subtype))
  refine F.codRestrict (Good R) ?_
  intro d k
  apply (ki_mem R k _ _).mpr
  have hd := drv_cm d (wy R) (wx R)
  rw [wxwy, drv_one] at hd
  have hk := congrArg (B.coord k) hd.symm
  simp only [map_add, map_zero, Module.Basis.coord_apply,
    coord_dx (wx R) (wy R) wxwy B (wb_apply R), coord_dy (wx R) (wy R) wxwy B (wb_apply R)] at hk
  exact (add_comm _ _).trans hk

@[simp] theorem toGood_apply (d : algebraDerivations R (W R)) :
    (toGood R d).val = ((wb R).repr (d.val (wx R)), (wb R).repr (d.val (wy R))) := rfl

theorem toGood_inj : Function.Injective (toGood R) := by
  intro d e h
  have h' := congrArg Subtype.val h
  rw [toGood_apply, toGood_apply] at h'
  have he : drvJet d = drvJet e := by
    apply w_ext
    · exact TrivSqZeroExt.ext rfl ((wb R).repr.injective (congrArg Prod.fst h'))
    · exact TrivSqZeroExt.ext rfl ((wb R).repr.injective (congrArg Prod.snd h'))
  apply Subtype.ext
  exact LinearMap.ext fun a => congrArg TrivSqZeroExt.snd (DFunLike.congr_fun he a)

theorem toGood_surj : Function.Surjective (toGood R) := by
  intro z
  let B := wb R
  let x := wx R
  let y := wy R
  let f := B.repr.symm z.val.1
  let g := B.repr.symm z.val.2
  have hf : B.repr f = z.val.1 := B.repr.apply_symm_apply _
  have hg : B.repr g = z.val.2 := B.repr.apply_symm_apply _
  have H : commut g x + commut y f = 0 := by
    apply (B.forall_coord_eq_zero_iff).mp
    intro k
    simp only [map_add, Module.Basis.coord_apply, coord_dx x y wxwy B (wb_apply R),
      coord_dy x y wxwy B (wb_apply R), hf, hg]
    rw [add_comm]
    exact (ki_mem R k _ _).mp (z.property k)
  let a : Jet (W R) := ⟨x,f⟩
  let b : Jet (W R) := ⟨y,g⟩
  have hj : commut b a = 1 := by
    apply TrivSqZeroExt.ext
    · exact wxwy
    · change ((b*a-a*b) : Jet (W R)).snd = 0
      simp only [TrivSqZeroExt.snd_sub, jet_mul]
      change (g*x + y*f) - (f*y + x*g) = 0
      rw [← H]
      unfold commut
      noncomm_ring
  let F := wLift (R := R) a b hj
  have h1 : F x = a := wLift_x a b hj
  have h2 : F y = b := wLift_y a b hj
  have hF : (TrivSqZeroExt.fstHom R (W R) (W R)).comp F = AlgHom.id R (W R) := by
    apply w_ext
    · exact congrArg TrivSqZeroExt.fst h1
    · exact congrArg TrivSqZeroExt.fst h2
  have hfF (u : W R) : (F u).fst = u := DFunLike.congr_fun hF u
  refine ⟨fromJet F hfF, ?_⟩
  apply Subtype.ext
  change (B.repr (F x).snd, B.repr (F y).snd) = z.val
  rw [h1, h2]
  exact Prod.ext hf hg

noncomputable def answerEquiv : algebraDerivations R (W R) ≃ₗ[R] ((Polynomial R × Polynomial R) × DirectSum Idx (Ki R)) :=
  (LinearEquiv.ofBijective (toGood R) ⟨toGood_inj R, toGood_surj R⟩).trans
    (LinearEquiv.ofBijective (pack R) ⟨pack_injective R, pack_surjective R⟩)

theorem answerCoeffs (d : algebraDerivations R (W R)) :
    (∀ j : ℕ, (answerEquiv R d).1.1.coeff j = (wb R).repr (d.val (wx R)) (0,j)) ∧
    (∀ i : ℕ, (answerEquiv R d).1.2.coeff i = (wb R).repr (d.val (wy R)) (i,0)) ∧
    (∀ i j : ℕ, ((answerEquiv R d).2 (i,j)).val =
      ((wb R).repr (d.val (wx R)) (i+1,j), (wb R).repr (d.val (wy R)) (i,j+1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    change (pack R (toGood R d)).1.1.coeff j = _
    rw [pack_f, toGood_apply]
  · intro i
    change (pack R (toGood R d)).1.2.coeff i = _
    rw [pack_g, toGood_apply]
  · intro i j
    change ((pack R (toGood R d)).2 (i,j)).val = _
    rw [pack_int, toGood_apply]
end
end OMA.S_mo_362531

open OMA.S_mo_362531

theorem OMA.solution : type_of% @OMA.S_mo_362531.main := by
  constructor
  · intro R A _ _ _ _
    exact general
  · intro p n _ _
    exact ⟨wb _, wb_apply _, answerEquiv _, answerCoeffs _⟩