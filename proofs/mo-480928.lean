import OMAStatements.S_mo_480928
import Mathlib
-- Credit: @pankajarm

namespace OMA.X480

open OMA.S_mo_480928

theorem tti_ext {K : TTCat} (I J : ThickTensorIdeal K) (h : ∀ a, I.mem a ↔ J.mem a) : I = J := by
  have : I.mem = J.mem := funext fun a => propext (h a)
  cases I; cases J; simp only at this; subst this; rfl

theorem prime_ext {K : TTCat} (P Q : PrimeIdeal K) (h : ∀ a, P.ideal.mem a ↔ Q.ideal.mem a) :
    P = Q := by
  have := tti_ext P.ideal Q.ideal h
  cases P; cases Q; simp only at this; subst this; rfl

def primeOfSupport (K : TTCat) {X : Type} (σ : SupportData K X) (x : X) : PrimeIdeal K where
  ideal :=
    { mem := fun a => σ.vanish a x
      mem_zero := σ.vanish_zero x
      mem_shift := fun a h => (σ.vanish_shift a x).2 h
      mem_unshift := fun a h => by
        rw [← σ.vanish_shift, K.shift_unshift]; exact h
      mem_cone := fun a b c hc ha hb => σ.vanish_cone a b c x hc ha hb
      mem_summand_left := fun a b h => ((σ.vanish_biproduct a b x).1 h).1
      mem_summand_right := fun a b h => ((σ.vanish_biproduct a b x).1 h).2
      mem_biproduct := fun a b ha hb => (σ.vanish_biproduct a b x).2 ⟨ha, hb⟩
      mem_tensor := fun a b ha => (σ.vanish_tensor a b x).2 (Or.inl ha) }
  proper := σ.vanish_one x
  prime := fun a b h => (σ.vanish_tensor a b x).1 h

def canonSupport (K : TTCat) : SupportData K (PrimeIdeal K) where
  vanish a P := P.ideal.mem a
  vanish_zero P := P.ideal.mem_zero
  vanish_one P := P.proper
  vanish_shift a P := ⟨fun h => by
      have := P.ideal.mem_unshift _ h; rwa [K.unshift_shift] at this,
    fun h => P.ideal.mem_shift a h⟩
  vanish_biproduct a b P := ⟨fun h => ⟨P.ideal.mem_summand_left a b h,
    P.ideal.mem_summand_right a b h⟩, fun h => P.ideal.mem_biproduct a b h.1 h.2⟩
  vanish_tensor a b P := ⟨fun h => P.prime a b h, fun h => h.elim
    (fun h => P.ideal.mem_tensor a b h)
    (fun h => by rw [K.tensor_comm]; exact P.ideal.mem_tensor b a h)⟩
  vanish_cone a b c P hc ha hb := P.ideal.mem_cone a b c hc ha hb

def spcMap {K₁ K₂ : TTCat} (F : TTFunctor K₁ K₂) (Q : PrimeIdeal K₂) : PrimeIdeal K₁ where
  ideal :=
    { mem := fun a => Q.ideal.mem (F.map a)
      mem_zero := by rw [F.map_zero]; exact Q.ideal.mem_zero
      mem_shift := fun a h => by rw [F.map_shift]; exact Q.ideal.mem_shift _ h
      mem_unshift := fun a h => by rw [F.map_unshift]; exact Q.ideal.mem_unshift _ h
      mem_cone := fun a b c hc ha hb => Q.ideal.mem_cone _ _ _ (F.map_cone a b c hc) ha hb
      mem_summand_left := fun a b h => by
        rw [F.map_biproduct] at h; exact Q.ideal.mem_summand_left _ _ h
      mem_summand_right := fun a b h => by
        rw [F.map_biproduct] at h; exact Q.ideal.mem_summand_right _ _ h
      mem_biproduct := fun a b ha hb => by
        rw [F.map_biproduct]; exact Q.ideal.mem_biproduct _ _ ha hb
      mem_tensor := fun a b ha => by rw [F.map_tensor]; exact Q.ideal.mem_tensor _ _ ha }
  proper := by
    show ¬ Q.ideal.mem (F.map K₁.one)
    rw [F.map_one]; exact Q.proper
  prime := fun a b h => by
    change Q.ideal.mem (F.map (K₁.tensor a b)) at h
    rw [F.map_tensor] at h; exact Q.prime _ _ h

def shiftEquiv (K : TTCat) : Equiv.Perm K.Obj where
  toFun := K.shift
  invFun := K.unshift
  left_inv := K.unshift_shift
  right_inv := K.shift_unshift

theorem shiftNat_eq (K : TTCat) (n : ℕ) (a : K.Obj) : shiftNat K n a = (shiftEquiv K ^ n) a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← ih]; rfl

theorem unshiftNat_eq (K : TTCat) (n : ℕ) (a : K.Obj) :
    unshiftNat K n a = ((shiftEquiv K)⁻¹ ^ n) a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← ih]; rfl

theorem shiftInt_eq (K : TTCat) (n : ℤ) (a : K.Obj) : shiftInt K n a = (shiftEquiv K ^ n) a := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, ← shiftNat_eq]; rfl
  | negSucc n => rw [zpow_negSucc, ← inv_pow, ← unshiftNat_eq]; rfl

theorem tensor_unshift_left (K : TTCat) (a b : K.Obj) :
    K.tensor (K.unshift a) b = K.unshift (K.tensor a b) := by
  have := K.tensor_shift_left (K.unshift a) b
  rw [K.shift_unshift] at this
  rw [this, K.unshift_shift]

theorem tensor_zpow_left (K : TTCat) (m : ℤ) : ∀ (a b : K.Obj),
    K.tensor ((shiftEquiv K ^ m) a) b = (shiftEquiv K ^ m) (K.tensor a b) := by
  induction m using Int.induction_on with
  | zero => intro a b; rfl
  | succ m ih =>
    intro a b
    rw [zpow_add_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    congr 1
    exact K.tensor_shift_left a b
  | pred m ih =>
    intro a b
    rw [zpow_sub_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
    congr 1
    exact tensor_unshift_left K a b

def phiPic (K : TTCat) (n : ℤ) : PicardElem K where
  obj := shiftInt K n K.one
  inv := shiftInt K (-n) K.one
  mul_inv := by
    rw [shiftInt_eq, shiftInt_eq, tensor_zpow_left, K.tensor_one_left, ← Equiv.Perm.mul_apply,
      ← zpow_add, add_neg_cancel, zpow_zero]; rfl

theorem picSupp (K : TTCat) (u : PicardElem K) (P : PrimeIdeal K) : balmerSupp K u.obj P := by
  intro h
  apply P.proper
  rw [← u.mul_inv]
  exact P.ideal.mem_tensor _ _ h

/-! The concrete example. -/

abbrev EObj : Type := (ℤ × ℤ) × (Bool × Bool)

def exK : TTCat where
  Obj := EObj
  zero := ((0, 0), (false, false))
  one := ((0, 0), (true, true))
  shift x := (x.1 + (1, 0), x.2)
  unshift x := (x.1 - (1, 0), x.2)
  shift_unshift x := by simp
  unshift_shift x := by simp
  biproduct x y := (x.1 + y.1, (x.2.1 || y.2.1, x.2.2 || y.2.2))
  tensor x y := (x.1 + y.1, (x.2.1 && y.2.1, x.2.2 && y.2.2))
  tensor_assoc a b c := by
    simp only [add_assoc, Bool.and_assoc]
  tensor_comm a b := by
    simp only [add_comm, Bool.and_comm]
  tensor_one_left a := by
    obtain ⟨⟨p, q⟩, s⟩ := a
    simp
  tensor_shift_left a b := by
    simp only [add_right_comm]
  cone _ _ _ := False

def exP (i : Bool) : PrimeIdeal exK where
  ideal :=
    { mem := fun x : EObj => (if i then x.2.2 else x.2.1) = false
      mem_zero := by cases i <;> rfl
      mem_shift := fun a h => h
      mem_unshift := fun a h => h
      mem_cone := fun _ _ _ h => h.elim
      mem_summand_left := fun a b h => by
        cases i <;> simp_all [exK]
      mem_summand_right := fun a b h => by
        cases i <;> simp_all [exK]
      mem_biproduct := fun a b ha hb => by
        cases i <;> simp_all [exK]
      mem_tensor := fun a b ha => by
        cases i <;> simp_all [exK] }
  proper := by cases i <;> simp [exK]
  prime := fun a b h => by
    cases i <;> exact Bool.and_eq_false_iff.mp h

theorem exP_mem (i : Bool) (x : EObj) :
    (exP i).ideal.mem x ↔ (if i then x.2.2 else x.2.1) = false := Iff.rfl

theorem ex_classify (P : PrimeIdeal exK) : P = exP false ∨ P = exP true := by
  have key : exK.tensor (((0, 0), (true, false)) : EObj) (((0, 0), (false, true)) : EObj)
      = exK.zero := rfl
  have hz := P.ideal.mem_zero
  rw [← key] at hz
  rcases P.prime _ _ hz with ha | hb
  · right
    apply prime_ext
    revert P
    show ∀ P : PrimeIdeal exK, _ → _ → ∀ x : EObj, P.ideal.mem x ↔ x.2.2 = false
    intro P hz ha x
    constructor
    · intro hx
      by_contra hne
      have h2 : x.2.2 = true := by simpa using hne
      have h3 := P.ideal.mem_tensor x (-x.1, (true, true)) hx
      have h4 := P.ideal.mem_biproduct _ _ h3 ha
      apply P.proper
      convert h4 using 1
      show ((0, 0), (true, true)) = (x.1 + -x.1 + (0, 0), ((x.2.1 && true) || true,
        (x.2.2 && true) || false))
      simp [h2]
    · intro hx
      have h3 := P.ideal.mem_tensor _ (x.1, (x.2.1, true)) ha
      have heq : exK.tensor (((0, 0), (true, false)) : EObj) ((x.1, (x.2.1, true)) : EObj) = x := by
        show ((0, 0) + x.1, (true && x.2.1, false && true)) = x
        rw [← hx]; simp only [Bool.true_and, Bool.false_and, Bool.and_true]
        obtain ⟨⟨p, q⟩, s⟩ := x
        simp
      exact heq ▸ h3
  · left
    apply prime_ext
    revert P
    show ∀ P : PrimeIdeal exK, _ → _ → ∀ x : EObj, P.ideal.mem x ↔ x.2.1 = false
    intro P hz hb x
    constructor
    · intro hx
      by_contra hne
      have h2 : x.2.1 = true := by simpa using hne
      have h3 := P.ideal.mem_tensor x (-x.1, (true, true)) hx
      have h4 := P.ideal.mem_biproduct _ _ h3 hb
      apply P.proper
      convert h4 using 1
      show ((0, 0), (true, true)) = (x.1 + -x.1 + (0, 0), ((x.2.1 && true) || false,
        (x.2.2 && true) || true))
      simp [h2]
    · intro hx
      have h3 := P.ideal.mem_tensor _ (x.1, (true, x.2.2)) hb
      have heq : exK.tensor (((0, 0), (false, true)) : EObj) ((x.1, (true, x.2.2)) : EObj) = x := by
        show ((0, 0) + x.1, (false && true, true && x.2.2)) = x
        rw [← hx]; simp only [Bool.true_and, Bool.false_and, Bool.and_true]
        obtain ⟨⟨p, q⟩, s⟩ := x
        simp
      exact heq ▸ h3

def exE (p : ℤ × ℤ) : PicardElem exK where
  obj := (p, (true, true))
  inv := (-p, (true, true))
  mul_inv := by
    show (p + -p, (true && true, true && true)) = ((0, 0), (true, true))
    simp; rfl

end OMA.X480

open OMA.S_mo_480928 OMA.X480 in
theorem OMA.solution : type_of% @OMA.S_mo_480928.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro K
    refine ⟨⟨canonSupport K, fun a P => Iff.rfl⟩, ?_⟩
    intro X σ
    refine ⟨primeOfSupport K σ, fun a x => Iff.rfl, ?_⟩
    intro g hg
    funext x
    apply prime_ext
    intro a
    exact (hg a x).symm
  · intro K
    refine ⟨?_, ?_, ?_⟩
    · intro C a h P hC
      rcases P.prime a a (h P hC) with h1 | h1 <;> exact h1
    · intro I C
      exact ⟨fun h a ha P hC => h P hC a ha, fun h P hC a ha => h a ha P hC⟩
    · intro I hI
      apply tti_ext
      intro a
      exact ⟨fun h => hI a h, fun h P hP => hP a h⟩
  · intro K₁ K₂ F
    exact ⟨spcMap F, fun a Q => Iff.rfl⟩
  · intro K
    refine ⟨?_, picSupp K, ?_, ?_⟩
    · intro u v w
      refine ⟨K.tensor_assoc _ _ _, K.tensor_comm _ _, K.tensor_one_left _, u.mul_inv⟩
    · intro u a P
      constructor
      · intro h ha
        apply h
        rw [K.tensor_comm]
        exact P.ideal.mem_tensor _ _ ha
      · intro h hua
        rcases P.prime _ _ hua with h1 | h1
        · exact picSupp K u P h1
        · exact h h1
    · refine ⟨phiPic K, fun n => rfl, ?_⟩
      intro m n
      show shiftInt K (m + n) K.one = K.tensor (shiftInt K m K.one) (shiftInt K n K.one)
      rw [shiftInt_eq, shiftInt_eq, shiftInt_eq, tensor_zpow_left, K.tensor_one_left,
        zpow_add, Equiv.Perm.mul_apply]
  · refine ⟨exK, exP false, exP true, ?_, ex_classify, ?_⟩
    · intro h
      have : (exP false).ideal.mem (((0, 0), (false, true)) : EObj) := rfl
      rw [h, exP_mem] at this
      simp at this
    · refine ⟨exE, ?_, ?_, ?_⟩
      · intro p q; rfl
      · intro p q h
        have := congrArg Prod.fst h
        exact this
      · intro u
        obtain ⟨o, i, h⟩ := u
        change EObj at o i
        refine ⟨o.1, ?_⟩
        change (o.1 + i.1, (o.2.1 && i.2.1, o.2.2 && i.2.2))
          = ((0, 0), (true, true)) at h
        simp only [Prod.mk.injEq, Bool.and_eq_true] at h
        show (o.1, (true, true)) = o
        exact Prod.ext rfl (Prod.ext h.2.1.1.symm h.2.2.1.symm)
