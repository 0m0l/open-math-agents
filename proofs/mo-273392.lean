import OMAStatements.S_mo_273392
import Mathlib

-- Problem: mo-273392
-- Upstream: https://mathoverflow.net/questions/273392
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_273392
open OMA.S_mo_273392
variable {R : OMA.S_mo_273392.CommRing} {n r : Nat}
abbrev V (m : Nat) := Fin m → Bool
def e (m : Nat) : V m := fun _ => false
variable (b : Fin n → Nat × Nat)

lemma az (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

lemma cancel (a : R.Carrier) (h : a = R.add a a) : a = R.zero := by
  have t := congrArg (fun x => R.add x (R.neg a)) h
  simpa only [R.add_neg, R.add_assoc, az, eq_comm] using t

lemma mz (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply cancel
  rw [← R.left_distrib, R.zero_add]

lemma zm (a : R.Carrier) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, mz]

lemma mo (a : R.Carrier) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

lemma sz (k : Nat) : rsign R k R.zero = R.zero := by
  have h := R.add_neg R.zero
  rw [R.zero_add] at h
  simp [rsign, h]

lemma unsign (k : Nat) (a : R.Carrier) (h : rsign R k a = R.zero) : a = R.zero := by
  unfold rsign at h
  split at h
  · exact h
  · simpa only [h, az] using R.add_neg a

lemma sub (A B : V n) : isSub A B = true ↔ ∀ i, A i = true → B i = true := by
  induction n with
  | zero => simp [isSub]
  | succ n ih =>
    rw [isSub, Bool.and_eq_true, ih, Fin.forall_fin_succ]
    cases ha : A 0 <;> simp [ha]

lemma basis (R : OMA.S_mo_273392.CommRing) (A B : V n) :
    extBasis R A B = if A = B then R.one else R.zero := by
  have h : (isSub A B && isSub B A) = true ↔ A = B := by
    rw [Bool.and_eq_true, sub, sub]
    constructor
    · rintro ⟨p,q⟩
      exact funext fun i => Bool.eq_iff_iff.mpr ⟨p i,q i⟩
    · rintro rfl
      simp
  simp only [extBasis, h]

lemma dj (A B : V n) : isDisjoint A B = true ↔ ∀ i, A i = true → B i = false := by
  induction n with
  | zero => simp [isDisjoint]
  | succ n ih =>
    rw [isDisjoint, Bool.and_eq_true, ih, Fin.forall_fin_succ]
    cases ha : A 0 <;> simp [ha]

lemma ce (A : V n) : subsetCard A = 0 ↔ A = e n := by
  induction n with
  | zero => exact iff_of_true rfl (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [subsetCard, Nat.add_eq_zero_iff, ih]
    cases ha : A 0 <;> simp [ha, funext_iff, Fin.forall_fin_succ, e]

lemma empty (A : V n) : isEmpty A = true ↔ A = e n := by simp [isEmpty, ce]

lemma cardadd (A B : V n) (h : isDisjoint A B = true) :
    subsetCard (boolUnion A B) = subsetCard A + subsetCard B := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [isDisjoint, Bool.and_eq_true] at h
    simp only [subsetCard]
    have t := ih _ _ h.2
    unfold boolUnion at *
    rw [t]
    have p := h.1
    cases ha : A 0 <;> cases hb : B 0 <;> simp [ha,hb] at p ⊢ <;> omega

lemma sing (i : Fin n) : subsetCard (OMA.S_mo_273392.singleton i) = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [subsetCard, OMA.S_mo_273392.singleton, ce]; rfl
    | succ i => rw [subsetCard]; unfold OMA.S_mo_273392.singleton at *; have hz : (0 : Fin (n+1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero i); simpa [hz] using ih i

lemma splitV (S : V n) (h : S ≠ e n) :
    ∃ i : Fin n, ∃ B, isDisjoint (OMA.S_mo_273392.singleton i) B = true ∧
      boolUnion (OMA.S_mo_273392.singleton i) B = S := by
  simp [funext_iff,e] at h
  obtain ⟨i,hi⟩ := h
  refine ⟨i, boolDiff S (OMA.S_mo_273392.singleton i), ?_, ?_⟩
  · simp [dj, boolDiff]; grind
  · funext j
    by_cases hj : j = i <;> simp [boolUnion, boolDiff, OMA.S_mo_273392.singleton,hj,hi]

lemma units (A : V n) :
    koszulCount b (e n) A = 0 ∧ koszulCount b A (e n) = 0 ∧
    oddCount b (e n) = 0 ∧ totDeg b (e n) = 0 := by
  unfold totDeg
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    specialize ih (fun i => b i.succ) (fun i => A i.succ)
    unfold e at *
    simp only [Nat.add_eq_zero_iff] at ih
    simp [koszulCount, oddCount, biDegP, biDegQ, ih]

lemma ue (A : V n) : boolUnion A (e n) = A ∧ boolUnion (e n) A = A ∧
    isDisjoint A (e n) = true ∧ isDisjoint (e n) A = true := by
  unfold e
  simp [funext_iff,dj,boolUnion]

lemma prim (u : ExtAlg R n) : IsPrimitive b u ↔ ∀ S, subsetCard S ≠ 1 → u S = R.zero := by
  constructor
  · intro h S hs
    by_cases he : S = e n
    · subst S
      apply cancel
      simpa only [extComul, (ue (e n)).2.2.1, (ue (e n)).1, (units b (e n)).1,
        if_true,extInl,extInr,empty,rsign,Nat.zero_mod] using h (e n) (e n)
    obtain ⟨i,B,hd,hu⟩ := splitV S he
    have hc := cardadd _ _ hd
    rw [hu,sing] at hc
    have hn : B ≠ e n := fun p => by have := (ce B).mpr p; omega
    have hi : OMA.S_mo_273392.singleton i ≠ e n := fun p => by
      have := (ce _).mpr p
      have := sing i
      omega
    apply unsign (koszulCount b (OMA.S_mo_273392.singleton i) B)
    simpa [extComul,hd,hu,extInl,extInr,empty,hn,hi,R.zero_add] using h (OMA.S_mo_273392.singleton i) B
  · intro h A B
    have hz := h (e n) (by rw [(ce _).mpr rfl]; decide)
    by_cases ha : A = e n
    · subst A
      simp only [extComul,(ue B).2.2.2,(ue B).2.1,(units b B).1,if_true,
        extInl,extInr,empty,hz,ite_self,R.zero_add]
      rfl
    by_cases hb : B = e n
    · subst B
      simp only [extComul,(ue A).2.2.1,(ue A).1,(units b A).2.1,if_true,
        extInl,extInr,empty,ha,if_false,az]
      rfl
    simp only [extComul,extInl,extInr,empty,ha,hb,if_false,az]
    split
    · rename_i hd
      have xa := mt (ce A).mp ha
      have xb := mt (ce B).mp hb
      rw [h _ (by rw [cardadd _ _ hd]; omega),sz]
    · rfl

lemma sumzero (f : V n → R.Carrier) (h : ∀ S, f S = R.zero) : sumBool R n f = R.zero := by
  induction n with
  | zero => exact h _
  | succ n ih => rw [sumBool, ih _ (fun _ => h _), ih _ (fun _ => h _), R.zero_add]

lemma delta (f : V n → R.Carrier) (T : V n) (h : ∀ S, S ≠ T → f S = R.zero) :
    sumBool R n f = f T := by
  induction n with
  | zero =>
    rw [sumBool]
    exact congrArg f (funext fun i => Fin.elim0 i)
  | succ n ih =>
    let U : V n := fun i => T i.succ
    have eq : ∀ a : Bool, Fin.cases (motive := fun _ => Bool) a U = T ↔ a = T 0 := by
      intro a
      simp [funext_iff, Fin.forall_fin_succ,U]
    have off : ∀ (a : Bool) (S : V n), S ≠ U → f (Fin.cases a S) = R.zero := by
      intro a S hn
      apply h
      intro he
      apply hn
      funext i
      simpa [U] using congrFun he i.succ
    rw [sumBool, ih _ U (off false), ih _ U (off true)]
    cases ht : T 0
    · rw [h _ (mt (eq true).mp (by simp [ht])), az, (eq false).mpr ht.symm]
    · rw [h _ (mt (eq false).mp (by simp [ht])), R.zero_add, (eq true).mpr ht.symm]

variable {b} (d : HopfDiff R b r)

lemma mapsum (m : Nat) (f : V m → ExtAlg R n) (A : V n) :
    d.toFun (fun S => sumBool R m (fun T => f T S)) A =
      sumBool R m (fun T => d.toFun (f T) A) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let g (a : Bool) (T : V m) := f (Fin.cases a T)
    let w (a : Bool) : ExtAlg R n := fun S => sumBool R m (fun T => g a T S)
    change d.toFun (extAdd (w false) (w true)) A = _
    rw [d.map_add, sumBool, ← ih (g false), ← ih (g true)]

lemma expandD (u : ExtAlg R n) (A : V n) :
    sumBool R n (fun S => R.mul (d.toFun (extBasis R S) A) (u S)) = d.toFun u A := by
  let f (T : V n) := extScale (u T) (extBasis R T)
  have he : (fun S => sumBool R n (fun T => f T S)) = u := by
    funext S
    rw [delta _ S]
    · simp [f,extScale,basis,mo]
    · intro T ht
      simp [f,extScale,basis,ht,mz]
  have t := mapsum d n f A
  rw [he] at t
  rw [t]
  congr 1
  funext S
  exact (R.mul_comm _ _).trans (d.map_scale _ _ _).symm

lemma row (u : ExtAlg R n) (h : IsPrimitive b u) (A B : V n) :
    d.toFun (extComul b u A) B = extInr (d.toFun u) A B := by
  have hz := (prim b u).mp h (e n) (by rw [(ce _).mpr rfl]; decide)
  by_cases ha : A = e n
  · subst A
    have he : extComul b u (e n) = u := by
      funext S
      rw [h]; simp [extInl,extInr,empty,hz,R.zero_add] 
    rw [he,extInr,if_pos ((empty _).mpr rfl)]
  · have he : extComul b u A = extScale (u A) (extOne R n) := by
      funext S
      rw [h]
      change _ = R.mul (u A) (extBasis R (e n) S)
      by_cases hs : S = e n
      · simp [extInl,extInr,empty,ha,hs,az,basis,mo]
      · simp [extInl,extInr,empty,ha,hs,az,basis,mz,Ne.symm hs]
    rw [he,d.map_scale,d.map_one,mz,extInr,if_neg (mt (empty _).mp ha)]

lemma preserve (u : ExtAlg R n) (h : IsPrimitive b u) : IsPrimitive b (d.toFun u) := by
  intro A B
  rw [d.coderiv,tensorMapLeft,tensorMapRight,expandD d (fun S => extComul b u S B),row d u h]
  congr 1
  · have he : (fun S => extComul b u S B) = extComul b u B := by
      funext S
      rw [h,h,R.add_comm]
      rfl
    rw [he,row d u h]
    rfl
  · by_cases ha : A = e n
    · subst A
      rw [(units b B).2.2.2]
      rfl
    · simp [extInr,empty,ha,sz]

lemma product (A B : V n) (hd : isDisjoint A B = true) :
    extMul b (extBasis R A) (extBasis R B) =
      extScale (rsign R (koszulCount b A B) R.one) (extBasis R (boolUnion A B)) := by
  funext S
  unfold extMul
  rw [delta _ A]
  · have eq : boolUnion A B = S ↔ isSub A S = true ∧ B = boolDiff S A := by
      rw [sub]
      constructor
      · rintro rfl
        constructor
        · simp [boolUnion]; grind
        · funext i
          have p := (dj _ _).mp hd i
          cases h : A i <;> simp [boolDiff,boolUnion,h] at p ⊢
          exact p
      · rintro ⟨p,rfl⟩
        funext i
        cases h : A i <;> simp [boolUnion,boolDiff,h]
        exact p i h
    rw [extScale,basis,basis,basis,if_pos rfl,R.one_mul]
    simp only [eq]
    by_cases h : isSub A S = true
    · by_cases t : B = boolDiff S A
      · subst B
        simp [h,mo]
      · simp [h,t,sz,mz]
    · simp [h,mz]
  · intro T ht
    simp [basis,Ne.symm ht,zm,sz]

lemma parity (odd : ∀ i, ((b i).1 = 0 ∧ (b i).2 % 2 = 1) ∨
    ((b i).2 = 0 ∧ (b i).1 % 2 = 1)) (A : V n) :
    totDeg b A % 2 = subsetCard A % 2 := by
  unfold totDeg
  induction n with
  | zero => rfl
  | succ n ih =>
    specialize ih (b := fun i => b i.succ) (fun i => odd i.succ) (fun i => A i.succ)
    have t := odd ⟨0,Nat.zero_lt_succ n⟩
    rw [biDegP,biDegQ,subsetCard]
    split <;> omega

lemma vanish (odd : ∀ i, ((b i).1 = 0 ∧ (b i).2 % 2 = 1) ∨
    ((b i).2 = 0 ∧ (b i).1 % 2 = 1)) (u : ExtAlg R n) (T : V n) :
    d.toFun u T = R.zero := by
  have gen : ∀ i : Fin n, ∀ S, d.toFun (extGen R i) S = R.zero := by
    intro i S
    by_contra hn
    have hp : IsPrimitive b (extGen R i) := by
      apply (prim b _).mpr
      intro A ha
      rw [extGen,basis,if_neg]
      rintro rfl
      exact ha (sing i)
    have hc := (prim b _).mp (preserve d _ hp) S
    have t : subsetCard S = 1 := by by_contra h; exact hn (hc h)
    have p := parity odd S
    have q := parity odd (OMA.S_mo_273392.singleton i)
    rw [sing] at q
    unfold totDeg at p q
    have hh := d.bideg_shift _ _ hn
    omega
  have allB : ∀ k : Nat, ∀ S : V n, subsetCard S = k → ∀ A, d.toFun (extBasis R S) A = R.zero := by
    intro k
    induction k with
    | zero =>
      intro S h A
      rw [(ce S).mp h]
      exact d.map_one A
    | succ k ih =>
      intro S h A
      obtain ⟨i,B,hd,hu⟩ := splitV S (mt (ce S).mpr (by omega))
      have hc := cardadd _ _ hd
      rw [hu,sing] at hc
      have hb := ih B (by omega)
      have t := d.leibniz (extGen R i) (extBasis R B) A
      have l : extMul b (d.toFun (extGen R i)) (extBasis R B) A = R.zero := by
        apply sumzero
        intro X
        simp [gen,zm,sz]
      have m : extMul b (extParity b (extGen R i)) (d.toFun (extBasis R B)) A = R.zero := by
        apply sumzero
        intro X
        simp [hb,mz,sz]
      rw [l,m,R.zero_add,extGen,product _ _ hd,hu,d.map_scale] at t
      unfold rsign at t
      split at t
      · rwa [R.one_mul] at t
      · have p := R.left_distrib (d.toFun (extBasis R S) A) R.one (R.neg R.one)
        rw [R.add_neg,mz,mo,R.mul_comm _ (R.neg R.one),t,az] at p
        exact p.symm
  rw [← expandD]
  apply sumzero
  intro S
  rw [allB _ S rfl,zm]

abbrev F : OMA.S_mo_273392.CommRing where
  Carrier := Bool
  zero := false
  one := true
  add := Bool.xor
  neg := id
  mul := Bool.and
  add_assoc := by decide
  zero_add := by decide
  add_neg := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide

def g : Fin 2 → Nat × Nat := ![(0,1),(2,0)]
def z : V 2 := ![false,false]
def a : V 2 := ![true,false]
def c : V 2 := ![false,true]
def w : V 2 := ![true,true]
lemma four (S : V 2) : S = z ∨ S = a ∨ S = c ∨ S = w := by
  simp only [funext_iff, Fin.forall_fin_succ]
  cases h : S 0 <;> cases j : S 1 <;> simp [z,a,c,w] at *

abbrev E := ExtAlg F 2
def D (u : E) : E := fun S => if S 0 then false else if S 1 then u a else false
lemma dz (u : E) : D u z = false := rfl
lemma da (u : E) : D u a = false := rfl
lemma dc (u : E) : D u c = u a := rfl
lemma dw (u : E) : D u w = false := rfl
lemma pa (u : E) : extParity g u = u := by
  funext S
  unfold extParity rsign
  split <;> rfl

lemma vec (S : V 2) : S = ![S 0,S 1] := by
  funext i
  fin_cases i <;> rfl

lemma sum2 (f : V 2 → F.Carrier) :
    sumBool F 2 f = ((f z ^^ f c) ^^ (f a ^^ f w)) := by
  simp only [sumBool]
  unfold z c a w
  congr 2

lemma boolDiff2 :
    boolDiff z z = z ∧
    boolDiff z a = z ∧
    boolDiff z c = z ∧
    boolDiff z w = z ∧
    boolDiff a z = a ∧
    boolDiff a a = z ∧
    boolDiff a c = a ∧
    boolDiff a w = z ∧
    boolDiff c z = c ∧
    boolDiff c a = c ∧
    boolDiff c c = z ∧
    boolDiff c w = z ∧
    boolDiff w z = w ∧
    boolDiff w a = c ∧
    boolDiff w c = a ∧
    boolDiff w w = z := by
  repeat' apply And.intro
  all_goals apply vec

lemma isSub2 :
    isSub z z = true ∧
    isSub z a = true ∧
    isSub z c = true ∧
    isSub z w = true ∧
    isSub a z = false ∧
    isSub a a = true ∧
    isSub a c = false ∧
    isSub a w = true ∧
    isSub c z = false ∧
    isSub c a = false ∧
    isSub c c = true ∧
    isSub c w = true ∧
    isSub w z = false ∧
    isSub w a = false ∧
    isSub w c = false ∧
    isSub w w = true := by
  repeat' apply And.intro
  all_goals rfl

lemma boolUnion2 :
    boolUnion z z = z ∧
    boolUnion z a = a ∧
    boolUnion z c = c ∧
    boolUnion z w = w ∧
    boolUnion a z = a ∧
    boolUnion a a = a ∧
    boolUnion a c = w ∧
    boolUnion a w = w ∧
    boolUnion c z = c ∧
    boolUnion c a = w ∧
    boolUnion c c = c ∧
    boolUnion c w = w ∧
    boolUnion w z = w ∧
    boolUnion w a = w ∧
    boolUnion w c = w ∧
    boolUnion w w = w := by
  repeat' apply And.intro
  all_goals apply vec

lemma isDisjoint2 :
    isDisjoint z z = true ∧
    isDisjoint z a = true ∧
    isDisjoint z c = true ∧
    isDisjoint z w = true ∧
    isDisjoint a z = true ∧
    isDisjoint a a = false ∧
    isDisjoint a c = true ∧
    isDisjoint a w = false ∧
    isDisjoint c z = true ∧
    isDisjoint c a = true ∧
    isDisjoint c c = false ∧
    isDisjoint c w = false ∧
    isDisjoint w z = true ∧
    isDisjoint w a = false ∧
    isDisjoint w c = false ∧
    isDisjoint w w = false := by
  repeat' apply And.intro
  all_goals rfl

lemma sign2 (k : Nat) (x : F.Carrier) : rsign F k x = x := by
  unfold rsign
  split <;> rfl
lemma prod2 (u v : E) :
    extMul g u v z = (u z && v z) ∧
    extMul g u v a = ((u z && v a) ^^ (u a && v z)) ∧
    extMul g u v c = ((u z && v c) ^^ (u c && v z)) ∧
    extMul g u v w = (((u z && v w) ^^ (u c && v a)) ^^ ((u a && v c) ^^ (u w && v z))) := by
  simp only [extMul,sum2,isSub2,boolDiff2,sign2,if_true,Bool.false_eq_true,if_false]
  simp
lemma plus (x y : F.Carrier) : F.add x y = (x ^^ y) := rfl
lemma leib (u v : E) (S : V 2) :
    D (extMul g u v) S = F.add (extMul g (D u) v S) (extMul g (extParity g u) (D v) S) := by
  rw [pa,plus]
  rcases four S with rfl|rfl|rfl|rfl <;>
    simp only [dz,da,dc,dw,prod2] <;> simp
  exact Bool.xor_comm _ _

lemma coord : extBasis F z a = false ∧ extBasis F a a = true ∧
    extBasis F c a = false ∧ extBasis F w a = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

lemma left2 (T : V 2 → V 2 → F.Carrier) (A B : V 2) :
    tensorMapLeft D T A B = D (fun S => T S B) A := by
  rw [tensorMapLeft,sum2]
  rcases four A with rfl|rfl|rfl|rfl <;> simp only [dz,da,dc,dw,coord] <;> simp <;> rfl

lemma bits : z 0 = false ∧ z 1 = false ∧ a 0 = true ∧ a 1 = false ∧
    c 0 = false ∧ c 1 = true ∧ w 0 = true ∧ w 1 = true := by decide

lemma co (u : E) (A B : V 2) :
    extComul g (D u) A B =
      F.add (tensorMapLeft D (extComul g u) A B) (tensorMapRight g D (extComul g u) A B) := by
  rw [left2,tensorMapRight,sign2,plus]
  rcases four A with rfl|rfl|rfl|rfl <;> rcases four B with rfl|rfl|rfl|rfl <;>
    simp only [D,bits,extComul,isDisjoint2,boolUnion2,sign2,if_true,
      Bool.false_eq_true,if_false] <;> simp

def exampleD : HopfDiff F g 2 where
  toFun := D
  map_add := by
    intro u v S
    rcases four S with rfl|rfl|rfl|rfl <;> rfl
  map_scale := by
    intro x u S
    rcases four S with rfl|rfl|rfl|rfl <;> simp only [dz,da,dc,dw] <;> simp [extScale]
  map_one := by
    intro S
    rcases four S with rfl|rfl|rfl|rfl <;> rfl
  bideg_shift := by
    intro S T h
    rcases four T with rfl|rfl|rfl|rfl <;> try exact False.elim (h rfl)
    rcases four S with rfl|rfl|rfl|rfl <;> try exact False.elim (h rfl)
    exact ⟨rfl,rfl⟩
  leibniz := leib
  coderiv := co

end OMA.Aux_mo_273392

open OMA.S_mo_273392 OMA.Aux_mo_273392

theorem OMA.solution : type_of% @OMA.S_mo_273392.main := by
  refine ⟨fun _ _ b u => prim b u, fun _ _ _ _ d u => preserve d u, ?_, ?_⟩
  · intro R n b odd r _ d
    refine ⟨fun i => vanish d odd (extGen R i), vanish d odd, ?_⟩
    intro hn i u h
    specialize h (OMA.S_mo_273392.singleton i)
    rw [vanish d odd,extGen,basis,if_pos rfl] at h
    exact hn h.symm
  · refine ⟨F,g,exampleD,by decide,rfl,rfl,?_,?_,?_⟩
    · intro u S
      rcases four S with rfl|rfl|rfl|rfl <;> rfl
    · intro S
      rcases four S with rfl|rfl|rfl|rfl <;> rfl
    · intro h
      exact Bool.noConfusion (show true = false from h c)
