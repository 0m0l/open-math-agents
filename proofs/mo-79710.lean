import OMAStatements.S_mo_79710

open Algebra TensorProduct Coalgebra WithConv
namespace OMA.Counter

structure G where
  x : ZMod 2
  y : ZMod 2 × ZMod 2
  z : ZMod 2 × ZMod 2

lemma gext {a b : G} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

abbrev mm (a b : G) : G := ⟨a.x+b.x,a.y+b.y,a.z+b.z+a.x • b.y⟩
abbrev ss (a : G) : G := ⟨-a.x,-a.y,-a.z+a.x • a.y⟩

instance : Group G where
  one := ⟨0,0,0⟩
  mul := mm
  inv := ss
  mul_assoc a b c := by
    apply gext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · change (a.z + b.z + a.x • b.y) + c.z + (a.x+b.x) • c.y =
        a.z + (b.z + c.z + b.x • c.y) + a.x • (b.y+c.y)
      simp [add_smul, smul_add]; abel
  one_mul a := by
    apply gext
    · exact zero_add _
    · exact zero_add _
    · change 0 + a.z + (0 : ZMod 2) • a.y = a.z
      simp
  mul_one a := by
    apply gext
    · exact add_zero _
    · exact add_zero _
    · change a.z + 0 + a.x • (0 : ZMod 2 × ZMod 2) = a.z
      simp
  inv_mul_cancel a := by
    apply gext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · change -a.z + a.x • a.y + a.z + (-a.x) • a.y = 0
      rw [neg_smul]; abel

abbrev geq : G ≃ ZMod 2 × (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
  ⟨fun g => (g.x,g.y,g.z), fun p => ⟨p.1,p.2.1,p.2.2⟩, fun _ => rfl, fun _ => rfl⟩
instance : Finite G := Finite.of_equiv _ geq.symm

@[simp] lemma xmul (a b : G) : (a * b).x = a.x + b.x := rfl
@[simp] lemma ymul (a b : G) : (a * b).y = a.y + b.y := rfl
@[simp] lemma zmul (a b : G) : (a * b).z = a.z + b.z + a.x • b.y := rfl
@[simp] lemma xone : (1 : G).x = 0 := rfl
@[simp] lemma yone : (1 : G).y = 0 := rfl
@[simp] lemma zone : (1 : G).z = 0 := rfl
@[simp] lemma xinv (a : G) : a⁻¹.x = -a.x := rfl
@[simp] lemma yinv (a : G) : a⁻¹.y = -a.y := rfl

lemma selfx (a : G) (h : ∀ b : G, b.x = 0 → Commute a b) : a.x = 0 := by
  have hh := congrArg (fun g : G => g.z.1) (h ⟨0,(1,0),0⟩ rfl).eq
  change (a.z + 0 + a.x • ((1,0) : ZMod 2 × ZMod 2)).1 =
    (0 + a.z + (0 : ZMod 2) • a.y).1 at hh
  have hh' : a.z.1 + a.x = a.z.1 := by simpa using hh
  exact add_left_cancel (hh'.trans (add_zero _).symm)

lemma selfy (a : G) (h : ∀ b : G, b.y = 0 → Commute a b) : a.y = 0 := by
  have hh := congrArg G.z (h ⟨1,0,0⟩ rfl).eq
  simpa using hh.symm

lemma nogood (e : G ≃* G) : ∃ a b : G, a.x = 0 ∧ b.y = 0 ∧ ¬ Commute a (e b) := by
  by_contra! h
  have h' (b : G) (hb : b.y = 0) : (e b).x = 0 := selfx _ fun a ha => (h a b ha hb).symm
  have h'' (a : G) (ha : a.x = 0) : (e.symm a).y = 0 := by
    apply selfy
    intro b hb
    apply e.injective
    simp only [map_mul, MulEquiv.apply_symm_apply]
    exact (h a b ha hb).eq
  let f : {a : G // a.x = 0} ≃ {b : G // b.y = 0} :=
    ⟨fun a => ⟨e.symm a, h'' _ a.2⟩, fun b => ⟨e b, h' _ b.2⟩,
      fun a => Subtype.ext (e.apply_symm_apply a), fun b => Subtype.ext (e.symm_apply_apply b)⟩
  let ex : {a : G // a.x = 0} ≃ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
    ⟨fun a => (a.1.y,a.1.z), fun p => ⟨⟨0,p.1,p.2⟩,rfl⟩,
      fun a => Subtype.ext (gext a.2.symm rfl rfl), fun _ => rfl⟩
  let ey : {a : G // a.y = 0} ≃ ZMod 2 × (ZMod 2 × ZMod 2) :=
    ⟨fun a => (a.1.x,a.1.z), fun p => ⟨⟨p.1,0,p.2⟩,rfl⟩,
      fun a => Subtype.ext (gext rfl a.2.symm rfl), fun _ => rfl⟩
  have hc := Fintype.card_congr (ex.symm.trans (f.trans ey))
  simp [Fintype.card_prod] at hc

lemma central_square (a : G) (hx : a.x = 0) (hy : a.y = 0) : a^2 = 1 := by
  rw [pow_two]
  apply gext
  · simp [hx]
  · simp [hy]
  · simp only [zmul, hx, zero_smul, add_zero, zone, ← two_smul (ZMod 2)]
    rw [show (2 : ZMod 2) = 0 by decide, zero_smul]

lemma comm_square (a b : G) : ((a * b) * (b * a)⁻¹)^2 = 1 := by
  apply central_square
  · simp only [xmul, xinv]; rw [add_comm a.x b.x, add_neg_cancel]
  · simp only [ymul, yinv]; rw [add_comm a.y b.y, add_neg_cancel]

abbrev ev {R A I : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (f : A →ₐ[R] (I → R)) (i : I) : A →ₐ[R] R := (Pi.evalAlgHom R _ i).comp f
noncomputable def tens {R A B I J : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] (I → R)) (g : B →ₐ[R] (J → R)) : A ⊗[R] B →ₐ[R] ((I × J) → R) :=
  AlgHom.pi fun ij => Algebra.TensorProduct.lift (ev f ij.1) (ev g ij.2) fun _ _ => Commute.all _ _
@[simp] lemma tens_tmul {R A B I J : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] (I → R)) (g : B →ₐ[R] (J → R))
    (a : A) (b : B) (i : I) (j : J) : tens f g (a ⊗ₜ[R] b) (i,j) = f a i * g b j := by simp [tens]

lemma tens_inj {R A B I J : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Finite I] [Finite J] [Module.Flat R A] [Module.Flat R (J → R)]
    (f : A →ₐ[R] (I → R)) (g : B →ₐ[R] (J → R))
    (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (tens f g) := by
  classical
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let e := Algebra.TensorProduct.piScalarRight R (I → R) (I → R) J
  have he : tens f g = (AlgHom.pi fun ij : I × J =>
      (Pi.evalAlgHom R (fun _ : I => R) ij.1).comp (Pi.evalAlgHom R (fun _ : J => I → R) ij.2)).comp
      ((e.toAlgHom.restrictScalars R).comp (Algebra.TensorProduct.map f g)) := by
    ext a b <;> cases b <;> simp [e, Algebra.smul_def, mul_comm]
  have eq : TensorProduct.map f.toLinearMap g.toLinearMap =
      (f.toLinearMap.rTensor (J → R)).comp (g.toLinearMap.lTensor A) := by ext; simp
  have hh : Function.Injective (TensorProduct.map f.toLinearMap g.toLinearMap) := by
    rw [eq, LinearMap.coe_comp]
    exact (Module.Flat.rTensor_preserves_injective_linearMap _ hf).comp
      (Module.Flat.lTensor_preserves_injective_linearMap _ hg)
  rw [he]
  intro a b h
  apply hh
  apply e.injective
  funext j i
  exact congrFun h (i,j)

abbrev pre {R I J : Type*} [CommRing R] (k : J → I) : (I → R) →ₐ[R] (J → R) :=
  AlgHom.pi fun i => Pi.evalAlgHom R _ (k i)

section Hopf
variable {R A I : Type*} [CommRing R] [CommRing A] [Algebra R A]
variable (j : A →ₐ[R] (I → R))
lemma assoc_tens (t : (A ⊗[R] A) ⊗[R] A) (p q r : I) :
    tens j (tens j j) (Algebra.TensorProduct.assoc R R R A A A t) (p,(q,r)) =
      tens (tens j j) j t ((p,q),r) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | tmul x y =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => simp [add_tmul, hx, hz]
    | tmul x z => simp [mul_assoc]

variable [Group I] [Finite I] [Module.Flat R (I → R)] [Module.Flat R ((I × I) → R)] [Module.Flat R A]
variable (d : A →ₐ[R] A ⊗[R] A) (s : A →ₐ[R] A)
variable (hd : ∀ a p q, tens j j (d a) (p,q) = j a (p*q))
variable (hs : ∀ a p, j (s a) p = j a p⁻¹)
variable (hj : Function.Injective j)

noncomputable abbrev makeBialg : Bialgebra R A := Bialgebra.ofAlgHom d (ev j 1)
  (by
    ext a : 1
    apply tens_inj j (tens j j) hj (tens_inj j j hj hj)
    funext ⟨p,q,r⟩
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    rw [assoc_tens]
    have hl (t : A ⊗[R] A) :
        tens (tens j j) j (Algebra.TensorProduct.map d (AlgHom.id R A) t) ((p,q),r) = tens j j t (p*q,r) := by
      induction t using TensorProduct.induction_on <;> simp_all
    have hr (t : A ⊗[R] A) :
        tens j (tens j j) (Algebra.TensorProduct.map (AlgHom.id R A) d t) (p,(q,r)) = tens j j t (p,q*r) := by
      induction t using TensorProduct.induction_on <;> simp_all
    rw [hl,hr,hd,hd,mul_assoc])
  (by
    ext a : 1
    apply (Algebra.TensorProduct.lid R A).injective
    apply hj
    funext p
    have h (t : A ⊗[R] A) :
        j (Algebra.TensorProduct.lid R A (Algebra.TensorProduct.map (ev j 1) (AlgHom.id R A) t)) p =
          tens j j t (1,p) := by
      induction t using TensorProduct.induction_on <;> simp_all [Algebra.smul_def]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, h, hd, one_mul])
  (by
    ext a : 1
    apply (Algebra.TensorProduct.rid R R A).injective
    apply hj
    funext p
    have h (t : A ⊗[R] A) :
        j (Algebra.TensorProduct.rid R R A (Algebra.TensorProduct.map (AlgHom.id R A) (ev j 1) t)) p =
          tens j j t (p,1) := by
      induction t using TensorProduct.induction_on <;> simp_all [Algebra.smul_def, mul_comm]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, h, hd, mul_one])

noncomputable abbrev makeHopf : HopfAlgebra R A :=
  letI := makeBialg j d hd hj
  HopfAlgebra.ofAlgHom s
    (by
      ext a : 1
      apply hj
      funext p
      change j (Algebra.TensorProduct.lift s (AlgHom.id R A) (fun _ _ => Commute.all _ _) (d a)) p =
        j (algebraMap R A (j a 1)) p
      have h (t : A ⊗[R] A) : j (Algebra.TensorProduct.lift s (AlgHom.id R A) (fun _ _ => Commute.all _ _) t) p =
          tens j j t (p⁻¹,p) := by
        induction t using TensorProduct.induction_on <;> simp_all
      rw [h, hd, inv_mul_cancel]
      simp)
    (by
      ext a : 1
      apply hj
      funext p
      change j (Algebra.TensorProduct.lift (AlgHom.id R A) s (fun _ _ => Commute.all _ _) (d a)) p =
        j (algebraMap R A (j a 1)) p
      have h (t : A ⊗[R] A) : j (Algebra.TensorProduct.lift (AlgHom.id R A) s (fun _ _ => Commute.all _ _) t) p =
          tens j j t (p,p⁻¹) := by
        induction t using TensorProduct.induction_on <;> simp_all
      rw [h, hd, mul_inv_cancel]
      simp)
end Hopf

section Models
variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]
noncomputable def ascend (f : A →ₐ[R] B) (hi : Function.Injective f) (g : C →ₐ[R] B) (h : ∀ c, g c ∈ f.range) :
    C →ₐ[R] A := (AlgEquiv.ofInjective f hi).symm.toAlgHom.comp (g.codRestrict _ h)

@[simp] lemma ascend_eq (f : A →ₐ[R] B) (hi : Function.Injective f) (g : C →ₐ[R] B) (h : ∀ c, g c ∈ f.range)
    (c : C) : f (ascend f hi g h c) = g c := by
  let e := AlgEquiv.ofInjective f hi
  exact congrArg Subtype.val (e.apply_symm_apply (⟨g c, h c⟩ : f.range))

lemma ff [IsDedekindDomain R] (j : A →ₐ[R] G → R) (hj : Function.Injective j) : Module.Flat R A := by
  have : Module.IsTorsionFree R A := Function.Injective.moduleIsTorsionFree j.toLinearMap hj (map_smul j.toLinearMap)
  infer_instance

lemma fint [IsNoetherianRing R] (j : A →ₐ[R] G → R) (hj : Function.Injective j) : Algebra.FiniteType R A := by
  classical
  let := Fintype.ofFinite G
  have : Module.Finite R A := Module.Finite.of_injective j.toLinearMap hj
  infer_instance

lemma tens_map (f : A →ₐ[R] G → R) (e : B →ₐ[R] A) (t : B ⊗[R] B) :
    tens (f.comp e) (f.comp e) t = tens f f (Algebra.TensorProduct.map e e t) := by
  funext ⟨p,q⟩
  induction t using TensorProduct.induction_on <;> simp_all

lemma tens_surj (e : A →ₐ[R] G → R) (he : Function.Surjective e) : Function.Surjective (tens e e) := by
  classical
  let := Fintype.ofFinite G
  intro f
  choose r hr using he
  refine ⟨∑ p : G × G, r (Pi.single p.1 (f p)) ⊗ₜ[R] r (Pi.single p.2 1), ?_⟩
  funext ⟨a,b⟩
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp [hr, Finset.sum_apply, Pi.single_apply, mul_ite]

structure Model (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] where
  j : A →ₐ[R] G → R
  inj : Function.Injective j
  d : A →ₐ[R] A ⊗[R] A
  s : A →ₐ[R] A
  hd : ∀ a p q, tens j j (d a) (p,q) = j a (p*q)
  hs : ∀ a p, j (s a) p = j a p⁻¹

noncomputable def Model.move (m : Model R A) (e : B ≃ₐ[R] A) : Model R B where
  j := m.j.comp e.toAlgHom
  inj := m.inj.comp e.injective
  d := (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom).comp (m.d.comp e.toAlgHom)
  s := e.symm.toAlgHom.comp (m.s.comp e.toAlgHom)
  hd a p q := by
    rw [tens_map]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    have he (t : A ⊗[R] A) : Algebra.TensorProduct.map e.toAlgHom e.toAlgHom
        (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom t) = t := by
      induction t using TensorProduct.induction_on <;> simp_all
    rw [he, m.hd]
  hs a p := by simp [m.hs]

noncomputable def build [IsDedekindDomain R] (j : A →ₐ[R] G → R) (hi : Function.Injective j)
    (hd : ∀ a : A, (pre (fun p : G × G => p.1*p.2)) (j a) ∈ (tens j j).range)
    (hs : ∀ a : A, (pre Inv.inv) (j a) ∈ j.range) : Model R A := by
  let := ff j hi
  let D := (pre (fun p : G × G => p.1*p.2)).comp j
  let S := (pre Inv.inv).comp j
  have ii : Function.Injective (tens j j) := tens_inj j j hi hi
  exact ⟨j, hi, ascend (tens j j) ii D hd, ascend j hi S hs,
    fun a p q => congrFun (ascend_eq (tens j j) ii D hd a) (p,q),
    fun a p => congrFun (ascend_eq j hi S hs a) p⟩

noncomputable abbrev Model.hopf [IsDedekindDomain R] [Module.Flat R A] (m : Model R A) : HopfAlgebra R A :=
  makeHopf m.j m.d m.s m.hd m.hs m.inj

noncomputable def constantModel [IsDedekindDomain R] : Model R (G → R) :=
  build (AlgHom.id R _) Function.injective_id
    (fun _ => tens_surj (AlgHom.id R _) Function.surjective_id _) (fun _ => ⟨_,rfl⟩)
end Models

abbrev Coord := Unit ⊕ (Bool ⊕ Bool)
def pr (v : ZMod 2 × ZMod 2) (b : Bool) := if b then v.1 else v.2
@[simp] lemma pr_add (a b : ZMod 2 × ZMod 2) (i : Bool) : pr (a+b) i = pr a i + pr b i := by cases i <;> rfl
@[simp] lemma pr_smul (r : ZMod 2) (a : ZMod 2 × ZMod 2) (i : Bool) : pr (r • a) i = r * pr a i := by cases i <;> rfl
@[simp] lemma pr_neg (a : ZMod 2 × ZMod 2) (i : Bool) : pr (-a) i = -pr a i := by cases i <;> rfl
@[simp] lemma pr_zero (i : Bool) : pr 0 i = 0 := by cases i <;> rfl

def coord (g : G) : Coord → ZMod 2
  | .inl _ => g.x
  | .inr (.inl i) => pr g.y i
  | .inr (.inr i) => pr g.z i

section Weighted
variable {R : Type*} [CommRing R]
def bit (a : ZMod 2) : R := if a = 0 then 0 else 1
abbrev xor {A : Type*} [CommRing A] (k x y : A) := x + y - k*x*y
lemma zmod_cases (a : ZMod 2) : a=0 ∨ a=1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
lemma scale_xor (t k : R) (h : t*k=2) (a b : ZMod 2) :
    t * bit (a+b) = xor k (t * bit a) (t * bit b) := by
  have hh : k*t*t=t+t := calc
    k*t*t = (t*k)*t := by ring
    _ = t+t := by rw [h]; ring
  rcases zmod_cases a with rfl | rfl <;> rcases zmod_cases b with rfl | rfl <;>
    simp [xor, bit, show (1+1 : ZMod 2) = 0 by decide, hh]
@[simp] lemma bit_mul (a b : ZMod 2) : bit (a*b) = (bit a : R) * bit b := by
  rcases zmod_cases a with rfl | rfl <;> rcases zmod_cases b with rfl | rfl <;> simp [bit]

abbrev wt (r s : R) : Coord → R
  | .inl _ => r
  | .inr (.inl _) => s
  | .inr (.inr _) => 2
abbrev gen (r s : R) (i : Coord) : G → R := fun g => wt r s i * bit (coord g i)
abbrev mdl (r s : R) := Algebra.adjoin R (Set.range (gen r s))
abbrev elt (r s : R) (i : Coord) : mdl r s := ⟨gen r s i, Algebra.subset_adjoin ⟨i,rfl⟩⟩

lemma copro (r s : R) (hrs : r*s=2) (a : mdl r s) :
    (pre (R := R) (fun p : G × G => mm p.1 p.2)) a.1 ∈ (tens (mdl r s).val (mdl r s).val).range := by
  let j := (mdl r s).val
  let L : mdl r s →ₐ[R] (mdl r s ⊗[R] mdl r s) := Algebra.TensorProduct.includeLeft
  let T : mdl r s →ₐ[R] (mdl r s ⊗[R] mdl r s) := Algebra.TensorProduct.includeRight
  let E := elt r s
  have hL (i : Coord) (p q : G) : tens j j (L (E i)) (p,q) = gen r s i p := by simp [j,L,E]
  have hT (i : Coord) (p q : G) : tens j j (T (E i)) (p,q) = gen r s i q := by simp [j,T,E]
  have hW (k : R) (p q : G) : tens j j (algebraMap R _ k) (p,q) = k := by simp
  have hsr : s*r=2 := by rwa [mul_comm]
  refine (Algebra.adjoin_le ?_ a.2 : a.1 ∈ (tens j j).range.comap (pre (fun p : G × G => mm p.1 p.2)))
  rintro _ ⟨i, rfl⟩
  change ∃ t, tens j j t = fun p : G × G => gen r s i (mm p.1 p.2)
  rcases i with i | i | i
  · refine ⟨xor (algebraMap R _ s) (L (E (.inl i))) (T (E (.inl i))), ?_⟩
    funext ⟨p,q⟩
    simp only [map_sub,map_add,map_mul,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,hL,hT,hW]
    exact (scale_xor r s hrs p.x q.x).symm
  · refine ⟨xor (algebraMap R _ r) (L (E (.inr (.inl i)))) (T (E (.inr (.inl i)))), ?_⟩
    funext ⟨p,q⟩
    simp only [map_sub,map_add,map_mul,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,hL,hT,hW,gen,wt,coord,pr_add]
    exact (scale_xor s r hsr _ _).symm
  · let I : Coord := .inr (.inr i)
    let X : Coord := .inl ()
    let Y : Coord := .inr (.inl i)
    refine ⟨xor 1 (xor 1 (L (E I)) (T (E I))) (L (E X) * T (E Y)), ?_⟩
    funext ⟨p,q⟩
    simp only [map_sub,map_add,map_mul,map_one,Pi.one_apply,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,hL,hT,
      I,X,Y,gen,wt,coord,pr_add,pr_smul]
    rw [scale_xor 2 1 (mul_one _) (pr p.z i + pr q.z i) (p.x * pr q.y i),
      scale_xor 2 1 (mul_one _) (pr p.z i) (pr q.z i), bit_mul]
    rw [show (r * bit p.x) * (s * bit (pr q.y i)) = 2 * ((bit p.x : R) * bit (pr q.y i)) by
      rw [← hrs]; ring]

lemma invmem (r s : R) (hrs : r*s=2) (a : mdl r s) : (pre (R := R) ss) a.1 ∈ mdl r s := by
  refine (Algebra.adjoin_le ?_ a.2 : a.1 ∈ (mdl r s).comap (pre ss))
  rintro _ ⟨i,rfl⟩
  change (fun g => gen r s i (ss g)) ∈ mdl r s
  rcases i with i | i | i
  · convert (elt r s (.inl i)).2 using 1
    funext g; simp [gen,wt,coord]
  · convert (elt r s (.inr (.inl i))).2 using 1
    funext g; simp [gen,wt,coord]
  · let I : Coord := .inr (.inr i)
    let X : Coord := .inl ()
    let Y : Coord := .inr (.inl i)
    have h := (xor 1 (elt r s I) (elt r s X * elt r s Y)).2
    convert h using 1
    funext g
    change _ = xor 1 (gen r s I g) (gen r s X g * gen r s Y g)
    simp only [I,X,Y,gen,wt,coord,pr_add,pr_neg,pr_smul,ZMod.neg_eq_self_mod_two]
    rw [scale_xor 2 1 (mul_one _) (pr g.z i) (g.x * pr g.y i), bit_mul]
    rw [show (r * bit g.x) * (s * bit (pr g.y i)) = 2 * ((bit g.x : R) * bit (pr g.y i)) by
      rw [← hrs]; ring]

noncomputable def weighted [IsDedekindDomain R] (r s : R) (h : r*s=2) : Model R (mdl r s) :=
  build (mdl r s).val Subtype.val_injective (copro r s h) (fun a => ⟨⟨_, invmem r s h a⟩,rfl⟩)

lemma separated [IsDomain R] (h2 : (2:R) ≠ 0) (r s : R) (hrs : r*s=2) (p q : G) (hpq : p ≠ q) :
    ∃ a : mdl r s, a.1 p ≠ a.1 q := by
  by_contra! he
  have hn (i : Coord) : wt r s i ≠ 0 := by
    rcases i with i | i | i
    · intro h; exact h2 (by simpa [show r = 0 from h] using hrs.symm)
    · intro h; exact h2 (by simpa [show s = 0 from h] using hrs.symm)
    · exact h2
  have hb (a b : ZMod 2) (h : (bit a : R) = bit b) : a=b := by
    rcases zmod_cases a with rfl | rfl <;> rcases zmod_cases b with rfl | rfl <;> simp_all [bit]
  have hc (i : Coord) : coord p i = coord q i := hb _ _ (mul_left_cancel₀ (hn i) (he (elt r s i)))
  exact hpq (gext (hc (.inl ())) (Prod.ext (hc (.inr (.inl true))) (hc (.inr (.inl false))))
    (Prod.ext (hc (.inr (.inr true))) (hc (.inr (.inr false)))))

lemma near (r s : R) (p : G) (h : ∀ i, coord p i = 0 ∨ wt r s i = 2)
    (a : mdl r s) : (2:R) ∣ a.1 p - a.1 1 := by
  let J := Ideal.span ({(2:R)} : Set R)
  let φ := (Ideal.Quotient.mkₐ R J).comp (Pi.evalAlgHom R (fun _ : G => R) p)
  let ψ := (Ideal.Quotient.mkₐ R J).comp (Pi.evalAlgHom R (fun _ : G => R) 1)
  have hh : Set.EqOn φ ψ (Set.range (gen r s)) := by
    rintro _ ⟨i,rfl⟩
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_span_singleton.mpr
    change (2:R) ∣ gen r s i p - gen r s i 1
    have h1 : coord 1 i = 0 := by rcases i with i | i | i <;> simp [coord]
    rcases h i with h' | h'
    · simp [gen, bit, h1, h']
    · by_cases h0 : coord p i = 0 <;> simp [gen, bit, h1, h', h0]
  have ha := AlgHom.adjoin_le_equalizer φ ψ hh a.2
  change φ a.1 = ψ a.1 at ha
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp ha)
end Weighted

section Generic
variable {R K A B : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [CommRing A] [HopfAlgebra R A] [CommRing B]

noncomputable def extK {C : Type*} [CommRing C] [Algebra R C] (e : C →ₐ[R] R) : K ⊗[R] C →ₐ[K] K :=
  (Algebra.TensorProduct.rid R K K).toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id K K) e)

@[simp] lemma extK_one_tmul {C : Type*} [CommRing C] [Algebra R C] (e : C →ₐ[R] R) (b : C) :
    extK e ((1 : K) ⊗ₜ[R] b) = algebraMap R K (e b) := by simp [extK, Algebra.smul_def]

noncomputable def ge (j : A →ₐ[R] G → R) : K ⊗[R] A →ₐ[K] (G → K) := AlgHom.pi fun p => extK (ev j p)

@[simp] lemma ge_tmul (j : A →ₐ[R] G → R) (s : K) (a : A) (p : G) :
    ge j (s ⊗ₜ[R] a) p = s * algebraMap R K (j a p) := by
  change extK (ev j p) (s ⊗ₜ[R] a) = _
  simp [extK, Algebra.smul_def, mul_comm]

lemma ge_delta (j : A →ₐ[R] G → R) (hd : ∀ a p q, tens j j (comul a) (p,q) = j a (p*q))
    (t : K ⊗[R] A) (p q : G) : tens (ge j) (ge j) (comul t) (p,q) = ge j t (p*q) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha,hb]
  | tmul s a =>
    rw [TensorProduct.comul_tmul, CommSemiring.comul_apply, ge_tmul, ← hd a p q]
    generalize comul (R := R) a = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [tmul_add, ha,hb, mul_add]
    | tmul x y => simp; ring

lemma ge_counit (j : A →ₐ[R] G → R) (hc : ∀ a, counit (R := R) a = j a 1) (t : K ⊗[R] A) :
    counit (R := K) t = ge j t 1 := by
  induction t using TensorProduct.induction_on <;> simp_all [Algebra.smul_def, mul_comm]

lemma ge_inj [Module.Flat R K] (j : A →ₐ[R] G → R) (hj : Function.Injective j) :
    Function.Injective (ge (K := K) j) := by
  classical
  let := Fintype.ofFinite G
  let e := Algebra.TensorProduct.piScalarRight R K K G
  have h : ge (K := K) j = e.toAlgHom.comp (Algebra.TensorProduct.map (AlgHom.id K K) j) := by
    ext a p; simp [e, Algebra.smul_def, mul_comm]
  rw [h]
  exact e.injective.comp (Module.Flat.lTensor_preserves_injective_linearMap _ hj)

lemma split_surj (j : A →ₐ[R] G → R) (hs : ∀ p q : G, p ≠ q → ∃ a : A, j a p ≠ j a q) :
    Function.Surjective (ge (K := K) j) := by
  classical
  let := Fintype.ofFinite G
  let S := (ge (K := K) j).range
  have basic (p : G) : (Pi.single p (1 : K)) ∈ S := by
    have hx (q : G) (hq : q ≠ p) : ∃ w ∈ S, w p = (1:K) ∧ w q = 0 := by
      obtain ⟨a,ha⟩ := hs p q (Ne.symm hq)
      let f := ge j ((1 : K) ⊗ₜ[R] a)
      have hn : f p - f q ≠ 0 := by
        simpa [f, sub_ne_zero] using (IsFractionRing.injective R K).ne ha
      refine ⟨(f p - f q)⁻¹ • (f - algebraMap K (G → K) (f q)),
        S.smul_mem (S.sub_mem ⟨_, rfl⟩ (S.algebraMap_mem _)) _, ?_, ?_⟩
      · simp [smul_eq_mul, hn]
      · simp
    choose! w hw hwp hwq using hx
    have hm := S.prod_mem (t := Finset.univ.erase p) (f := w) (fun q hq => hw q (Finset.ne_of_mem_erase hq))
    convert hm using 1
    funext q
    rw [Finset.prod_apply]
    by_cases he : q=p
    · subst q; simp only [Pi.single_eq_same]; symm
      exact Finset.prod_eq_one fun i hi => hwp i (Finset.ne_of_mem_erase hi)
    · rw [Pi.single_eq_of_ne he]
      exact (Finset.prod_eq_zero (f := fun c => w c q) (Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩) (hwq _ he)).symm
  intro f
  suffices f ∈ S from this
  have eq : f = ∑ p : G, f p • Pi.single p (1:K) := by
    funext p
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  rw [eq]
  exact S.sum_mem fun p _ => S.smul_mem (basic p) _

noncomputable def genEquiv [HopfAlgebra K B] (j : A →ₐ[R] G → R) (j' : B →ₐ[K] G → K)
    (hj : Function.Bijective (ge (K := K) j)) (hj' : Function.Bijective j')
    (hda : ∀ a p q, tens j j (comul a) (p,q) = j a (p*q))
    (hdb : ∀ b p q, tens j' j' (comul b) (p,q) = j' b (p*q))
    (hca : ∀ a, counit (R := R) a = j a 1) (hcb : ∀ b, counit (R := K) b = j' b 1) :
    K ⊗[R] A ≃ₐc[K] B := by
  let E := AlgEquiv.ofBijective j' hj'
  let e := (AlgEquiv.ofBijective (ge j) hj).trans E.symm
  have he (t : K ⊗[R] A) : j' (e t) = ge j t := E.apply_symm_apply _
  refine BialgEquiv.ofAlgEquiv e ?_ ?_
  · apply AlgHom.ext
    intro t
    change counit (R := K) (e t) = counit (R := K) t
    rw [hcb, he, ge_counit j hca]
  · apply AlgHom.ext
    intro t
    apply tens_inj j' j' hj'.1 hj'.1
    funext ⟨p,q⟩
    change tens j' j' (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (comul (R := K) t)) (p,q) =
      tens j' j' (comul (R := K) (e t)) (p,q)
    rw [hdb, he, ← ge_delta j hda]
    generalize comul (R := K) t = u
    induction u using TensorProduct.induction_on <;> simp_all only [map_zero, Pi.zero_apply, map_add, Pi.add_apply,
      Algebra.TensorProduct.map_tmul, tens_tmul, AlgEquiv.coe_toAlgHom]

lemma eval_only (g : (G → K) →ₐ[K] K) : ∃ p, g = Pi.evalAlgHom K _ p := by
  classical
  let := Fintype.ofFinite G
  have hone : (∑ i : G, Pi.single i (1 : K)) = (1 : G → K) := by
    funext p; simp [Finset.sum_apply, Pi.single_apply]
  have hsum : (∑ i : G, g (Pi.single i 1)) = 1 := by rw [← map_sum, hone, map_one]
  obtain ⟨p,hp⟩ : ∃ p, g (Pi.single p 1) ≠ 0 := by
    by_contra! hh; simp [hh] at hsum
  refine ⟨p, AlgHom.ext fun f => ?_⟩
  have h (f : G → K) : f * Pi.single p 1 = f p • Pi.single p (1:K) := by
    funext q; by_cases hq : q=p <;> simp [hq,smul_eq_mul]
  apply mul_right_cancel₀ hp
  rw [← map_mul, h, map_smul]
  rfl

lemma eval_bij [HopfAlgebra R B] (j : A →ₐ[R] G → R) (hj : Function.Bijective (ge (K := K) j))
    (f : B →ₐc[R] A) (hf : Function.Bijective (LinearMap.lTensor K f.toCoalgHom.toLinearMap)) :
    Function.Bijective (fun p => (ev j p).comp f.toAlgHom) := by
  let F : K ⊗[R] B →ₐ[K] (G → K) := (ge j).comp (Algebra.TensorProduct.map (AlgHom.id K K) f.toAlgHom)
  have hF : Function.Bijective F := hj.comp hf
  let E := AlgEquiv.ofBijective F hF
  have E1 (b : B) (p : G) : E ((1 : K) ⊗ₜ[R] b) p = algebraMap R K (j (f b) p) := by simp [E,F]
  constructor
  · intro p q hpq
    have hsame (b : B) : j (f b) p = j (f b) q := DFunLike.congr_fun hpq b
    have hsame' (t : K ⊗[R] B) : F t p = F t q := by
      induction t using TensorProduct.induction_on <;> simp_all [F]
    classical
    obtain ⟨t, ht⟩ := hF.2 (Pi.single p 1)
    by_contra! hp
    specialize hsame' t
    rw [ht, Pi.single_eq_same, Pi.single_eq_of_ne hp.symm] at hsame'
    exact one_ne_zero hsame'
  · intro e
    obtain ⟨p,hp⟩ := eval_only ((extK (K:=K) e).comp E.symm.toAlgHom)
    refine ⟨p, AlgHom.ext fun b => (IsFractionRing.injective R K) ?_⟩
    have h := DFunLike.congr_fun hp (E ((1 : K) ⊗ₜ[R] b))
    simpa [E1] using h.symm
end Generic

section Bound
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [HopfAlgebra R A] [HopfAlgebra R B]
abbrev Dual (R A : Type*) [CommRing R] [CommRing A] [HopfAlgebra R A] := WithConv (A →ₗ[R] R)
def deep (r : R) (x : Dual R B) : Prop := ∀ a, r ∣ x a

lemma deep_mul {r s : R} {x y : Dual R B} (hx : deep r x) (hy : deep s y) : deep (r*s) (x*y) := by
  intro a
  rw [LinearMap.convMul_apply]
  generalize Coalgebra.comul (R := R) a = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simpa only [map_add] using dvd_add ha hb
  | tmul a b => simpa using mul_dvd_mul (hx a) (hy b)

lemma deep_sub {r : R} {x y : Dual R B} (hx : deep r x) (hy : deep r y) : deep r (x-y) := fun a => by
  simpa using dvd_sub (hx a) (hy a)

lemma dvd_commutator {x y z : Dual R B} (hx : deep (2:R) (x-1)) (hy : deep (2:R) (y-1))
    (hz : (y*x)*z = 1) : deep ((2:R)^2) (x*y*z - 1) := by
  have h : (x-1)*(y-1) - (y-1)*(x-1) = x*y-y*x := by
    simp only [sub_mul, mul_sub, mul_one, one_mul]; abel
  have hh : x*y*z - 1 = ((x-1)*(y-1) - (y-1)*(x-1))*z := by rw [h, sub_mul, hz]
  rw [hh, pow_two]
  simpa using deep_mul (deep_sub (deep_mul hx hy) (deep_mul hy hx)) (show deep (1:R) z from fun a => one_dvd _)

lemma deep_order_two [IsDomain R] (h2 : (2:R) ≠ 0) (sep : ∀ c : R, (∀ n : ℕ, (2:R)^n ∣ c) → c = 0)
    {x : Dual R B} (hsq : x*x = 1) (hx : deep ((2:R)^2) (x-1)) : x = 1 := by
  let u := x-1
  have hu : u*u = -(2:R) • u := by
    dsimp [u]
    simp only [sub_mul, mul_sub, mul_one, one_mul, hsq, neg_smul, two_smul]
    abel
  have powdeep : ∀ n : ℕ, deep ((2:R)^(n+2)) u := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih =>
      intro a
      have h := deep_mul ih ih a
      change _ ∣ (u*u) a at h
      rw [hu, ← pow_add] at h
      have h' : (2:R)^((n+1+2)+1) ∣ (2:R) * u a := by
        apply dvd_trans (pow_dvd_pow _ (by omega : (n+1+2)+1 ≤ (n+2)+(n+2)))
        simpa using h
      rw [pow_succ, mul_comm ((2:R)^(n+1+2))] at h'
      obtain ⟨c,hc⟩ := h'
      exact ⟨c, mul_left_cancel₀ h2 (by simpa only [mul_assoc] using hc)⟩
  apply sub_eq_zero.mp
  apply WithConv.ext
  ext a
  apply sep
  intro n
  exact dvd_trans (pow_dvd_pow _ (by omega : n ≤ n+2)) (powdeep n a)

lemma counit_map (f : B →ₐc[R] A) (b : B) : counit (R := R) (f b) = counit (R := R) b :=
  congrArg (fun L : B →ₗ[R] R => L b) f.toCoalgHom.counit_comp

noncomputable def point (j : A →ₐ[R] G → R)
    (hd : ∀ a p q, tens j j (comul a) (p,q) = j a (p*q)) (hc : ∀ a, counit (R := R) a = j a 1)
    (f : B →ₐc[R] A) : G →* WithConv (B →ₐ[R] R) where
  toFun p := toConv ((ev j p).comp f.toAlgHom)
  map_one' := by
    apply WithConv.ext
    ext b : 1
    change j (f b) 1 = counit b
    rw [← hc, counit_map]
  map_mul' p q := by
    apply WithConv.ext
    rw [← AlgHom.convMul_comp_bialgHom_distrib]
    ext b : 1
    change j (f b) (p*q) = (toConv (ev j p) * toConv (ev j q)) (f b)
    rw [AlgHom.convMul_apply, ← hd]
    rfl

noncomputable def plin : WithConv (B →ₐ[R] R) →* Dual R B where
  toFun x := toConv x.ofConv.toLinearMap
  map_one' := AlgHom.toLinearMap_convOne
  map_mul' := AlgHom.toLinearMap_convMul

lemma plin_inj : Function.Injective (plin (R := R) (B := B)) :=
  WithConv.toConv_injective.comp (AlgHom.toLinearMap_injective.comp WithConv.ofConv_injective)

noncomputable def identifies (f g : G →* WithConv (B →ₐ[R] R)) (hf : Function.Bijective f)
    (hg : Function.Bijective g) : G ≃* G where
  __ := (Equiv.ofBijective g hg).trans (Equiv.ofBijective f hf).symm
  map_mul' a b := by
    let E := Equiv.ofBijective f hf
    change E.symm (g (a*b)) = E.symm (g a) * E.symm (g b)
    apply hf.1
    change E (E.symm (g (a*b))) = f (E.symm (g a) * E.symm (g b))
    rw [E.apply_symm_apply, map_mul f]
    change g (a*b) = E (E.symm (g a)) * E (E.symm (g b))
    simp

lemma identifies_eval (f g : G →* WithConv (B →ₐ[R] R)) (hf : Function.Bijective f)
    (hg : Function.Bijective g) (a : G) : f (identifies f g hf hg a) = g a := by
  exact Equiv.apply_symm_apply (Equiv.ofBijective f hf) (g a)

lemma near_eval (j : A →ₐ[R] G → R) (hd : ∀ a p q, tens j j (comul a) (p,q) = j a (p*q))
    (hc : ∀ a, counit (R := R) a = j a 1) (f : B →ₐc[R] A) (p : G)
    (hp : ∀ a : A, (2:R) ∣ j a p - j a 1) : deep (2:R) (plin (point j hd hc f p) - 1) := by
  intro b
  change (2:R) ∣ j (f b) p - counit b
  rw [← counit_map f b, hc]
  exact hp _

lemma obstruction [IsDomain R] (h2 : (2:R) ≠ 0) (sep : ∀ c : R, (∀ n : ℕ, (2:R)^n ∣ c) → c = 0)
    (f g : G →* WithConv (B →ₐ[R] R)) (hf : Function.Bijective f) (hg : Function.Bijective g)
    (nf : ∀ p : G, p.x = 0 → deep (2:R) (plin (f p) - 1))
    (ng : ∀ p : G, p.y = 0 → deep (2:R) (plin (g p) - 1)) : False := by
  let e := identifies f g hf hg
  obtain ⟨a,b,ha,hb,hn⟩ := nogood e
  let F : G →* Dual R B := plin.comp f
  have hF : Function.Injective F := plin_inj.comp hf.1
  have hd : deep (2:R) (F (e b) - 1) := by
    change deep _ (plin (f (e b)) - 1)
    rw [identifies_eval]
    exact ng b hb
  let c := (a * e b) * (e b * a)⁻¹
  have hcc : c^2 = 1 := comm_square a (e b)
  have hc : F c * F c = 1 := by rw [← map_mul, ← pow_two, hcc, map_one]
  have hz : (F (e b) * F a) * F (e b * a)⁻¹ = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one]
  have hna : deep (2:R) (F a - 1) := nf a ha
  have hdeep : deep ((2:R)^2) (F c - 1) := by
    have heq : F c = F a * F (e b) * F (e b * a)⁻¹ := by simp only [c,map_mul]
    rw [heq]
    exact dvd_commutator hna hd hz
  have hc' : c = 1 := hF ((deep_order_two h2 sep hc hdeep).trans (map_one F).symm)
  apply hn
  exact mul_inv_eq_one.mp hc'
end Bound

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
universe u w
instance : IsDomain (ULift.{u} ℤ_[2]) :=
  Function.Injective.isDomain (ULift.ringEquiv (R := ℤ_[2])).toRingHom ULift.down_injective
instance : IsDiscreteValuationRing (ULift.{u} ℤ_[2]) := by
  let e : ℤ_[2] ≃+* ULift.{u} ℤ_[2] := ULift.ringEquiv.symm
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible ℤ_[2]
  refine ⟨e p, ?_, ?_⟩
  · exact (MulEquiv.irreducible_iff e.toMulEquiv).2 hp
  · intro x hx
    obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      (show e.symm x ≠ 0 by simpa using hx) hp
    refine ⟨n, ?_⟩
    have h := hn.symm.map e.toMonoidHom
    change Associated (e (p^n)) (e (e.symm x)) at h
    simpa only [map_pow, RingEquiv.apply_symm_apply] using h
instance : Small.{0} (ULift.{u} ℤ_[2]) := ⟨⟨ℤ_[2], ⟨Equiv.ulift⟩⟩⟩
lemma frac_small (R : Type u) [CommRing R] [IsDomain R] [Small.{0} R] : Small.{0} (FractionRing R) := by
  let f : R × R → FractionRing R := fun p => algebraMap R _ p.1 / algebraMap R _ p.2
  apply small_of_surjective (f := f)
  intro k
  obtain ⟨a,b,_,h⟩ := IsFractionRing.div_surjective (A := R) k
  exact ⟨(a,b), h⟩

noncomputable def Copy (A : Type u) [Small.{0} A] := ULift.{w} (Shrink.{0} A)
noncomputable def ce (A : Type u) [Small.{0} A] : Copy.{u,w} A ≃ A := Equiv.ulift.trans (equivShrink A).symm
noncomputable instance {A : Type u} [Small.{0} A] [CommRing A] : CommRing (Copy.{u,w} A) := (ce A).commRing
noncomputable instance {R : Type*} {A : Type u} [CommRing R] [Small.{0} A] [CommRing A] [Algebra R A] :
    Algebra R (Copy.{u,w} A) := (ce A).algebra R
noncomputable def ca (R : Type*) (A : Type u) [CommRing R] [Small.{0} A] [CommRing A] [Algebra R A] :
    Copy.{u,w} A ≃ₐ[R] A := (ce A).algEquiv R

lemma two_ne : (2 : ULift.{u} ℤ_[2]) ≠ 0 := by
  intro h
  have hh := congrArg (ULift.ringEquiv (R := ℤ_[2])) h
  have ht : (2 : ℤ_[2]) = 0 := by simpa only [map_ofNat, map_zero] using hh
  have hn : ‖(2 : ℤ_[2])‖ = (2:ℝ)⁻¹ := by simpa using (PadicInt.norm_p (p := 2))
  rw [ht, _root_.norm_zero] at hn
  norm_num at hn

lemma dvr_sep (a : ULift.{u} ℤ_[2]) (h : ∀ n : ℕ, (2:ULift.{u} ℤ_[2])^n ∣ a) : a = 0 := by
  have hnorm : ∀ n : ℕ, ‖a.down‖ ≤ ((2:ℝ)⁻¹) ^ n := by
    intro n
    obtain ⟨b, hb⟩ := h n
    have hdown : a.down = (2:ℤ_[2])^n * b.down := by
      change ULift.ringEquiv a = _ * ULift.ringEquiv b
      simpa only [map_mul, map_pow, map_ofNat] using congrArg (ULift.ringEquiv (R := ℤ_[2])) hb
    rw [hdown, norm_mul, norm_pow, show ‖(2 : ℤ_[2])‖ = (2:ℝ)⁻¹ by simpa using (PadicInt.norm_p (p := 2))]
    simpa using mul_le_mul_of_nonneg_left (PadicInt.norm_le_one b.down) (show 0 ≤ ((2:ℝ)⁻¹)^n by positivity)
  apply ULift.down_injective
  by_contra ha
  have hpos : 0 < ‖a.down‖ := norm_pos_iff.mpr ha
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (2:ℝ)⁻¹ < 1 by norm_num)
  exact (not_lt_of_ge (hnorm n)) hn
end OMA.Counter

open OMA.Counter
set_option maxHeartbeats 1600000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_79710.main) := by
  intro h
  classical
  let R := ULift.{u_1} ℤ_[2]
  let K := FractionRing R
  let _ : Small.{0} K := frac_small R
  let H := Copy.{u_1,u_2} (G → K)
  let A₁ := Copy.{u_1,u_3} (mdl (1:R) 2)
  let A₂ := Copy.{u_1,u_4} (mdl (2:R) 1)
  let e₁ : A₁ ≃ₐ[R] mdl (1:R) 2 := ca R _
  let e₂ : A₂ ≃ₐ[R] mdl (2:R) 1 := ca R _
  let eH : H ≃ₐ[K] (G → K) := ca K _
  let m₁ : Model R A₁ := (weighted (1:R) 2 (one_mul _)).move e₁
  let m₂ : Model R A₂ := (weighted (2:R) 1 (mul_one _)).move e₂
  let mH : Model K H := constantModel.move eH
  let _ : Module.Flat R A₁ := ff m₁.j m₁.inj
  let _ : Module.Flat R A₂ := ff m₂.j m₂.inj
  let _ : Module.Flat K H := ff mH.j mH.inj
  let _ : HopfAlgebra R A₁ := m₁.hopf
  let _ : HopfAlgebra R A₂ := m₂.hopf
  let _ : HopfAlgebra K H := mH.hopf
  let _ : Algebra.FiniteType R A₁ := fint m₁.j m₁.inj
  let _ : Algebra.FiniteType R A₂ := fint m₂.j m₂.inj
  let := Fintype.ofFinite G
  let _ : Module.Finite K H := Module.Finite.equiv eH.symm.toLinearEquiv
  have hbH : Function.Bijective mH.j := eH.bijective
  have h₂ : (2 : R) ≠ 0 := two_ne
  have hb₁ : Function.Bijective (ge (K:=K) m₁.j) := by
    refine ⟨ge_inj _ m₁.inj, split_surj _ (fun p q hpq => ?_)⟩
    obtain ⟨a,ha⟩ := separated h₂ 1 2 (one_mul _) p q hpq
    refine ⟨e₁.symm a, ?_⟩
    change (e₁ (e₁.symm a)).1 p ≠ (e₁ (e₁.symm a)).1 q
    simpa only [AlgEquiv.apply_symm_apply] using ha
  have hb₂ : Function.Bijective (ge (K:=K) m₂.j) := by
    refine ⟨ge_inj _ m₂.inj, split_surj _ (fun p q hpq => ?_)⟩
    obtain ⟨a,ha⟩ := separated h₂ 2 1 (mul_one _) p q hpq
    refine ⟨e₂.symm a, ?_⟩
    change (e₂ (e₂.symm a)).1 p ≠ (e₂ (e₂.symm a)).1 q
    simpa only [AlgEquiv.apply_symm_apply] using ha
  have hc₁ (a : A₁) : counit (R:=R) a = m₁.j a 1 := rfl
  have hc₂ (a : A₂) : counit (R:=R) a = m₂.j a 1 := rfl
  have hcH (a : H) : counit (R:=K) a = mH.j a 1 := rfl
  obtain ⟨B, rB, hB, _, _, f, g, hf, hg⟩ := h R H A₁ A₂
    ⟨genEquiv m₁.j mH.j hb₁ hbH m₁.hd mH.hd hc₁ hcH⟩
    ⟨genEquiv m₂.j mH.j hb₂ hbH m₂.hd mH.hd hc₂ hcH⟩
  let _ := rB
  let _ := hB
  let p₁ := point m₁.j m₁.hd hc₁ f
  let p₂ := point m₂.j m₂.hd hc₂ g
  apply obstruction h₂ dvr_sep p₁ p₂
  · exact WithConv.toConv_bijective.comp (eval_bij m₁.j hb₁ f hf)
  · exact WithConv.toConv_bijective.comp (eval_bij m₂.j hb₂ g hg)
  · intro p hp
    apply near_eval
    intro a
    exact near 1 2 p (by rintro (i | i | i) <;> simp [coord,wt,hp]) (e₁ a)
  · intro p hp
    apply near_eval
    intro a
    exact near 2 1 p (by rintro (i | i | i) <;> simp [coord,wt,hp]) (e₂ a)
